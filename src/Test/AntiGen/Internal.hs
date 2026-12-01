{-# LANGUAGE CPP #-}
{-# LANGUAGE DeriveFunctor #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE GeneralizedNewtypeDeriving #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RecordWildCards #-}
{-# LANGUAGE UndecidableInstances #-}

module Test.AntiGen.Internal (
  AntiGen,
  ZapResult (..),
  prettyZapResult,
  mkAntiGen,
  zapAntiGen,
  zapAntiGenResult,
  runAntiGen,
  evalToPartial,
  evalPartial,
  countDecisionPoints,
  zapAt,
  withAnnotation,
  withScaledWeight,
) where

import Control.Monad ((<=<))
import Control.Monad.Free.Church (F (..), MonadFree (..))
import Data.Foldable (toList)
import Data.List.NonEmpty (NonEmpty)
import qualified Data.List.NonEmpty as NE
import Data.Sequence (Seq (..))
import qualified Data.Sequence as Seq
import Data.Text (Text)
import qualified Data.Text as T
#if MIN_VERSION_QuickCheck(2,18,0)
import System.Random (SplitGen (..))
#else
import System.Random (RandomGen (split))
#endif
import Test.QuickCheck (getSize)
import Test.QuickCheck.Gen (Gen (..))
import Test.QuickCheck.GenT (MonadGen (..))
import Test.QuickCheck.Random (QCGen)

#if !MIN_VERSION_QuickCheck(2,18,0)
splitGen :: RandomGen g => g -> (g, g)
splitGen = split
#endif

data AntiGenF next where
  DecisionPoint :: Gen t -> Maybe (Gen t) -> Float -> (t -> next) -> AntiGenF next
  Annotate :: Text -> AntiGen t -> (t -> next) -> AntiGenF next
  Reweigh :: (Float -> Float) -> AntiGen t -> (t -> next) -> AntiGenF next

instance Functor AntiGenF where
  fmap f (DecisionPoint p n w c) = DecisionPoint p n w $ f . c
  fmap f (Annotate ann inner c) = Annotate ann inner $ f . c
  fmap f (Reweigh g inner c) = Reweigh g inner $ f . c

newtype AntiGen a = AntiGen (F AntiGenF a)
  deriving (Functor, Applicative, Monad, MonadFree AntiGenF)

mapGen :: (forall x. Gen x -> Gen x) -> AntiGen a -> AntiGen a
mapGen f (AntiGen (F m)) = m pure $ \case
  DecisionPoint pos neg w c -> wrap $ DecisionPoint (f pos) (f <$> neg) w c
  Annotate ann inner c -> wrap $ Annotate ann (mapGen f inner) c
  Reweigh g inner c -> wrap $ Reweigh g (mapGen f inner) c

instance MonadGen AntiGen where
  liftGen g = AntiGen $ F $ \p b -> b $ DecisionPoint g Nothing 1 p
  variant n = mapGen (variant n)
  sized f = wrap $ DecisionPoint (f <$> getSize) Nothing 1 id
  resize n m = mapGen (resize n) m
  choose = liftGen . choose

mkAntiGen :: Gen a -> Gen a -> AntiGen a
mkAntiGen active alt =
  AntiGen $ F $ \p b -> b $ DecisionPoint (p <$> active) (Just $ p <$> alt) 1 id

-- | Wrap an AntiGen with an annotation
withAnnotation :: Text -> AntiGen a -> AntiGen a
withAnnotation ann inner = wrap $ Annotate ann inner pure

withScaledWeight :: (Float -> Float) -> AntiGen a -> AntiGen a
withScaledWeight rw inner = wrap $ Reweigh rw inner pure

data PartialGenF next where
  PartialGenF ::
    { dpValue :: t
    , dpActiveGen :: Gen t
    , dpAlternativeGen :: Maybe (Gen t)
    , dpAnnotation :: Seq Text
    , dpWeight :: Float
    , dpContinuation :: t -> next
    } ->
    PartialGenF next

instance Functor PartialGenF where
  fmap f (PartialGenF v p n a w c) = PartialGenF v p n a w $ f . c

continue :: PartialGenF next -> next
continue PartialGenF {..} = dpContinuation dpValue

newtype PartialGen a = PartialGen (F PartialGenF a)
  deriving (Functor, Applicative, Monad, MonadFree PartialGenF)

evalToPartial :: AntiGen a -> Gen (PartialGen a)
evalToPartial (AntiGen (F m)) = MkGen $ \qcGen sz ->
  m kp kf Seq.empty id qcGen sz
  where
    kp :: a -> Seq Text -> (Float -> Float) -> QCGen -> Int -> PartialGen a
    kp x _ _ _ _ = pure x

    kf ::
      AntiGenF (Seq Text -> (Float -> Float) -> QCGen -> Int -> PartialGen a) ->
      Seq Text ->
      (Float -> Float) ->
      QCGen ->
      Int ->
      PartialGen a
    kf step path rw qcGen sz =
      let (qcGenInner, qcGenCont) = splitGen qcGen
       in case step of
            DecisionPoint activeGen altGen w cont ->
              wrap $
                PartialGenF
                  { dpValue = unGen activeGen qcGenInner sz
                  , dpActiveGen = activeGen
                  , dpAlternativeGen = altGen
                  , dpAnnotation = path
                  , dpWeight = rw w
                  , dpContinuation = \v -> cont v path rw qcGenCont sz
                  }
            Annotate ann (AntiGen (F inner)) cont -> do
              t <- inner kp kf (path :|> ann) rw qcGenInner sz
              cont t path rw qcGenCont sz
            Reweigh g (AntiGen (F inner)) cont -> do
              t <- inner kp kf path (rw . g) qcGenInner sz
              cont t path rw qcGenCont sz

countDecisionPoints :: PartialGen a -> Int
countDecisionPoints (PartialGen (F m)) = m (const 0) $ \dp@PartialGenF {..} ->
  case dpAlternativeGen of
    Just _ -> succ $ continue dp
    Nothing -> continue dp

totalWeight :: PartialGen a -> Float
totalWeight (PartialGen (F m)) = m (const 0) $ \dp@PartialGenF {..} ->
  case dpAlternativeGen of
    Just _ -> continue dp + dpWeight
    Nothing -> continue dp

data ZapResult a = ZapResult
  { zrValue :: a
  , zrAnnotation :: [NonEmpty Text]
  , zrZapped :: Int
  }
  deriving (Functor)

instance Semigroup (ZapResult a) where
  ZapResult v a1 z1 <> ZapResult _ a2 z2 =
    ZapResult v (a1 <> a2) (z1 + z2)

-- | Pretty print the annotation paths from a ZapResult
prettyZapResult :: ZapResult a -> Text
prettyZapResult ZapResult {..} =
  T.unlines $
    [ "Zapped " <> T.pack (show zrZapped) <> " decision points"
    ]
      <> case zrAnnotation of
        [] -> []
        anns -> "Annotations:" : map prettyPath anns
  where
    prettyPath :: NonEmpty Text -> Text
    prettyPath path = "  - " <> T.intercalate "." (NE.toList path)

zapAt :: Float -> PartialGen a -> Gen (ZapResult (PartialGen a))
zapAt cutoffWeight (PartialGen (F m)) = MkGen $ \qcGen sz ->
  m kp (kf qcGen sz) $ Just cutoffWeight
  where
    kp :: a -> Maybe Float -> ZapResult (PartialGen a)
    kp x _ = ZapResult (pure x) mempty 0

    kf ::
      QCGen ->
      Int ->
      PartialGenF (Maybe Float -> ZapResult (PartialGen a)) ->
      Maybe Float ->
      ZapResult (PartialGen a)
    kf qcGen sz PartialGenF {..} mn =
      case dpAlternativeGen of
        Just altGen
          | Just n <- mn
          , n < dpWeight ->
              ZapResult
                { zrValue =
                    let newValue = unGen altGen qcGen sz
                     in wrap $
                          PartialGenF
                            { dpValue = newValue
                            , dpActiveGen = altGen
                            , dpAlternativeGen = Nothing
                            , dpContinuation = \v -> zrValue (dpContinuation v Nothing)
                            , ..
                            }
                , zrAnnotation = toList (NE.nonEmpty (toList dpAnnotation))
                , zrZapped = 1
                }
        _ ->
          -- Preserve tree structure
          let n' = case dpAlternativeGen of
                Just _ -> (\x -> x - dpWeight) <$> mn
                Nothing -> mn
              restResult = dpContinuation dpValue n'
           in ZapResult
                { zrValue =
                    wrap $
                      PartialGenF
                        { dpContinuation = \v -> zrValue (dpContinuation v n')
                        , ..
                        }
                , zrAnnotation = zrAnnotation restResult
                , zrZapped = zrZapped restResult
                }

zap :: PartialGen a -> Gen (ZapResult (PartialGen a))
zap p =
  let w = totalWeight p
   in if w == 0
        then pure $ ZapResult p [] 0
        else (`zapAt` p) =<< choose (0, w)

zapNTimes :: Int -> PartialGen a -> Gen (ZapResult a)
zapNTimes n x
  | n <= 0 = pure $ ZapResult (evalPartial x) [] 0
  | otherwise = do
      zapResult <- zap x
      rest <- zapNTimes (pred n) $ zrValue zapResult
      pure $ rest <> fmap evalPartial zapResult

evalPartial :: PartialGen a -> a
evalPartial (PartialGen (F m)) = m id continue

-- | Create a negative generator from an `AntiGen` by introducing at most
-- `n` mistakes. If there are no negatable generators in the `AntiGen`, it will
-- return a positive generator. Also if the number of negatable generators in
-- the `AntiGen` is lower than `n`, then the number of negations will be less
-- than `n`.
zapAntiGen :: Int -> AntiGen a -> Gen a
zapAntiGen n = fmap zrValue . zapAntiGenResult n

-- | Create a negative generator from an `AntiGen` by introducing at most
-- `n` mistakes.
zapAntiGenResult :: Int -> AntiGen a -> Gen (ZapResult a)
zapAntiGenResult n = zapNTimes n <=< evalToPartial

-- | Create a positive generator from the provided `AntiGen`.
runAntiGen :: AntiGen a -> Gen a
runAntiGen ag = evalPartial <$> evalToPartial ag
