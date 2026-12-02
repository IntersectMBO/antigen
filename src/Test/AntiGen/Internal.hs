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
import Control.Monad.Free.Church (F (..), MonadFree (..), fromF)
import Data.Sequence (Seq (..))
import qualified Data.Sequence as Seq
import Data.Text (Text)
#if MIN_VERSION_QuickCheck(2,18,0)
import System.Random (SplitGen (..))
#else
import System.Random (RandomGen (split))
#endif
import Control.Applicative (Alternative (..), asum)
import Control.Monad.Free (Free (..))
import Data.Functor ((<&>))
import Data.Maybe (fromMaybe)
import Test.QuickCheck (getSize)
import Test.QuickCheck.Gen (Gen (..))
import Test.QuickCheck.GenT (MonadGen (..))
import Test.QuickCheck.Random (QCGen)

#if !MIN_VERSION_QuickCheck(2,18,0)
splitGen :: RandomGen g => g -> (g, g)
splitGen = split
#endif

data AntiGenF next where
  GenFailed :: AntiGenF next
  Branch :: AntiGen t -> AntiGen t -> (t -> next) -> AntiGenF next
  DecisionPoint :: Gen t -> Maybe (Gen t) -> Float -> (t -> next) -> AntiGenF next
  Annotate :: Text -> AntiGen t -> (t -> next) -> AntiGenF next
  Reweigh :: (Float -> Float) -> AntiGen t -> (t -> next) -> AntiGenF next

instance Functor AntiGenF where
  fmap _ GenFailed = GenFailed
  fmap f (Branch l r c) = Branch l r $ f . c
  fmap f (DecisionPoint p n w c) = DecisionPoint p n w $ f . c
  fmap f (Annotate ann inner c) = Annotate ann inner $ f . c
  fmap f (Reweigh g inner c) = Reweigh g inner $ f . c

newtype AntiGen a = AntiGen (F AntiGenF a)
  deriving (Functor, Applicative, Monad, MonadFree AntiGenF)

mapGen :: (forall x. Gen x -> Gen x) -> AntiGen a -> AntiGen a
mapGen f (AntiGen (F m)) = m pure $ \case
  GenFailed -> wrap GenFailed
  Branch l r c -> wrap $ Branch (mapGen f l) (mapGen f r) c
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
  PartialGenFail :: PartialGenF next
  GenNode ::
    { dpValue :: t
    , dpActiveGen :: Gen t
    , dpAlternativeGen :: Maybe (Gen t)
    , dpAnnotation :: Seq Text
    , dpWeight :: Float
    , dpContinuation :: t -> next
    } ->
    PartialGenF next

instance Functor PartialGenF where
  fmap _ PartialGenFail = PartialGenFail
  fmap f (GenNode v p n a w c) = GenNode v p n a w $ f . c

newtype PartialGen a = PartialGen {unPartialGen :: F PartialGenF a}
  deriving (Functor, Applicative, Monad, MonadFree PartialGenF)

evalToPartial :: AntiGen a -> Gen (PartialGen a)
evalToPartial (AntiGen (F m)) = MkGen $ \qcGen sz ->
  m kp kf Seq.empty id qcGen sz
  where
    branchSucceeds (PartialGen (F f)) = f (const True) $ \case
      GenNode {..} -> dpContinuation dpValue
      PartialGenFail -> False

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
            GenFailed -> wrap PartialGenFail
            Branch l r cont -> do
              let
                (qcGenLeft, qcGenRight) = splitGen qcGenInner
                evalBranch (AntiGen (F m')) gen = m' kp kf path rw gen sz
                lRes = evalBranch l qcGenLeft
              t <-
                if branchSucceeds lRes
                  then lRes
                  else evalBranch r qcGenRight
              cont t path rw qcGenCont sz
            DecisionPoint activeGen altGen w cont ->
              wrap $
                GenNode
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

countDecisionPoints :: Free PartialGenF a -> Int
countDecisionPoints = \case
  Pure _ -> 0
  Free GenNode {..}
    | Just _ <- dpAlternativeGen -> succ $ countDecisionPoints $ dpContinuation dpValue
    | otherwise -> countDecisionPoints $ dpContinuation dpValue
  Free PartialGenFail -> 0

totalWeight :: Free PartialGenF a -> Float
totalWeight (Pure _) = 0
totalWeight (Free m) = case m of
  PartialGenFail -> 0
  GenNode {..} ->
    totalWeight (dpContinuation dpValue) + case dpAlternativeGen of
      Just _ -> dpWeight
      Nothing -> 0

data ZapFailureReason
  = InsufficientDecisionPoints
  | NoValidBranch
  deriving (Eq, Ord, Enum, Show)

data ZapAttempt a = ZapAttempt
  { zapAttemptResult :: Either ZapFailureReason a
  , zapAttemptAnnotation :: [Text]
  }
  deriving (Functor, Eq, Ord, Show)

zapAttemptValue :: ZapAttempt a -> Maybe a
zapAttemptValue (ZapAttempt res _) = case res of
  Right x -> Just x
  Left _ -> Nothing

data ZapResult a
  = ZapResult
      { zapInitialValue :: a
      , zapAttempts :: [ZapAttempt a]
      }
  | ZapInitFailed
  deriving (Functor, Eq, Ord, Show)

zapLastValue :: ZapResult a -> Maybe a
zapLastValue = \case
  ZapInitFailed -> Nothing
  ZapResult v as -> asum [zapAttemptValue a | a <- as] <|> Just v

-- | Pretty print the annotation paths from a ZapResult
prettyZapResult :: ZapResult a -> Text
prettyZapResult = _

-- prettyZapResult (ZapFailed reason) = "Zapping failed: " <> T.pack (show reason)
-- prettyZapResult ZapResult {..} =
--  T.unlines $
--    [ "Zapping successful"
--    ]
--      <> case zrAnnotation of
--        [] -> []
--        anns -> "Annotations:" : map prettyPath anns
--  where
--    prettyPath :: NonEmpty Text -> Text
--    prettyPath path = "  - " <> T.intercalate "." (NE.toList path)

zapAt :: Float -> Free PartialGenF a -> Gen (ZapAttempt (Free PartialGenF a))
zapAt cutoffWeight m = MkGen $ \qcGen sz -> case m of
  Pure x -> ZapAttempt (Left InsufficientDecisionPoints) mempty
  Free f -> case f of
    GenNode {..} -> case dpAlternativeGen of
      Just altGen -> _
      Nothing -> unGen (zapAt cutoffWeight $ dpContinuation dpValue) qcGen sz <&> _
    PartialGenFail -> ZapFailed NoValidBranch

-- zapAt cutoffWeight (PartialGen (F m)) = MkGen $ \qcGen sz ->
--  m kp (kf qcGen sz) $ Just cutoffWeight
--  where
--    kp :: a -> Maybe Float -> ZapResult (PartialGen a)
--    kp x _ = ZapResult $ pure x
--
--    kf ::
--      QCGen ->
--      Int ->
--      PartialGenF (Maybe Float -> ZapResult (PartialGen a)) ->
--      Maybe Float ->
--      ZapResult (PartialGen a)
--    kf _ _ PartialGenFail _ = ZapFailed NoValidBranch
--    kf qcGen sz GenNode {..} mn =
--      case dpAlternativeGen of
--        Just altGen
--          | Just n <- mn
--          , n < dpWeight ->
--              Zap
--                { zapAnnotation = toList (NE.nonEmpty (toList dpAnnotation))
--                , zapNext =
--                    ZapResult $
--                      let newValue = unGen altGen qcGen sz
--                       in wrap $
--                            GenNode
--                              { dpValue = newValue
--                              , dpActiveGen = altGen
--                              , dpAlternativeGen = Nothing
--                              , dpContinuation = \v -> case zapValue (dpContinuation v Nothing) of
--                                  Just res -> res
--                                  Nothing -> wrap PartialGenFail
--                              , ..
--                              }
--                }
--        _ ->
--          -- Preserve tree structure
--          let n' = case dpAlternativeGen of
--                Just _ -> (\x -> x - dpWeight) <$> mn
--                Nothing -> mn
--              wrapPG next =
--                wrap $
--                  GenNode
--                    { dpContinuation = \v -> _
--                    , ..
--                    }
--           in wrapPG <$> dpContinuation dpValue n'

zap :: Free PartialGenF a -> Gen (ZapAttempt (Free PartialGenF a))
zap p =
  let w = totalWeight p
   in if w == 0
        then pure $ ZapAttempt (Left InsufficientDecisionPoints) mempty
        else (`zapAt` p) =<< choose (0, w)

zapNTimes :: Int -> Free PartialGenF a -> Gen [ZapAttempt a]
zapNTimes n x
  | n > countDecisionPoints x =
      (ZapAttempt (Left InsufficientDecisionPoints) mempty :) <$> zapNTimes (n - 1) x
  | n <= 0 = pure []
  | otherwise = do
      zapResult <- zap x
      rest <- zapNTimes (pred n) $ zrValue zapResult
      pure $ zapResult <> _
  where
    toZapResult v = case evalPartial v of
      Just res -> ZapResult res []
      Nothing -> ZapFailed NoValidBranch

evalPartial :: PartialGen a -> Maybe a
evalPartial (PartialGen (F m)) = m pure $ \case
  PartialGenFail -> Nothing
  GenNode {..} -> dpContinuation dpValue

-- | Create a negative generator from an `AntiGen` by introducing at most
-- `n` mistakes. If there are no negatable generators in the `AntiGen`, it will
-- return a positive generator. Also if the number of negatable generators in
-- the `AntiGen` is lower than `n`, then the number of negations will be less
-- than `n`.
zapAntiGen :: Int -> AntiGen a -> Gen a
zapAntiGen n = fmap (fromMaybe _ . zapLastValue) . zapAntiGenResult n

-- | Attempt to create a negative generator from an `AntiGen` by zapping the
-- tree `n` times.
zapAntiGenResult :: Int -> AntiGen a -> Gen (ZapResult a)
zapAntiGenResult n gen = do
  _

-- | Create a positive generator from the provided `AntiGen`.
runAntiGen :: AntiGen a -> Gen a
runAntiGen ag = fromMaybe _ . evalPartial . fromF . unPartialGen <$> evalToPartial ag
