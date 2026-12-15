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
{-# LANGUAGE TupleSections #-}
{-# LANGUAGE UndecidableInstances #-}

module Test.AntiGen.Internal (
  AntiGen,
  ZapResult (..),
  ZapAttempt (..),
  ZapFailureReason (..),
  prettyZapResult,
  zapInitialValue,
  zapAttempts,
  zapLastValue,
  zapLastZap,
  successfulZapCount,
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
  withSensor,
) where

import Control.Applicative (Alternative (..), asum)
import Control.Monad.Free.Church (F (..), MonadFree (..))
import Control.Monad.Trans.Maybe (MaybeT (..))
import Data.Either (fromRight, isRight)
import Data.Foldable (toList)
import Data.Maybe (fromMaybe, isJust)
import Data.Sequence (Seq (..))
import qualified Data.Sequence as Seq
import Data.Text (Text)
import qualified Data.Text as T
#if MIN_VERSION_QuickCheck(2,18,0)
import System.Random (SplitGen (..))
#else
import System.Random (RandomGen (split))
#endif
import Test.QuickCheck (discard, getSize)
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
  Sensor :: AntiGen t -> ((Bool, t) -> next) -> AntiGenF next

instance Functor AntiGenF where
  fmap _ GenFailed = GenFailed
  fmap f (Branch l r c) = Branch l r $ f . c
  fmap f (DecisionPoint p n w c) = DecisionPoint p n w $ f . c
  fmap f (Annotate ann inner c) = Annotate ann inner $ f . c
  fmap f (Reweigh g inner c) = Reweigh g inner $ f . c
  fmap f (Sensor inner c) = Sensor inner $ f . c

newtype AntiGen a = AntiGen (F AntiGenF a)
  deriving (Functor, Applicative, Monad, MonadFree AntiGenF)

-- | Left-biased choice: @l <|> r@ runs @r@ only if @l@ itself fails. A failure
-- after @l@ succeeded does not backtrack into @r@.
instance Alternative AntiGen where
  empty = wrap GenFailed
  l <|> r = wrap $ Branch l r pure

mapGen :: (forall x. Gen x -> Gen x) -> AntiGen a -> AntiGen a
mapGen f (AntiGen (F m)) = m pure $ \case
  GenFailed -> wrap GenFailed
  Branch l r c -> wrap $ Branch (mapGen f l) (mapGen f r) c
  DecisionPoint pos neg w c -> wrap $ DecisionPoint (f pos) (f <$> neg) w c
  Annotate ann inner c -> wrap $ Annotate ann (mapGen f inner) c
  Reweigh g inner c -> wrap $ Reweigh g (mapGen f inner) c
  Sensor inner c -> wrap $ Sensor (mapGen f inner) c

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

withSensor :: AntiGen a -> AntiGen (Bool, a)
withSensor x = wrap $ Sensor x pure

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

newtype PartialGen a = PartialGen (MaybeT (F PartialGenF) a)
  deriving (Functor, Applicative, Monad, Alternative, MonadFree PartialGenF)

evalToPartial :: AntiGen a -> Gen (PartialGen a)
evalToPartial (AntiGen (F m)) = MkGen $ \qcGen sz ->
  m kp kf Seq.empty id False qcGen sz
  where
    kp :: a -> Seq Text -> (Float -> Float) -> Bool -> QCGen -> Int -> PartialGen a
    kp x _ _ _ _ _ = pure x

    kpFlag :: a -> Seq Text -> (Float -> Float) -> Bool -> QCGen -> Int -> PartialGen (Bool, a)
    kpFlag x _ _ y _ _ = pure (y, x)

    kf ::
      AntiGenF (Seq Text -> (Float -> Float) -> Bool -> QCGen -> Int -> PartialGen a) ->
      Seq Text ->
      (Float -> Float) ->
      Bool ->
      QCGen ->
      Int ->
      PartialGen a
    kf step path rw flag qcGen sz =
      let (qcGenInner, qcGenCont) = splitGen qcGen
       in case step of
            GenFailed -> empty
            Branch l r cont -> do
              let
                (qcGenLeft, qcGenRight) = splitGen qcGenInner
                evalBranch (AntiGen (F m')) gen = m' kpFlag kf path rw flag gen sz
                lRes = evalBranch l qcGenLeft
              (flag', t) <-
                if isJust (evalPartial lRes)
                  then lRes
                  else evalBranch r qcGenRight
              cont t path rw flag' qcGenCont sz
            DecisionPoint activeGen altGen w cont -> do
              wrap $
                PartialGenF
                  { dpValue = (False, unGen activeGen qcGenInner sz)
                  , dpActiveGen = (False,) <$> activeGen
                  , dpAlternativeGen = fmap (True,) <$> altGen
                  , dpAnnotation = path
                  , dpWeight = rw w
                  , dpContinuation = \(flag', v) -> cont v path rw (flag || flag') qcGenCont sz
                  }
            Annotate ann (AntiGen (F inner)) cont -> do
              (flag', t) <- inner kpFlag kf (path :|> ann) rw flag qcGenInner sz
              cont t path rw flag' qcGenCont sz
            Reweigh g (AntiGen (F inner)) cont -> do
              (flag', t) <- inner kpFlag kf path (rw . g) flag qcGenInner sz
              cont t path rw flag' qcGenCont sz
            Sensor (AntiGen (F inner)) cont -> do
              (flag', t) <- inner kpFlag kf path rw False qcGenInner sz
              cont (flag', t) path rw (flag || flag') qcGenCont sz

countDecisionPoints :: PartialGen a -> Int
countDecisionPoints (PartialGen (MaybeT (F m))) = m (const 0) $ \dp@PartialGenF {..} ->
  case dpAlternativeGen of
    Just _ -> succ $ continue dp
    Nothing -> continue dp

totalWeight :: PartialGen a -> Float
totalWeight (PartialGen (MaybeT (F m))) = m (const 0) $ \dp@PartialGenF {..} ->
  case dpAlternativeGen of
    Just _ -> continue dp + dpWeight
    Nothing -> continue dp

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
zapAttemptValue = either (const Nothing) Just . zapAttemptResult

data ZapResult a
  = -- | The value generated before zapping, followed by every zap attempt in
    -- the order it was made
    ZapResult a [ZapAttempt a]
  | -- | Generation failed before any zap was attempted
    ZapInitFailed
  deriving (Functor, Eq, Ord, Show)

zapInitialValue :: ZapResult a -> Maybe a
zapInitialValue (ZapResult x _) = Just x
zapInitialValue ZapInitFailed = Nothing

zapAttempts :: ZapResult a -> [ZapAttempt a]
zapAttempts (ZapResult _ as) = as
zapAttempts ZapInitFailed = []

zapLastValue :: ZapResult a -> Maybe a
zapLastValue res = zapLastZap res <|> zapInitialValue res

zapLastZap :: ZapResult a -> Maybe a
zapLastZap = asum . map zapAttemptValue . reverse . zapAttempts

successfulZapCount :: ZapResult a -> Int
successfulZapCount = length . filter (isRight . zapAttemptResult) . zapAttempts

-- | Pretty print every zap attempt in a ZapResult
prettyZapResult :: ZapResult a -> Text
prettyZapResult = \case
  ZapInitFailed -> T.unlines ["Generation failed before zapping"]
  ZapResult _ as -> T.unlines $ case as of
    [] -> ["No zaps"]
    _ -> "Zaps:" : zipWith prettyAttempt [1 ..] as
  where
    prettyAttempt :: Int -> ZapAttempt a -> Text
    prettyAttempt i ZapAttempt {..} =
      "  " <> T.pack (show i) <> ". " <> case (zapAttemptResult, zapAttemptAnnotation) of
        (Right _, []) -> "zapped: (no annotation)"
        (Right _, ann) -> "zapped: " <> prettyPath ann
        (Left reason, []) -> "failed: " <> T.pack (show reason)
        (Left reason, ann) -> "failed: " <> T.pack (show reason) <> " at " <> prettyPath ann

    prettyPath = T.intercalate "."

zapAt :: Float -> PartialGen a -> Gen (ZapAttempt (PartialGen a))
zapAt cutoffWeight (PartialGen (MaybeT (F m))) = MkGen $ \qcGen sz ->
  let (tree, outcome) = m kp (kf qcGen sz) $ Just cutoffWeight
   in ZapAttempt (tree <$ outcome) (fromRight [] outcome)
  where
    kp :: Maybe a -> Maybe Float -> (PartialGen a, Either ZapFailureReason [Text])
    kp (Just x) _ = (pure x, Left InsufficientDecisionPoints)
    kp Nothing _ = (empty, Left NoValidBranch)

    kf ::
      QCGen ->
      Int ->
      PartialGenF (Maybe Float -> (PartialGen a, Either ZapFailureReason [Text])) ->
      Maybe Float ->
      (PartialGen a, Either ZapFailureReason [Text])
    kf qcGen sz PartialGenF {..} mn =
      case dpAlternativeGen of
        Just altGen
          | Just n <- mn
          , n < dpWeight ->
              ( wrap $
                  PartialGenF
                    { dpValue = unGen altGen qcGen sz
                    , dpActiveGen = altGen
                    , dpAlternativeGen = Nothing
                    , dpContinuation = \v -> fst (dpContinuation v Nothing)
                    , ..
                    }
              , Right $ toList dpAnnotation
              )
        _ ->
          -- Preserve tree structure
          let n' = case dpAlternativeGen of
                Just _ -> (\x -> x - dpWeight) <$> mn
                Nothing -> mn
              restResult = dpContinuation dpValue n'
           in ( wrap $
                  PartialGenF
                    { dpContinuation = \v -> fst (dpContinuation v n')
                    , ..
                    }
              , snd restResult
              )

zap :: PartialGen a -> Gen (ZapAttempt (PartialGen a))
zap p =
  let w = totalWeight p
   in if w == 0
        then pure $ ZapAttempt (Left InsufficientDecisionPoints) mempty
        else (`zapAt` p) =<< choose (0, w)

zapNTimes :: Int -> PartialGen a -> Gen [ZapAttempt a]
zapNTimes n x
  | n <= 0 = pure []
  | otherwise = do
      ZapAttempt res ann <- zap x
      let (res', next) = case res of
            Left reason -> (Left reason, x)
            Right x' -> case evalPartial x' of
              Just v -> (Right v, x')
              Nothing -> (Left NoValidBranch, x)
          attempt = ZapAttempt res' ann
      case res' of
        Left InsufficientDecisionPoints -> pure [attempt]
        _ -> (attempt :) <$> zapNTimes (pred n) next

evalPartial :: PartialGen a -> Maybe a
evalPartial (PartialGen (MaybeT (F m))) = m id continue

-- | Create a negative generator from an `AntiGen` by introducing at most
-- `n` mistakes. If there are no negatable generators in the `AntiGen`, it will
-- return a positive generator. Also if the number of negatable generators in
-- the `AntiGen` is lower than `n`, then the number of negations will be less
-- than `n`. If the generator fails before any zaps, the test case is
-- discarded.
--
-- A zap is undone if it makes the rest of the generator fail. If every zap is
-- undone, the result is the original positive value. If the test needs a
-- negative value, use `zapAntiGenResult` and check `successfulZapCount`.
zapAntiGen :: Int -> AntiGen a -> Gen a
zapAntiGen n = fmap (fromMaybe discard . zapLastValue) . zapAntiGenResult n

-- | Create a negative generator from an `AntiGen` by introducing at most
-- `n` mistakes.
zapAntiGenResult :: Int -> AntiGen a -> Gen (ZapResult a)
zapAntiGenResult n gen = do
  tree <- evalToPartial gen
  case evalPartial tree of
    Just v -> ZapResult v <$> zapNTimes n tree
    Nothing -> pure ZapInitFailed

-- | Create a positive generator from the provided `AntiGen`. If the generator
-- fails, the test case is discarded.
runAntiGen :: AntiGen a -> Gen a
runAntiGen ag = fromMaybe discard . evalPartial <$> evalToPartial ag
