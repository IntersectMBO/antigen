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
  ZapAttempt (..),
  ZapFailureReason (..),
  PartialGen (..),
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
) where

import Control.Monad.Free.Church (F (..), MonadFree (..), fromF)
import Data.Sequence (Seq (..))
import qualified Data.Sequence as Seq
import Data.Text (Text)
import qualified Data.Text as T
#if MIN_VERSION_QuickCheck(2,18,0)
import System.Random (SplitGen (..))
#else
import System.Random (RandomGen (split))
#endif
import Control.Applicative (Alternative (..), asum)
import Control.Monad.Free (Free (..))
import Data.Either (fromRight, isRight)
import Data.Foldable (toList)
import Data.Maybe (fromMaybe)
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

instance Functor AntiGenF where
  fmap _ GenFailed = GenFailed
  fmap f (Branch l r c) = Branch l r $ f . c
  fmap f (DecisionPoint p n w c) = DecisionPoint p n w $ f . c
  fmap f (Annotate ann inner c) = Annotate ann inner $ f . c
  fmap f (Reweigh g inner c) = Reweigh g inner $ f . c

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

data PartialGenF next
  = PartialGenFail
  | PartialGenNode (GenNode next)
  deriving (Functor)

-- | A decision point, with the value it generated
data GenNode next where
  GenNode ::
    { dpValue :: t
    , dpActiveGen :: Gen t
    , dpAlternativeGen :: Maybe (Gen t)
    , dpAnnotation :: Seq Text
    , dpWeight :: Float
    , dpContinuation :: t -> next
    } ->
    GenNode next

instance Functor GenNode where
  fmap f (GenNode v p n a w c) = GenNode v p n a w $ f . c

newtype PartialGen a = PartialGen {unPartialGen :: F PartialGenF a}
  deriving (Functor, Applicative, Monad, MonadFree PartialGenF)

evalToPartial :: AntiGen a -> Gen (PartialGen a)
evalToPartial (AntiGen (F m)) = MkGen $ \qcGen sz ->
  m kp kf Seq.empty id qcGen sz
  where
    branchSucceeds (PartialGen (F f)) = f (const True) $ \case
      PartialGenNode GenNode {..} -> dpContinuation dpValue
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
              wrap . PartialGenNode $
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
  Free (PartialGenNode GenNode {..})
    | Just _ <- dpAlternativeGen -> succ $ countDecisionPoints $ dpContinuation dpValue
    | otherwise -> countDecisionPoints $ dpContinuation dpValue
  Free PartialGenFail -> 0

totalWeight :: Free PartialGenF a -> Float
totalWeight (Pure _) = 0
totalWeight (Free m) = case m of
  PartialGenFail -> 0
  PartialGenNode GenNode {..} ->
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
  = -- | The value generated before zapping, followed by every zap attempt in
    -- the order it was made
    ZapResult a [ZapAttempt a]
  | -- | Generation failed before any zap was attempted
    ZapInitFailed
  deriving (Functor, Eq, Ord, Show)

zapInitialValue :: ZapResult a -> Maybe a
zapInitialValue (ZapResult x _) = Just x
zapInitialValue ZapInitFailed = Nothing

-- | Every zap attempt in the order it was made, including the ones that
-- failed. Empty if generation failed before zapping.
zapAttempts :: ZapResult a -> [ZapAttempt a]
zapAttempts (ZapResult _ as) = as
zapAttempts ZapInitFailed = []

zapLastValue :: ZapResult a -> Maybe a
zapLastValue res = zapLastZap res <|> zapInitialValue res

zapLastZap :: ZapResult a -> Maybe a
zapLastZap = \case
  ZapInitFailed -> Nothing
  ZapResult _ as -> asum [zapAttemptValue a | a <- reverse as]

successfulZapCount :: ZapResult a -> Int
successfulZapCount = \case
  ZapInitFailed -> 0
  ZapResult _ as -> go as
  where
    go [] = 0
    go (ZapAttempt res _ : t)
      | isRight res = succ $ go t
      | otherwise = go t

-- | Pretty print a ZapResult, listing every zap attempt in the order it was
-- made, including the ones that failed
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

zapAt :: Float -> Free PartialGenF a -> Gen (ZapAttempt (Free PartialGenF a))
zapAt cutoffWeight m = MkGen $ \qcGen sz ->
  let (tree, outcome) = go qcGen sz cutoffWeight m
   in ZapAttempt (tree <$ outcome) (fromRight [] outcome)
  where
    -- Returns the zapped tree and, separately, whether the zap point was found
    -- along with its annotation. The tree must not depend on the outcome:
    -- every node's continuation replays the zap, so if building a node required
    -- walking to the zap point first, evaluating the tree would be quadratic.
    go ::
      QCGen ->
      Int ->
      Float ->
      Free PartialGenF a ->
      (Free PartialGenF a, Either ZapFailureReason [Text])
    go qcGen sz cutoff = \case
      t@(Pure _) -> (t, Left InsufficientDecisionPoints)
      t@(Free PartialGenFail) -> (t, Left NoValidBranch)
      Free (PartialGenNode GenNode {..})
        | Just altGen <- dpAlternativeGen
        , cutoff < dpWeight ->
            ( Free . PartialGenNode $
                GenNode
                  { dpValue = unGen altGen qcGen sz
                  , dpActiveGen = altGen
                  , dpAlternativeGen = Nothing
                  , ..
                  }
            , Right $ toList dpAnnotation
            )
        | otherwise ->
            let cutoff' = case dpAlternativeGen of
                  Just _ -> cutoff - dpWeight
                  Nothing -> cutoff
                -- A later zap further up can feed this node a different value,
                -- which regenerates the subtree, so the zap is replayed on it
                zapRest = go qcGen sz cutoff' . dpContinuation
             in ( Free (PartialGenNode GenNode {dpContinuation = fst . zapRest, ..})
                , snd $ zapRest dpValue
                )

zap :: Free PartialGenF a -> Gen (ZapAttempt (Free PartialGenF a))
zap p =
  let w = totalWeight p
   in if w == 0
        then pure $ ZapAttempt (Left InsufficientDecisionPoints) mempty
        else (`zapAt` p) =<< choose (0, w)

-- | Zap the tree `n` times, recording every attempt in order. A failed attempt
-- leaves the tree as it was, so the next attempt starts from the last tree that
-- still produced a value. Zapping stops after an attempt that finds no
-- decision point to zap.
zapNTimes :: Int -> Free PartialGenF a -> Gen [ZapAttempt a]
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

evalPartial :: Free PartialGenF a -> Maybe a
evalPartial = \case
  Pure x -> Just x
  Free PartialGenFail -> Nothing
  Free (PartialGenNode GenNode {..}) -> evalPartial $ dpContinuation dpValue

-- | Create a negative generator from an `AntiGen` by introducing at most
-- `n` mistakes. If there are no negatable generators in the `AntiGen`, it will
-- return a positive generator. Also if the number of negatable generators in
-- the `AntiGen` is lower than `n`, then the number of negations will be less
-- than `n`. If the generator fails before any zaps, the test case is
-- discarded.
--
-- A zap is rejected and undone if the zapped value makes the rest of the
-- generator fail, for example when a later @guardBranch@ or @commitSuchThat@
-- predicate no longer holds. If every zap is rejected, the result is the
-- original positive value, so the test receives a valid input. If the test
-- needs a negative value, use `zapAntiGenResult` and check
-- `successfulZapCount`.
zapAntiGen :: Int -> AntiGen a -> Gen a
zapAntiGen n = fmap (fromMaybe discard . zapLastValue) . zapAntiGenResult n

-- | Attempt to create a negative generator from an `AntiGen` by zapping the
-- tree `n` times. Stops early once there is nothing left to zap.
zapAntiGenResult :: Int -> AntiGen a -> Gen (ZapResult a)
zapAntiGenResult n gen = do
  tree <- fromF . unPartialGen <$> evalToPartial gen
  case evalPartial tree of
    Just v -> ZapResult v <$> zapNTimes n tree
    Nothing -> pure ZapInitFailed

-- | Create a positive generator from the provided `AntiGen`. If the generator
-- fails, the test case is discarded.
runAntiGen :: AntiGen a -> Gen a
runAntiGen ag = fromMaybe discard . evalPartial . fromF . unPartialGen <$> evalToPartial ag
