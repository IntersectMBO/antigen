{-# LANGUAGE RankNTypes #-}

module Test.AntiGen.Class (
  MonadAntiGen (..),
  annotate,
  reweigh,
  scaleWeight,
  discardBranch,
  guardBranch,
  (|!),
  (#!),
) where

import Control.Applicative (Alternative (..))
import Control.Monad.Except (ExceptT (..), mapExceptT, runExceptT)
import Control.Monad.Identity (IdentityT (..), mapIdentityT)
import qualified Control.Monad.RWS.Lazy as LazyRWS
import qualified Control.Monad.RWS.Strict as StrictRWS
import Control.Monad.Reader (ReaderT (..), mapReaderT)
import qualified Control.Monad.State.Lazy as Lazy
import qualified Control.Monad.State.Strict as Strict
import Control.Monad.Trans (MonadTrans (..))
import qualified Control.Monad.Trans.RWS.CPS as CPSRWS
import qualified Control.Monad.Trans.Writer.CPS as CPS
import qualified Control.Monad.Writer.Lazy as Lazy
import qualified Control.Monad.Writer.Strict as Strict
import Data.Text (Text)
import Test.AntiGen.Internal
import Test.QuickCheck.Gen (Gen)

class Monad m => MonadAntiGen m where
  liftAntiGen :: AntiGen a -> m a
  mapAntiGen :: (forall x. AntiGen x -> AntiGen x) -> m a -> m a

  -- | @branch l r@ runs @l@, and runs @r@ instead only if @l@ fails to
  -- generate a value (see 'discardBranch'). The decision points of a failed
  -- @l@ are discarded, so a zap can never land on them.
  --
  -- The choice is committed: once @l@ has succeeded, a failure later in the
  -- generator does not backtrack into @r@.
  --
  -- Only generation failures count. For example, in @ExceptT e m@ an @l@ that
  -- ends in @Left e@ has succeeded, so @r@ is not run.
  --
  -- Instances must run both sides from the same starting point (e.g. the same
  -- state for @StateT@), only evaluate @r@ if @l@ fails, and satisfy
  --
  -- @
  -- branch ('liftAntiGen' a) ('liftAntiGen' b) = 'liftAntiGen' (a '<|>' b)
  -- @
  branch :: m a -> m a -> m a

  -- | @sense m@ runs @m@ and also returns whether a decision point inside @m@
  -- was zapped.
  --
  -- Zaps before or after @m@ are not counted, and neither is a zap that was
  -- undone because it made the rest of the generator fail. When @sense@ blocks
  -- are nested, a zap is reported by every block it is inside of.
  --
  -- For example, a generator can return whether its value should be accepted:
  --
  -- @
  -- do
  --   (zapped, n) <- sense antiPositive
  --   pure (n, not zapped)
  -- @
  --
  -- Instances must run @m@ inside the base monad's @sense@, and satisfy
  --
  -- @
  -- sense ('liftAntiGen' a) = 'liftAntiGen' (sense a)
  -- @
  sense :: m a -> m (Bool, a)

annotate :: MonadAntiGen m => Text -> m a -> m a
annotate m = mapAntiGen $ withAnnotation m

scaleWeight :: MonadAntiGen m => (Float -> Float) -> m a -> m a
scaleWeight f = mapAntiGen $ withScaledWeight f

-- | Create a negatable generator by providing a positive and a negative
-- generator
(|!) :: MonadAntiGen m => Gen a -> Gen a -> m a
p |! n = liftAntiGen $ mkAntiGen p n

infixl 6 |!

instance MonadAntiGen AntiGen where
  liftAntiGen = id
  mapAntiGen f = f
  branch = (<|>)
  sense = withSensor

reweigh :: MonadAntiGen m => Float -> m a -> m a
reweigh w = scaleWeight $ const w

-- | Fail to generate a value. Inside a 'branch', the generator falls back to
-- the other side. Otherwise, generation fails: 'runAntiGen' and 'zapAntiGen'
-- discard the test case, and 'zapAntiGenResult' returns 'ZapInitFailed'. If
-- generation only fails after a zap, the zap attempt is recorded as
-- 'NoValidBranch' instead.
discardBranch :: MonadAntiGen m => m a
discardBranch = liftAntiGen empty

-- | Fail to generate a value (see 'discardBranch') unless the condition holds.
--
-- @
-- do
--   x <- gen
--   guardBranch (even x)
--   pure x
-- @
guardBranch :: MonadAntiGen m => Bool -> m ()
guardBranch True = pure ()
guardBranch False = discardBranch

-- | Postfix annotation operator. Annotates an 'AntiGen' with a label that
-- will be included in 'ZapResult' when this generator is zapped.
--
-- @
-- myGen = positive |! negative #! "sign"
-- @
(#!) :: MonadAntiGen m => m a -> Text -> m a
(#!) = flip annotate

infixl 5 #!

-- # MTL instances

instance MonadAntiGen m => MonadAntiGen (ExceptT e m) where
  liftAntiGen = lift . liftAntiGen
  mapAntiGen f = mapExceptT $ mapAntiGen f
  branch l r = ExceptT $ branch (runExceptT l) (runExceptT r)
  sense = mapExceptT (fmap sequence . sense)

instance MonadAntiGen m => MonadAntiGen (IdentityT m) where
  liftAntiGen = lift . liftAntiGen
  mapAntiGen f = mapIdentityT $ mapAntiGen f
  branch l r = IdentityT $ branch (runIdentityT l) (runIdentityT r)
  sense = mapIdentityT sense

instance MonadAntiGen m => MonadAntiGen (Lazy.StateT e m) where
  liftAntiGen = lift . liftAntiGen
  mapAntiGen f = Lazy.mapStateT $ mapAntiGen f
  branch l r = Lazy.StateT $ \s -> branch (Lazy.runStateT l s) (Lazy.runStateT r s)
  sense = Lazy.mapStateT (fmap (\(f, (a, e)) -> ((f, a), e)) . sense)

instance MonadAntiGen m => MonadAntiGen (Strict.StateT e m) where
  liftAntiGen = lift . liftAntiGen
  mapAntiGen f = Strict.mapStateT $ mapAntiGen f
  branch l r = Strict.StateT $ \s -> branch (Strict.runStateT l s) (Strict.runStateT r s)
  sense = Strict.mapStateT (fmap (\(f, (a, e)) -> ((f, a), e)) . sense)

instance (MonadAntiGen m, Monoid e) => MonadAntiGen (Lazy.WriterT e m) where
  liftAntiGen = lift . liftAntiGen
  mapAntiGen f = Lazy.mapWriterT $ mapAntiGen f
  branch l r = Lazy.WriterT $ branch (Lazy.runWriterT l) (Lazy.runWriterT r)
  sense = Lazy.mapWriterT (fmap (\(f, (a, e)) -> ((f, a), e)) . sense)

instance (MonadAntiGen m, Monoid e) => MonadAntiGen (Strict.WriterT e m) where
  liftAntiGen = lift . liftAntiGen
  mapAntiGen f = Strict.mapWriterT $ mapAntiGen f
  branch l r = Strict.WriterT $ branch (Strict.runWriterT l) (Strict.runWriterT r)
  sense = Strict.mapWriterT (fmap (\(f, (a, e)) -> ((f, a), e)) . sense)

instance (MonadAntiGen m, Monoid e) => MonadAntiGen (CPS.WriterT e m) where
  liftAntiGen = lift . liftAntiGen
  mapAntiGen f = CPS.mapWriterT $ mapAntiGen f
  branch l r = CPS.writerT $ branch (CPS.runWriterT l) (CPS.runWriterT r)
  sense = CPS.mapWriterT (fmap (\(f, (a, e)) -> ((f, a), e)) . sense)

instance MonadAntiGen m => MonadAntiGen (ReaderT e m) where
  liftAntiGen = lift . liftAntiGen
  mapAntiGen f = mapReaderT $ mapAntiGen f
  branch l r = ReaderT $ \e -> branch (runReaderT l e) (runReaderT r e)
  sense = mapReaderT sense

instance (MonadAntiGen m, Monoid w) => MonadAntiGen (LazyRWS.RWST r w s m) where
  liftAntiGen = lift . liftAntiGen
  mapAntiGen f = LazyRWS.mapRWST $ mapAntiGen f
  branch l r = LazyRWS.RWST $ \e s -> branch (LazyRWS.runRWST l e s) (LazyRWS.runRWST r e s)
  sense = LazyRWS.mapRWST (fmap (\(f, (a, s, w)) -> ((f, a), s, w)) . sense)

instance (MonadAntiGen m, Monoid w) => MonadAntiGen (StrictRWS.RWST r w s m) where
  liftAntiGen = lift . liftAntiGen
  mapAntiGen f = StrictRWS.mapRWST $ mapAntiGen f
  branch l r = StrictRWS.RWST $ \e s -> branch (StrictRWS.runRWST l e s) (StrictRWS.runRWST r e s)
  sense = StrictRWS.mapRWST (fmap (\(f, (a, s, w)) -> ((f, a), s, w)) . sense)

instance (MonadAntiGen m, Monoid w) => MonadAntiGen (CPSRWS.RWST r w s m) where
  liftAntiGen = lift . liftAntiGen
  mapAntiGen f = CPSRWS.mapRWST $ mapAntiGen f
  branch l r = CPSRWS.rwsT $ \e s -> branch (CPSRWS.runRWST l e s) (CPSRWS.runRWST r e s)
  sense = CPSRWS.mapRWST (fmap (\(f, (a, s, w)) -> ((f, a), s, w)) . sense)
