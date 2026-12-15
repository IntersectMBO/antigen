# Revision history for antigen

## 0.6.0.0

* Add `MonadGen m` constraint to `faultyNumRange`
* Add `branch` to `MonadAntiGen`
* Add `sense` to `MonadAntiGen`
* Add `Alternative` instance for `AntiGen`
* Add `discardBranch`, `guardBranch`, `commitSuchThat` and `commitSuchThatMaybe`
* `runAntiGen` and `zapAntiGen` discard the test case if generation fails
* Rework `ZapResult` to record every zap attempt
* Add `zapInitialValue`, `zapAttempts`, `zapLastValue`, `zapLastZap` and
  `successfulZapCount`

## 0.5.0.0

* Add `Test.AntiGen.Class`
* Add `MonadAntiGen`
* Make all the helper functions work with abstract monads instead of `AntiGen`

## 0.4.0.0

* Add `antiSamePair`
* Add `faultyNumRange`
* Add hierarchical annotations with `withAnnotation` and `(#!)`
* Add `ZapResult` with annotation tracking
* Add `zapAntiGenResult` to get full zap metadata
* Add `prettyZapResult` for displaying zap results
* Add weighted decision points with `scaleWeight` and `reweigh`
* Add `replicateMNorm` for normalized list generation
* Remove `tryZapAntiGen` (use `zapAntiGenResult` instead)

## 0.3.1.0

* Add `tryZapAntiGen`

## 0.3.0.0

* Rename `fickle*` to `faulty*`
* Add `antiJust`, `antiNonEmpty`, `antiDistinctPair`

## 0.2.0.0

* Rename `antiNum` and `antiBool` to `fickleNum` and `fickleBool`
* Rename `antiTry` and `antiTryGen` to `fickleTry` and `fickleTryGen`

## 0.1.2.0

* Fixed `sized` and `resize` implementations for `AntiGen`
* Added utility functions:
  - `(||!)`
  - `antiNum`
  - `antiBool`
  - `antiChoose`
  - `antiChooseBounded`
  - `antiTry`
  - `antiTryGen`
  - `antiPositive`
  - `antiNonPositive`
  - `antiNegative`
  - `antiNonNegative`

## 0.1.0.0

* First version. Released on an unsuspecting world.
