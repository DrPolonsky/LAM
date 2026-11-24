{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- Differential test of division: random number-ring instances
-- (tools/gen_tests.py --random 20 --seed 20261124).  The expected answers
-- come from the oracle's lattice_member, which uses no Gröbner theory.
------------------------------------------------------------------------

module Test.DivisionRandom where

open import Data.Bool.Base using (_∧_; true)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import Test.Division using (cofactorsOK; divisionOK)
open import Test.Oracle.Random

_ : cofactorsOK random0 ∧ cofactorsOK random1 ∧ cofactorsOK random2 ∧ cofactorsOK random3
  ∧ cofactorsOK random4 ∧ cofactorsOK random5 ∧ cofactorsOK random6 ∧ cofactorsOK random7
  ∧ cofactorsOK random8 ∧ cofactorsOK random9 ∧ cofactorsOK random10 ∧ cofactorsOK random11
  ∧ cofactorsOK random12 ∧ cofactorsOK random13 ∧ cofactorsOK random14 ∧ cofactorsOK random15
  ∧ cofactorsOK random16 ∧ cofactorsOK random17 ∧ cofactorsOK random18 ∧ cofactorsOK random19 ≡ true
_ = refl

_ : divisionOK random0 ∧ divisionOK random1 ∧ divisionOK random2 ∧ divisionOK random3
  ∧ divisionOK random4 ∧ divisionOK random5 ∧ divisionOK random6 ∧ divisionOK random7
  ∧ divisionOK random8 ∧ divisionOK random9 ∧ divisionOK random10 ∧ divisionOK random11
  ∧ divisionOK random12 ∧ divisionOK random13 ∧ divisionOK random14 ∧ divisionOK random15
  ∧ divisionOK random16 ∧ divisionOK random17 ∧ divisionOK random18 ∧ divisionOK random19 ≡ true
_ = refl
