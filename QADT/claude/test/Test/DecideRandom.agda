{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- Differential test of the whole procedure: the 20 random number-ring
-- instances of Test.Oracle.Random, decided by strongBasis and decide, are
-- compared with the oracle's lattice_member answers.
------------------------------------------------------------------------

module Test.DecideRandom where

open import Data.Bool.Base using (true; _∧_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import Test.Decide using (agrees)
open import Test.Oracle.Random

_ : agrees random0 ∧ agrees random1 ∧ agrees random2 ∧ agrees random3 ∧ agrees random4
  ∧ agrees random5 ∧ agrees random6 ∧ agrees random7 ∧ agrees random8 ∧ agrees random9
  ∧ agrees random10 ∧ agrees random11 ∧ agrees random12 ∧ agrees random13 ∧ agrees random14
  ∧ agrees random15 ∧ agrees random16 ∧ agrees random17 ∧ agrees random18 ∧ agrees random19 ≡ true
_ = refl
