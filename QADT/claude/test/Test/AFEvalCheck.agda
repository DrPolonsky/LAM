{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- Regression tests for Test.AFEval, sized to check in seconds.
-- The unpadded proof in two dimensions is exercised only on a tiny
-- run: forcing it is exponential (see STATUS.md, measurements).
------------------------------------------------------------------------

module Test.AFEvalCheck where

open import Data.Nat.Base using (suc; _*_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Test.AFEval

-- unpadded
_ : Countdown₁.run 1000 (Countdown₁.wf 1000) ≡ 1000
_ = refl

_ : Countdown₂.run 2 (2 , 0) (Countdown₂.wf 2 (2 , 0)) ≡ 2 * suc 2
_ = refl

-- padded
_ : Countdown₁.run 1000 (Countdown₁.wf′ 1000) ≡ 1000
_ = refl

_ : Countdown₂.run 30 (30 , 0) (Countdown₂.wf′ 30 (30 , 0)) ≡ 30 * suc 30
_ = refl
