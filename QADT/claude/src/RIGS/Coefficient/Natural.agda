{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- The natural numbers as coefficients (SPEC 3.1, L3).  A semiring:
-- negation is the identity, as in stdlib's fromCommutativeSemiring.
------------------------------------------------------------------------

module RIGS.Coefficient.Natural where

open import Data.Nat.Base using (ℕ; _+_; _*_)
open import Data.Nat.Properties
  using (_≟_; +-*-isCommutativeSemiring; m*n≡0⇒m≡0∨n≡0)
open import Function.Base using (id)
open import Relation.Binary.PropositionalEquality using (refl)

open import RIGS.Coefficient using (Coefficients)

ℕ-coefficients : Coefficients
ℕ-coefficients = record
  { Carrier = ℕ
  ; _+_ = _+_ ; _*_ = _*_ ; -_ = id ; 0# = 0 ; 1# = 1 ; _≟_ = _≟_
  ; isCommutativeSemiring = +-*-isCommutativeSemiring
  ; zero-product = λ x y → m*n≡0⇒m≡0∨n≡0 x
  ; 1≢0          = λ ()
  ; -‿0          = refl
  ; -‿≡0         = λ x eq → eq
  }
