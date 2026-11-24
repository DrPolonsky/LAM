{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- The integers as coefficients (SPEC 3.1), and the Euclidean facts the
-- Gröbner theory uses (SPEC 3.2, D3), so that ℤ is used through this
-- module only.  Divisibility (M2) is stdlib's signed divisibility, whose
-- proofs carry the exact quotient.  gcd and Bézout follow in M3.
------------------------------------------------------------------------

module RIGS.Coefficient.Integer where

open import Data.Integer.Base using (ℤ; _+_; _*_; -_; 0ℤ; 1ℤ)
open import Data.Integer.Properties
  using (_≟_; +-*-isCommutativeSemiring; i*j≡0⇒i≡0∨j≡0; neg-injective)
open import Relation.Binary.PropositionalEquality using (refl)

open import RIGS.Coefficient using (Coefficients)

-- divisibility: k ∣ z is a record with the quotient q and z ≡ q * k
open import Data.Integer.Divisibility.Signed public
  using (_∣_; divides; quotient; _∣?_)

ℤ-coefficients : Coefficients
ℤ-coefficients = record
  { Carrier = ℤ
  ; _+_ = _+_ ; _*_ = _*_ ; -_ = -_ ; 0# = 0ℤ ; 1# = 1ℤ ; _≟_ = _≟_
  ; isCommutativeSemiring = +-*-isCommutativeSemiring
  ; zero-product = λ x y → i*j≡0⇒i≡0∨j≡0 x
  ; 1≢0          = λ ()
  ; -‿0          = refl
  ; -‿≡0         = λ x eq → neg-injective {x} {0ℤ} eq
  }
