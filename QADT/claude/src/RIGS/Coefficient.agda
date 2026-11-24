{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- Coefficient domains for polynomial normal forms (SPEC 3.1)
--
-- The normal form, its operations, evaluation and the identity checker
-- are parametrised by a record of this type, so that ℕ (a semiring) can
-- replace ℤ (a ring) without a redesign (L3).  Coefficients are syntax:
-- their equality is ≡ and it is decidable.  For a semiring, -_ is the
-- identity, as in stdlib's fromCommutativeSemiring.
--
-- The domain is required to have no zero divisors, so that multiplying
-- a canonical polynomial by a non-zero term needs no zero test per term.
-- ℤ and ℕ qualify.
------------------------------------------------------------------------

module RIGS.Coefficient where

open import Algebra.Bundles.Raw using (RawRing)
open import Algebra.Core using (Op₁; Op₂)
open import Algebra.Structures using (IsCommutativeSemiring)
open import Data.Sum.Base using (_⊎_)
open import Level using (0ℓ)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)

record Coefficients : Set₁ where
  infix  8 -_
  infixl 7 _*_
  infixl 6 _+_
  infix  4 _≟_
  field
    Carrier : Set
    _+_ _*_ : Op₂ Carrier
    -_      : Op₁ Carrier
    0# 1#   : Carrier
    _≟_     : DecidableEquality Carrier
    isCommutativeSemiring : IsCommutativeSemiring _≡_ _+_ _*_ 0# 1#
    zero-product : ∀ x y → x * y ≡ 0# → x ≡ 0# ⊎ y ≡ 0#
    1≢0          : 1# ≢ 0#
    -‿0          : - 0# ≡ 0#
    -‿≡0         : ∀ x → - x ≡ 0# → x ≡ 0#

  open IsCommutativeSemiring isCommutativeSemiring public
    hiding (refl; sym; trans; reflexive; isEquivalence; setoid)

  rawRing : RawRing 0ℓ 0ℓ
  rawRing = record
    { Carrier = Carrier ; _≈_ = _≡_ ; _+_ = _+_ ; _*_ = _*_ ; -_ = -_
    ; 0# = 0# ; 1# = 1# }
