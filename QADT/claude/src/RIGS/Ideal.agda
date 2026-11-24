{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- Ideals and membership certificates (SPEC 7)
--
--   comb cs E      = Σᵢ cs[i] * E[i]
--   p ∈⟨ E ⟩       cofactors as data (L1), with p ≡ comb cofactors E
--   check, certify the certificate checker: a "yes" is checked by
--                  normalising one identity, however the cofactors were
--                  found
--   combine, sound the semantics in any almost commutative ring (L2)
------------------------------------------------------------------------

open import RIGS.Coefficient using (Coefficients)
open import RIGS.Monomial.Order using (MonomialOrder)

module RIGS.Ideal
  (K : Coefficients) (ord : ∀ {n} → MonomialOrder n) where

open import Algebra.Solver.Ring.AlmostCommutativeRing
  using (AlmostCommutativeRing; _-Raw-AlmostCommutative⟶_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Relation.Nullary.Decidable.Core using (Dec; True; toWitness)

open import RIGS.Polynomial.Base K ord

private
  variable
    n k : ℕ

------------------------------------------------------------------------
-- Combinations and certificates

comb : Vec (Poly n) k → Vec (Poly n) k → Poly n
comb []       []       = 0ₚ
comb (c ∷ cs) (e ∷ es) = c *ₚ e +ₚ comb cs es

infix 4 _∈⟨_⟩

record _∈⟨_⟩ (p : Poly n) (E : Vec (Poly n) k) : Set where
  constructor certificate
  field
    cofactors : Vec (Poly n) k
    equation  : p ≡ comb cofactors E

open _∈⟨_⟩ public

-- the certificate checker
check : (p : Poly n) (E : Vec (Poly n) k) (cs : Vec (Poly n) k) → Dec (p ≡ comb cs E)
check p E cs = p ≟ₚ comb cs E

certify : (p : Poly n) (E : Vec (Poly n) k) (cs : Vec (Poly n) k)
        → {ok : True (check p E cs)} → p ∈⟨ E ⟩
certify p E cs {ok} = certificate cs (toWitness ok)

------------------------------------------------------------------------
-- Semantics in an almost commutative ring R, through a coefficient
-- morphism φ.  For integer coefficients and a commutative ring R these
-- are instantiated in RIGS.Solver with fromCommutativeRing R and ℤ⟶ R.

module Semantics {r ℓ} (R : AlmostCommutativeRing r ℓ)
                 (φ : Coefficients.rawRing K -Raw-AlmostCommutative⟶ R) where

  open AlmostCommutativeRing R hiding (zero)
  open import RIGS.Polynomial.Eval K ord R φ
  open import Relation.Binary.Reasoning.Setoid setoid

  -- Σᵢ ⟦ cs[i] ⟧ ρ * ⟦ E[i] ⟧ ρ
  Σ⟦_⊗_⟧ : Vec (Poly n) k → Vec (Poly n) k → Env n → Carrier
  Σ⟦ []     ⊗ []     ⟧ ρ = 0#
  Σ⟦ c ∷ cs ⊗ e ∷ es ⟧ ρ = ⟦ c ⟧ ρ * ⟦ e ⟧ ρ + Σ⟦ cs ⊗ es ⟧ ρ

  ⟦comb⟧ : ∀ (cs E : Vec (Poly n) k) ρ → ⟦ comb cs E ⟧ ρ ≈ Σ⟦ cs ⊗ E ⟧ ρ
  ⟦comb⟧ []       []       ρ = refl
  ⟦comb⟧ (c ∷ cs) (e ∷ es) ρ = begin
    ⟦ c *ₚ e +ₚ comb cs es ⟧ ρ        ≈⟨ ⟦+⟧ (c *ₚ e) (comb cs es) ρ ⟩
    ⟦ c *ₚ e ⟧ ρ + ⟦ comb cs es ⟧ ρ   ≈⟨ +-cong (⟦*⟧ c e ρ) (⟦comb⟧ cs es ρ) ⟩
    ⟦ c ⟧ ρ * ⟦ e ⟧ ρ + Σ⟦ cs ⊗ es ⟧ ρ ∎

  combine : ∀ {p : Poly n} {E : Vec (Poly n) k} (m : p ∈⟨ E ⟩) ρ
          → ⟦ p ⟧ ρ ≈ Σ⟦ cofactors m ⊗ E ⟧ ρ
  combine {p = p} {E} m ρ = begin
    ⟦ p ⟧ ρ                    ≈⟨ ⟦⟧-cong (equation m) ρ ⟩
    ⟦ comb (cofactors m) E ⟧ ρ ≈⟨ ⟦comb⟧ (cofactors m) E ρ ⟩
    Σ⟦ cofactors m ⊗ E ⟧ ρ     ∎

  Σ-zero : ∀ (cs E : Vec (Poly n) k) ρ → (∀ i → ⟦ lookup E i ⟧ ρ ≈ 0#)
         → Σ⟦ cs ⊗ E ⟧ ρ ≈ 0#
  Σ-zero []       []       ρ E≈0 = refl
  Σ-zero (c ∷ cs) (e ∷ es) ρ E≈0 = begin
    ⟦ c ⟧ ρ * ⟦ e ⟧ ρ + Σ⟦ cs ⊗ es ⟧ ρ ≈⟨ +-cong (*-congˡ (E≈0 zero)) (Σ-zero cs es ρ (λ i → E≈0 (suc i))) ⟩
    ⟦ c ⟧ ρ * 0# + 0#                  ≈⟨ +-identityʳ _ ⟩
    ⟦ c ⟧ ρ * 0#                       ≈⟨ zeroʳ _ ⟩
    0#                                 ∎

  -- E ⊨ p = 0: every model of E satisfies p = 0
  sound : ∀ {p : Poly n} {E : Vec (Poly n) k} → p ∈⟨ E ⟩
        → ∀ ρ → (∀ i → ⟦ lookup E i ⟧ ρ ≈ 0#) → ⟦ p ⟧ ρ ≈ 0#
  sound {E = E} m ρ E≈0 = trans (combine m ρ) (Σ-zero (cofactors m) E ρ E≈0)
