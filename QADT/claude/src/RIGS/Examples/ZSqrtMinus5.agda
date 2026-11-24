{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- Example: ℤ[√−5], the README example (row 4 of the table in brief
-- section 8)
--
-- ℤ[√−5] is ℤ[x]/(x² + 5), with x standing for √−5.  The ideal
-- 𝔭 = (2, 1 + √−5) is not principal, and 𝔭² = (4, 2 + 2√−5, (1 + √−5)²).
-- An ideal of ℤ[√−5] given by generators is the ideal of ℤ[x] generated
-- by them together with x² + 5, so membership in 𝔭² is membership in
--
--   ⟨ x² + 5, 4, 2x + 2, x² + 2x + 1 ⟩  ⊆  ℤ[x].
--
-- The solver shows 2 ∈ 𝔭², with cofactors, and 1 + √−5 ∉ 𝔭², with a
-- refutation.  Every check below runs when Agda type-checks this module.
------------------------------------------------------------------------

module RIGS.Examples.ZSqrtMinus5 where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (zero)
open import Data.List.Base as List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Vec.Base as Vec using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable.Core using (from-yes; from-no)
open import Relation.Nullary.Negation.Core using (¬_)

open import RIGS.Solver.List

x : Expr 1
x = var zero

-- the generators of 𝔭², as expressions and as polynomials
𝔭²ₑ : List (Expr 1)
𝔭²ₑ = x :^ 2 :+ 5 ∷ 4 ∷ 2 :* x :+ 2 ∷ x :^ 2 :+ 2 :* x :+ 1 ∷ []

𝔭² : List (Poly 1)
𝔭² = List.map normalise 𝔭²ₑ

------------------------------------------------------------------------
-- 2 ∈ 𝔭²

two∈𝔭² : normalise 2 ∈⟨ 𝔭² ⟩
two∈𝔭² = from-yes (normalise 2 ∈?⟨ 𝔭² ⟩)

-- the cofactors the solver extracts:
--   2 = 1·(x² + 5) − 1·4 + 1·(2x + 2) − 1·(x² + 2x + 1)
_ : cofactors two∈𝔭² ≡ List.map normalise (1 ∷ -1 ∷ 1 ∷ -1 ∷ [])
_ = refl

------------------------------------------------------------------------
-- 1 + √−5 ∉ 𝔭²

1+√−5∉𝔭² : ¬ (normalise (1 :+ x) ∈⟨ 𝔭² ⟩)
1+√−5∉𝔭² = from-no (normalise (1 :+ x) ∈?⟨ 𝔭² ⟩)

-- The refutation behind it.  The solver computes this strong Gröbner
-- basis of 𝔭², each element with its cofactors over the generators:
_ : StrongBasis.basis (strongBasis 𝔭²)
  ≡ Vec.map normalise (x :^ 2 :+ 5 ∷ 4 ∷ 2 :* x :+ 2 ∷ x :^ 2 :+ 2 :* x :+ 1 ∷ 6 ∷ 2 ∷ [])
_ = refl

-- The leading terms are x², 4, 2x, x², 6 and 2.  None of them strongly
-- divides the leading term x of x + 1 (a coefficient would have to
-- divide 1), so dividing x + 1 by the basis leaves x + 1 itself.  By
-- Theorem C the basis is strong: every non-zero element of the ideal
-- has a leading term that some leading term of the basis strongly
-- divides.  So x + 1 is not in the ideal.

------------------------------------------------------------------------
-- What the certificate means, in every commutative ring (L2): if
-- s² + 5, 4, 2s + 2 and s² + 2s + 1 all vanish, then 2 = 0.

module _ {c ℓ} (R : CommutativeRing c ℓ) where

  open CommutativeRing R using (Carrier; _≈_; 0#)

  two≈0 : ∀ (s : Carrier) → (∀ {q} → q ∈ 𝔭²ₑ → ⟦_⟧ₑ R q (s ∷ []) ≈ 0#) → ⟦_⟧ₑ R 2 (s ∷ []) ≈ 0#
  two≈0 s = soundₑ R 2 𝔭²ₑ two∈𝔭² (s ∷ [])
