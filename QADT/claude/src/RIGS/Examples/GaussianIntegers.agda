{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- Example: the Gaussian integers (row 1 of the table in brief section 8)
--
-- ℤ[i] is ℤ[x]/(x² + 1), with x standing for i.  The ideal (2 + i) of
-- ℤ[i] has index 5, its norm.  Membership in it is membership in
--
--   ⟨ x² + 1, x + 2 ⟩  ⊆  ℤ[x].
--
-- 5 and 1 + 3i are in the ideal; 3 is not.
------------------------------------------------------------------------

module RIGS.Examples.GaussianIntegers where

open import Data.Fin.Base using (zero)
open import Data.List.Base as List using (List; []; _∷_)
open import Data.Vec.Base as Vec using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable.Core using (from-yes; from-no)
open import Relation.Nullary.Negation.Core using (¬_)

open import RIGS.Solver.List

x : Expr 1
x = var zero

⟨2+i⟩ : List (Poly 1)
⟨2+i⟩ = List.map normalise (x :^ 2 :+ 1 ∷ x :+ 2 ∷ [])

-- 5 = 1·(x² + 1) + (2 − x)·(x + 2)
five∈ : normalise 5 ∈⟨ ⟨2+i⟩ ⟩
five∈ = from-yes (normalise 5 ∈?⟨ ⟨2+i⟩ ⟩)

_ : cofactors five∈ ≡ List.map normalise (1 ∷ 2 :- x ∷ [])
_ = refl

-- 1 + 3i = −1·(x² + 1) + (x + 1)·(x + 2)
1+3i∈ : normalise (1 :+ 3 :* x) ∈⟨ ⟨2+i⟩ ⟩
1+3i∈ = from-yes (normalise (1 :+ 3 :* x) ∈?⟨ ⟨2+i⟩ ⟩)

_ : cofactors 1+3i∈ ≡ List.map normalise (-1 ∷ x :+ 1 ∷ [])
_ = refl

-- 3 ∉ (2 + i): the strong basis is x² + 1, x + 2, 5, and no leading
-- term of it strongly divides 3
three∉ : ¬ (normalise 3 ∈⟨ ⟨2+i⟩ ⟩)
three∉ = from-no (normalise 3 ∈?⟨ ⟨2+i⟩ ⟩)

_ : StrongBasis.basis (strongBasis ⟨2+i⟩) ≡ Vec.map normalise (x :^ 2 :+ 1 ∷ x :+ 2 ∷ 5 ∷ [])
_ = refl
