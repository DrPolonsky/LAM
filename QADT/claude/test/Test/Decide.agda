{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- M4: every row of brief section 8 decided inside Agda.
--
-- basisFuel computes a strong Gröbner basis of E with cofactors
-- (brief 4.4, fuel-bounded); decide answers each query with a
-- certificate over E or a refutation.  agrees c checks that every
-- answer matches the table; it is evaluated by refl.
------------------------------------------------------------------------

module Test.Decide where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_; not)
open import Data.List.Base as List using (List; []; _∷_)
open import Data.Fin.Base using (zero)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′; from-just)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.Vec.Base as Vec using (Vec)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Relation.Nullary.Decidable.Core using (isYes; from-yes; from-no)
open import Relation.Nullary.Negation.Core using (¬_)

open import RIGS.Solver
open import Test.Oracle.Acceptance

private
  variable
    n k s : ℕ

Eₚ : Case n k s → Vec (Poly n) k
Eₚ c = Vec.map normalise (Case.E c)

fuel : ℕ
fuel = 50

agrees : Case n k s → Bool
agrees c = maybe′ answers false (basisFuel (Eₚ c) fuel)
  where
  answers : StrongBasis (Eₚ c) → Bool
  answers sb = all (Case.queries c)
    where
    all : List _ → Bool
    all []                    = true
    all ((p , expected) ∷ qs) =
      (if expected then isYes (decide (Eₚ c) sb (normalise p)) else not (isYes (decide (Eₚ c) sb (normalise p))))
      ∧ all qs

------------------------------------------------------------------------
-- The table

_ : agrees case1 ∧ agrees case2 ∧ agrees case3 ∧ agrees case4
  ∧ agrees case5 ∧ agrees case6 ∧ agrees case7 ∧ agrees case8 ≡ true
_ = refl

-- not vacuous: a false expectation is caught (x − 1 ∉ the ideal of case 8)
_ : agrees (record case8 { queries = (var zero :- 1 , true) ∷ [] }) ≡ false
_ = refl

------------------------------------------------------------------------
-- Answers as theorems: ℤ[√−5] with 𝔭² = (x² + 5, 4, 2x + 2, x² + 2x + 1)

private
  sb4 : StrongBasis (Eₚ case4)
  sb4 = from-just (basisFuel (Eₚ case4) fuel)

  x : Expr 1
  x = var zero

-- 2 ∈ 𝔭², with cofactors found by the algorithm
two∈𝔭² : normalise 2 ∈⟨ Eₚ case4 ⟩
two∈𝔭² = from-yes (decide (Eₚ case4) sb4 (normalise 2))

-- 1 + √−5 ∉ 𝔭²
1+√−5∉𝔭² : ¬ (normalise (x :+ 1) ∈⟨ Eₚ case4 ⟩)
1+√−5∉𝔭² = from-no (decide (Eₚ case4) sb4 (normalise (x :+ 1)))
