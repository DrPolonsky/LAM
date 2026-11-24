{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- M6: the List interface of brief section 5 (RIGS.Solver.List)
--
-- The whole table of brief section 8 decided through _∈?⟨_⟩ on lists,
-- and certificates built with the closure lemmas accepted by the
-- independent checker.
------------------------------------------------------------------------

module Test.Interface where

open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_; not)
open import Data.Fin.Base using (zero)
open import Data.Integer.Base using (1ℤ)
open import Data.List.Base as List using (List; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.Vec.Base as Vec using (Vec)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Relation.Nullary.Decidable.Core using (isYes; from-yes)

open import RIGS.Solver.List
open import Test.Oracle.Acceptance

private
  variable
    n k s : ℕ

------------------------------------------------------------------------
-- The table, with lists of generators

agreesL : Case n k s → Bool
agreesL c = all (Case.queries c)
  where
  E : List (Poly _)
  E = List.map normalise (Vec.toList (Case.E c))
  all : List _ → Bool
  all []                    = true
  all ((p , expected) ∷ qs) =
    (if expected then isYes (normalise p ∈?⟨ E ⟩) else not (isYes (normalise p ∈?⟨ E ⟩))) ∧ all qs

_ : agreesL case1 ∧ agreesL case2 ∧ agreesL case3 ∧ agreesL case4
  ∧ agreesL case5 ∧ agreesL case6 ∧ agreesL case7 ∧ agreesL case8 ≡ true
_ = refl

------------------------------------------------------------------------
-- Closure: certificates composed from others are accepted by check

private
  x : Expr 1
  x = var zero

  E : List (Poly 1)
  E = List.map normalise (x :^ 2 :+ 1 ∷ x :+ 2 ∷ [])

  five : normalise 5 ∈⟨ E ⟩
  five = from-yes (normalise 5 ∈?⟨ E ⟩)

  -- x · 5 − (x + 2), from a decided certificate and a generator
  composed : normalise (x :* 5) +ₚ -ₚ normalise (x :+ 2) ∈⟨ E ⟩
  composed = ∈-+ (∈-· xₜ five) (∈-- (∈-gen (there (here refl))))
    where
    xₜ : Term 1
    xₜ = 1ℤ x^ (1 Vec.∷ Vec.[])

_ : isYes (check (normalise (4 :* x :- 2)) E (cofactors composed)) ≡ true
_ = refl

-- and a wrong claim is rejected with the same cofactors
_ : isYes (check (normalise (4 :* x)) E (cofactors composed)) ≡ false
_ = refl

-- the zero polynomial, with no cofactors at all: toVec pads with zeros
_ : isYes (check 0ₚ E (cofactors (∈-0 {E = E}))) ≡ true
_ = refl
