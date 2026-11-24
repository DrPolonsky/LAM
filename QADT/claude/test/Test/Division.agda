{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- M2 demonstration: division of the queries of brief section 8 by the
-- oracle's strong bases.  For each case:
--
--   * every basis element is a combination of E with the oracle's
--     cofactors (the certificate checker of M1);
--   * dividing each query by the basis leaves remainder 0 exactly when
--     the expected answer is "in".
--
-- Both are Boolean checks evaluated by refl.  That a zero remainder
-- proves membership is the division equation; that a non-zero one
-- refutes it needs Theorem C (M3).
------------------------------------------------------------------------

module Test.Division where

open import Data.Bool.Base using (Bool; true; false; _∧_; not; if_then_else_)
open import Data.List.Base as List using (List; []; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.Vec.Base as Vec using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Relation.Nullary.Decidable.Core using (isYes)

open import RIGS.Solver
open import RIGS.Monomial.Lex using (lex)
open import RIGS.Reduction (lex _) using (divide; DivisionBelow)
open import Test.Oracle.Acceptance

private
  variable
    n k s : ℕ

isZero : Poly n → Bool
isZero p = List.null (terms p)

remainderOf : Vec (Poly n) s → Poly n → Poly n
remainderOf G p = DivisionBelow.remainder (divide G p)

-- every basis element carries correct cofactors over E
cofactorsOK : Case n k s → Bool
cofactorsOK c = go (Case.G c) (Case.cofactors c)
  where
  Eₚ = Vec.map normalise (Case.E c)
  go : ∀ {s} → Vec (Expr _) s → Vec (Vec (Expr _) _) s → Bool
  go []       []         = true
  go (g ∷ gs) (cs ∷ css) = isYes (check (normalise g) Eₚ (Vec.map normalise cs)) ∧ go gs css

allᵇ : ∀ {A : Set} → (A → Bool) → List A → Bool
allᵇ f []       = true
allᵇ f (x ∷ xs) = f x ∧ allᵇ f xs

-- remainder zero ⇔ expected "in"
divisionOK : Case n k s → Bool
divisionOK c = allᵇ agrees (Case.queries c)
  where
  Gₚ = Vec.map normalise (Case.G c)
  agrees : _ → Bool
  agrees (p , expected) = if expected then isZero r else not (isZero r)
    where r = remainderOf Gₚ (normalise p)

_ : cofactorsOK case1 ∧ cofactorsOK case2 ∧ cofactorsOK case3 ∧ cofactorsOK case4
  ∧ cofactorsOK case5 ∧ cofactorsOK case6 ∧ cofactorsOK case7 ∧ cofactorsOK case8 ≡ true
_ = refl

_ : divisionOK case1 ∧ divisionOK case2 ∧ divisionOK case3 ∧ divisionOK case4
  ∧ divisionOK case5 ∧ divisionOK case6 ∧ divisionOK case7 ∧ divisionOK case8 ≡ true
_ = refl

-- the check is not vacuous: a false expectation is caught
-- (3 ∉ (x² + 5, 2, x + 1) in ℤ[x], case 3)
_ : divisionOK (record case3 { queries = (3 , true) ∷ [] }) ≡ false
_ = refl
