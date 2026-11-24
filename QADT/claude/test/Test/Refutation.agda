{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- M3 demonstration: the "out" answers of brief section 8, proved from
-- the oracle's bases.
--
-- For each case, certify-basis checks the oracle's G (non-zero
-- elements, G-closedness, every S-polynomial divides to 0) and applies
-- Theorem C.  memberG? then decides membership in ⟨G⟩ by division, and
-- an "out" answer becomes a theorem  ¬ (p ∈⟨ E ⟩)  through the
-- embedding of E in G (E's elements occur in the oracle's G).
--
-- The checks run when Agda type-checks this module: certify-basis's
-- implicit argument and from-yes, from-no compute.
------------------------------------------------------------------------

module Test.Refutation where

open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Fin.Base using (zero; suc)
open import Data.Nat.Base using (ℕ)
open import Data.Vec.Base as Vec using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Relation.Nullary.Decidable.Core using (isYes; from-yes; from-no)
open import Relation.Nullary.Negation.Core using (¬_)

open import RIGS.Solver
open import RIGS.Monomial.Lex using (lex)
open import RIGS.StrongBasis.Base (lex _) using (IsStrongBasis)
open import RIGS.StrongBasis.Check (lex _)
open import Test.Oracle.Acceptance

private
  variable
    n k s : ℕ

  x : ∀ {n} → Expr (ℕ.suc n)
  x = var zero

-- the generators and the oracle's basis, normalised
Eₚ : Case n k s → Vec (Poly n) k
Eₚ c = Vec.map normalise (Case.E c)

Gₚ : Case n k s → Vec (Poly n) s
Gₚ c = Vec.map normalise (Case.G c)

------------------------------------------------------------------------
-- The oracle's bases are strong Gröbner bases, and contain E

strong1 = certify-basis (Gₚ case1)
strong2 = certify-basis (Gₚ case2)
strong3 = certify-basis (Gₚ case3)
strong4 = certify-basis (Gₚ case4)
strong5 = certify-basis (Gₚ case5)
strong6 = certify-basis (Gₚ case6)
strong7 = certify-basis (Gₚ case7)
strong8 = certify-basis (Gₚ case8)

-- (the signatures force the checks to run; see Test.Certificates)
s1 : IsStrongBasis (Gₚ case1)
s1 = strong1
s2 : IsStrongBasis (Gₚ case2)
s2 = strong2
s3 : IsStrongBasis (Gₚ case3)
s3 = strong3
s4 : IsStrongBasis (Gₚ case4)
s4 = strong4
s5 : IsStrongBasis (Gₚ case5)
s5 = strong5
s6 : IsStrongBasis (Gₚ case6)
s6 = strong6
s7 : IsStrongBasis (Gₚ case7)
s7 = strong7
s8 : IsStrongBasis (Gₚ case8)
s8 = strong8

e1 : Embedding (Eₚ case1) (Gₚ case1)
e1 = from-yes (embedding? (Eₚ case1) (Gₚ case1))
e3 : Embedding (Eₚ case3) (Gₚ case3)
e3 = from-yes (embedding? (Eₚ case3) (Gₚ case3))
e4 : Embedding (Eₚ case4) (Gₚ case4)
e4 = from-yes (embedding? (Eₚ case4) (Gₚ case4))
e5 : Embedding (Eₚ case5) (Gₚ case5)
e5 = from-yes (embedding? (Eₚ case5) (Gₚ case5))
e7 : Embedding (Eₚ case7) (Gₚ case7)
e7 = from-yes (embedding? (Eₚ case7) (Gₚ case7))
e8 : Embedding (Eₚ case8) (Gₚ case8)
e8 = from-yes (embedding? (Eₚ case8) (Gₚ case8))

------------------------------------------------------------------------
-- The "out" answers

-- 1. ℤ[i], (2 + i):  3 and 1 are not in the ideal
out1a : ¬ (normalise 3 ∈⟨ Eₚ case1 ⟩)
out1a = refute (Gₚ case1) e1 (from-no (memberG? (Gₚ case1) s1 (normalise 3)))
out1b : ¬ (normalise 1 ∈⟨ Eₚ case1 ⟩)
out1b = refute (Gₚ case1) e1 (from-no (memberG? (Gₚ case1) s1 (normalise 1)))

-- 3. ℤ[√−5], 𝔭 = (2, 1 + √−5):  3 and 1 are not in 𝔭
out3a : ¬ (normalise 3 ∈⟨ Eₚ case3 ⟩)
out3a = refute (Gₚ case3) e3 (from-no (memberG? (Gₚ case3) s3 (normalise 3)))
out3b : ¬ (normalise 1 ∈⟨ Eₚ case3 ⟩)
out3b = refute (Gₚ case3) e3 (from-no (memberG? (Gₚ case3) s3 (normalise 1)))

-- 4. ℤ[√−5], 𝔭² = (2):  1 + √−5 is not in 𝔭²
out4 : ¬ (normalise (x :+ 1) ∈⟨ Eₚ case4 ⟩)
out4 = refute (Gₚ case4) e4 (from-no (memberG? (Gₚ case4) s4 (normalise (x :+ 1))))

-- 5. ℤ[√−5], (3):  1 + √−5 is not in (3)
out5 : ¬ (normalise (x :+ 1) ∈⟨ Eₚ case5 ⟩)
out5 = refute (Gₚ case5) e5 (from-no (memberG? (Gₚ case5) s5 (normalise (x :+ 1))))

-- 7. ℤ[i, √2], (√2):  1 + i is not in (√2)
out7 : ¬ (normalise (1 :+ x) ∈⟨ Eₚ case7 ⟩)
out7 = refute (Gₚ case7) e7 (from-no (memberG? (Gₚ case7) s7 (normalise (1 :+ x))))

-- 8. the two-variable regression case:  x − 1 is not in the ideal
out8 : ¬ (normalise (x :- 1) ∈⟨ Eₚ case8 ⟩)
out8 = refute (Gₚ case8) e8 (from-no (memberG? (Gₚ case8) s8 (normalise (x :- 1))))

------------------------------------------------------------------------
-- and the "in" answers are found in ⟨G⟩ as well

_ : isYes (memberG? (Gₚ case1) s1 (normalise 5)) ∧ isYes (memberG? (Gₚ case4) s4 (normalise 2))
  ∧ isYes (memberG? (Gₚ case6) s6 (normalise 1)) ∧ isYes (memberG? (Gₚ case2) s2 (normalise 1)) ≡ true
_ = refl

-- the certification is not vacuous: E of case 1 alone is not a strong
-- basis of (2 + i), since −5 lies in the ideal but no leading term of E
-- divides it
_ : isYes (basis-ok? (Eₚ case1)) ≡ false
_ = refl
