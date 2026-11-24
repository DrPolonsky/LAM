{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- M1 demonstration: the certificate checker accepts every "in"
-- certificate of the table in brief section 8, and soundness turns each
-- into a theorem about an arbitrary commutative ring.
--
-- `certify` takes an implicit proof that the checker says yes; Agda
-- finds it by evaluating the check.  The certificates are the table's,
-- with zero cofactors for generators the table does not use.
------------------------------------------------------------------------

module Test.Certificates where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Bool.Base using (false)
open import Data.Fin.Base using (zero; suc)
open import Data.Nat.Base using (ℕ)
open import Data.Vec.Base using (Vec; []; _∷_; map)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Relation.Nullary.Decidable.Core using (isYes)

open import RIGS.Solver

-- One "in" row: generators E, query p, cofactors cs, all as expressions.
record Row (n k : ℕ) : Set where
  constructor row
  field
    E  : Vec (Expr n) k
    p  : Expr n
    cs : Vec (Expr n) k

  Eₚ = map normalise E

open Row

x : ∀ {n} → Expr (ℕ.suc n)
x = var zero

y : ∀ {n} → Expr (ℕ.suc (ℕ.suc n))
y = var (suc zero)

------------------------------------------------------------------------
-- The table

-- 1. ℤ[i], ideal (2 + i)
Gauss₁ : Vec (Expr 1) 2
Gauss₁ = x :^ 2 :+ 1 ∷ x :+ 2 ∷ []

r1a r1b : Row 1 2
r1a = row Gauss₁ 5           (1 ∷ 2 :- x ∷ [])
r1b = row Gauss₁ (1 :+ 3 :* x) (-1 ∷ x :+ 1 ∷ [])

-- 2. ℤ[i], (1 + 2i, 1 - 2i) = (1)
r2 : Row 1 3
r2 = row (x :^ 2 :+ 1 ∷ 2 :* x :+ 1 ∷ -2 :* x :+ 1 ∷ []) 1 (0 ∷ x ∷ x :+ 1 ∷ [])

-- 3. ℤ[√−5], 𝔭 = (2, 1 + √−5)
P : Vec (Expr 1) 3
P = x :^ 2 :+ 5 ∷ 2 ∷ x :+ 1 ∷ []

r3a r3b : Row 1 3
r3a = row P (x :- 1) (0 ∷ -1 ∷ 1 ∷ [])
r3b = row P 6        (0 ∷ 3 ∷ 0 ∷ [])

-- 4. ℤ[√−5], 𝔭² = (2)
r4 : Row 1 4
r4 = row (x :^ 2 :+ 5 ∷ 4 ∷ 2 :* x :+ 2 ∷ x :^ 2 :+ 2 :* x :+ 1 ∷ []) 2 (-1 ∷ 2 ∷ -1 ∷ 1 ∷ [])

-- 5. ℤ[√−5], (3, 1 + √−5)(3, 1 − √−5) = (3)
r5 : Row 1 5
r5 = row (x :^ 2 :+ 5 ∷ 9 ∷ 3 :* x :+ 3 ∷ -3 :* x :+ 3 ∷ :- x :^ 2 :+ 1 ∷ []) 3
         (0 ∷ 1 ∷ -1 ∷ -1 ∷ 0 ∷ [])

-- 6. ℤ[√7], 8 + 3√7 is a unit
r6 : Row 1 2
r6 = row (x :^ 2 :- 7 ∷ 3 :* x :+ 8 ∷ []) 1 (9 ∷ 8 :- 3 :* x ∷ [])

-- 7. ℤ[i, √2], ideal (√2)
r7 : Row 2 3
r7 = row (x :^ 2 :+ 1 ∷ y :^ 2 :- 2 ∷ y ∷ []) (2 :* x) (0 ∷ :- x ∷ x :* y ∷ [])

-- 8. regression, two variables, non-monic
Q : Vec (Expr 2) 2
Q = 2 :* x :^ 3 :+ x :^ 2 :+ 1 ∷ 3 :* x :^ 2 :+ y :^ 2 ∷ []

r8a r8b : Row 2 2
r8a = row Q (4 :* y :^ 6 :+ 3 :* y :^ 4 :- 18 :* y :^ 2 :+ 27)
            (18 :* x :* y :^ 2 :- 9 :* y :^ 2 :+ 27
            ∷ 4 :* y :^ 4 :- 12 :* x :^ 2 :* y :^ 2 :- 18 :* x :+ 3 :* y :^ 2 :- 9 ∷ [])
r8b = row Q (18 :* x :+ 4 :* y :^ 4 :+ 3 :* y :^ 2 :- 9)
            (18 :* x :- 9 ∷ -12 :* x :^ 2 :+ 4 :* y :^ 2 :+ 3 ∷ [])

------------------------------------------------------------------------
-- The checker accepts each certificate

Cert : ∀ {n k} → Row n k → Set
Cert r = normalise (p r) ∈⟨ Eₚ r ⟩

-- The signatures matter: they force the implicit proof that the checker
-- says yes to be inserted, and Agda can supply it only by evaluating
-- the check.
accept : ∀ {n k} (r : Row n k) {ok : _} → Cert r
accept r {ok} = certify (normalise (p r)) (Eₚ r) (map normalise (cs r)) {ok}

c1a : Cert r1a
c1a = accept r1a
c1b : Cert r1b
c1b = accept r1b
c2  : Cert r2
c2  = accept r2
c3a : Cert r3a
c3a = accept r3a
c3b : Cert r3b
c3b = accept r3b
c4  : Cert r4
c4  = accept r4
c5  : Cert r5
c5  = accept r5
c6  : Cert r6
c6  = accept r6
c7  : Cert r7
c7  = accept r7
c8a : Cert r8a
c8a = accept r8a
c8b : Cert r8b
c8b = accept r8b

-- and rejects a wrong one: 3 is not 1·(x² + 1) + (2 − x)·(x + 2)
_ : isYes (check (normalise 3) (map normalise Gauss₁) (map normalise (1 ∷ 2 :- x ∷ []))) ≡ false
_ = refl

------------------------------------------------------------------------
-- Soundness in an arbitrary commutative ring (L2): for instance, in any
-- commutative ring, an element i with i² + 1 = 0 and i + 2 = 0 also
-- satisfies 5 = 0, and an element s with s² + 5 = 0, 4 = 0, 2s + 2 = 0
-- and s² + 2s + 1 = 0 satisfies 2 = 0.

module _ {c ℓ} (R : CommutativeRing c ℓ) where

  open CommutativeRing R using (Carrier; _≈_; 0#)

  in-ℤ[i] : ∀ (i : Carrier) → (∀ j → ⟦_⟧ₑ R (Data.Vec.Base.lookup Gauss₁ j) (i ∷ []) ≈ 0#)
          → ⟦_⟧ₑ R 5 (i ∷ []) ≈ 0#
  in-ℤ[i] i hyp = soundₑ R 5 Gauss₁ c1a (i ∷ []) hyp
    where import Data.Vec.Base

  in-𝔭² : ∀ (s : Carrier) → (∀ j → ⟦_⟧ₑ R (Data.Vec.Base.lookup (E r4) j) (s ∷ []) ≈ 0#)
        → ⟦_⟧ₑ R 2 (s ∷ []) ≈ 0#
  in-𝔭² s hyp = soundₑ R 2 (E r4) c4 (s ∷ []) hyp
    where import Data.Vec.Base

  row8 : ∀ (a b : Carrier) → (∀ j → ⟦_⟧ₑ R (Data.Vec.Base.lookup Q j) (a ∷ b ∷ []) ≈ 0#)
       → ⟦_⟧ₑ R (p r8a) (a ∷ b ∷ []) ≈ 0#
  row8 a b hyp = soundₑ R (p r8a) Q c8a (a ∷ b ∷ []) hyp
    where import Data.Vec.Base
