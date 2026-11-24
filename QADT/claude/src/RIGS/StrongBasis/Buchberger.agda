{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- The algorithm of brief 4.4, with cofactor tracking (SPEC 10, M4)
--
--   insert(h, G):  add h; for each g that was in G before, if
--                  gcd(lc h, lc g)·lcm(lm h, lm g) is not yet strongly
--                  divisible by the leading term of an element now
--                  present, add gpoly(h, g)
--   basis(E):      insert every non-zero element of E; while some pair
--                  has an S-polynomial whose division by G leaves r ≠ 0,
--                  insert r
--
-- Every element carries its cofactors over E and the equation, built
-- from the step-list algebra (scaling, negation, concatenation), so the
-- result is certified by construction:
--
--   basisFuel : ℕ → (E : Vec (Poly n) k) → Maybe (StrongBasis E)
--   decide    : StrongBasis E → (p : Poly n) → Dec (p ∈⟨ E ⟩)
--
-- On exit (S) holds because it is the exit test.  G-closedness, the
-- non-zero elements and the embedding of E are checked at exit; they
-- hold by construction (T1 of the addendum), which M5 proves, after
-- which these checks cannot fail.  basisFuel answers nothing only when
-- the fuel runs out or such a check fails.
------------------------------------------------------------------------

open import RIGS.Monomial.Order using (MonomialOrder)

module RIGS.StrongBasis.Buchberger (ord : ∀ {n} → MonomialOrder n) where

open import Data.Bool.Base using (Bool; true; false; _∨_; if_then_else_)
open import Data.Fin.Base using (Fin; zero; suc)
import Data.Fin.Properties as Fin
open import Data.Integer.Base as ℤ using (ℤ; 1ℤ; -_)
import Data.Integer.Properties as ℤ
open import Data.List.Base as List using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base as Vec using (Vec; []; _∷_; lookup)
import Data.Vec.Properties as Vec
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)
open import Relation.Nullary.Decidable.Core as Dec using (Dec; yes; no; does; ¬?; _→-dec_)
open import Relation.Nullary.Negation.Core using (¬_)

open import RIGS.Coefficient.Integer
open import RIGS.Monomial
open import RIGS.Polynomial.Base ℤ-coefficients ord
open import RIGS.Polynomial.Properties ℤ-coefficients ord
open Ring ℤ.+-*-isCommutativeRing using (·ₚ-neg; +ₚ-cancelˡ)
open import RIGS.Ideal ℤ-coefficients ord using (_∈⟨_⟩; comb)
open import RIGS.Reduction ord using (divide; Division; DivisionBelow; division)
open import RIGS.StrongBasis.Base ord
open import RIGS.StrongBasis.Check ord
open import RIGS.StrongBasis.GPoly ord using (theoremC)
open import RIGS.StrongBasis.Lift ord using (liftSteps; lift-sum; ∈-trans)

------------------------------------------------------------------------
-- Searching a finite domain

private
  firstFail : ∀ {m} {A B : Fin m → Set} → (∀ i → A i ⊎ B i) → (Σ[ i ∈ Fin m ] A i) ⊎ (∀ i → B i)
  firstFail {ℕ.zero}  f = inj₂ λ ()
    where import Data.Nat.Base as ℕ
  firstFail {ℕ.suc m} f with f zero
    where import Data.Nat.Base as ℕ
  ... | inj₁ a = inj₁ (zero , a)
  ... | inj₂ b with firstFail (λ i → f (suc i))
  ...   | inj₁ (i , a) = inj₁ (suc i , a)
  ...   | inj₂ bs      = inj₂ λ { zero → b ; (suc i) → bs i }

  dec⊎ : ∀ {P : Set} → Dec P → ¬ P ⊎ P
  dec⊎ (yes p) = inj₂ p
  dec⊎ (no ¬p) = inj₁ ¬p

------------------------------------------------------------------------
-- Elements with cofactors

module _ {n k : ℕ} (E : Vec (Poly n) k) where

  record Elem : Set where
    constructor elem
    field
      poly : Poly n
      cof  : Vec (Poly n) k
      eq   : poly ≡ comb cof E

  open Elem public

  private
    ⟪_⟫ = sumSteps E

  -- an element from a representation over E as steps
  fromSteps : (p : Poly n) (r : Steps n k) → p ≡ ⟪ r ⟫ → Elem
  fromSteps p r e = elem p (cofs r) (trans e (sym (comb-cofs E r)))

  steps : Elem → Steps n k
  steps a = expand (cof a)

  steps-eq : ∀ a → poly a ≡ ⟪ steps a ⟫
  steps-eq a = trans (eq a) (expand-comb (cof a) E)

  -- the generator E[j]
  unitE : Fin k → Elem
  unitE j = fromSteps (lookup E j) ((1ℤ x^ 1ₘ , j) ∷ [])
                      (sym (trans (+ₚ-identityʳ ((1ℤ x^ 1ₘ) ·ₚ lookup E j)) (·ₚ-identity (lookup E j))))

  -- t₁·a + t₂·b
  lin : Term n → Elem → Term n → Elem → Elem
  lin t₁ a t₂ b = fromSteps (t₁ ·ₚ poly a +ₚ t₂ ·ₚ poly b) (scaleSteps E t₁ (steps a) ++ scaleSteps E t₂ (steps b)) (begin
    t₁ ·ₚ poly a +ₚ t₂ ·ₚ poly b                         ≡⟨ cong₂ (λ x y → t₁ ·ₚ x +ₚ t₂ ·ₚ y) (steps-eq a) (steps-eq b) ⟩
    t₁ ·ₚ ⟪ steps a ⟫ +ₚ t₂ ·ₚ ⟪ steps b ⟫               ≡⟨ cong₂ _+ₚ_ (sumSteps-scale E t₁ (steps a)) (sumSteps-scale E t₂ (steps b)) ⟩
    ⟪ scaleSteps E t₁ (steps a) ⟫ +ₚ ⟪ scaleSteps E t₂ (steps b) ⟫ ≡⟨ sym (sumSteps-++ E (scaleSteps E t₁ (steps a)) (scaleSteps E t₂ (steps b))) ⟩
    ⟪ scaleSteps E t₁ (steps a) ++ scaleSteps E t₂ (steps b) ⟫ ∎)
    where open ≡-Reasoning

  -- the same element under another name for its polynomial
  retag : (p : Poly n) (a : Elem) → p ≡ poly a → Elem
  retag p a e = elem p (cof a) (trans e (eq a))

  gpolyE : Elem → Elem → Elem
  gpolyE a b = lin (bezout-u (lc f) (lc g) x^ (lcmₚ f g /ₘ lm f)) a
                   (bezout-v (lc f) (lc g) x^ (lcmₚ f g /ₘ lm g)) b
    where f = poly a ; g = poly b

  spolyE : Elem → Elem → Elem
  spolyE a b = retag (spoly f g) (lin s₁ a s₂ b)
                     (cong (s₁ ·ₚ f +ₚ_) (sym (·ₚ-neg (exquo d (lc f)) (lcmₚ f g /ₘ lm g) g)))
    where
    f  = poly a
    g  = poly b
    d  = gcdₚ f g
    s₁ = exquo d (lc g) x^ (lcmₚ f g /ₘ lm f)
    s₂ = (- exquo d (lc f)) x^ (lcmₚ f g /ₘ lm g)

  -- the remainder of dividing an element by the basis, with cofactors
  remE : ∀ {s} (V : Vec Elem s) (a : Elem) → Division (Vec.map poly V) (poly a) → Elem
  remE V a (division st r eqd _ _) =
    fromSteps r (steps a ++ negSteps E (liftSteps E R st)) (begin
      r                                                       ≡⟨ sym (+ₚ-cancelˡ (sumSteps G st) r) ⟩
      (sumSteps G st +ₚ r) -ₚ sumSteps G st                   ≡⟨ cong (_-ₚ sumSteps G st) (sym eqd) ⟩
      poly a -ₚ sumSteps G st                                 ≡⟨ cong₂ (λ x y → x +ₚ -ₚ y) (steps-eq a) (lift-sum E G R hR st) ⟩
      ⟪ steps a ⟫ +ₚ -ₚ ⟪ liftSteps E R st ⟫                  ≡⟨ cong (⟪ steps a ⟫ +ₚ_) (sym (sumSteps-neg E (liftSteps E R st))) ⟩
      ⟪ steps a ⟫ +ₚ ⟪ negSteps E (liftSteps E R st) ⟫        ≡⟨ sym (sumSteps-++ E (steps a) (negSteps E (liftSteps E R st))) ⟩
      ⟪ steps a ++ negSteps E (liftSteps E R st) ⟫            ∎)
    where
    open ≡-Reasoning
    G  = Vec.map poly V
    R  = λ i → steps (lookup V i)
    hR = λ i → trans (Vec.lookup-map i poly V) (steps-eq (lookup V i))

  ----------------------------------------------------------------------
  -- insert

  divisibleBy : Term n → List Elem → Bool
  divisibleBy t []       = false
  divisibleBy t (e ∷ es) = does (lt (poly e) ∣ₜ? t) ∨ divisibleBy t es

  insert : Elem → List Elem → List Elem
  insert h G = pass G (G ++ h ∷ [])
    where
    pass : List Elem → List Elem → List Elem
    pass []        cur = cur
    pass (g ∷ old) cur =
      if divisibleBy (tpair (poly h) (poly g)) cur
      then pass old cur
      else pass old (cur ++ gpolyE h g ∷ [])

  -- insert the non-zero generators, in order
  initial : List Elem
  initial = go (Vec.toList (Vec.allFin k)) []
    where
    go : List (Fin k) → List Elem → List Elem
    go []       G = G
    go (j ∷ js) G = go js (if does (nonZero? (lookup E j)) then insert (unitE j) G else G)

  ----------------------------------------------------------------------
  -- The result

  record StrongBasis : Set where
    field
      size      : ℕ
      basis     : Vec (Poly n) size
      cofactors : Vec (Vec (Poly n) k) size
      equations : ∀ i → lookup basis i ≡ comb (lookup cofactors i) E
      embed     : Embedding E basis
      strong    : IsStrongBasis basis

  -- membership in ⟨E⟩, from membership in ⟨basis⟩:  ⟨E⟩ = ⟨basis⟩
  decide : StrongBasis → (p : Poly n) → Dec (p ∈⟨ E ⟩)
  decide sb p =
    Dec.map′ (∈-trans E basis cofactors equations) (transfer basis embed) (memberG? basis strong p)
    where open StrongBasis sb

  ----------------------------------------------------------------------
  -- The loop

  private
    -- an ordered pair of distinct indices whose S-polynomial leaves a
    -- non-zero remainder, or (S) for all of them
    search : ∀ {s} (G : Vec (Poly n) s)
           → (Σ[ i ∈ Fin s ] Σ[ j ∈ Fin s ] ¬ (i ≢ j → SZero G i j)) ⊎ (∀ i j → i ≢ j → SZero G i j)
    search G = firstFail λ i → firstFail λ j → dec⊎ (¬? (i Fin.≟ j) →-dec
                 (DivisionBelow.remainder (divide G (spoly (lookup G i) (lookup G j))) ≟ₚ 0ₚ))

    finish : ∀ {s} (V : Vec Elem s) → (∀ i j → i ≢ j → SZero (Vec.map poly V) i j)
           → Dec (AllNonZero (Vec.map poly V)) → Dec (GClosed (Vec.map poly V))
           → Dec (Embedding E (Vec.map poly V)) → Maybe StrongBasis
    finish V ok (yes nz) (yes gc) (yes emb) = just (record
      { size      = _
      ; basis     = Vec.map poly V
      ; cofactors = Vec.map cof V
      ; equations = λ i → trans (Vec.lookup-map i poly V)
                          (trans (eq (lookup V i)) (cong (λ c → comb c E) (sym (Vec.lookup-map i cof V))))
      ; embed     = emb
      ; strong    = theoremC (Vec.map poly V) nz (scondition (Vec.map poly V) nz ok) gc
      })
    finish V ok _ _ _ = nothing

  loop : ℕ → List Elem → Maybe StrongBasis
  loop ℕ.zero    _  = nothing
    where import Data.Nat.Base as ℕ
  loop (ℕ.suc fuel) es = step (search G)
    where
    import Data.Nat.Base as ℕ
    V = Vec.fromList es
    G = Vec.map poly V
    step : (Σ[ i ∈ Fin _ ] Σ[ j ∈ Fin _ ] ¬ (i ≢ j → SZero G i j)) ⊎ (∀ i j → i ≢ j → SZero G i j)
         → Maybe StrongBasis
    step (inj₂ ok)          = finish V ok (allNonZero? G) (gclosed? G) (embedding? E G)
    step (inj₁ (i , j , _)) =
      loop fuel (insert (remE V a (divide G (poly a))) es)
      where a = spolyE (lookup V i) (lookup V j)

  basisFuel : ℕ → Maybe StrongBasis
  basisFuel fuel = loop fuel initial
