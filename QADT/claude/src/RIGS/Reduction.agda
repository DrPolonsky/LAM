{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- Strong top-reduction and division (SPEC 8, brief 4.2)
--
-- A step replaces f by f - (lc f / lc g) x^(lm f / lm g) · g, where the
-- leading term of g strongly divides that of f.  The subtracted term has
-- exactly the leading term of f, so the result lies strictly below
-- lm f, and division terminates by well-founded recursion on lm f in the
-- monomial order (padded for evaluation, see RIGS.WellFounded.FromAF).
--
--   divide G p : Division G p, with
--     p ≡ Σ t·G[k] over the steps + remainder,
--     the height of every step ≤ lm p, and
--     remainder = 0 or its leading term is divisible by no lt G[k].
--
-- Generators equal to zero are harmless: 0 strongly divides only terms
-- with coefficient 0, so they are never chosen.
--
-- Facts known only through the irrelevant canonicity fields are used in
-- irrelevant positions, or to refute impossible branches; no proof is
-- computed at run time.
------------------------------------------------------------------------

open import RIGS.Monomial.Order using (MonomialOrder)

module RIGS.Reduction (ord : ∀ {n} → MonomialOrder n) where

open import Data.Empty.Irrelevant using () renaming (⊥-elim to ⊥-elim-irr)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (any?)
open import Data.Integer.Base as ℤ using (ℤ; 0ℤ)
import Data.Integer.Properties as ℤ
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; lookup)
open import Induction.WellFounded using (Acc; acc; WellFounded)
open import Relation.Binary.Definitions using (Decidable; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open import Relation.Nullary.Decidable.Core using (yes; no; _×-dec_)
open import Relation.Nullary.Negation.Core using (¬_; contradiction)

open import RIGS.Coefficient.Integer
open import RIGS.Monomial
open import RIGS.Polynomial.Base ℤ-coefficients ord
open import RIGS.Polynomial.Properties ℤ-coefficients ord
open Ring ℤ.+-*-isCommutativeRing
open import RIGS.WellFounded.FromAF using (skip)

private
  module O {n} = MonomialOrder (ord {n})
  variable
    n s : ℕ

------------------------------------------------------------------------
-- Strong divisibility of terms

infix 4 _∣ₜ_ _∣ₜ?_

_∣ₜ_ : Term n → Term n → Set
(a x^ μ) ∣ₜ (c x^ m) = a ∣ c × μ ∣ₘ m

_∣ₜ?_ : Decidable (_∣ₜ_ {n})
(a x^ μ) ∣ₜ? (c x^ m) = (a ∣? c) ×-dec (μ ∣ₘ? m)

------------------------------------------------------------------------
-- Sums of term multiples of the elements of G

Steps : ℕ → ℕ → Set
Steps n s = List (Term n × Fin s)

sumSteps : Vec (Poly n) s → Steps n s → Poly n
sumSteps G []             = 0ₚ
sumSteps G ((t , k) ∷ st) = t ·ₚ lookup G k +ₚ sumSteps G st

-- the polynomial added by one step, and its height monomial(t) · lm G[k]
stepPoly : Vec (Poly n) s → Term n × Fin s → Poly n
stepPoly G (t , k) = t ·ₚ lookup G k

hd : Vec (Poly n) s → Term n × Fin s → Mon n
hd G (t , k) = monOf t ·ₘ lm (lookup G k)

------------------------------------------------------------------------
-- The result of a division

record DivisionBelow (G : Vec (Poly n) s) (p : Poly n) (b : Mon n) : Set where
  constructor division
  field
    steps       : Steps n s
    remainder   : Poly n
    equation    : p ≡ sumSteps G steps +ₚ remainder
    bounded     : All (λ st → hd G st ≤ b) steps
    irreducible : remainder ≡ 0ₚ
                ⊎ (NonZero remainder × (∀ k → ¬ (lt (lookup G k) ∣ₜ lt remainder)))

Division : Vec (Poly n) s → Poly n → Set
Division G p = DivisionBelow G p (lm p)

------------------------------------------------------------------------
-- Lemmas for one step

private
  head-nonzero : ∀ {b : Bound n} {c m xs} → Canon b (c x^ m ∷ xs) → c ≢ 0ℤ
  head-nonzero (cons c≢0 _ _) = c≢0

  head-below : ∀ {m : Mon n} {c m′ xs} → Canon ⟨ m ⟩ (c x^ m′ ∷ xs) → m′ < m
  head-below (cons _ m′<m _) = m′<m

  ≤-<-trans : ∀ {a b c : Mon n} → a ≤ b → b < c → a ≤ c
  ≤-<-trans (inj₁ a<b)  b<c = inj₁ (O.<-trans a<b b<c)
  ≤-<-trans (inj₂ refl) b<c = inj₁ b<c

-- the quotient term times g has exactly the leading term c x^ m
step-terms : ∀ {a} {μ : Mon n} {gs c} {m : Mon n} {q} .(cg : Canon ⊤ᵇ (a x^ μ ∷ gs))
           → .(c ≢ 0ℤ) → c ≡ q ℤ.* a → μ ∣ₘ m
           → terms (q x^ (m /ₘ μ) ·ₚ mkPoly (a x^ μ ∷ gs) cg)
           ≡ c x^ m ∷ scale q (m /ₘ μ) gs
step-terms {a = a} {μ} {gs} {c} {m} {q} cg c≢0 c≡qa μ∣m with q ≟ᶜ 0ℤ
... | yes q≡0 = ⊥-elim-irr (c≢0 (trans c≡qa (trans (cong (ℤ._* a) q≡0) (ℤ.*-zeroˡ a))))
... | no  _   = cong₂ _∷_ (cong₂ _x^_ (sym c≡qa) (trans (·ₘ-comm (m /ₘ μ) μ) (/ₘ-correct μ∣m)))
                          refl

-- subtracting a polynomial with the same leading term leaves only
-- monomials below it
cancel-canon : ∀ {c m} {fs hs : RawPoly n} → Canon ⊤ᵇ (c x^ m ∷ fs) → Canon ⊤ᵇ (c x^ m ∷ hs)
             → Canon ⟨ m ⟩ ((c x^ m ∷ fs) ⊕ negate (c x^ m ∷ hs))
cancel-canon {c = c} {m} (cons _ _ cfs) (cons _ _ chs) with compare m m
... | tri< m<m _ _ = contradiction m<m (O.irrefl refl)
... | tri> _ _ m<m = contradiction m<m (O.irrefl refl)
... | tri≈ _ _ _ with c ℤ.+ ℤ.- c ≟ᶜ 0ℤ
...   | yes _      = ⊕-canon cfs (negate-canon chs)
...   | no  c-c≢0  = contradiction (ℤ.+-inverseʳ c) c-c≢0

------------------------------------------------------------------------
-- Division

module _ (G : Vec (Poly n) s) where

  mutual
    go : (f : Poly n) → Acc _<_ (lm f) → Division G f
    go (mkPoly [] _) _ = division [] 0ₚ refl [] (inj₁ refl)
    go f@(mkPoly (c x^ m ∷ fs) cf) a with any? (λ k → lt (lookup G k) ∣ₜ? (c x^ m))
    ... | no ¬red      = division [] f refl [] (inj₂ ((λ ()) , λ k d → ¬red (k , d)))
    ... | yes (k , d) = reduce f refl a k (lookup G k) refl d

    -- one step by the generator g = G[k]
    reduce : ∀ {c m fs} .{cf} (f : Poly n) → f ≡ mkPoly (c x^ m ∷ fs) cf → Acc _<_ m
           → (k : Fin s) (g : Poly n) → lookup G k ≡ g → lt g ∣ₜ (c x^ m) → Division G f
    reduce {c = c} {cf = cf} f refl a k (mkPoly [] _) _ (divides q c≡q0 , _) =
      ⊥-elim-irr (head-nonzero {b = ⊤ᵇ} cf (trans c≡q0 (ℤ.*-zeroʳ q)))
    reduce {c = c} {m} {fs} {cf} f refl a k (mkPoly (b x^ μ ∷ gs) cg) Gk≡g (divides q c≡qb , μ∣m) =
      division ((t , k) ∷ DivisionBelow.steps rest) (DivisionBelow.remainder rest) eq
               (bound-head ∷ DivisionBelow.bounded rest) (DivisionBelow.irreducible rest)
      where
      t  = q x^ (m /ₘ μ)
      g  = mkPoly (b x^ μ ∷ gs) cg
      h  = t ·ₚ g
      f′ = f -ₚ h

      h-terms : terms h ≡ c x^ m ∷ scale q (m /ₘ μ) gs
      h-terms = step-terms cg (head-nonzero {b = ⊤ᵇ} cf) c≡qb μ∣m

      -- f′ lies below m: h is canonical (⊙-canon) with head c x^ m, so
      -- the heads cancel (cancel-canon).  An irrelevant argument.
      rest : DivisionBelow G f′ m
      rest = continue f′
        (subst (λ hs → Canon ⟨ m ⟩ ((c x^ m ∷ fs) ⊕ negate hs)) (sym h-terms)
               (cancel-canon cf (subst (Canon ⊤ᵇ) h-terms (⊙-canon t cg))))
        a

      th≡h : stepPoly G (t , k) ≡ h
      th≡h = cong (t ·ₚ_) Gk≡g

      bound-head : hd G (t , k) ≤ m
      bound-head = inj₂ (trans (cong (λ x → (m /ₘ μ) ·ₘ lm x) Gk≡g)
                               (trans (·ₘ-comm (m /ₘ μ) μ) (/ₘ-correct μ∣m)))

      eq : f ≡ sumSteps G ((t , k) ∷ DivisionBelow.steps rest) +ₚ DivisionBelow.remainder rest
      eq = begin
        f                                     ≡⟨ +ₚ-cancel f h ⟩
        h +ₚ f′                               ≡⟨ cong (h +ₚ_) (DivisionBelow.equation rest) ⟩
        h +ₚ (Σ′ +ₚ r)                        ≡⟨ sym (+ₚ-assoc h Σ′ r) ⟩
        (h +ₚ Σ′) +ₚ r                        ≡⟨ cong (λ x → (x +ₚ Σ′) +ₚ r) (sym th≡h) ⟩
        (stepPoly G (t , k) +ₚ Σ′) +ₚ r       ∎
        where
        open ≡-Reasoning
        Σ′ = sumSteps G (DivisionBelow.steps rest)
        r  = DivisionBelow.remainder rest

    -- recurse on what is left, which lies below m
    continue : ∀ {m} (f′ : Poly n) → .(Canon ⟨ m ⟩ (terms f′)) → Acc _<_ m → DivisionBelow G f′ m
    continue (mkPoly [] _) _ _ = division [] 0ₚ refl [] (inj₁ refl)
    continue {m = m} f′@(mkPoly (c′ x^ m′ ∷ _) _) below (acc rs) with compare m′ m
    ... | tri< m′<m _ _ = lower (go f′ (rs m′<m))
      where
      lower : Division G f′ → DivisionBelow G f′ m
      lower (division st r e bd irr) = division st r e (All.map (λ le → ≤-<-trans le m′<m) bd) irr
    ... | tri≈ _ m′≡m _ = ⊥-elim-irr (O.irrefl m′≡m (head-below below))
    ... | tri> _ _ m<m′ = ⊥-elim-irr (O.asym m<m′ (head-below below))

  divide : (p : Poly n) → Division G p
  divide p = go p (skip 1000000000 O.wellFounded (lm p))
