{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- Facts about sums of steps, for the proof of Theorem C
--
--   sum-below    steps of height < δ sum to a polynomial below δ
--   lt-top       a step of height δ plus a polynomial below δ has the
--                step's leading term, (c · lc g) x^ δ
--   maxhd, split the largest height; splitting a list into the steps at
--                height δ and the steps below
--   clean        dropping steps with coefficient 0
------------------------------------------------------------------------

open import RIGS.Monomial.Order using (MonomialOrder)

module RIGS.StrongBasis.Steps (ord : ∀ {n} → MonomialOrder n) where

open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base as ℤ using (ℤ; 0ℤ)
import Data.Integer.Properties as ℤ
open import Data.List.Base as List using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.Nat.Base as ℕ using (ℕ; z≤n; s≤s)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (Σ; Σ-syntax; ∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit.Base using (tt)
open import Data.Vec.Base using (Vec; lookup)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no; recompute)
open import Relation.Nullary.Negation.Core using (¬_; contradiction)

open import RIGS.Coefficient.Integer
open import RIGS.Monomial
open import RIGS.Polynomial.Base ℤ-coefficients ord
open import RIGS.Polynomial.Properties ℤ-coefficients ord
open import RIGS.StrongBasis.Base ord

private
  module O {n} = MonomialOrder (ord {n})
  variable
    n s : ℕ

------------------------------------------------------------------------
-- Relevant canonicity

canon : (p : Poly n) → Canon ⊤ᵇ (terms p)
canon (mkPoly xs cx) = recompute (canon? ⊤ᵇ xs) cx

lc≢0 : (p : Poly n) → NonZero p → lc p ≢ 0ℤ
lc≢0 (mkPoly []            _ ) nz = contradiction refl nz
lc≢0 (mkPoly (c x^ m ∷ xs) cx) _  with recompute (canon? ⊤ᵇ (c x^ m ∷ xs)) cx
... | cons c≢0 _ _ = c≢0

lt-terms : ∀ (p : Poly n) {t xs} → terms p ≡ t ∷ xs → lt p ≡ t
lt-terms (mkPoly _ _) refl = refl

------------------------------------------------------------------------
-- Steps below a bound

-- a term times g lies below δ when its height does
term-below : ∀ c α (g : Poly n) {δ} → α ·ₘ lm g < δ → Canon ⟨ δ ⟩ ((c x^ α) ⊙ terms g)
term-below c α (mkPoly [] _) _ with c ≟ᶜ 0ℤ
... | yes _ = []
... | no  _ = []
term-below c α g@(mkPoly (b x^ μ ∷ gs) _) {δ} αμ<δ with c ≟ᶜ 0ℤ | canon g
... | yes _   | _                  = []
... | no  c≢0 | cons b≢0 _ cgs = cons cb≢0 αμ<δ (scale-canon {α = α} c≢0 cgs)
  where
  cb≢0 : c ℤ.* b ≢ 0ℤ
  cb≢0 cb≡0 = [ c≢0 , b≢0 ]′ (ℤ.i*j≡0⇒i≡0∨j≡0 c cb≡0)

module _ (G : Vec (Poly n) s) where

  step-below : ∀ st {δ} → hd G st < δ → Canon ⟨ δ ⟩ (terms (stepPoly G st))
  step-below (c x^ α , k) = term-below c α (lookup G k)

  sum-below : ∀ r {δ} → All (λ st → hd G st < δ) r → Canon ⟨ δ ⟩ (terms (sumSteps G r))
  sum-below []       []       = []
  sum-below (st ∷ r) (h ∷ hs) = ⊕-canon (step-below st h) (sum-below r hs)

------------------------------------------------------------------------
-- The leading term of a top step plus something below it

private
  ⊕-head : ∀ {c δ} {ps qs : RawPoly n} → Canon ⟨ δ ⟩ qs
         → Σ[ rest ∈ RawPoly n ] (c x^ δ ∷ ps) ⊕ qs ≡ c x^ δ ∷ rest
  ⊕-head {c = c} {δ} {ps} [] = ps , refl
  ⊕-head {c = c} {δ} {ps} {d x^ k ∷ qs} (cons _ k<δ _) with compare δ k
  ... | tri< δ<k _ _ = contradiction δ<k (O.asym k<δ)
  ... | tri≈ _ δ≡k _ = contradiction k<δ (O.irrefl (sym δ≡k))
  ... | tri> _ _ _   = _ , refl

-- (c x^ α) · g, for c ≠ 0 and g ≠ 0, begins with (c · lc g) x^ (α · lm g)
term-head : ∀ c α (g : Poly n) → c ≢ 0ℤ → NonZero g
          → Σ[ xs ∈ RawPoly n ] terms ((c x^ α) ·ₚ g) ≡ (c ℤ.* lc g) x^ (α ·ₘ lm g) ∷ xs
term-head c α (mkPoly [] _) _ nz = contradiction refl nz
term-head c α (mkPoly (b x^ μ ∷ gs) _) c≢0 _ with c ≟ᶜ 0ℤ
... | yes c≡0 = contradiction c≡0 c≢0
... | no  _   = scale c α gs , refl

-- the leading term of a step of height δ plus a sum below δ
lt-top : ∀ c α (g : Poly n) (q : Poly n) → c ≢ 0ℤ → NonZero g
       → Canon ⟨ α ·ₘ lm g ⟩ (terms q)
       → lt ((c x^ α) ·ₚ g +ₚ q) ≡ (c ℤ.* lc g) x^ (α ·ₘ lm g)
lt-top c α g q c≢0 nzg below with term-head c α g c≢0 nzg
... | xs , eq = lt-terms ((c x^ α) ·ₚ g +ₚ q)
                  (trans (cong (_⊕ terms q) eq) (proj₂ (⊕-head below)))

-- ... and it is strongly divisible by the leading term of g
lt-g∣ : ∀ c α (g : Poly n) → NonZero g → lt g ∣ₜ (c ℤ.* lc g) x^ (α ·ₘ lm g)
lt-g∣ c α (mkPoly [] _) nz = contradiction refl nz
lt-g∣ c α (mkPoly (b x^ μ ∷ gs) _) _ =
  ∣n⇒∣m*n c ∣-refl , subst (μ ∣ₘ_) (·ₘ-comm μ α) (∣ₘ-·ₘ μ α)

------------------------------------------------------------------------
-- The largest height, and splitting at a height

module _ (G : Vec (Poly n) s) where

  private
    maxₘ : Mon n → Mon n → Mon n
    maxₘ a b with compare a b
    ... | tri< _ _ _ = b
    ... | tri≈ _ _ _ = a
    ... | tri> _ _ _ = a

    maxₘ-ub : ∀ a b → a ≤ maxₘ a b × b ≤ maxₘ a b
    maxₘ-ub a b with compare a b
    ... | tri< a<b _ _ = inj₁ a<b , inj₂ refl
    ... | tri≈ _ a≡b _ = inj₂ refl , inj₂ (sym a≡b)
    ... | tri> _ _ b<a = inj₂ refl , inj₁ b<a

    maxₘ-<  : ∀ {a b δ} → a < δ → b < δ → maxₘ a b < δ
    maxₘ-< {a} {b} a<δ b<δ with compare a b
    ... | tri< _ _ _ = b<δ
    ... | tri≈ _ _ _ = a<δ
    ... | tri> _ _ _ = a<δ

    ≤-trans : ∀ {a b c : Mon n} → a ≤ b → b ≤ c → a ≤ c
    ≤-trans (inj₁ a<b) (inj₁ b<c) = inj₁ (O.<-trans a<b b<c)
    ≤-trans (inj₁ a<b) (inj₂ refl) = inj₁ a<b
    ≤-trans (inj₂ refl) b≤c = b≤c

  -- the largest height in a non-empty list
  maxhd : Term n × Fin s → Steps n s → Mon n
  maxhd e []      = hd G e
  maxhd e (x ∷ r) = maxₘ (hd G e) (maxhd x r)

  maxhd-ub : ∀ e r → hd G e ≤ maxhd e r × All (λ x → hd G x ≤ maxhd e r) r
  maxhd-ub e []      = inj₂ refl , []
  maxhd-ub e (x ∷ r) with maxₘ-ub (hd G e) (maxhd x r) | maxhd-ub x r
  ... | e≤ , m≤ | x≤ , r≤ =
    e≤ , ≤-trans x≤ m≤ ∷ All.map (λ le → ≤-trans le m≤) r≤

  maxhd-< : ∀ {δ} e r → hd G e < δ → All (λ x → hd G x < δ) r → maxhd e r < δ
  maxhd-< e []      e<δ []         = e<δ
  maxhd-< e (x ∷ r) e<δ (x<δ ∷ r<δ) = maxₘ-< e<δ (maxhd-< x r x<δ r<δ)

  -- split a list whose heights are ≤ δ into those = δ and those < δ
  record Split (δ : Mon n) (r : Steps n s) : Set₁ where
    field
      top low  : Steps n s
      equation : sumSteps G r ≡ sumSteps G top +ₚ sumSteps G low
      top-δ    : All (λ x → hd G x ≡ δ) top
      low-δ    : All (λ x → hd G x < δ) low
      sub      : ∀ {P : Term n × Fin s → Set} → All P r → All P top × All P low

  split : ∀ δ r → All (λ x → hd G x ≤ δ) r → Split δ r
  split δ [] [] = record { top = [] ; low = [] ; equation = refl ; top-δ = [] ; low-δ = []
                         ; sub = λ _ → [] , [] }
  split δ (x ∷ r) (x≤ ∷ r≤) with split δ r r≤
  ... | sp with x≤
  ...   | inj₂ x≡δ = record
    { top = x ∷ Split.top sp ; low = Split.low sp
    ; equation = trans (cong (stepPoly G x +ₚ_) (Split.equation sp))
                       (sym (+ₚ-assoc (stepPoly G x) (sumSteps G (Split.top sp)) (sumSteps G (Split.low sp))))
    ; top-δ = x≡δ ∷ Split.top-δ sp ; low-δ = Split.low-δ sp
    ; sub = λ { (px ∷ pr) → let (pt , pl) = Split.sub sp pr in (px ∷ pt) , pl }
    }
  ...   | inj₁ x<δ = record
    { top = Split.top sp ; low = x ∷ Split.low sp
    ; equation = begin
        X +ₚ sumSteps G r   ≡⟨ cong (X +ₚ_) (Split.equation sp) ⟩
        X +ₚ (T +ₚ L)       ≡⟨ sym (+ₚ-assoc X T L) ⟩
        (X +ₚ T) +ₚ L       ≡⟨ cong (_+ₚ L) (+ₚ-comm X T) ⟩
        (T +ₚ X) +ₚ L       ≡⟨ +ₚ-assoc T X L ⟩
        T +ₚ (X +ₚ L)       ∎
    ; top-δ = Split.top-δ sp ; low-δ = x<δ ∷ Split.low-δ sp
    ; sub = λ { (px ∷ pr) → let (pt , pl) = Split.sub sp pr in pt , (px ∷ pl) }
    }
    where
    open ≡-Reasoning
    X = stepPoly G x
    T = sumSteps G (Split.top sp)
    L = sumSteps G (Split.low sp)

------------------------------------------------------------------------
-- Dropping steps whose coefficient is zero

NZ : Term n × Fin s → Set
NZ st = coeffOf (proj₁ st) ≢ 0ℤ

-- by cases on a Dec argument, so that proofs about clean do not abstract
-- the zero test that _·ₚ_ also performs
clean-step : ∀ c (α : Mon n) (k : Fin s) → Steps n s → Dec (c ≡ 0ℤ) → Steps n s
clean-step c α k r (yes _) = r
clean-step c α k r (no  _) = (c x^ α , k) ∷ r

clean : Steps n s → Steps n s
clean []                 = []
clean ((c x^ α , k) ∷ r) = clean-step c α k (clean r) (c ≟ᶜ 0ℤ)

module _ (G : Vec (Poly n) s) where

  clean-sum : ∀ r → sumSteps G (clean r) ≡ sumSteps G r
  clean-sum []                 = refl
  clean-sum ((c x^ α , k) ∷ r) = go (c ≟ᶜ 0ℤ)
    where
    go : (D : Dec (c ≡ 0ℤ)) → sumSteps G (clean-step c α k (clean r) D)
                             ≡ (c x^ α) ·ₚ lookup G k +ₚ sumSteps G r
    go (yes c≡0) = sym (trans (cong (_+ₚ sumSteps G r)
                                    (trans (cong (λ x → (x x^ α) ·ₚ lookup G k) c≡0) (·ₚ-zeroˡ α (lookup G k))))
                              (sym (clean-sum r)))
    go (no  _)   = cong ((c x^ α) ·ₚ lookup G k +ₚ_) (clean-sum r)

clean-NZ : ∀ (r : Steps n s) → All NZ (clean r)
clean-NZ []                 = []
clean-NZ ((c x^ α , k) ∷ r) = go (c ≟ᶜ 0ℤ)
  where
  go : (D : Dec (c ≡ 0ℤ)) → All NZ (clean-step c α k (clean r) D)
  go (yes _)   = clean-NZ r
  go (no  c≢0) = c≢0 ∷ clean-NZ r

clean-All : ∀ {P : Term n × Fin s → Set} (r : Steps n s) → All P r → All P (clean r)
clean-All []                 []        = []
clean-All ((c x^ α , k) ∷ r) (px ∷ pr) = go (c ≟ᶜ 0ℤ)
  where
  go : (D : Dec (c ≡ 0ℤ)) → All _ (clean-step c α k (clean r) D)
  go (yes _) = clean-All r pr
  go (no  _) = px ∷ clean-All r pr
