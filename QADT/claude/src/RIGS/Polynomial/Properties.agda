{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- Coefficient-level properties of polynomials (SPEC 5.2)
--
-- Laws are proved extensionally: two canonical polynomials with the same
-- coefficients are equal (poly-ext), and the coefficients of a sum are
-- the sums of the coefficients (coeff-⊕).  The group laws of _+ₚ_ need
-- a ring of coefficients and are in the submodule Ring.
------------------------------------------------------------------------

open import RIGS.Coefficient using (Coefficients)
open import RIGS.Monomial.Order using (MonomialOrder)

module RIGS.Polynomial.Properties
  (K : Coefficients) (ord : ∀ {n} → MonomialOrder n) where

open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Function.Base using (_∘_)
open import Level using (0ℓ)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; isEquivalence; module ≡-Reasoning)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no; recompute)
open import Relation.Nullary.Negation.Core using (¬_; contradiction)

open import RIGS.Monomial
open import RIGS.Polynomial.Base K ord
import RIGS.Polynomial.Sum
open Coefficients K
  using (_+_; _*_; -_; 0#; 1#; +-identityˡ; +-identityʳ; +-comm; +-assoc; +-isCommutativeMonoid;
         *-assoc; *-identityˡ; zeroˡ; zeroʳ; distribˡ; distribʳ)

private
  variable
    n : ℕ
  module O {n} = MonomialOrder (ord {n})

------------------------------------------------------------------------
-- Canonicity is decidable, so irrelevant proofs can be recomputed

<ᵇ? : (m : Mon n) (b : Bound n) → Dec (m <ᵇ b)
<ᵇ? m ⊤ᵇ    = yes tt
<ᵇ? m ⟨ k ⟩ with compare m k
... | tri< m<k _ _ = yes m<k
... | tri≈ _ m≡k _ = no λ m<k → O.irrefl m≡k m<k
... | tri> m≮k _ _ = no m≮k

canon? : (b : Bound n) (xs : RawPoly n) → Dec (Canon b xs)
canon? b []            = yes []
canon? b (c x^ m ∷ xs) with c ≟ᶜ 0# | <ᵇ? m b | canon? ⟨ m ⟩ xs
... | yes c≡0 | _       | _       = no λ { (cons c≢0 _ _) → c≢0 c≡0 }
... | no _    | no m≮b  | _       = no λ { (cons _ m<b _) → m≮b m<b }
... | no _    | yes _   | no ¬cxs = no λ { (cons _ _ cxs) → ¬cxs cxs }
... | no c≢0  | yes m<b | yes cxs = yes (cons c≢0 m<b cxs)

------------------------------------------------------------------------
-- Coefficients

-- above the bound of a canonical list, every coefficient is zero
coeff-above : ∀ {b : Bound n} {xs k} → Canon b xs → ¬ (k <ᵇ b) → coeff xs k ≡ 0#
coeff-above                 []                    _   = refl
coeff-above {b = b} {k = k} (cons {m = m} _ m<b cxs) k≮b with m ≟ₘ k
... | yes refl = contradiction m<b k≮b
... | no  _    = coeff-above cxs λ k<m → k≮b (<ᵇ-trans {b = b} k<m m<b)

-- the head coefficient of a canonical list
coeff-head : ∀ {b : Bound n} {c m xs} → Canon b (c x^ m ∷ xs) → coeff (c x^ m ∷ xs) m ≡ c
coeff-head {m = m} (cons _ _ cxs) with m ≟ₘ m
... | yes _   = trans (cong (_ +_) (coeff-above cxs (O.irrefl refl))) (+-identityʳ _)
... | no  m≢m = contradiction refl m≢m

coeff-tail : ∀ {c m k} {xs : RawPoly n} → m ≢ k → coeff (c x^ m ∷ xs) k ≡ coeff xs k
coeff-tail {m = m} {k} m≢k with m ≟ₘ k
... | yes m≡k = contradiction m≡k m≢k
... | no  _   = refl

-- extensionality for canonical lists
ext : ∀ {b b′ : Bound n} {xs ys} → Canon b xs → Canon b′ ys
    → (∀ m → coeff xs m ≡ coeff ys m) → xs ≡ ys
ext [] [] _ = refl
ext [] cy@(cons {m = k} d≢0 _ _) eq =
  contradiction (trans (sym (coeff-head cy)) (sym (eq k))) d≢0
ext cx@(cons {m = m} c≢0 _ _) [] eq =
  contradiction (trans (sym (coeff-head cx)) (eq m)) c≢0
ext {xs = c x^ m ∷ xs} {d x^ k ∷ ys}
    cx@(cons c≢0 m<b cxs) cy@(cons d≢0 k<b′ cys) eq with compare m k
... | tri< m<k _ _ =
  contradiction (begin
    d                      ≡⟨ sym (coeff-head cy) ⟩
    coeff (d x^ k ∷ ys) k  ≡⟨ sym (eq k) ⟩
    coeff (c x^ m ∷ xs) k  ≡⟨ coeff-tail (O.<⇒≢ m<k) ⟩
    coeff xs k             ≡⟨ coeff-above cxs (O.asym m<k) ⟩
    0#                     ∎) d≢0
  where open ≡-Reasoning
... | tri> _ _ k<m =
  contradiction (begin
    c                      ≡⟨ sym (coeff-head cx) ⟩
    coeff (c x^ m ∷ xs) m  ≡⟨ eq m ⟩
    coeff (d x^ k ∷ ys) m  ≡⟨ coeff-tail (O.<⇒≢ k<m) ⟩
    coeff ys m             ≡⟨ coeff-above cys (O.asym k<m) ⟩
    0#                     ∎) c≢0
  where open ≡-Reasoning
... | tri≈ _ refl _ = cong₂ _∷_ (cong (_x^ m) c≡d) (ext cxs cys tails)
  where
  open ≡-Reasoning
  c≡d : c ≡ d
  c≡d = trans (sym (coeff-head cx)) (trans (eq m) (coeff-head cy))
  tails : ∀ j → coeff xs j ≡ coeff ys j
  tails j with m ≟ₘ j
  ... | yes refl = trans (coeff-above cxs (O.irrefl refl)) (sym (coeff-above cys (O.irrefl refl)))
  ... | no  m≢j  = trans (sym (coeff-tail m≢j)) (trans (eq j) (coeff-tail m≢j))

poly-ext : {p q : Poly n} → (∀ m → coeff (terms p) m ≡ coeff (terms q) m) → p ≡ q
poly-ext {p = mkPoly xs cx} {mkPoly ys cy} eq =
  ≡-poly (ext (recompute (canon? ⊤ᵇ xs) cx) (recompute (canon? ⊤ᵇ ys) cy) eq)

------------------------------------------------------------------------
-- coeff turns _⊕_ into _+_

private
  C+ : CommutativeMonoid 0ℓ 0ℓ
  C+ = record { isCommutativeMonoid = +-isCommutativeMonoid }

  module Σ = RIGS.Polynomial.Sum K ord C+

  δ : Mon n → Term n → C
  δ m (c x^ k) with k ≟ₘ m
  ... | yes _ = c
  ... | no  _ = 0#

  coeff-δ : ∀ (xs : RawPoly n) m → coeff xs m ≡ Σ.sumᵣ (δ m) xs
  coeff-δ []            m = refl
  coeff-δ (c x^ k ∷ xs) m with k ≟ₘ m
  ... | yes _ = cong (c +_) (coeff-δ xs m)
  ... | no  _ = trans (coeff-δ xs m) (sym (+-identityˡ _))

  δ-linear : ∀ (m : Mon n) → Σ.Linear (δ m)
  δ-linear m = record
    { f-+ = λ c d k → f-+ c d k
    ; f-0 = λ c k c≡0 → f-0 c k c≡0
    }
    where
    f-+ : ∀ c d k → δ m ((c + d) x^ k) ≡ δ m (c x^ k) + δ m (d x^ k)
    f-+ c d k with k ≟ₘ m
    ... | yes _ = refl
    ... | no  _ = sym (+-identityˡ _)
    f-0 : ∀ c k → c ≡ 0# → δ m (c x^ k) ≡ 0#
    f-0 c k c≡0 with k ≟ₘ m
    ... | yes _ = c≡0
    ... | no  _ = refl

coeff-⊕ : ∀ (xs ys : RawPoly n) m → coeff (xs ⊕ ys) m ≡ coeff xs m + coeff ys m
coeff-⊕ xs ys m = begin
  coeff (xs ⊕ ys) m                        ≡⟨ coeff-δ (xs ⊕ ys) m ⟩
  Σ.sumᵣ (δ m) (xs ⊕ ys)                   ≡⟨ Σ.sum-⊕ (δ-linear m) xs ys ⟩
  Σ.sumᵣ (δ m) xs + Σ.sumᵣ (δ m) ys        ≡⟨ sym (cong₂ _+_ (coeff-δ xs m) (coeff-δ ys m)) ⟩
  coeff xs m + coeff ys m                  ∎
  where open ≡-Reasoning

------------------------------------------------------------------------
-- The commutative monoid (Poly n, _+ₚ_, 0ₚ)

+ₚ-identityˡ : (p : Poly n) → 0ₚ +ₚ p ≡ p
+ₚ-identityˡ p = refl

+ₚ-identityʳ : (p : Poly n) → p +ₚ 0ₚ ≡ p
+ₚ-identityʳ (mkPoly []            _) = refl
+ₚ-identityʳ (mkPoly (c x^ m ∷ xs) _) = refl

+ₚ-comm : (p q : Poly n) → p +ₚ q ≡ q +ₚ p
+ₚ-comm p q = poly-ext λ m → begin
  coeff (terms p ⊕ terms q) m         ≡⟨ coeff-⊕ (terms p) (terms q) m ⟩
  coeff (terms p) m + coeff (terms q) m ≡⟨ +-comm _ _ ⟩
  coeff (terms q) m + coeff (terms p) m ≡⟨ sym (coeff-⊕ (terms q) (terms p) m) ⟩
  coeff (terms q ⊕ terms p) m         ∎
  where open ≡-Reasoning

+ₚ-assoc : (p q r : Poly n) → (p +ₚ q) +ₚ r ≡ p +ₚ (q +ₚ r)
+ₚ-assoc p q r = poly-ext λ m → begin
  coeff ((terms p ⊕ terms q) ⊕ terms r) m                   ≡⟨ coeff-⊕ (terms p ⊕ terms q) (terms r) m ⟩
  coeff (terms p ⊕ terms q) m + coeff (terms r) m           ≡⟨ cong (_+ coeff (terms r) m) (coeff-⊕ (terms p) (terms q) m) ⟩
  (coeff (terms p) m + coeff (terms q) m) + coeff (terms r) m ≡⟨ +-assoc _ _ _ ⟩
  coeff (terms p) m + (coeff (terms q) m + coeff (terms r) m) ≡⟨ sym (cong (coeff (terms p) m +_) (coeff-⊕ (terms q) (terms r) m)) ⟩
  coeff (terms p) m + coeff (terms q ⊕ terms r) m           ≡⟨ sym (coeff-⊕ (terms p) (terms q ⊕ terms r) m) ⟩
  coeff (terms p ⊕ (terms q ⊕ terms r)) m                   ∎
  where open ≡-Reasoning

------------------------------------------------------------------------
-- The term action, coefficientwise:  t acting on a coefficient function

act : Term n → (Mon n → C) → Mon n → C
act (c x^ α) g m with α ∣ₘ? m
... | yes _ = c * g (m /ₘ α)
... | no  _ = 0#

act-cong : ∀ (t : Term n) {g h} → (∀ m → g m ≡ h m) → ∀ m → act t g m ≡ act t h m
act-cong (c x^ α) g≗h m with α ∣ₘ? m
... | yes _ = cong (c *_) (g≗h _)
... | no  _ = refl

act-0 : ∀ (α : Mon n) g m → act (0# x^ α) g m ≡ 0#
act-0 α g m with α ∣ₘ? m
... | yes _ = zeroˡ _
... | no  _ = refl

act-+ : ∀ c d (α : Mon n) g m → act ((c + d) x^ α) g m ≡ act (c x^ α) g m + act (d x^ α) g m
act-+ c d α g m with α ∣ₘ? m
... | yes _ = distribʳ _ _ _
... | no  _ = sym (+-identityˡ _)

act-distrib : ∀ (t : Term n) g h m → act t (λ k → g k + h k) m ≡ act t g m + act t h m
act-distrib (c x^ α) g h m with α ∣ₘ? m
... | yes _ = distribˡ _ _ _
... | no  _ = sym (+-identityˡ _)

act-zeroʳ : ∀ (t : Term n) m → act t (λ _ → 0#) m ≡ 0#
act-zeroʳ (c x^ α) m with α ∣ₘ? m
... | yes _ = zeroʳ _
... | no  _ = refl

act-yes : ∀ c (α : Mon n) g {m} → α ∣ₘ m → act (c x^ α) g m ≡ c * g (m /ₘ α)
act-yes c α g {m} α∣m with α ∣ₘ? m
... | yes _    = refl
... | no ¬α∣m  = contradiction α∣m ¬α∣m

act-no : ∀ c (α : Mon n) g {m} → ¬ (α ∣ₘ m) → act (c x^ α) g m ≡ 0#
act-no c α g {m} ¬α∣m with α ∣ₘ? m
... | yes α∣m = contradiction α∣m ¬α∣m
... | no  _   = refl

-- (c d) x^(β α) acts as c x^β after d x^α.  The case analysis is on
-- Dec arguments, not with-clauses, so that the goal keeps the form that
-- act-yes and act-no speak about.
act-assoc : ∀ c d (β α : Mon n) g m
          → act ((c * d) x^ (β ·ₘ α)) g m ≡ act (c x^ β) (act (d x^ α) g) m
act-assoc c d β α g m = by (β ·ₘ α ∣ₘ? m) (β ∣ₘ? m)
  where
  open ≡-Reasoning
  by : Dec (β ·ₘ α ∣ₘ m) → Dec (β ∣ₘ m)
     → act ((c * d) x^ (β ·ₘ α)) g m ≡ act (c x^ β) (act (d x^ α) g) m
  by (yes βα∣m) _ = begin
    act ((c * d) x^ (β ·ₘ α)) g m       ≡⟨ act-yes (c * d) (β ·ₘ α) g βα∣m ⟩
    c * d * g (m /ₘ (β ·ₘ α))           ≡⟨ *-assoc c d _ ⟩
    c * (d * g (m /ₘ (β ·ₘ α)))         ≡⟨ cong (λ j → c * (d * g j)) (sym (/ₘ-/ₘ m β α)) ⟩
    c * (d * g (m /ₘ β /ₘ α))           ≡⟨ cong (c *_) (sym (act-yes d α g (proj₂ split))) ⟩
    c * act (d x^ α) g (m /ₘ β)         ≡⟨ sym (act-yes c β (act (d x^ α) g) (proj₁ split)) ⟩
    act (c x^ β) (act (d x^ α) g) m     ∎
    where split = ∣ₘ-split β α m βα∣m
  by (no ¬βα∣m) (no ¬β∣m) =
    trans (act-no (c * d) (β ·ₘ α) g ¬βα∣m) (sym (act-no c β (act (d x^ α) g) ¬β∣m))
  by (no ¬βα∣m) (yes β∣m) = begin
    act ((c * d) x^ (β ·ₘ α)) g m       ≡⟨ act-no (c * d) (β ·ₘ α) g ¬βα∣m ⟩
    0#                                  ≡⟨ sym (zeroʳ c) ⟩
    c * 0#                              ≡⟨ cong (c *_) (sym (act-no d α g λ α∣ → ¬βα∣m (∣ₘ-join β∣m α∣))) ⟩
    c * act (d x^ α) g (m /ₘ β)         ≡⟨ sym (act-yes c β (act (d x^ α) g) β∣m) ⟩
    act (c x^ β) (act (d x^ α) g) m     ∎

-- act only looks at g (m / α), and only when α ∣ m
act-cong′ : ∀ c (α : Mon n) {g h} m → (α ∣ₘ m → g (m /ₘ α) ≡ h (m /ₘ α))
          → act (c x^ α) g m ≡ act (c x^ α) h m
act-cong′ c α m eq with α ∣ₘ? m
... | yes α∣m = cong (c *_) (eq α∣m)
... | no  _   = refl

-- at α · k the action reads g k
act-hit : ∀ c (α k : Mon n) g → act (c x^ α) g (α ·ₘ k) ≡ c * g k
act-hit c α k g with α ∣ₘ? α ·ₘ k
... | yes _  = cong (λ j → c * g j) (·ₘ-/ₘ α k)
... | no ¬α∣ = contradiction (∣ₘ-·ₘ α k) ¬α∣

coeff-here : ∀ d (k : Mon n) xs → coeff (d x^ k ∷ xs) k ≡ d + coeff xs k
coeff-here d k xs with k ≟ₘ k
... | yes _   = refl
... | no  k≢k = contradiction refl k≢k

-- coefficients of scale and of the term action
coeff-scale : ∀ c α (xs : RawPoly n) m → coeff (scale c α xs) m ≡ act (c x^ α) (coeff xs) m
coeff-scale c α [] m = sym (act-zeroʳ (c x^ α) m)
coeff-scale c α (d x^ k ∷ xs) m with α ·ₘ k ≟ₘ m
... | yes refl = begin
  c * d + coeff (scale c α xs) (α ·ₘ k)       ≡⟨ cong (c * d +_) (trans (coeff-scale c α xs (α ·ₘ k)) (act-hit c α k (coeff xs))) ⟩
  c * d + c * coeff xs k                      ≡⟨ sym (distribˡ c d _) ⟩
  c * (d + coeff xs k)                        ≡⟨ cong (c *_) (sym (coeff-here d k xs)) ⟩
  c * coeff (d x^ k ∷ xs) k                   ≡⟨ sym (act-hit c α k (coeff (d x^ k ∷ xs))) ⟩
  act (c x^ α) (coeff (d x^ k ∷ xs)) (α ·ₘ k) ∎
  where open ≡-Reasoning
... | no αk≢m =
  trans (coeff-scale c α xs m)
        (act-cong′ c α m λ α∣m → sym (coeff-tail λ k≡m/α → αk≢m (trans (cong (α ·ₘ_) k≡m/α) (/ₘ-correct α∣m))))

coeff-⊙ : ∀ t (xs : RawPoly n) m → coeff (t ⊙ xs) m ≡ act t (coeff xs) m
coeff-⊙ (c x^ α) xs m with c ≟ᶜ 0#
... | yes refl = sym (act-0 α (coeff xs) m)
... | no  _    = coeff-scale c α xs m

------------------------------------------------------------------------
-- Leading terms from coefficients

coeff-lm : (p : Poly n) → coeff (terms p) (lm p) ≡ lc p
coeff-lm (mkPoly []            _ ) = refl
coeff-lm (mkPoly (c x^ m ∷ xs) cx) = coeff-head (recompute (canon? ⊤ᵇ (c x^ m ∷ xs)) cx)

-- above the leading monomial, every coefficient is zero
coeff-gt : (p : Poly n) {k : Mon n} → lm p < k → coeff (terms p) k ≡ 0#
coeff-gt (mkPoly []            _ ) _ = refl
coeff-gt (mkPoly (c x^ m ∷ xs) cx) m<k with recompute (canon? ⊤ᵇ (c x^ m ∷ xs)) cx
... | cons _ _ cxs = trans (coeff-tail (O.<⇒≢ m<k)) (coeff-above cxs (O.asym m<k))

-- a non-zero coefficient with only zeros above it is the leading term
lt-char : (p : Poly n) {c : C} {m : Mon n} → c ≢ 0# → coeff (terms p) m ≡ c
        → (∀ {k} → m < k → coeff (terms p) k ≡ 0#) → lt p ≡ c x^ m
lt-char (mkPoly [] _) c≢0 eq _ = contradiction (sym eq) c≢0
lt-char p@(mkPoly (c′ x^ m′ ∷ xs) cx) {c} {m} c≢0 eq above
  with recompute (canon? ⊤ᵇ (c′ x^ m′ ∷ xs)) cx
... | cx′@(cons c′≢0 _ _) with compare m m′
...   | tri< m<m′ _ _ = contradiction (trans (sym (coeff-head cx′)) (above m<m′)) c′≢0
...   | tri> _ _ m′<m = contradiction (trans (sym eq) (coeff-gt p m′<m)) c≢0
...   | tri≈ _ refl _ = cong (_x^ m) (trans (sym (coeff-head cx′)) eq)

coeff-+ₚ : ∀ (p q : Poly n) m → coeff (terms (p +ₚ q)) m ≡ coeff (terms p) m + coeff (terms q) m
coeff-+ₚ (mkPoly xs _) (mkPoly ys _) m = coeff-⊕ xs ys m

coeff-·ₚ : ∀ (t : Term n) p m → coeff (terms (t ·ₚ p)) m ≡ act t (coeff (terms p)) m
coeff-·ₚ t (mkPoly xs _) m = coeff-⊙ t xs m

-- (c x^ α) · p has coefficient c · lc p at α · lm p, and nothing above
coeff-·ₚ-top : ∀ c (α : Mon n) p → coeff (terms ((c x^ α) ·ₚ p)) (α ·ₘ lm p) ≡ c * lc p
coeff-·ₚ-top c α p =
  trans (coeff-·ₚ (c x^ α) p (α ·ₘ lm p))
        (trans (act-hit c α (lm p) (coeff (terms p))) (cong (c *_) (coeff-lm p)))

coeff-·ₚ-gt : ∀ c (α : Mon n) p {k} → α ·ₘ lm p < k → coeff (terms ((c x^ α) ·ₚ p)) k ≡ 0#
coeff-·ₚ-gt c α p {k} αm<k = trans (coeff-·ₚ (c x^ α) p k) (go (α ∣ₘ? k))
  where
  go : Dec (α ∣ₘ k) → act (c x^ α) (coeff (terms p)) k ≡ 0#
  go (no ¬α∣k) = act-no c α _ ¬α∣k
  go (yes α∣k) = trans (act-yes c α _ α∣k) (trans (cong (c *_) (coeff-gt p above)) (zeroʳ c))
    where
    above : lm p < k /ₘ α
    above with compare (lm p) (k /ₘ α)
    ... | tri< m<k′ _ _ = m<k′
    ... | tri≈ _ m≡k′ _ = contradiction (trans (cong (α ·ₘ_) m≡k′) (/ₘ-correct α∣k)) (O.<⇒≢ αm<k)
    ... | tri> _ _ k′<m = contradiction (subst (_< α ·ₘ lm p) (/ₘ-correct α∣k) (O.·-monoʳ α k′<m)) (O.asym αm<k)

------------------------------------------------------------------------
-- The term action on polynomials: a module over the monoid of terms

_*ₜ_ : Term n → Term n → Term n
(c x^ β) *ₜ (d x^ α) = (c * d) x^ (β ·ₘ α)

·ₚ-+ : ∀ (t : Term n) p q → t ·ₚ (p +ₚ q) ≡ t ·ₚ p +ₚ t ·ₚ q
·ₚ-+ t p q = poly-ext λ m → begin
  coeff (t ⊙ (terms p ⊕ terms q)) m                       ≡⟨ coeff-⊙ t (terms p ⊕ terms q) m ⟩
  act t (coeff (terms p ⊕ terms q)) m                     ≡⟨ act-cong t (coeff-⊕ (terms p) (terms q)) m ⟩
  act t (λ k → coeff (terms p) k + coeff (terms q) k) m   ≡⟨ act-distrib t _ _ m ⟩
  act t (coeff (terms p)) m + act t (coeff (terms q)) m   ≡⟨ sym (cong₂ _+_ (coeff-⊙ t (terms p) m) (coeff-⊙ t (terms q) m)) ⟩
  coeff (t ⊙ terms p) m + coeff (t ⊙ terms q) m           ≡⟨ sym (coeff-⊕ (t ⊙ terms p) (t ⊙ terms q) m) ⟩
  coeff (t ⊙ terms p ⊕ t ⊙ terms q) m                     ∎
  where open ≡-Reasoning

·ₚ-assoc : ∀ (s t : Term n) p → (s *ₜ t) ·ₚ p ≡ s ·ₚ (t ·ₚ p)
·ₚ-assoc (c x^ β) (d x^ α) p = poly-ext λ m → begin
  coeff (((c * d) x^ (β ·ₘ α)) ⊙ terms p) m           ≡⟨ coeff-⊙ ((c * d) x^ (β ·ₘ α)) (terms p) m ⟩
  act ((c * d) x^ (β ·ₘ α)) (coeff (terms p)) m       ≡⟨ act-assoc c d β α (coeff (terms p)) m ⟩
  act (c x^ β) (act (d x^ α) (coeff (terms p))) m     ≡⟨ sym (act-cong (c x^ β) (coeff-⊙ (d x^ α) (terms p)) m) ⟩
  act (c x^ β) (coeff ((d x^ α) ⊙ terms p)) m         ≡⟨ sym (coeff-⊙ (c x^ β) ((d x^ α) ⊙ terms p) m) ⟩
  coeff ((c x^ β) ⊙ ((d x^ α) ⊙ terms p)) m           ∎
  where open ≡-Reasoning

·ₚ-distribʳ : ∀ c d (α : Mon n) p → (c x^ α) ·ₚ p +ₚ (d x^ α) ·ₚ p ≡ ((c + d) x^ α) ·ₚ p
·ₚ-distribʳ c d α p = poly-ext λ m → begin
  coeff ((c x^ α) ⊙ terms p ⊕ (d x^ α) ⊙ terms p) m        ≡⟨ coeff-⊕ ((c x^ α) ⊙ terms p) ((d x^ α) ⊙ terms p) m ⟩
  coeff ((c x^ α) ⊙ terms p) m + coeff ((d x^ α) ⊙ terms p) m ≡⟨ cong₂ _+_ (coeff-⊙ (c x^ α) (terms p) m) (coeff-⊙ (d x^ α) (terms p) m) ⟩
  act (c x^ α) (coeff (terms p)) m + act (d x^ α) (coeff (terms p)) m ≡⟨ sym (act-+ c d α (coeff (terms p)) m) ⟩
  act ((c + d) x^ α) (coeff (terms p)) m                  ≡⟨ sym (coeff-⊙ ((c + d) x^ α) (terms p) m) ⟩
  coeff (((c + d) x^ α) ⊙ terms p) m                      ∎
  where open ≡-Reasoning

·ₚ-identity : ∀ (p : Poly n) → (1# x^ 1ₘ) ·ₚ p ≡ p
·ₚ-identity p = poly-ext λ m → begin
  coeff ((1# x^ 1ₘ) ⊙ terms p) m         ≡⟨ coeff-⊙ (1# x^ 1ₘ) (terms p) m ⟩
  act (1# x^ 1ₘ) (coeff (terms p)) m     ≡⟨ act-yes 1# 1ₘ (coeff (terms p)) (1ₘ-∣ m) ⟩
  1# * coeff (terms p) (m /ₘ 1ₘ)         ≡⟨ *-identityˡ _ ⟩
  coeff (terms p) (m /ₘ 1ₘ)              ≡⟨ cong (coeff (terms p)) (/ₘ-1ₘ m) ⟩
  coeff (terms p) m                      ∎
  where open ≡-Reasoning

·ₚ-zeroˡ : ∀ (α : Mon n) p → (0# x^ α) ·ₚ p ≡ 0ₚ
·ₚ-zeroˡ α p = poly-ext λ m → trans (coeff-⊙ (0# x^ α) (terms p) m) (act-0 α (coeff (terms p)) m)

·ₚ-zeroʳ : ∀ (t : Term n) → t ·ₚ 0ₚ ≡ 0ₚ
·ₚ-zeroʳ (c x^ α) with c ≟ᶜ 0#
... | yes _ = refl
... | no  _ = refl

------------------------------------------------------------------------
-- Multiplication is the linear extension of the term action in its
-- first argument

private
  act-linear : ∀ (g : Mon n → C) m → Σ.Linear (λ (t : Term n) → act t g m)
  act-linear g m = record
    { f-+ = λ c d α → act-+ c d α g m
    ; f-0 = λ c α c≡0 → trans (cong (λ x → act (x x^ α) g m) c≡0) (act-0 α g m)
    }

coeff-⊛ : ∀ (xs ys : RawPoly n) m → coeff (xs ⊛ ys) m ≡ Σ.sumᵣ (λ t → act t (coeff ys) m) xs
coeff-⊛ []       ys m = refl
coeff-⊛ (t ∷ xs) ys m = begin
  coeff (t ⊙ ys ⊕ xs ⊛ ys) m                          ≡⟨ coeff-⊕ (t ⊙ ys) (xs ⊛ ys) m ⟩
  coeff (t ⊙ ys) m + coeff (xs ⊛ ys) m                ≡⟨ cong₂ _+_ (coeff-⊙ t ys m) (coeff-⊛ xs ys m) ⟩
  act t (coeff ys) m + Σ.sumᵣ (λ t → act t (coeff ys) m) xs ∎
  where open ≡-Reasoning

*ₚ-+ˡ : ∀ (p p′ q : Poly n) → (p +ₚ p′) *ₚ q ≡ p *ₚ q +ₚ p′ *ₚ q
*ₚ-+ˡ p p′ q = poly-ext go
  where
  go : ∀ m → coeff ((terms p ⊕ terms p′) ⊛ terms q) m ≡ coeff (terms p ⊛ terms q ⊕ terms p′ ⊛ terms q) m
  go m = begin
    coeff ((terms p ⊕ terms p′) ⊛ terms q) m                   ≡⟨ coeff-⊛ (terms p ⊕ terms p′) (terms q) m ⟩
    Σ.sumᵣ f (terms p ⊕ terms p′)                              ≡⟨ Σ.sum-⊕ (act-linear (coeff (terms q)) m) (terms p) (terms p′) ⟩
    Σ.sumᵣ f (terms p) + Σ.sumᵣ f (terms p′)                   ≡⟨ sym (cong₂ _+_ (coeff-⊛ (terms p) (terms q) m) (coeff-⊛ (terms p′) (terms q) m)) ⟩
    coeff (terms p ⊛ terms q) m + coeff (terms p′ ⊛ terms q) m ≡⟨ sym (coeff-⊕ (terms p ⊛ terms q) (terms p′ ⊛ terms q) m) ⟩
    coeff (terms p ⊛ terms q ⊕ terms p′ ⊛ terms q) m           ∎
    where
    open ≡-Reasoning
    f = λ (t : Term _) → act t (coeff (terms q)) m

*ₚ-zeroˡ : ∀ (q : Poly n) → 0ₚ *ₚ q ≡ 0ₚ
*ₚ-zeroˡ q = refl

-- a single term, as a polynomial.  Defined and used through a Dec
-- argument: the with-clause version makes Agda 2.8.0.2 report an
-- internal error (__IMPOSSIBLE__ in Substitute/Class.hs).
termₚ′ : ∀ c (α : Mon n) → Dec (c ≡ 0#) → Poly n
termₚ′ c α (yes _)   = 0ₚ
termₚ′ c α (no  c≢0) = mkPoly (c x^ α ∷ []) (cons c≢0 tt [])

termₚ : Term n → Poly n
termₚ (c x^ α) = termₚ′ c α (c ≟ᶜ 0#)

termₚ-* : ∀ (t : Term n) q → termₚ t *ₚ q ≡ t ·ₚ q
termₚ-* (c x^ α) q = go (c ≟ᶜ 0#)
  where
  go : (D : Dec (c ≡ 0#)) → termₚ′ c α D *ₚ q ≡ (c x^ α) ·ₚ q
  go (yes c≡0) = sym (trans (cong (λ x → (x x^ α) ·ₚ q) c≡0) (·ₚ-zeroˡ α q))
  go (no  _)   = +ₚ-identityʳ ((c x^ α) ·ₚ q)

------------------------------------------------------------------------
-- With a ring of coefficients: (Poly n, _+ₚ_, 0ₚ, -ₚ_) is an abelian
-- group

module Ring (isRing : IsCommutativeRing _≡_ _+_ _*_ -_ 0# 1#) where

  open IsCommutativeRing isRing using (-‿inverseʳ)
  open import Algebra.Properties.Ring (record { isRing = IsCommutativeRing.isRing isRing })
    using (-0#≈0#; -‿+-comm; -‿distribˡ-*)

  coeff-negate : ∀ (xs : RawPoly n) m → coeff (negate xs) m ≡ - coeff xs m
  coeff-negate []            m = sym -0#≈0#
  coeff-negate (c x^ k ∷ xs) m with k ≟ₘ m
  ... | yes _ = trans (cong (- c +_) (coeff-negate xs m)) (-‿+-comm _ _)
  ... | no  _ = coeff-negate xs m

  +ₚ-inverseʳ : (p : Poly n) → p +ₚ -ₚ p ≡ 0ₚ
  +ₚ-inverseʳ p = poly-ext λ m → begin
    coeff (terms p ⊕ negate (terms p)) m          ≡⟨ coeff-⊕ (terms p) (negate (terms p)) m ⟩
    coeff (terms p) m + coeff (negate (terms p)) m ≡⟨ cong (coeff (terms p) m +_) (coeff-negate (terms p) m) ⟩
    coeff (terms p) m + - coeff (terms p) m       ≡⟨ -‿inverseʳ _ ⟩
    0#                                            ∎
    where open ≡-Reasoning

  act-neg : ∀ c (α : Mon n) g m → act ((- c) x^ α) g m ≡ - act (c x^ α) g m
  act-neg c α g m with α ∣ₘ? m
  ... | yes _ = sym (-‿distribˡ-* c _)
  ... | no  _ = sym -0#≈0#

  ·ₚ-neg : ∀ c (α : Mon n) p → ((- c) x^ α) ·ₚ p ≡ -ₚ ((c x^ α) ·ₚ p)
  ·ₚ-neg c α p = poly-ext λ m → begin
    coeff (((- c) x^ α) ⊙ terms p) m          ≡⟨ coeff-⊙ ((- c) x^ α) (terms p) m ⟩
    act ((- c) x^ α) (coeff (terms p)) m      ≡⟨ act-neg c α (coeff (terms p)) m ⟩
    - act (c x^ α) (coeff (terms p)) m        ≡⟨ cong -_ (sym (coeff-⊙ (c x^ α) (terms p) m)) ⟩
    - coeff ((c x^ α) ⊙ terms p) m            ≡⟨ sym (coeff-negate ((c x^ α) ⊙ terms p) m) ⟩
    coeff (negate ((c x^ α) ⊙ terms p)) m     ∎
    where open ≡-Reasoning

  -ₚ-+ : (p q : Poly n) → -ₚ (p +ₚ q) ≡ -ₚ p +ₚ -ₚ q
  -ₚ-+ p q = poly-ext λ m → begin
    coeff (negate (terms p ⊕ terms q)) m                     ≡⟨ coeff-negate (terms p ⊕ terms q) m ⟩
    - coeff (terms p ⊕ terms q) m                            ≡⟨ cong -_ (coeff-⊕ (terms p) (terms q) m) ⟩
    - (coeff (terms p) m + coeff (terms q) m)                ≡⟨ sym (-‿+-comm _ _) ⟩
    - coeff (terms p) m + - coeff (terms q) m                ≡⟨ sym (cong₂ _+_ (coeff-negate (terms p) m) (coeff-negate (terms q) m)) ⟩
    coeff (negate (terms p)) m + coeff (negate (terms q)) m  ≡⟨ sym (coeff-⊕ (negate (terms p)) (negate (terms q)) m) ⟩
    coeff (negate (terms p) ⊕ negate (terms q)) m            ∎
    where open ≡-Reasoning

  -- (h +ₚ r) -ₚ h ≡ r
  +ₚ-cancelˡ : (h r : Poly n) → (h +ₚ r) -ₚ h ≡ r
  +ₚ-cancelˡ h r = begin
    (h +ₚ r) +ₚ -ₚ h   ≡⟨ cong (_+ₚ -ₚ h) (+ₚ-comm h r) ⟩
    (r +ₚ h) +ₚ -ₚ h   ≡⟨ +ₚ-assoc r h (-ₚ h) ⟩
    r +ₚ (h +ₚ -ₚ h)   ≡⟨ cong (r +ₚ_) (+ₚ-inverseʳ h) ⟩
    r +ₚ 0ₚ            ≡⟨ +ₚ-identityʳ r ⟩
    r                  ∎
    where open ≡-Reasoning

  -- f ≡ h +ₚ (f -ₚ h)
  +ₚ-cancel : (f h : Poly n) → f ≡ h +ₚ (f -ₚ h)
  +ₚ-cancel f h = sym (begin
    h +ₚ (f +ₚ -ₚ h)   ≡⟨ cong (h +ₚ_) (+ₚ-comm f (-ₚ h)) ⟩
    h +ₚ (-ₚ h +ₚ f)   ≡⟨ sym (+ₚ-assoc h (-ₚ h) f) ⟩
    (h +ₚ -ₚ h) +ₚ f   ≡⟨ cong (_+ₚ f) (+ₚ-inverseʳ h) ⟩
    0ₚ +ₚ f            ≡⟨ +ₚ-identityˡ f ⟩
    f                  ∎)
    where open ≡-Reasoning
