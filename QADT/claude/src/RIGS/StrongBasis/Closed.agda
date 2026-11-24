{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- G-closedness of lists and the one-pass lemma (brief 4.4, T1 of A4)
--
--   tpairₜ s t   the gcd·lcm term of two terms:  tpair f g = tpairₜ (lt f) (lt g)
--   Div L t      some element of L has a leading term strongly dividing t
--   Closed L     G-closedness of a list: Div L (tpair f g) for all f, g ∈ L
--   gpoly-lt     lt (gpoly f g) ≡ tpair f g  when gcd (lc f) (lc g) ≠ 0
--   one-pass     the combinatorial core of T1.  Let G be closed, F contain
--                G and h, every tpair h g with g ∈ G be divisible in F, and
--                every element of F be old (in G), h itself, or have
--                leading term tpair h g for some g ∈ G.  Then F is closed.
--
-- The proof of one-pass is the sketch of brief 4.4.  For old g₁, g₂ with
-- lt g₃ ∣ₜ tpair g₁ g₂, the term tpair h g₃ divides the terms of the
-- pairs (gpoly h g₁, g₂) and (gpoly h g₁, gpoly h g₂) (tpairₜ-3, -4).
------------------------------------------------------------------------

open import RIGS.Monomial.Order using (MonomialOrder)

module RIGS.StrongBasis.Closed (ord : ∀ {n} → MonomialOrder n) where

open import Data.Integer.Base as ℤ using (ℤ; 0ℤ)
import Data.Integer.Properties as ℤ
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂; module ≡-Reasoning)
open import Relation.Nullary.Negation.Core using (contradiction)

open import RIGS.Coefficient.Integer
open import RIGS.Monomial
open import RIGS.Polynomial.Base ℤ-coefficients ord
open import RIGS.Polynomial.Properties ℤ-coefficients ord
open import RIGS.StrongBasis.Base ord

private
  variable
    n : ℕ

------------------------------------------------------------------------
-- Terms

tpairₜ : Term n → Term n → Term n
tpairₜ s t = gcd (coeffOf s) (coeffOf t) x^ lcmₘ (monOf s) (monOf t)

∣ₜ-intro : ∀ (s t : Term n) → coeffOf s ∣ coeffOf t → monOf s ∣ₘ monOf t → s ∣ₜ t
∣ₜ-intro (a x^ α) (c x^ γ) a∣c α∣γ = a∣c , α∣γ

∣ₜ-coeff : ∀ (s t : Term n) → s ∣ₜ t → coeffOf s ∣ coeffOf t
∣ₜ-coeff (a x^ α) (c x^ γ) = proj₁

∣ₜ-mon : ∀ (s t : Term n) → s ∣ₜ t → monOf s ∣ₘ monOf t
∣ₜ-mon (a x^ α) (c x^ γ) = proj₂

∣ₜ-refl : (t : Term n) → t ∣ₜ t
∣ₜ-refl (c x^ m) = ∣-refl , ∣ₘ-refl m

∣ₜ-trans : ∀ (s t u : Term n) → s ∣ₜ t → t ∣ₜ u → s ∣ₜ u
∣ₜ-trans (a x^ α) (b x^ β) (c x^ γ) (a∣b , α∣β) (b∣c , β∣γ) = ∣-trans a∣b b∣c , ∣ₘ-trans α∣β β∣γ

tpairₜ-comm : ∀ (s t : Term n) → tpairₜ s t ∣ₜ tpairₜ t s
tpairₜ-comm (a x^ α) (b x^ β) =
  gcd-greatest (gcd∣ʳ a b) (gcd∣ˡ a b) , lcm-least (lcm-∣ʳ β α) (lcm-∣ˡ β α)

-- s divides its term with t when its coefficient divides t's
tpairₜ-left : ∀ (s t : Term n) → coeffOf s ∣ coeffOf t → s ∣ₜ tpairₜ s t
tpairₜ-left (a x^ α) (b x^ β) a∣b = gcd-greatest ∣-refl a∣b , lcm-∣ˡ α β

-- the two divisibilities of the one-pass lemma
tpairₜ-3 : ∀ (a b c w : Term n) → w ∣ₜ tpairₜ b c → tpairₜ a w ∣ₜ tpairₜ (tpairₜ a b) c
tpairₜ-3 (a x^ α) (b x^ β) (c x^ γ) (w x^ ω) (w∣ , ω∣) =
  gcd-greatest (gcd-greatest (gcd∣ˡ a w) (∣-trans g∣ (gcd∣ˡ b c))) (∣-trans g∣ (gcd∣ʳ b c)) ,
  lcm-least (∣ₘ-trans (lcm-∣ˡ α β) (lcm-∣ˡ αβ γ))
            (∣ₘ-trans ω∣ (lcm-least (∣ₘ-trans (lcm-∣ʳ α β) (lcm-∣ˡ αβ γ)) (lcm-∣ʳ αβ γ)))
  where
  αβ = lcmₘ α β
  g∣ : gcd a w ∣ gcd b c
  g∣ = ∣-trans (gcd∣ʳ a w) w∣

tpairₜ-4 : ∀ (a b c w : Term n) → w ∣ₜ tpairₜ b c
         → tpairₜ a w ∣ₜ tpairₜ (tpairₜ a b) (tpairₜ a c)
tpairₜ-4 (a x^ α) (b x^ β) (c x^ γ) (w x^ ω) (w∣ , ω∣) =
  gcd-greatest (gcd-greatest (gcd∣ˡ a w) (∣-trans g∣ (gcd∣ˡ b c)))
               (gcd-greatest (gcd∣ˡ a w) (∣-trans g∣ (gcd∣ʳ b c))) ,
  lcm-least (∣ₘ-trans (lcm-∣ˡ α β) (lcm-∣ˡ αβ αγ))
            (∣ₘ-trans ω∣ (lcm-least (∣ₘ-trans (lcm-∣ʳ α β) (lcm-∣ˡ αβ αγ))
                                    (∣ₘ-trans (lcm-∣ʳ α γ) (lcm-∣ʳ αβ αγ))))
  where
  αβ = lcmₘ α β
  αγ = lcmₘ α γ
  g∣ : gcd a w ∣ gcd b c
  g∣ = ∣-trans (gcd∣ʳ a w) w∣

------------------------------------------------------------------------
-- Lists

Div : List (Poly n) → Term n → Set
Div L t = Σ[ z ∈ Poly _ ] z ∈ L × lt z ∣ₜ t

Closed : List (Poly n) → Set
Closed L = ∀ {f g} → f ∈ L → g ∈ L → Div L (tpair f g)

------------------------------------------------------------------------
-- The leading term of a G-polynomial:  u·a + v·b = gcd a b at the lcm,
-- and nothing above it

gpoly-lt : (f g : Poly n) → gcdₚ f g ≢ 0ℤ → lt (gpoly f g) ≡ tpair f g
gpoly-lt f g d≢0 = lt-char (gpoly f g) d≢0 top above
  where
  open ≡-Reasoning
  a = lc f
  b = lc g
  τ = lcmₚ f g
  u = bezout-u a b
  v = bezout-v a b
  P = (u x^ (τ /ₘ lm f)) ·ₚ f
  Q = (v x^ (τ /ₘ lm g)) ·ₚ g
  τf : (τ /ₘ lm f) ·ₘ lm f ≡ τ
  τf = trans (·ₘ-comm (τ /ₘ lm f) (lm f)) (/ₘ-correct (lcm-∣ˡ (lm f) (lm g)))
  τg : (τ /ₘ lm g) ·ₘ lm g ≡ τ
  τg = trans (·ₘ-comm (τ /ₘ lm g) (lm g)) (/ₘ-correct (lcm-∣ʳ (lm f) (lm g)))
  top : coeff (terms (P +ₚ Q)) τ ≡ gcd a b
  top = begin
    coeff (terms (P +ₚ Q)) τ                 ≡⟨ coeff-+ₚ P Q τ ⟩
    coeff (terms P) τ ℤ.+ coeff (terms Q) τ  ≡⟨ cong₂ ℤ._+_
        (subst (λ m → coeff (terms P) m ≡ u ℤ.* a) τf (coeff-·ₚ-top u (τ /ₘ lm f) f))
        (subst (λ m → coeff (terms Q) m ≡ v ℤ.* b) τg (coeff-·ₚ-top v (τ /ₘ lm g) g)) ⟩
    u ℤ.* a ℤ.+ v ℤ.* b                      ≡⟨ sym (bezout a b) ⟩
    gcd a b                                  ∎
  above : ∀ {k} → τ < k → coeff (terms (P +ₚ Q)) k ≡ 0ℤ
  above {k} τ<k = trans (coeff-+ₚ P Q k)
    (cong₂ ℤ._+_ (coeff-·ₚ-gt u (τ /ₘ lm f) f (subst (_< k) (sym τf) τ<k))
                 (coeff-·ₚ-gt v (τ /ₘ lm g) g (subst (_< k) (sym τg) τ<k)))

-- a polynomial with a non-zero leading coefficient is non-zero
lc-nonZero : (f : Poly n) → lc f ≢ 0ℤ → NonZero f
lc-nonZero (mkPoly []      _) lc≢0 = contradiction refl lc≢0
lc-nonZero (mkPoly (_ ∷ _) _) _    = λ ()

------------------------------------------------------------------------
-- The one-pass lemma

-- how an element f of the list after one pass arose
data Kind (G : List (Poly n)) (h f : Poly n) : Set where
  old : f ∈ G → Kind G h f
  new : f ≡ h → Kind G h f
  gp  : ∀ {g} → g ∈ G → lt f ≡ tpair h g → Kind G h f

module OnePass {G F : List (Poly n)} {h : Poly n}
  (closed : Closed G) (G⊆F : G ⊆ F) (h∈F : h ∈ F)
  (hit : ∀ {g} → g ∈ G → Div F (tpair h g)) where

  private
    up : ∀ {t u} → t ∣ₜ u → Div F t → Div F u
    up {t} {u} t∣u (z , z∈ , z∣t) = z , z∈ , ∣ₜ-trans (lt z) t u z∣t t∣u

    swap : ∀ {f g} → Div F (tpair f g) → Div F (tpair g f)
    swap {f} {g} = up (tpairₜ-comm (lt f) (lt g))

    -- through an old element below the pair (g₁, g₂) and its hit
    via : ∀ {g₁ g₂ u} → g₁ ∈ G → g₂ ∈ G
        → (∀ w → w ∣ₜ tpair g₁ g₂ → tpairₜ (lt h) w ∣ₜ u) → Div F u
    via g₁∈ g₂∈ k = let (g₃ , g₃∈ , g₃∣) = closed g₁∈ g₂∈ in up (k (lt g₃) g₃∣) (hit g₃∈)

    gp-new : ∀ {f g} → f ∈ F → lt f ≡ tpair h g → Div F (tpair f h)
    gp-new {f} {g} f∈ e =
      f , f∈ , tpairₜ-left (lt f) (lt h) (subst (_∣ lc h) (sym (cong coeffOf e)) (gcd∣ˡ (lc h) (lc g)))

    gp-old : ∀ {f g₁ g₂} → g₁ ∈ G → lt f ≡ tpair h g₁ → g₂ ∈ G → Div F (tpair f g₂)
    gp-old {f} {g₁} {g₂} a e b = via a b λ w w∣ →
      subst (λ t → tpairₜ (lt h) w ∣ₜ tpairₜ t (lt g₂)) (sym e) (tpairₜ-3 (lt h) (lt g₁) (lt g₂) w w∣)

    gp-gp : ∀ {f g g₁ g₂} → g₁ ∈ G → lt f ≡ tpair h g₁ → g₂ ∈ G → lt g ≡ tpair h g₂
          → Div F (tpair f g)
    gp-gp {f} {g} {g₁} {g₂} a e₁ b e₂ = via a b λ w w∣ →
      subst₂ (λ t t′ → tpairₜ (lt h) w ∣ₜ tpairₜ t t′) (sym e₁) (sym e₂)
             (tpairₜ-4 (lt h) (lt g₁) (lt g₂) w w∣)

    pair : ∀ {f g} → f ∈ F → g ∈ F → Kind G h f → Kind G h g → Div F (tpair f g)
    pair _ _ (old a) (old b) = let (z , z∈ , z∣) = closed a b in z , G⊆F z∈ , z∣
    pair {f} _ _ (old a) (new refl) = swap {h} {f} (hit a)
    pair _ _ (new refl) (old b) = hit b
    pair _ _ (new refl) (new refl) = h , h∈F , tpairₜ-left (lt h) (lt h) ∣-refl
    pair {g = g} _ g∈ (new refl) (gp {g₂} b e) = swap {g} {h} (gp-new {g} {g₂} g∈ e)
    pair {f} f∈ _ (gp {g₁} a e) (new refl) = gp-new {f} {g₁} f∈ e
    pair {f} {g} _ _ (gp {g₁} a e) (old b) = gp-old {f} {g₁} {g} a e b
    pair {f} {g} _ _ (old b) (gp {g₁} a e) = swap {g} {f} (gp-old {g} {g₁} {f} a e b)
    pair {f} {g} _ _ (gp {g₁} a e₁) (gp {g₂} b e₂) = gp-gp {f} {g} {g₁} {g₂} a e₁ b e₂

  one-pass : (∀ {f} → f ∈ F → Kind G h f) → Closed F
  one-pass kind f∈ g∈ = pair f∈ g∈ (kind f∈) (kind g∈)
