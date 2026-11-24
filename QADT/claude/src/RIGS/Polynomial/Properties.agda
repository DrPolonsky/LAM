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
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Function.Base using (_∘_)
open import Level using (0ℓ)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; isEquivalence; module ≡-Reasoning)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no; recompute)
open import Relation.Nullary.Negation.Core using (¬_; contradiction)

open import RIGS.Monomial
open import RIGS.Polynomial.Base K ord
import RIGS.Polynomial.Sum
open Coefficients K
  using (_+_; _*_; -_; 0#; 1#; +-identityˡ; +-identityʳ; +-comm; +-assoc; +-isCommutativeMonoid)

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
-- With a ring of coefficients: (Poly n, _+ₚ_, 0ₚ, -ₚ_) is an abelian
-- group

module Ring (isRing : IsCommutativeRing _≡_ _+_ _*_ -_ 0# 1#) where

  open IsCommutativeRing isRing using (-‿inverseʳ)
  open import Algebra.Properties.Ring (record { isRing = IsCommutativeRing.isRing isRing })
    using (-0#≈0#; -‿+-comm)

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

  -- f ≡ h +ₚ (f -ₚ h)
  +ₚ-cancel : (f h : Poly n) → f ≡ h +ₚ (f -ₚ h)
  +ₚ-cancel f h = sym (begin
    h +ₚ (f +ₚ -ₚ h)   ≡⟨ cong (h +ₚ_) (+ₚ-comm f (-ₚ h)) ⟩
    h +ₚ (-ₚ h +ₚ f)   ≡⟨ sym (+ₚ-assoc h (-ₚ h) f) ⟩
    (h +ₚ -ₚ h) +ₚ f   ≡⟨ cong (_+ₚ f) (+ₚ-inverseʳ h) ⟩
    0ₚ +ₚ f            ≡⟨ +ₚ-identityˡ f ⟩
    f                  ∎)
    where open ≡-Reasoning
