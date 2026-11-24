{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- Evaluation of polynomials in an almost commutative ring, and the
-- identity checker (SPEC 6.1; L2, L3).
--
-- The target R is any AlmostCommutativeRing of stdlib, which covers
-- commutative rings (fromCommutativeRing) and commutative semirings
-- (fromCommutativeSemiring) up to an arbitrary setoid equality _≈_.
-- Coefficients are interpreted by a morphism φ.  Every proof is by
-- setoid reasoning from the laws of R and of φ: no rewrite, and no
-- transport along ≡ on the carrier of R.  The only ≡ used is between
-- coefficients, monomials and polynomials, which are syntax.
------------------------------------------------------------------------

open import Algebra.Solver.Ring.AlmostCommutativeRing
  using (AlmostCommutativeRing; _-Raw-AlmostCommutative⟶_)
open import RIGS.Coefficient using (Coefficients)
open import RIGS.Monomial.Order using (MonomialOrder)

module RIGS.Polynomial.Eval
  (K : Coefficients) (ord : ∀ {n} → MonomialOrder n)
  {r ℓ} (R : AlmostCommutativeRing r ℓ)
  (φ : Coefficients.rawRing K -Raw-AlmostCommutative⟶ R) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
open import Relation.Nullary.Decidable.Core using (yes; no)

open import RIGS.Monomial
open import RIGS.Polynomial.Base K ord
open import RIGS.Polynomial.Expr K ord
private
  module K = Coefficients K

open AlmostCommutativeRing R hiding (zero)
open _-Raw-AlmostCommutative⟶_ φ renaming (⟦_⟧ to ⟦_⟧ᶜ)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup
  using () renaming (interchange to *-interchange)
import RIGS.Polynomial.Sum K ord +-commutativeMonoid as Σ

private
  variable
    n : ℕ

------------------------------------------------------------------------
-- Semantics

Env : ℕ → Set r
Env n = Vec Carrier n

infixr 8 _^_
_^_ : Carrier → ℕ → Carrier
x ^ zero  = 1#
x ^ suc k = x * x ^ k

-- monomials and terms are evaluated against an environment given as a
-- function, so that the tail of x ∷ ρ is ρ definitionally
⟦_⟧ₘ : Mon n → (Fin n → Carrier) → Carrier
⟦ []    ⟧ₘ g = 1#
⟦ a ∷ m ⟧ₘ g = g zero ^ a * ⟦ m ⟧ₘ (g ∘ suc)

⟦_⟧ₜ : Term n → (Fin n → Carrier) → Carrier
⟦ c x^ m ⟧ₜ g = ⟦ c ⟧ᶜ * ⟦ m ⟧ₘ g

⟦_⟧ᵣ : RawPoly n → (Fin n → Carrier) → Carrier
⟦ xs ⟧ᵣ g = Σ.sumᵣ (λ t → ⟦ t ⟧ₜ g) xs

⟦_⟧ : Poly n → Env n → Carrier
⟦ p ⟧ ρ = ⟦ terms p ⟧ᵣ (lookup ρ)

⟦_⟧ₑ : Expr n → Env n → Carrier
⟦ con c  ⟧ₑ ρ = ⟦ c ⟧ᶜ
⟦ var i  ⟧ₑ ρ = lookup ρ i
⟦ e :+ f ⟧ₑ ρ = ⟦ e ⟧ₑ ρ + ⟦ f ⟧ₑ ρ
⟦ e :* f ⟧ₑ ρ = ⟦ e ⟧ₑ ρ * ⟦ f ⟧ₑ ρ
⟦ :- e   ⟧ₑ ρ = - ⟦ e ⟧ₑ ρ

------------------------------------------------------------------------
-- Auxiliary facts

⟦⟧ᶜ-cong : ∀ {c d} → c ≡ d → ⟦ c ⟧ᶜ ≈ ⟦ d ⟧ᶜ
⟦⟧ᶜ-cong ≡.refl = refl

⟦⟧ᶜ-0 : ∀ {c} → c ≡ K.0# → ⟦ c ⟧ᶜ ≈ 0#
⟦⟧ᶜ-0 eq = trans (⟦⟧ᶜ-cong eq) 0-homo

-0≈0 : - 0# ≈ 0#
-0≈0 = begin
  - 0#          ≈⟨ -‿cong (sym 0-homo) ⟩
  - ⟦ K.0# ⟧ᶜ   ≈⟨ sym (-‿homo K.0#) ⟩
  ⟦ K.- K.0# ⟧ᶜ ≈⟨ ⟦⟧ᶜ-0 K.-‿0 ⟩
  0#            ∎

^-+ : ∀ x a b → x ^ (a ℕ.+ b) ≈ x ^ a * x ^ b
^-+ x zero    b = sym (*-identityˡ _)
^-+ x (suc a) b = begin
  x * x ^ (a ℕ.+ b)     ≈⟨ *-congˡ (^-+ x a b) ⟩
  x * (x ^ a * x ^ b)   ≈⟨ sym (*-assoc _ _ _) ⟩
  x * x ^ a * x ^ b     ∎

⟦·ₘ⟧ : ∀ (m k : Mon n) g → ⟦ m ·ₘ k ⟧ₘ g ≈ ⟦ m ⟧ₘ g * ⟦ k ⟧ₘ g
⟦·ₘ⟧ []      []      g = sym (*-identityˡ _)
⟦·ₘ⟧ (a ∷ m) (b ∷ k) g = begin
  g zero ^ (a ℕ.+ b) * ⟦ m ·ₘ k ⟧ₘ (g ∘ suc)
    ≈⟨ *-cong (^-+ _ a b) (⟦·ₘ⟧ m k (g ∘ suc)) ⟩
  (g zero ^ a * g zero ^ b) * (⟦ m ⟧ₘ (g ∘ suc) * ⟦ k ⟧ₘ (g ∘ suc))
    ≈⟨ *-interchange _ _ _ _ ⟩
  (g zero ^ a * ⟦ m ⟧ₘ (g ∘ suc)) * (g zero ^ b * ⟦ k ⟧ₘ (g ∘ suc)) ∎

⟦1ₘ⟧ : ∀ g → ⟦ 1ₘ {n} ⟧ₘ g ≈ 1#
⟦1ₘ⟧ {zero}  g = refl
⟦1ₘ⟧ {suc n} g = trans (*-identityˡ _) (⟦1ₘ⟧ (g ∘ suc))

⟦varₘ⟧ : ∀ (i : Fin n) g → ⟦ varₘ i ⟧ₘ g ≈ g i
⟦varₘ⟧ {suc n} zero g = begin
  (g zero * 1#) * ⟦ 1ₘ ⟧ₘ (g ∘ suc) ≈⟨ *-cong (*-identityʳ _) (⟦1ₘ⟧ (g ∘ suc)) ⟩
  g zero * 1#                        ≈⟨ *-identityʳ _ ⟩
  g zero                             ∎
⟦varₘ⟧ {suc n} (suc i) g = trans (*-identityˡ _) (⟦varₘ⟧ i (g ∘ suc))

------------------------------------------------------------------------
-- Raw polynomials: the operations are homomorphic

linear : (g : Fin n → Carrier) → Σ.Linear (λ (t : Term n) → ⟦ t ⟧ₜ g)
linear g = record
  { f-+ = λ c d m → trans (*-congʳ (+-homo c d)) (distribʳ _ _ _)
  ; f-0 = λ c m eq → trans (*-congʳ (⟦⟧ᶜ-0 eq)) (zeroˡ _)
  }

⟦⊕⟧ : ∀ (xs ys : RawPoly n) g → ⟦ xs ⊕ ys ⟧ᵣ g ≈ ⟦ xs ⟧ᵣ g + ⟦ ys ⟧ᵣ g
⟦⊕⟧ xs ys g = Σ.sum-⊕ (linear g) xs ys

⟦negate⟧ : ∀ (xs : RawPoly n) g → ⟦ negate xs ⟧ᵣ g ≈ - ⟦ xs ⟧ᵣ g
⟦negate⟧ []            g = sym -0≈0
⟦negate⟧ (c x^ m ∷ xs) g = begin
  ⟦ K.- c ⟧ᶜ * ⟦ m ⟧ₘ g + ⟦ negate xs ⟧ᵣ g ≈⟨ +-cong (*-congʳ (-‿homo c)) (⟦negate⟧ xs g) ⟩
  - ⟦ c ⟧ᶜ * ⟦ m ⟧ₘ g + - ⟦ xs ⟧ᵣ g        ≈⟨ +-congʳ (-‿*-distribˡ _ _) ⟩
  - (⟦ c ⟧ᶜ * ⟦ m ⟧ₘ g) + - ⟦ xs ⟧ᵣ g      ≈⟨ -‿+-comm _ _ ⟩
  - (⟦ c ⟧ᶜ * ⟦ m ⟧ₘ g + ⟦ xs ⟧ᵣ g)        ∎

⟦scale⟧ : ∀ c α (xs : RawPoly n) g
        → ⟦ scale c α xs ⟧ᵣ g ≈ (⟦ c ⟧ᶜ * ⟦ α ⟧ₘ g) * ⟦ xs ⟧ᵣ g
⟦scale⟧ c α []            g = sym (zeroʳ _)
⟦scale⟧ c α (d x^ m ∷ xs) g = begin
  ⟦ c K.* d ⟧ᶜ * ⟦ α ·ₘ m ⟧ₘ g + ⟦ scale c α xs ⟧ᵣ g
    ≈⟨ +-cong (*-cong (*-homo c d) (⟦·ₘ⟧ α m g)) (⟦scale⟧ c α xs g) ⟩
  (⟦ c ⟧ᶜ * ⟦ d ⟧ᶜ) * (⟦ α ⟧ₘ g * ⟦ m ⟧ₘ g) + (⟦ c ⟧ᶜ * ⟦ α ⟧ₘ g) * ⟦ xs ⟧ᵣ g
    ≈⟨ +-congʳ (*-interchange _ _ _ _) ⟩
  (⟦ c ⟧ᶜ * ⟦ α ⟧ₘ g) * (⟦ d ⟧ᶜ * ⟦ m ⟧ₘ g) + (⟦ c ⟧ᶜ * ⟦ α ⟧ₘ g) * ⟦ xs ⟧ᵣ g
    ≈⟨ sym (distribˡ _ _ _) ⟩
  (⟦ c ⟧ᶜ * ⟦ α ⟧ₘ g) * (⟦ d ⟧ᶜ * ⟦ m ⟧ₘ g + ⟦ xs ⟧ᵣ g) ∎

⟦⊙⟧ : ∀ t (xs : RawPoly n) g → ⟦ t ⊙ xs ⟧ᵣ g ≈ ⟦ t ⟧ₜ g * ⟦ xs ⟧ᵣ g
⟦⊙⟧ (c x^ α) xs g with c ≟ᶜ K.0#
... | yes c≡0 = begin
  0#                              ≈⟨ sym (zeroˡ _) ⟩
  0# * ⟦ xs ⟧ᵣ g                  ≈⟨ *-congʳ (sym (zeroˡ _)) ⟩
  (0# * ⟦ α ⟧ₘ g) * ⟦ xs ⟧ᵣ g     ≈⟨ *-congʳ (*-congʳ (sym (⟦⟧ᶜ-0 c≡0))) ⟩
  (⟦ c ⟧ᶜ * ⟦ α ⟧ₘ g) * ⟦ xs ⟧ᵣ g ∎
... | no  _   = ⟦scale⟧ c α xs g

⟦⊛⟧ : ∀ (xs ys : RawPoly n) g → ⟦ xs ⊛ ys ⟧ᵣ g ≈ ⟦ xs ⟧ᵣ g * ⟦ ys ⟧ᵣ g
⟦⊛⟧ []       ys g = sym (zeroˡ _)
⟦⊛⟧ (t ∷ xs) ys g = begin
  ⟦ t ⊙ ys ⊕ xs ⊛ ys ⟧ᵣ g                  ≈⟨ ⟦⊕⟧ (t ⊙ ys) (xs ⊛ ys) g ⟩
  ⟦ t ⊙ ys ⟧ᵣ g + ⟦ xs ⊛ ys ⟧ᵣ g           ≈⟨ +-cong (⟦⊙⟧ t ys g) (⟦⊛⟧ xs ys g) ⟩
  ⟦ t ⟧ₜ g * ⟦ ys ⟧ᵣ g + ⟦ xs ⟧ᵣ g * ⟦ ys ⟧ᵣ g ≈⟨ sym (distribʳ _ _ _) ⟩
  (⟦ t ⟧ₜ g + ⟦ xs ⟧ᵣ g) * ⟦ ys ⟧ᵣ g        ∎

⟦conᵣ⟧ : ∀ c (g : Fin n → Carrier) → ⟦ conᵣ {n} c ⟧ᵣ g ≈ ⟦ c ⟧ᶜ
⟦conᵣ⟧ c g with c ≟ᶜ K.0#
... | yes c≡0 = sym (⟦⟧ᶜ-0 c≡0)
... | no  _   = begin
  ⟦ c ⟧ᶜ * ⟦ 1ₘ ⟧ₘ g + 0# ≈⟨ +-identityʳ _ ⟩
  ⟦ c ⟧ᶜ * ⟦ 1ₘ ⟧ₘ g      ≈⟨ *-congˡ (⟦1ₘ⟧ g) ⟩
  ⟦ c ⟧ᶜ * 1#             ≈⟨ *-identityʳ _ ⟩
  ⟦ c ⟧ᶜ                  ∎

⟦varᵣ⟧ : ∀ (i : Fin n) g → ⟦ varᵣ i ⟧ᵣ g ≈ g i
⟦varᵣ⟧ i g = begin
  ⟦ K.1# ⟧ᶜ * ⟦ varₘ i ⟧ₘ g + 0# ≈⟨ +-identityʳ _ ⟩
  ⟦ K.1# ⟧ᶜ * ⟦ varₘ i ⟧ₘ g      ≈⟨ *-cong 1-homo (⟦varₘ⟧ i g) ⟩
  1# * g i                        ≈⟨ *-identityˡ _ ⟩
  g i                             ∎

------------------------------------------------------------------------
-- Polynomials (SPEC 6.1)

⟦⟧-cong : ∀ {p q : Poly n} → p ≡ q → ∀ ρ → ⟦ p ⟧ ρ ≈ ⟦ q ⟧ ρ
⟦⟧-cong ≡.refl ρ = refl

⟦0⟧ : ∀ (ρ : Env n) → ⟦ 0ₚ ⟧ ρ ≈ 0#
⟦0⟧ ρ = refl

⟦+⟧ : ∀ (p q : Poly n) ρ → ⟦ p +ₚ q ⟧ ρ ≈ ⟦ p ⟧ ρ + ⟦ q ⟧ ρ
⟦+⟧ p q ρ = ⟦⊕⟧ (terms p) (terms q) (lookup ρ)

⟦-⟧ : ∀ (p : Poly n) ρ → ⟦ -ₚ p ⟧ ρ ≈ - ⟦ p ⟧ ρ
⟦-⟧ p ρ = ⟦negate⟧ (terms p) (lookup ρ)

⟦·⟧ : ∀ t (p : Poly n) ρ → ⟦ t ·ₚ p ⟧ ρ ≈ ⟦ t ⟧ₜ (lookup ρ) * ⟦ p ⟧ ρ
⟦·⟧ t p ρ = ⟦⊙⟧ t (terms p) (lookup ρ)

⟦*⟧ : ∀ (p q : Poly n) ρ → ⟦ p *ₚ q ⟧ ρ ≈ ⟦ p ⟧ ρ * ⟦ q ⟧ ρ
⟦*⟧ p q ρ = ⟦⊛⟧ (terms p) (terms q) (lookup ρ)

⟦con⟧ : ∀ c (ρ : Env n) → ⟦ conₚ c ⟧ ρ ≈ ⟦ c ⟧ᶜ
⟦con⟧ c ρ = ⟦conᵣ⟧ c (lookup ρ)

⟦var⟧ : ∀ (i : Fin n) ρ → ⟦ varₚ i ⟧ ρ ≈ lookup ρ i
⟦var⟧ i ρ = ⟦varᵣ⟧ i (lookup ρ)

normalise-sound : ∀ (e : Expr n) ρ → ⟦ normalise e ⟧ ρ ≈ ⟦ e ⟧ₑ ρ
normalise-sound (con c)  ρ = ⟦con⟧ c ρ
normalise-sound (var i)  ρ = ⟦var⟧ i ρ
normalise-sound (e :+ f) ρ =
  trans (⟦+⟧ (normalise e) (normalise f) ρ) (+-cong (normalise-sound e ρ) (normalise-sound f ρ))
normalise-sound (e :* f) ρ =
  trans (⟦*⟧ (normalise e) (normalise f) ρ) (*-cong (normalise-sound e ρ) (normalise-sound f ρ))
normalise-sound (:- e)   ρ =
  trans (⟦-⟧ (normalise e) ρ) (-‿cong (normalise-sound e ρ))

⟦:^⟧ : ∀ (e : Expr n) a ρ → ⟦ e :^ a ⟧ₑ ρ ≈ ⟦ e ⟧ₑ ρ ^ a
⟦:^⟧ e zero    ρ = 1-homo
⟦:^⟧ e (suc a) ρ = *-congˡ (⟦:^⟧ e a ρ)

⟦reifyₘ′⟧ : ∀ {k} (f : Fin k → Fin n) (m : Mon k) ρ
          → ⟦ reifyₘ′ f m ⟧ₑ ρ ≈ ⟦ m ⟧ₘ (lookup ρ ∘ f)
⟦reifyₘ′⟧ f []      ρ = 1-homo
⟦reifyₘ′⟧ f (a ∷ m) ρ = *-cong (⟦:^⟧ (var (f zero)) a ρ) (⟦reifyₘ′⟧ (f ∘ suc) m ρ)

⟦reifyᵣ⟧ : ∀ (xs : RawPoly n) ρ → ⟦ reifyᵣ xs ⟧ₑ ρ ≈ ⟦ xs ⟧ᵣ (lookup ρ)
⟦reifyᵣ⟧ []            ρ = 0-homo
⟦reifyᵣ⟧ (c x^ m ∷ xs) ρ =
  +-cong (*-congˡ (⟦reifyₘ′⟧ (λ i → i) m ρ)) (⟦reifyᵣ⟧ xs ρ)

reify-sound : ∀ (p : Poly n) ρ → ⟦ reify p ⟧ₑ ρ ≈ ⟦ p ⟧ ρ
reify-sound p ρ = ⟦reifyᵣ⟧ (terms p) ρ

-- the identity checker
solve : ∀ (e₁ e₂ : Expr n) → normalise e₁ ≡ normalise e₂ → ∀ ρ → ⟦ e₁ ⟧ₑ ρ ≈ ⟦ e₂ ⟧ₑ ρ
solve e₁ e₂ eq ρ = begin
  ⟦ e₁ ⟧ₑ ρ           ≈⟨ sym (normalise-sound e₁ ρ) ⟩
  ⟦ normalise e₁ ⟧ ρ  ≈⟨ ⟦⟧-cong eq ρ ⟩
  ⟦ normalise e₂ ⟧ ρ  ≈⟨ normalise-sound e₂ ρ ⟩
  ⟦ e₂ ⟧ₑ ρ           ∎
