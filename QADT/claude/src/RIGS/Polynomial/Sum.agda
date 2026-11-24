{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- Sums over raw polynomials in a setoid commutative monoid.
--
-- sumᵣ f xs adds up f over the terms of xs.  If f is linear in the
-- coefficient, sumᵣ f turns the merge _⊕_ into the monoid operation.
-- Instances: evaluation into a target ring (RIGS.Polynomial.Eval) and
-- coefficient extraction (RIGS.Polynomial.Properties).
--
-- Only setoid reasoning on the monoid; the ≡ in `Linear` is an equation
-- between coefficients, which are syntax.
------------------------------------------------------------------------

open import Algebra.Bundles using (CommutativeMonoid)
open import RIGS.Coefficient using (Coefficients)
open import RIGS.Monomial.Order using (MonomialOrder)

module RIGS.Polynomial.Sum
  (K : Coefficients) (ord : ∀ {n} → MonomialOrder n)
  {a ℓ} (M : CommutativeMonoid a ℓ) where

open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base using (ℕ)
open import Level using (_⊔_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable.Core using (yes; no)

open import RIGS.Monomial using (Mon)
open import RIGS.Polynomial.Base K ord
open Coefficients K using (_+_; 0#)

open CommutativeMonoid M renaming (Carrier to A)
open import Algebra.Properties.CommutativeSemigroup commutativeSemigroup
  using (interchange; x∙yz≈y∙xz)
open import Relation.Binary.Reasoning.Setoid setoid

private
  variable
    n : ℕ

sumᵣ : (Term n → A) → RawPoly n → A
sumᵣ f []       = ε
sumᵣ f (t ∷ xs) = f t ∙ sumᵣ f xs

record Linear (f : Term n → A) : Set (a ⊔ ℓ) where
  field
    f-+ : ∀ c d (m : Mon n) → f ((c + d) x^ m) ≈ f (c x^ m) ∙ f (d x^ m)
    f-0 : ∀ c (m : Mon n) → c ≡ 0# → f (c x^ m) ≈ ε

module _ {f : Term n → A} (lin : Linear f) where

  open Linear lin

  mutual
    sum-⊕ : ∀ xs ys → sumᵣ f (xs ⊕ ys) ≈ sumᵣ f xs ∙ sumᵣ f ys
    sum-⊕ []            ys = sym (identityˡ _)
    sum-⊕ (c x^ m ∷ xs) ys = sum-⊕-go c m xs ys

    sum-⊕-go : ∀ c m xs ys
             → sumᵣ f (⊕-go c m xs ys) ≈ (f (c x^ m) ∙ sumᵣ f xs) ∙ sumᵣ f ys
    sum-⊕-go c m xs [] = sym (identityʳ _)
    sum-⊕-go c m xs (d x^ k ∷ ys) with compare m k
    ... | tri< _ _ _ = begin
      f (d x^ k) ∙ sumᵣ f (⊕-go c m xs ys)               ≈⟨ ∙-congˡ (sum-⊕-go c m xs ys) ⟩
      f (d x^ k) ∙ ((f (c x^ m) ∙ sumᵣ f xs) ∙ sumᵣ f ys) ≈⟨ x∙yz≈y∙xz _ _ _ ⟩
      (f (c x^ m) ∙ sumᵣ f xs) ∙ (f (d x^ k) ∙ sumᵣ f ys) ∎
    ... | tri> _ _ _ = begin
      f (c x^ m) ∙ sumᵣ f (xs ⊕ (d x^ k ∷ ys))           ≈⟨ ∙-congˡ (sum-⊕ xs (d x^ k ∷ ys)) ⟩
      f (c x^ m) ∙ (sumᵣ f xs ∙ sumᵣ f (d x^ k ∷ ys))     ≈⟨ sym (assoc _ _ _) ⟩
      (f (c x^ m) ∙ sumᵣ f xs) ∙ sumᵣ f (d x^ k ∷ ys)     ∎
    ... | tri≈ _ refl _ with c + d ≟ᶜ 0#
    ...   | yes c+d≡0 = begin
      sumᵣ f (xs ⊕ ys)                                    ≈⟨ sum-⊕ xs ys ⟩
      sumᵣ f xs ∙ sumᵣ f ys                               ≈⟨ sym (identityˡ _) ⟩
      ε ∙ (sumᵣ f xs ∙ sumᵣ f ys)                         ≈⟨ ∙-congʳ (sym (f-0 _ m c+d≡0)) ⟩
      f ((c + d) x^ m) ∙ (sumᵣ f xs ∙ sumᵣ f ys)          ≈⟨ ∙-congʳ (f-+ c d m) ⟩
      (f (c x^ m) ∙ f (d x^ m)) ∙ (sumᵣ f xs ∙ sumᵣ f ys) ≈⟨ interchange _ _ _ _ ⟩
      (f (c x^ m) ∙ sumᵣ f xs) ∙ (f (d x^ m) ∙ sumᵣ f ys) ∎
    ...   | no _ = begin
      f ((c + d) x^ m) ∙ sumᵣ f (xs ⊕ ys)                 ≈⟨ ∙-cong (f-+ c d m) (sum-⊕ xs ys) ⟩
      (f (c x^ m) ∙ f (d x^ m)) ∙ (sumᵣ f xs ∙ sumᵣ f ys) ≈⟨ interchange _ _ _ _ ⟩
      (f (c x^ m) ∙ sumᵣ f xs) ∙ (f (d x^ m) ∙ sumᵣ f ys) ∎
