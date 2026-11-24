{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- Admissible monomial orders: the properties the theory uses (SPEC 4.2,
-- D4).  The polynomial modules take an order of this type as a
-- parameter and use nothing else about it.
------------------------------------------------------------------------

module RIGS.Monomial.Order where

open import Data.Nat.Base using (ℕ)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Induction.WellFounded using (WellFounded)
open import Level using (0ℓ)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Structures using (IsStrictTotalOrder)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; subst)

open import RIGS.Monomial

record MonomialOrder (n : ℕ) : Set₁ where
  infix 4 _<_ _≤_
  field
    _<_                : Rel (Mon n) 0ℓ
    isStrictTotalOrder : IsStrictTotalOrder _≡_ _<_
    wellFounded        : WellFounded _<_
    ·-monoˡ            : ∀ k {m m′} → m < m′ → m ·ₘ k < m′ ·ₘ k
    1-least            : ∀ m → m ≢ 1ₘ → 1ₘ < m

  open IsStrictTotalOrder isStrictTotalOrder public
    using (compare; irrefl; asym) renaming (trans to <-trans)

  _≤_ : Rel (Mon n) 0ℓ
  m ≤ m′ = m < m′ ⊎ m ≡ m′

  <⇒≢ : ∀ {m m′} → m < m′ → m ≢ m′
  <⇒≢ m<m′ m≡m′ = irrefl m≡m′ m<m′

  ·-monoʳ : ∀ k {m m′} → m < m′ → k ·ₘ m < k ·ₘ m′
  ·-monoʳ k {m} {m′} m<m′ =
    subst₂′ (·ₘ-comm m k) (·ₘ-comm m′ k) (·-monoˡ k m<m′)
    where
    subst₂′ : ∀ {a b c d} → a ≡ c → b ≡ d → a < b → c < d
    subst₂′ refl refl p = p

  -- divisibility implies ≤
  ∣⇒≤ : ∀ {m m′} → m ∣ₘ m′ → m ≤ m′
  ∣⇒≤ {m} {m′} m∣m′ with (m′ /ₘ m) ≟ₘ 1ₘ
  ... | yes q≡1 = inj₂ (sym (trans (sym (/ₘ-correct m∣m′))
                           (trans (cong-· q≡1) (·ₘ-identityʳ m))))
    where
    cong-· : ∀ {a b} → a ≡ b → m ·ₘ a ≡ m ·ₘ b
    cong-· refl = refl
  ... | no  q≢1 = inj₁ (subst (λ x → x < m′) (·ₘ-identityʳ m)
                         (subst (λ x → m ·ₘ 1ₘ < x) (/ₘ-correct m∣m′)
                           (·-monoʳ m (1-least _ q≢1))))
