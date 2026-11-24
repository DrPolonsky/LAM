{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- Monomials as exponent vectors (SPEC 4.1).  Position 0 is x₁.
--
-- Divisibility _∣ₘ_ is Pointwise _≤_, the relation ≤ⁿ of
-- RIGS.WellFounded.AlmostFull, so that the termination labels of M5
-- and the monomials share one order.
------------------------------------------------------------------------

module RIGS.Monomial where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _∸_; _⊔_; _≤_)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (_×_; _,_)
open import Data.Vec.Base using (Vec; []; _∷_; replicate; zipWith)
import Data.Vec.Properties as Vec
open import Data.Vec.Relation.Binary.Pointwise.Inductive as PW
  using (Pointwise; []; _∷_)
open import Level using (0ℓ)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Definitions using (Decidable; DecidableEquality)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; cong; cong₂; sym; trans)

private
  variable
    n : ℕ

------------------------------------------------------------------------
-- Monomials and their operations

Mon : ℕ → Set
Mon n = Vec ℕ n

1ₘ : Mon n
1ₘ = replicate _ 0

infixl 7 _·ₘ_ _/ₘ_
infix  4 _∣ₘ_ _∣ₘ?_ _≟ₘ_

_·ₘ_ : Mon n → Mon n → Mon n
_·ₘ_ = zipWith _+_

-- m′ /ₘ m is the quotient of m′ by m when m ∣ₘ m′
_/ₘ_ : Mon n → Mon n → Mon n
_/ₘ_ = zipWith _∸_

lcmₘ : Mon n → Mon n → Mon n
lcmₘ = zipWith _⊔_

-- the variable xᵢ
varₘ : Fin n → Mon n
varₘ {suc n} zero    = 1 ∷ 1ₘ
varₘ {suc n} (suc i) = 0 ∷ varₘ i

_∣ₘ_ : Rel (Mon n) 0ℓ
m ∣ₘ m′ = Pointwise _≤_ m m′

_∣ₘ?_ : Decidable (_∣ₘ_ {n})
_∣ₘ?_ = PW.decidable ℕ._≤?_

_≟ₘ_ : DecidableEquality (Mon n)
_≟ₘ_ = Vec.≡-dec ℕ._≟_

------------------------------------------------------------------------
-- The commutative monoid (Mon n, _·ₘ_, 1ₘ)

·ₘ-comm : (m k : Mon n) → m ·ₘ k ≡ k ·ₘ m
·ₘ-comm []       []       = refl
·ₘ-comm (a ∷ m) (b ∷ k) = cong₂ _∷_ (ℕ.+-comm a b) (·ₘ-comm m k)

·ₘ-assoc : (m k l : Mon n) → (m ·ₘ k) ·ₘ l ≡ m ·ₘ (k ·ₘ l)
·ₘ-assoc []       []       []       = refl
·ₘ-assoc (a ∷ m) (b ∷ k) (c ∷ l) = cong₂ _∷_ (ℕ.+-assoc a b c) (·ₘ-assoc m k l)

·ₘ-identityˡ : (m : Mon n) → 1ₘ ·ₘ m ≡ m
·ₘ-identityˡ []      = refl
·ₘ-identityˡ (a ∷ m) = cong (a ∷_) (·ₘ-identityˡ m)

·ₘ-identityʳ : (m : Mon n) → m ·ₘ 1ₘ ≡ m
·ₘ-identityʳ m = trans (·ₘ-comm m 1ₘ) (·ₘ-identityˡ m)

·ₘ-cancelˡ : (α m k : Mon n) → α ·ₘ m ≡ α ·ₘ k → m ≡ k
·ₘ-cancelˡ []      []      []      _  = refl
·ₘ-cancelˡ (a ∷ α) (b ∷ m) (c ∷ k) eq =
  cong₂ _∷_ (ℕ.+-cancelˡ-≡ a b c (Vec.∷-injectiveˡ eq))
            (·ₘ-cancelˡ α m k (Vec.∷-injectiveʳ eq))

------------------------------------------------------------------------
-- Divisibility and the quotient

∣ₘ-refl : (m : Mon n) → m ∣ₘ m
∣ₘ-refl []      = []
∣ₘ-refl (a ∷ m) = ℕ.≤-refl ∷ ∣ₘ-refl m

∣ₘ-trans : {m k l : Mon n} → m ∣ₘ k → k ∣ₘ l → m ∣ₘ l
∣ₘ-trans []       []       = []
∣ₘ-trans (p ∷ ps) (q ∷ qs) = ℕ.≤-trans p q ∷ ∣ₘ-trans ps qs

∣ₘ-·ₘ : (α m : Mon n) → α ∣ₘ α ·ₘ m
∣ₘ-·ₘ []      []      = []
∣ₘ-·ₘ (a ∷ α) (b ∷ m) = ℕ.m≤m+n a b ∷ ∣ₘ-·ₘ α m

·ₘ-/ₘ : (α m : Mon n) → (α ·ₘ m) /ₘ α ≡ m
·ₘ-/ₘ []      []      = refl
·ₘ-/ₘ (a ∷ α) (b ∷ m) = cong₂ _∷_ (ℕ.m+n∸m≡n a b) (·ₘ-/ₘ α m)

/ₘ-correct : {α m : Mon n} → α ∣ₘ m → α ·ₘ (m /ₘ α) ≡ m
/ₘ-correct {α = []}    {[]}    []       = refl
/ₘ-correct {α = a ∷ α} {b ∷ m} (p ∷ ps) = cong₂ _∷_ (ℕ.m+[n∸m]≡n p) (/ₘ-correct ps)
