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
  using (_≡_; refl; cong; cong₂; sym; trans; subst)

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

------------------------------------------------------------------------
-- Divisibility of products, quotients of quotients

∣ₘ-split : (β α m : Mon n) → β ·ₘ α ∣ₘ m → β ∣ₘ m × α ∣ₘ m /ₘ β
∣ₘ-split []      []      []      []       = [] , []
∣ₘ-split (b ∷ β) (a ∷ α) (x ∷ m) (p ∷ ps) with ∣ₘ-split β α m ps
... | β∣m , α∣m/β = (ℕ.m+n≤o⇒m≤o b p ∷ β∣m)
                  , (ℕ.m+n≤o⇒m≤o∸n a (subst (_≤ x) (ℕ.+-comm b a) p) ∷ α∣m/β)

∣ₘ-join : {β α m : Mon n} → β ∣ₘ m → α ∣ₘ m /ₘ β → β ·ₘ α ∣ₘ m
∣ₘ-join {β = []}    {[]}    {[]}    []       []       = []
∣ₘ-join {β = b ∷ β} {a ∷ α} {x ∷ m} (p ∷ ps) (q ∷ qs) =
  subst (b + a ≤_) (ℕ.m+[n∸m]≡n p) (ℕ.+-monoʳ-≤ b q) ∷ ∣ₘ-join ps qs

/ₘ-/ₘ : (m β α : Mon n) → (m /ₘ β) /ₘ α ≡ m /ₘ (β ·ₘ α)
/ₘ-/ₘ []      []      []      = refl
/ₘ-/ₘ (x ∷ m) (b ∷ β) (a ∷ α) = cong₂ _∷_ (ℕ.∸-+-assoc x b a) (/ₘ-/ₘ m β α)

-- (δ / τ) · (τ / μ) = δ / μ  when  μ ∣ τ ∣ δ
/ₘ-·ₘ-/ₘ : {μ τ δ : Mon n} → μ ∣ₘ τ → τ ∣ₘ δ → (δ /ₘ τ) ·ₘ (τ /ₘ μ) ≡ δ /ₘ μ
/ₘ-·ₘ-/ₘ {μ = []}    {[]}    {[]}    []       []       = refl
/ₘ-·ₘ-/ₘ {μ = m ∷ μ} {t ∷ τ} {d ∷ δ} (p ∷ ps) (q ∷ qs) =
  cong₂ _∷_ (sym (trans (cong (_∸ m) (sym (ℕ.m∸n+n≡m q))) (ℕ.+-∸-assoc (d ∸ t) p)))
            (/ₘ-·ₘ-/ₘ ps qs)

------------------------------------------------------------------------
-- Least common multiples

lcm-∣ˡ : (μ ν : Mon n) → μ ∣ₘ lcmₘ μ ν
lcm-∣ˡ []      []      = []
lcm-∣ˡ (a ∷ μ) (b ∷ ν) = ℕ.m≤m⊔n a b ∷ lcm-∣ˡ μ ν

lcm-∣ʳ : (μ ν : Mon n) → ν ∣ₘ lcmₘ μ ν
lcm-∣ʳ []      []      = []
lcm-∣ʳ (a ∷ μ) (b ∷ ν) = ℕ.m≤n⊔m a b ∷ lcm-∣ʳ μ ν

lcm-least : {μ ν δ : Mon n} → μ ∣ₘ δ → ν ∣ₘ δ → lcmₘ μ ν ∣ₘ δ
lcm-least []       []       = []
lcm-least (p ∷ ps) (q ∷ qs) = ℕ.⊔-lub p q ∷ lcm-least ps qs

------------------------------------------------------------------------
-- The unit monomial

1ₘ-∣ : (m : Mon n) → 1ₘ ∣ₘ m
1ₘ-∣ []      = []
1ₘ-∣ (a ∷ m) = ℕ.z≤n ∷ 1ₘ-∣ m

/ₘ-1ₘ : (m : Mon n) → m /ₘ 1ₘ ≡ m
/ₘ-1ₘ []      = refl
/ₘ-1ₘ (a ∷ m) = cong (a ∷_) (/ₘ-1ₘ m)
