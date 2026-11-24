{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- How fast do accessibility proofs obtained from dickson-wf evaluate
-- in the type checker?  Two toy loops recurse on such proofs, and their
-- step counts are checked by refl.
--
--   Countdown₁    : ℕ,      n+1 ⟶ n,                 labels in ℕ¹
--   Countdown₂ N  : ℕ × ℕ,  (a, b+1) ⟶ (a, b),
--                           (a+1, 0) ⟶ (a, N),       labels in ℕ²
--
-- Each recursive call matches on `acc`, so every step forces the proof.
-- Times are recorded in STATUS.md.
------------------------------------------------------------------------

module Test.AFEval where

open import Data.Empty using (⊥)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _<_; _*_)
open import Data.Nat.Properties
  using (≤-refl; ≤-trans; <⇒≤; <-trans; <-≤-trans; <-irrefl; n<1+n)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Vec.Relation.Binary.Pointwise.Inductive using ([]; _∷_)
open import Induction.WellFounded using (Acc; acc)
open import Level using (0ℓ)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive
  using (Star; ε; _◅_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import RIGS.WellFounded.AlmostFull using (≤ⁿ)
open import RIGS.WellFounded.FromAF using (Plus; dickson-wf; dickson-wf-fast)

------------------------------------------------------------------------
-- One dimension

module Countdown₁ where

  T : Rel ℕ 0ℓ
  T m n = suc m ≡ n

  label : ℕ → Vec ℕ 1
  label n = n ∷ []

  star≤ : ∀ {m n} → Star T m n → m ≤ n
  star≤ ε             = ≤-refl
  star≤ (refl ◅ rest) = <⇒≤ (star≤ rest)

  bad : ∀ s′ s → Plus T s′ s → ≤ⁿ 1 (label s) (label s′) → ⊥
  bad s′ s (_ , refl , rest) (s≤s′ ∷ []) =
    <-irrefl refl (≤-trans (star≤ rest) s≤s′)

  wf  = dickson-wf 1 T label bad
  wf′ = dickson-wf-fast 1 T label bad

  run : ∀ n → Acc T n → ℕ
  run zero    _        = zero
  run (suc n) (acc rs) = suc (run n (rs refl))

------------------------------------------------------------------------
-- Two dimensions

module Countdown₂ (N : ℕ) where

  data T : Rel (ℕ × ℕ) 0ℓ where
    down : ∀ {a b} → T (a , b) (a , suc b)
    wrap : ∀ {a}   → T (a , N) (suc a , zero)

  label : ℕ × ℕ → Vec ℕ 2
  label (a , b) = a ∷ b ∷ []

  -- the lexicographic order, which every step decreases
  _<ₗ_ : Rel (ℕ × ℕ) 0ℓ
  (a′ , b′) <ₗ (a , b) = a′ < a ⊎ (a′ ≡ a × b′ < b)

  <ₗ-trans : ∀ {a b c d e f} → (a , b) <ₗ (c , d) → (c , d) <ₗ (e , f)
           → (a , b) <ₗ (e , f)
  <ₗ-trans (inj₁ p)          (inj₁ q)          = inj₁ (<-trans p q)
  <ₗ-trans (inj₁ p)          (inj₂ (refl , _)) = inj₁ p
  <ₗ-trans (inj₂ (refl , _)) (inj₁ q)          = inj₁ q
  <ₗ-trans (inj₂ (refl , p)) (inj₂ (refl , q)) = inj₂ (refl , <-trans p q)

  step< : ∀ {a′ b′ a b} → T (a′ , b′) (a , b) → (a′ , b′) <ₗ (a , b)
  step< down = inj₂ (refl , n<1+n _)
  step< wrap = inj₁ (n<1+n _)

  plus< : ∀ {s′ s} → Plus T s′ s → s′ <ₗ s
  plus< (_ , t , rest) = go (step< t) rest
    where
    go : ∀ {x y z} → x <ₗ y → Star T y z → x <ₗ z
    go p ε          = p
    go p (t ◅ rest) = go (<ₗ-trans p (step< t)) rest

  bad : ∀ s′ s → Plus T s′ s → ≤ⁿ 2 (label s) (label s′) → ⊥
  bad (a′ , b′) (a , b) p (a≤a′ ∷ b≤b′ ∷ []) with plus< p
  ... | inj₁ a′<a          = <-irrefl refl (<-≤-trans a′<a a≤a′)
  ... | inj₂ (refl , b′<b) = <-irrefl refl (<-≤-trans b′<b b≤b′)

  wf  = dickson-wf 2 T label bad
  wf′ = dickson-wf-fast 2 T label bad

  run : ∀ s → Acc T s → ℕ
  run (a , suc b)    (acc rs) = suc (run (a , b) (rs down))
  run (suc a , zero) (acc rs) = suc (run (a , N) (rs wrap))
  run (zero , zero)  _        = zero
