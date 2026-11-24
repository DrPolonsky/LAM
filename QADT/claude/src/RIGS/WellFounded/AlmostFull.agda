{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- Almost-full relations and Dickson's lemma for ℕᵏ
--
--   af-≤ⁿ : ∀ k → AF (≤ⁿ k)      the componentwise order on Vec ℕ k
--                                 is almost full
--
-- Port of seed/Dickson.agda (planning session of 23 November 2026,
-- self-contained and --without-K) to the standard library and to the
-- flags of this library.  The proofs are the seed's.  Changes:
--
--   * stdlib's ℕ, _≤_, _⊎_, Σ and _×_ replace the minimal prelude, and
--     ≤-<-connex replaces the local `compare`;
--   * universe levels are generalised: X : Set a, R : Rel X r;
--   * ℕᵏ is Vec ℕ k and its order is Pointwise _≤_, the representation
--     of exponent vectors used by RIGS.Monomial.
--
-- Proof route: T. Coquand; D. Vytiniotis, T. Coquand and D. Wahlstedt,
-- "Stop when you are almost-full", ITP 2012.
--
--   1. An inductive notion AF R of "almost full" relation.
--   2. AF R  ⇒  every sequence has a "good pair" i < j, R (f i) (f j).
--   3. AF _≤_ on ℕ.
--   4. AF is closed under inverse images and under intersection (the
--      intuitionistic Ramsey step), proved in three layers: nullary,
--      unary, binary.
--   5. Hence AF of the componentwise order on ℕᵏ, which gives Dickson.
------------------------------------------------------------------------

module RIGS.WellFounded.AlmostFull where

open import Level using (Level; _⊔_; 0ℓ) renaming (suc to lsuc)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-trans; ≤-<-connex)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_])
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Vec.Relation.Binary.Pointwise.Inductive
  using (Pointwise; []; _∷_)
open import Relation.Binary.Core using (Rel)

private
  variable
    a b r : Level
    X Y : Set a

------------------------------------------------------------------------
-- Relations

_⊆_ : Rel X r → Rel X r → Set _
R ⊆ S = ∀ x y → R x y → S x y

_∩_ : Rel X r → Rel X r → Rel X r
R ∩ S = λ x y → R x y × S x y

-- R extended by a nullary proposition
_⊎₀_ : Rel X r → Set r → Rel X r
R ⊎₀ A = λ x y → R x y ⊎ A

-- R extended by a unary predicate on the left element
_⊎₁_ : Rel X r → (X → Set r) → Rel X r
R ⊎₁ U = λ x y → R x y ⊎ U x

-- "R, having already seen a"
_↑_ : Rel X r → X → Rel X r
R ↑ a = λ x y → R x y ⊎ R a x

infix  4 _⊆_
infixl 5 _⊎₀_ _⊎₁_ _↑_
infixl 6 _∩_

------------------------------------------------------------------------
-- 1. Almost-full relations

data AF {a r : Level} {X : Set a} : Rel X r → Set (a ⊔ lsuc r) where
  now   : {R : Rel X r} → (∀ x y → R x y) → AF R
  later : {R : Rel X r} → (∀ x → AF (R ↑ x)) → AF R

↑-mono : {R S : Rel X r} → R ⊆ S → (a : X) → (R ↑ a) ⊆ (S ↑ a)
↑-mono h a x y (inj₁ r) = inj₁ (h x y r)
↑-mono h a x y (inj₂ r) = inj₂ (h a x r)

af-mono : {R S : Rel X r} → R ⊆ S → AF R → AF S
af-mono h (now f)   = now (λ x y → h x y (f x y))
af-mono h (later k) = later (λ a → af-mono (↑-mono h a) (k a))

af-comap : {R : Rel X r} (g : Y → X)
         → AF R → AF (λ x y → R (g x) (g y))
af-comap g (now h)           = now (λ x y → h (g x) (g y))
af-comap {R = R} g (later k) = later (λ a → af-comap {R = R ↑ g a} g (k (g a)))

------------------------------------------------------------------------
-- 2. Almost full ⇒ every sequence is good

Good : Rel X r → (ℕ → X) → Set r
Good R f = Σ ℕ (λ i → Σ ℕ (λ j → (i < j) × R (f i) (f j)))

af-good : {R : Rel X r} → AF R → (f : ℕ → X) → Good R f
af-good (now h) f = zero , suc zero , s≤s z≤n , h (f zero) (f (suc zero))
af-good (later k) f with af-good (k (f zero)) (λ n → f (suc n))
... | i , j , i<j , inj₁ r = suc i , suc j , s≤s i<j , r
... | i , j , i<j , inj₂ r = zero  , suc i , s≤s z≤n , r

------------------------------------------------------------------------
-- 3. _≤_ on ℕ is almost full

≤-or-above : ℕ → Rel ℕ 0ℓ
≤-or-above k = λ x y → (x ≤ y) ⊎ (k ≤ x)

≤-incl : ∀ {k a} → a ≤ k → ≤-or-above k ⊆ (≤-or-above (suc k) ↑ a)
≤-incl a≤k x y (inj₁ x≤y) = inj₁ (inj₁ x≤y)
≤-incl a≤k x y (inj₂ k≤x) = inj₂ (inj₁ (≤-trans a≤k k≤x))

≤-step : ∀ k a → AF (≤-or-above k) → AF (≤-or-above (suc k) ↑ a)
≤-step k a ih with ≤-<-connex a k
... | inj₂ k<a = now (λ x y → inj₂ (inj₂ k<a))
... | inj₁ a≤k = af-mono (≤-incl a≤k) ih

af-≤-or-above : ∀ k → AF (≤-or-above k)
af-≤-or-above zero    = now (λ x y → inj₂ z≤n)
af-≤-or-above (suc k) = later (λ a → ≤-step k a (af-≤-or-above k))

af-≤ : AF _≤_
af-≤ = later (λ a → af-≤-or-above a)

------------------------------------------------------------------------
-- 4. Intersection theorem

private
  combine : {C A B : Set r} → C ⊎ A → C ⊎ B → C ⊎ (A × B)
  combine (inj₁ c) _        = inj₁ c
  combine (inj₂ a) (inj₁ c) = inj₁ c
  combine (inj₂ a) (inj₂ b) = inj₂ (a , b)

-- 4a. Nullary layer:  AF (R ∨ A) → AF (R ∨ B) → AF (R ∨ (A ∧ B))

  ↑₀ : {P R : Rel X r} {A : Set r}
     → P ⊆ (R ⊎₀ A) → (a : X) → (P ↑ a) ⊆ ((R ↑ a) ⊎₀ A)
  ↑₀ h a x y (inj₁ s) = [ (λ r → inj₁ (inj₁ r)) , inj₂ ] (h x y s)
  ↑₀ h a x y (inj₂ s) = [ (λ r → inj₁ (inj₂ r)) , inj₂ ] (h a x s)

  out₀ : {R : Rel X r} {C : Set r} (a : X)
       → ((R ↑ a) ⊎₀ C) ⊆ ((R ⊎₀ C) ↑ a)
  out₀ a x y (inj₁ (inj₁ r)) = inj₁ (inj₁ r)
  out₀ a x y (inj₁ (inj₂ r)) = inj₂ (inj₁ r)
  out₀ a x y (inj₂ c)        = inj₁ (inj₂ c)

af-zero : {R P Q : Rel X r} {A B : Set r}
        → AF P → AF Q → P ⊆ (R ⊎₀ A) → Q ⊆ (R ⊎₀ B)
        → AF (R ⊎₀ (A × B))
af-zero (now p) q hp hq =
  af-mono (λ x y s → combine (hp x y (p x y)) (hq x y s)) q
af-zero (later p) (now q) hp hq =
  af-mono (λ x y s → combine (hp x y s) (hq x y (q x y))) (later p)
af-zero {R = R} (later p) (later q) hp hq =
  later (λ a → af-mono (out₀ {R = R} a)
                 (af-zero {R = R ↑ a} (p a) (q a) (↑₀ hp a) (↑₀ hq a)))

-- 4b. Unary layer:  AF (R ∨ U x) → AF (R ∨ V x) → AF (R ∨ (U x ∧ V x))

private
  ↑₁ : {P R : Rel X r} {U : X → Set r}
     → P ⊆ (R ⊎₁ U) → (a : X) → (P ↑ a) ⊆ ((R ↑ a) ⊎₁ (λ x → U x ⊎ U a))
  ↑₁ h a x y (inj₁ s) = [ (λ r → inj₁ (inj₁ r)) , (λ u → inj₂ (inj₁ u)) ] (h x y s)
  ↑₁ h a x y (inj₂ s) = [ (λ r → inj₁ (inj₂ r)) , (λ u → inj₂ (inj₂ u)) ] (h a x s)

  wk₁ : {P R : Rel X r} {U : X → Set r}
      → P ⊆ (R ⊎₁ U) → (a : X) → P ⊆ ((R ↑ a) ⊎₁ U)
  wk₁ h a x y s = [ (λ r → inj₁ (inj₁ r)) , inj₂ ] (h x y s)

  drop-l : {T : Rel X r} {U V : X → Set r} {A : Set r}
         → (T ⊎₁ (λ x → (U x ⊎ A) × V x)) ⊆ ((T ⊎₁ (λ x → U x × V x)) ⊎₀ A)
  drop-l x y (inj₁ t)            = inj₁ (inj₁ t)
  drop-l x y (inj₂ (inj₁ u , v)) = inj₁ (inj₂ (u , v))
  drop-l x y (inj₂ (inj₂ e , v)) = inj₂ e

  drop-r : {T : Rel X r} {U V : X → Set r} {B : Set r}
         → (T ⊎₁ (λ x → U x × (V x ⊎ B))) ⊆ ((T ⊎₁ (λ x → U x × V x)) ⊎₀ B)
  drop-r x y (inj₁ t)            = inj₁ (inj₁ t)
  drop-r x y (inj₂ (u , inj₁ v)) = inj₁ (inj₂ (u , v))
  drop-r x y (inj₂ (u , inj₂ e)) = inj₂ e

  out₁ : {R : Rel X r} {W : X → Set r} (a : X)
       → (((R ↑ a) ⊎₁ W) ⊎₀ W a) ⊆ ((R ⊎₁ W) ↑ a)
  out₁ a x y (inj₁ (inj₁ (inj₁ r))) = inj₁ (inj₁ r)
  out₁ a x y (inj₁ (inj₁ (inj₂ r))) = inj₂ (inj₁ r)
  out₁ a x y (inj₁ (inj₂ w))        = inj₁ (inj₂ w)
  out₁ a x y (inj₂ w)               = inj₂ (inj₂ w)

  Stmt₁ : ∀ {a r} {X : Set a} → Rel X r → Set (a ⊔ lsuc r)
  Stmt₁ {r = r} {X = X} P = {R Q : Rel X r} {U V : X → Set r}
                          → AF Q → P ⊆ (R ⊎₁ U) → Q ⊆ (R ⊎₁ V)
                          → AF (R ⊎₁ (λ x → U x × V x))

  -- Inner induction on the second AF proof; `ih` is the outer hypothesis.
  one-later : {P : Rel X r}
            → (∀ a → AF (P ↑ a)) → (∀ a → Stmt₁ (P ↑ a))
            → {R Q : Rel X r} {U V : X → Set r}
            → AF Q → P ⊆ (R ⊎₁ U) → Q ⊆ (R ⊎₁ V)
            → AF (R ⊎₁ (λ x → U x × V x))
  one-later p ih (now q) hp hq =
    af-mono (λ x y s → combine (hp x y s) (hq x y (q x y))) (later p)
  one-later p ih {R = R} {U = U} {V = V} (later q) hp hq =
    later (λ a →
      af-mono (out₁ {R = R} {W = λ x → U x × V x} a)
        (af-zero {R = (R ↑ a) ⊎₁ (λ x → U x × V x)} {A = U a} {B = V a}
          (ih a (later q) (↑₁ hp a) (wk₁ hq a))
          (one-later p ih (q a) (wk₁ hp a) (↑₁ hq a))
          (drop-l {T = R ↑ a} {U = U} {V = V} {A = U a})
          (drop-r {T = R ↑ a} {U = U} {V = V} {B = V a})))

af-one : {P Q R : Rel X r} {U V : X → Set r}
       → AF P → AF Q → P ⊆ (R ⊎₁ U) → Q ⊆ (R ⊎₁ V)
       → AF (R ⊎₁ (λ x → U x × V x))
af-one (now p) q hp hq =
  af-mono (λ x y s → combine (hp x y (p x y)) (hq x y s)) q
af-one (later p) q hp hq = one-later p (λ a → af-one (p a)) q hp hq

-- 4c. Binary layer:  AF R → AF S → AF (R ∩ S)

private
  split-l : {R S : Rel X r} (a : X) → ((R ↑ a) ∩ S) ⊆ ((R ∩ S) ⊎₁ R a)
  split-l a x y (inj₁ r , s) = inj₁ (r , s)
  split-l a x y (inj₂ r , s) = inj₂ r

  split-r : {R S : Rel X r} (a : X) → (R ∩ (S ↑ a)) ⊆ ((R ∩ S) ⊎₁ S a)
  split-r a x y (r , inj₁ s) = inj₁ (r , s)
  split-r a x y (r , inj₂ s) = inj₂ s

  Stmt₂ : ∀ {a r} {X : Set a} → Rel X r → Set (a ⊔ lsuc r)
  Stmt₂ {r = r} {X = X} P = {R S Q : Rel X r} → AF Q → P ⊆ R → Q ⊆ S → AF (R ∩ S)

  two-later : {P : Rel X r}
            → (∀ a → AF (P ↑ a)) → (∀ a → Stmt₂ (P ↑ a))
            → {R S Q : Rel X r} → AF Q → P ⊆ R → Q ⊆ S → AF (R ∩ S)
  two-later p ih (now q) hp hq =
    af-mono (λ x y s → hp x y s , hq x y (q x y)) (later p)
  two-later p ih {R = R} {S = S} (later q) hp hq =
    -- (R ∩ S) ↑ a  is definitionally  (R ∩ S) ⊎₁ (λ x → R a x × S a x)
    later (λ a → af-one {R = R ∩ S} {U = R a} {V = S a}
                   (ih a (later q) (↑-mono hp a) hq)
                   (two-later p ih (q a) hp (↑-mono hq a))
                   (split-l {R = R} {S = S} a)
                   (split-r {R = R} {S = S} a))

af-two : {P Q R S : Rel X r}
       → AF P → AF Q → P ⊆ R → Q ⊆ S → AF (R ∩ S)
af-two (now p) q hp hq = af-mono (λ x y s → hp x y (p x y) , hq x y s) q
af-two (later p) q hp hq = two-later p (λ a → af-two (p a)) q hp hq

af-∩ : {R S : Rel X r} → AF R → AF S → AF (R ∩ S)
af-∩ r s = af-two r s (λ x y z → z) (λ x y z → z)

------------------------------------------------------------------------
-- 5. Products and Dickson's lemma

_⊠_ : {A : Set a} {B : Set b} → Rel A r → Rel B r → Rel (A × B) r
R ⊠ S = λ p q → R (proj₁ p) (proj₁ q) × S (proj₂ p) (proj₂ q)

af-⊠ : {A : Set a} {B : Set b} {R : Rel A r} {S : Rel B r}
     → AF R → AF S → AF (R ⊠ S)
af-⊠ r s = af-∩ (af-comap proj₁ r) (af-comap proj₂ s)

-- ℕᵏ as Vec ℕ k, ordered componentwise
≤ⁿ : (k : ℕ) → Rel (Vec ℕ k) 0ℓ
≤ⁿ k = λ u v → Pointwise _≤_ u v

private
  uncons : ∀ {k} → Vec ℕ (suc k) → ℕ × Vec ℕ k
  uncons (x ∷ xs) = x , xs

  glue : ∀ k → (λ u v → (_≤_ ⊠ ≤ⁿ k) (uncons u) (uncons v)) ⊆ ≤ⁿ (suc k)
  glue k (x ∷ xs) (y ∷ ys) (p , q) = p ∷ q

af-≤ⁿ : ∀ k → AF (≤ⁿ k)
af-≤ⁿ zero    = now (λ { [] [] → [] })
af-≤ⁿ (suc k) = af-mono (glue k) (af-comap uncons (af-⊠ af-≤ (af-≤ⁿ k)))

-- Dickson's lemma, sequence form
dickson : (k : ℕ) (f : ℕ → Vec ℕ k)
        → Σ ℕ (λ i → Σ ℕ (λ j → (i < j) × ≤ⁿ k (f i) (f j)))
dickson k f = af-good (af-≤ⁿ k) f

-- Dickson's lemma for pairs, spelled out
dickson₂ : (f : ℕ → ℕ × ℕ)
         → Σ ℕ (λ i → Σ ℕ (λ j →
              (i < j) × (proj₁ (f i) ≤ proj₁ (f j)) × (proj₂ (f i) ≤ proj₂ (f j))))
dickson₂ f = af-good (af-⊠ af-≤ af-≤) f
