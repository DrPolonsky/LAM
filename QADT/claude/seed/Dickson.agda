{-# OPTIONS --safe --without-K #-}

------------------------------------------------------------------------
-- Dickson's Lemma, constructively, via almost-full relations
--
--   For every k and every infinite sequence f : ℕ → ℕᵏ there are
--   indices i < j with f i ≤ f j componentwise.
--
-- Proof route (Coquand; Vytiniotis–Coquand–Wahlstedt, "Stop when you
-- are almost full", ITP 2012):
--
--   1. An inductive notion AF R of "almost full" relation.
--   2. AF R  ⇒  every sequence has a "good pair" i < j, R (f i) (f j).
--   3. AF _≤_ on ℕ.
--   4. AF is closed under inverse images and, crucially, under
--      intersection (the intuitionistic Ramsey step), proved in three
--      layers: nullary, unary, binary.
--   5. Hence AF of the componentwise order on ℕᵏ, which gives Dickson.
--
-- No postulates, no classical axioms, no standard library.
------------------------------------------------------------------------

module Dickson where

------------------------------------------------------------------------
-- Minimal prelude

record ⊤ : Set where
  constructor tt

data _⊎_ (A B : Set) : Set where
  inj₁ : A → A ⊎ B
  inj₂ : B → A ⊎ B

[_,_] : {A B C : Set} → (A → C) → (B → C) → A ⊎ B → C
[ f , g ] (inj₁ a) = f a
[ f , g ] (inj₂ b) = g b

record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    proj₁ : A
    proj₂ : B proj₁
open Σ public

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

infixr 4 _,_
infixr 2 _×_
infixr 1 _⊎_

data ℕ : Set where
  zero : ℕ
  suc  : ℕ → ℕ

data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

_<_ : ℕ → ℕ → Set
m < n = suc m ≤ n

infix 4 _≤_ _<_

≤-trans : ∀ {l m n} → l ≤ m → m ≤ n → l ≤ n
≤-trans z≤n     _       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

-- Decidable trichotomy, in the form we need.
compare : ∀ a k → (a ≤ k) ⊎ (k < a)
compare zero    k       = inj₁ z≤n
compare (suc a) zero    = inj₂ (s≤s z≤n)
compare (suc a) (suc k) = [ (λ p → inj₁ (s≤s p)) , (λ p → inj₂ (s≤s p)) ] (compare a k)

------------------------------------------------------------------------
-- Relations

Rel : Set → Set₁
Rel X = X → X → Set

_⊆_ : {X : Set} → Rel X → Rel X → Set
R ⊆ S = ∀ x y → R x y → S x y

_∩_ : {X : Set} → Rel X → Rel X → Rel X
R ∩ S = λ x y → R x y × S x y

-- R extended by a nullary proposition
_⊎₀_ : {X : Set} → Rel X → Set → Rel X
R ⊎₀ A = λ x y → R x y ⊎ A

-- R extended by a unary predicate on the left element
_⊎₁_ : {X : Set} → Rel X → (X → Set) → Rel X
R ⊎₁ U = λ x y → R x y ⊎ U x

-- "R, having already seen a"
_↑_ : {X : Set} → Rel X → X → Rel X
R ↑ a = λ x y → R x y ⊎ R a x

infix  4 _⊆_
infixl 5 _⊎₀_ _⊎₁_ _↑_
infixl 6 _∩_

------------------------------------------------------------------------
-- 1. Almost-full relations

data AF {X : Set} : Rel X → Set₁ where
  now   : {R : Rel X} → (∀ x y → R x y) → AF R
  later : {R : Rel X} → (∀ a → AF (R ↑ a)) → AF R

↑-mono : {X : Set} {R S : Rel X} → R ⊆ S → (a : X) → (R ↑ a) ⊆ (S ↑ a)
↑-mono h a x y (inj₁ r) = inj₁ (h x y r)
↑-mono h a x y (inj₂ r) = inj₂ (h a x r)

af-mono : {X : Set} {R S : Rel X} → R ⊆ S → AF R → AF S
af-mono h (now f)   = now (λ x y → h x y (f x y))
af-mono h (later k) = later (λ a → af-mono (↑-mono h a) (k a))

af-comap : {X Y : Set} {R : Rel X} (g : Y → X)
         → AF R → AF (λ x y → R (g x) (g y))
af-comap g (now h)             = now (λ x y → h (g x) (g y))
af-comap {R = R} g (later k)   = later (λ a → af-comap {R = R ↑ g a} g (k (g a)))

------------------------------------------------------------------------
-- 2. Almost full ⇒ every sequence is good

Good : {X : Set} → Rel X → (ℕ → X) → Set
Good R f = Σ ℕ (λ i → Σ ℕ (λ j → (i < j) × R (f i) (f j)))

af-good : {X : Set} {R : Rel X} → AF R → (f : ℕ → X) → Good R f
af-good (now h) f = zero , suc zero , s≤s z≤n , h (f zero) (f (suc zero))
af-good (later k) f with af-good (k (f zero)) (λ n → f (suc n))
... | i , j , i<j , inj₁ r = suc i , suc j , s≤s i<j , r
... | i , j , i<j , inj₂ r = zero  , suc i , s≤s z≤n , r

------------------------------------------------------------------------
-- 3. _≤_ on ℕ is almost full

≤-or-above : ℕ → Rel ℕ
≤-or-above k = λ x y → (x ≤ y) ⊎ (k ≤ x)

≤-incl : ∀ {k a} → a ≤ k → ≤-or-above k ⊆ (≤-or-above (suc k) ↑ a)
≤-incl a≤k x y (inj₁ x≤y) = inj₁ (inj₁ x≤y)
≤-incl a≤k x y (inj₂ k≤x) = inj₂ (inj₁ (≤-trans a≤k k≤x))

≤-step : ∀ k a → AF (≤-or-above k) → AF (≤-or-above (suc k) ↑ a)
≤-step k a ih with compare a k
... | inj₂ k<a = now (λ x y → inj₂ (inj₂ k<a))
... | inj₁ a≤k = af-mono (≤-incl a≤k) ih

af-≤-or-above : ∀ k → AF (≤-or-above k)
af-≤-or-above zero    = now (λ x y → inj₂ z≤n)
af-≤-or-above (suc k) = later (λ a → ≤-step k a (af-≤-or-above k))

af-≤ : AF _≤_
af-≤ = later (λ a → af-≤-or-above a)

------------------------------------------------------------------------
-- 4. Intersection theorem

combine : {C A B : Set} → C ⊎ A → C ⊎ B → C ⊎ (A × B)
combine (inj₁ c) _        = inj₁ c
combine (inj₂ a) (inj₁ c) = inj₁ c
combine (inj₂ a) (inj₂ b) = inj₂ (a , b)

-- 4a. Nullary layer:  AF (R ∨ A) → AF (R ∨ B) → AF (R ∨ (A ∧ B))

↑₀ : {X : Set} {P R : Rel X} {A : Set}
   → P ⊆ (R ⊎₀ A) → (a : X) → (P ↑ a) ⊆ ((R ↑ a) ⊎₀ A)
↑₀ h a x y (inj₁ s) = [ (λ r → inj₁ (inj₁ r)) , inj₂ ] (h x y s)
↑₀ h a x y (inj₂ s) = [ (λ r → inj₁ (inj₂ r)) , inj₂ ] (h a x s)

out₀ : {X : Set} {R : Rel X} {C : Set} (a : X)
     → ((R ↑ a) ⊎₀ C) ⊆ ((R ⊎₀ C) ↑ a)
out₀ a x y (inj₁ (inj₁ r)) = inj₁ (inj₁ r)
out₀ a x y (inj₁ (inj₂ r)) = inj₂ (inj₁ r)
out₀ a x y (inj₂ c)        = inj₁ (inj₂ c)

af-zero : {X : Set} {R P Q : Rel X} {A B : Set}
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

↑₁ : {X : Set} {P R : Rel X} {U : X → Set}
   → P ⊆ (R ⊎₁ U) → (a : X) → (P ↑ a) ⊆ ((R ↑ a) ⊎₁ (λ x → U x ⊎ U a))
↑₁ h a x y (inj₁ s) = [ (λ r → inj₁ (inj₁ r)) , (λ u → inj₂ (inj₁ u)) ] (h x y s)
↑₁ h a x y (inj₂ s) = [ (λ r → inj₁ (inj₂ r)) , (λ u → inj₂ (inj₂ u)) ] (h a x s)

wk₁ : {X : Set} {P R : Rel X} {U : X → Set}
    → P ⊆ (R ⊎₁ U) → (a : X) → P ⊆ ((R ↑ a) ⊎₁ U)
wk₁ h a x y s = [ (λ r → inj₁ (inj₁ r)) , inj₂ ] (h x y s)

drop-l : {X : Set} {T : Rel X} {U V : X → Set} {A : Set}
       → (T ⊎₁ (λ x → (U x ⊎ A) × V x)) ⊆ ((T ⊎₁ (λ x → U x × V x)) ⊎₀ A)
drop-l x y (inj₁ t)            = inj₁ (inj₁ t)
drop-l x y (inj₂ (inj₁ u , v)) = inj₁ (inj₂ (u , v))
drop-l x y (inj₂ (inj₂ e , v)) = inj₂ e

drop-r : {X : Set} {T : Rel X} {U V : X → Set} {B : Set}
       → (T ⊎₁ (λ x → U x × (V x ⊎ B))) ⊆ ((T ⊎₁ (λ x → U x × V x)) ⊎₀ B)
drop-r x y (inj₁ t)            = inj₁ (inj₁ t)
drop-r x y (inj₂ (u , inj₁ v)) = inj₁ (inj₂ (u , v))
drop-r x y (inj₂ (u , inj₂ e)) = inj₂ e

out₁ : {X : Set} {R : Rel X} {W : X → Set} (a : X)
     → (((R ↑ a) ⊎₁ W) ⊎₀ W a) ⊆ ((R ⊎₁ W) ↑ a)
out₁ a x y (inj₁ (inj₁ (inj₁ r))) = inj₁ (inj₁ r)
out₁ a x y (inj₁ (inj₁ (inj₂ r))) = inj₂ (inj₁ r)
out₁ a x y (inj₁ (inj₂ w))        = inj₁ (inj₂ w)
out₁ a x y (inj₂ w)               = inj₂ (inj₂ w)

Stmt₁ : {X : Set} → Rel X → Set₁
Stmt₁ {X} P = {R Q : Rel X} {U V : X → Set}
            → AF Q → P ⊆ (R ⊎₁ U) → Q ⊆ (R ⊎₁ V)
            → AF (R ⊎₁ (λ x → U x × V x))

-- Inner induction on the second AF proof; `ih` is the outer hypothesis.
one-later : {X : Set} {P : Rel X}
          → (∀ a → AF (P ↑ a)) → (∀ a → Stmt₁ (P ↑ a))
          → {R Q : Rel X} {U V : X → Set}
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

af-one : {X : Set} {P Q R : Rel X} {U V : X → Set}
       → AF P → AF Q → P ⊆ (R ⊎₁ U) → Q ⊆ (R ⊎₁ V)
       → AF (R ⊎₁ (λ x → U x × V x))
af-one (now p) q hp hq =
  af-mono (λ x y s → combine (hp x y (p x y)) (hq x y s)) q
af-one (later p) q hp hq = one-later p (λ a → af-one (p a)) q hp hq

-- 4c. Binary layer:  AF R → AF S → AF (R ∩ S)

split-l : {X : Set} {R S : Rel X} (a : X) → ((R ↑ a) ∩ S) ⊆ ((R ∩ S) ⊎₁ R a)
split-l a x y (inj₁ r , s) = inj₁ (r , s)
split-l a x y (inj₂ r , s) = inj₂ r

split-r : {X : Set} {R S : Rel X} (a : X) → (R ∩ (S ↑ a)) ⊆ ((R ∩ S) ⊎₁ S a)
split-r a x y (r , inj₁ s) = inj₁ (r , s)
split-r a x y (r , inj₂ s) = inj₂ s

Stmt₂ : {X : Set} → Rel X → Set₁
Stmt₂ {X} P = {R S Q : Rel X} → AF Q → P ⊆ R → Q ⊆ S → AF (R ∩ S)

two-later : {X : Set} {P : Rel X}
          → (∀ a → AF (P ↑ a)) → (∀ a → Stmt₂ (P ↑ a))
          → {R S Q : Rel X} → AF Q → P ⊆ R → Q ⊆ S → AF (R ∩ S)
two-later p ih (now q) hp hq =
  af-mono (λ x y s → hp x y s , hq x y (q x y)) (later p)
two-later p ih {R = R} {S = S} (later q) hp hq =
  -- (R ∩ S) ↑ a  is definitionally  (R ∩ S) ⊎₁ (λ x → R a x × S a x)
  later (λ a → af-one {R = R ∩ S} {U = R a} {V = S a}
                 (ih a (later q) (↑-mono hp a) hq)
                 (two-later p ih (q a) hp (↑-mono hq a))
                 (split-l {R = R} {S = S} a)
                 (split-r {R = R} {S = S} a))

af-two : {X : Set} {P Q R S : Rel X}
       → AF P → AF Q → P ⊆ R → Q ⊆ S → AF (R ∩ S)
af-two (now p) q hp hq = af-mono (λ x y s → hp x y (p x y) , hq x y s) q
af-two (later p) q hp hq = two-later p (λ a → af-two (p a)) q hp hq

af-∩ : {X : Set} {R S : Rel X} → AF R → AF S → AF (R ∩ S)
af-∩ r s = af-two r s (λ x y z → z) (λ x y z → z)

------------------------------------------------------------------------
-- 5. Products and Dickson's Lemma

_⊠_ : {A B : Set} → Rel A → Rel B → Rel (A × B)
R ⊠ S = λ p q → R (proj₁ p) (proj₁ q) × S (proj₂ p) (proj₂ q)

af-⊠ : {A B : Set} {R : Rel A} {S : Rel B} → AF R → AF S → AF (R ⊠ S)
af-⊠ r s = af-∩ (af-comap proj₁ r) (af-comap proj₂ s)

-- ℕᵏ and the componentwise order
_^_ : Set → ℕ → Set
A ^ zero  = ⊤
A ^ suc n = A × (A ^ n)

≤ⁿ : (k : ℕ) → Rel (ℕ ^ k)
≤ⁿ zero    = λ _ _ → ⊤
≤ⁿ (suc k) = _≤_ ⊠ ≤ⁿ k

af-≤ⁿ : ∀ k → AF (≤ⁿ k)
af-≤ⁿ zero    = now (λ _ _ → tt)
af-≤ⁿ (suc k) = af-⊠ af-≤ (af-≤ⁿ k)

-- Dickson's Lemma, general form
dickson : (k : ℕ) (f : ℕ → ℕ ^ k)
        → Σ ℕ (λ i → Σ ℕ (λ j → (i < j) × ≤ⁿ k (f i) (f j)))
dickson k f = af-good (af-≤ⁿ k) f

-- Dickson's Lemma for pairs, spelled out
dickson₂ : (f : ℕ → ℕ × ℕ)
         → Σ ℕ (λ i → Σ ℕ (λ j →
              (i < j) × (proj₁ (f i) ≤ proj₁ (f j)) × (proj₂ (f i) ≤ proj₂ (f j))))
dickson₂ f = af-good (af-⊠ af-≤ af-≤) f
