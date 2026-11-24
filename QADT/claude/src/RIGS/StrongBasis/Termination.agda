{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- Termination of the algorithm (brief 4.5; T2 to T5 of addendum A4)
--
--   d L m    the gcd of ∣ lc g ∣ over the g ∈ L with lm g ∣ m, and 0
--            if there are none
--   T2       for G-closed G with d G m ≠ 0, some g ∈ G has lm g ∣ m and
--            ∣ lc g ∣ = d G m
--   T3       for G-closed G and r ≠ 0 whose leading term no lt g strongly
--            divides, d G (lm r) does not divide ∣ lc r ∣
--   T4       d-mono, d-⊆, d-∈
--   Step     one S-addition between states.  A state is a basis with the
--            label of the remainder r added last: α = lm r and
--            e = gcd (d G⁻ (lm r)) ∣ lc r ∣, G⁻ the basis before.  A step
--            carries the invariant of the state it leaves (G-closed,
--            d basis α ∣ e, e ≠ 0); the states themselves hold only data.
--   T5       if s′ is reached from s in one or more steps, the label
--            e ∷ α of s is not componentwise below that of s′
--   wf       Step is well-founded, by dickson-wf-fast (suc n)
--
-- The order on monomials enters only through leading terms.
------------------------------------------------------------------------

open import RIGS.Monomial.Order using (MonomialOrder)

module RIGS.StrongBasis.Termination (ord : ∀ {n} → MonomialOrder n) where

open import Data.Empty using (⊥)
open import Data.Integer.Base using (∣_∣)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base as ℕ using (ℕ; suc; ≢-nonZero)
import Data.Nat.Divisibility as ℕ
import Data.Nat.GCD as ℕ
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (Σ; Σ-syntax; _×_; _,_)
open import Data.Vec.Base using (Vec; _∷_)
open import Data.Vec.Relation.Binary.Pointwise.Inductive using (_∷_)
open import Induction.WellFounded using (WellFounded)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; subst)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_; contradiction)

open import RIGS.Coefficient.Integer
open import RIGS.Monomial
open import RIGS.Polynomial.Base ℤ-coefficients ord hiding (_<_; _≤_)
open import RIGS.StrongBasis.Base ord
open import RIGS.StrongBasis.Closed ord
open import RIGS.StrongBasis.Steps ord using (lc≢0)
open import RIGS.WellFounded.AlmostFull using (≤ⁿ)
open import RIGS.WellFounded.FromAF using (Plus; dickson-wf-fast)

private
  variable
    n : ℕ

------------------------------------------------------------------------
-- d

private
  pick : ∀ {A : Set} → ℕ → ℕ → Dec A → ℕ
  pick c x (yes _) = ℕ.gcd c x
  pick c x (no  _) = x

d : List (Poly n) → Mon n → ℕ
d []      m = 0
d (g ∷ L) m = pick ∣ lc g ∣ (d L m) (lm g ∣ₘ? m)

-- d L m divides ∣ lc g ∣ for every g ∈ L with lm g ∣ m ...
d-∣ : ∀ (L : List (Poly n)) {g m} → g ∈ L → lm g ∣ₘ m → d L m ℕ.∣ ∣ lc g ∣
d-∣ (g ∷ L) {m = m} (here refl) g∣m = go (lm g ∣ₘ? m)
  where
  go : (D : Dec (lm g ∣ₘ m)) → pick ∣ lc g ∣ (d L m) D ℕ.∣ ∣ lc g ∣
  go (yes _)    = ℕ.gcd[m,n]∣m ∣ lc g ∣ (d L m)
  go (no ¬g∣m) = contradiction g∣m ¬g∣m
d-∣ (h ∷ L) {m = m} (there g∈) g∣m = go (lm h ∣ₘ? m)
  where
  go : (D : Dec (lm h ∣ₘ m)) → pick ∣ lc h ∣ (d L m) D ℕ.∣ _
  go (yes _) = ℕ.∣-trans (ℕ.gcd[m,n]∣n ∣ lc h ∣ (d L m)) (d-∣ L g∈ g∣m)
  go (no  _) = d-∣ L g∈ g∣m

-- ... and is the greatest such divisor
d-greatest : ∀ (L : List (Poly n)) {k m} → (∀ {g} → g ∈ L → lm g ∣ₘ m → k ℕ.∣ ∣ lc g ∣)
           → k ℕ.∣ d L m
d-greatest []      {k}     _ = k ℕ.∣0
d-greatest (g ∷ L) {k} {m} f = go (lm g ∣ₘ? m)
  where
  go : (D : Dec (lm g ∣ₘ m)) → k ℕ.∣ pick ∣ lc g ∣ (d L m) D
  go (yes g∣m) = ℕ.gcd-greatest (f (here refl) g∣m) (d-greatest L λ g∈ → f (there g∈))
  go (no  _)   = d-greatest L λ g∈ → f (there g∈)

------------------------------------------------------------------------
-- T4

d-mono : ∀ (L : List (Poly n)) {m m′} → m ∣ₘ m′ → d L m′ ℕ.∣ d L m
d-mono L m∣m′ = d-greatest L λ g∈ g∣m → d-∣ L g∈ (∣ₘ-trans g∣m m∣m′)

d-⊆ : ∀ {L L′ : List (Poly n)} → L ⊆ L′ → ∀ m → d L′ m ℕ.∣ d L m
d-⊆ {L = L} {L′} L⊆L′ m = d-greatest L λ g∈ g∣m → d-∣ L′ (L⊆L′ g∈) g∣m

d-∈ : ∀ (L : List (Poly n)) {r} → r ∈ L → d L (lm r) ℕ.∣ ∣ lc r ∣
d-∈ L {r} r∈ = d-∣ L r∈ (∣ₘ-refl (lm r))

------------------------------------------------------------------------
-- T2 and T3

module _ {G : List (Poly n)} (closed : Closed G) where

  -- induction over the elements of L ⊆ G, using G-closedness pairwise
  T2′ : ∀ L → L ⊆ G → ∀ {m} → d L m ≢ 0
      → Σ[ g ∈ Poly n ] g ∈ G × lm g ∣ₘ m × ∣ lc g ∣ ℕ.∣ d L m
  T2′ []      _   d≢0 = contradiction refl d≢0
  T2′ (h ∷ L) L⊆G {m} = go (lm h ∣ₘ? m)
    where
    Goal : ℕ → Set
    Goal x = Σ[ g ∈ Poly n ] g ∈ G × lm g ∣ₘ m × ∣ lc g ∣ ℕ.∣ x

    h∈ : h ∈ G
    h∈ = L⊆G (here refl)

    join : lm h ∣ₘ m → Dec (d L m ≡ 0) → Goal (ℕ.gcd ∣ lc h ∣ (d L m))
    join h∣m (yes dL≡0) =
      h , h∈ , h∣m , ℕ.gcd-greatest ℕ.∣-refl (subst (∣ lc h ∣ ℕ.∣_) (sym dL≡0) (∣ lc h ∣ ℕ.∣0))
    join h∣m (no dL≢0) =
      let (g , g∈ , g∣m , lc∣) = T2′ L (λ g∈ → L⊆G (there g∈)) dL≢0
          (z , z∈ , z∣)        = closed h∈ g∈
          z∣d : ∣ lc z ∣ ℕ.∣ ∣ gcd (lc h) (lc g) ∣
          z∣d = ∣⇒∣ᵤ (∣ₜ-coeff (lt z) (tpair h g) z∣)
      in  z , z∈ , ∣ₘ-trans (∣ₜ-mon (lt z) (tpair h g) z∣) (lcm-least h∣m g∣m)
            , ℕ.gcd-greatest (ℕ.∣-trans z∣d (∣⇒∣ᵤ (gcd∣ˡ (lc h) (lc g))))
                             (ℕ.∣-trans z∣d (ℕ.∣-trans (∣⇒∣ᵤ (gcd∣ʳ (lc h) (lc g))) lc∣))

    go : (D : Dec (lm h ∣ₘ m)) → pick ∣ lc h ∣ (d L m) D ≢ 0 → Goal (pick ∣ lc h ∣ (d L m) D)
    go (yes h∣m) _  = join h∣m (d L m ℕ.≟ 0)
    go (no  _)   ne = T2′ L (λ g∈ → L⊆G (there g∈)) ne

  T2 : ∀ {m} → d G m ≢ 0 → Σ[ g ∈ Poly n ] g ∈ G × lm g ∣ₘ m × ∣ lc g ∣ ≡ d G m
  T2 d≢0 =
    let (g , g∈ , g∣m , lc∣) = T2′ G (λ g∈ → g∈) d≢0
    in  g , g∈ , g∣m , ℕ.∣-antisym lc∣ (d-∣ G g∈ g∣m)

  T3 : ∀ {r} → NonZero r → (∀ {g} → g ∈ G → ¬ (lt g ∣ₜ lt r)) → ¬ (d G (lm r) ℕ.∣ ∣ lc r ∣)
  T3 {r} nz irr d∣ = go (d G (lm r) ℕ.≟ 0)
    where
    go : Dec (d G (lm r) ≡ 0) → ⊥
    go (yes d≡0) = ∣∣≢0 (lc≢0 r nz) (ℕ.0∣⇒≡0 (subst (ℕ._∣ ∣ lc r ∣) d≡0 d∣))
    go (no  d≢0) =
      let (g , g∈ , g∣m , lc∣) = T2′ G (λ g∈ → g∈) d≢0
      in  irr g∈ (∣ₜ-intro (lt g) (lt r) (∣ᵤ⇒∣ (ℕ.∣-trans lc∣ d∣)) g∣m)

------------------------------------------------------------------------
-- States and steps

record State (n : ℕ) : Set where
  constructor state
  field
    basis : List (Poly n)
    α     : Mon n
    e     : ℕ

open State public

label : State n → Vec ℕ (suc n)
label s = e s ∷ α s

record LabelOK (s : State n) : Set where
  field
    d∣e : d (basis s) (α s) ℕ.∣ e s
    e≢0 : e s ≢ 0

-- s′ is s after an S-addition with the remainder r
record Step (s′ s : State n) : Set where
  field
    r      : Poly n
    nz     : NonZero r
    irr    : ∀ {g} → g ∈ basis s → ¬ (lt g ∣ₜ lt r)
    grows  : basis s ⊆ basis s′
    α≡     : α s′ ≡ lm r
    e≡     : e s′ ≡ ℕ.gcd (d (basis s) (lm r)) ∣ lc r ∣
    closed : Closed (basis s)
    ok     : LabelOK s

------------------------------------------------------------------------
-- T5

private
  grows* : ∀ {s″ s : State n} → Star Step s″ s → basis s ⊆ basis s″
  grows* ε            g∈ = g∈
  grows* (st ◅ steps) g∈ = Step.grows st (grows* steps g∈)

  -- the invariant of the state a run starts from
  origin : ∀ {s′ s″ s : State n} → Step s′ s″ → Star Step s″ s → LabelOK s
  origin st ε             = Step.ok st
  origin _  (st ◅ steps) = origin st steps

T5 : ∀ (s′ s : State n) → Plus Step s′ s → ≤ⁿ (suc n) (label s) (label s′) → ⊥
T5 s′ s (s″ , last , steps) (e≤e′ ∷ α∣α′) =
  ℕ.<-irrefl refl (ℕ.≤-<-trans e≤e′ (ℕ.<-≤-trans e′<D D≤e))
  where
  open Step last using (r; nz; irr; α≡; e≡; closed)
  open LabelOK (origin last steps)

  -- D = d G″ (lm r) for the basis G″ before the last addition
  D = d (basis s″) (lm r)

  D∣e : D ℕ.∣ e s
  D∣e = ℕ.∣-trans (d-mono (basis s″) (subst (α s ∣ₘ_) α≡ α∣α′))
                  (ℕ.∣-trans (d-⊆ (grows* steps) (α s)) d∣e)

  D≢0 : D ≢ 0
  D≢0 D≡0 = e≢0 (ℕ.0∣⇒≡0 (subst (ℕ._∣ e s) D≡0 D∣e))

  D≤e : D ℕ.≤ e s
  D≤e = ℕ.∣⇒≤ {{≢-nonZero e≢0}} D∣e

  -- e s′ is a proper divisor of D, by T3
  e′∣D : e s′ ℕ.∣ D
  e′∣D = subst (ℕ._∣ D) (sym e≡) (ℕ.gcd[m,n]∣m D ∣ lc r ∣)

  e′≢D : e s′ ≢ D
  e′≢D e′≡D = T3 closed nz irr
    (subst (ℕ._∣ ∣ lc r ∣) (trans (sym e≡) e′≡D) (ℕ.gcd[m,n]∣n D ∣ lc r ∣))

  e′<D : e s′ ℕ.< D
  e′<D = ℕ.≤∧≢⇒< (ℕ.∣⇒≤ {{≢-nonZero D≢0}} e′∣D) e′≢D

wf : WellFounded (Step {n})
wf {n} = dickson-wf-fast (suc n) Step label T5
