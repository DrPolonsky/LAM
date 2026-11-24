{-# OPTIONS --safe --without-K #-}

------------------------------------------------------------------------
-- From almost-full to well-founded: Dickson's lemma in the form a
-- terminating loop can recurse on.
--
-- Dickson.agda ends with the sequence form: every f : ℕ → ℕᵏ has a good
-- pair.  Structural recursion needs the inductive form.  That form
-- follows from the intermediate result `af-≤ⁿ` of Dickson.agda (not from
-- its final theorem `dickson`) by Lemma wf_from_af of Vytiniotis,
-- Coquand and Wahlstedt, "Stop when you are almost-full", Section 3.1.
--
-- STATUS: type-checks unchanged with Agda 2.8.0.2 (--safe --without-K,
-- no warnings; checked 24 November 2026).  It was written without
-- access to an Agda binary.  Expects Dickson.agda (module Dickson) next
-- to this file.  The library's version is RIGS.WellFounded.FromAF.
------------------------------------------------------------------------

module DicksonWF where

open import Dickson

data ⊥ : Set where

⊥-elim : {A : Set} → ⊥ → A
⊥-elim ()

------------------------------------------------------------------------
-- Closures of a transition relation.
--
-- Convention as in the paper:  T x y  reads "x is the state after y".
-- So  Star T x y  and  Plus T x y  say that x is reached from y in
-- zero-or-more, respectively one-or-more, steps.

infixr 5 _◅_ _◅◅_

data Star {X : Set} (T : Rel X) : Rel X where
  ε   : ∀ {x} → Star T x x
  _◅_ : ∀ {x y z} → T x y → Star T y z → Star T x z

_◅◅_ : {X : Set} {T : Rel X} {x y z : X}
     → Star T x y → Star T y z → Star T x z
ε       ◅◅ q = q
(t ◅ p) ◅◅ q = t ◅ (p ◅◅ q)

Plus : {X : Set} → Rel X → Rel X
Plus {X} T x z = Σ X (λ y → T x y × Star T y z)

snoc⁺ : {X : Set} {T : Rel X} {w z y : X}
      → Star T w z → T z y → Plus T w y
snoc⁺ {y = y} ε           t = y , t , ε
snoc⁺ (_◅_ {y = u} s p) t = u , s , (p ◅◅ (t ◅ ε))

------------------------------------------------------------------------
-- Accessibility

data Acc {X : Set} (T : Rel X) (x : X) : Set where
  acc : (∀ y → T y x → Acc T y) → Acc T x

------------------------------------------------------------------------
-- The lemma, generalised so that the induction on the AF derivation
-- goes through: y is accessible as soon as no state z reachable from y
-- has a strict successor x with  R z x.
--
--   now   : R is total, so a state two steps below y would already
--           contradict the hypothesis; every predecessor of y is
--           vacuously accessible.
--   later : pass to  R ↑ y  at each predecessor z of y.  The extra
--           disjunct  R y w  is refuted by the hypothesis at y itself.

acc-from-af : {X : Set} {R T : Rel X} → AF R → (y : X)
            → (∀ x z → Star T z y → Plus T x z → R z x → ⊥)
            → Acc T y
acc-from-af (now h) y bad =
  acc (λ z tzy → acc (λ w twz →
    ⊥-elim (bad w z (tzy ◅ ε) (z , twz , ε) (h z w))))
acc-from-af {X} {R} {T} (later k) y bad =
  acc (λ z tzy → acc-from-af (k y) z (step z tzy))
  where
  step : ∀ z → T z y → ∀ x w → Star T w z → Plus T x w → (R ↑ y) w x → ⊥
  step z tzy x w wz xw (inj₁ rwx) = bad x w (wz ◅◅ (tzy ◅ ε)) xw rwx
  step z tzy x w wz xw (inj₂ ryw) = bad w y ε (snoc⁺ wz tzy) ryw

-- VCW, Lemma wf_from_af:  if no later state is R-above an earlier one,
-- the transition relation is well-founded.

wf-from-af : {X : Set} {R T : Rel X} → AF R
           → (∀ x y → Plus T x y → R y x → ⊥)
           → ∀ y → Acc T y
wf-from-af af disjoint y =
  acc-from-af af y (λ x z _ p r → disjoint x z p r)

------------------------------------------------------------------------
-- Dickson's lemma, well-founded form.
--
-- S is a type of states, T its transition relation ("next, current"),
-- ℓ a label in ℕᵏ carried by every state.  If along every run no
-- earlier label is componentwise below a later one, T is well-founded.
--
-- Intended use (strong Buchberger over ℤ[x₁..xₙ], k = n + 1):
--   S  : bases reached after at least one S-addition, with invariants
--   T  : one S-addition
--   ℓ  : (exponents of lm r , gcd (d_G (lm r)) (lc r))  for the remainder
--        r added last

dickson-wf : (k : ℕ) {S : Set} (T : Rel S) (ℓ : S → ℕ ^ k)
           → (∀ s′ s → Plus T s′ s → ≤ⁿ k (ℓ s) (ℓ s′) → ⊥)
           → ∀ s → Acc T s
dickson-wf k T ℓ bad = wf-from-af {T = T} (af-comap ℓ (af-≤ⁿ k)) bad
