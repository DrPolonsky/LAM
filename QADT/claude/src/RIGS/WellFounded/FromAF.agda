{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- From almost-full to well-founded: Dickson's lemma in the form a
-- terminating loop can recurse on.
--
--   wf-from-af : AF R → (∀ x y → Plus T x y → R y x → ⊥) → WellFounded T
--
--   dickson-wf : (k : ℕ) (T : Rel S t) (label : S → Vec ℕ k)
--              → (∀ s′ s → Plus T s′ s → ≤ⁿ k (label s) (label s′) → ⊥)
--              → WellFounded T
--
-- Port of seed/DicksonWF.agda (planning session of 23 November 2026)
-- to the standard library and to the flags of this library.  The proofs
-- are the seed's.  Changes: stdlib's Star, Acc and ⊥ replace the local
-- ones (stdlib's Acc takes its predecessor implicitly), levels are
-- generalised, and the conclusion is stated as stdlib's WellFounded.
--
-- The lemma is wf_from_af of D. Vytiniotis, T. Coquand and
-- D. Wahlstedt, "Stop when you are almost-full", ITP 2012, Section 3.1.
--
-- Convention, as in the paper and in stdlib's Acc:  T x y  reads
-- "x is the state after y".  So  Star T x y  and  Plus T x y  say that
-- x is reached from y in zero or more, respectively one or more, steps.
------------------------------------------------------------------------

module RIGS.WellFounded.FromAF where

open import Level using (Level; _⊔_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Vec.Base using (Vec)
open import Induction.WellFounded using (Acc; acc; WellFounded)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive
  using (Star; ε; _◅_; _◅◅_)

open import RIGS.WellFounded.AlmostFull using (AF; now; later; _↑_; af-comap; ≤ⁿ; af-≤ⁿ)

private
  variable
    a r t : Level
    X : Set a

------------------------------------------------------------------------
-- One or more steps

Plus : ∀ {a t} {X : Set a} → Rel X t → Rel X (a ⊔ t)
Plus {X = X} T x z = Σ X (λ y → T x y × Star T y z)

snoc⁺ : {T : Rel X t} {w z y : X}
      → Star T w z → T z y → Plus T w y
snoc⁺ {y = y} ε           t = y , t , ε
snoc⁺ (_◅_ {j = u} s p) t = u , s , (p ◅◅ (t ◅ ε))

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

acc-from-af : {R : Rel X r} {T : Rel X t} → AF R → (y : X)
            → (∀ x z → Star T z y → Plus T x z → R z x → ⊥)
            → Acc T y
acc-from-af (now h) y bad =
  acc (λ {z} tzy → acc (λ {w} twz →
    ⊥-elim (bad w z (tzy ◅ ε) (z , twz , ε) (h z w))))
acc-from-af {R = R} {T = T} (later k) y bad =
  acc (λ {z} tzy → acc-from-af (k y) z (step z tzy))
  where
  step : ∀ z → T z y → ∀ x w → Star T w z → Plus T x w → (R ↑ y) w x → ⊥
  step z tzy x w wz xw (inj₁ rwx) = bad x w (wz ◅◅ (tzy ◅ ε)) xw rwx
  step z tzy x w wz xw (inj₂ ryw) = bad w y ε (snoc⁺ wz tzy) ryw

-- VCW, Lemma wf_from_af: if no later state is R-above an earlier one,
-- the transition relation is well-founded.

wf-from-af : {R : Rel X r} {T : Rel X t} → AF R
           → (∀ x y → Plus T x y → R y x → ⊥)
           → WellFounded T
wf-from-af af disjoint y =
  acc-from-af af y (λ x z _ p r → disjoint x z p r)

------------------------------------------------------------------------
-- Dickson's lemma, well-founded form.
--
-- S is a type of states, T its transition relation ("next, current"),
-- label a vector in ℕᵏ carried by every state.  If along every run no
-- earlier label is componentwise below a later one, T is well-founded.
--
-- Intended use (strong Buchberger over ℤ[x₁..xₙ], k = n + 1):
--   S     : bases reached after at least one S-addition, with invariants
--   T     : one S-addition
--   label : (exponents of lm r , gcd (d_G (lm r)) (lc r))  for the
--           remainder r added last

dickson-wf : (k : ℕ) {S : Set a} (T : Rel S t) (label : S → Vec ℕ k)
           → (∀ s′ s → Plus T s′ s → ≤ⁿ k (label s) (label s′) → ⊥)
           → WellFounded T
dickson-wf k T label bad = wf-from-af {T = T} (af-comap label (af-≤ⁿ k)) bad

------------------------------------------------------------------------
-- Fast evaluation.
--
-- skip k wf  puts k layers of `acc` in front of wf, built without
-- looking at wf.  A recursion on the result that takes at most k steps
-- never forces wf itself, so it evaluates quickly in the type checker,
-- while the result is still a proof of WellFounded T.  This is the
-- trick behind stdlib's <-wellFounded-fast; Test.AFEval measures why it
-- is needed: forcing an accessibility proof derived from af-≤ⁿ 2 is
-- exponential in the length of the run.

skip : ∀ {a t} {X : Set a} {T : Rel X t} → ℕ → WellFounded T → WellFounded T
skip zero    wf x = wf x
skip (suc k) wf x = acc (λ {y} _ → skip k wf y)

dickson-wf-fast : (k : ℕ) {S : Set a} (T : Rel S t) (label : S → Vec ℕ k)
                → (∀ s′ s → Plus T s′ s → ≤ⁿ k (label s) (label s′) → ⊥)
                → WellFounded T
dickson-wf-fast k T label bad = skip 1000000000 (dickson-wf k T label bad)
