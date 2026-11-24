{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- The interface (brief section 5), for integer coefficients and the
-- lexicographic order, with generators and cofactors as vectors.
-- RIGS.Solver.List has the same with lists.
--
--   normal forms and expressions (Poly, Expr, normalise, reify)
--   certificates and their checker (comb, _∈⟨_⟩, check, certify),
--     and the closure of ⟨E⟩ (∈-0, ∈-gen, ∈-+, ∈--, ∈-·)
--   strong bases with cofactors, by the algorithm of brief 4.4, total by
--     the termination proof of 4.5 (strongBasis, StrongBasis), and the
--     decision of membership (decide, _∈?⟨_⟩)
--   the semantics in every commutative ring (⟦_⟧, combine, sound, soundₑ)
------------------------------------------------------------------------

module RIGS.Solver where

-- fromNat and fromNeg must be in scope for literals to be overloaded
open import Agda.Builtin.FromNat public using (Number; fromNat)
open import Agda.Builtin.FromNeg public using (Negative; fromNeg)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Solver.Ring.AlmostCommutativeRing using (fromCommutativeRing)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Literals as ℕ-Literals
open import Data.Unit.Base using (⊤)
-- the instance tt discharges the trivial constraints of the literals
open import Data.Unit.Base public using (tt)
open import Data.Vec.Base using (Vec; lookup; map)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)

open import RIGS.Coefficient.Integer using (ℤ-coefficients)
open import RIGS.Coefficient.Morphism using (ℤ⟶)
open import RIGS.Monomial.Lex using (lex)
import RIGS.Polynomial.Base
import RIGS.Polynomial.Eval
import RIGS.Polynomial.Expr
import RIGS.Ideal
import RIGS.StrongBasis.Buchberger
import RIGS.StrongBasis.Lift

open RIGS.Polynomial.Base ℤ-coefficients (lex _) public
  using ( Poly; terms; Term; _x^_; coeffOf; monOf
        ; 0ₚ; 1ₚ; conₚ; varₚ; _+ₚ_; -ₚ_; _-ₚ_; _*ₚ_; _·ₚ_; _≟ₚ_
        ; NonZero; lt; lm; lc )
open RIGS.Polynomial.Expr ℤ-coefficients (lex _) public
open RIGS.Ideal ℤ-coefficients (lex _) public
  using (comb; _∈⟨_⟩; certificate; cofactors; equation; check; certify)
open RIGS.StrongBasis.Lift (lex _) public
  using (∈-0; ∈-gen; ∈-+; ∈--; ∈-·)
open RIGS.StrongBasis.Buchberger (lex _) public
  using (StrongBasis; module StrongBasis; strongBasis; decide; _∈?⟨_⟩)

-- integer literals for expressions; natural-number literals keep working
instance
  ℕ-number : Number ℕ
  ℕ-number = ℕ-Literals.number

  Expr-number : ∀ {n} → Number (Expr n)
  Expr-number = record { Constraint = λ _ → ⊤ ; fromNat = λ k → con (+ k) }

  Expr-negative : ∀ {n} → Negative (Expr n)
  Expr-negative = record { Constraint = λ _ → ⊤ ; fromNeg = λ k → con (ℤ.- (+ k)) }

------------------------------------------------------------------------
-- Semantics in an arbitrary commutative ring (L2): any carrier, any
-- setoid equality, any universe levels.  Integer coefficients are
-- interpreted by the canonical map ℤ → R.

module _ {c ℓ} (R : CommutativeRing c ℓ) where

  open CommutativeRing R using (Carrier; _≈_; 0#; trans; sym)

  private
    module Ev  = RIGS.Polynomial.Eval ℤ-coefficients (lex _) (fromCommutativeRing R) (ℤ⟶ R)
    module Sem = RIGS.Ideal.Semantics ℤ-coefficients (lex _) (fromCommutativeRing R) (ℤ⟶ R)

  open Ev public
    using (Env; ⟦_⟧; ⟦_⟧ₑ; ⟦+⟧; ⟦*⟧; ⟦-⟧; ⟦·⟧; normalise-sound; reify-sound; solve)
  open Sem public using (Σ⟦_⊗_⟧; combine; sound)

  -- sound, stated for expressions: if every generator vanishes at ρ,
  -- so does every expression whose normal form has a certificate
  soundₑ : ∀ {n k} (p : Expr n) (E : Vec (Expr n) k)
         → normalise p ∈⟨ map normalise E ⟩
         → ∀ ρ → (∀ i → ⟦ lookup E i ⟧ₑ ρ ≈ 0#) → ⟦ p ⟧ₑ ρ ≈ 0#
  soundₑ p E m ρ E≈0 =
    trans (sym (normalise-sound p ρ))
          (sound m ρ (λ i → trans (⟦⟧-lookup i) (E≈0 i)))
    where
    open import Data.Vec.Properties using (lookup-map)
    ⟦⟧-lookup : ∀ i → ⟦ lookup (map normalise E) i ⟧ ρ ≈ ⟦ lookup E i ⟧ₑ ρ
    ⟦⟧-lookup i = trans (Ev.⟦⟧-cong (lookup-map i normalise E) ρ) (normalise-sound (lookup E i) ρ)
