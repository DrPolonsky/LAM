{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- L3: the same normal forms and identity checker with ℕ coefficients,
-- evaluated in an arbitrary commutative semiring (no negation anywhere).
-- (ADT, Iso) and (Set, bijections) are instances of the module
-- parameter S.
------------------------------------------------------------------------

module Test.NatCoefficients where

open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.Solver.Ring.AlmostCommutativeRing using (fromCommutativeSemiring)
open import Data.Fin.Base using (zero; suc)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality.Core using (refl)

open import RIGS.Coefficient.Natural using (ℕ-coefficients)
open import RIGS.Coefficient.Morphism using (ℕ⟶)
open import RIGS.Monomial.Lex using (lex)
open import RIGS.Polynomial.Expr ℕ-coefficients (lex _)
import RIGS.Polynomial.Eval

module _ {c ℓ} (S : CommutativeSemiring c ℓ) where

  open CommutativeSemiring S using (Carrier; _≈_; 0#)
  open RIGS.Polynomial.Eval ℕ-coefficients (lex _) (fromCommutativeSemiring S) (ℕ⟶ S)

  private
    x y : Expr 2
    x = var zero
    y = var (suc zero)

  -- (x + y)² = x² + 2xy + y², by normalising both sides
  binomial : ∀ a b → ⟦ (x :+ y) :^ 2 ⟧ₑ (a ∷ b ∷ [])
                   ≈ ⟦ x :^ 2 :+ con 2 :* x :* y :+ y :^ 2 ⟧ₑ (a ∷ b ∷ [])
  binomial a b = solve ((x :+ y) :^ 2) (x :^ 2 :+ con 2 :* x :* y :+ y :^ 2) refl (a ∷ b ∷ [])

  -- (1 + x)³ = 1 + 3x + 3x² + x³
  cube : ∀ a → ⟦ (con 1 :+ x) :^ 3 ⟧ₑ (a ∷ 0# ∷ [])
             ≈ ⟦ con 1 :+ con 3 :* x :+ con 3 :* x :^ 2 :+ x :^ 3 ⟧ₑ (a ∷ 0# ∷ [])
  cube a = solve ((con 1 :+ x) :^ 3) (con 1 :+ con 3 :* x :+ con 3 :* x :^ 2 :+ x :^ 3) refl (a ∷ 0# ∷ [])
