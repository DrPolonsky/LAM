{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- Polynomial expressions: syntax with variables, constants, +, * and
-- negation; normalisation into Poly n and the way back (SPEC 6.1).
------------------------------------------------------------------------

open import RIGS.Coefficient using (Coefficients)
open import RIGS.Monomial.Order using (MonomialOrder)

module RIGS.Polynomial.Expr
  (K : Coefficients) (ord : ∀ {n} → MonomialOrder n) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using ([]; _∷_)
open import Function.Base using (id; _∘_)

open import RIGS.Monomial using (Mon)
open import RIGS.Polynomial.Base K ord
open Coefficients K using (0#; 1#)

private
  variable
    n : ℕ

infixl 6 _:+_ _:-_
infixl 7 _:*_
infix  8 :-_
infixr 9 _:^_

data Expr (n : ℕ) : Set where
  con  : C → Expr n
  var  : Fin n → Expr n
  _:+_ : Expr n → Expr n → Expr n
  _:*_ : Expr n → Expr n → Expr n
  :-_  : Expr n → Expr n

_:-_ : Expr n → Expr n → Expr n
e :- f = e :+ :- f

_:^_ : Expr n → ℕ → Expr n
e :^ zero  = con 1#
e :^ suc k = e :* e :^ k

normalise : Expr n → Poly n
normalise (con c)  = conₚ c
normalise (var i)  = varₚ i
normalise (e :+ f) = normalise e +ₚ normalise f
normalise (e :* f) = normalise e *ₚ normalise f
normalise (:- e)   = -ₚ normalise e

-- back to syntax: Σ c · x₁^a₁ ⋯ xₙ^aₙ
reifyₘ′ : ∀ {k} → (Fin k → Fin n) → Mon k → Expr n
reifyₘ′ f []      = con 1#
reifyₘ′ f (a ∷ m) = var (f zero) :^ a :* reifyₘ′ (f ∘ suc) m

reifyₘ : Mon n → Expr n
reifyₘ = reifyₘ′ id

reifyᵣ : RawPoly n → Expr n
reifyᵣ []            = con 0#
reifyᵣ (c x^ m ∷ xs) = con c :* reifyₘ m :+ reifyᵣ xs

reify : Poly n → Expr n
reify p = reifyᵣ (terms p)
