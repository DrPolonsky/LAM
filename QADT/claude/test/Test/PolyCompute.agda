{-# OPTIONS --safe --cubical-compatible #-}

-- Normal forms compute by refl.
module Test.PolyCompute where

open import Data.Fin.Base using (zero; suc)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.List.Base using ([]; _∷_)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Test.Instances
open ℤP using (terms; _x^_)
open ℤE

x y : Expr 2
x = var zero
y = var (suc zero)

κ : _ → Expr 2
κ = con

-- (x + 1)(x - 1) = x² - 1
_ : terms (normalise ((x :+ κ (+ 1)) :* (x :- κ (+ 1))))
  ≡ (+ 1) x^ (2 ∷ 0 ∷ []) ∷ -[1+ 0 ] x^ (0 ∷ 0 ∷ []) ∷ []
_ = refl

-- (x + y)³ in lex order
_ : terms (normalise ((x :+ y) :^ 3))
  ≡ (+ 1) x^ (3 ∷ 0 ∷ []) ∷ (+ 3) x^ (2 ∷ 1 ∷ []) ∷ (+ 3) x^ (1 ∷ 2 ∷ [])
  ∷ (+ 1) x^ (0 ∷ 3 ∷ []) ∷ []
_ = refl

-- x - x = 0
_ : terms (normalise (x :- x)) ≡ []
_ = refl
