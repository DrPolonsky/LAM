{-# OPTIONS --safe --cubical-compatible #-}

-- The extended Euclidean algorithm computes by refl.
module Test.Arithmetic where

open import Data.Integer.Base using (ℤ; +_; -[1+_]; _+_; _*_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import RIGS.Coefficient.Integer

_ : egcd (+ 12) (+ 18) ≡ (+ 6 , -[1+ 0 ] , + 1)
_ = refl

_ : gcd (-[1+ 3 ]) (+ 6) ≡ + 2       -- gcd(-4, 6)
_ = refl

_ : bezout-u (-[1+ 3 ]) (+ 6) * -[1+ 3 ] + bezout-v (-[1+ 3 ]) (+ 6) * + 6 ≡ + 2
_ = refl

_ : gcd (+ 0) (+ 0) ≡ + 0
_ = refl

_ : gcd (+ 1071) (+ 462) ≡ + 21
_ = refl

_ : exquo (+ 7) (-[1+ 34 ]) ≡ -[1+ 4 ]   -- -35 / 7
_ = refl
