{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- The polynomial layer instantiated as the solver uses it: integer
-- coefficients, lexicographic order.
------------------------------------------------------------------------

module Test.Instances where

open import RIGS.Coefficient.Integer using (ℤ-coefficients)
open import RIGS.Monomial.Lex using (lex)

import RIGS.Polynomial.Base
import RIGS.Polynomial.Expr

module ℤP = RIGS.Polynomial.Base ℤ-coefficients (lex _)
module ℤE = RIGS.Polynomial.Expr ℤ-coefficients (lex _)
