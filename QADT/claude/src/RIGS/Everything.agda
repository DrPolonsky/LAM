{-# OPTIONS --safe --cubical-compatible #-}

-- Every module of the library, so that one check covers them all.
module RIGS.Everything where

import RIGS.Coefficient
import RIGS.Coefficient.Integer
import RIGS.Coefficient.Natural
import RIGS.Coefficient.Morphism
import RIGS.Monomial
import RIGS.Monomial.Order
import RIGS.Monomial.Lex
import RIGS.Polynomial.Base
import RIGS.Polynomial.Sum
import RIGS.Polynomial.Expr
import RIGS.Polynomial.Eval
import RIGS.Polynomial.Properties
import RIGS.Ideal
import RIGS.Reduction
import RIGS.StrongBasis.Base
import RIGS.StrongBasis.Steps
import RIGS.StrongBasis.Criterion
import RIGS.StrongBasis.GPoly
import RIGS.StrongBasis.Check
import RIGS.StrongBasis.Lift
import RIGS.StrongBasis.Closed
import RIGS.StrongBasis.Termination
import RIGS.StrongBasis.Buchberger
import RIGS.Solver
import RIGS.Solver.List
import RIGS.Examples.GaussianIntegers
import RIGS.Examples.ZSqrtMinus5
import RIGS.WellFounded.AlmostFull
import RIGS.WellFounded.FromAF
