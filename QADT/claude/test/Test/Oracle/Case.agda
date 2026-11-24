{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- The shape of the oracle's test data (tools/gen_tests.py).
------------------------------------------------------------------------

module Test.Oracle.Case where

open import Data.Bool.Base using (Bool)
open import Data.List.Base using (List)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_)
open import Data.Vec.Base using (Vec)

open import RIGS.Solver using (Expr)

record Case (n k s : ℕ) : Set where
  field
    E         : Vec (Expr n) k             -- generators
    G         : Vec (Expr n) s             -- the oracle's strong basis for ⟨E⟩
    cofactors : Vec (Vec (Expr n) k) s     -- G[i] = Σⱼ cofactors[i][j] · E[j]
    queries   : List (Expr n × Bool)       -- query and its membership in ⟨E⟩
