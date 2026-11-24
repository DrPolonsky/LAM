module NatB where
data Nat : Set where
  z : Nat
  s : Nat → Nat
{-# BUILTIN NATURAL Nat #-}
