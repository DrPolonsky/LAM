-- Mimics the parent prelude: its own ≡, ℕ and List bound to builtins.
module PreludeLike where
data _≡_ {l} {A : Set l} (a : A) : A → Set l where
  refl : a ≡ a
{-# BUILTIN EQUALITY _≡_ #-}
data ℕ : Set where
  zero : ℕ
  succ : ℕ → ℕ
{-# BUILTIN NATURAL ℕ #-}
data List (A : Set) : Set where
  [] : List A
  _∷_ : A → List A → List A
{-# BUILTIN LIST List #-}
