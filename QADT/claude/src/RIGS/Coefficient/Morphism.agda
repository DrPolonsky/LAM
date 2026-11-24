{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- The canonical coefficient maps (SPEC 6.2)
--
--   ℕ⟶ : ℕ into any commutative semiring, n ↦ 1# + ⋯ + 1#
--   ℤ⟶ : ℤ into any commutative ring, + n ↦ n · 1#, -[1+ n ] ↦ - ((1+n) · 1#)
--
-- as morphisms into the almost commutative rings fromCommutativeSemiring
-- and fromCommutativeRing.  Setoid reasoning in the target throughout;
-- the ≡ used is between natural numbers and integers.
------------------------------------------------------------------------

module RIGS.Coefficient.Morphism where

open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Algebra.Solver.Ring.AlmostCommutativeRing
  using (_-Raw-AlmostCommutative⟶_; fromCommutativeRing; fromCommutativeSemiring)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ℤ
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕ
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)

open import RIGS.Coefficient using (Coefficients)
open import RIGS.Coefficient.Integer using (ℤ-coefficients)
open import RIGS.Coefficient.Natural using (ℕ-coefficients)

------------------------------------------------------------------------
-- ℕ into a commutative semiring

module FromNat {c ℓ} (S : CommutativeSemiring c ℓ) where

  open CommutativeSemiring S
  open import Relation.Binary.Reasoning.Setoid setoid

  fromℕ : ℕ → Carrier
  fromℕ zero    = 0#
  fromℕ (suc n) = 1# + fromℕ n

  fromℕ-cong : ∀ {m n} → m ≡ n → fromℕ m ≈ fromℕ n
  fromℕ-cong ≡.refl = refl

  fromℕ-+ : ∀ m n → fromℕ (m ℕ.+ n) ≈ fromℕ m + fromℕ n
  fromℕ-+ zero    n = sym (+-identityˡ _)
  fromℕ-+ (suc m) n = trans (+-congˡ (fromℕ-+ m n)) (sym (+-assoc _ _ _))

  fromℕ-* : ∀ m n → fromℕ (m ℕ.* n) ≈ fromℕ m * fromℕ n
  fromℕ-* zero    n = sym (zeroˡ _)
  fromℕ-* (suc m) n = begin
    fromℕ (n ℕ.+ m ℕ.* n)          ≈⟨ fromℕ-+ n (m ℕ.* n) ⟩
    fromℕ n + fromℕ (m ℕ.* n)      ≈⟨ +-cong (sym (*-identityˡ _)) (fromℕ-* m n) ⟩
    1# * fromℕ n + fromℕ m * fromℕ n ≈⟨ sym (distribʳ _ _ _) ⟩
    (1# + fromℕ m) * fromℕ n       ∎

ℕ⟶ : ∀ {c ℓ} (S : CommutativeSemiring c ℓ)
   → Coefficients.rawRing ℕ-coefficients -Raw-AlmostCommutative⟶ fromCommutativeSemiring S
ℕ⟶ S = record
  { ⟦_⟧    = fromℕ
  ; +-homo = fromℕ-+
  ; *-homo = fromℕ-*
  ; -‿homo = λ _ → refl
  ; 0-homo = refl
  ; 1-homo = +-identityʳ _
  }
  where open CommutativeSemiring S; open FromNat S

------------------------------------------------------------------------
-- ℤ into a commutative ring

module FromInt {c ℓ} (R : CommutativeRing c ℓ) where

  open CommutativeRing R
  open import Algebra.Properties.Ring ring
    using (-‿distribˡ-*; -‿distribʳ-*; -‿involutive; -0#≈0#; -‿+-comm)
  open import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup
    using () renaming (interchange to +-interchange)
  open import Relation.Binary.Reasoning.Setoid setoid
  open FromNat commutativeSemiring public

  fromℤ : ℤ → Carrier
  fromℤ (+ n)      = fromℕ n
  fromℤ -[1+ n ]   = - fromℕ (suc n)

  fromℤ-cong : ∀ {i j} → i ≡ j → fromℤ i ≈ fromℤ j
  fromℤ-cong ≡.refl = refl

  fromℤ-neg : ∀ i → fromℤ (ℤ.- i) ≈ - fromℤ i
  fromℤ-neg (+ zero)  = sym -0#≈0#
  fromℤ-neg (+ suc n) = refl
  fromℤ-neg -[1+ n ]  = sym (-‿involutive _)

  -- 1 + a - (1 + b) ≈ a - b
  private
    cancel-1 : ∀ a b → (1# + a) + - (1# + b) ≈ a + - b
    cancel-1 a b = begin
      (1# + a) + - (1# + b)    ≈⟨ +-congˡ (sym (-‿+-comm _ _)) ⟩
      (1# + a) + (- 1# + - b)  ≈⟨ +-interchange _ _ _ _ ⟩
      (1# + - 1#) + (a + - b)  ≈⟨ +-congʳ (-‿inverseʳ _) ⟩
      0# + (a + - b)           ≈⟨ +-identityˡ _ ⟩
      a + - b                  ∎

  fromℤ-⊖ : ∀ m n → fromℤ (m ℤ.⊖ n) ≈ fromℕ m + - fromℕ n
  fromℤ-⊖ m       zero    = begin
    fromℕ m           ≈⟨ sym (+-identityʳ _) ⟩
    fromℕ m + 0#      ≈⟨ +-congˡ (sym -0#≈0#) ⟩
    fromℕ m + - 0#    ∎
  fromℤ-⊖ zero    (suc n) = sym (+-identityˡ _)
  fromℤ-⊖ (suc m) (suc n) = begin
    fromℤ (suc m ℤ.⊖ suc n)                 ≈⟨ fromℤ-cong (ℤ.[1+m]⊖[1+n]≡m⊖n m n) ⟩
    fromℤ (m ℤ.⊖ n)                         ≈⟨ fromℤ-⊖ m n ⟩
    fromℕ m + - fromℕ n                     ≈⟨ sym (cancel-1 _ _) ⟩
    (1# + fromℕ m) + - (1# + fromℕ n)       ∎

  fromℤ-+ : ∀ i j → fromℤ (i ℤ.+ j) ≈ fromℤ i + fromℤ j
  fromℤ-+ -[1+ m ] -[1+ n ] = begin
    - fromℕ (suc (suc (m ℕ.+ n)))             ≈⟨ -‿cong (fromℕ-cong (≡.cong suc (≡.sym (ℕ.+-suc m n)))) ⟩
    - fromℕ (suc m ℕ.+ suc n)                 ≈⟨ -‿cong (fromℕ-+ (suc m) (suc n)) ⟩
    - (fromℕ (suc m) + fromℕ (suc n))         ≈⟨ sym (-‿+-comm _ _) ⟩
    - fromℕ (suc m) + - fromℕ (suc n)         ∎
  fromℤ-+ -[1+ m ] (+ n)    = trans (fromℤ-⊖ n (suc m)) (+-comm _ _)
  fromℤ-+ (+ m)    -[1+ n ] = fromℤ-⊖ m (suc n)
  fromℤ-+ (+ m)    (+ n)    = fromℕ-+ m n

  fromℤ-* : ∀ i j → fromℤ (i ℤ.* j) ≈ fromℤ i * fromℤ j
  fromℤ-* (+ m) (+ n) = begin
    fromℤ (+ m ℤ.* + n)   ≈⟨ fromℤ-cong (≡.sym (ℤ.pos-* m n)) ⟩
    fromℕ (m ℕ.* n)       ≈⟨ fromℕ-* m n ⟩
    fromℕ m * fromℕ n     ∎
  fromℤ-* (+ m) -[1+ n ] = begin
    fromℤ (+ m ℤ.* ℤ.- + suc n)       ≈⟨ fromℤ-cong (≡.sym (ℤ.neg-distribʳ-* (+ m) (+ suc n))) ⟩
    fromℤ (ℤ.- (+ m ℤ.* + suc n))     ≈⟨ fromℤ-neg (+ m ℤ.* + suc n) ⟩
    - fromℤ (+ m ℤ.* + suc n)         ≈⟨ -‿cong (fromℤ-* (+ m) (+ suc n)) ⟩
    - (fromℕ m * fromℕ (suc n))       ≈⟨ -‿distribʳ-* _ _ ⟩
    fromℕ m * - fromℕ (suc n)         ∎
  fromℤ-* -[1+ m ] (+ n) = begin
    fromℤ (ℤ.- + suc m ℤ.* + n)       ≈⟨ fromℤ-cong (≡.sym (ℤ.neg-distribˡ-* (+ suc m) (+ n))) ⟩
    fromℤ (ℤ.- (+ suc m ℤ.* + n))     ≈⟨ fromℤ-neg (+ suc m ℤ.* + n) ⟩
    - fromℤ (+ suc m ℤ.* + n)         ≈⟨ -‿cong (fromℤ-* (+ suc m) (+ n)) ⟩
    - (fromℕ (suc m) * fromℕ n)       ≈⟨ -‿distribˡ-* _ _ ⟩
    - fromℕ (suc m) * fromℕ n         ∎
  fromℤ-* -[1+ m ] -[1+ n ] = begin
    fromℤ (+ suc m ℤ.* + suc n)                 ≈⟨ fromℤ-* (+ suc m) (+ suc n) ⟩
    fromℕ (suc m) * fromℕ (suc n)               ≈⟨ sym (-‿involutive _) ⟩
    - - (fromℕ (suc m) * fromℕ (suc n))         ≈⟨ -‿cong (-‿distribˡ-* _ _) ⟩
    - (- fromℕ (suc m) * fromℕ (suc n))         ≈⟨ -‿distribʳ-* _ _ ⟩
    - fromℕ (suc m) * - fromℕ (suc n)           ∎

ℤ⟶ : ∀ {c ℓ} (R : CommutativeRing c ℓ)
   → Coefficients.rawRing ℤ-coefficients -Raw-AlmostCommutative⟶ fromCommutativeRing R
ℤ⟶ R = record
  { ⟦_⟧    = fromℤ
  ; +-homo = fromℤ-+
  ; *-homo = fromℤ-*
  ; -‿homo = fromℤ-neg
  ; 0-homo = refl
  ; 1-homo = +-identityʳ _
  }
  where open CommutativeRing R; open FromInt R
