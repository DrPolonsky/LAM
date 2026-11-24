{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- The integers as coefficients (SPEC 3.1), and the Euclidean facts the
-- Gröbner theory uses (SPEC 3.2, D3), so that ℤ is used through this
-- module only.
--
--   _∣_, _∣?_     stdlib's signed divisibility (a proof carries the quotient)
--   exquo k z     the exact quotient z / k when k ∣ z
--   egcd a b      (d , u , v) with d = gcd a b ≥ 0 and d = u a + v b,
--                 by the extended Euclidean algorithm on |a|, |b|
--
-- The equalities here are between integers, which are coefficients and
-- therefore syntax; stdlib's ring solver for ℤ proves the identities.
------------------------------------------------------------------------

module RIGS.Coefficient.Integer where

open import Data.Integer.Base using (ℤ; +_; -[1+_]; _+_; _*_; _-_; -_; 0ℤ; 1ℤ; -1ℤ; ∣_∣; ≢-nonZero)
open import Data.Integer.Properties
  using (_≟_; +-*-isCommutativeSemiring; i*j≡0⇒i≡0∨j≡0; neg-injective;
         pos-+; pos-*; *-cancelʳ-≡; *-identityˡ; *-zeroʳ; -1*i≡-i; ∣i∣≡0⇒i≡0)
import Data.Integer.Divisibility as Unsigned
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.DivMod as ℕ
import Data.Nat.Divisibility as ℕ
open import Data.Nat.Induction using (<-wellFounded-fast)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Induction.WellFounded using (Acc; acc)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Nullary.Negation.Core using (contradiction)

open import RIGS.Coefficient using (Coefficients)

-- divisibility: k ∣ z is a record with the quotient q and z ≡ q * k
open import Data.Integer.Divisibility.Signed public
  using (_∣_; divides; quotient; _∣?_; ∣-refl; ∣-trans; ∣m∣n⇒∣m+n; ∣m∣n⇒∣m-n;
         ∣n⇒∣m*n; ∣m⇒∣m*n; ∣m⇒∣-m)
-- k ∣ z exactly when ∣ k ∣ divides ∣ z ∣ in ℕ
open import Data.Integer.Divisibility.Signed public using (∣ᵤ⇒∣; ∣⇒∣ᵤ)

ℤ-coefficients : Coefficients
ℤ-coefficients = record
  { Carrier = ℤ
  ; _+_ = _+_ ; _*_ = _*_ ; -_ = -_ ; 0# = 0ℤ ; 1# = 1ℤ ; _≟_ = _≟_
  ; isCommutativeSemiring = +-*-isCommutativeSemiring
  ; zero-product = λ x y → i*j≡0⇒i≡0∨j≡0 x
  ; 1≢0          = λ ()
  ; -‿0          = refl
  ; -‿≡0         = λ x eq → neg-injective {x} {0ℤ} eq
  }

------------------------------------------------------------------------
-- Exact division

exquo : ℤ → ℤ → ℤ
exquo k z with k ∣? z
... | yes (divides q _) = q
... | no  _             = 0ℤ

exquo-correct : ∀ {k z} → k ∣ z → exquo k z * k ≡ z
exquo-correct {k} {z} k∣z with k ∣? z
... | yes (divides q eq) = sym eq
... | no  ¬k∣z          = contradiction k∣z ¬k∣z

------------------------------------------------------------------------
-- The extended Euclidean algorithm

private
  open +-*-Solver using (solve; _:+_; _:*_; _:-_; _:=_)

  step : ℕ → ℕ × ℤ × ℤ → ℕ × ℤ × ℤ
  step q (d , x , y) = d , y , x - + q * y

  egcdℕ′ : ∀ m n → Acc ℕ._<_ n → ℕ × ℤ × ℤ
  egcdℕ′ m zero      _        = m , 1ℤ , 0ℤ
  egcdℕ′ m n@(suc _) (acc rs) = step (m ℕ./ n) (egcdℕ′ n (m ℕ.% n) (rs (ℕ.m%n<n m n)))

  dℕ xℕ yℕ : ∀ m n → Acc ℕ._<_ n → _
  dℕ m n a = proj₁ (egcdℕ′ m n a)
  xℕ m n a = proj₁ (proj₂ (egcdℕ′ m n a))
  yℕ m n a = proj₂ (proj₂ (egcdℕ′ m n a))

  bezoutℕ′ : ∀ m n a → + dℕ m n a ≡ xℕ m n a * + m + yℕ m n a * + n
  bezoutℕ′ m zero      _        = solve 1 (λ m → m := con 1ℤ :* m :+ con 0ℤ :* con 0ℤ) refl (+ m)
    where open +-*-Solver using (con)
  bezoutℕ′ m n@(suc _) (acc rs) = begin
    + d                                ≡⟨ bezoutℕ′ n (m ℕ.% n) (rs (ℕ.m%n<n m n)) ⟩
    x * + n + y * + r                  ≡⟨ solve 5 (λ x y r q n → x :* n :+ y :* r := y :* (r :+ q :* n) :+ (x :- q :* y) :* n)
                                                refl x y (+ r) (+ q) (+ n) ⟩
    y * (+ r + + q * + n) + (x - + q * y) * + n ≡⟨ cong (λ z → y * z + (x - + q * y) * + n) (sym +m) ⟩
    y * + m + (x - + q * y) * + n      ∎
    where
    open ≡-Reasoning
    q  = m ℕ./ n
    r  = m ℕ.% n
    a′ = rs (ℕ.m%n<n m n)
    d  = dℕ n r a′
    x  = xℕ n r a′
    y  = yℕ n r a′
    +m : + m ≡ + r + + q * + n
    +m = trans (cong +_ (ℕ.m≡m%n+[m/n]*n m n)) (trans (pos-+ r (q ℕ.* n)) (cong (λ t → + r + t) (pos-* q n)))

  dvdℕ′ : ∀ m n a → dℕ m n a ℕ.∣ m × dℕ m n a ℕ.∣ n
  dvdℕ′ m zero      _        = ℕ.∣-refl , (m ℕ.∣0)
  dvdℕ′ m n@(suc _) (acc rs) =
    subst (dℕ n (m ℕ.% n) (rs (ℕ.m%n<n m n)) ℕ.∣_) (sym (ℕ.m≡m%n+[m/n]*n m n))
          (ℕ.∣m∣n⇒∣m+n (proj₂ ih) (ℕ.∣-trans (proj₁ ih) (ℕ.n∣m*n (m ℕ./ n))))
    , proj₁ ih
    where ih = dvdℕ′ n (m ℕ.% n) (rs (ℕ.m%n<n m n))

  sgn : ℤ → ℤ
  sgn (+ _)    = 1ℤ
  sgn -[1+ _ ] = -1ℤ

  sgn-abs : ∀ a → sgn a * a ≡ + ∣ a ∣
  sgn-abs (+ m)    = *-identityˡ (+ m)
  sgn-abs -[1+ m ] = -1*i≡-i -[1+ m ]

  acc∣ : (b : ℤ) → Acc ℕ._<_ ∣ b ∣
  acc∣ b = <-wellFounded-fast ∣ b ∣

egcd : ℤ → ℤ → ℤ × ℤ × ℤ
egcd a b = + dℕ (∣ a ∣) (∣ b ∣) (acc∣ b) , xℕ (∣ a ∣) (∣ b ∣) (acc∣ b) * sgn a , yℕ (∣ a ∣) (∣ b ∣) (acc∣ b) * sgn b

gcd : ℤ → ℤ → ℤ
gcd a b = proj₁ (egcd a b)

bezout-u bezout-v : ℤ → ℤ → ℤ
bezout-u a b = proj₁ (proj₂ (egcd a b))
bezout-v a b = proj₂ (proj₂ (egcd a b))

bezout : ∀ a b → gcd a b ≡ bezout-u a b * a + bezout-v a b * b
bezout a b = begin
  + d                                   ≡⟨ bezoutℕ′ (∣ a ∣) (∣ b ∣) (acc∣ b) ⟩
  x * + (∣ a ∣) + y * + (∣ b ∣)              ≡⟨ cong₂ (λ s t → x * s + y * t) (sym (sgn-abs a)) (sym (sgn-abs b)) ⟩
  x * (sgn a * a) + y * (sgn b * b)     ≡⟨ solve 6 (λ x y sa a sb b → x :* (sa :* a) :+ y :* (sb :* b)
                                                  := (x :* sa) :* a :+ (y :* sb) :* b) refl x y (sgn a) a (sgn b) b ⟩
  (x * sgn a) * a + (y * sgn b) * b     ∎
  where
  open ≡-Reasoning
  d = dℕ (∣ a ∣) (∣ b ∣) (acc∣ b)
  x = xℕ (∣ a ∣) (∣ b ∣) (acc∣ b)
  y = yℕ (∣ a ∣) (∣ b ∣) (acc∣ b)

gcd∣ˡ : ∀ a b → gcd a b ∣ a
gcd∣ˡ a b = ∣ᵤ⇒∣ (proj₁ (dvdℕ′ (∣ a ∣) (∣ b ∣) (acc∣ b)))

gcd∣ʳ : ∀ a b → gcd a b ∣ b
gcd∣ʳ a b = ∣ᵤ⇒∣ (proj₂ (dvdℕ′ (∣ a ∣) (∣ b ∣) (acc∣ b)))

gcd-greatest : ∀ {k a b} → k ∣ a → k ∣ b → k ∣ gcd a b
gcd-greatest {k} {a} {b} k∣a k∣b =
  subst (k ∣_) (sym (bezout a b)) (∣m∣n⇒∣m+n (∣n⇒∣m*n (bezout-u a b) k∣a) (∣n⇒∣m*n (bezout-v a b) k∣b))

gcd≢0 : ∀ {a} b → a ≢ 0ℤ → gcd a b ≢ 0ℤ
gcd≢0 {a} b a≢0 d≡0 with gcd∣ˡ a b
... | divides q a≡qd = a≢0 (trans a≡qd (trans (cong (q *_) d≡0) (*-zeroʳ q)))

-- with d = gcd a b ≠ 0:  u · (a / d) + v · (b / d) = 1
bezout-unit : ∀ a b → gcd a b ≢ 0ℤ
            → bezout-u a b * exquo (gcd a b) a + bezout-v a b * exquo (gcd a b) b ≡ 1ℤ
bezout-unit a b d≢0 = *-cancelʳ-≡ _ 1ℤ d {{≢-nonZero d≢0}} (begin
  (u * a′ + v * b′) * d       ≡⟨ solve 5 (λ u a′ v b′ d → (u :* a′ :+ v :* b′) :* d := u :* (a′ :* d) :+ v :* (b′ :* d))
                                       refl u a′ v b′ d ⟩
  u * (a′ * d) + v * (b′ * d) ≡⟨ cong₂ (λ s t → u * s + v * t) (exquo-correct (gcd∣ˡ a b)) (exquo-correct (gcd∣ʳ a b)) ⟩
  u * a + v * b               ≡⟨ sym (bezout a b) ⟩
  d                           ≡⟨ sym (*-identityˡ d) ⟩
  1ℤ * d                      ∎)
  where
  open ≡-Reasoning
  d  = gcd a b
  u  = bezout-u a b
  v  = bezout-v a b
  a′ = exquo d a
  b′ = exquo d b

------------------------------------------------------------------------
-- Absolute values, for the termination measure

∣∣≢0 : ∀ {z} → z ≢ 0ℤ → ∣ z ∣ ≢ 0
∣∣≢0 z≢0 eq = z≢0 (∣i∣≡0⇒i≡0 eq)
