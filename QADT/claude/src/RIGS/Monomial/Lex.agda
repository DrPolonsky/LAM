{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- The lexicographic order with x₁ > x₂ > … > xₙ (SPEC 4.3, D4): compare
-- exponents of x₁ first, then of x₂, and so on.  It is the order of the
-- thesis (def:lex) and of the oracle (tuple comparison in Python).
------------------------------------------------------------------------

module RIGS.Monomial.Lex where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_)
import Data.Nat.Properties as ℕ
import Data.Nat.Induction as ℕ using (<-wellFounded)
open import Data.Vec.Base using (Vec; []; _∷_)
import Data.Vec.Properties as Vec
open import Induction.WellFounded using (WellFounded; WfRec; Acc; acc)
open import Level using (0ℓ)
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Definitions using (Trichotomous; tri<; tri≈; tri>)
open import Relation.Binary.Structures
  using (IsStrictTotalOrder; IsStrictPartialOrder)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; cong; cong₂; isEquivalence; subst; resp₂)
  renaming (sym to ≡-sym; trans to ≡-trans)
open import Relation.Nullary.Negation.Core using (¬_; contradiction)

open import RIGS.Monomial
open import RIGS.Monomial.Order using (MonomialOrder)

private
  variable
    n : ℕ

infix 4 _<ₗ_

data _<ₗ_ : Mon n → Mon n → Set where
  here  : ∀ {a b} {as bs : Mon n} → a ℕ.< b → (a ∷ as) <ₗ (b ∷ bs)
  there : ∀ {a b} {as bs : Mon n} → a ≡ b → as <ₗ bs → (a ∷ as) <ₗ (b ∷ bs)
  -- the equation is explicit so that the indices are linear, which
  -- matching without K needs

<ₗ⇒≢ : {m k : Mon n} → m <ₗ k → m ≢ k
<ₗ⇒≢ (here a<b)  eq = ℕ.<⇒≢ a<b (Vec.∷-injectiveˡ eq)
<ₗ⇒≢ (there _ p) eq = <ₗ⇒≢ p (Vec.∷-injectiveʳ eq)

<ₗ-irrefl : {m : Mon n} → ¬ (m <ₗ m)
<ₗ-irrefl p = <ₗ⇒≢ p refl

<ₗ-trans : {m k l : Mon n} → m <ₗ k → k <ₗ l → m <ₗ l
<ₗ-trans (here p)       (here q)        = here (ℕ.<-trans p q)
<ₗ-trans (here p)       (there refl _)  = here p
<ₗ-trans (there refl _) (here q)        = here q
<ₗ-trans (there e p)    (there e′ q)    = there (≡-trans e e′) (<ₗ-trans p q)

<ₗ-asym : {m k : Mon n} → m <ₗ k → ¬ (k <ₗ m)
<ₗ-asym p q = <ₗ-irrefl (<ₗ-trans p q)

<ₗ-cmp : Trichotomous {A = Mon n} _≡_ _<ₗ_
<ₗ-cmp []       []       = tri≈ (λ ()) refl (λ ())
<ₗ-cmp (a ∷ as) (b ∷ bs) with ℕ.<-cmp a b
... | tri< a<b a≢b _ = tri< (here a<b) (λ eq → a≢b (Vec.∷-injectiveˡ eq))
                            (λ { (here b<a)     → ℕ.<-asym a<b b<a
                               ; (there b≡a _) → a≢b (≡-sym b≡a) })
... | tri> _ a≢b b<a = tri> (λ { (here a<b)     → ℕ.<-asym a<b b<a
                               ; (there a≡b _) → a≢b a≡b })
                            (λ eq → a≢b (Vec.∷-injectiveˡ eq)) (here b<a)
... | tri≈ _ a≡b _ with <ₗ-cmp as bs
...   | tri< p q r = tri< (there a≡b p) (λ eq → q (Vec.∷-injectiveʳ eq))
                          (λ { (here b<a)  → ℕ.<⇒≢ b<a (≡-sym a≡b)
                             ; (there _ s) → r s })
...   | tri≈ p as≡bs r = tri≈ (λ { (here a<b)  → ℕ.<⇒≢ a<b a≡b
                                 ; (there _ s) → p s })
                              (cong₂ _∷_ a≡b as≡bs)
                              (λ { (here b<a)  → ℕ.<⇒≢ b<a (≡-sym a≡b)
                                 ; (there _ s) → r s })
...   | tri> p q r = tri> (λ { (here a<b)  → ℕ.<⇒≢ a<b a≡b
                             ; (there _ s) → p s })
                          (λ eq → q (Vec.∷-injectiveʳ eq)) (there (≡-sym a≡b) r)

<ₗ-isStrictTotalOrder : IsStrictTotalOrder {A = Mon n} _≡_ _<ₗ_
<ₗ-isStrictTotalOrder = record
  { isStrictPartialOrder = record
      { isEquivalence = isEquivalence
      ; irrefl        = λ { refl → <ₗ-irrefl }
      ; trans         = <ₗ-trans
      ; <-resp-≈      = resp₂ _<ₗ_
      }
  ; compare = <ₗ-cmp
  }

-- Well-foundedness, by induction on the length and lexicographically
-- on (head, tail).
module _ {n} (wf : WellFounded (_<ₗ_ {n})) where

  <ₗ-acc : ∀ {a} {as : Mon n} → Acc ℕ._<_ a → Acc _<ₗ_ as
         → WfRec _<ₗ_ (Acc _<ₗ_) (a ∷ as)
  <ₗ-acc (acc ra) _         {b ∷ bs} (here b<a)         = acc (<ₗ-acc (ra b<a) (wf bs))
  <ₗ-acc acc-a    (acc ras) {_ ∷ bs} (there refl bs<as) = acc (<ₗ-acc acc-a (ras bs<as))

<ₗ-wellFounded : ∀ n → WellFounded (_<ₗ_ {n})
<ₗ-wellFounded zero    [] = acc λ ()
<ₗ-wellFounded (suc n) (a ∷ as) =
  acc (<ₗ-acc (<ₗ-wellFounded n) (ℕ.<-wellFounded a) (<ₗ-wellFounded n as))

·ₘ-monoˡ-<ₗ : ∀ (k : Mon n) {m m′} → m <ₗ m′ → m ·ₘ k <ₗ m′ ·ₘ k
·ₘ-monoˡ-<ₗ (c ∷ k) (here a<b) = here (ℕ.+-monoˡ-< c a<b)
·ₘ-monoˡ-<ₗ (c ∷ k) (there e p) = there (cong (_+ c) e) (·ₘ-monoˡ-<ₗ k p)

1ₘ-least : ∀ (m : Mon n) → m ≢ 1ₘ → 1ₘ <ₗ m
1ₘ-least []          m≢1 = contradiction refl m≢1
1ₘ-least (zero ∷ m)  m≢1 = there refl (1ₘ-least m (λ eq → m≢1 (cong (0 ∷_) eq)))
1ₘ-least (suc a ∷ m) _   = here (ℕ.s≤s ℕ.z≤n)

lex : ∀ n → MonomialOrder n
lex n = record
  { _<_                = _<ₗ_
  ; isStrictTotalOrder = <ₗ-isStrictTotalOrder
  ; wellFounded        = <ₗ-wellFounded n
  ; ·-monoˡ            = ·ₘ-monoˡ-<ₗ
  ; 1-least            = 1ₘ-least
  }
