{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- Composing representations (SPEC 8, `lift`), and the closure of ⟨E⟩
-- (SPEC 7)
--
-- If every element of G is a sum of steps over E, a sum of steps over G
-- is one over E: substitute and rescale.  Hence ⟨G⟩ ⊆ ⟨E⟩ when every
-- element of G has cofactors over E (∈-trans).
--
-- ⟨E⟩ contains 0 and the generators, and is closed under +, negation
-- and term multiples (∈-0, ∈-gen, ∈-+, ∈--, ∈-·).
--
-- Only the step-list algebra is used: no associativity of
-- multiplication is needed.
------------------------------------------------------------------------

open import RIGS.Monomial.Order using (MonomialOrder)

module RIGS.StrongBasis.Lift (ord : ∀ {n} → MonomialOrder n) where

open import Data.Fin.Base using (Fin)
open import Data.List.Base using ([]; _∷_; _++_)
open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (1ℤ)
open import Data.Product.Base using (Σ-syntax; _,_)
open import Data.Vec.Base using (Vec; lookup)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)

open import RIGS.Coefficient.Integer using (ℤ-coefficients)
open import RIGS.Monomial using (1ₘ)
open import RIGS.Polynomial.Base ℤ-coefficients ord
open import RIGS.Polynomial.Properties ℤ-coefficients ord using (+ₚ-identityʳ; ·ₚ-identity)
open import RIGS.Ideal ℤ-coefficients ord using (_∈⟨_⟩; certificate; comb)
open import RIGS.StrongBasis.Base ord
open import RIGS.StrongBasis.Check ord using (cofs; comb-cofs; negSteps; sumSteps-neg)

private
  variable
    n k s : ℕ

module _ (E : Vec (Poly n) k) where

  -- substitute representations R i of the elements of G
  liftSteps : (Fin s → Steps n k) → Steps n s → Steps n k
  liftSteps R []            = []
  liftSteps R ((t , i) ∷ st) = scaleSteps E t (R i) ++ liftSteps R st

  lift-sum : (G : Vec (Poly n) s) (R : Fin s → Steps n k)
           → (∀ i → lookup G i ≡ sumSteps E (R i))
           → ∀ st → sumSteps G st ≡ sumSteps E (liftSteps R st)
  lift-sum G R hR []            = refl
  lift-sum G R hR ((t , i) ∷ st) = begin
    t ·ₚ lookup G i +ₚ sumSteps G st                         ≡⟨ cong₂ (λ x y → t ·ₚ x +ₚ y) (hR i) (lift-sum G R hR st) ⟩
    t ·ₚ sumSteps E (R i) +ₚ sumSteps E (liftSteps R st)     ≡⟨ cong (_+ₚ sumSteps E (liftSteps R st)) (sumSteps-scale E t (R i)) ⟩
    sumSteps E (scaleSteps E t (R i)) +ₚ sumSteps E (liftSteps R st)
      ≡⟨ sym (sumSteps-++ E (scaleSteps E t (R i)) (liftSteps R st)) ⟩
    sumSteps E (scaleSteps E t (R i) ++ liftSteps R st)      ∎
    where open ≡-Reasoning

  -- ⟨G⟩ ⊆ ⟨E⟩ when every element of G has cofactors over E
  ∈-trans : (G : Vec (Poly n) s) (cs : Vec (Vec (Poly n) k) s)
          → (∀ i → lookup G i ≡ comb (lookup cs i) E)
          → ∀ {p} → p ∈⟨ G ⟩ → p ∈⟨ E ⟩
  ∈-trans G cs hG {p} (certificate ds eq) =
    certificate (cofs (liftSteps R (expand ds))) (begin
      p                                          ≡⟨ eq ⟩
      comb ds G                                  ≡⟨ expand-comb ds G ⟩
      sumSteps G (expand ds)                     ≡⟨ lift-sum G R hR (expand ds) ⟩
      sumSteps E (liftSteps R (expand ds))       ≡⟨ sym (comb-cofs E (liftSteps R (expand ds))) ⟩
      comb (cofs (liftSteps R (expand ds))) E  ∎)
    where
    open ≡-Reasoning
    R  = λ i → expand (lookup cs i)
    hR = λ i → trans (hG i) (expand-comb (lookup cs i) E)

  ----------------------------------------------------------------------
  -- Closure of ⟨E⟩, through representations as steps

  fromSteps : ∀ {p} (r : Steps n k) → p ≡ sumSteps E r → p ∈⟨ E ⟩
  fromSteps r eq = certificate (cofs r) (trans eq (sym (comb-cofs E r)))

  toSteps : ∀ {p} → p ∈⟨ E ⟩ → Σ[ r ∈ Steps n k ] p ≡ sumSteps E r
  toSteps (certificate cs eq) = expand cs , trans eq (expand-comb cs E)

  ∈-0 : 0ₚ ∈⟨ E ⟩
  ∈-0 = fromSteps [] refl

  ∈-gen : ∀ i → lookup E i ∈⟨ E ⟩
  ∈-gen i = fromSteps ((1ℤ x^ 1ₘ , i) ∷ [])
    (sym (trans (+ₚ-identityʳ ((1ℤ x^ 1ₘ) ·ₚ lookup E i)) (·ₚ-identity (lookup E i))))

  ∈-+ : ∀ {p q} → p ∈⟨ E ⟩ → q ∈⟨ E ⟩ → p +ₚ q ∈⟨ E ⟩
  ∈-+ mp mq with toSteps mp | toSteps mq
  ... | r , ep | r′ , eq = fromSteps (r ++ r′) (trans (cong₂ _+ₚ_ ep eq) (sym (sumSteps-++ E r r′)))

  ∈-- : ∀ {p} → p ∈⟨ E ⟩ → -ₚ p ∈⟨ E ⟩
  ∈-- mp with toSteps mp
  ... | r , ep = fromSteps (negSteps E r) (trans (cong -ₚ_ ep) (sym (sumSteps-neg E r)))

  ∈-· : ∀ (t : Term n) {p} → p ∈⟨ E ⟩ → t ·ₚ p ∈⟨ E ⟩
  ∈-· t mp with toSteps mp
  ... | r , ep = fromSteps (scaleSteps E t r) (trans (cong (t ·ₚ_) ep) (sumSteps-scale E t r))
