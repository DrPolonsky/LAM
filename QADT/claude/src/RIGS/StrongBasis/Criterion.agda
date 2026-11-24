{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- Theorem C (SPEC 9.2, brief 4.3)
--
--   theoremC′ : AllNonZero G → SCondition G → GCondition G → IsStrongBasis G
--
-- Let f = Σ steps be non-zero, δ the largest height of a step, and T the
-- steps of height δ.  By induction on δ (well-founded) and then on |T|:
--
--   T = []           all steps lie below δ: pass to the largest height left;
--   T = [e]          the leading term of f is that of e, which a leading
--                    term of G strongly divides;
--   T = e₁ ∷ e₂ ∷ T′ with the same generator, merge e₁ and e₂;
--                    with generators gᵢ ≠ gⱼ, rewrite
--                      e₁ + e₂ = λ·σ·gpoly(gᵢ,gⱼ) + κ·σ·spoly(gᵢ,gⱼ)      (σ = δ/τ)
--                    and replace gpoly and spoly by their representations
--                    (GCondition, SCondition): at most one step of height δ
--                    comes back, the rest lie below δ.
--
-- The derivation of GCondition from SCondition and GClosedness, which
-- turns theoremC′ into the brief's Theorem C, is in
-- RIGS.StrongBasis.GPoly.
------------------------------------------------------------------------

open import RIGS.Monomial.Order using (MonomialOrder)

module RIGS.StrongBasis.Criterion (ord : ∀ {n} → MonomialOrder n) where

open import Algebra.Bundles using (CommutativeMonoid)
import Algebra.Properties.CommutativeSemigroup as CSProps
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties as Fin using ()
open import Data.Integer.Base as ℤ using (ℤ; 0ℤ; 1ℤ; _+_; _*_; _-_; -_)
import Data.Integer.Properties as ℤ
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.List.Base as List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as All
open import Data.Nat.Base as ℕ using (ℕ; z≤n; s≤s)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (Σ; Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; lookup)
open import Induction.WellFounded using (Acc; acc)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (contradiction)

open import RIGS.Coefficient.Integer
open import RIGS.Monomial
open import RIGS.Polynomial.Base ℤ-coefficients ord
open import RIGS.Polynomial.Properties ℤ-coefficients ord
open import RIGS.Ideal ℤ-coefficients ord using (_∈⟨_⟩; certificate)
open import RIGS.StrongBasis.Base ord
open import RIGS.StrongBasis.Steps ord

private
  module O {n} = MonomialOrder (ord {n})
  variable
    n s : ℕ

------------------------------------------------------------------------
-- Rearranging sums

private
  module _ {n : ℕ} where
    open CSProps (CommutativeMonoid.commutativeSemigroup (+ₚ-commutativeMonoid n))
      public using (interchange)

------------------------------------------------------------------------
-- Two steps at the same height with distinct generators

module PairIdentity (G : Vec (Poly n) s) (i j : Fin s) where

  open +-*-Solver using (solve; _:+_; _:*_; _:-_; :-_; _:=_)

  gi = lookup G i
  gj = lookup G j
  A  = lc gi
  B  = lc gj
  μ  = lm gi
  ν  = lm gj
  τ  = lcmₚ gi gj
  d  = gcdₚ gi gj
  u  = bezout-u A B
  v  = bezout-v A B
  A′ = exquo d A
  B′ = exquo d B

  module Identity (c₁ c₂ : ℤ) (α₁ α₂ δ : Mon n) (h₁ : α₁ ·ₘ μ ≡ δ) (h₂ : α₂ ·ₘ ν ≡ δ) (d≢0 : d ≢ 0ℤ) where

    σ = δ /ₘ τ
    λ′ = c₁ * A′ + c₂ * B′
    κ  = c₁ * v - c₂ * u

    μ∣δ : μ ∣ₘ δ
    μ∣δ = subst (μ ∣ₘ_) (trans (·ₘ-comm μ α₁) h₁) (∣ₘ-·ₘ μ α₁)

    ν∣δ : ν ∣ₘ δ
    ν∣δ = subst (ν ∣ₘ_) (trans (·ₘ-comm ν α₂) h₂) (∣ₘ-·ₘ ν α₂)

    τ∣δ : τ ∣ₘ δ
    τ∣δ = lcm-least μ∣δ ν∣δ

    σ·τ : σ ·ₘ τ ≡ δ
    σ·τ = trans (·ₘ-comm σ τ) (/ₘ-correct τ∣δ)

    private
      quotient-of : ∀ {α κ′ : Mon n} → α ·ₘ κ′ ≡ δ → δ /ₘ κ′ ≡ α
      quotient-of {α} {κ′} eq = trans (cong (_/ₘ κ′) (sym (trans (·ₘ-comm κ′ α) eq))) (·ₘ-/ₘ κ′ α)

    mon₁ : σ ·ₘ (τ /ₘ μ) ≡ α₁
    mon₁ = trans (/ₘ-·ₘ-/ₘ (lcm-∣ˡ μ ν) τ∣δ) (quotient-of h₁)

    mon₂ : σ ·ₘ (τ /ₘ ν) ≡ α₂
    mon₂ = trans (/ₘ-·ₘ-/ₘ (lcm-∣ʳ μ ν) τ∣δ) (quotient-of h₂)

    unit : u * A′ + v * B′ ≡ 1ℤ
    unit = bezout-unit A B d≢0

    coeff₁ : λ′ * u + κ * B′ ≡ c₁
    coeff₁ = begin
      λ′ * u + κ * B′              ≡⟨ solve 6 (λ c₁ c₂ A′ B′ u v →
                                        (c₁ :* A′ :+ c₂ :* B′) :* u :+ (c₁ :* v :- c₂ :* u) :* B′
                                        := c₁ :* (u :* A′ :+ v :* B′)) refl c₁ c₂ A′ B′ u v ⟩
      c₁ * (u * A′ + v * B′)       ≡⟨ cong (c₁ *_) unit ⟩
      c₁ * 1ℤ                      ≡⟨ ℤ.*-identityʳ c₁ ⟩
      c₁                           ∎
      where open ≡-Reasoning

    coeff₂ : λ′ * v + κ * (- A′) ≡ c₂
    coeff₂ = begin
      λ′ * v + κ * (- A′)          ≡⟨ solve 6 (λ c₁ c₂ A′ B′ u v →
                                        (c₁ :* A′ :+ c₂ :* B′) :* v :+ (c₁ :* v :- c₂ :* u) :* (:- A′)
                                        := c₂ :* (u :* A′ :+ v :* B′)) refl c₁ c₂ A′ B′ u v ⟩
      c₂ * (u * A′ + v * B′)       ≡⟨ cong (c₂ *_) unit ⟩
      c₂ * 1ℤ                      ≡⟨ ℤ.*-identityʳ c₂ ⟩
      c₂                           ∎
      where open ≡-Reasoning

    pair-identity : (c₁ x^ α₁) ·ₚ gi +ₚ (c₂ x^ α₂) ·ₚ gj
                  ≡ (λ′ x^ σ) ·ₚ gpoly gi gj +ₚ (κ x^ σ) ·ₚ spoly gi gj
    pair-identity = sym (begin
      (λ′ x^ σ) ·ₚ gpoly gi gj +ₚ (κ x^ σ) ·ₚ spoly gi gj
        ≡⟨ cong₂ (λ x y → (λ′ x^ σ) ·ₚ x +ₚ (κ x^ σ) ·ₚ y) (gpoly-steps G i j) (spoly-steps G i j) ⟩
      (λ′ x^ σ) ·ₚ sumSteps G (gpSteps G i j) +ₚ (κ x^ σ) ·ₚ sumSteps G (spSteps G i j)
        ≡⟨ cong₂ _+ₚ_ (sumSteps-scale G (λ′ x^ σ) (gpSteps G i j)) (sumSteps-scale G (κ x^ σ) (spSteps G i j)) ⟩
      (X₁ +ₚ (Y₁ +ₚ 0ₚ)) +ₚ (X₂ +ₚ (Y₂ +ₚ 0ₚ))
        ≡⟨ cong₂ (λ x y → (X₁ +ₚ x) +ₚ (X₂ +ₚ y)) (+ₚ-identityʳ Y₁) (+ₚ-identityʳ Y₂) ⟩
      (X₁ +ₚ Y₁) +ₚ (X₂ +ₚ Y₂)
        ≡⟨ interchange X₁ Y₁ X₂ Y₂ ⟩
      (X₁ +ₚ X₂) +ₚ (Y₁ +ₚ Y₂)
        ≡⟨ cong₂ _+ₚ_ (·ₚ-distribʳ (λ′ * u) (κ * B′) (σ ·ₘ (τ /ₘ μ)) gi)
                      (·ₚ-distribʳ (λ′ * v) (κ * (- A′)) (σ ·ₘ (τ /ₘ ν)) gj) ⟩
      ((λ′ * u + κ * B′) x^ (σ ·ₘ (τ /ₘ μ))) ·ₚ gi +ₚ ((λ′ * v + κ * (- A′)) x^ (σ ·ₘ (τ /ₘ ν))) ·ₚ gj
        ≡⟨ cong₂ (λ x y → x ·ₚ gi +ₚ y ·ₚ gj) (cong₂ _x^_ coeff₁ mon₁) (cong₂ _x^_ coeff₂ mon₂) ⟩
      (c₁ x^ α₁) ·ₚ gi +ₚ (c₂ x^ α₂) ·ₚ gj ∎)
      where
      open ≡-Reasoning
      X₁ = ((λ′ * u) x^ (σ ·ₘ (τ /ₘ μ))) ·ₚ gi
      Y₁ = ((λ′ * v) x^ (σ ·ₘ (τ /ₘ ν))) ·ₚ gj
      X₂ = ((κ * B′) x^ (σ ·ₘ (τ /ₘ μ))) ·ₚ gi
      Y₂ = ((κ * (- A′)) x^ (σ ·ₘ (τ /ₘ ν))) ·ₚ gj

------------------------------------------------------------------------
-- The induction

*ₜ-eta : ∀ (u t : Term n) → u *ₜ t ≡ (coeffOf u * coeffOf t) x^ (monOf u ·ₘ monOf t)
*ₜ-eta (c x^ β) (d x^ α) = refl

module Core (G : Vec (Poly n) s) (nzG : AllNonZero G)
            (sc : SCondition G) (gc : GCondition G) where

  Result : Poly n → Set
  Result P = Σ[ k ∈ Fin s ] lt (lookup G k) ∣ₜ lt P

  Goal : Poly n → Set
  Goal P = NonZero P → Result P

  private
    ⟪_⟫ = sumSteps G

    ≤-<-trans : ∀ {a b c : Mon n} → a ≤ b → b < c → a < c
    ≤-<-trans (inj₁ a<b)  b<c = O.<-trans a<b b<c
    ≤-<-trans (inj₂ refl) b<c = b<c

    -- a step of height δ alone above a sum below δ
    single : ∀ {δ} e → hd G e ≡ δ → NZ e → ∀ low → All (λ x → hd G x < δ) low
           → ∀ P → P ≡ ⟪ e ∷ [] ⟫ +ₚ ⟪ low ⟫ → Σ[ k ∈ Fin s ] lt (lookup G k) ∣ₜ lt P
    single (c x^ α , k) e≡δ c≢0 low lowδ P eq =
      k , subst (lt (lookup G k) ∣ₜ_) (sym ltP) (lt-g∣ c α (lookup G k) (nzG k))
      where
      g = lookup G k
      below : Canon ⟨ α ·ₘ lm g ⟩ (terms ⟪ low ⟫)
      below = subst (λ δ → Canon ⟨ δ ⟩ (terms ⟪ low ⟫)) (sym e≡δ) (sum-below G low lowδ)
      ltP : lt P ≡ (c * lc g) x^ (α ·ₘ lm g)
      ltP = trans (cong lt (trans eq (cong (_+ₚ ⟪ low ⟫) (+ₚ-identityʳ ((c x^ α) ·ₚ g)))))
                  (lt-top c α g ⟪ low ⟫ c≢0 (nzG k) below)

    -- rearrangements
    R1 : ∀ (F S S′ T L : Poly n) → (((F +ₚ S) +ₚ S′) +ₚ T) +ₚ L ≡ (F +ₚ T) +ₚ (S +ₚ (S′ +ₚ L))
    R1 F S S′ T L = begin
      (((F +ₚ S) +ₚ S′) +ₚ T) +ₚ L   ≡⟨ cong (λ x → (x +ₚ T) +ₚ L) (+ₚ-assoc F S S′) ⟩
      ((F +ₚ (S +ₚ S′)) +ₚ T) +ₚ L   ≡⟨ cong (_+ₚ L) (+ₚ-assoc F (S +ₚ S′) T) ⟩
      (F +ₚ ((S +ₚ S′) +ₚ T)) +ₚ L   ≡⟨ cong (λ x → (F +ₚ x) +ₚ L) (+ₚ-comm (S +ₚ S′) T) ⟩
      (F +ₚ (T +ₚ (S +ₚ S′))) +ₚ L   ≡⟨ cong (_+ₚ L) (sym (+ₚ-assoc F T (S +ₚ S′))) ⟩
      ((F +ₚ T) +ₚ (S +ₚ S′)) +ₚ L   ≡⟨ +ₚ-assoc (F +ₚ T) (S +ₚ S′) L ⟩
      (F +ₚ T) +ₚ ((S +ₚ S′) +ₚ L)   ≡⟨ cong ((F +ₚ T) +ₚ_) (+ₚ-assoc S S′ L) ⟩
      (F +ₚ T) +ₚ (S +ₚ (S′ +ₚ L))   ∎
      where open ≡-Reasoning

    R2 : ∀ (F S S′ T L : Poly n) → (((F +ₚ S) +ₚ S′) +ₚ T) +ₚ L ≡ T +ₚ (F +ₚ (S +ₚ (S′ +ₚ L)))
    R2 F S S′ T L = trans (R1 F S S′ T L)
                          (trans (cong (_+ₚ (S +ₚ (S′ +ₚ L))) (+ₚ-comm F T)) (+ₚ-assoc T F (S +ₚ (S′ +ₚ L))))

    R3 : ∀ (F S S′ T L : Poly n) → F ≡ 0ₚ → (((F +ₚ S) +ₚ S′) +ₚ T) +ₚ L ≡ T +ₚ (S +ₚ (S′ +ₚ L))
    R3 F S S′ T L F≡0 = trans (R2 F S S′ T L) (cong (λ x → T +ₚ (x +ₚ (S +ₚ (S′ +ₚ L)))) F≡0)

  main : ∀ δ → Acc _<_ δ → ∀ c (top low : Steps n s) → length top ℕ.≤ c
       → All (λ x → hd G x ≡ δ) top → All (λ x → hd G x < δ) low
       → All NZ top → All NZ low
       → ∀ P → P ≡ ⟪ top ⟫ +ₚ ⟪ low ⟫ → Goal P

  -- nothing at all: P = 0
  main δ _ c [] [] _ _ _ _ _ P eq nzP = contradiction (cong terms eq) nzP

  -- nothing at height δ: go down to the largest height left
  main δ (acc rec) c [] (x ∷ r) _ [] (x<δ ∷ r<δ) _ nzl P eq nzP =
    main δ′ (rec (maxhd-< G x r x<δ r<δ)) (length (Split.top sp)) (Split.top sp) (Split.low sp)
         ℕ.≤-refl (Split.top-δ sp) (Split.low-δ sp) (proj₁ nz) (proj₂ nz) P
         (trans eq (Split.equation sp)) nzP
    where
    δ′ = maxhd G x r
    ub = maxhd-ub G x r
    sp = split G δ′ (x ∷ r) (proj₁ ub ∷ proj₂ ub)
    nz = Split.sub sp nzl

  -- one step at height δ
  main δ _ c (e ∷ []) low _ (e≡δ ∷ []) lowδ (nze ∷ []) _ P eq _ = single e e≡δ nze low lowδ P eq

  -- two or more steps at height δ
  main δ a (ℕ.suc c₁′) ((c₁ x^ α₁ , i) ∷ (c₂ x^ α₂ , j) ∷ top′) low (s≤s len₁)
       (h₁ ∷ h₂ ∷ topδ) lowδ (nz₁ ∷ nz₂ ∷ nzt) nzl P eq nzP with i Fin.≟ j
  ... | yes refl = merge (·ₘ-cancelˡ (lm (lookup G i)) α₁ α₂
                           (trans (·ₘ-comm _ α₁) (trans h₁ (trans (sym h₂) (·ₘ-comm α₂ _)))))
    where
    g  = lookup G i
    Z₁ = (c₁ x^ α₁) ·ₚ g
    Z₂ = (c₂ x^ α₂) ·ₚ g
    T′ = ⟪ top′ ⟫
    L  = ⟪ low ⟫

    regroup : P ≡ ((Z₁ +ₚ Z₂) +ₚ T′) +ₚ L
    regroup = trans eq (cong (_+ₚ L) (sym (+ₚ-assoc Z₁ Z₂ T′)))

    merge : α₁ ≡ α₂ → Result P
    merge refl with c₁ + c₂ ≟ᶜ 0ℤ
    ... | yes s≡0 =
      main δ a c₁′ top′ low (ℕ.<⇒≤ len₁) topδ lowδ nzt nzl P
           (trans regroup (cong (λ x → (x +ₚ T′) +ₚ L)
                                (trans (·ₚ-distribʳ c₁ c₂ α₁ g)
                                       (trans (cong (λ x → (x x^ α₁) ·ₚ g) s≡0) (·ₚ-zeroˡ α₁ g)))))
           nzP
    ... | no  s≢0 =
      main δ a c₁′ (((c₁ + c₂) x^ α₁ , i) ∷ top′) low len₁ (h₁ ∷ topδ) lowδ (s≢0 ∷ nzt) nzl P
           (trans regroup (cong (λ x → (x +ₚ T′) +ₚ L) (·ₚ-distribʳ c₁ c₂ α₁ g)))
           nzP

  ... | no i≢j = place (coeffOf t₀ ≟ᶜ 0ℤ) (GRep.top gr)
    where
    gi = lookup G i
    gj = lookup G j

    d≢0 : gcdₚ gi gj ≢ 0ℤ
    d≢0 = gcd≢0 (lc gj) (lc≢0 gi (nzG i))

    module I = PairIdentity.Identity G i j c₁ c₂ α₁ α₂ δ h₁ h₂ d≢0

    gr = gc i j i≢j
    sr = sc i j i≢j
    k  = GRep.k gr
    t′ = GRep.t gr
    gk = lookup G k

    -- the step that may stay at height δ
    t₀ : Term n
    t₀ = (I.λ′ * coeffOf t′) x^ (I.σ ·ₘ monOf t′)

    sg = clean (scaleSteps G (I.λ′ x^ I.σ) (GRep.steps gr))
    ss = clean (scaleSteps G (I.κ x^ I.σ) (Rep.steps sr))

    Z₁ = (c₁ x^ α₁) ·ₚ gi
    Z₂ = (c₂ x^ α₂) ·ₚ gj
    T′ = ⟪ top′ ⟫
    L  = ⟪ low ⟫
    F₀ = t₀ ·ₚ gk
    Sg = ⟪ sg ⟫
    Ss = ⟪ ss ⟫

    replaced : Z₁ +ₚ Z₂ ≡ (F₀ +ₚ Sg) +ₚ Ss
    replaced = begin
      Z₁ +ₚ Z₂
        ≡⟨ I.pair-identity ⟩
      (I.λ′ x^ I.σ) ·ₚ gpoly gi gj +ₚ (I.κ x^ I.σ) ·ₚ spoly gi gj
        ≡⟨ cong₂ (λ x y → (I.λ′ x^ I.σ) ·ₚ x +ₚ (I.κ x^ I.σ) ·ₚ y) (GRep.equation gr) (Rep.equation sr) ⟩
      (I.λ′ x^ I.σ) ·ₚ (t′ ·ₚ gk +ₚ ⟪ GRep.steps gr ⟫) +ₚ (I.κ x^ I.σ) ·ₚ ⟪ Rep.steps sr ⟫
        ≡⟨ cong (_+ₚ (I.κ x^ I.σ) ·ₚ ⟪ Rep.steps sr ⟫) (·ₚ-+ (I.λ′ x^ I.σ) (t′ ·ₚ gk) ⟪ GRep.steps gr ⟫) ⟩
      ((I.λ′ x^ I.σ) ·ₚ (t′ ·ₚ gk) +ₚ (I.λ′ x^ I.σ) ·ₚ ⟪ GRep.steps gr ⟫) +ₚ (I.κ x^ I.σ) ·ₚ ⟪ Rep.steps sr ⟫
        ≡⟨ cong₂ (λ x y → (x +ₚ y) +ₚ (I.κ x^ I.σ) ·ₚ ⟪ Rep.steps sr ⟫)
                 (trans (sym (·ₚ-assoc (I.λ′ x^ I.σ) t′ gk)) (cong (_·ₚ gk) (*ₜ-eta (I.λ′ x^ I.σ) t′)))
                 (trans (sumSteps-scale G (I.λ′ x^ I.σ) (GRep.steps gr))
                        (sym (clean-sum G (scaleSteps G (I.λ′ x^ I.σ) (GRep.steps gr))))) ⟩
      (F₀ +ₚ Sg) +ₚ (I.κ x^ I.σ) ·ₚ ⟪ Rep.steps sr ⟫
        ≡⟨ cong ((F₀ +ₚ Sg) +ₚ_) (trans (sumSteps-scale G (I.κ x^ I.σ) (Rep.steps sr))
                                       (sym (clean-sum G (scaleSteps G (I.κ x^ I.σ) (Rep.steps sr))))) ⟩
      (F₀ +ₚ Sg) +ₚ Ss ∎
      where open ≡-Reasoning

    P≡ : P ≡ (((F₀ +ₚ Sg) +ₚ Ss) +ₚ T′) +ₚ L
    P≡ = trans eq (cong (_+ₚ L) (trans (sym (+ₚ-assoc Z₁ Z₂ T′)) (cong (_+ₚ T′) replaced)))

    -- heights of scaled steps: σ · (something below τ) is below δ
    scaled-below : ∀ u r → All (λ x → hd G x < lcmₚ gi gj) r
                 → All (λ x → hd G x < δ) (clean (scaleSteps G (u x^ I.σ) r))
    scaled-below u r below = clean-All (scaleSteps G (u x^ I.σ) r) (go r below)
      where
      go : ∀ r → All (λ x → hd G x < lcmₚ gi gj) r → All (λ x → hd G x < δ) (scaleSteps G (u x^ I.σ) r)
      go []      []       = []
      go (x ∷ r) (h ∷ hs) =
        subst (_< δ) (sym (hd-scale G (u x^ I.σ) x))
              (subst (I.σ ·ₘ hd G x <_) I.σ·τ (O.·-monoʳ I.σ h)) ∷ go r hs

    lowδ′ : All (λ x → hd G x < δ) (sg ++ (ss ++ low))
    lowδ′ = All.++⁺ (scaled-below I.λ′ (GRep.steps gr) (GRep.below gr))
                    (All.++⁺ (scaled-below I.κ (Rep.steps sr) (Rep.below sr)) lowδ)

    nzl′ : All NZ (sg ++ (ss ++ low))
    nzl′ = All.++⁺ (clean-NZ (scaleSteps G (I.λ′ x^ I.σ) (GRep.steps gr)))
                   (All.++⁺ (clean-NZ (scaleSteps G (I.κ x^ I.σ) (Rep.steps sr))) nzl)

    low′ ≡low′ : _
    low′ = sg ++ (ss ++ low)
    ≡low′ = trans (sumSteps-++ G sg (ss ++ low)) (cong (Sg +ₚ_) (sumSteps-++ G ss low))

    hd-t₀ : hd G (t₀ , k) ≡ I.σ ·ₘ hd G (t′ , k)
    hd-t₀ = ·ₘ-assoc I.σ (monOf t′) (lm gk)

    place : Dec (coeffOf t₀ ≡ 0ℤ) → hd G (t′ , k) ≤ lcmₚ gi gj → Result P
    -- the step vanishes
    place (yes c≡0) _ =
      main δ a c₁′ top′ low′ (ℕ.<⇒≤ len₁) topδ lowδ′ nzt nzl′ P
           (trans P≡ (trans (R3 F₀ Sg Ss T′ L F₀≡0) (cong (T′ +ₚ_) (sym ≡low′)))) nzP
      where
      F₀≡0 : F₀ ≡ 0ₚ
      F₀≡0 = trans (cong (λ x → (x x^ (I.σ ·ₘ monOf t′)) ·ₚ gk) c≡0) (·ₚ-zeroˡ (I.σ ·ₘ monOf t′) gk)
    -- the step stays at height δ
    place (no c≢0) (inj₂ ht≡τ) =
      main δ a c₁′ ((t₀ , k) ∷ top′) low′ len₁
           (trans hd-t₀ (trans (cong (I.σ ·ₘ_) ht≡τ) I.σ·τ) ∷ topδ) lowδ′ (c≢0 ∷ nzt) nzl′ P
           (trans P≡ (trans (R1 F₀ Sg Ss T′ L) (cong ((F₀ +ₚ T′) +ₚ_) (sym ≡low′)))) nzP
    -- the step drops below δ
    place (no c≢0) (inj₁ ht<τ) =
      main δ a c₁′ top′ ((t₀ , k) ∷ low′) (ℕ.<⇒≤ len₁) topδ
           (subst (_< δ) (sym hd-t₀) (subst (I.σ ·ₘ hd G (t′ , k) <_) I.σ·τ (O.·-monoʳ I.σ ht<τ)) ∷ lowδ′)
           nzt (c≢0 ∷ nzl′) P
           (trans P≡ (trans (R2 F₀ Sg Ss T′ L) (cong (λ x → T′ +ₚ (F₀ +ₚ x)) (sym ≡low′)))) nzP

  -- from an arbitrary list of non-zero steps
  from-steps : ∀ r → All NZ r → ∀ P → P ≡ ⟪ r ⟫ → Goal P
  from-steps []      _   P eq nzP = contradiction (cong terms eq) nzP
  from-steps (x ∷ r) nzr P eq nzP =
    main δ₀ (O.wellFounded δ₀) (length (Split.top sp)) (Split.top sp) (Split.low sp) ℕ.≤-refl
         (Split.top-δ sp) (Split.low-δ sp) (proj₁ nz) (proj₂ nz) P (trans eq (Split.equation sp)) nzP
    where
    δ₀ = maxhd G x r
    ub = maxhd-ub G x r
    sp = split G δ₀ (x ∷ r) (proj₁ ub ∷ proj₂ ub)
    nz = Split.sub sp nzr

theoremC′ : (G : Vec (Poly n) s) → AllNonZero G → SCondition G → GCondition G → IsStrongBasis G
theoremC′ G nzG sc gc f (certificate cs eq) =
  Core.from-steps G nzG sc gc (clean (expand cs)) (clean-NZ (expand cs)) f
    (trans eq (trans (expand-comb cs G) (sym (clean-sum G (expand cs)))))
