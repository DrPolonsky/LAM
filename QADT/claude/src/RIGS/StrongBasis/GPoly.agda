{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- From (S) and (Gc) to G-representations, and Theorem C (brief 4.3)
--
--   gcondition : AllNonZero G → SCondition G → GClosed G → GCondition G
--   theoremC   : AllNonZero G → SCondition G → GClosed G → IsStrongBasis G
--
-- For gᵢ ≠ gⱼ with leading terms A x^μ, B x^ν, τ = lcm(μ, ν),
-- d = gcd(A, B) = uA + vB, (Gc) gives g_k with leading term e x^ℓ,
-- e ∣ d and ℓ ∣ τ.  Then
--
--   gpoly(gᵢ,gⱼ) = (d/e) x^(τ/ℓ) · g_k + u · [x] + v · [y],
--   [x] = x^(τ/μ) gᵢ − (A/e) x^(τ/ℓ) g_k,   [y] likewise for gⱼ,
--
-- and each bracket lies below τ: it is 0 if gᵢ is g_k, and otherwise
-- w x^(τ/τ′) · spoly(gᵢ, g_k) with w = gcd(A, e)/e = ±1 and
-- τ′ = lcm(μ, ℓ), so (S) applies.
------------------------------------------------------------------------

open import RIGS.Monomial.Order using (MonomialOrder)

module RIGS.StrongBasis.GPoly (ord : ∀ {n} → MonomialOrder n) where

open import Algebra.Bundles using (CommutativeMonoid)
import Algebra.Properties.CommutativeSemigroup as CSProps
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as Fin
open import Data.Integer.Base as ℤ using (ℤ; 0ℤ; 1ℤ; _+_; _*_; _-_; -_; ≢-nonZero)
import Data.Integer.Properties as ℤ
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.List.Base as List using ([]; _∷_; _++_)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as All
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₂)
open import Data.Vec.Base using (Vec; lookup)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Nullary.Negation.Core using (contradiction)

open import RIGS.Coefficient.Integer
open import RIGS.Monomial
open import RIGS.Polynomial.Base ℤ-coefficients ord
open import RIGS.Polynomial.Properties ℤ-coefficients ord
open import RIGS.StrongBasis.Base ord
open import RIGS.StrongBasis.Steps ord
open import RIGS.StrongBasis.Criterion ord using (theoremC′)

private
  module O {n} = MonomialOrder (ord {n})
  open +-*-Solver using (solve; _:+_; _:*_; :-_; _:=_; con)
  variable
    n s : ℕ

  module _ {n : ℕ} where
    open CSProps (CommutativeMonoid.commutativeSemigroup (+ₚ-commutativeMonoid n))
      public using (interchange)

------------------------------------------------------------------------
-- Integer facts

private
  term-eta : ∀ (t : Term n) → t ≡ coeffOf t x^ monOf t
  term-eta (c x^ m) = refl

  exquo-self : ∀ {e} → e ≢ 0ℤ → exquo e e ≡ 1ℤ
  exquo-self {e} e≢0 = ℤ.*-cancelʳ-≡ _ 1ℤ e {{≢-nonZero e≢0}}
    (trans (exquo-correct ∣-refl) (sym (ℤ.*-identityˡ e)))

  -- with e ≠ 0, e ∣ a and e ∣ b:  (u a + v b) / e = u (a/e) + v (b/e)
  exquo-lin : ∀ {e a b} u v → e ≢ 0ℤ → e ∣ a → e ∣ b
            → exquo e (u * a + v * b) ≡ u * exquo e a + v * exquo e b
  exquo-lin {e} {a} {b} u v e≢0 e∣a e∣b = ℤ.*-cancelʳ-≡ _ _ e {{≢-nonZero e≢0}} (begin
    exquo e (u * a + v * b) * e        ≡⟨ exquo-correct (∣m∣n⇒∣m+n (∣n⇒∣m*n u e∣a) (∣n⇒∣m*n v e∣b)) ⟩
    u * a + v * b                      ≡⟨ cong₂ (λ x y → u * x + v * y) (sym (exquo-correct e∣a)) (sym (exquo-correct e∣b)) ⟩
    u * (exquo e a * e) + v * (exquo e b * e)
      ≡⟨ solve 5 (λ u v a′ b′ e → u :* (a′ :* e) :+ v :* (b′ :* e) := (u :* a′ :+ v :* b′) :* e) refl
               u v (exquo e a) (exquo e b) e ⟩
    (u * exquo e a + v * exquo e b) * e ∎)
    where open ≡-Reasoning

  -- with d′ = gcd(a, e), e ≠ 0, e ∣ a:  w = d′/e satisfies
  -- w · (e/d′) = 1 and w · (a/d′) = a/e
  module Unit {a e : ℤ} (a≢0 : a ≢ 0ℤ) (e≢0 : e ≢ 0ℤ) (e∣a : e ∣ a) where
    d′ = gcd a e
    w  = exquo e d′

    d′≢0 : d′ ≢ 0ℤ
    d′≢0 = gcd≢0 e a≢0

    e∣d′ : e ∣ d′
    e∣d′ = gcd-greatest e∣a ∣-refl

    w·e : w * e ≡ d′
    w·e = exquo-correct e∣d′

    unit₁ : w * exquo d′ e ≡ 1ℤ
    unit₁ = ℤ.*-cancelʳ-≡ _ 1ℤ d′ {{≢-nonZero d′≢0}} (begin
      w * exquo d′ e * d′      ≡⟨ ℤ.*-assoc w _ d′ ⟩
      w * (exquo d′ e * d′)    ≡⟨ cong (w *_) (exquo-correct (gcd∣ʳ a e)) ⟩
      w * e                    ≡⟨ w·e ⟩
      d′                       ≡⟨ sym (ℤ.*-identityˡ d′) ⟩
      1ℤ * d′                  ∎)
      where open ≡-Reasoning

    unit₂ : w * exquo d′ a ≡ exquo e a
    unit₂ = ℤ.*-cancelʳ-≡ _ _ e {{≢-nonZero e≢0}} (begin
      w * exquo d′ a * e       ≡⟨ solve 3 (λ w x e → w :* x :* e := x :* (w :* e)) refl w (exquo d′ a) e ⟩
      exquo d′ a * (w * e)     ≡⟨ cong (exquo d′ a *_) w·e ⟩
      exquo d′ a * d′          ≡⟨ exquo-correct (gcd∣ˡ a e) ⟩
      a                        ≡⟨ sym (exquo-correct e∣a) ⟩
      exquo e a * e            ∎)
      where open ≡-Reasoning

------------------------------------------------------------------------
-- The brackets

module _ (G : Vec (Poly n) s) (nzG : AllNonZero G) (sc : SCondition G) where

  private
    ⟪_⟫ = sumSteps G

  -- [x] = x^(τ/μ) gₓ − (X/e) x^(τ/ℓ) g_k lies below τ, for e = lc g_k,
  -- ℓ = lm g_k, e ∣ X = lc gₓ, and lm gₓ, ℓ dividing τ
  bracket : ∀ (x k : Fin s) (τ : Mon n)
          → lc (lookup G k) ∣ lc (lookup G x) → lm (lookup G x) ∣ₘ τ → lm (lookup G k) ∣ₘ τ
          → Σ[ r ∈ Steps n s ]
              (1ℤ x^ (τ /ₘ lm (lookup G x))) ·ₚ lookup G x
                +ₚ ((- exquo (lc (lookup G k)) (lc (lookup G x))) x^ (τ /ₘ lm (lookup G k))) ·ₚ lookup G k
              ≡ ⟪ r ⟫
            × All (λ st → hd G st < τ) r
  bracket x k τ e∣X μ∣τ ℓ∣τ with x Fin.≟ k
  ... | yes refl = [] , vanish , []
    where
    g = lookup G x
    vanish : (1ℤ x^ (τ /ₘ lm g)) ·ₚ g +ₚ ((- exquo (lc g) (lc g)) x^ (τ /ₘ lm g)) ·ₚ g ≡ 0ₚ
    vanish = begin
      (1ℤ x^ (τ /ₘ lm g)) ·ₚ g +ₚ ((- exquo (lc g) (lc g)) x^ (τ /ₘ lm g)) ·ₚ g
        ≡⟨ ·ₚ-distribʳ 1ℤ (- exquo (lc g) (lc g)) (τ /ₘ lm g) g ⟩
      ((1ℤ + - exquo (lc g) (lc g)) x^ (τ /ₘ lm g)) ·ₚ g
        ≡⟨ cong (λ c → ((1ℤ + - c) x^ (τ /ₘ lm g)) ·ₚ g) (exquo-self (lc≢0 g (nzG x))) ⟩
      (0ℤ x^ (τ /ₘ lm g)) ·ₚ g
        ≡⟨ ·ₚ-zeroˡ (τ /ₘ lm g) g ⟩
      0ₚ ∎
      where open ≡-Reasoning
  ... | no x≢k = scaleSteps G (U.w x^ σ′) (Rep.steps sr) , equation , below
    where
    gx = lookup G x
    gk = lookup G k
    X  = lc gx
    e  = lc gk
    μ  = lm gx
    ℓ  = lm gk
    τ′ = lcmₚ gx gk
    σ′ = τ /ₘ τ′
    sr = sc x k x≢k
    module U = Unit {a = X} {e = e} (lc≢0 gx (nzG x)) (lc≢0 gk (nzG k)) e∣X

    τ′∣τ : τ′ ∣ₘ τ
    τ′∣τ = lcm-least μ∣τ ℓ∣τ

    mon-x : σ′ ·ₘ (τ′ /ₘ μ) ≡ τ /ₘ μ
    mon-x = /ₘ-·ₘ-/ₘ (lcm-∣ˡ μ ℓ) τ′∣τ

    mon-k : σ′ ·ₘ (τ′ /ₘ ℓ) ≡ τ /ₘ ℓ
    mon-k = /ₘ-·ₘ-/ₘ (lcm-∣ʳ μ ℓ) τ′∣τ

    equation : (1ℤ x^ (τ /ₘ μ)) ·ₚ gx +ₚ ((- exquo e X) x^ (τ /ₘ ℓ)) ·ₚ gk
             ≡ ⟪ scaleSteps G (U.w x^ σ′) (Rep.steps sr) ⟫
    equation = begin
      (1ℤ x^ (τ /ₘ μ)) ·ₚ gx +ₚ ((- exquo e X) x^ (τ /ₘ ℓ)) ·ₚ gk
        ≡⟨ sym (cong₂ (λ a b → (a x^ (τ /ₘ μ)) ·ₚ gx +ₚ (b x^ (τ /ₘ ℓ)) ·ₚ gk) U.unit₁ coeff-k) ⟩
      ((U.w * exquo U.d′ e) x^ (τ /ₘ μ)) ·ₚ gx +ₚ ((U.w * (- exquo U.d′ X)) x^ (τ /ₘ ℓ)) ·ₚ gk
        ≡⟨ sym (cong₂ (λ a b → ((U.w * exquo U.d′ e) x^ a) ·ₚ gx +ₚ ((U.w * (- exquo U.d′ X)) x^ b) ·ₚ gk) mon-x mon-k) ⟩
      ((U.w * exquo U.d′ e) x^ (σ′ ·ₘ (τ′ /ₘ μ))) ·ₚ gx +ₚ ((U.w * (- exquo U.d′ X)) x^ (σ′ ·ₘ (τ′ /ₘ ℓ))) ·ₚ gk
        ≡⟨ cong (((U.w * exquo U.d′ e) x^ (σ′ ·ₘ (τ′ /ₘ μ))) ·ₚ gx +ₚ_)
                (sym (+ₚ-identityʳ (((U.w * (- exquo U.d′ X)) x^ (σ′ ·ₘ (τ′ /ₘ ℓ))) ·ₚ gk))) ⟩
      ⟪ scaleSteps G (U.w x^ σ′) (spSteps G x k) ⟫
        ≡⟨ sym (sumSteps-scale G (U.w x^ σ′) (spSteps G x k)) ⟩
      (U.w x^ σ′) ·ₚ ⟪ spSteps G x k ⟫
        ≡⟨ cong ((U.w x^ σ′) ·ₚ_) (trans (sym (spoly-steps G x k)) (Rep.equation sr)) ⟩
      (U.w x^ σ′) ·ₚ ⟪ Rep.steps sr ⟫
        ≡⟨ sumSteps-scale G (U.w x^ σ′) (Rep.steps sr) ⟩
      ⟪ scaleSteps G (U.w x^ σ′) (Rep.steps sr) ⟫ ∎
      where
      open ≡-Reasoning
      coeff-k : U.w * (- exquo U.d′ X) ≡ - exquo e X
      coeff-k = trans (sym (ℤ.neg-distribʳ-* U.w (exquo U.d′ X))) (cong -_ U.unit₂)

    below : All (λ st → hd G st < τ) (scaleSteps G (U.w x^ σ′) (Rep.steps sr))
    below = go (Rep.steps sr) (Rep.below sr)
      where
      σ′·τ′ : σ′ ·ₘ τ′ ≡ τ
      σ′·τ′ = trans (·ₘ-comm σ′ τ′) (/ₘ-correct τ′∣τ)
      go : ∀ r → All (λ st → hd G st < τ′) r → All (λ st → hd G st < τ) (scaleSteps G (U.w x^ σ′) r)
      go []      []       = []
      go (y ∷ r) (h ∷ hs) =
        subst (_< τ) (sym (hd-scale G (U.w x^ σ′) y)) (subst (σ′ ·ₘ hd G y <_) σ′·τ′ (O.·-monoʳ σ′ h))
        ∷ go r hs

------------------------------------------------------------------------
-- G-representations

  gcondition : GClosed G → GCondition G
  gcondition gcl i j i≢j = record
    { k        = k
    ; t        = t
    ; steps    = scaleSteps G (u x^ 1ₘ) (proj₁ bi) ++ scaleSteps G (v x^ 1ₘ) (proj₁ bj)
    ; equation = equation
    ; top      = inj₂ (trans (·ₘ-comm (τ /ₘ ℓ) ℓ) (/ₘ-correct ℓ∣τ))
    ; below    = All.++⁺ (scaled u (proj₂ (proj₂ bi))) (scaled v (proj₂ (proj₂ bj)))
    }
    where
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
    k  = proj₁ (gcl i j)
    gk = lookup G k
    e  = lc gk
    ℓ  = lm gk

    e∣d×ℓ∣τ : e ∣ d × ℓ ∣ₘ τ
    e∣d×ℓ∣τ = subst (_∣ₜ (d x^ τ)) (term-eta (lt gk)) (proj₂ (gcl i j))

    e∣d = proj₁ e∣d×ℓ∣τ
    ℓ∣τ = proj₂ e∣d×ℓ∣τ
    e∣A = ∣-trans e∣d (gcd∣ˡ A B)
    e∣B = ∣-trans e∣d (gcd∣ʳ A B)
    e≢0 = lc≢0 gk (nzG k)

    t  = exquo e d x^ (τ /ₘ ℓ)
    bi = bracket i k τ e∣A (lcm-∣ˡ μ ν) ℓ∣τ
    bj = bracket j k τ e∣B (lcm-∣ʳ μ ν) ℓ∣τ

    scaled : ∀ c {r} → All (λ st → hd G st < τ) r → All (λ st → hd G st < τ) (scaleSteps G (c x^ 1ₘ) r)
    scaled c {r} hs = go r hs
      where
      go : ∀ r → All (λ st → hd G st < τ) r → All (λ st → hd G st < τ) (scaleSteps G (c x^ 1ₘ) r)
      go []      []       = []
      go (y ∷ r) (h ∷ hs) = subst (_< τ) (sym (trans (hd-scale G (c x^ 1ₘ) y) (·ₘ-identityˡ (hd G y)))) h ∷ go r hs

    -- u·[i] = (u x^ τ/μ) gᵢ − (u A/e) x^(τ/ℓ) g_k, and likewise for v
    scale-bracket : ∀ c (ρ : Mon n) (g : Poly n) (z : ℤ) (ρ′ : Mon n)
                  → (c x^ 1ₘ) ·ₚ ((1ℤ x^ ρ) ·ₚ g +ₚ (z x^ ρ′) ·ₚ gk)
                  ≡ (c x^ ρ) ·ₚ g +ₚ ((c * z) x^ ρ′) ·ₚ gk
    scale-bracket c ρ g z ρ′ = begin
      (c x^ 1ₘ) ·ₚ ((1ℤ x^ ρ) ·ₚ g +ₚ (z x^ ρ′) ·ₚ gk)
        ≡⟨ ·ₚ-+ (c x^ 1ₘ) ((1ℤ x^ ρ) ·ₚ g) ((z x^ ρ′) ·ₚ gk) ⟩
      (c x^ 1ₘ) ·ₚ ((1ℤ x^ ρ) ·ₚ g) +ₚ (c x^ 1ₘ) ·ₚ ((z x^ ρ′) ·ₚ gk)
        ≡⟨ cong₂ _+ₚ_ (sym (·ₚ-assoc (c x^ 1ₘ) (1ℤ x^ ρ) g)) (sym (·ₚ-assoc (c x^ 1ₘ) (z x^ ρ′) gk)) ⟩
      ((c * 1ℤ) x^ (1ₘ ·ₘ ρ)) ·ₚ g +ₚ ((c * z) x^ (1ₘ ·ₘ ρ′)) ·ₚ gk
        ≡⟨ cong₂ (λ a b → a ·ₚ g +ₚ ((c * z) x^ b) ·ₚ gk)
                 (cong₂ _x^_ (ℤ.*-identityʳ c) (·ₘ-identityˡ ρ)) (·ₘ-identityˡ ρ′) ⟩
      (c x^ ρ) ·ₚ g +ₚ ((c * z) x^ ρ′) ·ₚ gk ∎
      where open ≡-Reasoning

    -- the three multiples of g_k cancel
    coeff-zero : exquo e d + (u * (- exquo e A) + v * (- exquo e B)) ≡ 0ℤ
    coeff-zero = begin
      exquo e d + (u * (- exquo e A) + v * (- exquo e B))
        ≡⟨ cong (λ q → q + (u * (- exquo e A) + v * (- exquo e B)))
                (trans (cong (exquo e) (bezout A B)) (exquo-lin u v e≢0 e∣A e∣B)) ⟩
      (u * exquo e A + v * exquo e B) + (u * (- exquo e A) + v * (- exquo e B))
        ≡⟨ solve 4 (λ u a v b → (u :* a :+ v :* b) :+ (u :* (:- a) :+ v :* (:- b)) := con 0ℤ) refl
                 u (exquo e A) v (exquo e B) ⟩
      0ℤ ∎
      where open ≡-Reasoning

    equation : gpoly gi gj ≡ t ·ₚ gk +ₚ ⟪ scaleSteps G (u x^ 1ₘ) (proj₁ bi) ++ scaleSteps G (v x^ 1ₘ) (proj₁ bj) ⟫
    equation = sym (begin
      t ·ₚ gk +ₚ ⟪ scaleSteps G (u x^ 1ₘ) (proj₁ bi) ++ scaleSteps G (v x^ 1ₘ) (proj₁ bj) ⟫
        ≡⟨ cong (t ·ₚ gk +ₚ_) (sumSteps-++ G (scaleSteps G (u x^ 1ₘ) (proj₁ bi)) (scaleSteps G (v x^ 1ₘ) (proj₁ bj))) ⟩
      t ·ₚ gk +ₚ (⟪ scaleSteps G (u x^ 1ₘ) (proj₁ bi) ⟫ +ₚ ⟪ scaleSteps G (v x^ 1ₘ) (proj₁ bj) ⟫)
        ≡⟨ cong₂ (λ a b → t ·ₚ gk +ₚ (a +ₚ b))
                 (sym (trans (cong ((u x^ 1ₘ) ·ₚ_) (proj₁ (proj₂ bi))) (sumSteps-scale G (u x^ 1ₘ) (proj₁ bi))))
                 (sym (trans (cong ((v x^ 1ₘ) ·ₚ_) (proj₁ (proj₂ bj))) (sumSteps-scale G (v x^ 1ₘ) (proj₁ bj)))) ⟩
      t ·ₚ gk +ₚ ((u x^ 1ₘ) ·ₚ Bi +ₚ (v x^ 1ₘ) ·ₚ Bj)
        ≡⟨ cong₂ (λ a b → t ·ₚ gk +ₚ (a +ₚ b))
                 (scale-bracket u (τ /ₘ μ) gi (- exquo e A) (τ /ₘ ℓ))
                 (scale-bracket v (τ /ₘ ν) gj (- exquo e B) (τ /ₘ ℓ)) ⟩
      T +ₚ ((Xi +ₚ Ki) +ₚ (Xj +ₚ Kj))
        ≡⟨ cong (T +ₚ_) (interchange Xi Ki Xj Kj) ⟩
      T +ₚ ((Xi +ₚ Xj) +ₚ (Ki +ₚ Kj))
        ≡⟨ shuffle ⟩
      (Xi +ₚ Xj) +ₚ (T +ₚ (Ki +ₚ Kj))
        ≡⟨ cong (λ z → (Xi +ₚ Xj) +ₚ z) cancel ⟩
      (Xi +ₚ Xj) +ₚ 0ₚ
        ≡⟨ +ₚ-identityʳ (Xi +ₚ Xj) ⟩
      gpoly gi gj ∎)
      where
      open ≡-Reasoning
      Bi = (1ℤ x^ (τ /ₘ μ)) ·ₚ gi +ₚ ((- exquo e A) x^ (τ /ₘ ℓ)) ·ₚ gk
      Bj = (1ℤ x^ (τ /ₘ ν)) ·ₚ gj +ₚ ((- exquo e B) x^ (τ /ₘ ℓ)) ·ₚ gk
      T  = t ·ₚ gk
      Xi = (u x^ (τ /ₘ μ)) ·ₚ gi
      Xj = (v x^ (τ /ₘ ν)) ·ₚ gj
      Ki = ((u * (- exquo e A)) x^ (τ /ₘ ℓ)) ·ₚ gk
      Kj = ((v * (- exquo e B)) x^ (τ /ₘ ℓ)) ·ₚ gk

      shuffle : T +ₚ ((Xi +ₚ Xj) +ₚ (Ki +ₚ Kj)) ≡ (Xi +ₚ Xj) +ₚ (T +ₚ (Ki +ₚ Kj))
      shuffle = trans (sym (+ₚ-assoc T (Xi +ₚ Xj) (Ki +ₚ Kj)))
                      (trans (cong (_+ₚ (Ki +ₚ Kj)) (+ₚ-comm T (Xi +ₚ Xj))) (+ₚ-assoc (Xi +ₚ Xj) T (Ki +ₚ Kj)))

      cancel : T +ₚ (Ki +ₚ Kj) ≡ 0ₚ
      cancel = begin
        T +ₚ (Ki +ₚ Kj)
          ≡⟨ cong (T +ₚ_) (·ₚ-distribʳ (u * (- exquo e A)) (v * (- exquo e B)) (τ /ₘ ℓ) gk) ⟩
        T +ₚ (((u * (- exquo e A)) + (v * (- exquo e B))) x^ (τ /ₘ ℓ)) ·ₚ gk
          ≡⟨ ·ₚ-distribʳ (exquo e d) ((u * (- exquo e A)) + (v * (- exquo e B))) (τ /ₘ ℓ) gk ⟩
        ((exquo e d + (u * (- exquo e A) + v * (- exquo e B))) x^ (τ /ₘ ℓ)) ·ₚ gk
          ≡⟨ cong (λ c → (c x^ (τ /ₘ ℓ)) ·ₚ gk) coeff-zero ⟩
        (0ℤ x^ (τ /ₘ ℓ)) ·ₚ gk
          ≡⟨ ·ₚ-zeroˡ (τ /ₘ ℓ) gk ⟩
        0ₚ ∎

------------------------------------------------------------------------
-- Theorem C

theoremC : (G : Vec (Poly n) s) → AllNonZero G → SCondition G → GClosed G → IsStrongBasis G
theoremC G nzG sc gcl = theoremC′ G nzG sc (gcondition G nzG sc gcl)
