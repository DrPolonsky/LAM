{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- Strong Gröbner bases: definitions (SPEC 9.1, brief 4.1)
--
--   hd G (t , k)      the height monomial(t) · lm G[k] of a step
--   Rep G f δ         f as a sum of steps, all of height below δ
--   spoly, gpoly      S- and G-polynomials of a pair; tpair its gcd·lcm term
--   SCondition G      (S): every S-polynomial of distinct elements has a
--                     representation below the lcm of their leading monomials
--   GClosed G         (Gc): every gcd·lcm term of a pair is strongly
--                     divisible by a leading term of G
--   GRep G i j        a G-polynomial as one step at height ≤ the lcm plus
--                     steps below it (derived from (S) and (Gc) in
--                     RIGS.StrongBasis.Criterion)
--   IsStrongBasis G   every non-zero element of ⟨G⟩ has a leading term
--                     strongly divisible by a leading term of G
--
-- and the algebra of step lists that the proofs use.
------------------------------------------------------------------------

open import RIGS.Monomial.Order using (MonomialOrder)

module RIGS.StrongBasis.Base (ord : ∀ {n} → MonomialOrder n) where

open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base as ℤ using (ℤ; 0ℤ)
import Data.Integer.Properties as ℤ
open import Data.List.Base as List using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Level using (0ℓ)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; isEquivalence; module ≡-Reasoning)

open import RIGS.Coefficient.Integer
open import RIGS.Monomial
open import RIGS.Polynomial.Base ℤ-coefficients ord
open import RIGS.Polynomial.Properties ℤ-coefficients ord
open Ring ℤ.+-*-isCommutativeRing using (·ₚ-neg)
open import RIGS.Ideal ℤ-coefficients ord using (_∈⟨_⟩; comb)
open import RIGS.Reduction ord public using (_∣ₜ_; _∣ₜ?_; Steps; sumSteps; stepPoly)

private
  variable
    n s : ℕ

------------------------------------------------------------------------
-- Heights and representations

hd : Vec (Poly n) s → Term n × Fin s → Mon n
hd G (t , k) = monOf t ·ₘ lm (lookup G k)

record Rep (G : Vec (Poly n) s) (f : Poly n) (δ : Mon n) : Set where
  constructor rep
  field
    steps    : Steps n s
    equation : f ≡ sumSteps G steps
    below    : All (λ st → hd G st < δ) steps

AllNonZero : Vec (Poly n) s → Set
AllNonZero G = ∀ k → NonZero (lookup G k)

------------------------------------------------------------------------
-- Pairs

-- leading monomials' lcm and leading coefficients' gcd
lcmₚ : Poly n → Poly n → Mon n
lcmₚ f g = lcmₘ (lm f) (lm g)

gcdₚ : Poly n → Poly n → ℤ
gcdₚ f g = gcd (lc f) (lc g)

spoly : Poly n → Poly n → Poly n
spoly f g = (exquo (gcdₚ f g) (lc g) x^ (lcmₚ f g /ₘ lm f)) ·ₚ f
         -ₚ (exquo (gcdₚ f g) (lc f) x^ (lcmₚ f g /ₘ lm g)) ·ₚ g

gpoly : Poly n → Poly n → Poly n
gpoly f g = (bezout-u (lc f) (lc g) x^ (lcmₚ f g /ₘ lm f)) ·ₚ f
         +ₚ (bezout-v (lc f) (lc g) x^ (lcmₚ f g /ₘ lm g)) ·ₚ g

tpair : Poly n → Poly n → Term n
tpair f g = gcdₚ f g x^ lcmₚ f g

module _ (G : Vec (Poly n) s) where

  SCondition : Set
  SCondition = ∀ i j → i ≢ j
             → Rep G (spoly (lookup G i) (lookup G j)) (lcmₚ (lookup G i) (lookup G j))

  GClosed : Set
  GClosed = ∀ i j → Σ[ k ∈ Fin s ] lt (lookup G k) ∣ₜ tpair (lookup G i) (lookup G j)

  record GRep (i j : Fin s) : Set where
    field
      k        : Fin s
      t        : Term n
      steps    : Steps n s
      equation : gpoly (lookup G i) (lookup G j) ≡ t ·ₚ lookup G k +ₚ sumSteps G steps
      top      : hd G (t , k) ≤ lcmₚ (lookup G i) (lookup G j)
      below    : All (λ st → hd G st < lcmₚ (lookup G i) (lookup G j)) steps

  GCondition : Set
  GCondition = ∀ i j → i ≢ j → GRep i j

  IsStrongBasis : Set
  IsStrongBasis = ∀ f → f ∈⟨ G ⟩ → NonZero f → Σ[ k ∈ Fin s ] lt (lookup G k) ∣ₜ lt f

------------------------------------------------------------------------
-- (Poly n, +ₚ, 0ₚ) as a commutative monoid, for rearranging sums

+ₚ-commutativeMonoid : ℕ → CommutativeMonoid 0ℓ 0ℓ
+ₚ-commutativeMonoid n = record
  { Carrier = Poly n
  ; _≈_ = _≡_
  ; _∙_ = _+ₚ_
  ; ε = 0ₚ
  ; isCommutativeMonoid = record
    { isMonoid = record
      { isSemigroup = record
        { isMagma = record { isEquivalence = isEquivalence ; ∙-cong = cong₂ _+ₚ_ }
        ; assoc = +ₚ-assoc }
      ; identity = +ₚ-identityˡ , +ₚ-identityʳ }
    ; comm = +ₚ-comm }
  }

------------------------------------------------------------------------
-- Step lists

module _ (G : Vec (Poly n) s) where

  sumSteps-++ : ∀ r r′ → sumSteps G (r ++ r′) ≡ sumSteps G r +ₚ sumSteps G r′
  sumSteps-++ []      r′ = refl
  sumSteps-++ (e ∷ r) r′ = trans (cong (stepPoly G e +ₚ_) (sumSteps-++ r r′))
                                 (sym (+ₚ-assoc (stepPoly G e) (sumSteps G r) (sumSteps G r′)))

  -- multiplying every step by a term
  scaleSteps : Term n → Steps n s → Steps n s
  scaleSteps u = List.map (λ st → (u *ₜ proj₁ st , proj₂ st))

  sumSteps-scale : ∀ u r → u ·ₚ sumSteps G r ≡ sumSteps G (scaleSteps u r)
  sumSteps-scale u []            = ·ₚ-zeroʳ u
  sumSteps-scale u ((t , k) ∷ r) = begin
    u ·ₚ (t ·ₚ lookup G k +ₚ sumSteps G r)         ≡⟨ ·ₚ-+ u (t ·ₚ lookup G k) (sumSteps G r) ⟩
    u ·ₚ (t ·ₚ lookup G k) +ₚ u ·ₚ sumSteps G r    ≡⟨ cong₂ _+ₚ_ (sym (·ₚ-assoc u t (lookup G k))) (sumSteps-scale u r) ⟩
    (u *ₜ t) ·ₚ lookup G k +ₚ sumSteps G (scaleSteps u r) ∎
    where open ≡-Reasoning

  hd-scale : ∀ u st → hd G (u *ₜ proj₁ st , proj₂ st) ≡ monOf u ·ₘ hd G st
  hd-scale (c x^ β) ((d x^ α) , k) = ·ₘ-assoc β α (lm (lookup G k))

-- cofactors as steps: c *ₚ G[k] is the sum of t ·ₚ G[k] over the terms t of c
private
  steps-of : ∀ {n s} → RawPoly n → Fin s → Steps n s
  steps-of []       k = []
  steps-of (t ∷ xs) k = (t , k) ∷ steps-of xs k

  steps-of-sum : ∀ (G : Vec (Poly n) s) xs .(cx : Canon ⊤ᵇ xs) k
               → mkPoly xs cx *ₚ lookup G k ≡ sumSteps G (steps-of xs k)
  steps-of-sum G xs cx k = ≡-poly (go xs)
    where
    go : ∀ xs → xs ⊛ terms (lookup G k) ≡ terms (sumSteps G (steps-of xs k))
    go []       = refl
    go (t ∷ xs) = cong (t ⊙ terms (lookup G k) ⊕_) (go xs)

  shift : ∀ {n s} → Steps n s → Steps n (ℕ.suc s)
  shift = List.map (λ st → (proj₁ st , suc (proj₂ st)))
    where import Data.Nat.Base as ℕ

  sumSteps-shift : ∀ (g : Poly n) (G : Vec (Poly n) s) r → sumSteps (g ∷ G) (shift r) ≡ sumSteps G r
  sumSteps-shift g G []            = refl
  sumSteps-shift g G ((t , k) ∷ r) = cong (t ·ₚ lookup G k +ₚ_) (sumSteps-shift g G r)

expand : Vec (Poly n) s → Steps n s
expand []       = []
expand (c ∷ cs) = steps-of (terms c) zero ++ shift (expand cs)

expand-comb : ∀ (cs G : Vec (Poly n) s) → comb cs G ≡ sumSteps G (expand cs)
expand-comb []                  []      = refl
expand-comb (mkPoly xs cx ∷ cs) (g ∷ G) = begin
  mkPoly xs cx *ₚ g +ₚ comb cs G                                ≡⟨ cong₂ _+ₚ_ (steps-of-sum (g ∷ G) xs cx zero) (expand-comb cs G) ⟩
  sumSteps (g ∷ G) (steps-of xs zero) +ₚ sumSteps G (expand cs) ≡⟨ cong (sumSteps (g ∷ G) (steps-of xs zero) +ₚ_) (sym (sumSteps-shift g G (expand cs))) ⟩
  sumSteps (g ∷ G) (steps-of xs zero) +ₚ sumSteps (g ∷ G) (shift (expand cs)) ≡⟨ sym (sumSteps-++ (g ∷ G) (steps-of xs zero) (shift (expand cs))) ⟩
  sumSteps (g ∷ G) (expand (mkPoly xs cx ∷ cs))                 ∎
  where open ≡-Reasoning

------------------------------------------------------------------------
-- S-polynomials as steps

module _ (G : Vec (Poly n) s) (i j : Fin s) where

  private
    gi = lookup G i
    gj = lookup G j
    d  = gcdₚ gi gj
    τ  = lcmₚ gi gj

  spSteps : Steps n s
  spSteps = (exquo d (lc gj) x^ (τ /ₘ lm gi) , i)
          ∷ ((ℤ.- exquo d (lc gi)) x^ (τ /ₘ lm gj) , j)
          ∷ []

  spoly-steps : spoly gi gj ≡ sumSteps G spSteps
  spoly-steps = cong ((exquo d (lc gj) x^ (τ /ₘ lm gi)) ·ₚ gi +ₚ_)
                     (trans (sym (·ₚ-neg (exquo d (lc gi)) (τ /ₘ lm gj) gj))
                            (sym (+ₚ-identityʳ _)))

  gpSteps : Steps n s
  gpSteps = (bezout-u (lc gi) (lc gj) x^ (τ /ₘ lm gi) , i)
          ∷ (bezout-v (lc gi) (lc gj) x^ (τ /ₘ lm gj) , j)
          ∷ []

  gpoly-steps : gpoly gi gj ≡ sumSteps G gpSteps
  gpoly-steps = cong ((bezout-u (lc gi) (lc gj) x^ (τ /ₘ lm gi)) ·ₚ gi +ₚ_)
                     (sym (+ₚ-identityʳ ((bezout-v (lc gi) (lc gj) x^ (τ /ₘ lm gj)) ·ₚ gj)))
