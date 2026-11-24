{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- Checking a given list, and membership from a strong basis (SPEC 9.3)
--
--   basis-ok? G       decides AllNonZero G, GClosed G, and that every
--                     S-polynomial of distinct elements divides to 0
--   certify-basis G   a strong Gröbner basis, by Theorem C, when the
--                     check succeeds
--   memberG? G sG p   decides p ∈⟨ G ⟩ for a strong basis G by division:
--                     cofactors over G when the remainder is 0, and a
--                     refutation otherwise
--   transfer          p ∈⟨ E ⟩ → p ∈⟨ G ⟩ when every element of E is zero
--                     or an element of G
------------------------------------------------------------------------

open import RIGS.Monomial.Order using (MonomialOrder)

module RIGS.StrongBasis.Check (ord : ∀ {n} → MonomialOrder n) where

open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
import Data.Fin.Properties as Fin
open import Data.Integer.Base as ℤ using (ℤ; 0ℤ; _*_; -_; ≢-nonZero)
import Data.Integer.Properties as ℤ
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.List.Base as List using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; replicate; updateAt)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open import Relation.Nullary.Decidable.Core
  using (Dec; yes; no; True; toWitness; _×-dec_; _⊎-dec_; _→-dec_; ¬?)
open import Relation.Nullary.Negation.Core using (¬_; contradiction)

open import RIGS.Coefficient.Integer
open import RIGS.Monomial
open import RIGS.Polynomial.Base ℤ-coefficients ord
open import RIGS.Polynomial.Properties ℤ-coefficients ord
open Ring ℤ.+-*-isCommutativeRing using (·ₚ-neg; -ₚ-+; +ₚ-cancelˡ)
open import RIGS.Ideal ℤ-coefficients ord using (_∈⟨_⟩; certificate; comb)
open import RIGS.Reduction ord using (divide; Division; DivisionBelow; division; step-terms; cancel-canon)
open import RIGS.StrongBasis.Base ord
open import RIGS.StrongBasis.Steps ord
open import RIGS.StrongBasis.GPoly ord using (theoremC)

private
  module O {n} = MonomialOrder (ord {n})
  open +-*-Solver using (solve; _:*_; _:=_)
  variable
    n s k : ℕ

------------------------------------------------------------------------
-- Decisions

nonZero? : (p : Poly n) → Dec (NonZero p)
nonZero? (mkPoly []      _) = no λ nz → nz refl
nonZero? (mkPoly (_ ∷ _) _) = yes λ ()

allNonZero? : (G : Vec (Poly n) s) → Dec (AllNonZero G)
allNonZero? G = Fin.all? λ k → nonZero? (lookup G k)

gclosed? : (G : Vec (Poly n) s) → Dec (GClosed G)
gclosed? G = Fin.all? λ i → Fin.all? λ j → Fin.any? λ k →
  lt (lookup G k) ∣ₜ? tpair (lookup G i) (lookup G j)

------------------------------------------------------------------------
-- S-polynomials lie below the lcm

spoly-below : (gi gj : Poly n) → NonZero gi → NonZero gj
            → Canon ⟨ lcmₚ gi gj ⟩ (terms (spoly gi gj))
spoly-below (mkPoly [] _) _ nz _ = contradiction refl nz
spoly-below (mkPoly (_ ∷ _) _) (mkPoly [] _) _ nz = contradiction refl nz
spoly-below gi@(mkPoly (A x^ μ ∷ as) ca) gj@(mkPoly (B x^ ν ∷ bs) cb) nzi nzj =
  subst₂′ (sym eqi) (sym eqj)
          (cancel-canon (subst (Canon ⊤ᵇ) eqi (⊙-canon (B′ x^ (τ /ₘ μ)) (canon gi)))
                        (subst (Canon ⊤ᵇ) eqj (⊙-canon (A′ x^ (τ /ₘ ν)) (canon gj))))
  where
  d  = gcd A B
  A′ = exquo d A
  B′ = exquo d B
  τ  = lcmₘ μ ν
  A≢0 = lc≢0 gi nzi
  B≢0 = lc≢0 gj nzj
  d≢0 = gcd≢0 B A≢0

  B′≢0 : B′ ≢ 0ℤ
  B′≢0 B′≡0 = B≢0 (trans (sym (exquo-correct (gcd∣ʳ A B))) (trans (cong (_* d) B′≡0) refl))

  c≢0 : B′ * A ≢ 0ℤ
  c≢0 c≡0 = [ B′≢0 , A≢0 ]′ (ℤ.i*j≡0⇒i≡0∨j≡0 B′ c≡0)

  -- both multiples have the leading coefficient AB/d
  heads : B′ * A ≡ A′ * B
  heads = ℤ.*-cancelʳ-≡ _ _ d {{≢-nonZero d≢0}} (begin
    B′ * A * d     ≡⟨ solve 3 (λ b a d → b :* a :* d := a :* (b :* d)) refl B′ A d ⟩
    A * (B′ * d)   ≡⟨ cong (A *_) (exquo-correct (gcd∣ʳ A B)) ⟩
    A * B          ≡⟨ ℤ.*-comm A B ⟩
    B * A          ≡⟨ cong (B *_) (sym (exquo-correct (gcd∣ˡ A B))) ⟩
    B * (A′ * d)   ≡⟨ solve 3 (λ b a d → b :* (a :* d) := a :* b :* d) refl B A′ d ⟩
    A′ * B * d     ∎)
    where open ≡-Reasoning

  eqi : terms ((B′ x^ (τ /ₘ μ)) ·ₚ gi) ≡ (B′ * A) x^ τ ∷ scale B′ (τ /ₘ μ) as
  eqi = step-terms {μ = μ} {gs = as} {c = B′ * A} {m = τ} {q = B′} ca c≢0 refl (lcm-∣ˡ μ ν)

  eqj : terms ((A′ x^ (τ /ₘ ν)) ·ₚ gj) ≡ (B′ * A) x^ τ ∷ scale A′ (τ /ₘ ν) bs
  eqj = step-terms {μ = ν} {gs = bs} {c = B′ * A} {m = τ} {q = A′} cb c≢0 heads (lcm-∣ʳ μ ν)

  subst₂′ : ∀ {m} {b : Mon m} {xs xs′ ys ys′ : RawPoly m} → xs ≡ xs′ → ys ≡ ys′
          → Canon ⟨ b ⟩ (xs ⊕ negate ys) → Canon ⟨ b ⟩ (xs′ ⊕ negate ys′)
  subst₂′ refl refl c = c

------------------------------------------------------------------------
-- Division of something below b takes steps below b

divide-below : ∀ (G : Vec (Poly n) s) (p : Poly n) {b} → Canon ⟨ b ⟩ (terms p)
             → All (λ st → hd G st < b) (DivisionBelow.steps (divide G p))
divide-below G (mkPoly [] _) _ = []
divide-below G p@(mkPoly (c x^ m ∷ fs) _) (cons _ m<b _) =
  All.map (λ le → ≤-<-trans le m<b) (DivisionBelow.bounded (divide G p))
  where
  ≤-<-trans : ∀ {a b c : Mon n} → a ≤ b → b < c → a < c
  ≤-<-trans (inj₁ a<b)  b<c = O.<-trans a<b b<c
  ≤-<-trans (inj₂ refl) b<c = b<c

------------------------------------------------------------------------
-- (S) by division

SZero : Vec (Poly n) s → Fin s → Fin s → Set
SZero G i j = DivisionBelow.remainder (divide G (spoly (lookup G i) (lookup G j))) ≡ 0ₚ

s? : (G : Vec (Poly n) s) → Dec (∀ i j → i ≢ j → SZero G i j)
s? G = Fin.all? λ i → Fin.all? λ j → ¬? (i Fin.≟ j) →-dec
       (DivisionBelow.remainder (divide G (spoly (lookup G i) (lookup G j))) ≟ₚ 0ₚ)

scondition : (G : Vec (Poly n) s) → AllNonZero G → (∀ i j → i ≢ j → SZero G i j) → SCondition G
scondition G nzG ok i j i≢j =
  rep (DivisionBelow.steps D) eq (divide-below G (spoly gi gj) (spoly-below gi gj (nzG i) (nzG j)))
  where
  gi = lookup G i
  gj = lookup G j
  D  = divide G (spoly gi gj)
  eq = trans (DivisionBelow.equation D)
             (trans (cong (sumSteps G (DivisionBelow.steps D) +ₚ_) (ok i j i≢j))
                    (+ₚ-identityʳ (sumSteps G (DivisionBelow.steps D))))

------------------------------------------------------------------------
-- Certifying a candidate basis

basis-ok? : (G : Vec (Poly n) s) → Dec (AllNonZero G × GClosed G × (∀ i j → i ≢ j → SZero G i j))
basis-ok? G = allNonZero? G ×-dec (gclosed? G ×-dec s? G)

strong-of : (G : Vec (Poly n) s) → AllNonZero G × GClosed G × (∀ i j → i ≢ j → SZero G i j)
          → IsStrongBasis G
strong-of G (nz , gc , ok) = theoremC G nz (scondition G nz ok) gc

certify-basis : (G : Vec (Poly n) s) → {ok : True (basis-ok? G)} → IsStrongBasis G
certify-basis G {ok} = strong-of G (toWitness ok)

------------------------------------------------------------------------
-- Cofactors from steps

cofs : Steps n s → Vec (Poly n) s
cofs []            = replicate _ 0ₚ
cofs ((t , k) ∷ r) = updateAt (cofs r) k (termₚ t +ₚ_)

private
  *ₚ-zeroʳ-raw : ∀ (xs : RawPoly n) → xs ⊛ [] ≡ []
  *ₚ-zeroʳ-raw []       = refl
  *ₚ-zeroʳ-raw (t ∷ xs) = trans (cong (t ⊙ [] ⊕_) (*ₚ-zeroʳ-raw xs)) (⊙-nil t)
    where
    ⊙-nil : ∀ (t : Term n) → t ⊙ [] ⊕ [] ≡ []
    ⊙-nil (c x^ α) with c ≟ᶜ 0ℤ
    ... | yes _ = refl
    ... | no  _ = refl

*ₚ-zeroʳ : ∀ (p : Poly n) → p *ₚ 0ₚ ≡ 0ₚ
*ₚ-zeroʳ p = ≡-poly (*ₚ-zeroʳ-raw (terms p))

module _ (G : Vec (Poly n) s) where

  comb-0 : comb (replicate s 0ₚ) G ≡ 0ₚ
  comb-0 = go G
    where
    go : ∀ {s} (G : Vec (Poly n) s) → comb (replicate s 0ₚ) G ≡ 0ₚ
    go []      = refl
    go (g ∷ G) = go G

  comb-update : ∀ {s} (cs : Vec (Poly n) s) (H : Vec (Poly n) s) (k : Fin s) x
              → comb (updateAt cs k (x +ₚ_)) H ≡ x *ₚ lookup H k +ₚ comb cs H
  comb-update (c ∷ cs) (h ∷ H) zero x = begin
    (x +ₚ c) *ₚ h +ₚ comb cs H        ≡⟨ cong (_+ₚ comb cs H) (*ₚ-+ˡ x c h) ⟩
    (x *ₚ h +ₚ c *ₚ h) +ₚ comb cs H   ≡⟨ +ₚ-assoc (x *ₚ h) (c *ₚ h) (comb cs H) ⟩
    x *ₚ h +ₚ (c *ₚ h +ₚ comb cs H)   ∎
    where open ≡-Reasoning
  comb-update (c ∷ cs) (h ∷ H) (suc k) x = begin
    c *ₚ h +ₚ comb (updateAt cs k (x +ₚ_)) H        ≡⟨ cong (c *ₚ h +ₚ_) (comb-update cs H k x) ⟩
    c *ₚ h +ₚ (x *ₚ lookup H k +ₚ comb cs H)        ≡⟨ sym (+ₚ-assoc (c *ₚ h) (x *ₚ lookup H k) (comb cs H)) ⟩
    (c *ₚ h +ₚ x *ₚ lookup H k) +ₚ comb cs H        ≡⟨ cong (_+ₚ comb cs H) (+ₚ-comm (c *ₚ h) (x *ₚ lookup H k)) ⟩
    (x *ₚ lookup H k +ₚ c *ₚ h) +ₚ comb cs H        ≡⟨ +ₚ-assoc (x *ₚ lookup H k) (c *ₚ h) (comb cs H) ⟩
    x *ₚ lookup H k +ₚ (c *ₚ h +ₚ comb cs H)        ∎
    where open ≡-Reasoning

  comb-cofs : ∀ r → comb (cofs r) G ≡ sumSteps G r
  comb-cofs []            = comb-0
  comb-cofs ((t , k) ∷ r) = begin
    comb (updateAt (cofs r) k (termₚ t +ₚ_)) G   ≡⟨ comb-update (cofs r) G k (termₚ t) ⟩
    termₚ t *ₚ lookup G k +ₚ comb (cofs r) G     ≡⟨ cong₂ _+ₚ_ (termₚ-* t (lookup G k)) (comb-cofs r) ⟩
    t ·ₚ lookup G k +ₚ sumSteps G r              ∎
    where open ≡-Reasoning

  -- steps with negated coefficients
  negSteps : Steps n s → Steps n s
  negSteps = List.map neg
    where
    neg : Term n × Fin s → Term n × Fin s
    neg ((c x^ α) , k) = ((- c) x^ α) , k

  sumSteps-neg : ∀ r → sumSteps G (negSteps r) ≡ -ₚ sumSteps G r
  sumSteps-neg []                 = refl
  sumSteps-neg (((c x^ α) , k) ∷ r) = begin
    ((- c) x^ α) ·ₚ lookup G k +ₚ sumSteps G (negSteps r)   ≡⟨ cong₂ _+ₚ_ (·ₚ-neg c α (lookup G k)) (sumSteps-neg r) ⟩
    -ₚ ((c x^ α) ·ₚ lookup G k) +ₚ -ₚ sumSteps G r          ≡⟨ sym (-ₚ-+ ((c x^ α) ·ₚ lookup G k) (sumSteps G r)) ⟩
    -ₚ ((c x^ α) ·ₚ lookup G k +ₚ sumSteps G r)             ∎
    where open ≡-Reasoning

------------------------------------------------------------------------
-- Membership from a strong basis

memberG? : (G : Vec (Poly n) s) → IsStrongBasis G → (p : Poly n) → Dec (p ∈⟨ G ⟩)
memberG? G strong p = decide (divide G p)
  where
  open ≡-Reasoning

  -- by cases on the division as a value, so that its fields are variables
  decide : Division G p → Dec (p ∈⟨ G ⟩)
  decide (division st r eq _ (inj₁ r≡0)) = yes (certificate (cofs st) (begin
    p                          ≡⟨ eq ⟩
    sumSteps G st +ₚ r         ≡⟨ cong (sumSteps G st +ₚ_) r≡0 ⟩
    sumSteps G st +ₚ 0ₚ        ≡⟨ +ₚ-identityʳ (sumSteps G st) ⟩
    sumSteps G st              ≡⟨ sym (comb-cofs G st) ⟩
    comb (cofs st) G           ∎))
  decide (division st r eq _ (inj₂ (nzr , irr))) = no λ { (certificate cs eq′) →
    irr (proj₁ (found cs eq′)) (proj₂ (found cs eq′)) }
    where
    r-in : ∀ cs → p ≡ comb cs G → r ≡ comb (cofs (expand cs ++ negSteps G st)) G
    r-in cs eq′ = begin
      r                                              ≡⟨ sym (+ₚ-cancelˡ (sumSteps G st) r) ⟩
      (sumSteps G st +ₚ r) -ₚ sumSteps G st          ≡⟨ cong (_-ₚ sumSteps G st) (sym eq) ⟩
      p -ₚ sumSteps G st                             ≡⟨ cong₂ _+ₚ_ (trans eq′ (expand-comb cs G)) (sym (sumSteps-neg G st)) ⟩
      sumSteps G (expand cs) +ₚ sumSteps G (negSteps G st) ≡⟨ sym (sumSteps-++ G (expand cs) (negSteps G st)) ⟩
      sumSteps G (expand cs ++ negSteps G st)        ≡⟨ sym (comb-cofs G (expand cs ++ negSteps G st)) ⟩
      comb (cofs (expand cs ++ negSteps G st)) G     ∎
    found : ∀ cs → p ≡ comb cs G → Σ _ (λ k → lt (lookup G k) ∣ₜ lt r)
    found cs eq′ = strong r (certificate (cofs (expand cs ++ negSteps G st)) (r-in cs eq′)) nzr

------------------------------------------------------------------------
-- From the generators to the basis

Embedding : ∀ {n k s} → Vec (Poly n) k → Vec (Poly n) s → Set
Embedding {s = s} E G = ∀ j → lookup E j ≡ 0ₚ ⊎ Σ[ i ∈ Fin s ] lookup G i ≡ lookup E j

embedding? : (E : Vec (Poly n) k) (G : Vec (Poly n) s) → Dec (Embedding E G)
embedding? E G = Fin.all? λ j → (lookup E j ≟ₚ 0ₚ) ⊎-dec Fin.any? (λ i → lookup G i ≟ₚ lookup E j)

module _ (G : Vec (Poly n) s) where

  private
    tsteps : ∀ {k} (cs E : Vec (Poly n) k) → Embedding E G → Steps n s
    tsteps []       []      _   = []
    tsteps (c ∷ cs) (e ∷ E) emb with emb zero
    ... | inj₁ _       = tsteps cs E (λ j → emb (suc j))
    ... | inj₂ (i , _) = steps-of (terms c) i ++ tsteps cs E (λ j → emb (suc j))

    tsteps-sum : ∀ {k} (cs E : Vec (Poly n) k) (emb : Embedding E G) → sumSteps G (tsteps cs E emb) ≡ comb cs E
    tsteps-sum []       []      _   = refl
    tsteps-sum (c ∷ cs) (e ∷ E) emb with emb zero
    ... | inj₁ e≡0 = sym (trans (cong (λ x → c *ₚ x +ₚ comb cs E) e≡0)
                                (trans (cong (_+ₚ comb cs E) (*ₚ-zeroʳ c))
                                       (sym (tsteps-sum cs E (λ j → emb (suc j))))))
    ... | inj₂ (i , gi≡e) = begin
      sumSteps G (steps-of (terms c) i ++ tsteps cs E emb′)          ≡⟨ sumSteps-++ G (steps-of (terms c) i) _ ⟩
      sumSteps G (steps-of (terms c) i) +ₚ sumSteps G (tsteps cs E emb′) ≡⟨ cong₂ _+ₚ_ (sym (steps-of-sum′ c i)) (tsteps-sum cs E emb′) ⟩
      c *ₚ lookup G i +ₚ comb cs E                                   ≡⟨ cong (λ x → c *ₚ x +ₚ comb cs E) gi≡e ⟩
      c *ₚ e +ₚ comb cs E                                            ∎
      where
      open ≡-Reasoning
      emb′ = λ j → emb (suc j)
      steps-of-sum′ : ∀ (c : Poly n) i → c *ₚ lookup G i ≡ sumSteps G (steps-of (terms c) i)
      steps-of-sum′ (mkPoly xs cx) i = steps-of-sum G xs cx i

  transfer : ∀ {k} {E : Vec (Poly n) k} {p} → Embedding E G → p ∈⟨ E ⟩ → p ∈⟨ G ⟩
  transfer {E = E} {p} emb (certificate cs eq) =
    certificate (cofs (tsteps cs E emb))
      (trans eq (trans (sym (tsteps-sum cs E emb)) (sym (comb-cofs G (tsteps cs E emb)))))

-- a refutation over E from one over a strong basis containing E
refute : ∀ (G : Vec (Poly n) s) {k} {E : Vec (Poly n) k} {p}
       → Embedding E G → ¬ (p ∈⟨ G ⟩) → ¬ (p ∈⟨ E ⟩)
refute G emb ¬G m = ¬G (transfer G emb m)
