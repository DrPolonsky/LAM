{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- The interface of brief section 5 with lists of generators
--
-- Everything of RIGS.Solver, except that generators and cofactors are
-- lists (SPEC 13, item 1):
--
--   comb        : List (Poly n) → List (Poly n) → Poly n      Σ cᵢ * qᵢ
--   _∈⟨_⟩       : Poly n → List (Poly n) → Set                cofactors, equation
--   ∈-0, ∈-gen, ∈-+, ∈--, ∈-·                                  closure of ⟨E⟩
--   _∈?⟨_⟩      : (p : Poly n) (E : List (Poly n)) → Dec (p ∈⟨ E ⟩)
--   strongBasis : (E : List (Poly n)) → StrongBasis E
--   combine, sound, soundₑ   in every commutative ring
--
-- A thin layer: each list form is converted to and from the vector form
-- of RIGS.Solver (toVec, fromVec), which does the work.  comb zips, so a
-- cofactor list of the wrong length still denotes a combination; toVec
-- pads a short one with zeros.
------------------------------------------------------------------------

module RIGS.Solver.List where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Solver.Ring.AlmostCommutativeRing using (fromCommutativeRing)
open import Data.Fin.Base using (zero)
open import Data.List.Base as List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.Vec.Base as Vec using (Vec)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)
import Relation.Nullary.Decidable.Core as Dec
open Dec using (Dec; True; toWitness)

open import RIGS.Coefficient.Integer using (ℤ-coefficients)
open import RIGS.Coefficient.Morphism using (ℤ⟶)
open import RIGS.Monomial.Lex using (lex)
import RIGS.Polynomial.Eval
import RIGS.Solver as V
open V using (Poly; Term; 0ₚ; _+ₚ_; -ₚ_; _*ₚ_; _·ₚ_; _≟ₚ_; Expr; normalise)

private
  variable
    n : ℕ

------------------------------------------------------------------------
-- Combinations and certificates

comb : List (Poly n) → List (Poly n) → Poly n
comb (c ∷ cs) (q ∷ qs) = c *ₚ q +ₚ comb cs qs
comb _        _        = 0ₚ

infix 4 _∈⟨_⟩ _∈?⟨_⟩

record _∈⟨_⟩ (p : Poly n) (E : List (Poly n)) : Set where
  constructor certificate
  field
    cofactors : List (Poly n)              -- one per element of E
    equation  : p ≡ comb cofactors E

open _∈⟨_⟩ public

check : (p : Poly n) (E cs : List (Poly n)) → Dec (p ≡ comb cs E)
check p E cs = p ≟ₚ comb cs E

certify : (p : Poly n) (E cs : List (Poly n)) → {ok : True (check p E cs)} → p ∈⟨ E ⟩
certify p E cs {ok} = certificate cs (toWitness ok)

------------------------------------------------------------------------
-- The vector form

private
  -- the cofactor list padded with zeros, or cut, to the length of E
  pad : List (Poly n) → (E : List (Poly n)) → Vec (Poly n) (List.length E)
  pad _        []      = Vec.[]
  pad []       (_ ∷ E) = 0ₚ Vec.∷ pad [] E
  pad (c ∷ cs) (_ ∷ E) = c Vec.∷ pad cs E

  comb-pad : ∀ (cs E : List (Poly n)) → V.comb (pad cs E) (Vec.fromList E) ≡ comb cs E
  comb-pad []       []      = refl
  comb-pad (_ ∷ _)  []      = refl
  comb-pad []       (q ∷ E) = cong (0ₚ *ₚ q +ₚ_) (comb-pad [] E)
  comb-pad (c ∷ cs) (q ∷ E) = cong (c *ₚ q +ₚ_) (comb-pad cs E)

  comb-toList : ∀ (E : List (Poly n)) (cs : Vec (Poly n) (List.length E))
              → comb (Vec.toList cs) E ≡ V.comb cs (Vec.fromList E)
  comb-toList []      Vec.[]        = refl
  comb-toList (q ∷ E) (c Vec.∷ cs) = cong (c *ₚ q +ₚ_) (comb-toList E cs)

toVec : ∀ {p : Poly n} {E} → p ∈⟨ E ⟩ → p V.∈⟨ Vec.fromList E ⟩
toVec {E = E} (certificate cs eq) = V.certificate (pad cs E) (trans eq (sym (comb-pad cs E)))

fromVec : ∀ {p : Poly n} {E} → p V.∈⟨ Vec.fromList E ⟩ → p ∈⟨ E ⟩
fromVec {E = E} (V.certificate cs eq) = certificate (Vec.toList cs) (trans eq (sym (comb-toList E cs)))

------------------------------------------------------------------------
-- Closure of ⟨E⟩

module _ {E : List (Poly n)} where

  ∈-0 : 0ₚ ∈⟨ E ⟩
  ∈-0 = fromVec (V.∈-0 (Vec.fromList E))

  ∈-gen : ∀ {q} → q ∈ E → q ∈⟨ E ⟩
  ∈-gen q∈ = fromVec (index E q∈)
    where
    index : ∀ (E : List (Poly n)) {q} → q ∈ E → q V.∈⟨ Vec.fromList E ⟩
    index (q ∷ E) (here refl) = V.∈-gen (Vec.fromList (q ∷ E)) zero
    index (_ ∷ E) (there q∈) = shift (index E q∈)
      where
      -- a certificate over E is one over e ∷ E, with cofactor 0 for e
      shift : ∀ {e p} → p V.∈⟨ Vec.fromList E ⟩ → p V.∈⟨ e Vec.∷ Vec.fromList E ⟩
      shift {e} (V.certificate cs eq) = V.certificate (0ₚ Vec.∷ cs) eq

  ∈-+ : ∀ {p q} → p ∈⟨ E ⟩ → q ∈⟨ E ⟩ → p +ₚ q ∈⟨ E ⟩
  ∈-+ mp mq = fromVec (V.∈-+ (Vec.fromList E) (toVec mp) (toVec mq))

  ∈-- : ∀ {p} → p ∈⟨ E ⟩ → -ₚ p ∈⟨ E ⟩
  ∈-- mp = fromVec (V.∈-- (Vec.fromList E) (toVec mp))

  ∈-· : ∀ (t : Term n) {p} → p ∈⟨ E ⟩ → t ·ₚ p ∈⟨ E ⟩
  ∈-· t mp = fromVec (V.∈-· (Vec.fromList E) t (toVec mp))

------------------------------------------------------------------------
-- Strong bases and the decision

StrongBasis : List (Poly n) → Set
StrongBasis E = V.StrongBasis (Vec.fromList E)

-- its fields: size, basis, cofactors, equations, embed, strong
module StrongBasis = V.StrongBasis

strongBasis : (E : List (Poly n)) → StrongBasis E
strongBasis E = V.strongBasis (Vec.fromList E)

decide : {E : List (Poly n)} → StrongBasis E → (p : Poly n) → Dec (p ∈⟨ E ⟩)
decide {E = E} sb p = Dec.map′ fromVec toVec (V.decide (Vec.fromList E) sb p)

_∈?⟨_⟩ : (p : Poly n) (E : List (Poly n)) → Dec (p ∈⟨ E ⟩)
p ∈?⟨ E ⟩ = Dec.map′ fromVec toVec (p V.∈?⟨ Vec.fromList E ⟩)

------------------------------------------------------------------------
-- Semantics in an arbitrary commutative ring (L2)

module _ {c ℓ} (R : CommutativeRing c ℓ) where

  open CommutativeRing R using (Carrier; _≈_; _+_; _*_; 0#; +-cong; *-congˡ; +-identityʳ; zeroʳ)
    renaming (refl to ≈-refl; trans to ≈-trans; sym to ≈-sym)
  open import Relation.Binary.Reasoning.Setoid (CommutativeRing.setoid R)

  private
    module Ev = RIGS.Polynomial.Eval ℤ-coefficients (lex _) (fromCommutativeRing R) (ℤ⟶ R)
    open Ev using (Env; ⟦_⟧; ⟦_⟧ₑ; ⟦+⟧; ⟦*⟧; ⟦⟧-cong; normalise-sound)

  -- Σᵢ ⟦ cᵢ ⟧ ρ * ⟦ qᵢ ⟧ ρ
  Σ⟦_⊗_⟧ : List (Poly n) → List (Poly n) → Env n → Carrier
  Σ⟦ c ∷ cs ⊗ q ∷ qs ⟧ ρ = ⟦ c ⟧ ρ * ⟦ q ⟧ ρ + Σ⟦ cs ⊗ qs ⟧ ρ
  Σ⟦ _      ⊗ _      ⟧ ρ = 0#

  private
    ⟦comb⟧ : ∀ (cs E : List (Poly n)) ρ → ⟦ comb cs E ⟧ ρ ≈ Σ⟦ cs ⊗ E ⟧ ρ
    ⟦comb⟧ []       []       ρ = ≈-refl
    ⟦comb⟧ []       (_ ∷ _)  ρ = ≈-refl
    ⟦comb⟧ (_ ∷ _)  []       ρ = ≈-refl
    ⟦comb⟧ (c ∷ cs) (q ∷ qs) ρ = begin
      ⟦ c *ₚ q +ₚ comb cs qs ⟧ ρ        ≈⟨ ⟦+⟧ (c *ₚ q) (comb cs qs) ρ ⟩
      ⟦ c *ₚ q ⟧ ρ + ⟦ comb cs qs ⟧ ρ   ≈⟨ +-cong (⟦*⟧ c q ρ) (⟦comb⟧ cs qs ρ) ⟩
      ⟦ c ⟧ ρ * ⟦ q ⟧ ρ + Σ⟦ cs ⊗ qs ⟧ ρ ∎

    Σ-zero : ∀ (cs E : List (Poly n)) ρ → (∀ {q} → q ∈ E → ⟦ q ⟧ ρ ≈ 0#) → Σ⟦ cs ⊗ E ⟧ ρ ≈ 0#
    Σ-zero []       []       ρ _   = ≈-refl
    Σ-zero []       (_ ∷ _)  ρ _   = ≈-refl
    Σ-zero (_ ∷ _)  []       ρ _   = ≈-refl
    Σ-zero (c ∷ cs) (q ∷ qs) ρ E≈0 = begin
      ⟦ c ⟧ ρ * ⟦ q ⟧ ρ + Σ⟦ cs ⊗ qs ⟧ ρ ≈⟨ +-cong (*-congˡ (E≈0 (here refl))) (Σ-zero cs qs ρ λ q∈ → E≈0 (there q∈)) ⟩
      ⟦ c ⟧ ρ * 0# + 0#                  ≈⟨ +-identityʳ _ ⟩
      ⟦ c ⟧ ρ * 0#                       ≈⟨ zeroʳ _ ⟩
      0#                                 ∎

  combine : ∀ {p : Poly n} {E} (m : p ∈⟨ E ⟩) ρ → ⟦ p ⟧ ρ ≈ Σ⟦ cofactors m ⊗ E ⟧ ρ
  combine {E = E} m ρ = ≈-trans (⟦⟧-cong (equation m) ρ) (⟦comb⟧ (cofactors m) E ρ)

  -- E ⊨ p = 0: every model of E satisfies p = 0
  sound : ∀ {p : Poly n} {E} → p ∈⟨ E ⟩ → ∀ ρ → (∀ {q} → q ∈ E → ⟦ q ⟧ ρ ≈ 0#) → ⟦ p ⟧ ρ ≈ 0#
  sound {E = E} m ρ E≈0 = ≈-trans (combine m ρ) (Σ-zero (cofactors m) E ρ E≈0)

  -- the same, for expressions
  soundₑ : ∀ (p : Expr n) (E : List (Expr n)) → normalise p ∈⟨ List.map normalise E ⟩
         → ∀ ρ → (∀ {q} → q ∈ E → ⟦ q ⟧ₑ ρ ≈ 0#) → ⟦ p ⟧ₑ ρ ≈ 0#
  soundₑ p E m ρ E≈0 = ≈-trans (≈-sym (normalise-sound p ρ)) (sound m ρ vanish)
    where
    vanish : ∀ {q} → q ∈ List.map normalise E → ⟦ q ⟧ ρ ≈ 0#
    vanish q∈ with ∈-map⁻ normalise q∈
    ... | e , e∈ , refl = ≈-trans (normalise-sound e ρ) (E≈0 e∈)

------------------------------------------------------------------------
-- The rest of RIGS.Solver

open V public
  hiding ( comb; _∈⟨_⟩; certificate; cofactors; equation; check; certify
         ; ∈-0; ∈-gen; ∈-+; ∈--; ∈-·
         ; StrongBasis; module StrongBasis; strongBasis; decide; _∈?⟨_⟩
         ; Σ⟦_⊗_⟧; combine; sound; soundₑ )
