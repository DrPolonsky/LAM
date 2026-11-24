{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- The algorithm of brief 4.4, with cofactor tracking (SPEC 10, M4, M5)
--
--   insert(h, G):  add h; for each g that was in G before, if
--                  gcd(lc h, lc g)·lcm(lm h, lm g) is not yet strongly
--                  divisible by the leading term of an element now
--                  present, add gpoly(h, g)
--   basis(E):      insert every non-zero element of E; while some pair
--                  has an S-polynomial whose division by G leaves r ≠ 0,
--                  insert r
--
-- Every element carries its cofactors over E and the equation, built
-- from the step-list algebra (scaling, negation, concatenation), so the
-- result is certified by construction:
--
--   strongBasis : (E : Vec (Poly n) k) → StrongBasis E
--   decide      : StrongBasis E → (p : Poly n) → Dec (p ∈⟨ E ⟩)
--   _∈?⟨_⟩      : (p : Poly n) (E : Vec (Poly n) k) → Dec (p ∈⟨ E ⟩)
--
-- On exit (S) holds because it is the exit test.  G-closedness holds by
-- T1 (insert preserves it), the elements are non-zero, and the non-zero
-- elements of E stay in the list, which only grows.  The loop recurses
-- on the accessibility of one S-addition (RIGS.StrongBasis.Termination);
-- the invariants travel as arguments and in the step relation, never in
-- the data the loop computes with.
------------------------------------------------------------------------

open import RIGS.Monomial.Order using (MonomialOrder)

module RIGS.StrongBasis.Buchberger (ord : ∀ {n} → MonomialOrder n) where

open import Data.Bool.Base using (if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
import Data.Fin.Properties as Fin
open import Data.Integer.Base as ℤ using (ℤ; 0ℤ; 1ℤ; -_; ∣_∣)
import Data.Integer.Properties as ℤ
open import Data.List.Base as List using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_; find)
open import Data.List.Membership.Propositional.Properties
  using (∈-map⁺; ∈-map⁻; ∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-allFin)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
open import Data.List.Relation.Unary.Any as Any using (Any; here; there)
open import Data.Nat.Base using (ℕ)
import Data.Nat.GCD as ℕ
open import Data.Product.Base using (Σ; Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base as Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Vec.Base as Vec using (Vec; []; _∷_; lookup)
import Data.Vec.Properties as Vec
open import Induction.WellFounded using (Acc; acc)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open import Relation.Nullary.Decidable.Core as Dec using (Dec; yes; no; does; ¬?; _→-dec_)
open import Relation.Nullary.Negation.Core using (¬_; contradiction)

open import RIGS.Coefficient.Integer
open import RIGS.Monomial
open import RIGS.Polynomial.Base ℤ-coefficients ord
open import RIGS.Polynomial.Properties ℤ-coefficients ord
open Ring ℤ.+-*-isCommutativeRing using (·ₚ-neg; +ₚ-cancelˡ)
open import RIGS.Ideal ℤ-coefficients ord using (_∈⟨_⟩; comb)
open import RIGS.Reduction ord using (divide; Division; DivisionBelow; division)
open import RIGS.StrongBasis.Base ord
open import RIGS.StrongBasis.Check ord
open import RIGS.StrongBasis.GPoly ord using (theoremC)
open import RIGS.StrongBasis.Lift ord using (liftSteps; lift-sum; ∈-trans)
open import RIGS.StrongBasis.Closed ord
open import RIGS.StrongBasis.Steps ord using (lc≢0)
open import RIGS.StrongBasis.Termination ord
  using (d; d-⊆; d-∈; State; state; LabelOK; Step; wf)

------------------------------------------------------------------------
-- Searching a finite domain

private
  firstFail : ∀ {m} {A B : Fin m → Set} → (∀ i → A i ⊎ B i) → (Σ[ i ∈ Fin m ] A i) ⊎ (∀ i → B i)
  firstFail {ℕ.zero}  f = inj₂ λ ()
    where import Data.Nat.Base as ℕ
  firstFail {ℕ.suc m} f with f zero
    where import Data.Nat.Base as ℕ
  ... | inj₁ a = inj₁ (zero , a)
  ... | inj₂ b with firstFail (λ i → f (suc i))
  ...   | inj₁ (i , a) = inj₁ (suc i , a)
  ...   | inj₂ bs      = inj₂ λ { zero → b ; (suc i) → bs i }

  dec⊎ : ∀ {P : Set} → Dec P → ¬ P ⊎ P
  dec⊎ (yes p) = inj₂ p
  dec⊎ (no ¬p) = inj₁ ¬p

------------------------------------------------------------------------
-- Elements with cofactors

module _ {n k : ℕ} (E : Vec (Poly n) k) where

  record Elem : Set where
    constructor elem
    field
      poly : Poly n
      cof  : Vec (Poly n) k
      eq   : poly ≡ comb cof E

  open Elem public

  private
    ⟪_⟫ = sumSteps E

  -- an element from a representation over E as steps
  fromSteps : (p : Poly n) (r : Steps n k) → p ≡ ⟪ r ⟫ → Elem
  fromSteps p r e = elem p (cofs r) (trans e (sym (comb-cofs E r)))

  steps : Elem → Steps n k
  steps a = expand (cof a)

  steps-eq : ∀ a → poly a ≡ ⟪ steps a ⟫
  steps-eq a = trans (eq a) (expand-comb (cof a) E)

  -- the generator E[j]
  unitE : Fin k → Elem
  unitE j = fromSteps (lookup E j) ((1ℤ x^ 1ₘ , j) ∷ [])
                      (sym (trans (+ₚ-identityʳ ((1ℤ x^ 1ₘ) ·ₚ lookup E j)) (·ₚ-identity (lookup E j))))

  -- t₁·a + t₂·b
  lin : Term n → Elem → Term n → Elem → Elem
  lin t₁ a t₂ b = fromSteps (t₁ ·ₚ poly a +ₚ t₂ ·ₚ poly b) (scaleSteps E t₁ (steps a) ++ scaleSteps E t₂ (steps b)) (begin
    t₁ ·ₚ poly a +ₚ t₂ ·ₚ poly b                         ≡⟨ cong₂ (λ x y → t₁ ·ₚ x +ₚ t₂ ·ₚ y) (steps-eq a) (steps-eq b) ⟩
    t₁ ·ₚ ⟪ steps a ⟫ +ₚ t₂ ·ₚ ⟪ steps b ⟫               ≡⟨ cong₂ _+ₚ_ (sumSteps-scale E t₁ (steps a)) (sumSteps-scale E t₂ (steps b)) ⟩
    ⟪ scaleSteps E t₁ (steps a) ⟫ +ₚ ⟪ scaleSteps E t₂ (steps b) ⟫ ≡⟨ sym (sumSteps-++ E (scaleSteps E t₁ (steps a)) (scaleSteps E t₂ (steps b))) ⟩
    ⟪ scaleSteps E t₁ (steps a) ++ scaleSteps E t₂ (steps b) ⟫ ∎)
    where open ≡-Reasoning

  -- the same element under another name for its polynomial
  retag : (p : Poly n) (a : Elem) → p ≡ poly a → Elem
  retag p a e = elem p (cof a) (trans e (eq a))

  gpolyE : Elem → Elem → Elem
  gpolyE a b = lin (bezout-u (lc f) (lc g) x^ (lcmₚ f g /ₘ lm f)) a
                   (bezout-v (lc f) (lc g) x^ (lcmₚ f g /ₘ lm g)) b
    where f = poly a ; g = poly b

  spolyE : Elem → Elem → Elem
  spolyE a b = retag (spoly f g) (lin s₁ a s₂ b)
                     (cong (s₁ ·ₚ f +ₚ_) (sym (·ₚ-neg (exquo δ (lc f)) (lcmₚ f g /ₘ lm g) g)))
    where
    f  = poly a
    g  = poly b
    δ  = gcdₚ f g
    s₁ = exquo δ (lc g) x^ (lcmₚ f g /ₘ lm f)
    s₂ = (- exquo δ (lc f)) x^ (lcmₚ f g /ₘ lm g)

  -- the remainder of dividing an element by the basis, with cofactors
  remE : ∀ {s} (V : Vec Elem s) (a : Elem) → Division (Vec.map poly V) (poly a) → Elem
  remE V a (division st r eqd _ _) =
    fromSteps r (steps a ++ negSteps E (liftSteps E R st)) (begin
      r                                                       ≡⟨ sym (+ₚ-cancelˡ (sumSteps G st) r) ⟩
      (sumSteps G st +ₚ r) -ₚ sumSteps G st                   ≡⟨ cong (_-ₚ sumSteps G st) (sym eqd) ⟩
      poly a -ₚ sumSteps G st                                 ≡⟨ cong₂ (λ x y → x +ₚ -ₚ y) (steps-eq a) (lift-sum E G R hR st) ⟩
      ⟪ steps a ⟫ +ₚ -ₚ ⟪ liftSteps E R st ⟫                  ≡⟨ cong (⟪ steps a ⟫ +ₚ_) (sym (sumSteps-neg E (liftSteps E R st))) ⟩
      ⟪ steps a ⟫ +ₚ ⟪ negSteps E (liftSteps E R st) ⟫        ≡⟨ sym (sumSteps-++ E (steps a) (negSteps E (liftSteps E R st))) ⟩
      ⟪ steps a ++ negSteps E (liftSteps E R st) ⟫            ∎)
    where
    open ≡-Reasoning
    G  = Vec.map poly V
    R  = λ i → steps (lookup V i)
    hR = λ i → trans (Vec.lookup-map i poly V) (steps-eq (lookup V i))

  ----------------------------------------------------------------------
  -- insert

  polys : List Elem → List (Poly n)
  polys = List.map poly

  -- is t strongly divisible by the leading term of an element of cur?
  divisible? : (t : Term n) (cur : List Elem) → Dec (Any (λ z → lt (poly z) ∣ₜ t) cur)
  divisible? t cur = Any.any? (λ z → lt (poly z) ∣ₜ? t) cur

  -- The tests are passed as Dec arguments, so that the proofs of T1
  -- below can case on them without with-clauses; computing, only `does`
  -- is looked at.
  module _ (h : Elem) where

    -- the test for the old element g
    D? : (g : Elem) (cur : List Elem) → Dec (Any (λ z → lt (poly z) ∣ₜ tpair (poly h) (poly g)) cur)
    D? g cur = divisible? (tpair (poly h) (poly g)) cur

    add : (g : Elem) (cur : List Elem) → Dec (Any (λ z → lt (poly z) ∣ₜ tpair (poly h) (poly g)) cur)
        → List Elem
    add g cur D = if does D then cur else cur ++ gpolyE h g ∷ []

    pass : List Elem → List Elem → List Elem
    pass []         cur = cur
    pass (g ∷ rest) cur = pass rest (add g cur (D? g cur))

  insert : Elem → List Elem → List Elem
  insert h G = pass h G (G ++ h ∷ [])

  -- insert the non-zero generators, in order
  addGen : (j : Fin k) → List Elem → Dec (NonZero (lookup E j)) → List Elem
  addGen j G D = if does D then insert (unitE j) G else G

  gens : List (Fin k) → List Elem → List Elem
  gens []       G = G
  gens (j ∷ js) G = gens js (addGen j G (nonZero? (lookup E j)))

  initial : List Elem
  initial = gens (List.allFin k) []

  ----------------------------------------------------------------------
  -- T1: insert keeps the list G-closed and its elements non-zero

  ∈-polys : ∀ {x es} → x ∈ es → poly x ∈ polys es
  ∈-polys = ∈-map⁺ poly

  polys-⊆ : ∀ {xs ys} → xs ⊆ ys → polys xs ⊆ polys ys
  polys-⊆ sub f∈ with ∈-map⁻ poly f∈
  ... | x , x∈ , refl = ∈-polys (sub x∈)

  module _ (h : Elem) where

    add-⊆ : ∀ g cur D → cur ⊆ add h g cur D
    add-⊆ g cur (yes _) x∈ = x∈
    add-⊆ g cur (no  _) x∈ = ∈-++⁺ˡ x∈

    pass-⊆ : ∀ rest cur → cur ⊆ pass h rest cur
    pass-⊆ []         cur x∈ = x∈
    pass-⊆ (g ∷ rest) cur x∈ = pass-⊆ rest (add h g cur (D? h g cur)) (add-⊆ g cur (D? h g cur) x∈)

    -- after the pass, tpair h g is strongly divisible for every old g
    add-hit : NonZero (poly h) → ∀ g cur D → Div (polys (add h g cur D)) (tpair (poly h) (poly g))
    add-hit nz g cur (yes any) = let (z , z∈ , z∣) = find any in poly z , ∈-polys z∈ , z∣
    add-hit nz g cur (no  _)   =
      poly (gpolyE h g) , ∈-polys (∈-++⁺ʳ cur (here refl)) ,
      subst (_∣ₜ tpair (poly h) (poly g)) (sym (gpoly-lt (poly h) (poly g) (gcd≢0 (lc (poly g)) (lc≢0 (poly h) nz))))
            (∣ₜ-refl (tpair (poly h) (poly g)))

    pass-hit : NonZero (poly h) → ∀ rest cur {g} → g ∈ rest → Div (polys (pass h rest cur)) (tpair (poly h) (poly g))
    pass-hit nz (g ∷ rest) cur (here refl) =
      let (z , z∈ , z∣) = add-hit nz g cur (D? h g cur)
      in  z , polys-⊆ (pass-⊆ rest (add h g cur (D? h g cur))) z∈ , z∣
    pass-hit nz (_ ∷ rest) cur {g} (there g∈) = pass-hit nz rest _ g∈

    -- every element after the pass is in cur or a G-polynomial of h
    add-kind : ∀ g cur D {x} → x ∈ add h g cur D → x ∈ cur ⊎ x ≡ gpolyE h g
    add-kind g cur (yes _) x∈ = inj₁ x∈
    add-kind g cur (no  _) x∈ = Sum.map₂ (λ { (here eq) → eq }) (∈-++⁻ cur x∈)

    pass-kind : ∀ rest cur {x} → x ∈ pass h rest cur → x ∈ cur ⊎ Σ[ g ∈ Elem ] g ∈ rest × x ≡ gpolyE h g
    pass-kind []         cur x∈ = inj₁ x∈
    pass-kind (g ∷ rest) cur x∈ with pass-kind rest (add h g cur (D? h g cur)) x∈
    ... | inj₂ (g′ , g′∈ , eq) = inj₂ (g′ , there g′∈ , eq)
    ... | inj₁ x∈′ with add-kind g cur (D? h g cur) x∈′
    ...   | inj₁ x∈cur = inj₁ x∈cur
    ...   | inj₂ eq    = inj₂ (g , here refl , eq)

  insert-⊆ : ∀ h G → G ⊆ insert h G
  insert-⊆ h G x∈ = pass-⊆ h G (G ++ h ∷ []) (∈-++⁺ˡ x∈)

  insert-∈ : ∀ h G → h ∈ insert h G
  insert-∈ h G = pass-⊆ h G (G ++ h ∷ []) (∈-++⁺ʳ G (here refl))

  insert-kind : ∀ h G → NonZero (poly h) → ∀ {f} → f ∈ polys (insert h G) → Kind (polys G) (poly h) f
  insert-kind h G nz f∈ with ∈-map⁻ poly f∈
  ... | x , x∈ , refl with pass-kind h G (G ++ h ∷ []) x∈
  ...   | inj₂ (g , g∈ , refl) = gp (∈-polys g∈) (gpoly-lt (poly h) (poly g) (gcd≢0 (lc (poly g)) (lc≢0 (poly h) nz)))
  ...   | inj₁ x∈′ with ∈-++⁻ G x∈′
  ...     | inj₁ x∈G         = old (∈-polys x∈G)
  ...     | inj₂ (here refl) = new refl

  T1 : ∀ h G → NonZero (poly h) → Closed (polys G) → Closed (polys (insert h G))
  T1 h G nz closed =
    OnePass.one-pass closed (polys-⊆ (insert-⊆ h G)) (∈-polys (insert-∈ h G)) hit (insert-kind h G nz)
    where
    hit : ∀ {g} → g ∈ polys G → Div (polys (insert h G)) (tpair (poly h) g)
    hit g∈ with ∈-map⁻ poly g∈
    ... | x , x∈ , refl = pass-hit h nz G (G ++ h ∷ []) x∈

  insert-nonzero : ∀ h G → NonZero (poly h) → (∀ {f} → f ∈ polys G → NonZero f)
                 → ∀ {f} → f ∈ polys (insert h G) → NonZero f
  insert-nonzero h G nz nzG f∈ with insert-kind h G nz f∈
  ... | old f∈G      = nzG f∈G
  ... | new refl     = nz
  ... | gp {g} _ lt≡ =
    lc-nonZero _ (subst (_≢ 0ℤ) (sym (cong coeffOf lt≡)) (gcd≢0 (lc g) (lc≢0 (poly h) nz)))

  ----------------------------------------------------------------------
  -- The invariants of the loop

  record Good (es : List Elem) : Set where
    field
      closed  : Closed (polys es)
      nonzero : ∀ {f} → f ∈ polys es → NonZero f

  -- every non-zero generator is in the list
  Embeds : List Elem → Set
  Embeds es = ∀ j → lookup E j ≡ 0ₚ ⊎ lookup E j ∈ polys es

  insert-good : ∀ h G → NonZero (poly h) → Good G → Good (insert h G)
  insert-good h G nz good = record
    { closed  = T1 h G nz closed
    ; nonzero = insert-nonzero h G nz nonzero
    }
    where open Good good

  insert-embeds : ∀ h G → Embeds G → Embeds (insert h G)
  insert-embeds h G emb j = Sum.map₂ (polys-⊆ (insert-⊆ h G)) (emb j)

  private
    zero-poly : (p : Poly n) → ¬ NonZero p → p ≡ 0ₚ
    zero-poly (mkPoly []      _) _  = refl
    zero-poly (mkPoly (_ ∷ _) _) ¬nz = contradiction (λ ()) ¬nz

    gens-good : ∀ js G → Good G → Good (gens js G)
    gens-good []       G good = good
    gens-good (j ∷ js) G good = gens-good js _ (go (nonZero? (lookup E j)))
      where
      go : (D : Dec (NonZero (lookup E j))) → Good (addGen j G D)
      go (yes nz) = insert-good (unitE j) G nz good
      go (no  _)  = good

    gens-⊆ : ∀ js G → G ⊆ gens js G
    gens-⊆ []       G     x∈ = x∈
    gens-⊆ (j ∷ js) G {x} x∈ = gens-⊆ js _ (go (nonZero? (lookup E j)))
      where
      go : (D : Dec (NonZero (lookup E j))) → x ∈ addGen j G D
      go (yes _) = insert-⊆ (unitE j) G x∈
      go (no  _) = x∈

    gens-embeds : ∀ js G {j} → j ∈ js → lookup E j ≡ 0ₚ ⊎ lookup E j ∈ polys (gens js G)
    gens-embeds (j ∷ js) G (here refl) =
      Sum.map₂ (polys-⊆ (gens-⊆ js (addGen j G (nonZero? (lookup E j))))) (go (nonZero? (lookup E j)))
      where
      go : (D : Dec (NonZero (lookup E j))) → lookup E j ≡ 0ₚ ⊎ lookup E j ∈ polys (addGen j G D)
      go (yes _)   = inj₂ (∈-polys (insert-∈ (unitE j) G))
      go (no  ¬nz) = inj₁ (zero-poly (lookup E j) ¬nz)
    gens-embeds (_ ∷ js) G (there j∈) = gens-embeds js _ j∈

  initial-good : Good initial
  initial-good = gens-good (List.allFin k) [] (record { closed = λ () ; nonzero = λ () })

  initial-embeds : Embeds initial
  initial-embeds j = gens-embeds (List.allFin k) [] (∈-allFin j)

  ----------------------------------------------------------------------
  -- The result

  record StrongBasis : Set where
    field
      size      : ℕ
      basis     : Vec (Poly n) size
      cofactors : Vec (Vec (Poly n) k) size
      equations : ∀ i → lookup basis i ≡ comb (lookup cofactors i) E
      embed     : Embedding E basis
      strong    : IsStrongBasis basis

  -- membership in ⟨E⟩, from membership in ⟨basis⟩:  ⟨E⟩ = ⟨basis⟩
  decide : StrongBasis → (p : Poly n) → Dec (p ∈⟨ E ⟩)
  decide sb p =
    Dec.map′ (∈-trans E basis cofactors equations) (transfer basis embed) (memberG? basis strong p)
    where open StrongBasis sb

  ----------------------------------------------------------------------
  -- The loop

  -- the list as the vector the checks speak about
  private
    lookup-∈ : ∀ es i → lookup (Vec.map poly (Vec.fromList es)) i ∈ polys es
    lookup-∈ (e ∷ es) zero    = here refl
    lookup-∈ (e ∷ es) (suc i) = there (lookup-∈ es i)

    ∈-lookup : ∀ es {f} → f ∈ polys es
             → Σ[ i ∈ Fin (List.length es) ] lookup (Vec.map poly (Vec.fromList es)) i ≡ f
    ∈-lookup (e ∷ es) (here refl) = zero , refl
    ∈-lookup (e ∷ es) (there f∈)  = let (i , eq) = ∈-lookup es f∈ in suc i , eq

  private
    -- an ordered pair of distinct indices whose S-polynomial leaves a
    -- non-zero remainder, or (S) for all of them
    search : ∀ {s} (G : Vec (Poly n) s)
           → (Σ[ i ∈ Fin s ] Σ[ j ∈ Fin s ] ¬ (i ≢ j → SZero G i j)) ⊎ (∀ i j → i ≢ j → SZero G i j)
    search G = firstFail λ i → firstFail λ j → dec⊎ (¬? (i Fin.≟ j) →-dec
                 (DivisionBelow.remainder (divide G (spoly (lookup G i) (lookup G j))) ≟ₚ 0ₚ))

    -- (S) holds: the list is a strong basis
    finish : (es : List Elem) → Good es → Embeds es
           → (∀ i j → i ≢ j → SZero (Vec.map poly (Vec.fromList es)) i j) → StrongBasis
    finish es good emb ok = record
      { size      = _
      ; basis     = G
      ; cofactors = Vec.map cof V
      ; equations = λ i → trans (Vec.lookup-map i poly V)
                          (trans (eq (lookup V i)) (cong (λ c → comb c E) (sym (Vec.lookup-map i cof V))))
      ; embed     = λ j → Sum.map₂ (∈-lookup es) (emb j)
      ; strong    = theoremC G nz (scondition G nz ok) gc
      }
      where
      open Good good
      V = Vec.fromList es
      G = Vec.map poly V
      nz : AllNonZero G
      nz i = nonzero (lookup-∈ es i)
      gc : GClosed G
      gc i j =
        let (z , z∈ , z∣) = closed (lookup-∈ es i) (lookup-∈ es j)
            (k , eq)      = ∈-lookup es z∈
        in  k , subst (λ w → lt w ∣ₜ tpair (lookup G i) (lookup G j)) (sym eq) z∣

  private
    -- one S-addition: the remainder r of a pair, inserted, and its label
    record Addition (es : List Elem) : Set where
      field
        next      : List Elem
        α         : Mon n
        e         : ℕ
        good      : Good next
        embeds    : Embeds next
        labelled  : LabelOK (state (polys next) α e)
        step      : ∀ {α′ e′} → LabelOK (state (polys es) α′ e′)
                  → Step (state (polys next) α e) (state (polys es) α′ e′)

    addition : (es : List Elem) → Good es → Embeds es → (i j : Fin (List.length es))
             → ¬ (i ≢ j → SZero (Vec.map poly (Vec.fromList es)) i j) → Addition es
    addition es good emb i j bad = record
      { next     = es′
      ; α        = lm r
      ; e        = ℕ.gcd (d (polys es) (lm r)) ∣ lc r ∣
      ; good     = insert-good ρ es nz good
      ; embeds   = insert-embeds ρ es emb
      ; labelled = record
        { d∣e = ℕ.gcd-greatest (d-⊆ (polys-⊆ (insert-⊆ ρ es)) (lm r)) (d-∈ (polys es′) (∈-polys (insert-∈ ρ es)))
        ; e≢0 = ℕ.gcd[m,n]≢0 (d (polys es) (lm r)) ∣ lc r ∣ (inj₂ (∣∣≢0 (lc≢0 r nz)))
        }
      ; step     = λ ok → record
        { r      = r
        ; nz     = nz
        ; irr    = irr
        ; grows  = polys-⊆ (insert-⊆ ρ es)
        ; α≡     = refl
        ; e≡     = refl
        ; closed = Good.closed good
        ; ok     = ok
        }
      }
      where
      V   = Vec.fromList es
      G   = Vec.map poly V
      a   = spolyE (lookup V i) (lookup V j)
      Dv  = divide G (poly a)
      ρ   = remE V a Dv
      r   = poly ρ
      es′ = insert ρ es

      spoly≡ : spoly (lookup G i) (lookup G j) ≡ poly a
      spoly≡ = cong₂ spoly (Vec.lookup-map i poly V) (Vec.lookup-map j poly V)

      -- the search found r ≠ 0, so the division says r is irreducible
      r-ok : NonZero r × (∀ k → ¬ (lt (lookup G k) ∣ₜ lt r))
      r-ok = [ (λ r≡0 → ⊥-elim (bad λ _ → trans (cong (λ p → DivisionBelow.remainder (divide G p)) spoly≡) r≡0))
             , (λ ok → ok) ]′ (DivisionBelow.irreducible Dv)

      nz : NonZero r
      nz = proj₁ r-ok

      irr : ∀ {g} → g ∈ polys es → ¬ (lt g ∣ₜ lt r)
      irr g∈ g∣ = let (k , eq) = ∈-lookup es g∈ in proj₂ r-ok k (subst (λ w → lt w ∣ₜ lt r) (sym eq) g∣)

    loop : (es : List Elem) {α : Mon n} {e : ℕ} → Good es → Embeds es → LabelOK (state (polys es) α e)
         → Acc Step (state (polys es) α e) → StrongBasis
    loop es good emb ok (acc rs) = go (search (Vec.map poly (Vec.fromList es)))
      where
      G = Vec.map poly (Vec.fromList es)
      go : (Σ[ i ∈ Fin _ ] Σ[ j ∈ Fin _ ] ¬ (i ≢ j → SZero G i j)) ⊎ (∀ i j → i ≢ j → SZero G i j)
         → StrongBasis
      go (inj₂ s-ok)          = finish es good emb s-ok
      go (inj₁ (i , j , bad)) = loop next good′ embeds labelled (rs (step ok))
        where open Addition (addition es good emb i j bad) renaming (good to good′)

  -- the first S-addition happens before the recursion on accessibility
  strongBasis : StrongBasis
  strongBasis = start (search G₀)
    where
    G₀ = Vec.map poly (Vec.fromList initial)
    start : (Σ[ i ∈ Fin _ ] Σ[ j ∈ Fin _ ] ¬ (i ≢ j → SZero G₀ i j)) ⊎ (∀ i j → i ≢ j → SZero G₀ i j)
          → StrongBasis
    start (inj₂ s-ok)          = finish initial initial-good initial-embeds s-ok
    start (inj₁ (i , j , bad)) = loop next good embeds labelled (wf _)
      where open Addition (addition initial initial-good initial-embeds i j bad)

------------------------------------------------------------------------
-- Membership

_∈?⟨_⟩ : ∀ {n k} (p : Poly n) (E : Vec (Poly n) k) → Dec (p ∈⟨ E ⟩)
p ∈?⟨ E ⟩ = decide E (strongBasis E) p
