{-# OPTIONS --safe --cubical-compatible #-}

------------------------------------------------------------------------
-- Polynomials in distributive normal form (SPEC 5.1)
--
-- A raw polynomial is a list of terms c x^ m.  It is canonical when the
-- monomials strictly decrease in the given order and no coefficient is
-- zero.  Algorithms compute on raw lists; Poly n pairs a raw list with
-- an irrelevant proof that it is canonical, so that two polynomials are
-- equal exactly when their term lists are.
--
-- Parameters: the coefficient domain K (ℤ, or ℕ for semirings: L3) and
-- the monomial order, used only through MonomialOrder (D4).
------------------------------------------------------------------------

open import RIGS.Coefficient using (Coefficients)
open import RIGS.Monomial.Order using (MonomialOrder)

module RIGS.Polynomial.Base
  (K : Coefficients) (ord : ∀ {n} → MonomialOrder n) where

open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; []; _∷_)
import Data.List.Properties as List
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.Definitions
  using (DecidableEquality; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; cong; cong₂; subst; sym)
open import Relation.Nullary.Decidable.Core using (yes; no; map′)
import Relation.Nullary.Decidable.Core as Dec

open import RIGS.Monomial

open Coefficients K public using () renaming (Carrier to C; _≟_ to _≟ᶜ_)
open Coefficients K using (_+_; _*_; -_; 0#; 1#; zero-product; 1≢0; -‿≡0)

private
  module O {n} = MonomialOrder (ord {n})
open O public using (_<_; _≤_; compare)

private
  variable
    n : ℕ

------------------------------------------------------------------------
-- Terms and raw polynomials

infix 9 _x^_

data Term (n : ℕ) : Set where
  _x^_ : C → Mon n → Term n

coeffOf : Term n → C
coeffOf (c x^ _) = c

monOf : Term n → Mon n
monOf (_ x^ m) = m

_≟ₜ_ : DecidableEquality (Term n)
(c x^ m) ≟ₜ (d x^ k) =
  map′ (λ { (refl , refl) → refl }) (λ { refl → refl , refl })
       ((c ≟ᶜ d) Dec.×-dec (m ≟ₘ k))

RawPoly : ℕ → Set
RawPoly n = List (Term n)

------------------------------------------------------------------------
-- Canonicity

data Bound (n : ℕ) : Set where
  ⊤ᵇ  : Bound n
  ⟨_⟩ : Mon n → Bound n

infix 4 _<ᵇ_

_<ᵇ_ : Mon n → Bound n → Set
m <ᵇ ⊤ᵇ    = ⊤
m <ᵇ ⟨ k ⟩ = m < k

-- Canon b xs: xs is canonical and all its monomials are below b
data Canon {n} (b : Bound n) : RawPoly n → Set where
  []   : Canon b []
  cons : ∀ {c m xs} → c ≢ 0# → m <ᵇ b → Canon ⟨ m ⟩ xs → Canon b (c x^ m ∷ xs)

<ᵇ-trans : ∀ {m k} {b : Bound n} → m < k → k <ᵇ b → m <ᵇ b
<ᵇ-trans {b = ⊤ᵇ}    _   _   = tt
<ᵇ-trans {b = ⟨ _ ⟩} m<k k<b = O.<-trans m<k k<b

weaken : ∀ {b b′ : Bound n} {xs} → (∀ {m} → m <ᵇ b → m <ᵇ b′) → Canon b xs → Canon b′ xs
weaken f []                = []
weaken f (cons c≢0 m<b cs) = cons c≢0 (f m<b) cs

weaken< : ∀ {m} {b : Bound n} {xs} → m <ᵇ b → Canon ⟨ m ⟩ xs → Canon b xs
weaken< {b = b} m<b = weaken (λ k<m → <ᵇ-trans {b = b} k<m m<b)

------------------------------------------------------------------------
-- Operations on raw polynomials

infixl 6 _⊕_
infixl 7 _⊛_
infixr 7 _⊙_

-- addition: merge, dropping coefficients that cancel.  The outer
-- recursion is on the first list and the helper ⊕-go recurses on the
-- second, so that every recursive call is on variables; proofs about _⊕_
-- follow the same two-level structure.
mutual
  _⊕_ : RawPoly n → RawPoly n → RawPoly n
  []            ⊕ ys = ys
  (c x^ m ∷ xs) ⊕ ys = ⊕-go c m xs ys

  ⊕-go : C → Mon n → RawPoly n → RawPoly n → RawPoly n
  ⊕-go c m xs []            = c x^ m ∷ xs
  ⊕-go c m xs (d x^ k ∷ ys) with compare m k
  ... | tri< _ _ _ = d x^ k ∷ ⊕-go c m xs ys
  ... | tri> _ _ _ = c x^ m ∷ (xs ⊕ (d x^ k ∷ ys))
  ... | tri≈ _ _ _ with c + d ≟ᶜ 0#
  ...   | yes _ = xs ⊕ ys
  ...   | no  _ = (c + d) x^ m ∷ (xs ⊕ ys)

negate : RawPoly n → RawPoly n
negate []              = []
negate (c x^ m ∷ xs) = (- c) x^ m ∷ negate xs

-- multiplication of every term by c x^ α
scale : C → Mon n → RawPoly n → RawPoly n
scale c α []              = []
scale c α (d x^ m ∷ xs) = (c * d) x^ (α ·ₘ m) ∷ scale c α xs

-- the term action; the zero term gives the zero polynomial
_⊙_ : Term n → RawPoly n → RawPoly n
(c x^ α) ⊙ xs with c ≟ᶜ 0#
... | yes _ = []
... | no  _ = scale c α xs

_⊛_ : RawPoly n → RawPoly n → RawPoly n
[]       ⊛ ys = []
(t ∷ xs) ⊛ ys = t ⊙ ys ⊕ xs ⊛ ys

conᵣ : C → RawPoly n
conᵣ c with c ≟ᶜ 0#
... | yes _ = []
... | no  _ = c x^ 1ₘ ∷ []

varᵣ : Fin n → RawPoly n
varᵣ i = 1# x^ varₘ i ∷ []

------------------------------------------------------------------------
-- The operations preserve canonicity

mutual
  ⊕-canon : ∀ {b : Bound n} {xs ys} → Canon b xs → Canon b ys → Canon b (xs ⊕ ys)
  ⊕-canon []                cy = cy
  ⊕-canon (cons c≢0 m<b cs) cy = ⊕-go-canon c≢0 m<b cs cy

  ⊕-go-canon : ∀ {b : Bound n} {c m xs ys} → c ≢ 0# → m <ᵇ b → Canon ⟨ m ⟩ xs
             → Canon b ys → Canon b (⊕-go c m xs ys)
  ⊕-go-canon c≢0 m<b cxs [] = cons c≢0 m<b cxs
  ⊕-go-canon {c = c} {m} {ys = d x^ k ∷ ys} c≢0 m<b cxs (cons d≢0 k<b cys) with compare m k
  ... | tri< m<k _ _ = cons d≢0 k<b (⊕-go-canon c≢0 m<k cxs cys)
  ... | tri> _ _ k<m = cons c≢0 m<b (⊕-canon cxs (cons d≢0 k<m cys))
  ... | tri≈ _ refl _ with c + d ≟ᶜ 0#
  ...   | yes _     = ⊕-canon (weaken< m<b cxs) (weaken< k<b cys)
  ...   | no  c+d≢0 = cons c+d≢0 m<b (⊕-canon cxs cys)

negate-canon : ∀ {b : Bound n} {xs} → Canon b xs → Canon b (negate xs)
negate-canon []                = []
negate-canon (cons c≢0 m<b cs) = cons (λ -c≡0 → c≢0 (-‿≡0 _ -c≡0)) m<b (negate-canon cs)

_·ᵇ_ : Mon n → Bound n → Bound n
α ·ᵇ ⊤ᵇ    = ⊤ᵇ
α ·ᵇ ⟨ k ⟩ = ⟨ α ·ₘ k ⟩

scale-canon : ∀ {c α} {b : Bound n} {xs} → c ≢ 0# → Canon b xs → Canon (α ·ᵇ b) (scale c α xs)
scale-canon         c≢0 [] = []
scale-canon {α = α} {b} c≢0 (cons d≢0 m<b cs) =
  cons cd≢0 (mono b m<b) (scale-canon c≢0 cs)
  where
  cd≢0 = λ cd≡0 → [ c≢0 , d≢0 ]′ (zero-product _ _ cd≡0)
    where open import Data.Sum.Base using ([_,_]′)
  mono : ∀ {m} (b : Bound _) → m <ᵇ b → α ·ₘ m <ᵇ α ·ᵇ b
  mono ⊤ᵇ    _   = tt
  mono ⟨ k ⟩ m<k = O.·-monoʳ α m<k

⊙-canon : ∀ t {xs : RawPoly n} → Canon ⊤ᵇ xs → Canon ⊤ᵇ (t ⊙ xs)
⊙-canon (c x^ α) cs with c ≟ᶜ 0#
... | yes _   = []
... | no  c≢0 = scale-canon c≢0 cs

⊛-canon : ∀ {xs ys : RawPoly n} → Canon ⊤ᵇ ys → Canon ⊤ᵇ (xs ⊛ ys)
⊛-canon {xs = []}    _  = []
⊛-canon {xs = t ∷ xs} cy = ⊕-canon (⊙-canon t cy) (⊛-canon {xs = xs} cy)

conᵣ-canon : ∀ c → Canon {n} ⊤ᵇ (conᵣ c)
conᵣ-canon c with c ≟ᶜ 0#
... | yes _   = []
... | no  c≢0 = cons c≢0 tt []

varᵣ-canon : ∀ (i : Fin n) → Canon ⊤ᵇ (varᵣ i)
varᵣ-canon i = cons 1≢0 tt []

------------------------------------------------------------------------
-- Polynomials

record Poly (n : ℕ) : Set where
  constructor mkPoly
  field
    terms      : RawPoly n
    .canonical : Canon ⊤ᵇ terms

open Poly public using (terms)

infixl 6 _+ₚ_ _-ₚ_
infixl 7 _*ₚ_
infixr 7 _·ₚ_
infix  8 -ₚ_
infix  4 _≟ₚ_

0ₚ : Poly n
0ₚ = mkPoly [] []

conₚ : C → Poly n
conₚ c = mkPoly (conᵣ c) (conᵣ-canon c)

1ₚ : Poly n
1ₚ = conₚ 1#

varₚ : Fin n → Poly n
varₚ i = mkPoly (varᵣ i) (varᵣ-canon i)

_+ₚ_ : Poly n → Poly n → Poly n
mkPoly xs cx +ₚ mkPoly ys cy = mkPoly (xs ⊕ ys) (⊕-canon cx cy)

-ₚ_ : Poly n → Poly n
-ₚ mkPoly xs cx = mkPoly (negate xs) (negate-canon cx)

_-ₚ_ : Poly n → Poly n → Poly n
p -ₚ q = p +ₚ -ₚ q

_·ₚ_ : Term n → Poly n → Poly n
t ·ₚ mkPoly xs cx = mkPoly (t ⊙ xs) (⊙-canon t cx)

_*ₚ_ : Poly n → Poly n → Poly n
mkPoly xs _ *ₚ mkPoly ys cy = mkPoly (xs ⊛ ys) (⊛-canon {xs = xs} cy)

-- equality of polynomials is equality of their term lists
≡-poly : {p q : Poly n} → terms p ≡ terms q → p ≡ q
≡-poly {p = mkPoly _ _} {mkPoly _ _} refl = refl

_≟ₚ_ : DecidableEquality (Poly n)
p ≟ₚ q = map′ ≡-poly (cong terms) (List.≡-dec _≟ₜ_ (terms p) (terms q))

NonZero : Poly n → Set
NonZero p = terms p ≢ []

-- leading term, monomial and coefficient; 0# x^ 1ₘ for the zero polynomial
lt : Poly n → Term n
lt (mkPoly []      _) = 0# x^ 1ₘ
lt (mkPoly (t ∷ _) _) = t

lm : Poly n → Mon n
lm p = monOf (lt p)

lc : Poly n → C
lc p = coeffOf (lt p)

------------------------------------------------------------------------
-- Coefficients, with sum semantics: correct for every raw list, and the
-- coefficient proper for canonical ones

coeff : RawPoly n → Mon n → C
coeff []              m = 0#
coeff (c x^ k ∷ xs) m with k ≟ₘ m
... | yes _ = c + coeff xs m
... | no  _ = coeff xs m
