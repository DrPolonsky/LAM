# RIGS: specification for WP1

This document fixes what WP1 formalises: the definitions, the theorem statements and the module plan. It implements `WP1-ring-solver.md` (the brief) and `WP1-addendum.md` (the addendum, which wins where the two differ). Signatures are in Agda notation and are binding up to naming and the placement of implicit arguments. Section 13 records every place where this document departs from the brief, and every later change to a statement goes there too, with a date.

Version 7, 24 November 2026 (M6, final for WP1). Version 1 was the M0 kickoff; the changes since are items 8 to 24 of section 13.

## 1. Library and build

- Library `RIGS`, root module prefix `RIGS`, sources under `src/RIGS/`. `RIGS.agda-lib` depends on `standard-library-2.3` and nothing else (A3).
- Tests are a separate library, `test/RIGS-test.agda-lib` (root `test/`, depends on `RIGS`), so that test modules are not part of the exported library.
- agda-stdlib v2.3 is vendored under `vendor/agda-stdlib-2.3` (git-ignored). `tools/setup.sh` fetches the release tarball and checks its SHA-256. `tools/agda` runs Agda with a libraries file that it writes into `_build/` with absolute paths. Agda resolves relative paths in a libraries file against the working directory, not the file, so a checked-in relative file would only work from one directory. All interface files are written under `claude/`.
- Every module starts with `{-# OPTIONS --safe --cubical-compatible #-}`. The library flag `--warning=noUnsupportedIndexedMatch` is the same as stdlib's own. No postulates, pragmas that disable checks, or holes; `--safe` and batch checking enforce this, and `tools/check.sh` checks that every module asks for `--safe`.
- `tools/check.sh` builds `RIGS.Everything` and the test `Everything`, then runs the oracle.

Agda 2.8.0.2. The GHC backend was not needed: every test runs by evaluation in the type checker (STATUS.md, measurements). A compiled runner remains in TODO.md, item 4.

## 2. Foundations (D1)

agda-stdlib v2.3. From it:

| Purpose | stdlib |
|---|---|
| ℕ, ℤ, their arithmetic, `_≤_`, gcd | `Data.Nat.*`, `Data.Integer.*`, `Data.Nat.GCD`, `Data.Integer.GCD` |
| divisibility on ℤ | `Data.Integer.Divisibility.Signed` (`_∣_`, `_∣?_`) |
| vectors, pointwise and lexicographic relations | `Data.Vec.*`, `Data.Vec.Relation.Binary.Pointwise.Inductive`, `Data.Vec.Relation.Binary.Lex.Strict` (`<-wellFounded`) |
| well-founded induction | `Induction.WellFounded` (`Acc`, `WellFounded`) |
| closures | `Relation.Binary.Construct.Closure.ReflexiveTransitive` (`Star`) |
| algebra (L2, L3) | `Algebra.Bundles` (`CommutativeRing`, `CommutativeSemiring`, `RawRing`); `Algebra.Solver.Ring.AlmostCommutativeRing` (`AlmostCommutativeRing`, `_-Raw-AlmostCommutative⟶_`, `fromCommutativeRing`, `fromCommutativeSemiring`) |
| setoid reasoning | `Relation.Binary.Reasoning.Setoid` |

Nothing in the library rewrites along `≡` on the carrier of a target ring. `≡` is used only on syntax: coefficients, monomials, polynomials and expressions.

## 3. Coefficients (D3)

### 3.1 Coefficient interface for normal forms (L3)

The polynomial normal form, its operations, evaluation and the identity checker (sections 5 and 6) are parametrised by a coefficient structure, so that ℕ can replace ℤ:

```agda
record Coefficients : Set₁ where          -- RIGS.Coefficient
  field
    Carrier : Set
    _+_ _*_ : Op₂ Carrier ;  -_ : Op₁ Carrier ;  0# 1# : Carrier
    _≟_     : DecidableEquality Carrier
    isCommutativeSemiring : IsCommutativeSemiring _≡_ _+_ _*_ 0# 1#
    zero-product : ∀ x y → x * y ≡ 0# → x ≡ 0# ⊎ y ≡ 0#     -- no zero divisors
    1≢0  : 1# ≢ 0#
    -‿0  : - 0# ≡ 0#
    -‿≡0 : ∀ x → - x ≡ 0# → x ≡ 0#
  rawRing : RawRing 0ℓ 0ℓ                 -- for stdlib's morphism record
```

The instances are `ℤ-coefficients`, the ring ℤ, and `ℕ-coefficients`, the semiring ℕ with `-_ = id` (as in `fromCommutativeSemiring`). The coefficient laws are needed only by the coefficient-level lemmas of 5.2; evaluation (section 6) uses only the morphism. A test instantiates sections 5 and 6 with ℕ and evaluates into a `CommutativeSemiring` (section 12). Only sections 7 onwards are specific to ℤ.

### 3.2 `RIGS.Coefficient.Integer`: the Euclidean facts

The Gröbner theory uses ℤ only through this module, so that another Euclidean domain can be substituted later by reproducing its interface:

```agda
_∣_   : Rel ℤ 0ℓ                    -- Data.Integer.Divisibility.Signed: k ∣ z ⇔ Σ q. z ≡ q * k
_∣?_  : Decidable _∣_
∣-refl, ∣-trans, ∣-*ˡ, ∣-+, ∣-neg                      -- closure facts as needed

exquo : ℤ → ℤ → ℤ                   -- exquo k z = z / k, total (0 if k ∤ z)
exquo-correct : k ∣ z → exquo k z * k ≡ z

egcd  : ℤ → ℤ → ℤ × ℤ × ℤ           -- (d , u , v), d = + (gcd of |a|, |b|)
gcd   : ℤ → ℤ → ℤ                   -- gcd a b = proj₁ (egcd a b)
bezout       : gcd a b ≡ bezout-u a b * a + bezout-v a b * b
gcd∣ˡ        : gcd a b ∣ a
gcd∣ʳ        : gcd a b ∣ b
gcd-greatest : k ∣ a → k ∣ b → k ∣ gcd a b
gcd≢0        : a ≢ 0ℤ → gcd a b ≢ 0ℤ
bezout-unit  : gcd a b ≢ 0ℤ → u * (a / d) + v * (b / d) ≡ 1ℤ     -- M3, done

∣_∣ : ℤ → ℕ                          -- absolute value, used for the termination labels
proper-divisor : 0 < d → e ℕ.∣ d → e ≢ d → e < d        -- on ℕ, for T5
```

`egcd` is the extended Euclidean algorithm on `∣ a ∣`, `∣ b ∣`. It uses well-founded recursion with stdlib's padded `<-wellFounded-fast`, and signs are adjusted afterwards. stdlib's `Data.Nat.GCD.Bézout` is stated over ℕ with case-split identities, so the ℤ-valued version is proved here. `∣_∣` and `proper-divisor` are still to come, in M5.

## 4. Monomials and the order (D4)

### 4.1 `RIGS.Monomial`

```agda
Mon : ℕ → Set
Mon n = Vec ℕ n                       -- exponent vector; position 0 is x₁

1ₘ    : Mon n                         -- replicate 0
_·ₘ_  : Mon n → Mon n → Mon n         -- zipWith _+_
lcmₘ  : Mon n → Mon n → Mon n         -- zipWith _⊔_
_∣ₘ_  : Rel (Mon n) 0ℓ                -- Pointwise _≤_, the same relation as ≤ⁿ n of section 11
_∣ₘ?_ : Decidable _∣ₘ_
_/ₘ_  : Mon n → Mon n → Mon n         -- zipWith _∸_

/ₘ-correct : m ∣ₘ m′ → (m′ /ₘ m) ·ₘ m ≡ m′
lcm-∣ˡ  : m ∣ₘ lcmₘ m m′
lcm-∣ʳ  : m′ ∣ₘ lcmₘ m m′
lcm-least : m ∣ₘ k → m′ ∣ₘ k → lcmₘ m m′ ∣ₘ k
-- plus the commutative-monoid laws of _·ₘ_ and the order facts of ∣ₘ
```

### 4.2 `RIGS.Monomial.Order`: the properties used

```agda
record MonomialOrder (n : ℕ) : Set₁ where
  field
    _<_       : Rel (Mon n) 0ℓ
    isSTO     : IsStrictTotalOrder _≡_ _<_     -- includes compare : Trichotomous _≡_ _<_
    wf        : WellFounded _<_
    ·-mono    : m < m′ → (m ·ₘ k) < (m′ ·ₘ k)
    1-least   : m ≢ 1ₘ → 1ₘ < m
```

Derived: `m ∣ₘ m′ → m ≤ m′`, and `≤` is preserved by `_·ₘ_` on both sides.

### 4.3 `RIGS.Monomial.Lex`

`lex : ∀ n → MonomialOrder n`, lexicographic with x₁ > x₂ > … > xₙ, which is the strict lex order on `Vec ℕ n` comparing heads first. Well-foundedness comes from stdlib's `Data.Vec.Relation.Binary.Lex.Strict.<-wellFounded`. `compare` is computed with builtin ℕ comparisons.

Sections 5 to 10 take the order as a module parameter `(O : ∀ {n} → MonomialOrder n)` and are instantiated with `lex`. T1 to T5 use the order only through leading terms (A4).

## 5. Polynomials

Parameters: `K : Coefficients c` and `O`. `C` is the coefficient carrier.

### 5.1 `RIGS.Polynomial.Base`

```agda
data Term (n : ℕ) : Set where
  _x^_ : C → Mon n → Term n                 -- c · x^α; a data type, not a pair (13, item 9)
RawPoly n = List (Term n)

data Canon (b : Bound n) : RawPoly n → Set  -- coefficients ≢ 0#, monomials strictly decreasing, all below b

record Poly (n : ℕ) : Set where
  constructor mkPoly
  field
    terms      : RawPoly n
    .canonical : Canon ⊤ᵇ terms             -- irrelevant

0ₚ 1ₚ : Poly n
con   : C → Poly n
var   : Fin n → Poly n
_+ₚ_  : Poly n → Poly n → Poly n            -- merge, dropping zero sums
-ₚ_   : Poly n → Poly n
_-ₚ_  : Poly n → Poly n → Poly n
_·_   : Term n → Poly n → Poly n            -- term action; drops zero products
_*ₚ_  : Poly n → Poly n → Poly n            -- p *ₚ q = Σ over terms t of p of t · q
coeff : Poly n → Mon n → C
_≟ₚ_  : DecidableEquality (Poly n)

lt : Poly n → Term n                        -- head of terms; (0# , 1ₘ) for 0ₚ
lm : Poly n → Mon n
lc : Poly n → C
NonZero p = terms p ≢ []
```

The algorithms of sections 8 to 10 compute on `terms`. Proofs live outside the data they compute with: the only proof inside `Poly` is the irrelevant canonicity field. Operations on `Poly` are defined by matching on `mkPoly`, which binds the field irrelevantly; irrelevant projections are not used, as they are unsafe. Addition is a merge whose outer recursion is on the first list and whose helper `⊕-go` recurses on the second, so that every recursive call is on variables. Proofs about `_⊕_` follow the same structure.

`coeff` has sum semantics: `coeff xs m` adds up every coefficient of `m` in `xs`. It is correct for every raw list, and it is the coefficient proper for canonical lists. `RIGS.Polynomial.Sum` proves, for any setoid commutative monoid, that a coefficient-linear function summed over `xs ⊕ ys` is the sum of its sums over `xs` and `ys`. Evaluation and the coefficient laws are both instances of this lemma.

### 5.2 `RIGS.Polynomial.Properties`

All laws are proved extensionally, coefficient by coefficient, as the brief advises. `Poly` is not shown to be a commutative ring (section 13, item 6). What is needed and proved is that it is an abelian group with a term action, and that `_*ₚ_` is the left-linear extension of that action.

```agda
coeff-ext : (∀ m → coeff p m ≡ coeff q m) → p ≡ q
coeff-0   : coeff 0ₚ m ≡ 0#
coeff-+   : coeff (p +ₚ q) m ≡ coeff p m + coeff q m
coeff--   : coeff (-ₚ p) m ≡ - coeff p m                       -- ring coefficients
coeff-·   : coeff ((c , α) · p) (α ·ₘ m) ≡ c * coeff p m
coeff-·′  : ¬ (α ∣ₘ m′) → coeff ((c , α) · p) m′ ≡ 0#

-- (Poly n, +ₚ, 0ₚ, -ₚ) is an abelian group (ring coefficients); +ₚ is a commutative monoid in general
-- term action
·-+    : t · (p +ₚ q) ≡ t · p +ₚ t · q
·-·    : (s *ₜ t) · p ≡ s · (t · p)
·-sum  : (c , α) · p +ₚ (c′ , α) · p ≡ (c + c′ , α) · p
·-zero : (0# , α) · p ≡ 0ₚ
-- multiplication, linear in its first argument
*-+ˡ   : (p +ₚ p′) *ₚ q ≡ p *ₚ q +ₚ p′ *ₚ q
*-·ˡ   : (t · p) *ₚ q ≡ t · (p *ₚ q)
*-0    : 0ₚ *ₚ q ≡ 0ₚ ;   *-0ʳ : p *ₚ 0ₚ ≡ 0ₚ
-- leading terms (ℤ, or any coefficient ring without zero divisors), for NonZero arguments
lt-·     : c ≢ 0# → lt ((c , α) · p) ≡ (c * lc p , α ·ₘ lm p)
lm-+     : lm (p +ₚ q) ≤ lm p ⊔ₒ lm q
lt-cancel : lt p ≡ lt (-ₚ q) ... → p +ₚ q ≡ 0ₚ ⊎ lm (p +ₚ q) < lm p   -- exact form fixed at M1
```

## 6. Evaluation and the identity checker (L2, L3)

### 6.1 `RIGS.Polynomial.Expr` and `RIGS.Polynomial.Eval`

`Expr`, `normalise` and `reify` do not depend on a target and live in `RIGS.Polynomial.Expr`. The evaluation module takes as parameters, in addition to `K` and `O`, a target `R : AlmostCommutativeRing r ℓ` and a coefficient morphism `φ : rawRing K -Raw-AlmostCommutative⟶ R`. Following stdlib's solver, the `AlmostCommutativeRing` (ACR) covers commutative rings through `fromCommutativeRing` and commutative semirings through `fromCommutativeSemiring`. So everything in this section holds for setoid-based commutative semirings, and (ADT, `Iso`) will be an instance of it, as L3 asks.

```agda
data Expr (n : ℕ) : Set c where
  con  : C → Expr n
  var  : Fin n → Expr n
  _⊕_ _⊗_ : Expr n → Expr n → Expr n
  ⊝_   : Expr n → Expr n

⟦_⟧ₑ : Expr n → Vec Carrier n → Carrier
⟦_⟧ₜ : Term n → Vec Carrier n → Carrier      -- φ c * ρ₁^α₁ * … * ρₙ^αₙ
⟦_⟧  : Poly n → Vec Carrier n → Carrier      -- Σ of ⟦ t ⟧ₜ over the terms

normalise : Expr n → Poly n
reify     : Poly n → Expr n

⟦0⟧  : ⟦ 0ₚ ⟧ ρ ≈ 0#
⟦+⟧  : ⟦ p +ₚ q ⟧ ρ ≈ ⟦ p ⟧ ρ + ⟦ q ⟧ ρ
⟦·⟧  : ⟦ t · p ⟧ ρ ≈ ⟦ t ⟧ₜ ρ * ⟦ p ⟧ ρ
⟦*⟧  : ⟦ p *ₚ q ⟧ ρ ≈ ⟦ p ⟧ ρ * ⟦ q ⟧ ρ
⟦-⟧  : ⟦ -ₚ p ⟧ ρ ≈ - ⟦ p ⟧ ρ
normalise-sound : ⟦ normalise e ⟧ ρ ≈ ⟦ e ⟧ₑ ρ
reify-sound     : ⟦ reify p ⟧ₑ ρ ≈ ⟦ p ⟧ ρ
solve : normalise e₁ ≡ normalise e₂ → ⟦ e₁ ⟧ₑ ρ ≈ ⟦ e₂ ⟧ₑ ρ          -- the identity checker
```

`≈` is the target's relation, a type family with explicit proof terms. Nothing assumes it is `≡` or proof-irrelevant. All proofs are by setoid reasoning from the ACR laws and the morphism laws. There is no `rewrite` and no `subst` on `Carrier`.

### 6.2 Canonical coefficient maps

```agda
ℤ⟶ : (R : CommutativeRing r ℓ) → rawRing ℤ-coefficients -Raw-AlmostCommutative⟶ fromCommutativeRing R
--   ⟦ + n ⟧ = n × 1# ,  ⟦ -[1+ n ] ⟧ = - (suc n × 1#)
ℕ⟶ : (S : CommutativeSemiring r ℓ) → rawRing ℕ-coefficients -Raw-AlmostCommutative⟶ fromCommutativeSemiring S
--   ⟦ n ⟧ = n × 1#
```

## 7. Ideals and certificates: `RIGS.Ideal`

From here on the coefficients are ℤ and the order is `lex`, both fixed by instantiation. A family of generators is a vector, so that "one cofactor per generator" holds by typing (section 13, item 1).

```agda
comb : Vec (Poly n) k → Vec (Poly n) k → Poly n         -- comb cs E = Σᵢ cs[i] *ₚ E[i]

record _∈⟨_⟩ (p : Poly n) (E : Vec (Poly n) k) : Set where
  field
    cofactors : Vec (Poly n) k                           -- data (L1)
    equation  : p ≡ comb cofactors E

-- closure (RIGS.StrongBasis.Lift)
∈-0   : 0ₚ ∈⟨ E ⟩
∈-gen : ∀ i → lookup E i ∈⟨ E ⟩
∈-+   : p ∈⟨ E ⟩ → q ∈⟨ E ⟩ → p +ₚ q ∈⟨ E ⟩
∈--   : p ∈⟨ E ⟩ → -ₚ p ∈⟨ E ⟩
∈-·   : ∀ t → p ∈⟨ E ⟩ → t ·ₚ p ∈⟨ E ⟩
```

The closure lemmas go through representations as lists of steps (section 13, items 18 and 24): `expand-comb` turns cofactors into steps, `comb-cofs` turns steps back into cofactors, and the step-list algebra does the rest. So composing combinations never needs associativity of `_*ₚ_`.

The L2 statements, for every `R : CommutativeRing r ℓ` at any levels and every `ρ : Vec (Carrier R) n`, with `⟦_⟧` taken through `ℤ⟶ R`:

```agda
combine : (m : p ∈⟨ E ⟩) → ⟦ p ⟧ ρ ≈ Σᵢ ⟦ lookup (cofactors m) i ⟧ ρ * ⟦ lookup E i ⟧ ρ
sound   : p ∈⟨ E ⟩ → (∀ i → ⟦ lookup E i ⟧ ρ ≈ 0#) → ⟦ p ⟧ ρ ≈ 0#
```

`sound` is the statement E ⊨_Ring p = 0 in the sense of B. Lenox's thesis (Proposition `prop:union_models`, Corollary `cor:rigmodels`).

## 8. Strong top-reduction and division (4.2): `RIGS.Reduction`

Strong divisibility of terms, with stdlib's signed divisibility on ℤ, which carries the exact quotient:

```agda
_∣ₜ_ : Term n → Term n → Set
(a x^ μ) ∣ₜ (c x^ m) = a ∣ c × μ ∣ₘ m
_∣ₜ?_ : Decidable _∣ₜ_
```

A top-reduction step by `g` replaces `f` with `f -ₚ (quot (lc f) (lc g) , lm f /ₘ lm g) · g`, where `lt g ∣ₜ lt f`. Division top-reduces until no `lt (G[k])` strongly divides the leading term. It terminates by recursion on `wf` of the order applied to `lm f`, padded for evaluation (section 11).

```agda
sumSteps : Vec (Poly n) s → List (Term n × Fin s) → Poly n      -- Σ t ·ₚ G[k]

record DivisionBelow (G : Vec (Poly n) s) (p : Poly n) (b : Mon n) : Set where
  field
    steps       : List (Term n × Fin s)                  -- the reductions performed, as data
    remainder   : Poly n
    equation    : p ≡ sumSteps G steps +ₚ remainder
    bounded     : All (λ st → hd G st ≤ b) steps          -- hd G (t , k) = monOf t ·ₘ lm G[k]
    irreducible : remainder ≡ 0ₚ ⊎ (NonZero remainder × (∀ k → ¬ (lt (lookup G k) ∣ₜ lt remainder)))

Division G p = DivisionBelow G p (lm p)

divide : (G : Vec (Poly n) s) (p : Poly n) → Division G p        -- M2, done

-- cofactors lift through a division (M4)
lift : Division G p → (∀ k → lookup G k ∈⟨ E ⟩) → (p -ₚ remainder) ∈⟨ E ⟩
```

`divide` needs no hypothesis that the elements of `G` are non-zero. The zero polynomial has leading term `0 x^ 1ₘ`, and 0 strongly divides only terms with coefficient 0, so a zero element is never chosen. This is a strengthening of version 1, which assumed `All NonZero G`.

Remainders are not canonical: with G = {2x}, both 3x and x are irreducible and congruent. Nothing here promises a canonical remainder.

## 9. Strong Gröbner bases

### 9.1 `RIGS.StrongBasis.Base`: definitions (4.1)

```agda
IsStrongBasis : Vec (Poly n) s → Set
IsStrongBasis G = ∀ f → f ∈⟨ G ⟩ → NonZero f → Σ[ k ∈ Fin s ] lt (lookup G k) ∣ₜ lt f
AllNonZero G    = ∀ k → NonZero (lookup G k)         -- a separate hypothesis of Theorem C

-- pair data for f, g with lt f = A x^ μ, lt g = B x^ ν, τ = lcmₘ μ ν, d = gcd A B = u A + v B
spoly f g = (exquo d B x^ (τ /ₘ μ)) ·ₚ f -ₚ (exquo d A x^ (τ /ₘ ν)) ·ₚ g
gpoly f g = (u x^ (τ /ₘ μ)) ·ₚ f +ₚ (v x^ (τ /ₘ ν)) ·ₚ g
tpair f g = d x^ τ

spoly-below : NonZero f → NonZero g → Canon ⟨ τ ⟩ (terms (spoly f g))      -- Check, done
-- (gpoly-lt, lt (gpoly f g) ≡ tpair f g, is needed by the algorithm: M4)

GClosed G = ∀ i j → Σ[ k ∈ Fin s ] lt (lookup G k) ∣ₜ tpair (lookup G i) (lookup G j)

-- standard representations, as data; hd G (t , k) = monOf t ·ₘ lm G[k]
record Rep (G : Vec (Poly n) s) (f : Poly n) (δ : Mon n) : Set where
  field steps : Steps n s ; equation : f ≡ sumSteps G steps ; below : All (λ st → hd G st < δ) steps

SCondition G = ∀ i j → i ≢ j → Rep G (spoly (lookup G i) (lookup G j)) (lcmₚ (lookup G i) (lookup G j))
```

`AllNonZero` is a separate hypothesis rather than a conjunct of `IsStrongBasis`. This changes nothing for the solver: `basis-ok?` checks it.

### 9.2 Theorem C (4.3): `RIGS.StrongBasis.Criterion`, `RIGS.StrongBasis.GPoly`

```agda
record GRep (G) (i j : Fin s) : Set where       -- gpoly Gᵢ Gⱼ as one step at height ≤ τ plus steps below τ
  field k t steps; equation : gpoly Gᵢ Gⱼ ≡ t ·ₚ G[k] +ₚ sumSteps G steps
        top : hd G (t , k) ≤ τ ;  below : All (λ st → hd G st < τ) steps
GCondition G = ∀ i j → i ≢ j → GRep G i j

theoremC′  : AllNonZero G → SCondition G → GCondition G → IsStrongBasis G   -- Criterion, done
gcondition : AllNonZero G → SCondition G → GClosed G → GCondition G         -- GPoly, done
theoremC   : AllNonZero G → SCondition G → GClosed G → IsStrongBasis G      -- GPoly, done
```

`theoremC′` is proved by well-founded induction on the height δ and then by induction on the number of steps at height δ. Its key identity is

    c₁ x^α₁ gᵢ + c₂ x^α₂ gⱼ = λ x^σ gpoly(gᵢ,gⱼ) + κ x^σ spoly(gᵢ,gⱼ),

with σ = δ/τ, λ = c₁(A/d) + c₂(B/d) and κ = c₁v − c₂u. Two steps with the same generator are merged instead. `gcondition` writes gpoly as (d/e) x^(τ/ℓ) g_k plus u and v times two brackets; each bracket is zero or w x^(τ/τ′) spoly(·, g_k) with w = gcd/e = ±1. Theorem C is never evaluated, because it is only used to refute.

### 9.3 `RIGS.StrongBasis.Check`: checking a given list (M3)

```agda
allNonZero? : Dec (AllNonZero G) ;  gclosed? : Dec (GClosed G)
s?          : Dec (∀ i j → i ≢ j → remainder (divide G (spoly Gᵢ Gⱼ)) ≡ 0ₚ)
scondition  : AllNonZero G → (that) → SCondition G             -- via spoly-below, divide-below
basis-ok?   : Dec (AllNonZero G × GClosed G × (that))
certify-basis : (G : Vec (Poly n) s) → {ok : True (basis-ok? G)} → IsStrongBasis G
memberG?    : IsStrongBasis G → (p : Poly n) → Dec (p ∈⟨ G ⟩)
Embedding E G = ∀ j → E[j] ≡ 0ₚ ⊎ Σ i. G[i] ≡ E[j] ;  embedding? : Dec (Embedding E G)
transfer    : Embedding E G → p ∈⟨ E ⟩ → p ∈⟨ G ⟩
refute      : Embedding E G → ¬ (p ∈⟨ G ⟩) → ¬ (p ∈⟨ E ⟩)
```

The check is sound, by Theorem C. It is not shown to be complete, i.e. that every strong basis passes it; that remains optional.

## 10. The algorithm (4.4): `RIGS.StrongBasis.Buchberger`

The module is parametrised by `E : Vec (Poly n) k`. Each element carries its cofactors over E as data, together with the equation:

```agda
record Elem : Set where field poly : Poly n ; cof : Vec (Poly n) k ; eq : poly ≡ comb cof E
unitE  : Fin k → Elem                       -- E[j]
gpolyE spolyE : Elem → Elem → Elem          -- poly (gpolyE a b) = gpoly (poly a) (poly b), likewise spoly
remE   : (V : Vec Elem s) (a : Elem) → Division (map poly V) (poly a) → Elem   -- the remainder
insert : Elem → List Elem → List Elem       -- the one-pass insert of 4.4
T1     : ∀ h G → NonZero (poly h) → Closed (polys G) → Closed (polys (insert h G))

record StrongBasis : Set where
  field
    size      : ℕ
    basis     : Vec (Poly n) size
    cofactors : Vec (Vec (Poly n) k) size                  -- data (L1)
    equations : ∀ i → lookup basis i ≡ comb (lookup cofactors i) E
    embed     : Embedding E basis
    strong    : IsStrongBasis basis

strongBasis : StrongBasis                     -- total, no fuel (M5)
decide      : StrongBasis → (p : Poly n) → Dec (p ∈⟨ E ⟩)
_∈?⟨_⟩      : (p : Poly n) (E : Vec (Poly n) k) → Dec (p ∈⟨ E ⟩)    -- decide E (strongBasis E) p
```

`polys = List.map poly`, and `Closed` is G-closedness of a list (section 11.2). The cofactors of a new element are built as a list of steps over E, by scaling, negating and concatenating the parents' steps (`expand`). They are then normalised with `cofs`. The equation follows from the step-list algebra alone (`sumSteps-scale`, `sumSteps-neg`, `sumSteps-++`, `lift-sum`).

The loop re-examines all ordered pairs i ≢ j in every round and adds the remainder of the first S-polynomial that does not divide to 0. On exit, (S) holds because it is the exit test, and Theorem C applies. Its other hypotheses are invariants of the loop, carried as proof arguments: `Good es` (the list is G-closed and its elements are non-zero) and `Embeds es` (every non-zero E[j] is in the list). `insert` preserves both, by T1 and because lists only grow. The loop performs the first S-addition from `initial`, then recurses on `wf : WellFounded Step` (section 11.2). The state passed to the accessibility proof is the list's polynomials with the label of the last remainder; the loop never inspects the label.

`T1` is proved in two parts. `one-pass` (`RIGS.StrongBasis.Closed`) is the combinatorial lemma of 4.4. Let G be closed, let F contain G and h, let every `tpair h g` with g ∈ G be divisible in F, and let every element of F be old, h, or have leading term `tpair h g` for some g ∈ G. Then F is closed. The facts about `insert` that it needs are `insert-⊆`, `insert-∈`, `pass-hit` and `insert-kind`, together with `gpoly-lt : gcdₚ f g ≢ 0ℤ → lt (gpoly f g) ≡ tpair f g`.

`decide` uses ⟨E⟩ = ⟨basis⟩. Membership in ⟨basis⟩ comes from `memberG?`. ⟨basis⟩ ⊆ ⟨E⟩ by the cofactors (`∈-trans`), and ⟨E⟩ ⊆ ⟨basis⟩ by the embedding (`transfer`).

## 11. Termination (4.5, A4)

### 11.1 Done in M0: `RIGS.WellFounded.AlmostFull`, `RIGS.WellFounded.FromAF`

These are ports of `seed/Dickson.agda` and `seed/DicksonWF.agda`, with the proofs unchanged. Both modules type-check under the library's flags.

```agda
data AF {a r} {X : Set a} : Rel X r → Set (a ⊔ lsuc r)      -- now / later, after VCW
af-∩   : AF R → AF S → AF (R ∩ S)
af-≤ⁿ  : ∀ k → AF (≤ⁿ k)              -- ≤ⁿ k = Pointwise _≤_ on Vec ℕ k
dickson : (k : ℕ) (f : ℕ → Vec ℕ k) → Σ i. Σ j. i < j × ≤ⁿ k (f i) (f j)

Plus : Rel X t → Rel X (a ⊔ t)        -- one or more steps, T x y = "x is the state after y"
wf-from-af : AF R → (∀ x y → Plus T x y → R y x → ⊥) → WellFounded T
dickson-wf : (k : ℕ) (T : Rel S t) (label : S → Vec ℕ k)
           → (∀ s′ s → Plus T s′ s → ≤ⁿ k (label s) (label s′) → ⊥) → WellFounded T
skip            : ℕ → WellFounded T → WellFounded T
dickson-wf-fast : (same type as dickson-wf)       -- skip 10⁹ ∘ dickson-wf
```

### 11.2 Done in M5: `RIGS.StrongBasis.Closed`, `RIGS.StrongBasis.Termination`

G-closedness of a list, and the gcd of the leading coefficients below a monomial:

```agda
Div    : List (Poly n) → Term n → Set        -- Σ z. z ∈ L × lt z ∣ₜ t
Closed : List (Poly n) → Set                 -- ∀ f g ∈ L → Div L (tpair f g)
d      : List (Poly n) → Mon n → ℕ           -- gcd of ∣ lc g ∣ over g ∈ L with lm g ∣ₘ m; 0 if none
```

`d` is computed with ℕ's gcd and a fold. Its two defining properties are `d-∣` (it divides every such `∣ lc g ∣`) and `d-greatest`. With G closed:

```agda
T2 : d G m ≢ 0 → Σ[ g ∈ Poly n ] g ∈ G × lm g ∣ₘ m × ∣ lc g ∣ ≡ d G m
T3 : NonZero r → (∀ {g} → g ∈ G → ¬ (lt g ∣ₜ lt r)) → ¬ (d G (lm r) ℕ.∣ ∣ lc r ∣)
T4 : d-mono : m ∣ₘ m′ → d L m′ ℕ.∣ d L m
     d-⊆    : L ⊆ L′  → d L′ m ℕ.∣ d L m
     d-∈    : r ∈ L   → d L (lm r) ℕ.∣ ∣ lc r ∣
```

T2 is proved by induction over a sublist L ⊆ G, with the weaker conclusion `∣ lc g ∣ ℕ.∣ d L m` (`T2′`). G-closedness is applied to h and the element found for the rest. Equality for L = G then follows by `d-∣` and antisymmetry. T3 uses `T2′` only.

States hold data only. The invariant lives in the step relation:

```agda
record State n : Set where field basis : List (Poly n) ; α : Mon n ; e : ℕ
label : State n → Vec ℕ (suc n)              -- e ∷ α
record LabelOK (s : State n) : Set where field d∣e : d (basis s) (α s) ℕ.∣ e s ; e≢0 : e s ≢ 0
record Step (s′ s : State n) : Set where     -- one S-addition, with remainder r
  field r : Poly n ; nz : NonZero r ; irr : ∀ {g} → g ∈ basis s → ¬ (lt g ∣ₜ lt r)
        grows : basis s ⊆ basis s′ ; α≡ : α s′ ≡ lm r ; e≡ : e s′ ≡ ℕ.gcd (d (basis s) (lm r)) ∣ lc r ∣
        closed : Closed (basis s) ; ok : LabelOK s
T5 : ∀ s′ s → Plus Step s′ s → ≤ⁿ (suc n) (label s) (label s′) → ⊥
wf : WellFounded Step                         -- dickson-wf-fast (suc n) Step label T5
```

T5 is proved as in A4. `Plus Step s′ s` gives the last step, from s″ to s′, and a run from s to s″, which yields `basis s ⊆ basis s″` and, from its first step, `LabelOK s`. Then D = d (basis s″) (lm r′) divides d (basis s″) (α s), which divides d (basis s) (α s), which divides e s. So D ≠ 0 and D ≤ e s. By T3, e s′ = gcd D ∣ lc r′ ∣ is a proper divisor of D, so e s′ < D ≤ e s ≤ e s′, a contradiction. I re-checked the argument, and T1 to T4, against the sketches of 4.4 and 4.5 before formalising, and found no gap; the formal proofs follow them.

### 11.3 Evaluation

Measured in M0 (`test/Test/AFEval.agda`, STATUS.md). Forcing an accessibility proof derived from `af-≤ⁿ 1` is cheap. One derived from `af-≤ⁿ 2` costs time that grows explosively with the length of the run: 6 steps take 0.1 s, 9 steps 0.4 s, 12 steps more than a minute, and 30 steps do not finish in 5 minutes. With `skip`, a 930-step run in two dimensions checks at once. A4 proposes a fuel loop with a well-founded fallback. This specification adopts the same idea on the proof side: the total loop recurses on `dickson-wf-fast`. Its first 10⁹ steps never force the AF derivation, it is a single loop with no fuel in its type, and its result is the same certified record (section 13, item 4). The same padding is applied to division (`wf` of the monomial order) and to `egcd`.

## 12. Tests

- `test/Test/Acceptance.agda`: every row of the table in brief section 8. Each "in" row is decided `yes` and its certificate's equation is checked; each "out" row is decided `no`. Certificates are not compared with the table's.
- M1 demonstration: the table's certificates checked by `solve` and fed to `sound` in an abstract `CommutativeRing`.
- M2 and M3: divisions by oracle-supplied bases, and refutations through `check` and `memberGB`.
- Differential tests: `tools/gen_tests.py` runs `tools/sgb_ref.py` on random instances and emits Agda test modules with the oracle's answers, which include the independent `lattice_member` decisions for number rings (`Test.DivisionRandom`, `Test.DecideRandom`).
- L3: `test/Test/NatCoefficients.agda` instantiates sections 5 and 6 with ℕ and checks semiring identities into a `CommutativeSemiring`.
- `test/Test/AFEval*.agda`: evaluation of AF-derived proofs (done).
- Timings for the table at M4 and M5, recorded in STATUS.md.
- M6: `test/Test/Interface.agda` decides the table through the `List` interface and checks certificates composed with the closure lemmas. The examples `RIGS.Examples.*` pin the cofactors and bases that the README shows, by `refl`.

## 13. Changes relative to the brief and the addendum

1. **Generators as vectors.** `E : Vec (Poly n) k`, and cofactors are `Vec (Poly n) k`, in place of `List`. `RIGS.Solver.List` offers the `List` form of brief section 5 as a thin wrapper (M6, item 24).
2. **ℕᵏ is `Vec ℕ k`** in the ports of the seed files, in place of the seed's iterated product, so that labels and exponent vectors share one representation and one order (`Pointwise _≤_`).
3. **Generic layer over the ACR.** Sections 5 and 6 are parametrised by coefficients and target as in stdlib's solver, which the brief names in L3. The `CommutativeRing` statements of section 7 are its instances.
4. **Evaluation by padded accessibility, not a fuel fallback** (section 11.3). Same guarantees, one loop. If you prefer the fuel-and-fallback construction of A4, it fits the same interface.
5. **Total `lt`, `lm`, `lc`**, with a default value for `0ₚ` and `NonZero` hypotheses where they matter.
6. **No ring structure on `Poly`.** Only the abelian group, the term action and left-linearity of `_*ₚ_` are proved. Consequently the stretch goal (non-membership witnessed by ℤ[X]/⟨E⟩ as a setoid ring) would additionally need associativity, commutativity and distributivity of `_*ₚ_`. That remains a stretch goal.
7. **Tests as a separate library**, and the build through `tools/agda` (section 1).
8. **Coefficients are an integral domain** (M1, 3.1). This holds for ℤ and ℕ. It lets the term action map over a canonical list with a single zero test. It also gives `lt-·` without filtering. It does not affect the target rings.
9. **`Term` is a data type** `c x^ m` (M1). With a pair, a rebuilt pattern `(c , m) ∷ xs` in a recursive call is not visible to the termination checker as the original argument.
10. **`RIGS.Solver` exists from M1**, with the parts available so far. It exports literal overloading for expressions over ℤ: the instances `Number (Expr n)`, `Negative (Expr n)` and `Number ℕ`, together with `fromNat`, `fromNeg` and `tt`, since Agda overloads literals only when `fromNat` is in scope.
11. **`RIGS.Polynomial.Properties` moves to M2** (M1). M1's statements need only the semantic lemmas of section 6. The coefficient-level laws of 5.2 are first used by the division equation of section 8.
12. **Division** (M2). It is stated with an explicit bound (`DivisionBelow`), and it does not require non-zero generators, which strengthens version 1. `lift` and the linearity lemmas of `comb` were first moved to M3, and are now in M4 (item 15).
13. **Heights** (M3). Representations and division bound the *height* of a step, `hd G (t , k) = monOf t ·ₘ lm G[k]`, instead of `lm (t ·ₚ G[k])`. The two agree for non-zero steps, and the height needs no multiplication. Rep is `Σ steps. f ≡ sumSteps G steps × All (hd < δ)`.
14. **Theorem C in two parts** (M3). `theoremC′` proves the strong property from (S) and `GCondition`: every G-polynomial is one step of height ≤ τ plus steps below τ. `gcondition` derives `GCondition` from (S) and (Gc), following the gcd computation of brief 4.3. `theoremC` composes the two and has exactly the brief's statement, `AllNonZero G → SCondition G → GClosed G → IsStrongBasis G`.
15. **Membership from a strong basis** (M3). `memberG?` decides `p ∈⟨ G ⟩`, giving cofactors over G or a refutation. Over the generators E, a *refutation* transfers from G along an `Embedding E G` (every element of E is zero or an element of G); this is the M3 demonstration. A *certificate* over E from one over G needs `lift`, which needs the term action to commute with multiplication (`*-·ˡ`); both are scheduled for M4, where cofactor tracking needs them anyway. SPEC 9.3's `checkGc`, `checkS`, `check` and `memberGB` are realised as `gclosed?`, `s?`, `basis-ok?` with `certify-basis`, and `memberG?`.
16. **Arithmetic names** (M3). `quot` is `exquo` (divisor first); `gcd≡0` is replaced by `gcd≢0`, the form used; `bezout-unit` is added.
17. **Exit checks** (M4; superseded by item 22). `basisFuel` checked G-closedness, the non-zero elements and the embedding of E at exit, rather than carrying proofs of them through the loop. What it returned was certified; only `nothing` could result from a failed check.
18. **`lift` without `*-·ˡ`** (M4). Cofactors are composed as step lists (`RIGS.StrongBasis.Lift`: `liftSteps`, `lift-sum`, `∈-trans`). So the law (t·p)·q = t·(p·q) for `_*ₚ_` is not needed, and is dropped from the plan.
19. **Pair selection** (M4). The algorithm takes the first failing ordered pair in index order, where the oracle takes the smallest lcm first. Bases therefore differ from the oracle's; for the table the sizes are (3, 8, 3, 6, 7, 5, 4, 9) against the oracle's (3, 5, 3, 6, 7, 7, 4, 11). Both are certified strong bases.
20. **G-closedness of lists** (M5). `Closed` and `Div` (section 11.2) state G-closedness for the list the loop keeps, through membership. The vector form `GClosed` that Theorem C takes follows by indexing, at exit. T1 is therefore stated for lists, `Closed (polys G) → Closed (polys (insert h G))`, in place of version 5's `GClosed G → NonZero h → GClosed (insert h G)`; the content is the same. T1 is split into `one-pass` and the facts about `insert` (section 10).
21. **The step relation carries the invariant** (M5). A state is data only (basis, α, e). A step carries the invariant of the state it leaves: `LabelOK` and G-closedness, as fields of `Step`. T5 takes the invariant of a run's origin from the run's first step. Version 5 kept the invariant in a refinement of the states; A4 allows either.
22. **`basisFuel` is removed** (M5). `strongBasis` replaces it, and the exit checks of item 17 are gone. G-closedness, the non-zero elements and the embedding are invariants (`Good`, `Embeds`). The tests run without fuel. To make the proofs case on the tests without with-clauses, `insert`'s test is a `Dec` argument of `add`. `initial` iterates over `List.allFin k`. The computation is unchanged.
23. **New supporting lemmas** (M5). In `RIGS.Polynomial.Properties`: `coeff-lm`, `coeff-gt`, `lt-char` (a non-zero coefficient with only zeros above it is the leading term), `coeff-+ₚ`, `coeff-·ₚ`, `coeff-·ₚ-top`, `coeff-·ₚ-gt`. In `RIGS.Coefficient.Integer`: `∣∣≢0`, and the re-exports `∣⇒∣ᵤ`, `∣ᵤ⇒∣`.
24. **The linearity lemmas of `comb` are replaced** (M6). Version 5 still listed `comb-+`, `comb-·` and `comb-e` (section 7), which item 18 made unnecessary. They are replaced by `expand-comb` and `comb-cofs`. The closure lemmas `∈-0`, `∈-gen`, `∈-+`, `∈--` and `∈-·` are proved from these and exported by both interface modules. `RIGS.Solver.List` provides the `List` form of item 1: the brief's `comb`, `_∈⟨_⟩`, `_∈?⟨_⟩`, `strongBasis`, `combine`, `sound` and `soundₑ` over lists, converted to and from the vector form (`toVec` pads a short cofactor list with zeros).

No theorem statement of the brief has been weakened.

## 14. Module plan

| Module | Content | Milestone |
|---|---|---|
| `RIGS.WellFounded.AlmostFull` | AF, intersection theorem, `af-≤ⁿ`, Dickson (sequence form) | M0, done |
| `RIGS.WellFounded.FromAF` | `wf-from-af`, `dickson-wf`, `skip`, `dickson-wf-fast` | M0, done |
| `RIGS.Coefficient` | `Coefficients` (3.1) | M1, done |
| `RIGS.Coefficient.Integer`, `RIGS.Coefficient.Natural` | the instances; the Euclidean facts of 3.2 (M2); `∣∣≢0` (M5) | done |
| `RIGS.Coefficient.Morphism` | `ℤ⟶`, `ℕ⟶` (6.2) | M1, done |
| `RIGS.Monomial`, `RIGS.Monomial.Order`, `RIGS.Monomial.Lex` | 4 | M1, done |
| `RIGS.Polynomial.Base` | 5.1 | M1, done |
| `RIGS.Polynomial.Sum` | sums over merges (5.1) | M1, done |
| `RIGS.Polynomial.Expr`, `RIGS.Polynomial.Eval` | 6.1 | M1, done |
| `RIGS.Ideal` | 7, except the linearity lemmas `comb-+`, `comb-·` (M2) | M1, done |
| `RIGS.Polynomial.Properties` | 5.2: `poly-ext`, `coeff-⊕`, the group laws (M2); the term-action laws, `*ₚ-+ˡ`, `termₚ-*` (M3); `·ₚ-identity` (M4); `lt-char` and the coefficients of `·ₚ` (M5) | done |
| `RIGS.Reduction` | 8: `divide` (M2, done) | M2, done |
| `RIGS.StrongBasis.Lift` | `liftSteps`, `lift-sum`, `∈-trans` (the role of `lift`) (M4); the closure lemmas of section 7 (M6) | done |
| `RIGS.StrongBasis.Base` | 9.1 | M3, done |
| `RIGS.StrongBasis.Steps` | sums of steps below a bound, leading terms, splitting, `clean` | M3, done |
| `RIGS.StrongBasis.Criterion` | `theoremC′` | M3, done |
| `RIGS.StrongBasis.GPoly` | `gcondition`, `theoremC` | M3, done |
| `RIGS.StrongBasis.Check` | 9.3 | M3, done |
| `RIGS.StrongBasis.Closed` | `Closed`, `Div`, `gpoly-lt`, `one-pass` | M5, done |
| `RIGS.StrongBasis.Buchberger` | elements with cofactors, `insert`, `decide` (M4); T1, the invariants, total `strongBasis`, `_∈?⟨_⟩` (M5) | M4, M5, done |
| `RIGS.StrongBasis.Termination` | `d`, T2 to T5, `wf` (the instance of `dickson-wf-fast`) | M5, done |
| `RIGS.Solver` | brief section 5 with vectors: certificate checker, `combine`, `sound`, `soundₑ` (M1); `strongBasis`, `decide`, `_∈?⟨_⟩` (M5); closure lemmas (M6) | done |
| `RIGS.Solver.List` | brief section 5 with lists | M6, done |
| `RIGS.Examples.GaussianIntegers`, `RIGS.Examples.ZSqrtMinus5` | README examples | M6, done |
| `RIGS.Everything` | all modules | always |
