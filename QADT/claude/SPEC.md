# RIGS: specification for WP1

This document fixes what WP1 will formalise: the definitions, the theorem statements and the module plan. It implements `WP1-ring-solver.md` (the brief) and `WP1-addendum.md` (the addendum, which wins where the two differ). Signatures are in Agda notation and are binding up to naming and the placement of implicit arguments. Section 13 records every place where this document departs from the brief, and every later change to a statement goes there too, with a date.

Version 3, 24 November 2026 (M2). Version 1 was the M0 kickoff; the changes since are items 8 to 12 of section 13.

## 1. Library and build

- Library `RIGS`, root module prefix `RIGS`, sources under `src/RIGS/`. `RIGS.agda-lib` depends on `standard-library-2.3` and nothing else (A3).
- Tests are a separate library, `test/RIGS-test.agda-lib` (root `test/`, depends on `RIGS`), so that test modules are not part of the exported library.
- agda-stdlib v2.3 is vendored under `vendor/agda-stdlib-2.3` (git-ignored). `tools/setup.sh` fetches the release tarball and checks its SHA-256. `tools/agda` runs Agda with a libraries file that it writes into `_build/` with absolute paths. Agda resolves relative paths in a libraries file against the working directory, not the file, so a checked-in relative file would only work from one directory. All interface files are written under `claude/`.
- Every module starts with `{-# OPTIONS --safe --cubical-compatible #-}`. The library flag `--warning=noUnsupportedIndexedMatch` is the same as stdlib's own. No postulates, pragmas that disable checks, or holes; `--safe` and batch checking enforce this, and `tools/check.sh` checks that every module asks for `--safe`.
- `tools/check.sh` builds `RIGS.Everything` and the test `Everything`, then runs the oracle.

Agda 2.8.0.2. The GHC backend is not needed for M0 to M3. Whether it is usable will be settled when a compiled runner is wanted (section 11).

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

quot  : ℤ → ℤ → ℤ                   -- exact quotient, total (quot z 0 = 0)
quot-correct : k ∣ z → quot z k * k ≡ z

egcd  : ℤ → ℤ → ℤ × ℤ × ℤ           -- (d , u , v)
gcd   : ℤ → ℤ → ℤ                   -- gcd a b = proj₁ (egcd a b)
bezout       : gcd a b ≡ u * a + v * b          -- where (_, u, v) = egcd a b
gcd∣ˡ        : gcd a b ∣ a
gcd∣ʳ        : gcd a b ∣ b
gcd-greatest : k ∣ a → k ∣ b → k ∣ gcd a b
gcd-nonneg   : 0ℤ ≤ gcd a b
gcd≡0        : gcd a b ≡ 0ℤ → a ≡ 0ℤ × b ≡ 0ℤ

∣_∣ : ℤ → ℕ                          -- absolute value, used for the termination labels
proper-divisor : 0 < d → e ℕ.∣ d → e ≢ d → e < d        -- on ℕ, for T5
```

`egcd` is the extended Euclidean algorithm by well-founded recursion on `∣ b ∣`, padded for evaluation (section 11). stdlib's `Data.Nat.GCD.Bézout` is stated over ℕ with case-split identities, so the ℤ-valued version is proved here.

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

comb-+   : comb (cs +ᵥ ds) E ≡ comb cs E +ₚ comb ds E
comb-·   : comb (t ·ᵥ cs) E ≡ t · comb cs E
comb-e   : comb (unit i) E ≡ lookup E i
-- closure: ∈-gen, ∈-0, ∈-+, ∈-·, ∈--
```

These follow from `*-+ˡ` and `*-·ˡ` alone. Every cofactor the algorithm produces is built from the unit vectors with `+ᵥ` and `·ᵥ`, as in the oracle, so composing combinations never needs associativity of `_*ₚ_`.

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
    bounded     : All (λ (t , k) → lm (t ·ₚ lookup G k) ≤ b) steps
    irreducible : remainder ≡ 0ₚ ⊎ (NonZero remainder × (∀ k → ¬ (lt (lookup G k) ∣ₜ lt remainder)))

Division G p = DivisionBelow G p (lm p)

divide : (G : Vec (Poly n) s) (p : Poly n) → Division G p        -- M2, done

-- cofactors lift through a division (M3)
lift : Division G p → (∀ k → lookup G k ∈⟨ E ⟩) → (p -ₚ remainder) ∈⟨ E ⟩
```

`divide` needs no hypothesis that the elements of `G` are non-zero. The zero polynomial has leading term `0 x^ 1ₘ`, and 0 strongly divides only terms with coefficient 0, so a zero element is never chosen. This is a strengthening of version 1, which assumed `All NonZero G`.

Remainders are not canonical: with G = {2x}, both 3x and x are irreducible and congruent. Nothing here promises a canonical remainder.

## 9. Strong Gröbner bases

### 9.1 `RIGS.StrongBasis.Base`: definitions (4.1)

```agda
IsStrongBasis : Vec (Poly n) s → Set
IsStrongBasis G = All NonZero G
                × (∀ f → f ∈⟨ G ⟩ → NonZero f → Σ[ k ∈ Fin s ] lt (lookup G k) ∣ₜ lt f)

-- pair data for non-zero f, g with lt f = (a , μ), lt g = (b , ν), τ = lcmₘ μ ν, (d , u , v) = egcd a b
spoly : Poly n → Poly n → Poly n      -- (quot b d , τ /ₘ μ) · f -ₚ (quot a d , τ /ₘ ν) · g
gpoly : Poly n → Poly n → Poly n      -- (u , τ /ₘ μ) · f +ₚ (v , τ /ₘ ν) · g
tpair : Poly n → Poly n → Term n      -- (gcd a b , τ)

spoly-lm : NonZero f → NonZero g → spoly f g ≡ 0ₚ ⊎ lm (spoly f g) < lcmₘ (lm f) (lm g)
gpoly-lt : NonZero f → NonZero g → lt (gpoly f g) ≡ tpair f g

GClosed : Vec (Poly n) s → Set
GClosed G = ∀ i j → Σ[ k ∈ Fin s ] lt (lookup G k) ∣ₜ tpair (lookup G i) (lookup G j)

-- standard representations, as data
Rep : Vec (Poly n) s → Poly n → Mon n → Set
Rep G f δ = Σ[ r ∈ List (Term n × Fin s) ]
              f ≡ Σ[ (t , k) ∈ r ] t · lookup G k
            × All (λ (t , k) → lm (t · lookup G k) < δ) r

SCondition : Vec (Poly n) s → Set
SCondition G = ∀ i j → i ≢ j → Rep G (spoly (lookup G i) (lookup G j)) (lcmₘ (lm (lookup G i)) (lm (lookup G j)))
```

### 9.2 `RIGS.StrongBasis.Criterion`: Theorem C (4.3)

```agda
theoremC : All NonZero G → SCondition G → GClosed G → IsStrongBasis G
```

The proof follows the sketch of 4.3. It uses an induction on (δ, number of summands at δ), lexicographically, over representations of `f` given as term lists. Polynomial cofactors are first expanded into terms. Theorem C is never evaluated, because it is only used to refute, so its well-founded recursion needs no padding.

### 9.3 `RIGS.StrongBasis.Check`: checking a given list (M3)

```agda
checkGc : (G : Vec (Poly n) s) → Dec (GClosed G)
checkS  : (G : Vec (Poly n) s) → All NonZero G → Maybe (SCondition G)
          -- each S-polynomial is divided by G; remainder 0ₚ yields Rep via `bounded` and spoly-lm
check   : (G : Vec (Poly n) s) → Maybe (IsStrongBasis G)
memberGB : IsStrongBasis G → (p : Poly n) → Dec (p ∈⟨ G ⟩)
```

Optional, not needed by the interface: completeness of `checkS`. In a strong basis every S-polynomial top-reduces to `0ₚ` whichever reducers are chosen, so `IsStrongBasis G → checkS G _ ≡ just _`.

## 10. The algorithm (4.4): `RIGS.StrongBasis.Buchberger`

Elements carry their cofactor vectors over E as data: a basis element is a pair `(g , cs)` with `g ≡ comb cs E`.

```agda
insert : (h : Poly n × Vec (Poly n) k) → List (Poly n × Vec (Poly n) k) → List (Poly n × Vec (Poly n) k)
T1 : GClosed G → NonZero h → GClosed (insert h G)              -- one-pass lemma (4.4)

record StrongBasis (E : Vec (Poly n) k) : Set where
  field
    size      : ℕ
    basis     : Vec (Poly n) size
    cofactors : Vec (Vec (Poly n) k) size                  -- data (L1)
    equations : ∀ i → lookup basis i ≡ comb (lookup cofactors i) E
    embed     : ∀ j → lookup E j ≡ 0ₚ ⊎ Σ[ i ∈ Fin size ] lookup basis i ≡ lookup E j
    strong    : IsStrongBasis basis

basisFuel   : ℕ → (E : Vec (Poly n) k) → Maybe (StrongBasis E)   -- M4: correct by construction
strongBasis : (E : Vec (Poly n) k) → StrongBasis E                -- M5: total, no fuel
```

The loop re-examines all pairs in every round, as in 4.4. On exit, (S) holds because it is the exit test, (Gc) holds by T1, and Theorem C gives `strong`.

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

### 11.2 To do in M5: `RIGS.StrongBasis.Termination`

`d G m` is the gcd of `∣ lc g ∣` over the elements `g` of `G` with `lm g ∣ₘ m`, and `0` if there are none. It is computed by a fold.

```agda
d  : List (Poly n) → Mon n → ℕ
T2 : GClosed G → d G m ≢ 0 → Σ[ g ∈ G ] lm g ∣ₘ m × ∣ lc g ∣ ≡ d G m
T3 : GClosed G → NonZero r → (∀ g ∈ G → ¬ (lt g ∣ₜ lt r)) → ¬ (d G (lm r) ℕ.∣ ∣ lc r ∣)
T4 : m ∣ₘ m′ → d G m′ ℕ.∣ d G m
     G ⊆ G′  → d G′ m ℕ.∣ d G m
     r ∈ G   → d G (lm r) ℕ.∣ ∣ lc r ∣
```

The states are bases reached after at least one S-addition, each recording the remainder `r` added last and `e = gcd (d G⁻ (lm r)) ∣ lc r ∣`, where `G⁻` is the basis just before the addition. The label is `label s = e ∷ lm r : Vec ℕ (suc n)`. The transition `Step s′ s` is one S-addition. Its invariant (`GClosed`, `1 ≤ e`, `d (basis s) (lm r) ℕ.∣ e`) is kept in a refinement used only by the termination proof, never in the data the loop computes with.

```agda
T5 : ∀ s′ s → Plus Step s′ s → ≤ⁿ (suc n) (label s) (label s′) → ⊥
```

T5 is proved as in A4. I re-checked the argument and T1 to T4 in this session against the sketches of 4.4 and 4.5 and found no gap. The loop performs its first S-addition and then recurses on `dickson-wf-fast (suc n) Step label T5`.

### 11.3 Evaluation

Measured in M0 (`test/Test/AFEval.agda`, STATUS.md). Forcing an accessibility proof derived from `af-≤ⁿ 1` is cheap. One derived from `af-≤ⁿ 2` costs time that grows explosively with the length of the run: 6 steps take 0.1 s, 9 steps 0.4 s, 12 steps more than a minute, and 30 steps do not finish in 5 minutes. With `skip`, a 930-step run in two dimensions checks at once. A4 proposes a fuel loop with a well-founded fallback. This specification adopts the same idea on the proof side: the total loop recurses on `dickson-wf-fast`. Its first 10⁹ steps never force the AF derivation, it is a single loop with no fuel in its type, and its result is the same certified record (section 13, item 4). The same padding is applied to division (`wf` of the monomial order) and to `egcd`.

## 12. Tests

- `test/Test/Acceptance.agda`: every row of the table in brief section 8. Each "in" row is decided `yes` and its certificate's equation is checked; each "out" row is decided `no`. Certificates are not compared with the table's.
- M1 demonstration: the table's certificates checked by `solve` and fed to `sound` in an abstract `CommutativeRing`.
- M2 and M3: divisions by oracle-supplied bases, and refutations through `check` and `memberGB`.
- Differential tests: `tools/gen_tests.py` (to write) runs `tools/sgb_ref.py` on random instances and emits Agda test modules with the oracle's answers, which include the independent `lattice_member` decisions for number rings.
- L3: `test/Test/NatCoefficients.agda` instantiates sections 5 and 6 with ℕ and checks semiring identities into a `CommutativeSemiring`.
- `test/Test/AFEval*.agda`: evaluation of AF-derived proofs (done).
- Timings for the table at M4 and M5, recorded in STATUS.md.

## 13. Changes relative to the brief and the addendum

1. **Generators as vectors.** `E : Vec (Poly n) k`, and cofactors are `Vec (Poly n) k`, in place of `List`. The interface module will also offer the `List` form of brief section 5 as a thin wrapper.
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
12. **Division** (M2). It is stated with an explicit bound (`DivisionBelow`), and it does not require non-zero generators, which strengthens version 1. `lift` and the linearity lemmas of `comb` move to M3, where membership from a strong basis first needs them.

No theorem statement of the brief has been weakened.

## 14. Module plan

| Module | Content | Milestone |
|---|---|---|
| `RIGS.WellFounded.AlmostFull` | AF, intersection theorem, `af-≤ⁿ`, Dickson (sequence form) | M0, done |
| `RIGS.WellFounded.FromAF` | `wf-from-af`, `dickson-wf`, `skip`, `dickson-wf-fast` | M0, done |
| `RIGS.Coefficient` | `Coefficients` (3.1) | M1, done |
| `RIGS.Coefficient.Integer`, `RIGS.Coefficient.Natural` | the instances; the Euclidean facts of 3.2 in M2 | M1, done; M2 |
| `RIGS.Coefficient.Morphism` | `ℤ⟶`, `ℕ⟶` (6.2) | M1, done |
| `RIGS.Monomial`, `RIGS.Monomial.Order`, `RIGS.Monomial.Lex` | 4 | M1, done |
| `RIGS.Polynomial.Base` | 5.1 | M1, done |
| `RIGS.Polynomial.Sum` | sums over merges (5.1) | M1, done |
| `RIGS.Polynomial.Expr`, `RIGS.Polynomial.Eval` | 6.1 | M1, done |
| `RIGS.Ideal` | 7, except the linearity lemmas `comb-+`, `comb-·` (M2) | M1, done |
| `RIGS.Polynomial.Properties` | 5.2: `poly-ext`, `coeff-⊕`, the group laws (M2, done); the term action and `_*ₚ_` laws (M3) | M2, M3 |
| `RIGS.Reduction` | 8: `divide` (M2, done); `lift` (M3) | M2, M3 |
| `RIGS.StrongBasis.Base` | 9.1 | M2/M3 |
| `RIGS.StrongBasis.Criterion` | Theorem C | M3 |
| `RIGS.StrongBasis.Check` | 9.3 | M3 |
| `RIGS.StrongBasis.Buchberger` | `insert`, T1, `basisFuel` | M4 |
| `RIGS.StrongBasis.Termination` | T2 to T5, the instance of `dickson-wf-fast` | M5 |
| `RIGS.StrongBasis.Buchberger` (cont.) | total `strongBasis` | M5 |
| `RIGS.Solver` | brief section 5: certificate checker, `combine`, `sound`, `soundₑ` (M1, done); `_∈?⟨_⟩`, `strongBasis`, the `List` wrappers | M1 to M6 |
| `RIGS.Examples.GaussianIntegers`, `RIGS.Examples.ZSqrtMinus5` | README examples | M6 |
| `RIGS.Everything` | all modules | always |
