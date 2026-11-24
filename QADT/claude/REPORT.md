# WP1 final report: a verified strong Gröbner basis solver over ℤ

24 November 2026. Milestones M0 to M6 are complete. The work is on branch `main` in twelve commits, from `006c72d` (the brief and seed files) to the M6 commit; none is pushed.

This report follows section 9 of the brief: the interface as implemented, the theorems proved, the deviations, the measurements, and what I did not verify. `STATUS.md` has the per-module detail, and `SPEC.md` (version 7) has the statements.

## 1. Summary

RIGS decides p ∈ ⟨E⟩ for p and E in ℤ[x₁,…,xₙ], inside Agda:

- **"In"** comes with cofactors and a proof of p = Σ cᵢ·qᵢ.
- **"Out"** comes with a proof of ¬ (p ∈⟨ E ⟩).

The decision rests on two proved results:

- **Correctness of the algorithm.** It is the algorithm of brief 4.4, formulation F1: strong Gröbner bases with S- and G-polynomials. Every element carries its cofactors as it is built, and Theorem C makes the result a strong basis.
- **Termination.** The measure of brief 4.5 is fully formalised (T1 to T5 of the addendum), with Dickson's lemma via almost-full relations.

So the decision is a total function with no fuel. Certificates are sound in every commutative ring, at any carrier, equality and universe levels (L2). Every module is `--safe --cubical-compatible`, and the library depends only on agda-stdlib v2.3.

## 2. The interface as implemented

Brief section 5 is realised twice, with the same content:

- `RIGS.Solver` uses vectors: `E : Vec (Poly n) k`, and one cofactor per generator holds by typing.
- `RIGS.Solver.List` uses lists, exactly as in the brief.

Both fix ℤ coefficients and the lexicographic order with x₁ largest.

| Name | Type (List form) | Defined in |
|---|---|---|
| `Poly n`, `_≟ₚ_` | canonical normal forms, decidable `≡` | `Polynomial/Base.agda` |
| `Expr n`, `normalise`, `reify` | syntax with `var`, literals, `:+`, `:*`, `:-`, `:-_`, `:^` | `Polynomial/Expr.agda` |
| `comb` | `List (Poly n) → List (Poly n) → Poly n` | `Solver/List.agda` |
| `_∈⟨_⟩` | record: `cofactors : List (Poly n)`, `equation : p ≡ comb cofactors E` | `Solver/List.agda` |
| `check`, `certify` | the certificate checker, by normalisation | `Solver/List.agda`, `Ideal.agda` |
| `∈-0`, `∈-gen`, `∈-+`, `∈--`, `∈-·` | closure of ⟨E⟩ | `Solver/List.agda`, `StrongBasis/Lift.agda` |
| `_∈?⟨_⟩` | `(p : Poly n) (E : List (Poly n)) → Dec (p ∈⟨ E ⟩)` | `Solver/List.agda:143`, `StrongBasis/Buchberger.agda:492` |
| `strongBasis` | `(E : List (Poly n)) → StrongBasis E` | `Solver/List.agda:137`, `StrongBasis/Buchberger.agda:479` |
| `StrongBasis` | record: `basis`, `cofactors`, `equations`, `embed`, `strong` | `StrongBasis/Buchberger.agda` |
| `decide` | `StrongBasis E → (p : Poly n) → Dec (p ∈⟨ E ⟩)` | `StrongBasis/Buchberger.agda:357` |
| `⟦_⟧`, `⟦_⟧ₑ` | evaluation into any `CommutativeRing c ℓ` | `Polynomial/Eval.agda` |
| `combine` | `(m : p ∈⟨ E ⟩) → ∀ ρ → ⟦ p ⟧ ρ ≈ Σᵢ ⟦ cᵢ ⟧ ρ * ⟦ qᵢ ⟧ ρ` | `Solver/List.agda:184`, `Ideal.agda:83` |
| `sound` | `p ∈⟨ E ⟩ → ∀ ρ → (∀ {q} → q ∈ E → ⟦ q ⟧ ρ ≈ 0#) → ⟦ p ⟧ ρ ≈ 0#` | `Solver/List.agda:188`, `Ideal.agda:100` |
| `soundₑ` | the same for expressions | `Solver/List.agda:192`, `Solver.agda:80` |
| `solve` | identities of expressions in any commutative ring or semiring | `Polynomial/Eval.agda:247` |

Paths are under `src/RIGS/`. The README shows one worked call (5 ∈ (2 + i) in ℤ[i]) and the ℤ[√−5] example. In that example, 2 ∈ 𝔭² with cofactors (1, −1, 1, −1). The refutation of 1 + √−5 ∈ 𝔭² goes through the strong basis [x² + 5, 4, 2x + 2, x² + 2x + 1, 6, 2]. The examples are `RIGS.Examples.ZSqrtMinus5` and `RIGS.Examples.GaussianIntegers`, and they pin these values by `refl`.

## 3. Theorems proved

Everything below is proved: the module type-checks under `--safe --cubical-compatible`, with no postulates and no holes. Nothing is behind fuel, and nothing is merely checked at run time. File names are under `src/RIGS/`.

**L1 to L3, semantics.**
- `Ideal.agda`: `certify` (soundness of the checker); in `Semantics`, `combine` and `sound`, in any almost-commutative ring through a coefficient morphism.
- `Solver.agda`, `Solver/List.agda`: `combine`, `sound`, `soundₑ` for every `CommutativeRing c ℓ` (L2).
- `Polynomial/Eval.agda`: evaluation is a homomorphism (`⟦+⟧`, `⟦*⟧`, `⟦-⟧`, `⟦·⟧`); `normalise-sound`, `reify-sound`, `solve`. These are generic in the coefficients (L3) and checked with ℕ in `Test.NatCoefficients`.
- `Coefficient/Morphism.agda`: ℕ → semiring and ℤ → ring are morphisms.

**Coefficients and monomials.**
- `Coefficient/Integer.agda`: `egcd` with `bezout`, `gcd∣ˡ`, `gcd∣ʳ`, `gcd-greatest`, `gcd≢0`, `bezout-unit`, `exquo-correct`.
- `Monomial.agda`: the monoid laws, cancellation, divisibility, `lcm-least`.
- `Monomial/Lex.agda`: `lex n : MonomialOrder n`, a strict total order, well-founded (`<ₗ-wellFounded`), compatible with multiplication, with 1 least.

**Polynomials.**
- `Polynomial/Base.agda`: every operation preserves canonicity.
- `Polynomial/Properties.agda`: `poly-ext` (extensionality), `coeff-⊕`, the commutative monoid and group laws of `+ₚ`, the term action as a module (`·ₚ-+`, `·ₚ-assoc`, `·ₚ-distribʳ`, `·ₚ-identity`, `·ₚ-neg`), `*ₚ-+ˡ`, `termₚ-*`, and `lt-char` (the leading term read off from coefficients).

**Division, brief 4.2.** `Reduction.agda:205` `divide : Division G p`. It is total, for any G, and returns steps with p ≡ Σ steps + r. Every step has height ≤ lm p, and r is 0 or irreducible.

**Theorem C, brief 4.3.**
- `StrongBasis/GPoly.agda:329`: `theoremC : AllNonZero G → SCondition G → GClosed G → IsStrongBasis G`, with the brief's statement.
- It composes `StrongBasis/Criterion.agda:383` `theoremC′` (from (S) and G-representations) with `StrongBasis/GPoly.agda:207` `gcondition` (G-representations from (S) and (Gc)).

**Checking a given basis, and membership from it.**
- `StrongBasis/Check.agda`: `certify-basis` (sound by Theorem C); `memberG?`, which decides p ∈⟨ G ⟩ for a strong G; `transfer` and `refute`, from G to E along an embedding.
- `StrongBasis/Lift.agda`: `∈-trans` (⟨G⟩ ⊆ ⟨E⟩ when G has cofactors over E), and the closure lemmas.

**The algorithm, brief 4.4.**
- `StrongBasis/Buchberger.agda`: the elements carry cofactors (`unitE`, `gpolyE`, `spolyE`, `remE`), each correct by construction.
- `T1` (line 270): `insert` keeps a list G-closed. Also `insert-nonzero` and `insert-embeds`.
- `strongBasis`: total, its result certified.
- `decide` and `_∈?⟨_⟩`.

**The one-pass lemma.** `StrongBasis/Closed.agda`: `gpoly-lt` (lt (gpoly f g) ≡ tpair f g when the gcd is non-zero), and `OnePass.one-pass`, the combinatorial core of T1.

**Termination, brief 4.5 and addendum A4.**
- `StrongBasis/Termination.agda`: `d` with `d-∣` and `d-greatest`; `T2` (142); `T3` (147); T4 as `d-mono`, `d-⊆`, `d-∈`; `T5` (201); `wf : WellFounded Step` (232).
- `WellFounded/AlmostFull.agda`: `af-∩`, `af-≤ⁿ`, `dickson`.
- `WellFounded/FromAF.agda`: `wf-from-af`, `dickson-wf`, `skip`, `dickson-wf-fast`. These are ports of the seed files, with their proofs.

**A check on the brief's sketches.** The brief asked me to validate its proof sketches, and in particular the termination measure of 4.5, which it had not seen in the literature. The formal proofs of T1 to T5 and of Theorem C follow the sketches of 4.3 to 4.5 and A4, and found no gap.

## 4. Deviations

**Decisions D1 to D6** are as ruled in the addendum (A2):
- stdlib;
- formulation F1;
- ℤ only, with its arithmetic in one module;
- lex, with its properties isolated behind `MonomialOrder`;
- termination by the route of A4;
- root module `RIGS`, branch `main`.

**From the brief.** None weakens a statement of the brief.
1. **Generators as vectors**, with the brief's `List` form as a wrapper (`RIGS.Solver.List`).
2. **The module layout differs from brief section 6.**
   - `WellFounded/Dickson` is split into `AlmostFull` and `FromAF`, as A4 asked.
   - There are additional modules `StrongBasis/Base`, `Steps`, `GPoly`, `Check`, `Lift`, `Closed` and `Termination`.
3. **No fuel-bounded algorithm in the final library.** `basisFuel` existed in M4 and was retired at M5 with your approval.
4. **Evaluation uses padded accessibility** (`skip`), not A4's fuel loop with a well-founded fallback. The guarantees are the same, with one loop.
5. **No ring structure on `Poly`**: only the group laws, the term action and left-linearity of `_*ₚ_` are proved. The brief advised as much. It leaves the stretch goal, the quotient ring witnessing non-membership, out of reach for now.
6. **Pair selection.** The loop takes the first failing pair in index order, and the oracle the smallest lcm. The bases differ from the oracle's. For the table, ours have (3, 8, 3, 6, 7, 5, 4, 9) elements against the oracle's (3, 5, 3, 6, 7, 7, 4, 11). Both are certified strong bases.

**From SPEC.md.** Version 1 was the kickoff. Items 8 to 24 of SPEC section 13 record every later change, with its milestone. The main ones:
- integral-domain coefficients;
- `Term` as a data type;
- division with an explicit bound and without a `NonZero` hypothesis (a strengthening);
- heights in place of `lm (t ·ₚ g)`;
- Theorem C in two parts, with the brief's statement;
- `lift` through step lists, so (t·p)·q = t·(p·q) is not needed;
- G-closedness stated for lists, so T1 is proved in list form (same content);
- the invariant carried by the step relation;
- the `comb` linearity lemmas replaced by step-list lemmas, with the closure lemmas proved from those.

## 5. Measurements

All timings are wall-clock on this machine, by evaluation in Agda 2.8.0.2's type checker. Where loading is included, it is about 3.7 s.

| What | Time |
|---|---|
| Cold build of the library (30 modules, 5,656 lines) | 29.6 s |
| Cold build of all tests | 30.9 s |
| Oracle self-test (2,400 differential queries, termination audit of 284 instances) | 10.3 s |
| The table of brief section 8, 8 rows and 19 queries, by `strongBasis` (`Test.Decide`) | 4.5 to 4.7 s in total; each row 0.05 to 0.25 s on top of loading |
| The same with M4's fuel-bounded loop, rebuilt and timed in the same conditions | 4.4 to 4.6 s |
| 20 random number-ring instances, 80 queries, against the oracle's lattice method (`Test.DecideRandom`) | 16.9 to 17.0 s (M4's loop: 19.2 s) |
| The table through the `List` interface, plus the closure checks (`Test.Interface`) | 4.7 s |
| Certifying the oracle's 8 bases, up to 11 elements, and the 8 refutations (`Test.Refutation`, M3) | 4.5 s |
| M0: forcing an unpadded `dickson-wf 2` proof | 12 steps 71 to 77 s; 30 steps did not finish in 5 minutes |
| M0: the padded `dickson-wf-fast 2` | 930 steps in 1.5 s |

So the termination proof costs nothing at run time, and the instances of the brief are decided in well under a second each. No compiled runner was needed.

## 6. What I did not verify

- **The oracle is untrusted.** `tools/sgb_ref.py` and its 2,400-query agreement with the lattice method are a Python computation. In this library its answers are test data only. Every test checks the data against the Agda development, never the other way round.
- **Correctness for other orders and coefficient rings is not instantiated.** The proofs use the order only through `MonomialOrder`, and only `lex` is provided. The termination measure is written for ℤ (TODO, item 4).
- **Completeness of `basis-ok?`**, that every strong basis passes the check, is not proved. It is not needed for correctness.
- **The converse of `sound`** is not formalised: that non-membership is witnessed by a ring, namely the quotient ℤ[X]/⟨E⟩. Non-membership is proved as `¬ (p ∈⟨ E ⟩)` only.
- **Performance beyond the tests' scale was not measured.** That includes the sizes of the cofactors the algorithm carries, and any compiled runner; MAlonzo was not tried.
- **Builds were not repeated on a fresh clone.** `tools/setup.sh` was run once, at M0. Only Agda 2.8.0.2 was used.
- **The Agda internal error** found in M3 is not reported upstream. The minimal reproduction is parked, as agreed (TODO, item 4).
- **The bridge to the parent repository**, outside WP1, was not attempted. H1 was settled by experiment (TODO, item 3).

## 7. Engineering findings

These are recorded in `STATUS.md` and in the sources, and may be useful for phase 2.

- **Forcing AF-derived accessibility proofs is exponential.** Padding them with `skip` removes the cost.
- **Implicit arguments that Agda must solve through a `gcd` term** make it unfold the Euclidean algorithm symbolically, and a check then takes minutes. Explicit arguments fix this.
- **`with` over large computed terms** made checks take minutes: a field of a division result, or the pair search. Matching on values passed as arguments, and case analysis on `Dec` arguments, fix this.
- **An internal error in Agda 2.8.0.2** (`__IMPOSSIBLE__`, `Substitute/Class.hs:296`) comes from a `with` on a zero test next to an irrelevant field. A `Dec` argument avoids it.
- **A definition without a type signature** does not insert a trailing implicit proof. So a certificate given without a signature is never checked, and the tests give every certificate a signature.

## 8. Next

`TODO.md` lists phase 2. For each item it says what this library already provides and what is missing:
- balanced certificates;
- the kernel;
- the bridge;
- engineering;
- an optional second termination proof.
