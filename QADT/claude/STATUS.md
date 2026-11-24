# STATUS

Last updated 24 November 2026 (M6, end of WP1).

## Current milestone

**M6 is complete** (24 November 2026), and with it WP1. The work for M6:
- the interface of brief section 5 with lists (`RIGS.Solver.List`);
- the closure lemmas of ⟨E⟩;
- the examples (`RIGS.Examples.ZSqrtMinus5`, `RIGS.Examples.GaussianIntegers`);
- `README.md`, the final report `REPORT.md`, and `TODO.md` revised for phase 2.

M5 (checkpoint 2) was approved the same day, and `basisFuel` is retired.

## What is proved

A theorem counts as proved when its module type-checks under `--safe --cubical-compatible` with no postulates and no holes. `tools/check.sh` verifies this for every module. Nothing is behind fuel, and nothing is only checked at run time.

| Module | Proved |
|---|---|
| `RIGS.WellFounded.AlmostFull` | `AF`, `af-mono`, `af-comap`, `af-good`, `af-≤`, `af-zero`, `af-one`, `af-two`, `af-∩`, `af-⊠`, `af-≤ⁿ`, `dickson`, `dickson₂` |
| `RIGS.WellFounded.FromAF` | `acc-from-af`, `wf-from-af`, `dickson-wf`, `skip`, `dickson-wf-fast` |
| `RIGS.Coefficient` (+ `.Integer`, `.Natural`) | the coefficient record; ℤ and ℕ are instances |
| `RIGS.Coefficient.Morphism` | `ℕ⟶ S`: ℕ → any commutative semiring, a semiring morphism (`fromℕ-+`, `fromℕ-*`); `ℤ⟶ R`: ℤ → any commutative ring, a ring morphism (`fromℤ-+`, `fromℤ-*`, `fromℤ-neg`, `fromℤ-⊖`) |
| `RIGS.Monomial` | commutative monoid laws of `_·ₘ_`, cancellation, `∣ₘ` reflexive and transitive, `∣ₘ-·ₘ`, `·ₘ-/ₘ`, `/ₘ-correct` |
| `RIGS.Monomial.Order` | the interface; derived `·-monoʳ`, `∣⇒≤` |
| `RIGS.Monomial.Lex` | lex is a strict total order, well-founded (`<ₗ-wellFounded`), compatible with `_·ₘ_`, with `1ₘ` least: `lex n : MonomialOrder n` |
| `RIGS.Polynomial.Base` | the operations preserve canonicity: `⊕-canon`, `negate-canon`, `scale-canon`, `⊙-canon`, `⊛-canon`, `conᵣ-canon`, `varᵣ-canon`; decidable equality `_≟ₚ_` |
| `RIGS.Polynomial.Sum` | `sum-⊕`: a coefficient-linear map summed over a merge, in any setoid commutative monoid |
| `RIGS.Polynomial.Eval` | in any ACR, through any coefficient morphism: `⟦+⟧`, `⟦-⟧`, `⟦·⟧`, `⟦*⟧`, `⟦con⟧`, `⟦var⟧`, `normalise-sound`, `reify-sound`, `solve` |
| `RIGS.Ideal` | `certify` (certificate from a successful check); `⟦comb⟧`, `combine`, `sound` in any ACR |
| `RIGS.Polynomial.Properties` | `canon?` (canonicity is decidable), `coeff-above`, `coeff-head`, `ext` and `poly-ext` (extensionality), `coeff-⊕`; the commutative monoid laws of `_+ₚ_`; with ring coefficients `coeff-negate`, `+ₚ-inverseʳ`, `+ₚ-cancel` |
| `RIGS.Reduction` | `divide G p : Division G p`, total, by well-founded recursion on `lm` (padded). The result carries `p ≡ Σ steps + remainder`, the height of each step ≤ lm p, and either a zero remainder or one whose leading term no `lt G[k]` strongly divides. There is no hypothesis on `G`. Also `step-terms` (the subtracted multiple has exactly the leading term of `f`) and `cancel-canon` (what is left lies below it). |
| `RIGS.Coefficient.Integer` | `exquo-correct`; the extended Euclidean algorithm `egcd` with `bezout`, `gcd∣ˡ`, `gcd∣ʳ`, `gcd-greatest`, `gcd≢0`, `bezout-unit` |
| `RIGS.Monomial` (M3 additions) | `∣ₘ-split`, `∣ₘ-join`, `/ₘ-/ₘ`, `/ₘ-·ₘ-/ₘ`, `lcm-∣ˡ`, `lcm-∣ʳ`, `lcm-least` |
| `RIGS.Polynomial.Properties` (M3 additions) | the term action coefficientwise (`act`, `coeff-⊙`); the module laws `·ₚ-+`, `·ₚ-assoc`, `·ₚ-distribʳ`, `·ₚ-zeroˡ`, `·ₚ-zeroʳ`, `·ₚ-neg`; `*ₚ-+ˡ`; `termₚ-*`; `-ₚ-+`, `+ₚ-cancelˡ` |
| `RIGS.StrongBasis.Base` | definitions of SPEC 9.1; step-list algebra: `sumSteps-++`, `sumSteps-scale`, `hd-scale`, `expand-comb` (cofactors as steps), `spoly-steps`, `gpoly-steps` |
| `RIGS.StrongBasis.Steps` | `sum-below`, `lt-top`, `lt-g∣`, `maxhd` with its bounds, `split`, `clean` with `clean-sum` |
| `RIGS.StrongBasis.Criterion` | **`theoremC′`**: AllNonZero, (S) and GCondition imply the strong property; with the pair identity `c₁gᵢ + c₂gⱼ = λσ·gpoly + κσ·spoly` |
| `RIGS.StrongBasis.GPoly` | **`gcondition`**: (S) and (Gc) give G-representations; **`theoremC`**: `AllNonZero G → SCondition G → GClosed G → IsStrongBasis G`, the brief's Theorem C |
| `RIGS.StrongBasis.Lift` | `lift-sum` (substituting representations over E into steps over G), `∈-trans` (⟨G⟩ ⊆ ⟨E⟩ when G has cofactors over E) |
| `RIGS.StrongBasis.Buchberger` | elements carrying cofactors over E with their equations: `unitE`, `lin`, `gpolyE`, `spolyE`, `remE`, all correct by construction; `insert` (4.4); **`T1`**: `insert` keeps a list G-closed (from `one-pass`, `insert-kind`, `pass-hit`), and `insert-nonzero`, `insert-embeds`; **`strongBasis : StrongBasis E`**, total, with no fuel, recursing on `wf`, its result certified (cofactor equations, embedding of E, strong property by Theorem C); `decide : StrongBasis E → (p : Poly n) → Dec (p ∈⟨ E ⟩)`; **`_∈?⟨_⟩ : (p : Poly n) (E : Vec (Poly n) k) → Dec (p ∈⟨ E ⟩)`** |
| `RIGS.StrongBasis.Closed` (M5) | G-closedness of lists (`Div`, `Closed`); **`gpoly-lt`**: `lt (gpoly f g) ≡ tpair f g` when gcd (lc f) (lc g) ≠ 0; the gcd·lcm term algebra (`tpairₜ-comm`, `tpairₜ-left`, `tpairₜ-3`, `tpairₜ-4`); **`one-pass`**, the combinatorial core of T1 |
| `RIGS.StrongBasis.Termination` (M5) | `d` with `d-∣` and `d-greatest`; **T2**, **T3**, **T4** (`d-mono`, `d-⊆`, `d-∈`) for G-closed lists; states, `LabelOK`, `Step`; **T5**: no label along a run is componentwise below a later one; **`wf : WellFounded Step`** (`dickson-wf-fast (suc n)`) |
| `RIGS.Polynomial.Properties` (M5 additions) | `coeff-lm`, `coeff-gt`, `lt-char` (a non-zero coefficient with only zeros above it is the leading term), `coeff-+ₚ`, `coeff-·ₚ`, `coeff-·ₚ-top`, `coeff-·ₚ-gt` |
| `RIGS.StrongBasis.Check` | `spoly-below`, `divide-below`, `scondition`; the decisions `allNonZero?`, `gclosed?`, `s?`, `basis-ok?`; `certify-basis` (sound by Theorem C); `memberG?` (decides `p ∈⟨ G ⟩` for a strong G, with cofactors or a refutation); `embedding?`, `transfer`, `refute` |
| `RIGS.Solver` | the ℤ/lex instance; `strongBasis`, `decide`, `_∈?⟨_⟩`; the closure lemmas; `combine`, `sound`, `soundₑ` for every `CommutativeRing c ℓ` |
| `RIGS.Solver.List` (M6) | the same with lists, as in brief section 5: `comb`, `_∈⟨_⟩`, `check`, `certify`, `_∈?⟨_⟩`, `strongBasis`, `decide`, `∈-0`, `∈-gen`, `∈-+`, `∈--`, `∈-·`, `combine`, `sound`, `soundₑ`; `toVec` and `fromVec` convert certificates |
| `RIGS.StrongBasis.Lift` (M6 additions) | closure of ⟨E⟩: `∈-0`, `∈-gen`, `∈-+`, `∈--`, `∈-·`, through representations as steps |
| `RIGS.Examples.ZSqrtMinus5`, `RIGS.Examples.GaussianIntegers` (M6) | the README examples as theorems: 2 ∈ 𝔭² with the cofactors pinned by `refl`, 1 + √−5 ∉ 𝔭², the strong basis of 𝔭², and soundness in every commutative ring; 5, 1 + 3i ∈ (2 + i), 3 ∉ (2 + i) |

Not written, and outside WP1's requirements (see `TODO.md`):
- completeness of `basis-ok?`, which is optional;
- the quotient ring witnessing non-membership, the brief's stretch goal.

What is only tested, not proved: that the oracle's data (bases, answers) are right; the tests check the data, not the other way round. Nothing about the particular basis `strongBasis` returns is claimed beyond its record (for instance not minimality, and not agreement with the oracle's basis, which it does not match; SPEC 13, item 19).

`*-·ˡ` turned out to be unnecessary (SPEC 13, item 18).

## Tests (library `RIGS-test`)

| Module | What it checks |
|---|---|
| `Test.PolyCompute` | normal forms by `refl`: (x+1)(x−1), (x+y)³, x − x |
| `Test.Certificates` | **M1 demonstration.** All 11 "in" certificates of the table in brief section 8 are accepted by the checker, which Agda evaluates when it solves the implicit proof in `certify`. One wrong certificate is rejected (`isYes … ≡ false`). `soundₑ` turns rows 1, 4 and 8a into theorems about an arbitrary commutative ring. |
| `Test.Division` | **M2 demonstration.** For the 8 acceptance cases, the 47 cofactor certificates of the oracle's bases are all accepted. Dividing the 19 queries by those bases leaves remainder 0 for exactly the 11 "in" answers. A false expectation is caught. |
| `Test.DivisionRandom` | Differential: 20 random number-ring instances (`gen_tests.py --random 20 --seed 20261124`). All cofactor certificates are accepted, and all 80 division answers (49 in, 31 out) agree with the oracle's `lattice_member`, which uses no Gröbner theory. |
| `Test.Refutation` | **M3 demonstration.** All 8 oracle bases are certified strong Gröbner bases by `certify-basis` (non-zero, G-closed, every S-polynomial divides to 0, then Theorem C). The 8 "out" answers of the table are proved as theorems `¬ (p ∈⟨ E ⟩)`: 3 and 1 in ℤ[i]/(2+i); 3 and 1 in 𝔭 ⊂ ℤ[√−5]; 1+√−5 in 𝔭² and in (3); 1+i in (√2) ⊂ ℤ[i,√2]; x−1 in the two-variable case. Several "in" answers are found in ⟨G⟩. Not vacuous: `basis-ok?` rejects the generators of case 1 on their own, and a modified basis fails to type-check. |
| `Test.Decide` | **M4 and M5 demonstration.** For all 8 cases of the table, `strongBasis` (no fuel) computes a strong basis, and `decide` answers all 19 queries as the table says. A false expectation is caught. Two answers are stated as theorems through `_∈?⟨_⟩`, from the algorithm's own output: `2 ∈ 𝔭²` with cofactors, and `1 + √−5 ∉ 𝔭²`. |
| `Test.DecideRandom` | Differential: the whole procedure on the 20 random number-ring instances; all 80 answers agree with the oracle's `lattice_member` |
| `Test.Interface` | **M6.** The table decided through the `List` interface. Certificates composed with `∈-+`, `∈-·`, `∈--` and `∈-gen` are accepted by `check`, and a wrong claim with the same cofactors is rejected. |
| `Test.Arithmetic` | `egcd`, `gcd`, Bézout and `exquo` compute by `refl` |
| `Test.Oracle.*` | data generated by `tools/gen_tests.py` from the oracle (untrusted; the tests check it) |
| `Test.NatCoefficients` | L3: with ℕ coefficients, `solve` proves (x+y)² = x²+2xy+y² and (1+x)³ = 1+3x+3x²+x³ in an arbitrary commutative semiring |
| `Test.AFEval`, `Test.AFEvalCheck` | evaluation of accessibility proofs from `dickson-wf` and `dickson-wf-fast` (M0) |

A pitfall found while writing the demonstration: a definition without a type signature, such as `c = accept r`, leaves the trailing implicit proof un-inserted, so the check never runs. The test therefore gives every certificate a signature. It was also confirmed that a wrong certificate with a signature fails to type-check.

## Measurements (M6)

- Cold builds: the library takes 29.6 s (30 modules, 5,656 lines). The tests take 30.9 s and the oracle 10.3 s, so `tools/check.sh` takes 71 s in all.
- `Test.Interface` takes 4.7 s. Each example module takes about 4 s, including loading.
- The final report, `REPORT.md`, collects the measurements of all milestones.

## Measurements (M5)

For comparison, the M4 commit (`7bdebf5`) was rebuilt in `_build/m4` and timed in the same conditions, two runs each:

| | M4, `basisFuel` (fuel 50) | M5, `strongBasis` (no fuel) |
|---|---|---|
| `Test.Decide` (8 rows, 19 queries, 2 theorems) | 4.4 to 4.6 s | 4.5 to 4.7 s |
| `Test.DecideRandom` (20 instances, 80 queries) | 19.2 s | 16.9 to 17.0 s |

- Per row (one module per case, `agrees caseN ≡ true`): loading takes 3.7 s, and each row adds 0.05 to 0.25 s. Case 8 is the most expensive.
- So the padded accessibility proof costs nothing measurable, as M0 predicted, and A4's fuel-with-fallback was not needed (SPEC 11.3).
- Cold builds: the library 29.1 s, the tests 29.8 s, the oracle 10.4 s. `RIGS.StrongBasis.Buchberger` takes about 8 s, and `Closed` and `Termination` take about 3 s each.

The engineering lessons of M3 and M4 held. Agda could not infer implicit arguments through `tpair` (a `gcd` term), and giving them explicitly fixed it at once. The tests of `insert` and of `d` are `Dec` arguments rather than with-clauses.

## Measurements (M4)

Timings for the table (brief section 8), decided by `basisFuel` and `decide`:
- Loading `Test.Decide`'s dependencies takes 3.9 s.
- Checking each case's `agrees caseN ≡ true` separately takes 3.9 to 4.1 s in total, so each row costs at most 0.2 s on top of loading. That includes case 8, two variables with a 9-element basis.
- The whole module, with all 8 rows, the non-vacuity check and the two theorems, takes 4.6 s, so about 0.7 s of computation.
- The random differential test (`Test.DecideRandom`, 20 instances, 80 queries) takes 28 s, including reading the data module.

The algorithm is fast enough by `refl` at this scale, so no compiled runner is needed yet.

Engineering finding: a `with` over the pair search in the loop again made checking take minutes. Using the search result as a value fixed it, the same remedy as in M3.

## Measurements (M3)

- Cold build of the library: 26 s. Cold build of all tests: about 29 s, of which `Test.DivisionRandom` takes 13 s.
- `Test.Refutation`: 4.5 s for certifying 8 bases (up to 11 elements, so up to 110 S-polynomial divisions and 1,331 divisibility tests for G-closedness) and 8 refutations. So the check of oracle bases is fast enough by `refl`.
- Engineering findings, all worked around in the sources:
  - Agda 2.8.0.2 reports an internal error (`__IMPOSSIBLE__` at `Substitute/Class.hs:296`) on a `with`-clause over `c ≟ 0` next to the irrelevant canonicity field (`termₚ`). Defining the function through a `Dec` argument avoids it.
  - Uninferred implicit arguments whose solution involves `gcd` make Agda unfold the extended Euclidean algorithm symbolically, and a check then takes minutes. Explicit arguments fix this.
  - A `with` over a field of `divide G p` is equally slow. Matching on the division record passed as a value fixes it.

## Measurements (M2)

- `Test.Division`: 3.0 s, including about 2 s of loading. That covers 19 divisions by bases of 3 to 11 elements and 47 certificate checks.
- `Test.DivisionRandom`: 17 s, of which reading the 1,947-line data module is the larger part. That covers 80 divisions and the cofactor checks.
- So division by the oracle's bases is fast enough to evaluate by `refl` at this scale.

## Measurements (M1)

Cold builds, with stdlib already built: the library takes 5.0 s, the tests 4.0 s. Per test module, including about 2 s of loading: `Test.Certificates` (11 certificates and 3 soundness theorems) 2.9 s, `Test.PolyCompute` 2.5 s, `Test.NatCoefficients` 2.7 s. `tools/check.sh` takes about 16 s warm, 10 s of it the oracle.

## History: M0

### Kickoff findings (section 3 of the brief)

1. **Environment.**
   - Agda 2.8.0.2 at `/opt/homebrew/bin/agda`.
   - GHC 9.14.1 and stack are present, cabal is not. A MAlonzo build has not been tried; it is not needed before a compiled runner is wanted.
   - Python 3.15.0 with sympy 1.14.0, so no virtual environment was needed.
   - agda-stdlib: `~/.agda/libraries` and `~/.agda/defaults` register a 2019 development copy (`v1.1-50-g61cdd279`, "1.2-dev") as `standard-library`; it will not work with Agda 2.8. `~/.agda/agda-stdlib-2.3` holds v2.3 under the name `standard-library-2.3`. It is listed only in `libraries-2.8.0`, which Agda 2.8.0.2 does not read, and its interface files are built for 2.8.0 only. Using it in place would write `_build/2.8.0.2` into `~/.agda`.
   - So v2.3 is vendored: the official tarball (SHA-256 `407286af…3fa3012`) is unpacked under `vendor/` by `tools/setup.sh`. It is byte-identical to `~/.agda/agda-stdlib-2.3/src` (`diff -rq`); only one file's mtime differs.
   - All Agda output goes under `claude/`. I confirmed that nothing in `~/.agda` or the parent tree was modified.
2. **Reading.** Done: `QADT/ADT-Isomorphisms.agda`, `QADT/Isomorphisms.agda`, `QADT/ADTs.agda`, `Logic.agda`, `Datatypes.agda`, and B. Lenox's thesis, chapters "First-order Equational Theories and Their Models" and "Isomorphisms of Algebraic Data Types" (high polynomials; Gröbner bases and division). Points relevant to the design:
   - `_≃_` is `Set → Set → Set`, so (Set, `_≃_`) is a `CommutativeSemiring 1 0` in stdlib's terms.
   - `Iso` provides `refl≃`, `symm≃`, `tran≃`, the binary congruences `∧≃` and `∨≃`, and the laws assoc, comm, id, distrL, distrR and annih. These are the data of stdlib's `IsCommutativeSemiring` for (ADT V, `Iso`), with `≈ = Iso`, a type family with explicit proofs.
3. **Oracle.** `tools/sgb_ref.py` is Appendix A verbatim, and every assertion passes. All 8 acceptance rows agree with the table in brief section 8. The differential test against `lattice_member` agrees on 2,400 queries (1,850 members, 550 non-members). The termination audit covered 284 random instances (16 skipped on budget) with 820 S-additions, longest 19, and claims (a), (b), (c) held throughout. Run time is about 10 s.
4. **H1, settled by experiment** (`experiments/H1/`). Agda 2.8.0.2 rejects two bindings of one builtin in one program with `DuplicateBuiltinBinding`. This holds for NATURAL, EQUALITY and LIST, for a direct import of both modules, and for the transitive case where each binding arrives through a different intermediate module. It holds for two home-made types and for a home-made type against `Agda.Builtin.*`. Recorded in `TODO.md`, item 3. By A3 it gates nothing in this package.
5. **Prior art.** Not needed for D2 (A2: F1).
6. **`SPEC.md`** has been written. D1 to D6 are as ruled in A2.

### A4 first task: the Dickson seed files

1. `seed/Dickson.agda` type-checks: `--safe --without-K`, no warnings, 0.2 s, checked freshly from a copy without interface files.
2. `seed/DicksonWF.agda` type-checks unchanged in the same way (0.1 s). No repair was needed. Its header said "NOT TYPE-CHECKED"; with your permission it now records the check, and the code is unchanged.
3. **Port:**
   - `RIGS.WellFounded.AlmostFull` and `RIGS.WellFounded.FromAF` are written over stdlib (ℕ, `_≤_`, `_⊎_`, `Σ`, `Acc`/`WellFounded`, `Star`) under `--safe --cubical-compatible`, with attribution in the headers. The proofs are the seed's.
   - Changes: universe levels are generalised; ℕᵏ is `Vec ℕ k` with `Pointwise _≤_`, the representation the monomials will use; the conclusions are stated as `WellFounded T`.
   - Two Agda-level fixes were needed. Level parameters of `AF` had to be explicit, because a generalised level became an index. Named implicit arguments had to follow telescope order.
4. **Outcome:** no critical issue. One serious finding, with a fix:

#### Measurement: forcing AF-derived accessibility proofs

Toy loops in `Test.AFEval`, timed with `tools/bench_af.sh`. Times are wall-clock for one `refl` test and include about 1.5 s of loading.

| Proof | Run | Steps | Time |
|---|---|---|---|
| `dickson-wf 1` | countdown from n | n = 2 … 1000 | 1.5 to 2.4 s |
| `dickson-wf 2` | (N, A) = (1,1), (1,2), (2,1), (2,2) | 2 to 6 | 1.5 to 1.6 s |
| `dickson-wf 2` | (3,2), (2,3), (4,2) | 8, 9, 10 | 1.5, 1.9, 2.6 s |
| `dickson-wf 2` | (2,4), (3,3) | 12, 12 | 71 s, 77 s |
| `dickson-wf 2` | (5,5) | 30 | > 300 s (stopped) |
| `dickson-wf-fast 2` | (3,3), (9,9), (30,30) | 12, 90, 930 | 1.5 s each |
| `dickson-wf-fast 1` | countdown from 1000 | 1000 | 1.5 s |

So forcing a proof that passes through the intersection theorem is infeasible already at 12 steps in two dimensions. Padding with `skip` (stdlib's `<-wellFounded-fast` trick) removes the cost entirely. SPEC 11.3 proposes the padded proof as the realisation of A4's evaluation clause, in place of a fuel loop with fallback.

## Decisions

| Date | Decision | Source |
|---|---|---|
| 2026-11-23 | D1 stdlib, D2 F1, D3 ℤ in one module, D4 lex with isolated properties, D5 termination required (route of A4), D6 root `RIGS`, branch `main` | addendum A2 |
| 2026-11-24 | stdlib v2.3 vendored under `vendor/`, builds through `tools/agda` | this session (A5) |
| 2026-11-24 | generators and cofactors as `Vec`; ℕᵏ as `Vec ℕ k`; generic layer over stdlib's ACR; padded accessibility for evaluation (SPEC 13) | proposed by me, approved by you the same day |
| 2026-11-24 | M1 refinements, SPEC 13 items 8 to 11: integral-domain coefficients, `Term` as a data type, `RIGS.Solver` from M1 with literal overloading, `Properties` moved to M2 | mine; none weakens a statement |
| 2026-11-24 | M2, SPEC 13 item 12: division with an explicit bound and without the `NonZero` hypothesis (a strengthening); `lift` moved to M3 | mine |
| 2026-11-24 | M3, SPEC 13 items 13 to 16: heights in Rep and division; Theorem C as `theoremC′` ∘ `gcondition` (statement as in the brief); membership certificates over E via `lift` moved to M4; arithmetic names | mine; none weakens a statement |
| 2026-11-24 | M4, SPEC 13 items 17 to 19: exit checks in `basisFuel` until T1; `lift` via step lists, so `*-·ˡ` is dropped; first-failing-pair selection | mine |
| 2026-11-24 | M5, SPEC 13 items 20 to 23: G-closedness stated for lists (T1 in list form, same content); the invariant carried by the step relation; `basisFuel` removed in favour of `strongBasis`; supporting lemmas | mine; none weakens a statement |
| 2026-11-24 | M5 approved; `basisFuel` retired | you |
| 2026-11-24 | M6, SPEC 13 item 24: `comb` linearity lemmas replaced by step-list lemmas; closure lemmas and `RIGS.Solver.List` added | mine |

## Open questions for you

None. WP1 is complete and waits for your final review. Earlier items are settled: M5 is approved, `basisFuel` is retired, and the Agda internal error stays on record with its minimal reproduction parked (TODO, item 4).

## How to build and test

```sh
cd QADT/claude                 # this folder; any working directory works for the scripts
tools/setup.sh                 # once: fetch agda-stdlib v2.3 into vendor/ (checks SHA-256)
tools/check.sh                 # library, flag check, tests, oracle (about 15 s warm, 71 s cold)
tools/agda src/RIGS/Everything.agda     # library only, from this folder
(cd test && ../tools/agda Everything.agda)   # tests only, from test/
python3 tools/sgb_ref.py       # oracle
python3 tools/gen_tests.py --random 20 --seed 20261124   # regenerate test/Test/Oracle/*.agda (deterministic)
tools/bench_af.sh 4 30 30      # one evaluation benchmark (see tools/bench_af.sh)
```

The first build checks the needed part of stdlib, about 20 s. Warm builds take seconds.
