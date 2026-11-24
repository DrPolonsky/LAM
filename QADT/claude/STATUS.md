# STATUS

Last updated 24 November 2026 (M1).

## Current milestone

**M1 is complete** (24 November 2026): polynomials, normal forms, evaluation into any commutative ring and any commutative semiring, `normalise` sound, and the certificate checker. Next: **M2**, strong top-reduction and division. It starts with `RIGS.Polynomial.Properties` (SPEC 5.2), which M1 did not need (SPEC 13, item 11).

## What is proved

A theorem counts as proved when its module type-checks under `--safe --cubical-compatible` with no postulates and no holes. `tools/check.sh` verifies this for every module. Nothing is behind fuel.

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
| `RIGS.Solver` | the ℤ/lex instance; `combine`, `sound`, `soundₑ` for every `CommutativeRing c ℓ` |

Not yet written: `RIGS.Polynomial.Properties` (SPEC 5.2), the linearity lemmas of `RIGS.Ideal`, and everything from section 8 of SPEC on.

## Tests (library `RIGS-test`)

| Module | What it checks |
|---|---|
| `Test.PolyCompute` | normal forms by `refl`: (x+1)(x−1), (x+y)³, x − x |
| `Test.Certificates` | **M1 demonstration.** All 11 "in" certificates of the table in brief section 8 are accepted by the checker, which Agda evaluates when it solves the implicit proof in `certify`. One wrong certificate is rejected (`isYes … ≡ false`). `soundₑ` turns rows 1, 4 and 8a into theorems about an arbitrary commutative ring. |
| `Test.NatCoefficients` | L3: with ℕ coefficients, `solve` proves (x+y)² = x²+2xy+y² and (1+x)³ = 1+3x+3x²+x³ in an arbitrary commutative semiring |
| `Test.AFEval`, `Test.AFEvalCheck` | evaluation of accessibility proofs from `dickson-wf` and `dickson-wf-fast` (M0) |

A pitfall found while writing the demonstration: a definition without a type signature, such as `c = accept r`, leaves the trailing implicit proof un-inserted, so the check never runs. The test therefore gives every certificate a signature. It was also confirmed that a wrong certificate with a signature fails to type-check.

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

## Open questions for you

None at present. Resolved on 24 November 2026:

- The PaperExample4 files were moved out of `claude/` by you.
- SPEC 13, items 1 to 7, are approved.
- The brief, the addendum and the seed files stay in git.

## How to build and test

```sh
cd QADT/claude                 # this folder; any working directory works for the scripts
tools/setup.sh                 # once: fetch agda-stdlib v2.3 into vendor/ (checks SHA-256)
tools/check.sh                 # library, flag check, tests, oracle (about 15 s warm)
tools/agda src/RIGS/Everything.agda     # library only, from this folder
(cd test && ../tools/agda Everything.agda)   # tests only, from test/
python3 tools/sgb_ref.py       # oracle
tools/bench_af.sh 4 30 30      # one evaluation benchmark (see tools/bench_af.sh)
```

The first build checks the needed part of stdlib, about 20 s. Warm builds take seconds.
