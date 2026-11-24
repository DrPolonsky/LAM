# STATUS

Last updated 24 November 2026.

## Current milestone

**M0 (kickoff) is complete**, together with the A4 first task (port of the Dickson seed files). D1 to D6 were settled by the addendum, so checkpoint 0 is a report rather than a wait. The open questions below do not block M1. Next: M1, polynomials and the certificate checker.

## What is proved

A theorem counts as proved when its module type-checks under `--safe --cubical-compatible` with no postulates and no holes. `tools/check.sh` verifies this for every module.

| Module | Proved | Only tested | Behind fuel |
|---|---|---|---|
| `RIGS.WellFounded.AlmostFull` | `AF`, `af-mono`, `af-comap`, `af-good`, `af-≤`, `af-zero`, `af-one`, `af-two`, `af-∩`, `af-⊠`, `af-≤ⁿ`, `dickson`, `dickson₂` | n/a | n/a |
| `RIGS.WellFounded.FromAF` | `acc-from-af`, `wf-from-af`, `dickson-wf`, `skip`, `dickson-wf-fast` | n/a | n/a |

Nothing about polynomials exists yet. `SPEC.md` lists the statements to come.

Test modules (library `RIGS-test`):

- `Test.AFEval` defines two toy loops that recurse on accessibility proofs from `dickson-wf` and `dickson-wf-fast`.
- `Test.AFEvalCheck` checks their step counts by `refl`.

## Kickoff findings (section 3 of the brief)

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

## A4 first task: the Dickson seed files

1. `seed/Dickson.agda` type-checks: `--safe --without-K`, no warnings, 0.2 s, checked freshly from a copy without interface files.
2. `seed/DicksonWF.agda` type-checks unchanged in the same way (0.1 s). No repair was needed. Its header still says "NOT TYPE-CHECKED", which is out of date. I left the seed files as they are.
3. **Port:**
   - `RIGS.WellFounded.AlmostFull` and `RIGS.WellFounded.FromAF` are written over stdlib (ℕ, `_≤_`, `_⊎_`, `Σ`, `Acc`/`WellFounded`, `Star`) under `--safe --cubical-compatible`, with attribution in the headers. The proofs are the seed's.
   - Changes: universe levels are generalised; ℕᵏ is `Vec ℕ k` with `Pointwise _≤_`, the representation the monomials will use; the conclusions are stated as `WellFounded T`.
   - Two Agda-level fixes were needed. Level parameters of `AF` had to be explicit, because a generalised level became an index. Named implicit arguments had to follow telescope order.
4. **Outcome:** no critical issue. One serious finding, with a fix:

### Measurement: forcing AF-derived accessibility proofs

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
| 2026-11-24 | generators and cofactors as `Vec`; ℕᵏ as `Vec ℕ k`; generic layer over stdlib's ACR; padded accessibility for evaluation | SPEC 13, proposed |

## Open questions for you

1. **Old files in `claude/`.** The PaperExample4 package left these files here: `HANDOFF.md`, `NOTES.md`, `gb.py`, `gen_paper4.py`, `rigcheck.py`, `pairs*.md`, `singular_check.sing`, `PE4Test.agda`, `PE4Test.agdai`, `__pycache__/`, `fable-2026-11-23.md`. I have not touched or committed them.
   - A3 wants an export to be a copy of the folder, so they should eventually move elsewhere, for example to a sibling folder. That is your call.
   - Side effect: now that `RIGS.agda-lib` sits in `claude/`, Agda will treat `PE4Test.agda` as part of this library. It can no longer be checked as module `QADT.claude.PE4Test` from the repository root.
2. **SPEC 13, items 1 to 4**, are design changes I recommend; none weakens a statement. Item 4 replaces the fuel fallback of A4 with padding. Tell me if you want any of them reverted.
3. I committed the brief, the addendum and the two seed files with the M0 work, so that the history of `claude/` is self-contained. If you would rather keep them out of git, I will remove them from the index.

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
