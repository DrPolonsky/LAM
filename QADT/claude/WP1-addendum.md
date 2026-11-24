
## Addendum, 23 November 2026: rulings, corrections and the termination plan

This addendum was written after the brief. Where the two differ, the addendum wins.

### A1. Corrections

- `thesis.tex` is the thesis of Ben Lenox, my student and coauthor. It is not mine, as the second paragraph of this brief says. Cite it as his.
- Section 10 says that every formalisation takes coefficients in a field. One does not: A. Maletzky reports a verified Buchberger algorithm for Buchberger's reduction rings in Theorema (arXiv:1602.04339, arXiv:1604.08736), with ℤ and polynomial rings over a reduction ring among the instances. Theorema is not a constructive type theory, and I know of no type-theoretic development over ℤ.
- Section 4 says the termination measure should be checked before you rely on it. It has since been re-derived step by step (A4). It is the classical ascending chain of leading-term ideals in combinatorial form; Lemma 2.22 of Perdry and Schuster (2014) is the published analogue for weak bases in one variable. It is still unformalised.

### A2. Decisions

D1 to D6 are settled. Checkpoint 0 can be skipped unless operator guidance is needed.

| | Ruling |
|---|---|
| D1 Foundation | agda-stdlib. Not the parent's prelude and not a home-made one. Option (b) under H1 is off the table. |
| D2 Formulation | F1. Kickoff step 5 is no longer needed for this choice. |
| D3 Coefficients | ℤ only, with the arithmetic facts collected in one small module, as described. |
| D4 Monomial order | Lexicographic, with the properties used isolated, as described. |
| D5 Termination | Required, by the route of A4. |
| Section 4.7 | Stands as written. |
| D6 Names and branch | Name of root module is RIGS. Branch: main |

### A3. A self-contained library

I expect to export this package as a stand-alone repository and tool. It starts inside this repository only so that its target context, `Iso` and `≃⟦_⟧`, is in view.

- No module under `claude/` imports a module of the parent repository. The parent's files are reading matter: they show the shape that L1 to L3 must fit. The library depends on agda-stdlib and on nothing else.
- State L2 against stdlib's structures (`CommutativeRing`, `CommutativeSemiring`, the solver's `AlmostCommutativeRing`). The instance at (ADT, `Iso`) will be built later and outside this library.
- H1 therefore gates nothing here. Kickoff step 4 is optional. If you run the experiment, record the result under item 3 of `TODO.md`.
- All modules sit under one root prefix, chosen to suit a stand-alone tool and not tied to this repository. Nothing in the sources, the `.agda-lib`, the tests or the tools refers to a path outside `claude/`. Exporting must amount to copying the folder and, if I wish, renaming the prefix.
- Write `README.md` for a reader who has never seen this repository.

### A4. Termination

The mathematics of 4.5 is unchanged. This section fixes how to realise it and replaces the plan for M5.

Two files are in `claude/seed/`. If they are missing, ask me.

- `Dickson.agda`: self-contained, `--safe --without-K`, no standard library. It defines almost-full relations after Vytiniotis, Coquand and Wahlstedt and proves `af-≤ⁿ : ∀ k → AF (≤ⁿ k)` by way of the intersection theorem `af-∩`. Its final theorem `dickson` is the sequence form, which is not what the loop needs.
- `DicksonWF.agda`: a draft from the planning session. From `af-≤ⁿ` it derives the form the loop needs:

      wf-from-af : AF R → (∀ x y → Plus T x y → R y x → ⊥) → ∀ y → Acc T y

      dickson-wf : (k : ℕ) {S : Set} (T : Rel S) (ℓ : S → ℕ ^ k)
                 → (∀ s′ s → Plus T s′ s → ≤ⁿ k (ℓ s) (ℓ s′) → ⊥)
                 → ∀ s → Acc T s

  `T x y` reads "x is the state after y". The proof is an induction on the AF derivation, generalised to the states reachable from y. It is Lemma `wf_from_af` of their section 3.1.

**First task, during M0 or alongside M1.** It needs no polynomials and removes the main risk of M5.

1. Confirm that `Dickson.agda` type-checks.
2. Make `DicksonWF.agda` type-check, repairing it where needed.
3. Port both into the library over stdlib (its ℕ and ≤, sums, products, `Acc`, the closure types) and under the library's flags. I expect that a `--cubical-compatible` module cannot import one that is only `--without-K`, which is one more reason to port and not to import. Keep the attribution in the module headers.
4. Report the outcome, and if any critical issues come up, stop at checkpoint 0.

**What remains for M5** is the hypothesis of `dickson-wf`. With d_G as in 4.5, prove:

- **T1.** `insert` preserves G-closedness. This is the one-pass lemma of 4.4.
- **T2.** If G is G-closed and d_G(m) ≠ 0, some g ∈ G has lm(g) | m and lc(g) = ±d_G(m).
- **T3.** If G is G-closed and r ≠ 0 has a leading term that no lt(g) strongly divides, then d_G(lm r) does not divide lc(r).
- **T4.** d_G(m′) | d_G(m) when m | m′. d_G′(m) | d_G(m) when G′ extends G. d_G(lm r) | lc(r) when r ∈ G.
- **T5.** Take as states the bases reached after at least one S-addition, each with the label (α, e) of the remainder r added last: x^α = lm(r), and e = gcd(d_G(lm r), lc r) ≥ 1 with G the basis just before that addition. The invariant of a state is that its basis is G-closed and that d of its basis at lm(r) divides e. Claim: if s′ is reached from s by one or more S-additions, then not both α_s ≤ α_s′ componentwise and e_s ≤ e_s′.

Proof of T5. Let G″ be the basis just before the last S-addition on the way to s′, and r′ the remainder added there, so that x^α_s′ = lm(r′). Suppose x^α_s divides lm(r′). By T4 and the invariant at s, d_G″(lm r′) divides d_G″(x^α_s), which divides d of the basis of s at x^α_s, which divides e_s. So d_G″(lm r′) is non-zero and at most e_s. By T3, applied to the G-closed basis G″, e_s′ = gcd(d_G″(lm r′), lc r′) is a proper divisor of d_G″(lm r′). Hence e_s′ < e_s. The invariant at s′ follows from T1 and T4.

Then `dickson-wf (n + 1)` makes the S-addition relation well-founded and the loop recurses on accessibility. Its first S-addition happens before that recursion starts. T1 to T5 use the monomial order only through leading terms, so they hold for any admissible order. Keep the invariant in the transition relation, or in a refinement type used only by the termination proof, and out of the data the algorithm computes with.

**Evaluation.** The accessibility proof is built from an AF derivation that passes through the intersection theorem, so forcing it inside the type checker may be slow. Measure it. If it is slow, let the total function run the fuel loop of M4 on a large literal and fall back to the well-founded loop only if the fuel runs out. Both branches return the same certified record, so nothing else changes.

**Module plan.** Replace `WellFounded/Dickson` by `WellFounded/AlmostFull` (the port of `Dickson.agda`), `WellFounded/FromAF` (`wf-from-af`, `dickson-wf`) and `StrongBasis/Termination` (T2 to T5; T1 belongs with `insert`).

**Row M5 of section 7** becomes: T1 to T5, the instance of `dickson-wf`, the total `strongBasis` and `_∈?⟨_⟩`. Demonstration and checkpoint are as before.

### A5. Tools

"No installs" is relaxed inside `claude/`. There you may install, build and run what the work needs: a Python virtual environment for the oracle, a pinned copy of agda-stdlib, build directories, a compiled runner, scripts. Keep generated and vendored material out of git with a `.gitignore` in `claude/`.

Outside `claude/` nothing changes: no installs and no configuration, `~/.agda` included, without asking. If stdlib has to be vendored, point Agda at it from inside `claude/`, with a library file passed on the command line or with `AGDA_DIR`, so that its interface files are written inside `claude/` as well.

The rules on write scope, on Agda's own writes and on git stand as written.

### A6. Additions to section 10 and to `TODO.md`

Further reading. None of it is required.

- J. Berger and H. Schwichtenberg, "A bound for Dickson's lemma", Logical Methods in Computer Science 13(3:30), 2017. An explicit bound for two functions, in sequence form. The direct extension of their method to three functions fails.
- S. Berardi, G. Buriola and P. Schuster, "A general constructive form of Higman's lemma", CSL 2024. An inductive notion of well quasi-order phrased with bars and closed under products.
- D. Larchey-Wendling, "Bar inductive predicates for constructive algebra in Rocq", 2025. A mechanised Hilbert basis theorem for an inductive notion of Noetherian ring.
- S. Simpson, "Ordinal numbers and the Hilbert basis theorem", Journal of Symbolic Logic 53 (1988). Over RCA₀ the basis theorem for countable fields is equivalent to the well-ordering of ω^ω. It explains why `af-≤ⁿ` is proved by an induction on k whose hypothesis is itself an AF derivation.

`TODO.md`, item 5: an optional second termination proof, without labels and without Dickson's lemma. The map m ↦ d_G(m) is an element of the n-fold "star" of the poset (ℕ, divisibility, 0 on top), in the sense of section 1.1 of Perdry and Schuster (2014), and every S-addition makes it strictly smaller. Their Theorem 1.1 holds for accessibility: if E has a decidable order and an accessible strict part, so has E⋆, because s ↦ (lim s, stab s, s₀, …, s_{stab s − 1}) is strictly increasing into a lexicographic sum of copies of E and ℕ. This proof sketch comes from the planning session and is unchecked. The argument does not depend on the monomial order and would carry over to other coefficient rings.
