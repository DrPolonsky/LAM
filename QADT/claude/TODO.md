# TODO: deferred work

Nothing here is part of WP1. Items 1 to 4 are seeded from the brief (section 11), item 5 and the reading list from the addendum (A6). At the end of WP1 (M6) each item says what the library already provides for it and what is missing.

1. **Phase 2a, balanced certificates.** Split every polynomial as f = f⁺ − f⁻, with f⁺ and f⁻ having coefficients in ℕ. Then p = Σ cᵢ·qᵢ gives the identity

       p⁺ + Σ (cᵢ⁺·qᵢ⁻ + cᵢ⁻·qᵢ⁺)  =  p⁻ + Σ (cᵢ⁺·qᵢ⁺ + cᵢ⁻·qᵢ⁻)

   in ℕ[X], hence in every commutative semiring. Under hypotheses qᵢ⁺ ≈ qᵢ⁻ it gives p⁺ + s ≈ p⁻ + s for an explicit s.
   - *Available:* the ℕ instance of the coefficient interface (`RIGS.Coefficient.Natural`); normal forms, evaluation and `solve` into any commutative semiring (L3, `Test.NatCoefficients`); integer certificates from `_∈?⟨_⟩`.
   - *Missing:* the split as a function on normal forms, with ⟦f⟧ = ⟦f⁺⟧ − ⟦f⁻⟧ in rings and f = f⁺ − f⁻ over ℤ. For one certificate at a time, the ℕ identity can be checked by normalising both sides over ℕ and comparing with `_≟ₚ_`, as the checker of `RIGS.Ideal` does over ℤ; that needs no new theory. A proof for every certificate needs more, either the commutative-ring laws of `_*ₚ_` (SPEC 13, item 6) or a coefficient map ℕ → ℤ shown to commute with the operations on normal forms and to be injective.
2. **Phase 2b, the kernel.** The ring structure on the high elements of ℕ[X]/E with `Iso` as equality, the homomorphism from ℤ[X]/E, and cancellation of s.
3. **Bridge to the parent repository.** Resolve H1, then instantiate at (ADT, `Iso`) and at (Set, bijection), then handle `fix≃` and `μ≃`.
   - **H1 result (24 November 2026, Agda 2.8.0.2).** Duplicate builtin bindings are still rejected (`DuplicateBuiltinBinding`). This holds for NATURAL, EQUALITY and LIST, both when the two bindings are imported directly and when each arrives through a different intermediate module (`experiments/H1/`). So no single Agda program can contain both this library (stdlib, hence `Agda.Builtin.*`) and the parent prelude as it stands. The bridge needs option (a), in which the parent prelude re-exports `Agda.Builtin` types (outside WP1's write scope), or option (c), a copy of the needed parent modules over the builtins. Option (b) is ruled out by A2.
   - Note for the instance: (ADT V, `Iso`) has exactly the fields of stdlib's `IsCommutativeSemiring` (equivalence, binary congruences, semiring laws), and (Set, `_≃_`) is a `CommutativeSemiring 1 0`.
   - The library depends only on agda-stdlib v2.3 (A3), so the bridge is one module on the other side that builds these bundles and applies `sound`.
4. **Engineering.**
   - A work-list algorithm with carried evidence, in place of re-examining all pairs in every round. A representation with respect to a prefix of G stays valid for G, so the evidence for processed pairs can be kept as data.
   - Pair-elimination criteria with proofs. Note Aichinger's counterexample to Lichtblau (2012), Theorem 11.
   - Reduced bases and canonical remainders.
   - Other monomial orders, through `MonomialOrder` (SPEC 4.2). Theorem C and T1 to T5 use the order only through leading terms and the interface, so only the instances are missing.
   - Other Euclidean domains, by reproducing the interface of `RIGS.Coefficient.Integer`. Caution: the termination measure labels each S-addition with e ∈ ℕ and uses that a proper divisor of a non-zero integer has smaller absolute value (T5). For k[t] a proper divisor has smaller degree, so labelling with the degree of e should work in the same way. This is unchecked, and `RIGS.StrongBasis.Termination` is written for ℤ.
   - A compiled runner (MAlonzo; GHC 9.14.1 is present, cabal is not). Not needed at the scale of the tests (STATUS.md, measurements).
   - The cofactors the algorithm carries are not reduced, and their size on larger inputs was not measured. Reducing them, or recomputing them at the end, may matter before a compiled runner does.
   - Completeness of `basis-ok?`: every strong Gröbner basis passes the check (SPEC 9.3). Optional.
   - **Agda bug report (parked, 24 November 2026).** Agda 2.8.0.2 reports an internal error, `__IMPOSSIBLE__` at `src/full/Agda/TypeChecking/Substitute/Class.hs:296:44`. The trigger was a `with`-clause on the zero test `c ≟ 0#` in the definition of `termₚ`, and in its lemma `termₚ-*`, in `RIGS.Polynomial.Properties`, next to the irrelevant canonicity field of `Poly`. Defining the function through a `Dec` argument avoids it, and that is the code in the library. A minimal standalone reproduction for the Agda issue tracker is still to be made.
   - The quotient ring ℤ[X]/⟨E⟩ as a setoid ring witnessing non-membership. This is the brief's stretch goal. It needs ring laws for `_*ₚ_` that WP1 does not prove (SPEC 13, item 6). It would also show L2 at a ring whose equality is not `≡`.

5. **Optional second termination proof**, without labels and without Dickson's lemma. The map m ↦ d_G(m) is an element of the n-fold "star" of the poset (ℕ, divisibility, 0 on top), in the sense of section 1.1 of Perdry and Schuster (2014), and every S-addition makes it strictly smaller. Their Theorem 1.1 holds for accessibility: if E has a decidable order and an accessible strict part, so has E⋆, because s ↦ (lim s, stab s, s₀, …, s_{stab s − 1}) is strictly increasing into a lexicographic sum of copies of E and ℕ. The sketch comes from the planning session and is unchecked. The argument does not depend on the monomial order and would carry over to other coefficient rings. WP1 already proves the ingredients on the d_G side: `d-mono`, `d-⊆`, `d-∈` and T3 in `RIGS.StrongBasis.Termination`.

## Further reading (A6, none required)

- J. Berger and H. Schwichtenberg, "A bound for Dickson's lemma", LMCS 13(3:30), 2017.
- S. Berardi, G. Buriola and P. Schuster, "A general constructive form of Higman's lemma", CSL 2024.
- D. Larchey-Wendling, "Bar inductive predicates for constructive algebra in Rocq", 2025.
- S. Simpson, "Ordinal numbers and the Hilbert basis theorem", JSL 53 (1988).
- A. Maletzky, verified Buchberger for reduction rings in Theorema (arXiv:1602.04339, arXiv:1604.08736).
