# TODO: deferred work

Not part of WP1 unless noted. Items 1 to 4 are seeded from the brief (section 11), and item 5 and the reading list from the addendum (A6).

1. **Phase 2a, balanced certificates.** Split every polynomial as f = f⁺ − f⁻, with f⁺ and f⁻ having coefficients in ℕ. Then p = Σ cᵢ·qᵢ gives the identity

       p⁺ + Σ (cᵢ⁺·qᵢ⁻ + cᵢ⁻·qᵢ⁺)  =  p⁻ + Σ (cᵢ⁺·qᵢ⁺ + cᵢ⁻·qᵢ⁻)

   in ℕ[X], hence in every commutative semiring. Under hypotheses qᵢ⁺ ≈ qᵢ⁻ it gives p⁺ + s ≈ p⁻ + s for an explicit s. This needs the ℕ-coefficient instance of L3 (SPEC 3.1, 6.2) and a semiring identity checker (SPEC 6.1, `solve`).

2. **Phase 2b, the kernel.** The ring structure on the high elements of ℕ[X]/E with `Iso` as equality, the homomorphism from ℤ[X]/E, and cancellation of s.

3. **Bridge to the parent repository.** Resolve H1, then instantiate at (ADT, `Iso`) and at (Set, bijection), then handle `fix≃` and `μ≃`.
   - **H1 result (24 November 2026, Agda 2.8.0.2).** Duplicate builtin bindings are still rejected (`DuplicateBuiltinBinding`). This holds for NATURAL, EQUALITY and LIST, both when the two bindings are imported directly and when each arrives through a different intermediate module (`experiments/H1/`). So no single Agda program can contain both this library (stdlib, hence `Agda.Builtin.*`) and the parent prelude as it stands. The bridge needs option (a), in which the parent prelude re-exports `Agda.Builtin` types (outside WP1's write scope), or option (c), a copy of the needed parent modules over the builtins. Option (b) is ruled out by A2.
   - Note for the instance: (ADT V, `Iso`) has exactly the fields of stdlib's `IsCommutativeSemiring` (equivalence, binary congruences, semiring laws), and (Set, `_≃_`) is a `CommutativeSemiring 1 0`.

4. **Engineering.**
   - A work-list algorithm with carried evidence.
   - Pair-elimination criteria with proofs. Note Aichinger's counterexample to Lichtblau (2012), Theorem 11.
   - Reduced bases and canonical remainders.
   - Other monomial orders, through `MonomialOrder` (SPEC 4.2).
   - Other Euclidean domains, by reproducing the interface of `RIGS.Coefficient.Integer`.
   - A compiled runner (MAlonzo; GHC 9.14.1 is present, cabal is not).
   - **Agda bug report (parked, 24 November 2026).** Agda 2.8.0.2 reports an internal error, `__IMPOSSIBLE__` at `src/full/Agda/TypeChecking/Substitute/Class.hs:296:44`. The trigger was a `with`-clause on the zero test `c ≟ 0#` in the definition of `termₚ`, and in its lemma `termₚ-*`, in `RIGS.Polynomial.Properties`, next to the irrelevant canonicity field of `Poly`. Defining the function through a `Dec` argument avoids it, and that is the code in the library. A minimal standalone reproduction for the Agda issue tracker is still to be made.
   - The quotient ring ℤ[X]/⟨E⟩ as a setoid ring witnessing non-membership. This is the brief's stretch goal; it needs ring laws for `_*ₚ_` that WP1 does not prove (SPEC 13, item 6).

5. **Optional second termination proof**, without labels and without Dickson's lemma. The map m ↦ d_G(m) is an element of the n-fold "star" of the poset (ℕ, divisibility, 0 on top), in the sense of section 1.1 of Perdry and Schuster (2014), and every S-addition makes it strictly smaller. Their Theorem 1.1 holds for accessibility: if E has a decidable order and an accessible strict part, so has E⋆, because s ↦ (lim s, stab s, s₀, …, s_{stab s − 1}) is strictly increasing into a lexicographic sum of copies of E and ℕ. The sketch comes from the planning session and is unchecked. The argument does not depend on the monomial order and would carry over to other coefficient rings.

## Further reading (A6, none required)

- J. Berger and H. Schwichtenberg, "A bound for Dickson's lemma", LMCS 13(3:30), 2017.
- S. Berardi, G. Buriola and P. Schuster, "A general constructive form of Higman's lemma", CSL 2024.
- D. Larchey-Wendling, "Bar inductive predicates for constructive algebra in Rocq", 2025.
- S. Simpson, "Ordinal numbers and the Hilbert basis theorem", JSL 53 (1988).
- A. Maletzky, verified Buchberger for reduction rings in Theorema (arXiv:1602.04339, arXiv:1604.08736).
