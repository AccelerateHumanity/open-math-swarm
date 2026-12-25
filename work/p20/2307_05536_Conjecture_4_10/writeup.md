> **Already settled elsewhere** (found in a second search; this replaces any statement below that no earlier solution is known).
> Conjecture 4.10 (every bounded uniformly separated set is l^1-bounded) was refuted by Eric Hou and Principia Math, 'The l^1-boundedness conjectures of Heil and Yu', preprint dated 31 Aug 2026, github.com/antoshashakov/Principia-Math-Solutions, mathdb/359102 (main theorem): the union of the standard and Fourier bases of C^(4^k) is uniformly separated and not even l^1-frame-bounded. (That preprint words Conjecture 4.10 the other way round, as the existence of such a set; the mathematical content is the same.) The statement and the key inequality were read. The argument in this folder was found independently, but must not be presented as the first.

# Conjecture 4.10 of "ℓ¹-Bounded Sets" is false

**Source.** C. Heil, P.-T. Yu, *ℓ¹-Bounded Sets*, arXiv:2307.05536v1, Conjecture 4.10.

**Definitions (from the paper).** H is a separable infinite-dimensional complex Hilbert space. A Riesz basis is the
image of an orthonormal basis under a bounded invertible operator of H onto H. M ⊆ H is ℓ¹-bounded if there is a Riesz
basis (e_n) with sup_{x∈M} Σ_n |⟨x,e_n⟩| < ∞.

**Conjecture.** If M ⊆ H is bounded and inf_{x≠y∈M} ‖x−y‖ ≠ 0, then M is ℓ¹-bounded.

**Verdict.** False, in every such H.

## Counterexample

Take an orthonormal family in H consisting of v_j (j ∈ ℕ) and u_{m,n} (m,n ∈ ℕ). Let S = {u_{m,n}}^⊥, a closed subspace
containing every v_j, and let (d_m) be dense in the closed unit ball of S. Put

    M = { d_m + u_{m,n} : m, n ∈ ℕ }.

*Bounded:* ‖d_m + u_{m,n}‖ ≤ 2.

*Separated:* for p ≠ q in ℕ×ℕ, ⟨u_p, (d+u_p) − (d'+u_q)⟩ = 1 since d, d' ⊥ u_p. By Cauchy–Schwarz the distance
is ≥ 1 (Pythagoras gives ≥ √2).

*Not ℓ¹-bounded:* suppose (f_k) is a Riesz basis with Σ_k |⟨x,f_k⟩| ≤ C on M. Let A > 0 be its lower frame bound.

1. Fix a finite K ⊂ ℕ and m. By Bessel's inequality ⟨u_{m,n}, f_k⟩ → 0 as n → ∞, so letting n → ∞ in
   Σ_{k∈K} |⟨d_m+u_{m,n}, f_k⟩| ≤ C gives Σ_{k∈K} |⟨d_m, f_k⟩| ≤ C. The left side is continuous in d_m and (d_m) is dense,
   so Σ_{k∈K} |⟨x,f_k⟩| ≤ C for all x in the unit ball of S.
2. Let P be the orthogonal projection onto S and g_k = P f_k. By the parallelogram law,
   max(‖a+b‖², ‖a−b‖²) ≥ ‖a‖²+‖b‖², so by induction on K there are signs ε_k with Σ_{k∈K} ‖g_k‖² ≤ ‖y‖², where
   y = Σ_{k∈K} ε_k g_k ∈ S. Also ‖y‖² = Σ ε_k ⟨y,g_k⟩ ≤ Σ_{k∈K} |⟨y,f_k⟩| ≤ C‖y‖ by step 1, so ‖y‖ ≤ C. Hence
   Σ_{k∈K} ‖g_k‖² ≤ C².
3. For each N, Bessel's inequality and ⟨v_j,g_k⟩ = ⟨v_j,f_k⟩ give
   Σ_{j<N} Σ_{k∈K} |⟨v_j,f_k⟩|² ≤ Σ_{k∈K} ‖g_k‖² ≤ C². Let K increase to ℕ: the left side tends to a number ≥ N·A.
   So N·A ≤ C² for every N, which is impossible. ∎

**Remark (frames).** Only the lower frame bound of (f_k) is used, so M is not even ℓ¹-frame-bounded. This remark is
proved by the argument above but is not part of the Lean statement.

**Remark.** Steps 2 and 3 replace the appeal to Corollary 4.9 of the paper, from which step 1 already gives a
contradiction, because the unit sphere of S is not ℓ¹-frame-bounded.

## Formal verification

`solution.lean` (Lean 4, Mathlib) contains the definitions, the conjecture as `Statement`, the theorem
`counterexample` (every separable infinite-dimensional complex Hilbert space has such an M, with distances ≥ 1), and
`solution : ¬ Statement`. Separation is expressed by Mathlib's `Set.einfsep`, the infimum of distances in [0,∞].

## What remains uncertain

The mathematics is checked by Lean. Priority is less certain: web and GitHub searches found no earlier solution, but
Zenodo, the Palomar registry and citation indexes could not be opened, some GitHub queries hit a rate limit, and the
published journal version of the paper was not seen (it may state the conjecture differently).

## References

- C. Heil, P.-T. Yu, *ℓ¹-Bounded Sets*, arXiv:2307.05536 (2023).
