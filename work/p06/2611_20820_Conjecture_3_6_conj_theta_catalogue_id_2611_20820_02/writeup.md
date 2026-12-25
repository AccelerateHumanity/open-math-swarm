# theta(VR(I_n; r)) = 2^r: already settled through Conjecture 5.9

**Source.** S. Selvaraja, *Collapsibility of Vietoris-Rips complexes of hypercube graphs in codimension two*, arXiv:2611.20820v1, Conjecture 3.6.

**Statement.** For all integers n, r with n >= r+1 >= 2, theta(VR(I_n; r)) = 2^r. Here theta(X) = 0 for a simplex X, and otherwise theta(X) is the minimum of max{theta(X \ v), 1 + theta(lk(X, v))} over the vertices v of X that are not cone points.

**Verdict: already solved (as an immediate corollary).** The AFTD project (Wang, Yang, Xing, Yu, Li, arXiv:2612.25922) published a proof of Conjecture 5.9 of the source, dated 1 December 2026. The source itself states, in Section 5.7, that Conjecture 5.9 implies Conjecture 3.6. AFTD states Conjectures 5.9 and 1.1; in the files we searched we found no explicit statement about theta. We claim no priority for the argument below.

## What was already published

Repository https://github.com/rainwangphy/aftd (read at commit f8c30ef9), directory `lean/AFTD/Kb/Tcs`:

- `HammingSkewGeneralBound.lean`: binary case of the Gao-Zhao theorem (arXiv:2607.17261, Theorem 2.2), at most 2^(r+1) pairs.
- `HammingCloseSkewBoundOfGeneralSkewBound.lean`: the doubling argument, the same one as in our brief.
- `Op1859CloseSkewBound.lean`: Conjecture 5.9 without extra hypotheses, for all n > r >= 1.
- `ShuklaHypercubeRipsCollapsibility.lean`: Shukla's Conjecture 1.1, C(VR(I_n; r)) = 2^r.

The posts OP-1858 and OP-1859 there are dated 2026-12-01, and the git history first shows these files in a commit of that date. We read the statements and the short proofs. We did not compile the repository. A text search of the relevant files found no `sorry`, `axiom`, `admit` or `native_decide`.

## How the theta statement follows

*Upper bound.* Call (v_i, w_i), i = 1..k, a close-skew system if d(v_i, v_j) <= r for all i, j, d(w_i, v_i) > r for all i, and d(w_i, v_j) <= r for j < i. By Conjecture 5.9 (proved: list the pairs, then the swapped pairs in reverse order, and apply Gao-Zhao to get 2k <= 2^(r+1)), k <= 2^r.

Claim: let W be a set of points of F_2^n such that every close-skew system with all points in W has at most d pairs. Then theta(VR(W; r)) <= d. Induct on |W|.

- If W has diameter at most r, the complex is a simplex and theta = 0.
- Otherwise take a, b in W with d(a, b) > r. Then a is a vertex and not a cone point. The deletion of a is VR(W \ {a}; r), so its theta is at most d by induction. The link of a is VR(N; r), where N is the set of x in W \ {a} with d(x, a) <= r. Putting (a, b) in front of a close-skew system in N gives a close-skew system in W: the new first point a is close to all the old v_i and w_i, and nothing is required of b beyond d(a, b) > r. So systems in N have at most d - 1 pairs (and d >= 1), and theta(link) <= d - 1 by induction. The recursion at the vertex a gives theta(VR(W; r)) <= d.

With W = F_2^n and d = 2^r this gives theta <= 2^r. The source obtains the same from theta <= d' (Theorem 2.13) and Lemma 5.1.

*Lower bound.* This is Theorem 3.2 of the source: on an (r+1)-dimensional coordinate subcube the complex is the boundary of a 2^r-dimensional cross-polytope, so 2^r <= L <= C <= theta. The inequality C <= theta is the known fact (F1) there.

## What remains uncertain

- arXiv:2612.25922 itself was not readable here (not in the bulk copy); only search extracts and the project's repository were seen.
- We did not recompile the AFTD proofs. The reduction above and the Gao-Zhao proof were checked by reading.
- GitHub issue search was rate-limited; Zenodo, Palomar and Semantic Scholar could not be opened.
- We found no Lean formalization of the theta statement itself, and made none.

## References

arXiv:2611.20820; arXiv:2607.17261; arXiv:2612.25922; https://github.com/rainwangphy/aftd (OP-1858, OP-1859).
