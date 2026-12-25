# Closing Conjecture of arXiv:2301.06183: ill-posed as printed; the non-degenerate reading is false

**Source.** J. Cheshmavar, A. Dallaki, J. Baradaran, *On abstract results of operator representation of
frames in Hilbert spaces*, arXiv:2301.06183v1, unnumbered conjecture at the end of Section 2.

## Statement as printed

H is a separable Hilbert space, and E(H) is the set of T in B(H) such that {T^k phi}_{k>=0} is a frame for H
for some phi in H.

> **Conjecture.** Let T in E(H). The Hilbert space H can be decomposed into a direct sum of Hilbert spaces
> H = (+)_{n in N} H_n, where (i) T H_n is contained in H_n; (ii) for any n in N there exists phi_n in H_n
> such that {T^k phi_n}_{k>=0} is a frame for H_n.

The paper does not say whether the H_n may be zero, and proves nothing about the conjecture.

## Verdict

**Ill-posed.** The answer depends only on a convention that the paper leaves open.

1. *Zero summands allowed, nothing else required: trivially true.* Take H_0 = H and H_n = 0 for n >= 1.
   Zero spaces satisfy (ii) with phi_n = 0, since the frame inequalities read 0 <= 0 <= 0.
2. *All H_n nonzero, finite-dimensional H allowed: trivially false*, by dimension.
3. *At least two H_n nonzero (implied by "all nonzero"): false, also for infinite-dimensional H.*
   The unilateral shift is a counterexample.

Item 3 adds a clause to the printed text. It is not a refutation of the literal text, which item 1 makes true.

## Proof of item 3

Let H = l^2(N) with N = {0,1,2,...}, and S(x_0,x_1,...) = (0,x_0,x_1,...). Then S^k e_0 = e_k, so the orbit
of e_0 is an orthonormal basis, a frame with bounds A = B = 1. Hence S is in E(H). S is injective, and its
range is {z : z_0 = 0}.

**Theorem.** Let H = M + N, with M and N linear subspaces, M ∩ N = 0, SM ⊆ M and SN ⊆ N. Then M = 0 or N = 0.
(Neither closedness nor orthogonality is needed.)

*Step 1: if x_0 = 0 for all x in M, then M = 0.* We show x_n = 0 for all x in M by induction on n. The case
n = 0 is the hypothesis. Let x be in M. As x_0 = 0, x = Sy for some y = m + p with m in M, p in N. Then
Sp = x - Sm lies in M ∩ N = 0, so p = 0 and y = m is in M. So x_{n+1} = y_n = 0 by induction.
The same holds for N.

*Step 2.* Suppose M and N are both nonzero. By Step 1 there are x in M with x_0 ≠ 0 and y in N with y_0 ≠ 0.
The vector z = y_0 x - x_0 y has z_0 = 0, so z = Sw with w = m + p, m in M, p in N. Then
y_0 x - Sm = x_0 y + Sp lies in M ∩ N = 0, so y_0 x = Sm. The 0-th coordinate gives y_0 x_0 = 0,
a contradiction. ∎

**From two summands to countably many.** Let H be the Hilbert (orthogonal) direct sum of closed S-invariant
subspaces H_n, and let H_i, H_j be nonzero with i ≠ j. Put M = H_i and N = M^⊥. Then M + N = H, and N contains
H_j, so N ≠ 0. N is S-invariant: y in N is the convergent sum of its components y_k in H_k, with y_i = 0 because
<y_i, y> = |y_i|^2 = 0. So Sy is the sum of S y_k over k ≠ i. Each S y_k is in H_k ⊆ N, and N is closed.
This contradicts the theorem. Condition (ii) on the summands is not used. ∎

**Remark.** By Beurling's theorem, nonzero closed invariant subspaces of the shift on H^2 are θ_1 H^2 and θ_2 H^2,
and both contain θ_1 θ_2. This gives the same conclusion for closed subspaces. The proof above avoids it.

## Lean

`solution.lean` contains:
- `literal_reading_trivial`: item 1;
- `shift_indecomposable`: the theorem above;
- `solution : ¬ Statement`, where `Statement` is the conjecture for infinite-dimensional separable complex H
  **with the added clause** that at least two summands are nonzero. The docstring says so.

## Prior art and what remains uncertain

- The argument is elementary, and the indecomposability of the shift is classical. No novelty is claimed for it.
- Web searches by content and by title found no published answer to the conjecture. The local tracker and arXiv
  copies returned nothing. GitHub searches for the arXiv number and for "operator representation of frames" returned nothing. Zenodo, the Palomar registry and
  Semantic Scholar (citing papers) could not be opened, so they were not searched.
- What the authors meant is uncertain. A meaningful question would be which T in E(H) admit a
  non-trivial decomposition; this note does not answer it.

## References

- arXiv:2301.06183 (read in full).
- A. Beurling, *On two problems concerning linear transformations in Hilbert space*, Acta Math. 81 (1949)
  (cited from memory, for the remark only).
