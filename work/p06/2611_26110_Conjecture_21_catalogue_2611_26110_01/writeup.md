# Conjecture 21 of arXiv:2611.26110: NV(Koz(n;0,d)) is weakly increasing in d

**Source.** J. Snellman, *Hilbert functions over the exterior algebra and f-vectors in higher rank III: Lattice points of the Kozlov polytope*, arXiv:2611.26110v1, Conjecture 21.

**Verdict.** The conjecture is true. The argument below is complete, and `solution.lean` contains a Lean proof of the statement about the polytopes themselves (including the volume formula), accepted by our checker as `own_arXiv_2611_26110_Conjecture_21_a26e4bf2`.

## Statement

Write c_k = C(n,k). The Kozlov simplex Koz(n) in R^{n+1} is the convex hull of F_j = (c_0,...,c_j,0,...,0), j = 1,...,n. For d >= 0, Koz(n;0,d) = Koz(n) + shift_d Koz(n) in R^{n+d+1}, where shift_d prepends d zeros. NV(P) = D! vol(P), with D = dim P and vol the D-dimensional Euclidean volume (formula (25) of the paper).

**Conjecture 21.** For fixed n, NV(Koz(n;0,d)) is weakly increasing in d.

The paper verifies n <= 7, 0 <= d <= n-1, and proves constancy for d >= n-1 (Proposition 20). We prove it for all n >= 1 and d >= 0.

## Proof

*Volume formula (Corollary 16 of the paper).* For 0 <= d <= n-1,

NV(Koz(n;0,d)) = NV(Koz(n)) T(d), T(d) = sum_{j=1}^{n-d} a_j(d), a_j(d) = C(n-1+d, d+j-1) prod_{k=j+1}^{j+d} c_k.

As NV(Koz(n)) > 0 does not depend on d, and the value is constant for d >= n-1, it suffices to show T(d+1) >= T(d) for 0 <= d <= n-2.

1. *Common terms.* For 1 <= j <= n-d-1, a_j(d+1)/a_j(d) = (n+d)/(d+j) * c_{d+j+1}. Both factors are >= 1, since j <= n and d+j+1 <= n. So a_j(d+1) >= a_j(d).
2. *First term.* For j = 1 the ratio is (n+d)/(d+1) * c_{d+2} >= (n+d)/(d+1) >= 2, because n >= d+2. So a_1(d+1) >= 2 a_1(d).
3. *The term that disappears.* T(d) has one term more than T(d+1), namely a_{n-d}(d) = C(n-1+d,n-1) prod_{k=n-d+1}^{n} c_k = C(n-1+d,d) prod_{k=0}^{d-1} c_k. Since a_1(d) = C(n-1+d,d) prod_{k=2}^{d+1} c_k, we get a_1(d)/a_{n-d}(d) = c_d c_{d+1}/(c_0 c_1) = c_d c_{d+1}/n. This is 1 for d = 0; for 1 <= d <= n-2 it is >= 1, as c_d >= n and c_{d+1} >= 1. So a_{n-d}(d) <= a_1(d).

Hence T(d+1) >= 2a_1(d) + sum_{j=2}^{n-d-1} a_j(d) >= a_{n-d}(d) + sum_{j=1}^{n-d-1} a_j(d) = T(d). QED

## The volume formula, reproved in Lean

The Lean file does not assume Corollary 16 or Proposition 20. It proves both by this route.

* A point of Koz(n) is (c_k mu_k)_k with 1 = mu_0 = mu_1 >= mu_2 >= ... >= 0. So a point of Koz(n;0,d) is x_k = c_k mu_k + c_{k-d} nu_{k-d}.
* *Cover (d <= n-1).* Put Q_k = x_k - c_{k-d}. Then Q_k/c_k = mu_k - (c_{k-d}/c_k)(1 - nu_{k-d}) is decreasing in k, because c_{k-d}/c_k is increasing (log-concavity). Let t be the largest k in [d+1,n] with Q_k > 0, or d+1 if there is none. In degrees <= t give c_{k-d} to the second summand and Q_k to the first; in degrees > t give everything to the second. This puts x in the cell with index j = t-d.
* *Cells.* In cell j the first summand varies in degrees 2..d+j, the second in its own degrees j+1..n. The cell is an affine image of a product of two order simplices, with volume (product of the legs)/((d+j-1)!(n-j)!).
* *Overlaps.* Cells j < j' meet inside the hyperplane x_{d+j+1} = c_{j+1}, a null set.
* For d >= n-1 a single cell, a product, is the whole polytope.

## Lean statement

`Koz`, `shift`, `Koz2` and `NV` are defined as above. `NV` uses the intrinsic dimension (rank of the vector span) and Mathlib's Euclidean Hausdorff measure of that dimension, valued in [0,∞]. `Statement` says that for every n >= 1 the function d -> NV(Koz(n;0,d)) is monotone on the natural numbers. The range n >= 1 includes the trivial case n = 1. As the paper notes (Section 4.1), the affine hull is parallel to a coordinate subspace, so no lattice covolume enters.

## Numerical check

`verify.py` (exact integers) reproduces the paper's Table 1 values of NV for n = 3, 4, 5 and checks each identity and inequality of steps 1-3 for n <= 60.

## Prior art and remaining uncertainty

No earlier proof was found, but the search was incomplete. Web searches returned only Parts I-III of the series. Our tracker lookup listed only an entry saying that Lean code exists for the paper; we could not open that code. GitHub issue searches failed because of rate limits, and Zenodo, the Palomar registry and Semantic Scholar were unreachable. The novelty claim is limited accordingly; the proof does not depend on it.

## References

* J. Snellman, arXiv:2611.26110 (Part III): Definition 1, Theorem 15, Corollary 16, Proposition 20, Table 1, Conjecture 21.
* J. Snellman, arXiv:2609.23605 (Part I) and arXiv:2610.14985 (Part II), background; seen only as search extracts.
