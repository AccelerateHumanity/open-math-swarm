# Lassak's zonotope conjecture for the tetrahedron: proof, in every dimension

**Source.** M. Lassak, *Parallelotopes of maximum volume in a simplex*, Discrete Comput. Geom. 21 (1999), 449-462, p. 456, as reported in arXiv:2611.40050 (F. Xue), p. 3: the regular truncated octahedron obtained by truncating the octahedron spanned by the edge midpoints of a regular tetrahedron "occupies 4/9 of the tetrahedron. Lassak conjectured that it has maximum volume among inscribed zonotopes (finite Minkowski sums of segments)." We could not open Lassak's paper itself; the wording is that of 2611.40050, with "inscribed" read as "contained".

**Verdict.** The conjecture is true. The three-dimensional statement is proved in Lean 4 (`solution.lean`, accepted by the checker, id `own_arXiv_2611_40050_Lassak_s_zonotope_conj_b8af360e`). The general theorem, the zonoid version and uniqueness are proved below by hand only.

## Theorem

Let T be an n-simplex with vertices p_0,...,p_n, n >= 1. Every zonotope (indeed every zonoid) Z contained in T satisfies

    vol(Z) <= c_n vol(T),   c_n = 2^n n! / (n^n (n+1)),

with equality only for the permutohedron K = conv{ sum_i (2 s(i) / (n(n+1))) p_i : s a bijection {0..n} -> {0..n} }.

c_1 = 1, c_2 = 2/3, c_3 = 4/9. For n = 3 the points are p_i/2 + p_j/3 + p_k/6, which trisect the edges of the octahedron of edge midpoints, so K is Lassak's truncated octahedron.

## Proof

**Setting.** By affine invariance work in H = {y in R^{n+1} : sum y_i = 0}. Put v_{ij} = e_i - e_j, and normalise volume so that the lattice H ∩ Z^{n+1} has covolume 1. Up to translation T = {y in H : y_i >= -b_i} with S := sum b_i > 0. T is a translate of a simplex with edge vectors S v_{ij}, so vol(T) = S^n/n!.

**Step 1 (containment).** Let Z = c + sum_k [0, g_k]. The minimum of y_i over Z is c_i + sum_k min(g_{k,i}, 0). If Z ⊆ T then each minimum is >= -b_i. Summing over i, and using sum_i c_i = 0 and sum_i min(g_{k,i},0) = -||g_k||_1/2, gives

    sum_k ||g_k||_1 / 2 <= S.

**Step 2 (only edge directions matter).** Any g in H can be written g = sum_{i<j} s_{ij} v_{ij} with sum |s_{ij}| = ||g||_1/2: repeatedly move the largest possible mass from a positive to a negative coordinate. Hence [0,g] ⊆ sum_{i<j} [0, s_{ij} v_{ij}]. Do this for every g_k and collect parallel segments. The segment [0, s v] with s < 0 is a translate of [0, |s| v]. So Z is contained in a translate of

    Z(x) = sum_{i<j} [0, x_{ij} v_{ij}],  x_{ij} = sum_k |s^k_{ij}| >= 0,  sum x_{ij} = sum_k ||g_k||_1/2 <= S.

This is a plain inclusion, so vol(Z) <= vol(Z(x)). (Z(x) has a translate in T too, but this is not needed.)

**Step 3 (volume of Z(x)).** The volume of a zonotope is the sum of |det| over n-subsets of its generators. For the vectors v_{ij} the determinant is ±1 on spanning trees of K_{n+1} and 0 otherwise. So vol(Z(x)) = tau(x) := sum over spanning trees B of prod_{e in B} x_e. By the weighted matrix-tree theorem tau(x) = (1/(n+1)) lambda_1...lambda_n, where 0, lambda_1,...,lambda_n >= 0 are the eigenvalues of the weighted Laplacian, whose trace is 2 sum x_e. By AM-GM

    vol(Z) <= tau(x) <= (1/(n+1)) (2 sum x_e / n)^n <= (1/(n+1)) (2S/n)^n = c_n vol(T).

**Step 4 (equality is attained).** Take all x_e = x := 2S/(n(n+1)). The Laplacian is x((n+1)I - J), its nonzero eigenvalues are all equal, and sum x_e = S, so vol(Z(x)) = c_n vol(T). Z(x) is a translate of the graphical zonotope of K_{n+1} scaled by x, i.e. of the convex hull of x·(permutations of (0,1,...,n)). In barycentric terms (coordinates z_i = y_i + b_i >= 0, sum z_i = S) that hull lies in T, as its points have nonnegative coordinates with sum x n(n+1)/2 = S. This is K.

**Zonoids.** A zonoid Z ⊆ T is a Hausdorff limit of zonotopes Z_m. With S_m := -sum_i min_{Z_m} y_i we have limsup S_m <= S, and Steps 1-2 give Z_m ⊆ c_m + Z(x^m) with sum x^m_e <= S_m. By compactness, along a subsequence, Z ⊆ c + Z(x) with sum x_e <= S. Step 3 applies.

**Uniqueness.** If vol(Z) = c_n vol(T), then Z ⊆ c + Z(x) are convex bodies of the same positive volume, so they are equal. Equality in AM-GM forces all lambda_i equal, so the Laplacian is a multiple of (n+1)I - J and all x_e are equal, with sum x_e = S. Then the inequalities of Step 1 are all tight, i.e. min_Z y_i = -b_i for every i, which fixes the translate. So Z = K. ∎

## The Lean proof (n = 3)

`Swarm.Statement`: for every affinely independent p : Fin 4 -> EuclideanSpace ℝ (Fin 3), with T the convex hull of the points and K the truncated octahedron (convex hull of the points trisecting the edges of the midpoint octahedron): K is a zonotope, K ⊆ T, volume K = 4/9 volume T, and volume Z <= volume K for every zonotope Z ⊆ T. It covers all tetrahedra, hence the regular one. Uniqueness, zonoids and n ≠ 3 are not formalised.

Steps 1 and 2 are as above. The zonotope volume formula is not taken from a library: for the six edge directions, the zonotope is covered by 16 parallelepipeds, one per spanning tree, through a linear programme with a generic cost, and reduced costs show that their interiors are disjoint. The bound tau(x) <= (2/27)(sum x)^3 is proved by elementary inequalities (Schur). The axioms used are propext, Classical.choice and Quot.sound.

## Checks

- `tables.py` generates the trees, potentials and cycles used in Lean and brute-forces the covering lemma (3^6 cases).
- `check_bound.py` tests Steps 2 and 3 in exact rational arithmetic on 20000 random families of 3 to 8 generators: vol(Z) <= tau(x) <= (2/27)(sum x)^3 held in all of them.

## What remains uncertain

- Lassak's 1999 paper was not read. If its wording differs from the report in 2611.40050, the comparison should be redone.
- Prior art: our lookup and several web searches found no earlier proof. Zenodo, the Palomar registry and Semantic Scholar were not reachable, and part of the GitHub search was rate-limited. The argument is short, so an earlier appearance cannot be excluded.

## References

- M. Lassak, Parallelotopes of maximum volume in a simplex, Discrete Comput. Geom. 21 (1999), 449-462 (not opened).
- F. Xue, A criterion for lattice coverings and the lattice covering density of a tetrahedron, arXiv:2611.40050.
- Standard facts used in the general-n proof: volume formula for zonotopes; weighted matrix-tree theorem.
