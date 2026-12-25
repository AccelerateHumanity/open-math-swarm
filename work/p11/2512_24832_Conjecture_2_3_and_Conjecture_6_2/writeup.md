# The floor formula for penny graphs of the order-k triangular tilings

**Source.** Á. Sagmeister, K. J. Swanepoel, *Penny graphs in the hyperbolic plane*, arXiv:2512.24832v1, Conjectures 2.3 and 6.2.

**Verdict.** Both conjectures are true. The proof uses one published input, the upper bound of the same paper (Proposition 6.1, which contains Theorem 2.2). That upper bound rests on an area inequality of Böröczky Jr. quoted there. Bowen's theorem can be used instead of it.
The arithmetic part (Theorem 1) is checked in Lean without `sorry` (`arith.lean`). The geometric inputs are not formalized. `draft.lean` states the full conjecture and derives it from two `sorry` lemmas, `geo_lower` (Lemma 2) and `geo_peel` (Lemma 3). The induction of Section 3 that leads from Lemma 3 to the upper bound is checked in Lean. No complete Lean proof exists.

## Statement

For k >= 7 let d(k) be the edge length of the tiling {3,k} of the hyperbolic plane, whose equilateral triangles have angle alpha = 2 pi/k. Let e_d(n) be the maximum number of pairs at distance exactly d among n points with mutual distances at least d. Since pi/alpha = k/2, Conjecture 6.2 says that for all n >= 1, k >= 7

    e_{d(k)}(n) = floor( (k/2) n - (1/2) sqrt(Q(n)) ),   Q(n) = (k-2)(k-6) n^2 + 12(k-2) n - 4(k-3).

Conjecture 2.3 is the case k = 7: Q(n)/4 = (5/4) n^2 + 15 n - 4.

## 1. The word

Let a_0 a_1 a_2 ... start with 0,1,2 and be extended by reading it from the left and appending 2^{k-3-a_i} 3 for each letter a_i read. For k = 7 this is the word of Proposition 4.1 of the paper. All letters are at most 3, so k-3-a_i >= 1, and reading never overtakes writing. Put

    e(n) = a_0 + ... + a_{n-1},  s(n) = k n - 2 e(n),  D(n) = s(n)^2 - Q(n).

Since e(n) <= 3n, we have s(n) >= (k-6) n >= n.

**Theorem 1.** For all k >= 7, n >= 1:  0 <= D(n) < 4 s(n) - 4. Consequently e(n) = floor((k/2) n - sqrt(Q(n))/2).

*The consequence.* The inequalities say (s-2)^2 < Q(n) <= s^2 with s = s(n) >= 1. Hence s/2 - 1 < sqrt(Q(n))/2 <= s/2. As e(n) = (k n - s)/2, this is e(n) <= (k/2) n - sqrt(Q(n))/2 < e(n) + 1.

*Proof of the inequalities.* After the letters a_0,...,a_{m-1} have been read, the word has length

    N(m) = 3 + sum_{i<m} (k-2-a_i) = 3 + (k-2) m - e(m),

and its letter sum is

    e(N(m)) = 3 + sum_{i<m} (2(k-3-a_i) + 3) = 3 + (2k-3) m - 2 e(m).

For 0 <= j <= J := k-3-a_m the next letters are 2's, so e(N(m)+j) = e(N(m)) + 2j. Also N(m+1) = N(m)+J+1 and a_{N(m)+J} = 3. Substitution and expansion give three polynomial identities:

    (A)  s(N(m)) = s(m) + 3(k-2) + m (k-2)(k-6)/2 + (k-6) s(m)/2,
    (B)  D(N(m)+j) = D(m) + 4 j (s(m) + j)                          (0 <= j <= J),
    (C)  4 s(N(m)+J) - 4 - D(N(m)+J) = 4 s(m+1) - 4 - D(m+1).

In particular (B) with j = 0 gives D(N(m)) = D(m): the map m -> N(m) preserves the form.

Use strong induction on n.

*Base case, n <= 3.*
- n = 1: s = k, D = 0, and 0 < 4k-4.
- n = 2: s = 2k-2, D = 4k-8 < 8k-12.
- n = 3 = N(0): s = 3k-6, D = D(0) = 4(k-3) < 12k-28.

*Induction step.* Let n > 3 and write n = N(m)+j with m >= 0 and 0 <= j <= J. The blocks [N(m), N(m)+J] cover all integers >= 3. Since e(m) <= 3m, N(m) >= 3 + (k-5) m >= 3 + 2m. So m < n, and m+1 < n because n > 3 and N(m) >= 3+2m.

- Lower bound: by induction (or D(0) > 0 when m = 0) D(m) >= 0, so (B) gives D(n) >= 0.
- Upper bound: let U(j) = 4 s(N(m)+j) - 4 - D(N(m)+j). Since s(N(m)+j) = s(N(m)) + (k-4) j, (B) shows that U is a quadratic polynomial in j with leading coefficient -4, hence concave.
  - U(0) > 0. If m >= 1, then U(0) = 4 s(N(m)) - 4 - D(m) >= 4 s(m) - 4 - D(m) > 0 by (A) and induction. If m = 0, it is the case n = 3.
  - U(J) = 4 s(m+1) - 4 - D(m+1) > 0 by (C) and induction.
  - By concavity U(j) > 0 for 0 <= j <= J.  ∎

## 2. Lower bound: the word is realized in {3,k}

**Lemma 2.** For all k >= 7 and n there are n points in the hyperbolic plane with mutual distances >= d(k) and at least e(n) pairs at distance d(k).

*Proof.* Build triangulated discs D_0, D_1, ... with vertices v_0, v_1, ... numbered in order of creation. D_0 is the triangle v_0 v_1 v_2. Suppose D_i has boundary cycle v_i, v_{i+1}, ..., v_M (in this order, length >= 3). Add J+1 = k-2-a_i new vertices w_1, ..., w_{J+1} (these are v_{M+1}, v_{M+2}, ...) and the triangles

    v_i v_M w_1,  v_i w_1 w_2,  ...,  v_i w_J w_{J+1},  v_i w_{J+1} v_{i+1}.

This glues a disc to D_i along the path v_M v_i v_{i+1}, a proper part of the boundary. So D_{i+1} is a disc, with boundary cycle v_{i+1}, ..., v_M, w_1, ..., w_{J+1}. Every new edge has a new endpoint and J+1 >= 2, so no edge is doubled.

*Back-degrees.* The vertex w_1 has the two earlier neighbours v_i, v_M. Each w_t with 1 < t <= J has the two earlier neighbours v_i, w_{t-1}. The last vertex w_{J+1} has the three earlier neighbours v_i, w_J, v_{i+1}. So this stage appends 2^{k-3-a_i} 3, and v_j has exactly a_j earlier neighbours for every j.

*Degrees.* In D_i the neighbours of v_i are exactly:
- its a_i earlier neighbours;
- v_{i+1};
- v_M.

Indeed, a later vertex v_j already present is either in the initial triangle or was created at a stage p < i. In the second case its earlier neighbours are among v_p, v_{j-1}, v_{p+1}, with v_{p+1} only if v_j is the last vertex of stage p. So v_j is adjacent to v_i only if j = i+1, or if p = i-1 and v_j is the last vertex created before stage i, that is j = M. For i = 0 the claim is clear. Also v_{i+1} != v_M, as the boundary has length >= 3. Stage i therefore gives v_i degree a_i + 2 + (k-2-a_i) = k and makes it an interior vertex, and no later stage touches it. Since M increases, every vertex is processed.

*Metric.* The union T of the discs is a simply connected surface, triangulated with k triangles at each vertex. Give each triangle the metric of the hyperbolic equilateral triangle with side d(k) and angle 2 pi/k. The angles at a vertex sum to 2 pi, so T is a hyperbolic surface. It is complete, because all triangles are congruent and so there is a uniform radius of injective hyperbolic discs. By the Killing-Hopf theorem T is isometric to the hyperbolic plane, and it is the tiling {3,k}.

*Distances.* Let d = d(k). The height h of the triangle satisfies h + d/2 > d, so h > d/2, and the open disc of radius d/2 about a vertex v lies in the open star of v. Suppose x lies in the open discs of two vertices v != w, and let t be a triangle containing x. As x is in both open stars, v and w are both vertices of t. Then d(v,w) = d < d/2 + d/2, a contradiction. So distinct vertices are at distance >= d.

The points v_0, ..., v_{n-1} have at least a_0 + ... + a_{n-1} = e(n) pairs joined by edges of length d.  ∎

## 3. Upper bound

Proposition 6.1 of the paper: e_{d(k)}(n) <= (k/2) n - sqrt(Q(n))/2 for all n >= 1. Its proof is an induction on n in the style of Harborth, recalled here because one coefficient is easily misread in the text version. Put h = k/2 and sigma(x) = sqrt((h-1)(h-3) x^2 + 6(h-1) x - 2h + 3) = sqrt(Q(x))/2.

For n <= 4 the maxima are 0, 1, 3, 5 = e(n), and the bound is D(n) >= 0. Let n >= 5 and take an extremal graph. It is plane, and it is 2-connected (otherwise parts can be moved to gain an edge). Let b be the length of its boundary cycle.

- Euler's formula gives e <= 3n - 3 - b, which suffices if b >= x := (3-h) n - 3 + sigma(n).
- Let b < x. One has x < n. Delete the b boundary vertices and let r be the number of deleted edges. Consecutive edges at a boundary vertex make an angle >= alpha, so the boundary polygon has angle sum >= r alpha. By Gauss-Bonnet and area >= (2n-2-b)(pi - 3 alpha) (Lemma 3.4 of the paper, from Böröczky's inequality), r <= k(b-n) + 3(2n-2-b). By induction e <= r + h(n-b) - sigma(n-b). This is at most h n - sigma(n) as soon as

      (h-3) b + (6-2h) n - 6 - sigma(n-b) <= -sigma(n).

  The left side increases with b, so it is enough to check b = x. With that value, ((h-3) x + (6-2h) n - 6 + sigma(n))^2 = sigma(n-x)^2 is an identity (checked symbolically). Hence the left side plus sigma(n) is 0 or -2 sigma(n-x), and in both cases <= 0.

**The same induction without 2-connectedness (the form used in Lean).**

**Lemma 3 (peeling).** Let n >= 3 points have mutual distances >= d(k) and e contacts. Delete the b >= 1 vertices on the boundary of the unbounded face of the contact graph. Let m = n-b points with e' contacts remain. Then

    (i) e <= 3n - 3 - b,      (ii) e - e' <= -k m + 3(2n - 2 - b).

*Proof.* The boundary of the unbounded face is made of pieces: cycles, single edges and isolated vertices. They are glued at cut vertices in a tree-like way, or are disjoint. Count each point and edge inside a cycle with that cycle.

- For a cycle with b edges and n points on or inside it, (i) is Euler's formula. For (ii), let r = e - e'. The edges at the cycle vertices make at least 2 e(B) + e(B,I) - b >= e(B) + e(B,I) = r angles inside the polygon, each >= alpha. Here e(B) >= b counts the contacts among cycle vertices, and e(B,I) those from cycle vertices to interior points. Triangulate the polygon with all n points and use Gauss-Bonnet and Lemma 3.3 of the paper with perimeter b d(k): r alpha <= (b-2) pi - (2n-2-b)(pi - 3 alpha). Since pi = k alpha/2, this is (ii).
- A single edge (n = b = 2) satisfies (i) and fails (ii) by 1. A single vertex fails (i) by 1 and (ii) by 3.
- Gluing two parts at a cut vertex adds a slack of 1 in (i) and 3 in (ii). A disjoint union adds 3 and 6. So the deficits are covered as soon as there are two pieces, and a single edge or vertex alone has n <= 2.  ∎

*Upper bound from Lemma 3.* Put s = kn-2e and s' = km-2e'. Then (i) and (ii) read s >= (k-4)n - 2m + 6 and s >= s' + (k-6)(n+m) + 12. Induct on n; n <= 2 is direct. If s >= (k-4)n+6, then s^2 - Q(n) >= 4(n-3)^2 + 4k - 12 > 0. Otherwise q = ((k-4)n+6-s)/2 satisfies 0 < q <= m, and s'^2 >= Q(m) >= Q(q) by induction. Hence s - (k-6)(n+q) - 12 >= s' >= 0, and the identity (s-(k-6)(n+q)-12)^2 - Q(q) = s^2 - Q(n) gives s^2 >= Q(n).  ∎

This last paragraph is `peel_algebra` and `upper_quadratic` in `draft.lean`, proved without `sorry`.

*Alternative.* Bowen's theorem (Theorem 5.1 of the paper) says that the spiral graph of {3,k} on n vertices is extremal. The construction of Section 2 goes around v_0, v_1, ... in turn, as that spiral does, so its edge count is e(n), and Theorem 1 gives the formula again.

## 4. Conclusion

By Lemma 2 and Theorem 1, e_{d(k)}(n) >= e(n) = floor((k/2) n - sqrt(Q(n))/2). By Section 3 the integer e_{d(k)}(n) is at most this floor. This proves Conjecture 6.2 for all k >= 7 and n >= 1, and Conjecture 2.3 as the case k = 7.  ∎

## 5. Checks

- `check_arithmetic.py` checks 0 <= D(n) < 4s(n)-4 and the identities for N, e(N), (B), (C) for k = 7,...,30 and n < 60000. It finds no failure.
- A floating-point construction of the first 400 vertices in the hyperboloid model, for k = 7, 8, 9, 10, 13, by the fan rule of Section 2 gave minimum distance d(k) and back-degrees equal to the word.
- `arith.lean` (`spiralEdges_eq`) compiles without `sorry`: the letter sums of the word equal the floor formula for all k >= 7, n >= 1.
- `check_peel.py` tests on 6000 random configurations (k = 7, 8, 9, 12, at most 12 points, not only subsets of the tiling) that some subset satisfies the two inequalities of Lemma 3. It finds no failure. It does not check that the outer boundary is such a subset.
- `draft.lean` contains the conjecture over Mathlib's upper half-plane. It compiles with exactly two `sorry`: `geo_lower` (Lemma 2) and `geo_peel` (Lemma 3). The upper bound `geo_upper` (Proposition 6.1 for d = d(k)) is derived from `geo_peel`. `draft_v1.lean` is the earlier version, with `geo_upper` itself as `sorry`.

## 6. What remains uncertain

- Not formalized: Lemma 2 needs the tiling {3,k} as a point set in the upper half-plane, with separation and the spiral adjacencies. Lemma 3 needs planarity of the contact graph, Euler's formula, Gauss-Bonnet for simple polygons and Böröczky's area inequality. We found no ready-made versions of these in Mathlib.
- The upper bound is taken from the paper. I rechecked its induction step but not Böröczky's area inequality, which the paper quotes. Bowen's original article was not read, only the version in the paper.
- Prior art: a GitHub search, tracker copies and web searches found no earlier proof. Two GitHub searches were refused for rate limits. Zenodo, the Palomar registry and Semantic Scholar could not be reached. The related files found in lefttosolve2/open-math-agents concern Conjectures 2.5 and 2.6; one of them (R1.H2.R1, titled as band certificates) could not be opened.
- Roldán and Toalá-Enríquez (arXiv:2206.14910) give closed formulas for the minimum perimeter of animals with n *tiles*, with a layer-dependent error term. I read its introduction and main theorem and found no floor formula of the present kind there.

## References

1. Á. Sagmeister, K. J. Swanepoel, Penny graphs in the hyperbolic plane, arXiv:2512.24832.
2. L. Bowen, Circle packing in the hyperbolic plane, Math. Phys. Electron. J. 6 (2000) (as cited in [1]).
3. K. Böröczky Jr., the hyperbolic Oler-type inequality (as cited in [1], Lemma 3.3).
4. É. Roldán, R. Toalá-Enríquez, Isoperimetric formulas for hyperbolic animals, arXiv:2206.14910.
