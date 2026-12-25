# The number of split positroidal subdivisions of the hypersimplex

**Source.** J.-R. Li, A. K. Tewari, *From dual canonical bases to positroidal subdivisions*, arXiv:2506.19443v2, Conjecture 5.8, second sentence. The first sentence (which prime tableaux give splits) is not treated here.

**Statement.** For k >= 2 and n > k, the hypersimplex Delta(k,n) has exactly (k-1)/2 · n(n-k-1) split positroidal subdivisions. (For n = k the hypersimplex is a point and the printed formula is negative; for n = k+1 both sides are 0.)

**Verdict.** Proved as stated. The Lean file `solution.lean` formalizes the statement and the proof.

**Conventions (Section 2 of the paper).** A subdivision is a set of polytopes that cover Delta(k,n), have vertices among those of Delta(k,n), and meet pairwise in common, possibly empty, faces. It is positroidal if every cell is the matroid polytope of a positroid, and a split if it has exactly two maximal cells. We list a subdivision by its maximal cells. The definition does not assume regularity; Remark 2 shows that nothing changes if regularity is required, or if all faces are listed as cells and required to be positroid polytopes.

Write e_I for the 0/1 vector of a k-subset I, and x(A) for the sum of x_i over i in A.

## Step 1. A split is given by a hyperplane x(A) = mu

This is the Herrmann–Joswig classification; here is a self-contained proof. Let {P,Q} be a split.

*A separating functional.* The set P∩Q is a face of P, so there are a linear l and a number c with l <= c on P and equality exactly on P∩Q. A segment from a point of P to a point of Q lies in P∪Q and is connected, and P, Q are closed, so it meets P∩Q. Take p in P\Q (so l(p) < c) and y in Q\P. The segment py contains a point z of P∩Q, z ≠ p, y, with l(z) = c; hence l(y) > c. Put g(I) = l(e_I) - c. Then e_I is in P iff g(I) <= 0, and in Q iff g(I) >= 0. Both strict signs occur, since neither cell contains the other.

*Edges are not cut.* Let I, J be k-subsets with |I\J| = 1. Then g(I) > 0 > g(J) is impossible. Otherwise the segment e_I e_J contains a point z of P∩Q, z ≠ e_J. The segment is an edge of Delta(k,n), exposed by x(I)+x(J), so z is a convex combination of those vertices of P that lie in {e_I, e_J}. As z ≠ e_J, e_I is a vertex of P, a contradiction.

*Two values.* Write a_i = l(e_i). Choose I, J with g(I) > 0 > g(J) and d = |I\J| minimal. For i in I\J and j in J\I, the set I-i+j is closer to J, so by minimality it is not positive, and by the edge property it is not negative. Hence a_i - a_j = g(I). In the same way a_i - a_j = -g(J). Call this number p > 0. Summing over I\J and J\I gives dp = g(I) - g(J) = 2p, so d = 2. Let I\J = {i,i'} and J\I = {j,j'}, with a_i = a_i' = α, a_j = a_j' = β, α - β = p.

Let x be in I∩J. The edge property for I → I-x+j gives a_x <= α, and for J → J-x+i it gives a_x >= β. If β < a_x < α, then g(I-x+j) = α - a_x > 0 and g(J-x+i) = β - a_x < 0. These two sets differ by the single swap i' → j', a contradiction.

Let x be outside I∪J. In the same way β <= a_x <= α. If both are strict, I-i+x and J-j+x have opposite signs and differ by i' → j', a contradiction.

So a takes only the values α and β. Let A = {x : a_x = α}. Then g(L) = p(|L∩A| - mu) for all k-subsets L, where mu = |(I∩J)∩A| + 1. The elements i, i', j, j' show

(*) 1 <= mu <= k-1, |A| >= mu+1, |A^c| >= k-mu+1.

Hence P and Q are the hulls of the e_L with |L∩A| <= mu and >= mu respectively. The pairs (A,mu) and (A^c,k-mu) give the same split.

## Step 2. If the split is positroidal, A is a cyclic interval

Replace (A,mu) by (A^c,k-mu) if necessary, so that 1 is not in A. Suppose A is not an interval. Then there are 1 < y < z < w with y, w in A and z not in A. Put x = 1. By (*) there is a (k-2)-set S, avoiding x, y, z, w, with mu-1 elements in A. Let V be a k×n matrix with nonnegative maximal minors representing the positroid {L : |L∩A| <= mu}. The three-term Plücker relation for x < y < z < w is

p_{Sxz} p_{Syw} = p_{Sxy} p_{Szw} + p_{Syz} p_{Sxw}.

Since |(S∪{y,w})∩A| = mu+1, the left side is 0. Since S∪{x,y} and S∪{z,w} meet A in mu elements, the first term on the right is positive, and the second is nonnegative. This is a contradiction.

## Step 3. Every cyclic interval with (*) gives a positroidal split

It is enough to treat an ordinary interval A = [a,b], after passing to the complement if necessary.

*It is a subdivision.* The polytope {x in Delta(k,n) : x(A) <= mu} has only 0/1 vertices. Indeed, let x be a vertex. Two fractional coordinates on the same side (both in A or both outside) can be perturbed by ±t(e_i - e_j), so each side has at most one. Since the coordinate sum is an integer, there cannot be exactly one fractional coordinate in total, so there would be one on each side. Then x(A) is not an integer, so x(A) < mu, and the perturbation is again possible, a contradiction. The same holds for x(A) >= mu by complement. So the two cells are exactly the two halves of Delta(k,n); they cover it, and they meet in x(A) = mu, which is a face of both. By (*) neither contains the other.

*The cells are positroids.* We show that for 0 <= m <= M <= k the family {I : m <= |I∩A| <= M} is a positroid if it is nonempty; the cases (0,mu) and (mu,k) are the two cells. Let x_i = i - a + 1/2, and for δ > 0 let V have the columns ((δ²x_i)^r for r < M, 0 for r >= M) for i in A, and (0 for r < m, x_i^r for r >= m) for i not in A, with r = 0, …, k-1. Let I be a k-subset and j = |I∩A|.

- If j > M, then j columns are supported on M < j rows, so p_I = 0. If j < m, the k-j columns outside A are supported on k-m < k-j rows, so p_I = 0.
- If m <= j <= M, multiply row r by δ^{-2r} for r < j and by δ^{-(2j-1)} for r >= j, and multiply the columns outside A by δ^{2j-1}. As δ → 0 the matrix tends to the block matrix N_0 with entries x_i^r for i in A, r < j and for i not in A, r >= j, and 0 elsewhere. This limit does not depend on m and M. Its determinant is nonzero: the blocks are a Vandermonde matrix and a Vandermonde matrix with columns multiplied by x_i^j, and the x_i are distinct and nonzero. For m = 0, M = k and 0 < δ <= 1 the matrix is a Vandermonde matrix with increasing nodes (the A-nodes δ²x_i are positive, the nodes to the left are negative, and those to the right are larger), so its determinant is positive. Hence det N_0 > 0, and p_I > 0 for all small δ, for every m, M.

There are finitely many I, so one δ works for all.

## Step 4. Counting

By (*), each cyclic interval A of size s with mu+1 <= s <= n-k+mu-1 is allowed. That is n-k-1 sizes for each of the k-1 values of mu, and all satisfy 2 <= s <= n-2, so there are n cyclic intervals of each size. This gives (k-1)·n·(n-k-1) pairs (A,mu).

The split determines the pair up to (A,mu) ~ (A^c,k-mu). Indeed, for i in A and j not in A there is an I with |I∩A| = mu, j in I, i not in I, and the swap j → i moves e_I from the common face to the open side x(A) > mu. So the ordered pair of cells determines all pairs (i,j) in A × A^c, hence A, and then mu. Each split therefore comes from exactly two pairs, and the number is (k-1)n(n-k-1)/2. ∎

## Remarks

1. The number also equals the number of k-subsets of [n] that are unions of exactly two cyclic intervals, which agrees with the first sentence of the conjecture. This does not prove the first sentence.
2. *Regularity and faces.* Each split above is regular, induced by the height w(I) = max(0, |I∩A| - mu). All faces of its cells are positroid polytopes as well, because every face of a positroid polytope is one (Ardila–Rincón–Williams). So the count is the same with these stronger definitions. This remark is not part of the Lean file.

## Verification

- `solution.lean` defines the hypersimplex, positroids (real matrices with nonnegative maximal minors), subdivisions as in Definition 2.3 (listed by maximal cells) and splits, and proves the count for all k >= 2, n > k, with no external classification as input. It lists each split once, by the side A that does not contain the first element.
- `check_small.py` enumerates the hyperplanes of (*) and tests both cells with Oh's Grassmann-necklace criterion, for 2 <= k <= 5 and k < n <= 9. All counts agree with the formula.

## Prior art and what was not checked

No proof of this count was found in web searches, in the public trackers, or in the related papers searched by keyword (arXiv:1910.11522, 2003.10231, 2005.12305, 2002.06164, 2104.08254, 2502.05033, 2610.31655). The ingredients are close to known results: the classification of splits (Herrmann–Joswig), polytopes cut out by cyclic-interval inequalities (Ardila–Rincón–Williams), and Early's theorem that a blade at e_J induces an l-split, where l is the number of cyclic intervals of J, which yields this many positroidal splits. An expert may regard the count as a direct consequence. Zenodo, Semantic Scholar and the Palomar registry could not be opened, and part of the GitHub issue search was rate-limited. The papers of Herrmann–Joswig and Ardila–Rincón–Williams were not opened; the proof does not rely on them (only Remark 2 does).

## References

- J.-R. Li, A. K. Tewari, arXiv:2506.19443.
- S. Herrmann, M. Joswig, *Splitting polytopes*, Münster J. Math. 1 (2008).
- F. Ardila, F. Rincón, L. Williams, *Positroids and non-crossing partitions*, Trans. AMS 368 (2016).
- N. Early, *From weakly separated collections to matroid subdivisions*, arXiv:1910.11522.
- S. Oh, *Positroids and Schubert matroids*, J. Combin. Theory Ser. A 118 (2011).
