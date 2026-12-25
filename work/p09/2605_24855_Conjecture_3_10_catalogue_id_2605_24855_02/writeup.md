# Centre and median of a tree of maximum Wiener index with given diameter: partial results

**Source.** D. Pandey, P. S. Ravi, *On a conjecture of DeLaViña and Waller*, arXiv:2605.24855v1, Conjecture 3.10.

**Statement.** T_n(d) is the set of trees with n vertices and diameter d, C(T) the centre, M(T) the median (vertices v
minimising D(v) = sum_u d(v,u)). *If W(T_0) = max{W(T) : T in T_n(d)}, then d(C(T_0), M(T_0)) = 0*, that is, C and M intersect.
(The maximiser need not be unique; the statement is about every maximiser.)

**Verdict: partial.** The conjecture is not settled here. What is established:

* **Theorem A.** It holds whenever n >= 4d - 2.
* **Theorem B.** It holds whenever n - 1 - d <= n^(2/3)/2 (this uses Computation C for n < 27).
* **Computation C.** It holds for all n <= 1000 and all d (exact integer dynamic programme over all trees; not a formal proof).

The open range is, roughly, n/4 < d < n - n^(2/3)/2 with n > 1000.
Known before: the maximisers for d <= 4 and d >= n-5 (see the source), and (Theorem 2.13 of arXiv:2507.17885) balanced double brooms are the
maximisers for n >= 1636 and n <= d-2+4*floor(sqrt((d-1)/2)); Theorem B reaches further from the path end.

## 1. Notation

h = floor(d/2). The *depth* of a vertex is its distance to C(T); the vertices of C(T) have depth 0 (one centre for d even, two adjacent ones
for d odd). A child of x is a neighbour further from C(T). For x not in C(T), or as a subtree of children, |x| denotes the number of
vertices of the subtree at x (x and all descendants). A *branch* is the subtree at a vertex of depth 1. All depths are <= h.
For even d at least two branches contain a vertex of depth h; for odd d there is one on each side of the central edge.

Removing an edge that leaves s vertices on one side: D changes along the edge by n - 2s when going into the side with s vertices.

**Heavy branch.** C and M are disjoint iff some branch B has more than n/2 vertices. (D strictly decreases exactly when stepping into
a side with more than n/2 vertices, and D is strictly convex on paths.) From now on suppose T is a maximiser, d >= 3, and B is such a
branch. (For d <= 2 there is nothing to prove.) So n <= 2|B| - 1.

**Moving a subtree.** If S is the subtree at a child of p, T' = T - S, and S is attached to p' in T' instead, W changes by
|S| (D_{T'}(p') - D_{T'}(p)).

## 2. Lemmas for a maximiser T

**Lemma 1 (Theorem 3.8 of the source; own proof).** Every leaf has depth h.
*Proof.* Otherwise there is a vertex x with a descendant (or, for a centre, a vertex on its side) at depth h and a child w whose subtree S
has all depths < h: take the lowest ancestor-or-centre x of a leaf of depth < h that has a descendant at depth h. T' = T - S still has diameter d and the
same centre. Let z be a child of x leading to depth h. If D_{T'}(z) > D_{T'}(x), attach S to z: depths grow by one, stay <= h, and W grows.
If not, then D_{T'}(q) > D_{T'}(x) for every other neighbour q of x by strict convexity. If x is not a centre take q = the parent of x
(depths decrease). If x is a centre and d is odd take q = the other centre (depths unchanged). If x is the centre and d is even take q = a second child leading to
depth h. In each case the diameter stays d and W grows, a contradiction. QED

**Lemma 2 (siblings).** Let X, Y be the subtrees at two children of the same vertex v. If |Y| > |X| then |Y| <= 2|X| - 1.
*Proof.* Let i be the depth of v. If Y is a path it has h-i <= |X| vertices. Otherwise let y_0,...,y_r be the path from the root y_0 of Y to its first
branching vertex y_r, so |y_j| = |Y| - j, and let S be the smallest child subtree of y_r, s = |S| <= (|Y|-r-1)/2. X has a leaf of depth h, hence
a path x_0,...,x_r down from its root, and |x_j| <= |X| - j. Move S from y_r to x_r. Depths do not change, y_r keeps another child, so
the diameter is still d. The change of W is 2s * sum_{j=0..r} ((|y_j| - s) - |x_j|) >= 2s(r+1)(|Y| - s - |X|). By maximality |Y| <= |X| + s <= |X| + (|Y|-r-1)/2,
so |Y| <= 2|X| - r - 1. QED

**Lemma 3 (splitting).** Let p have depth k >= 1 and at least two children, L = h - k. Divide the child subtrees of p into two nonempty classes with
sigma and rho vertices. Then 2*sigma*(rho+1) <= L(n-L).
*Proof.* Let v be a leaf below p in the first class, and let t_j be the size of the subtree at the ancestor of v of depth j. Delete v, add a
new vertex p* adjacent to the parent of p, and move what is left of the first class from p to p*. All depths are kept and there is still a leaf of depth h
below p, so the diameter is d. Counting: the deletion changes W by -D_T(v). In T-v the new vertex p* with its class adds D_{T-v}(p) + 2 +
2 rho + 2(sigma-1) + 2(sigma-1)rho = D_{T-v}(p) + 2 sigma(rho+1).
[p* is at distance 2 from p, and 2 further than p from the second class; p is 2 further than before from the first class; the two classes
are 2 further from each other.] Also D_{T-v}(p) = D_T(p) - L and D_T(v) - D_T(p) = sum_{j=k+1..h} (n - 2t_j) = Ln - 2tau, with tau = sum t_j. So the total change is

    2 sigma(rho+1) - L(n+1) + 2 tau  <= 0,

and t_j >= h-j+1 gives 2 tau >= L(L+1). QED

**Lemma 4 (merging).** Let X_1, X_2 be the subtrees, of sizes x_1 <= x_2, at two children r_1, r_2 of a vertex of depth k >= 1, and L = h-k >= 2. With Q = x_1 + x_2:
(L-1)(n+1-Q) <= Q^2/2.
*Proof.* Identify r_2 with r_1 and add a new leaf at the parent of a leaf y of X_1. Depths stay <= h and the diameter is d. By the count of Lemma 3 read
backwards, identification changes W by -(D(r_1) + 2x_1x_2), D taken in the merged tree on n-1 vertices, and the new leaf adds D(y) + 2. In the merged tree
D(y) - D(r_1) = sum_{j=k+2..h} (n-1-2t_j), t_j the sizes on the path to y, which are the same as in T. So

    (L-1)(n-1) - 2 sum_{j=k+2..h} t_j + 2 - 2x_1x_2 <= 0.

The L-1 sizes t_j are at most x_1 - 1 <= (Q-2)/2, and 2x_1x_2 <= Q^2/2. QED

**The first branching of B.** B is not a path: otherwise |B| = h, while outside B there are at least h+1 vertices (even d: the centre and another
branch reaching depth h; odd d: the other centre and a branch on its side). Let p, of depth k >= 1, be the first vertex of B with at least two children, L = h-k >= 1.
The subtree at p has |B| - k + 1 vertices, so the child subtrees of p have q = |B| - k = |B| - h + L vertices in total.

## 3. Theorem A: n >= 4d - 2 is enough

We show |B| <= 4h - 1. Suppose |B| >= 4h, so q >= 3h + L.

*A division with sigma*rho >= 2q^2/9.* It is enough to have one class with between q/3 and 2q/3 vertices. By Lemma 2 the largest child subtree has at most twice the size of the
smallest. Two children: the smaller has at least q/3 and at most q/2. Three children x_1 <= x_2 <= x_3: x_3 >= q/3, and x_3 <= 2x_1 <= x_1 + x_2, so x_3 <= q/2.
At least four children: the largest, x, satisfies x <= 2x_1 <= 2(q-x)/3, so x <= 2q/5; if x >= q/3 take it alone; otherwise all are < q/3, and adding
them one by one until the sum is at least q/3 gives a sum < 2q/3.

Lemma 3 with n <= 2|B| - 1 = 2q + 2(h-L) - 1 gives

    (4/9) q^2 < L(n-L) < L(2q + 2h - 3L).

The function (4/9)q^2 - 2Lq is increasing for q >= 9L/4, and 3h+L >= 4L. So the inequality would also hold (weakly) at q = 3h+L, where left minus right is

    4h^2 + (8/3)hL + (4/9)L^2 - 6hL - 2L^2 - 2hL + 3L^2 = 4h^2 - (16/3)hL + (13/9)L^2.

For 0 <= L <= h this is decreasing in L (vertex at L = 24h/13), so it is at least (4 - 16/3 + 13/9)h^2 = h^2/9 > 0. Contradiction.

So a heavy branch forces |B| <= 4h-1 and n <= 2|B| - 1 <= 8h - 3 <= 4d - 3. Hence C and M meet for n >= 4d-2 (for odd d already for n >= 4d-6). QED

## 4. Theorem B: d >= n - 1 - n^(2/3)/2 is enough

Let e = n-1-d. For a leaf v not in C let P(v) be the sum of the sizes of the subtrees at v and all its ancestors of depth >= 1.

**Choice of the other leaf.** Write |B| = h + e_B.
*Even d:* let A be another branch reaching depth h, |A| = h + e_A. As |A| <= n-1-|B| <= |B| - 2, e_B >= e_A + 2, and e_A + e_B <= n-1-2h = e.
*Odd d:* B hangs from the centre c_2; let c_1 be the other centre, with N_1 = h+1+e_A vertices on its side. N_1 <= n-|B|-1 <= |B|-2 gives e_B >= e_A + 3, and
e_A + e_B <= n-2h-2 = e.
Let y be a leaf of depth h in A, or on the side of c_1, respectively. In both cases e_A + 2 <= (e+2)/2.

**Leaf exchange.** Let v be a leaf of B. Delete v and add a new leaf at the parent of y. The diameter stays d, because p has two children leading to depth h. W changes by D(y) + 2 - d - D(v).
So D(y) - D(v) <= d - 2. For even d, D(y) - D(v) = 2(P(v)-P(y)), hence P(v) - P(y) <= h-1. For odd d the central edge
contributes in addition N_2 - N_1 > 0 (N_2 = n - N_1 >= |B|+1 > n/2), so again P(v) - P(y) <= h-1.

**Count.** The path to a leaf of depth h contributes h(h+1)/2 to P; every other vertex w on the same side contributes the depth of the last common
vertex of the paths to w and to the leaf. In B this is at least k for each of the e_B other vertices; for y it is at most h-1. Hence

    e_B k - e_A (h-1) <= h-1.

With e_B >= e_A+2 and k = h-L: 2(h-L) - e_A(L-1) <= h-1, that is **h-1 <= (e_A+2)(L-1) <= (e+2)(L-1)/2**.

If L = 1 this says h <= 1. But B is not a path, so k >= 1 and L >= 1 give h >= 2, a contradiction.
So L >= 2. Take two children of p in Lemma 4: 2L <= Q <= q = L + e_B, so L <= e_B and Q <= 2e_B <= 2e. If 2e < n+1, Lemma 4 gives L-1 <= 2e^2/(n+1-2e), and

    (*)   h - 1 <= e^2 (e+2) / (n+1-2e).

So the conjecture holds whenever 2e < n+1 and (*) fails. Let e <= n^(2/3)/2, n = c^3, c >= 3. The right side of (*) is at most
(c^6/8 + c^4/2)/(c^3 - c^2) <= (3/2)(c^3/8 + c/2), and h-1 >= (n-2-e)/2 - 1 >= c^3/2 - c^2/4 - 2. The difference (5/16)c^3 - c^2/4 - 3c/4 - 2 is increasing
for c >= 3 and equals 1.9375 at c = 3, so (*) fails. For n < 27 use Computation C. QED

## 5. Computation C

`dp.cpp` uses W(T) = sum over edges of s(n-s). For fixed n it computes, by height h and size, the best rooted tree, and a knapsack over the
branches at the centre (two exact-height branches for even d, one on each side of the central edge for odd d), separately for trees with and without a
branch of more than n/2 vertices. It does not assume Lemma 1. Result for every 3 <= n <= 1000 and every d: the best tree with a heavy branch, if one exists, is strictly
worse than the best tree without (no `BAD`, no `TIE`; `dp_3_1000.txt` lists the smallest gap for each n). The smallest gap is about 0.18 n or more, near d = 0.55 n.

    g++ -O3 -march=native -o dp dp.cpp && ./dp 3 1000 1
    python3 check.py 15 ./dp

`check.py` compares the programme (both maxima) with a brute-force enumeration of all trees with 4 <= n <= 15, tests Lemmas 1 and 2 on all 100 maximisers found
there, and tests the exact change-of-W formulas behind Lemma 3, Lemma 4 and the leaf exchange on thousands of random cases.

## 6. What is missing

In the middle range single local moves do not seem to be enough. A heuristic continuum calculation (one split in each half) suggests that a tree
with |B| = |A| + 2, B branching one level earlier than A, survives leaf exchange, splitting and merging when d/n is below about 0.5; there it loses only to
trees with three branches at the centre, by an amount of order n^3. For d/n above about 0.55 the two-branch trees are optimal, and leaf exchange seems to exclude
the heavy ones. A proof would have to make both estimates rigorous for general shapes with an overlap; the numerical overlap is narrow. This section is
motivation, not a result.

**Not checked / not opened.** GitHub issue search was rate limited for part of the queries; Zenodo, the Palomar registry and Semantic Scholar were
unreachable. Web searches found no solution of Conjecture 3.10. No Lean file: the checker accepts only a full proof or disproof of the conjecture.

## References

* D. Pandey, P. S. Ravi, On a conjecture of DeLaViña and Waller, arXiv:2605.24855 (read).
* New results on the Wiener index of trees with a given diameter, arXiv:2507.17885 (Theorem 2.13 and introduction consulted).

## Addendum (second agent, counterexample search)

The second agent searched for a counterexample beyond n = 1000 with the same exact programme (`dp_large.cpp`, identical to `dp.cpp`
except that the knapsack array holds 8000 entries). Checked: n = 1001, 1038, ..., 2999 (step 37) and n = 3001, 4001, 5001, all d.
The output is in `dp_1001_5001_sampled.txt`. There is no BAD and no TIE line. The smallest gap between the best tree with C and M meeting
and the best tree with a heavy branch keeps growing about linearly: roughly 0.19 n for odd n and 0.55 n for even n. It always occurs
near d = 0.55 n (for example 946 at n = 5001, d = 2760). No structured family that gets close was found. This is evidence that the
conjecture is true, not a proof. The open range of Section 6 is still open.
