# Folding S(m,k) = M^k V^k M^k ... : the constant in Conjecture 4.1 is m^m/m!, not e^m/sqrt(2 pi m)

**Source.** T. C. Hull, A. Ibrahim, J. Paltrowitz, N. Ter-Saakov, G. Wang, *The stamp folding problem from a mountain-valley perspective*, arXiv:2503.23661v4 (DMTCS 27:3, 2025), Conjecture 4.1.

**Statement in the paper.** S(m,k) is the mountain-valley assignment with m blocks, each of size k, and c(mu) is the number of valid layer orderings (Definitions 2.1, 2.2).

> Conjecture 4.1. For any fixed m and sufficiently large k, c(S(m,k)) ~ (e^m / sqrt(2 pi m)) k^m.

**Verdict.** With "~" meaning asymptotic equality as k -> infinity, the statement is false for every m >= 1. The order k^m is right and the constant is not:

> **Theorem.** For every fixed m >= 1, c(S(m,k)) = (m^m/m!) k^m + O_m(k^(m-1)) as k -> infinity.

Stirling's inequality m! > sqrt(2 pi m) (m/e)^m is strict, so m^m/m! < e^m/sqrt(2 pi m) for every m. The printed constant is Stirling's approximation of the true one, and the ratio of the two tends to 1 as m -> infinity. If the authors meant only an approximation of the leading coefficient that is good for large m, then the Theorem confirms what they saw.

**What is machine-checked.** The Lean file `solution.lean` proves only that the literal statement is false, through m = 1: there c(S(1,k)) <= k (the paper's Theorem 2.1 gives equality), while e/sqrt(2 pi) = 1.084... > 1. The Theorem for general m is proved below on paper and is not formalized.

Notation: n = mk+1 is the number of faces. All O-constants depend on m only.

## 1. Foldings as plane trees

Draw a folding as a meander: a horizontal line, face i at position sigma(i), crease (i,i+1) as an arc above the line for i even and below it for i odd. Work on the sphere, so the line becomes a circle through infinity. The n faces cut it into n *gaps*, one of which contains infinity. The arcs cut the two half-planes into *regions*. There are n-1 arcs, hence n+1 regions.

Let tau be the graph whose vertices are the regions and whose edges are the gaps. The complement of the strip (an arc) in the sphere is connected, so tau is connected with n+1 vertices and n edges: it is a plane tree. The edge of the gap containing infinity is marked; its two ends are the unbounded regions.

Walking once around the strip is walking around the contour of tau. The 2n *corners* of tau correspond to the 2(n-1) sides of creases and the two *tips* (the free sides of faces 0 and n-1). Walk with the region on the left. Then gaps are traversed left to right in the upper half-plane and right to left in the lower one. Give a corner the sign + if its crease is traversed in that same direction, and - otherwise; tips get +. On the forward side of the strip an M crease has sign - and a V crease has sign +, because M goes left above the line and right below it. On the backward side the signs are opposite. So the cyclic sign word W(mu) is

  tip(+), signs of creases 0,...,n-2 (M -> -, V -> +), tip(+), signs of creases n-2,...,0 (M -> +, V -> -).

In a bounded region the outer arc has sign - and all other corners have sign +. In an unbounded region all corners have sign +.

**Lemma 1.** For every mu on n >= 2 faces, c(mu) is the number of pairs (plane tree with n edges whose contour corners carry the cyclic word W(mu) position by position, marked edge) such that the two ends of the marked edge have no corner -, and every other vertex has exactly one corner -.

*Proof.* One direction was just described. Conversely, take such a tree. Glue the disc carrying it to a thin neighbourhood of the strip along the contour, giving a sphere. The gaps, joined across the faces, form disjoint simple closed curves.

*There is only one curve.* Otherwise some curve avoids the marked gap, and it bounds a disc not containing the marked gap. Among all curves inside this closed disc take an innermost one, C, bounding a disc D whose interior meets no curve. The creases inside D are r-1 disjoint chords cutting D into r regions, for some r. None of them is at the marked gap, so each has exactly one -, giving r signs -. But each chord has one side - and one side +, and tips are +, giving r-1 signs -. Contradiction.

So the curve is one circle. Cut it in the marked gap to get a line, the side containing crease 0 being the upper one. The unbounded regions have only signs +, so each arc bounding one has its - on its inner side. The region there has no further -, so its other arcs have + on that side and - on their inner side, and so on. Hence the - of every bounded region is on its outer arc, so the signs give the directions of all arcs, and the MV relations of mu hold. Arcs do not cross. The two constructions are inverse to each other. QED

**The word for S(m,k).** Reading the backward side reverses the order of the blocks and flips their signs, so W(S(m,k)) consists of 2m runs of alternating signs. The - runs have length k. The + runs have length k plus the number (0, 1 or 2) of tips in them, 2 in total. The equal block sizes make this word cyclically symmetric up to the tips.

Below, "foldings" are such trees tau. A *border* is one of the 2m steps between consecutive corners where the sign changes; it runs along an edge of tau.

## 2. Special vertices and chains

Call a vertex *special* if its degree is not 2, or it is an end of the marked edge, or one of its corners is at a border. A non-special vertex has degree 2 and one corner of each sign.

**The number of special vertices is bounded in terms of m.** Let t be the corner of a leaf that is not an end of the marked edge. Its sign is -. Corners t-1 and t+1 belong to the neighbour of the leaf, so they are not both -, and t is at a border. So there are at most 4m+2 leaves, hence boundedly many vertices of degree >= 3, and the other special vertices number at most 4m+2.

Let S run over the connected components of the subgraph induced on special vertices. The components of the rest are paths, called *chains*, with at least one vertex. Contracting each S to a node and each chain to an edge gives a tree, so

(1) sum over S of (d(S) - 2) = -2, where d(S) is the number of chains at S.

Along one side of a chain all corners are consecutive and lie in one run; the other side lies in a run of the opposite sign. Every border lies inside one S. Let b(S) be the number of borders in S, so the b(S) sum to 2m. If d(S) >= 1, the contour of S is divided by the chains into d(S) *gaps*, each containing at least one corner of S. A gap without border lies in the same run as the chain sides next to it. If S has s vertices, its corners number 2(s-1)+d(S).

For k large there is at least one chain, so d(S) >= 1 for all S.

Let S_inf be the component containing the marked edge.

**Lemma 2.** Let b(S) = 0.
(a) d(S) is even, and the signs of the gaps of S alternate.
(b) If S is not S_inf, then d(S) >= 4. If d(S) = 4, then S consists of two adjacent vertices v, w of degree 3. Each of v, w is attached to the two chains next to one of the two - gaps, and S has 2 corners - (one in each - gap) and 4 corners + (two in each + gap).
(c) If S = S_inf and d(S) = 2, then S = {w, v1, v2}: w carries both chains and, on its + side, a pendant path w - v1 - v2 whose last edge is the marked edge. S has 1 corner - and 5 corners +.

*Proof.* (a) Each chain has sides of opposite signs, and each gap has one sign.

(b) S contains no leaf of tau, since such a leaf would be at a border. The sum over S of (deg - 2) is d(S) - 2. If d(S) = 2, all degrees are 2, there is no border and no marked edge, so no vertex is special: contradiction. If d(S) = 4, the vertices of degree 2 in S would again be non-special, so S is one vertex of degree 4 or two adjacent vertices of degree 3. In the first case the vertex has a corner in each gap, hence two corners -: impossible. In the second case one vertex has corners in gaps A, G, G' and the other in B, G, G', where A, B have equal signs and G, G' have the opposite sign. If G, G' were -, each vertex would have two corners -. So G, G' are + and A, B are -.

(c) Let P be the path in S joining the attachment points of the two chains. Every vertex of P has a corner on each side of P, hence a corner in the - gap. So it is not an end of the marked edge, it has exactly one corner there, and nothing branches off on the - side. Everything else in S hangs on the + side and has only corners +, so it consists of the two ends v1, v2 of the marked edge. They are adjacent, so only one of them, v1, is attached to P, at a vertex w. The other vertices of P would be non-special, so P = {w}. QED

**Lemma 3.** If S is not S_inf and d(S) = b(S) = 1, then S consists of a leaf of tau and its neighbour, joined by the border step. It has 2 corners - and 1 corner +.

*Proof.* Its single gap reads -^a +^b or +^b -^a with a, b >= 1. Here a = s and a+b = 2s-1, so b = s-1 and s >= 2. S contains a leaf of tau. The corners before and after the leaf's corner belong to its neighbour, so they are not both -. Hence the leaf's corner is the - at the border, and the leaf is unique. So S is a path from the chain to this leaf. Its vertices other than the two at the border would be non-special. QED

**Lemma 4.** Let f be the number of S with b(S) = 0. For k large, f <= m, with equality if and only if S_inf is as in Lemma 2(c), exactly m-1 components are as in Lemma 2(b) with d = 4, and the remaining 2m are as in Lemma 3.

*Proof.* If b(S) >= 1, then d(S) - 2 >= -1 >= -b(S). If b(S) = 0, then d(S) - 2 >= 2, except that d(S_inf) - 2 >= 0. Let e = 1 if b(S_inf) = 0 and e = 0 otherwise. By (1), -2 >= 2(f - e) - 2m, that is f <= m - 1 + e <= m. Equality forces equality everywhere. QED

## 3. Counting by type

The *type* of a folding is tau with each chain contracted to one marked edge, together with the run containing each corner of each S and each side of each chain. The number of types is bounded in terms of m. A folding is determined by its type and the numbers l_c >= 1 of vertices of its chains. For a given type the admissible lengths are exactly the solutions of

(2) for every run r: the sum of l_c over the chains c with a side in r equals |r| - s_r,

where s_r is the number of corners of the sets S in r. Let H be the graph whose vertices are the 2m runs and whose edges are the chains, each joining the two runs of its sides. Lengths outside a spanning forest of H determine the others, so (2) has O(k^cyc(H)) solutions, where cyc(H) is the cyclomatic number.

**cyc(H) = f.** Put the runs on a circle in cyclic order and draw each chain as a chord of the disc. The chords do not cross. They cut the disc into regions, one for each S, and the region of S touches the circle between two consecutive runs exactly when that border is in S. So the bounded faces of the plane graph H are the regions with b(S) = 0, and cyc(H) is the number of bounded faces.

By Lemma 4, all foldings with f < m together number O(k^(m-1)). Call the others *top* foldings.

**Structure of the top foldings (m >= 2).** In a top folding, replace S_inf and its two chains, which join the same two runs, by a single edge e. The resulting graph Q on the 2m runs contains all 2m sides of the polygon, by Lemma 3, and all its bounded faces have 4 sides. Q has no double edges, since the part of the disc between two parallel edges contains no other vertex and would be cut into 2-gons. So Q is a quadrangulation of the 2m-gon. Conversely, by the uniqueness in Lemmas 2 and 3, a quadrangulation Q, an edge e of Q, and lengths solving (2) give exactly one top folding. Therefore

(3) the number of top foldings is the sum over Q and e in E(Q) of the sum over x of (x_e - 1),

where x runs over the positive integer vectors on E(Q) whose sum at each run r is k + b_r. Here x_e = l' + l'' is the total length of the two chains at S_inf, and b = b^(Q,e) is a bounded vector. The sum of b over the - runs equals its sum over the + runs. Indeed the special corners number 2(2m) + 2(m-1) + 1 = 6m-1 of sign - and 2m + 4(m-1) + 5 = 6m+1 of sign +, while the runs contain mk signs - and mk+2 signs +.

**Shift lemma.** Let A_Q(k,b) be the set of positive integer vectors on E(Q) with sum k + b_r at each run r, where b is bounded with equal sums over the two classes of runs. Then |A_Q(k,b)| = O(k^(m-1)). There is a bounded integer vector z such that x -> x + z is a bijection from A_Q(k,0) to A_Q(k,b) up to O(k^(m-2)) elements on either side.

*Proof.* Q has m-1 bounded faces, so cyc(Q) = m-1, which gives the first claim. Q is connected and bipartite, so a bounded integer z with sums b_r exists (solve along a spanning tree). The exceptions have some coordinate x_c at most a constant. Every edge c of Q lies on a cycle, so for fixed x_c there are O(k^cyc(Q-c)) = O(k^(m-2)) solutions. QED

In (3), replacing b by 0 and x_e - 1 by x_e costs O(1) for each of O(k^(m-1)) terms and O(k) for each of O(k^(m-2)) exceptions. For x in A_Q(k,0) the sum of all x_e is mk. Hence

(4) the number of top foldings is mk * (sum over Q of |A_Q(k,0)|) + O(k^(m-1)).

## 4. Non-crossing pairings

Let P_m(k) be the number of non-crossing perfect matchings of the cyclic word (-^k +^k)^m in which each pair joins a - and a +.

**P_m(k) = sum over Q of |A_Q(k,0)| + O(k^(m-2)) for m >= 2.** Let x(r,r') be the number of pairs between runs r and r'. The matching is determined by x. The support G of x is a simple non-crossing bipartite graph on the vertices of the 2m-gon, and every positive integer weighting of such a G with all vertex sums k occurs. For given G there are O(k^cyc(G)) weightings. The bounded faces of G are polygons with an even number j >= 4 of sides. Each contributes j-2 triangles to a triangulation of the 2m-gon, which has 2m-2 triangles. So G has at most m-1 bounded faces, with equality only if G is a quadrangulation of the 2m-gon.

**P_m(k) = C((k+1)m, m) / (km+1).** This is a known Fuss-Catalan count; here is a proof. Cut the cycle and write the word as (p^k q^k)^m. Let the first run be p_1...p_k. The word strictly between p_i and its partner is balanced and contains k-i letters of the first run plus whole p-runs, so the partner of p_i is the (k-i+1)-th letter of some q-run.

- Between p_k and its partner the word is (q^k p^k)^(j_1).
- For i < k, between the partner of p_(i+1) and the partner of p_i, the word is (q^i p^k q^(k-i))^(j).
- After the partner of p_1 it is (p^k q^k)^(j').

These k+1 exponents are arbitrary non-negative integers with sum m-1. Each word is a cyclic rotation of a word of the original form, and the number of non-crossing matchings is invariant under rotation. So F(x) = sum over m of P_m(k) x^m satisfies F = 1 + x F^(k+1), and Lagrange inversion gives the formula.

**Conclusion.** For m >= 2, (4) gives

c(S(m,k)) = mk * C((k+1)m, m)/(km+1) + O(k^(m-1)) = (m^m/m!) k^m + O(k^(m-1)),

since C(km+m, m) = (km)^m/m! + O(k^(m-1)). For m = 1, c(S(1,k)) = k by Theorem 2.1 of the paper. QED

## 5. Computer checks

`check.py`, in this folder, verifies:

- c(mu) from the literal definition, from face-by-face insertion, and from the tree model of Lemma 1 agree for all mu with n <= 7 faces; the last two agree for all mu with 8 <= n <= 11.
- The Fuss-Catalan formula holds for m <= 4, k <= 5.
- All foldings of S(m,k) were enumerated for m = 1, k <= 12; m = 2, k <= 18; m = 3, k <= 14. In every case f <= m, and every folding with f = m has exactly the component shapes (size, d, b) of Lemma 4. For m = 2, 3 their number equals formula (3) exactly. Examples: 144 of the 596 foldings of S(2,18), and 222 of the 10102 foldings of S(3,14).

The top foldings become the majority only for larger k. By formula (3), their number divided by (m^m/m!) k^m is 0.656, 0.819, 0.907 for m = 2 and k = 50, 100, 200, and 0.105, 0.395, 0.651 for m = 3 and k = 20, 40, 80.

The computed values of c(S(m,k)) are 1, 4, 11, 22, 37, 56, 79, 106, 137, ... for m = 2 (equal to 2k^2-3k+2 for all k <= 18) and 1, 10, 48, 142, 319, 606, 1030, 1618, 2397, 3394, 4636, 6150, 7963, 10102 for m = 3. Both agree with leading coefficients 2 and 27/6.

## 6. What remains open or uncertain

- The paper also says, just before the conjecture, that the counts for equal block sizes are "always polynomial". Exact polynomiality in k is not proved here; only the leading term is.
- The general-m Theorem has been checked by its author and by computer as described, not by a proof assistant or an independent referee.
- Prior art: the repository's lookup script (trackers, GitHub) and two web searches found no treatment of this conjecture. Zenodo, the Palomar registry and Semantic Scholar could not be opened from this machine.

## References

1. T. C. Hull, A. Ibrahim, J. Paltrowitz, N. Ter-Saakov, G. Wang, arXiv:2503.23661v4 (text read).
2. The Fuss-Catalan count of Section 4 is classical, e.g. in work on *-moments of powers of circular elements and in T. Kemp, K. Mahlburg, A. Rattan, C. Smyth, *Enumeration of non-crossing pairings on bit strings* (cited from memory, not opened; the proof above does not depend on it).
