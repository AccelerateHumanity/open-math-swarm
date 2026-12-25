# Conjecture 5.6 of arXiv:2310.02839, case k = 2: partial results

**Source.** J. Balogh, F. C. Clemen, A. Dumitrescu, *On a Traveling Salesman Problem for Points in the Unit Cube*, arXiv:2310.02839v3, Conjecture 5.6 (Algorithmica 86, 2024).

**Statement (k = 2).** For a finite set X of at least 2 points let f(X) be the minimum, over Hamiltonian paths P on X, of the sum of |e|^2 over the edges e of P. Conjecture: the supremum of f(X) over finite X in [0,1]^2 is 3.

**Verdict: partial.** The conjecture is NOT settled here, and the general upper bound 4 (from Newman's tour) is not improved. Proved below: a reduction to sets containing all four corners; a one-parameter extension of the paper's Lemma 6.6; the conjecture for sets with at most 3 points other than corners. These are short consequences of Newman's method.

Notation: A=(0,0), B=(1,0), C=(1,1), D=(0,1).

## 1. Corner reduction

**Lemma 1.** If v is a corner of the square, v not in X, |X| >= 2, then f(X) <= f(X ∪ {v}). Hence f(X) <= f(X ∪ {A,B,C,D}), and it suffices to prove the conjecture for sets containing all four corners.

*Proof.* Take an optimal path on X ∪ {v}. If v is an endpoint, delete it and its edge. If v has neighbours p, q, both lie in the square, so (p−v)·(q−v) >= 0 and |p−q|^2 = |p−v|^2+|q−v|^2−2(p−v)·(q−v) <= |p−v|^2+|q−v|^2; replace p,v,q by p,q. ∎

## 2. Newman's lemma (known; Lemma 6.1 of the paper)

**Lemma 2.** Let T be a right triangle with hypotenuse PQ and S a finite subset of T. There is a path from P to Q through all points of S (and no others besides P, Q) with sum of squares at most |PQ|^2.

*Proof.* We may assume P, Q are not in S. Induct on |S|. If S is empty use the edge PQ. If S={s}, the angle PsQ is at least 90°, so |Ps|^2+|sQ|^2 <= |PQ|^2. Let |S| >= 2, let R be the right-angle vertex and H the foot of its altitude. Assign each point of S∖{R} to one of the right triangles T1=PRH (hypotenuse PR), T2=RQH (hypotenuse RQ) containing it. If each receives fewer than |S| points, induction gives paths P→R and R→Q with total at most |PR|^2+|RQ|^2=|PQ|^2; if R is not in S, remove it: its neighbours p in T1, q in T2 satisfy angle pRq <= 90°, so the sum does not increase. If one of them, say T1, receives all of S, then R is not in S; repeat the argument with T1 in place of T. The successive triangles have hypotenuses tending to 0, so, as S has two distinct points, after finitely many repetitions the points are separated (or the right-angle vertex is in S) and the previous case applies. Going back up, a path P→R of cost at most |PR|^2 is extended by the edge RQ, and R is shortcut as before. ∎

## 3. The pinwheel theorem

For 0 <= t <= 90° let T_AB(t) be the closed right triangle with hypotenuse AB, inside the square, with angle t at A and 90°−t at B. Let T_BC(t), T_CD(t), T_DA(t) be its images under the rotations by 90°, 180°, 270° about the centre (which map A→B→C→D→A). For t = 45° these are the four triangles cut out by the diagonals. For other t the four triangles have disjoint interiors and leave uncovered a central square Q(t) of side |cos t − sin t|.

**Theorem 3.** Let X be a finite subset of [0,1]^2, |X| >= 2. Suppose that for some t all points of X other than corners lie in the union of three of the four triangles T_AB(t), T_BC(t), T_CD(t), T_DA(t). Then f(X) <= 3.

*Proof.* By rotation we may take the three to be those on BC, CD, DA. By Lemma 1 we may assume X contains the corners. Assign each non-corner point to one of the three triangles containing it. Lemma 2 gives paths B→C, C→D, D→A, through the assigned points, each with sum at most 1. Their concatenation is a Hamiltonian path on X with sum at most 3. ∎

The case t = 45° is Lemma 6.6 of the paper. The hypothesis for t ≠ 45° says that X misses one tilted triangle and the small central square (up to boundaries). By reflection the same holds for the pinwheels of opposite orientation (these are the ones with t replaced by 90°−t).

**Corollary 4.** If X has at most 3 points other than corners of the square, then f(X) <= 3. In particular this holds whenever 2 <= |X| <= 3.

*Proof.* Take t = 45°. The four closed triangles cover the square; assign each non-corner point to one containing it. At most three triangles are used. ∎

The bound is attained by the four corners, and by the four corners with the centre.

## 4. Why the full statement looks hard

A Hamiltonian path is a spanning tree. So the conjecture would imply that the minimum spanning tree of any finite set in the unit square has sum of squared edges at most 3. For that weaker quantity, the best general bound I found is 3.411 (Aichholzer et al., *Sum of squared edges for MST of a point set in a unit square*, workshop abstract; I saw only a search extract). A full proof would thus improve on that result too. I did not establish whether a better MST bound exists.

The naive recursion fails as follows. Newman's construction bounds the cost by 4 times the area at every scale, so deleting one edge of the tour gains only the square of its longest edge. When all edges are short the gain is small, and one has to use that the construction then visits the neighbourhood of each vertex several times. I have no quantitative argument for this.

## 5. Numerical evidence (floating point, heuristic)

`search.cpp`: simulated annealing over the four corners plus m free points (m = 1..6), exact dynamic programming for f, points kept at mutual distance >= 0.1 during moves (random starting points are not filtered). Best values found: 2.99998, 2.981, 2.757, 2.657, 2.601, 2.482 for m = 1..6. No value exceeded 3. The same maxima, up to search noise, were found when the endpoints had to be two adjacent corners, which suggests the stronger statement: *there is always a Hamiltonian path of cost at most 3 on X ∪ {A,B,C,D} joining two adjacent corners*. This is an observation, not a theorem.

`check_pinwheel.py`: random tests of Lemma 1 (400 sets) and Theorem 3 (1000 sets); no violation.

## 6. What remains open

By Theorem 3 the remaining sets are those containing (after Lemma 1) all corners such that, for every t, the non-corner points are not contained in three of the four pinwheel triangles; in particular they have at least 4 non-corner points. For these only f(X) <= 4 is known to me. The cases k >= 3 of the conjecture were not studied. Nothing was formalized in Lean.

## Prior art check

Read: the concluding remarks and the Appendix (Section 6) of arXiv:2310.02839v3. Web searches found no proof or disproof. Not reachable: Zenodo, Palomar, Semantic Scholar; several GitHub searches were rate-limited. So the check is incomplete, and the elementary results above may be known.

## References

- Balogh, Clemen, Dumitrescu, arXiv:2310.02839v3 (Lemmas 6.1, 6.2, 6.6; Conjecture 5.6).
- D. J. Newman, *A Problem Seminar*, Springer 1982 (as cited there; not consulted directly).
- Gordeev, arXiv:2603.22010 (asymptotic in k; seen only through search extracts and the brief).
- Aichholzer et al., *Sum of Squared Edges for MST of a Point Set in a Unit Square* (extract only).
