# Conjecture 5.28 (Product of triangles) for the Ferrers polytopes P_d

**Source.** H. Beeloo-Sauerbier Couvée, A. Neri, *Irreducible Ferrers diagrams in the Etzion-Silberstein conjecture*, arXiv:2604.27868v1, Conjecture 5.28.

**Verdict.** True for all d >= 3. The proof below is complete, and is checked in Lean (`solution.lean`).

## Statement

Let d >= 3 and k = d-2. By Definition 5.11, P_d is the set of (x_1..x_k, y_1..y_k, z) in R^{2k+1} with

- x_j - x_{j+1} >= 0 and y_j - y_{j+1} >= 0 (1 <= j <= k-1), and x_j, y_j >= 0 (1 <= j <= k);
- j(z+d-1-j) + sum_{i=0}^{j-2} x_{k-i} - sum_{i=1}^{j} y_i >= 0 (1 <= j <= k);
- sum y_i - sum x_i = z(d-1).

**Conjecture 5.28.** P_d is combinatorially equivalent to the product of d-2 triangles.

Definition 5.18: combinatorially equivalent means that there is a bijection between the vertices which carries vertex sets of faces to vertex sets of faces and induces an inclusion- and dimension-preserving bijection of the faces.

The authors verified the case d <= 7 by computer.

## Remark: a short proof from the paper's own results

The paper shows that P_d is linearly isomorphic to L_d, a polytope cut out of the orthant R^{3k}_{>=0} by affine equations. Its Prop. 5.25 says that the supports of the vertices of L_d are exactly the 3^k sets containing one of x_i, y_i, z_i for each i. Every nonempty face of such a polytope is obtained by setting a set S of coordinates to 0, and is the convex hull of the vertices whose support misses S. So the vertex supports determine the face lattice, and those of (triangle)^k = {x_i+y_i+z_i = 1} are the same. The dimensions agree as well, being determined by the lattice. This already settles the conjecture. The proof below does not use Prop. 5.25 or the paper's isomorphisms, and is the one formalized.

## Proof

**Step 1: slacks.** Put x_{k+1} = y_{k+1} = 0. For i = 1..k let

- u_i = x_{k+1-i} - x_{k+2-i},
- v_i = y_i - y_{i+1},
- w_i = i(z+k+1-i) + sum_{t=0}^{i-2} x_{k-t} - sum_{t=1}^{i} y_t,

and w_0 = w_{k+1} = 0. The inequalities x_j, y_j >= 0 follow from u, v >= 0, so P_d is given by the equation and u, v, w >= 0. Read at i = 0 and i = k+1, the formula for w_i also gives 0; at i = k+1 this is the equation sum y - sum x = z(d-1). Taking second differences gives, on the hyperplane of the equation,

    u_i + v_i + 2 w_i - w_{i-1} - w_{i+1} = 2     (i = 1..k).      (1)

Conversely, every (u,v,w) in R^{3k} satisfying (1) comes from exactly one point of the hyperplane. Partial sums of u and v give x and y, and the equation gives z. The resulting w' satisfies the same tridiagonal system as w, which is nonsingular by Step 2, so w' = w.

**Step 2: maximum principle.** Let c_i in [0,1], w in R^k and w_0 = w_{k+1} = 0. If 2w_i <= c_i(w_{i-1}+w_{i+1}) for all i, then w <= 0.

*Proof.* Let h_j = j(k+1-j), so h_j > 0 for 1 <= j <= k and h_{j-1}+h_{j+1} = 2h_j - 2 >= 0. Let t = max w_i/h_i, attained at m, and suppose t > 0. Then w_j <= t h_j for 0 <= j <= k+1, so 2t h_m = 2w_m <= c_m t(2h_m - 2) <= t(2h_m - 2), a contradiction.

Consequently the system 2w_i - c_i(w_{i-1}+w_{i+1}) = g_i has exactly one solution for every g, and w >= 0 if g >= 0.

**Step 3: the same zero patterns.** Let Q = {q in R^{k x 3} : q >= 0, q_{i1}+q_{i2}+q_{i3} = 1}, the product of k triangles.

- *From P_d to Q.* Put N_i = w_{i-1}+w_{i+1} >= 0 and q_i = (u_i, v_i, 2w_i)/(2+N_i). By (1), q is in Q, and it has the same zeros as (u,v,w).
- *From Q to P_d.* Given q, solve 2w_i = q_{i3}(2 + w_{i-1}+w_{i+1}) by Step 2; then w >= 0. Put u_i = q_{i1}(2+N_i) and v_i = q_{i2}(2+N_i). Then (1) holds, so this is a point of P_d by Step 1, with the same zeros as q.

**Step 4: faces are given by zero patterns.** Let P be a polyhedron {s_i >= 0 (i in I), affine equations}, with I finite. For p in P let G(p) be the set of q in P such that s_i(p) = 0 implies s_i(q) = 0.

- Each G(p) is a face: it is where the functional -sum_{s_i(p)=0} s_i is maximal on P.
- Each nonempty face F equals G(p) for some p in F. Choose p in F with the fewest zero slacks. For q in F, the midpoint of p and q lies in F and its zeros are the common zeros of p and q; by minimality every zero of p is a zero of q, so q is in G(p). Conversely, if q is in G(p), then p + e(p-q) is in P for small e > 0. As the functional l defining F is maximal at p, l(q) >= l(p), so q is in F.
- The direction space of aff G(p) is D(p), the set of directions along which the equations and the constraints tight at p stay tight. Also p is a vertex if and only if D(p) = 0. Both hold because p +- e w is in G(p) for w in D(p) and small e > 0.

**Step 5: dimensions.** Let p in P_d and q in Q have the same zero pattern, and let S be the set of nonzero slacks. In slack coordinates D(p) is the kernel of (u,v,w) -> u + v + Aw on R^S, where A is the tridiagonal (-1,2,-1) matrix, and D(q) is the kernel of the row sums on R^S. Both maps R^S -> R^k are onto:

- S meets every row. For Q this is clear. For P_d, if u_i = v_i = w_i = 0 then (1) would give -N_i = 2, which is impossible.
- For Q, ontoness follows immediately.
- For P_d, let r be a right-hand side. Solve (Aw)_i = r_i in the rows with w_i in S, with w_i = 0 in the others (Step 2 with c_i in {0,1}). In each remaining row use u_i or v_i, whichever is in S, to correct the value.

So dim D(p) = |S| - k = dim D(q).

**Conclusion.** Send a face F of P_d to the set of points of Q having the same zero pattern as some point of F. By Steps 3 and 4 this maps G(p) to G(q) whenever p and q have the same pattern, so it is an inclusion-preserving bijection between the faces, with inverse defined in the same way. By Step 5 it preserves dimensions, and matches vertices with vertices. A vertex v lies in F if and only if the corresponding vertex lies in the image of F. This is combinatorial equivalence in the sense of Definition 5.18. QED

**Corollary.** The f-vector of P_d is the coefficient vector of (3+3x+x^2)^{d-2} for every d >= 3, as observed in the paper for d <= 7.

## Verification

- **Lean.** `solution.lean`: `theorem solution : Statement`, accepted by the project's checker (id `own_arXiv_2604_27868_Conjecture_5_28_bcfee533`; axioms propext, Classical.choice, Quot.sound). Faces are Mathlib's exposed subsets (`IsExposed`, including the empty set and the whole polytope), vertices are `Set.extremePoints`, and a triangle is `stdSimplex ℝ (Fin 3)`. `CombEquiv` asks for the vertex bijection, the order isomorphism of the faces, their compatibility, and equality of dimensions.
- **Computation.** `check.py`, in exact arithmetic and directly from Definition 5.11, tests (1) at random points and checks that the supports of the vertices are the 3^k transversals, for 3 <= d <= 8. For d <= 5 all vertices are found by brute force. For d = 6, 7, 8 the 3^k candidate points are built and checked to lie in P_d, but the absence of other vertices is not tested independently.

## What remains uncertain

Nothing in the mathematics. On novelty: web searches, the local trackers and arXiv copy found no earlier resolution, and neither arXiv:2608.08478 nor arXiv:2607.08239 mentions it. Some GitHub keyword searches failed because of rate limits, and Zenodo, Semantic Scholar and the Palomar registry could not be reached. The authors' own SageMath repository was not opened.

## References

- arXiv:2604.27868 (the source).
- arXiv:2608.08478, *A counterexample to the Etzion-Silberstein conjecture*, and arXiv:2607.08239, *On the Etzion-Silberstein conjecture for block Ferrers diagrams*: later papers, searched only for mentions of the polytope.
- G. M. Ziegler, *Lectures on Polytopes* (standard background; not consulted).
