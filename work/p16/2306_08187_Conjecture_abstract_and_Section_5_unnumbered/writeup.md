# Maximal algebraic connectivity at fixed effective resistance: the invariance conjecture is false (K_{2,3}), but true for trees

**Source.** "Maximal Algebraic Connectivity for Paths with Fixed Effective Resistance", arXiv:2306.08187, abstract and Section 5 (unnumbered conjecture following definition (3)).

**Verdict.** The conjecture is false. K_{2,3} is a counterexample, and so is K_{2,m} for every m >= 3. The disproof for K_{2,3} is checked in Lean (`solution.lean`). Positive results, proved here on paper only: the invariance statement holds for every tree, and the problem is solved explicitly for every path P_n (the paper does P_3 and P_4).

## Statement

G is a finite connected graph with n >= 2 vertices, with weights w > 0 on the edges and Laplacian eigenvalues 0 = l_1 < l_2(w) <= ... <= l_n(w). The total effective resistance is R(w) = sum over pairs of r(i,j) = n (1/l_2 + ... + 1/l_n) (identity (1) of the paper). The paper defines

    a(G) = max { l_2(w) : R(w) = R(G) },   R(G) = value for all weights 1,     (3)

and conjectures that for every graph this maximum is attained at weights invariant under all automorphisms of G.

Scaling w -> cw multiplies l_2 by c and R by 1/c. So the problem is to maximise the scale-free quantity

    F(w) = l_2(w) (1/l_2(w) + ... + 1/l_n(w)) = l_2(w) tr L^+ = l_2(w) R(w) / n.

## 1. Counterexample K_{2,3}

Let the sides be {0,1} and {2,3,4}. The graph is edge-transitive, so invariant weights are constant, and all of them give the eigenvalues c(2, 2, 3, 5). Hence F = 1 + 1 + 2/3 + 2/5 = 46/15 = 3.0667 for every invariant weighting.

Put weight 5 on the three edges at vertex 0 and 12 on the three edges at vertex 1. The nonzero eigenvalues are 17, 17, 18, 50, with eigenvectors (order 0,1,2,3,4):

- 17: (0,0,1,-1,0) and (0,0,1,0,-1)
- 18: (-5,2,1,1,1)
- 50: (-3,-18,7,7,7)

So F = 2 + 17/18 + 17/50 = 739/225 = 3.2844 > 46/15. After multiplying the weights by 739/5865 the resistance equals R(K_{2,3}) = 23/3, and l_2 = 17*739/5865 = 739/345 = 2.142 > 2. So no invariant weighting attains the maximum.

**The maximum on K_{2,3} does exist** (so the failure is not a matter of non-attainment). Take a maximising sequence for F, scaled so that the largest weight is 1, converging to weights w >= 0 with support H.

- *H disconnected with k components.* H has an edge, so k <= 4. Exactly k-1 of l_2,...,l_5 tend to 0. Each ratio l_2/l_j is at most 1, and the ratios with l_j not tending to 0 tend to 0. So limsup F <= k-1 <= 3 < 739/225.
- *H connected but not all of K_{2,3}.* Up to symmetry H lacks an edge at a degree-2 vertex v. So v is pendant at a (one vertex of the 2-side), and the other vertices a,1,2,b carry a connected subgraph of the 4-cycle a-1-b-2. The lemma below gives F <= 148/45 = 3.2889 < 10/3, while section 2 gives weights on K_{2,3} with F = 10/3. So H is not the limit of a maximising sequence.

Hence the limit is a positive weighting and is a maximiser. By the above it is not invariant.

*Lemma.* F <= 148/45 for a 4-cycle a-1-b-2 (possibly with one edge missing) with a pendant edge a-v.

*Proof.* For u with sum zero, u^T L^+ u = - sum_{i<j} u_i u_j r_ij, and this is <= |u|^2 / l_2. Let P = r(v,a), A = r(a,b), D = r(1,2), x = (r(a,1)+r(a,2))/2 and y = (r(b,1)+r(b,2))/2. Resistances add at the cut vertex a, so r(v,j) = P + r(a,j). Averaging the bound for u with the one for u after exchanging 1 and 2, with u in the order (v,a,1,2,b), gives

    u = (4,1,-4,0,-1):  1/l_2 >= (16P + 5A + 20x - 4y)/34
    u = (1,0,-1,3,-3):  1/l_2 >= (P + 3A + 3D - 2x + 6y)/20.

Two further inequalities hold:

- x <= A + y (triangle inequality).
- x + y <= A + D. For a cycle with edge resistances s*y_1,...,s*y_4 (sum of y_i = 1), the four adjacent resistances add to 2s*sum_{i<j} y_i y_j, and the two opposite ones add to s*(sum_{i<j} y_i y_j + y_1 y_3 + y_2 y_4). So 2(A+D) - 2(x+y) = 2s(y_1 y_3 + y_2 y_4) >= 0. A missing edge is the limit of weight 0.

Moreover tr L^+ = (1/5) * (sum of all r) = (4P + 2A + D + 4x + 2y)/5. The identity

    (17/37)*[first bound] + (20/37)*[second bound] + (1/148)(x - y - A) + (3/148)(x + y - A - D) = (45/148) tr L^+

holds coefficient by coefficient (checked exactly in `verify_exact.py`). The last two brackets are <= 0, so 1/l_2 >= (45/148) tr L^+. QED

## 2. All K_{2,m} with m >= 3

Put weight s on the edges at one vertex of the 2-side and 1 at the other. The characteristic polynomial of L is

    x (x-(s+1))^(m-1) (x^2 - (m+1)(s+1)x + m(m+2)s).

(Vectors supported on the m-side with sum 0 give s+1. The rest is a 3x3 quotient with trace (m+1)(s+1) and, by the matrix-tree theorem, product of nonzero eigenvalues m(m+2)s.)

*Uniform weights:* the eigenvalues are 2 (m-1 times), m, m+2, so F = m-1 + 4(m+1)/(m(m+2)).

*Broken weights:* choose s in (0,1) with s/(1+s)^2 = 1/(m+2), which is possible since 1/(m+2) < 1/4. Then the quadratic has roots s+1 and m(s+1), so l_2 = s+1 has multiplicity m and F = m + 1/m.

The difference is (m+1)(m-2)/(m(m+2)) > 0 for m >= 3, and it tends to 1. For m = 3 it is 10/3 against 46/15, with s = (3-sqrt 5)/2. K_{2,m} is edge-transitive, so invariant weights are uniform and the conjecture fails for each of these graphs.

**Why Fiedler's argument does not carry over.** With fixed total weight, l_2 is concave in w and the constraint is linear, so averaging over the automorphism group helps. Here one maximises the convex function R over the convex set {l_2 >= 1}, and averaging can hurt.

## 3. Trees: invariance holds

**Theorem.** Let T be a tree. For every weighting w > 0 there is an invariant weighting w' > 0 with R(w') = R(w) and l_2(w') >= l_2(w). In particular, if the maximum in (3) is attained, it is attained at invariant weights.

*Proof.* Let r_e = 1/w_e. For each edge e let A_e be one side of T - e, and z_e = 1_{A_e} - (|A_e|/n) 1. If L phi = x with sum x = 0, the flow through e is +-sum_{A_e} x = +-z_e^T x, so x^T L^+ x = sum_e r_e (z_e^T x)^2. That is,

    L^+ = sum_e r_e z_e z_e^T,

which is linear in r. So 1/l_2 = largest eigenvalue of L^+ is convex in r, and R = n tr L^+ is linear in r. Both are unchanged when r is permuted by an automorphism. Let r' be the average of r over Aut(T) and w' = 1/r'. Then w' is positive and invariant, R(w') = R(w), and 1/l_2(w') <= 1/l_2(w). QED

**The maximum need not exist, even for trees.** Take the double star with two leaves at each centre (6 vertices). Let u = (1,1,-1,-1)/2 on the leaves, and let X = (1/2) u u^T + (1/4) Q, where Q projects onto the two-dimensional space of leaf vectors with sum zero on each side. Then X >= 0, tr X = 1 and X1 = 0, so 1/l_2 >= tr(X L^+) = sum_e r_e z_e^T X z_e. For a leaf edge z^T X z = 1/4 = (3/10)|z|^2. For the central edge it is 1/2 = (3/10)(3/2) + 1/20. Hence 1/l_2 >= (3/10) tr L^+ + r_0/20, so F < 10/3 for all positive weights. With leaf weights 1 and central weight tending to infinity, F -> 10/3. So the "max" in (3) is only a supremum for this graph. This is a separate and minor defect of the literal statement; the counterexamples in sections 1 and 2 do not depend on it.

## 4. Paths: explicit solution for all n

**Theorem.** Let g(j) = sqrt(j(n-j)), 0 <= j <= n, and S = sum_{j=1}^n (g(j)-g(j-1))^2. For every weighting c_1,...,c_{n-1} > 0 of P_n (n >= 2),

    l_2 R <= S,

with equality if and only if, up to a common factor, c_j = g(j) / (2g(j) - g(j-1) - g(j+1)). In particular the maximum exists, is unique, and is symmetric (c_j = c_{n-j}). Since R(P_n) = n(n^2-1)/6, the paper's quantity is a(P_n) = 6S/(n(n^2-1)).

*Proof.* Let T_j = g(j)/sqrt(S) and x_j = T_j - T_{j-1}. Then sum x_j = T_n - T_0 = 0, |x| = 1, and the partial sums of x are T_j. By the formula in section 3, with |z_j|^2 = j(n-j)/n,

    1/l_2 >= x^T L^+ x = sum_j r_j T_j^2 = (1/S) sum_j r_j j(n-j) = (n/S) tr L^+ = R/S.

Equality holds iff x is an eigenvector of L^+ for 1/l_2, i.e. L x = l_2 x. Summing the first j coordinates, this says c_j (x_j - x_{j+1}) = l_2 T_j, which is the stated formula. It is positive because g is strictly concave. Conversely, for these weights L x = x with x strictly decreasing. An eigenvector of a weighted path Laplacian (a Jacobi matrix) with exactly one sign change belongs to the second eigenvalue, so equality holds. QED

*Checks against the paper.* n = 3: S = 4, a = 1. n = 4: a = 2 - 4 sqrt(3)/5. Both agree with its Theorem 5.1 and its P_4 result.

## 5. Lean

`solution.lean` (Mathlib only; axioms propext, Classical.choice, Quot.sound) defines the weighted Laplacian, its ordered eigenvalues, l_2, R = n*sum 1/l_j, positivity and invariance, and proves `¬ Statement` for the statement above with R(w) = R(G). The theorem `counterexample` shows that every admissible invariant weighting of K_{2,3} is strictly beaten. Submission id: own_arXiv_2306_08187_Conjecture_abstract_a_70d1497b. Sections 2, 3 and 4 and the existence of the maximum on K_{2,3} are not formalised.

R is defined in Lean by identity (1) of the paper, not by Definition 4.2 (the sum of pairwise resistances). The equality of the two is the Klein-Randic theorem quoted there.

## 6. Computations

- `verify_exact.py`: exact spectra, the K_{2,m} characteristic polynomial for m = 3..6, the certificate identity, random sanity checks.
- `check.py`: the path formula for n = 3..12 against random weights, the K_{2,m} values, and a numerical relaxation for the lemma.
- `explore.py`: numerical search over all connected graphs with 3 to 5 vertices and all trees with 3 to 8 vertices. For trees no significant gap appears. Among graphs with at most 5 vertices a gap appears for six: K_{2,3}, the 4-cycle with a pendant edge, and four graphs containing one of these (atlas numbers 37, 41, 44, 46, 48, 49). These are heuristic optimisations, not proofs. No graph with at most 4 vertices showed a gap.

## 7. What remains uncertain

- Which graphs satisfy the statement in general is open here.
- That 10/3 is the exact maximum on K_{2,3} is numerical only.
- Prior art: no proof or counterexample was found through GitHub, the local trackers or web search, but some GitHub queries were rate-limited and Zenodo, the Palomar registry and Semantic Scholar could not be searched. A follow-up, F. Menendez-Conde Lara, "Sobre la relacion entre el valor Fiedler y el indice de Kirchhoff de graficas con peso" (Padi 14(28)), could not be opened. According to a search extract it treats the same optimisation problem, with constant weights optimal for complete graphs. It may overlap with sections 3 and 4.

## References

- arXiv:2306.08187 (read in full text where cited).
- M. Fiedler, Absolute algebraic connectivity of trees, Linear and Multilinear Algebra 26 (1990) 85-106 (cited through the paper).
- D. Klein, M. Randic, Resistance distance, J. Math. Chem. 12 (1993) 81-95 (cited through the paper).
