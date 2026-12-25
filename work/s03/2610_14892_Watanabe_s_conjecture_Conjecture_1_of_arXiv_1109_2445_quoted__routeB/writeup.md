# Watanabe's conjecture on independent sets in covers of bipartite graphs: partial results (route B)

**Source.** Y. Watanabe, *A conjecture on independent sets and graph covers*, arXiv:1109.2445, Conjecture 1; restated as open in Y. Watanabe, *Coefficientwise Extremality and Rigidity for Independent Sets in Bipartite Graph Covers*, arXiv:2610.14892.

**Statement.** G = (V,E) finite simple bipartite, M >= 1, H an M-cover of G given by permutations s_uv of [M] (uv in E, u left, v right). For a in N^V, Z_H(a) is the number of independent sets of H with exactly a_v vertices above each v, and P_G(a) is this number for the trivial cover. Conjecture: Z_H(a) <= P_G(a) always.

**Verdict: partial.** The conjecture is neither proved nor refuted here. Proved below, for every M and every profile a:

> **Theorem.** Let G be a finite bipartite graph with sides L, R and let H be an M-cover of G. Suppose there is a (possibly empty) set U = {u_1,...,u_k}, contained in one side, say L, with nested neighbourhoods N(u_1) ⊆ N(u_2) ⊆ ... ⊆ N(u_k), such that on every connected component of G − U the holonomy group of H is a 2-group. Then Z_H(a) <= P_G(a) for every a.

Consequences.
1. (U empty.) On **every** bipartite graph the conjecture holds for all covers whose holonomy group is a 2-group. This contains the case M = 2, and for M = 4, for example, all covers with holonomy in a dihedral group of order 8.
2. (U one vertex.) On every bipartite graph it holds for every cover that is flat, or has 2-group holonomy, after deleting one vertex.
3. If G − U is a forest for some U as above, the conjecture holds for G and **all** covers, since a cover of a forest is flat. With U = L this contains K_{m,n}. It also gives graphs outside the class of arXiv:2610.14892: let T be the tree with a centre w and three legs w – x_i – y_i – r_i, and add three vertices u_1, u_2, u_3, each adjacent to r_1, r_2, r_3. Then w, y_i, u_j are on one side and x_i, r_i on the other. The cycle u_1 r_1 y_1 x_1 w x_2 y_2 r_2 is an induced C_8, so the graph is not chordal bipartite. Contracting T − {r_1,r_2,r_3} to a point gives K_{3,4}, so the treewidth is at least 3. No vertex, and no edge with its two ends, separates the graph, so it is not a vertex or edge seam of smaller pieces.

For these graphs the case a = 1 says that the dual DP colour function equals the chromatic polynomial.

Not covered: for instance the cube Q_3 with general 3-covers. No two vertices on one side of Q_3 have nested neighbourhoods, and Q_3 minus a vertex contains cycles.

## Notation

[M] = {1,...,M}. A configuration is a family A_v ⊆ [M] (v in V) with |A_v| = a_v and s_uv(A_u) ∩ A_v = ∅ for each edge uv. These are exactly the independent sets counted by Z_H(a). For D = (D_v), v in R, D_v ⊆ [M], let N_s(D) = N_s^G(D) be the number of configurations with also A_v ∩ D_v = ∅ for all v in R. Thus Z_H(a) = N_s(∅), P_G(a) = N_1(∅). The profile a is fixed throughout (restricted to the vertices present when vertices are deleted). Relabelling the fibres by permutations g_v replaces s_uv by g_v s_uv g_u^{-1} and D_v by g_v D_v, and does not change N; the sizes |D_v| are unchanged.

## Lemma 1 (switching inside pairs)

Let 𝔅 be a set of pairwise disjoint 2-subsets ("blocks") of [M]. Suppose each s_uv maps blocks to blocks. Name the elements of each block β as β^-, β^+. Let s'_uv agree with s_uv outside the blocks, induce the same map on blocks, and send β^± to s_uv(β)^±. Let D'_v arise from D_v by replacing D_v ∩ β by {β^-} for each block β with |D_v ∩ β| = 1. Then |D'_v| = |D_v| and N_s(D) <= N_{s'}(D').

*Proof.* The type of a configuration records, for each v, the part of A_v outside the blocks and the number |A_v ∩ β| for every block β. We compare the configurations of one fixed type. Call (v,β) single if |A_v ∩ β| = 1. All constraints other than those between two singles, or between a single (v,β) and a D_v with |D_v ∩ β| = 1, are decided by the type, and in the same way for (s,D) and (s',D'): a block occupied 0 times never conflicts, a block occupied twice conflicts with any nonempty occupation of the matching block or any nonempty D_v ∩ β, and |D_v ∩ β| = |D'_v ∩ β|. If one of these is violated, both counts are 0. Otherwise let Γ be the graph on the singles that joins (u,β) to (v,s_uv β) for each edge uv when both are single; it is the same graph for s and s'. A configuration of this type is a choice of sign at each single. Along each edge of Γ the sign at one end determines the sign at the other. At a single with v in R and |D_v ∩ β| = 1 the sign is forced. So for (s,D) a component of Γ admits at most 2 choices, and at most 1 if it contains a forced single. For (s',D') the constraint along each edge of Γ is that the two signs differ, and each forced sign is + (and lies over R). Γ is bipartite, as it projects to G. So a component has exactly the two solutions "+ over R, − over L" and its negative, and the first one satisfies all forced signs. Hence each component has exactly 2 choices, or exactly 1 if it contains a forced single. Multiply over components and sum over types. ∎

## Lemma 2 (2-group holonomy)

If the holonomy group of the cover s on each component of G is a 2-group, then for every D there is D* with |D*_v| = |D_v| and N_s(D) <= N_1(D*).

*Proof.* Relabel along a spanning forest so that on each component all s_uv lie in the holonomy group, a 2-subgroup of S_M. By a further relabelling, constant on each component, all s_uv lie in one fixed Sylow 2-subgroup P. We take P in standard form: [M] is a disjoint union of sets O = {0,1}^k (one for each binary digit 1 of M), and P is the product over these O of the group of all automorphisms of the rooted binary tree with leaf set {0,1}^k, where the first j coordinates give the ancestor at depth j.

For j >= 1 let P_j be the subgroup of those w in P that act on each O = {0,1}^k with k >= j by w(x_1..x_k) = (w'(x_1..x_{k−j+1}), x_{k−j+2},...,x_k), with w' a tree automorphism of depth k−j+1, and trivially on each O with k < j. So P_1 = P (all orbits of size 1 are fixed), and P_j is trivial for j > log_2 M. Suppose all s_uv are in P_j. Take as blocks, in each O with k >= j, the pairs of points that differ exactly in coordinate x_{k−j+1}, with β^- having value 0 there. An element of P_j maps blocks to blocks, because w' maps siblings to siblings and keeps the later coordinates. In Lemma 1 the new s'_uv keeps coordinate x_{k−j+1}, hence has the form (w''(x_1..x_{k−j}), x_{k−j+1},...,x_k) with w'' the tree automorphism induced by w' one level up (for k = j it is trivial). So s'_uv is in P_{j+1}. Apply Lemma 1 for j = 1, 2, ... until all permutations are the identity. ∎

## Lemma 3 (flat covers prefer initial segments)

N_1(D) <= f(|D|), where f(d) := N_1(([d_v])_{v in R}) for d in {0,...,M}^R.

*Proof.* If some D_v is not an initial segment, there are i < j with j in D_v, i not in D_v. Apply Lemma 1 with s = 1 and the single block β = {i,j}, β^- = i. Then s' = 1, every D_w that contains j but not i has j replaced by i, and the others are unchanged. The count does not decrease, the sizes stay the same, and the sum of all elements of all D_w decreases strictly. Repeat until every D_v is an initial segment. ∎

## Lemma 4

f is nonincreasing in each coordinate and supermodular: f(d) + f(d') <= f(d ∧ d') + f(d ∨ d') (coordinatewise minimum and maximum).

*Proof.* Summing over the sets A_u, u in L, and then choosing the A_v, v in R, independently, gives f(d) = Σ_A Π_{v in R} g_{A,v}(d_v), where g_{A,v}(t) = C(M − |[t] ∪ ⋃_{u~v} A_u|, a_v) is nonnegative and nonincreasing in t. It is enough to treat one product. Let I = {v : d_v <= d'_v}, p = Π_I g(d_v), p' = Π_I g(d'_v), q = Π_{R∖I} g(d_v), q' = Π_{R∖I} g(d'_v). Then p >= p' and q <= q', and the claim is pq + p'q' <= pq' + p'q, i.e. (p − p')(q' − q) >= 0. ∎

## Lemma 5 (compression)

Let F : {0,...,M}^R → R be supermodular, E_v ⊆ [M] (v in R), d_v = |E_v|, 0 <= a <= M, and let W ⊆ R. Put F_A(E) = F(x), where x_v = |E_v ∪ A| for v in W and x_v = d_v for v not in W. Then Σ_{|A|=a} F_A((E_v)) <= Σ_{|A|=a} F_A(([d_v])).

*Proof.* As in Lemma 3 it is enough to show that the sum does not decrease when, for some i < j, every E_v (v in W) with j in E_v, i not in E_v is replaced by E'_v = E_v − j + i. Coordinates outside W are constant. Let τ = (i j). If A contains both or neither of i, j, then |E'_v ∪ A| = |E_v ∪ A|. The other A come in pairs {A, τA} with i in A, j not in A. For v with E_v containing both or neither of i, j, |E_v ∪ A| = |E_v ∪ τA|. For the other v the numbers |E_v ∪ A|, |E_v ∪ τA| are t, t+1 in some order; after the replacement E'_v contains i and not j, so |E'_v ∪ A| = t and |E'_v ∪ τA| = t+1. So the two vectors x(A), x(τA) become x(A) ∧ x(τA) and x(A) ∨ x(τA), and supermodularity gives the claim. ∎

## Proof of the Theorem

Let G_i = G − {u_1,...,u_{i−1}} for 1 <= i <= k+1, so G_{k+1} = G − U, and let f_i(d) = N_1^{G_i}([d_v]). Put N(u_0) = ∅.

**Claim C_i.** If D_v = ∅ for all v in R ∖ N(u_{i−1}), then N_s^{G_i}(D) <= f_i(|D|).

C_{k+1} holds (for all D) by Lemmas 2 and 3. C_1 with D = ∅ is the Theorem. Assume C_{i+1}, where 1 <= i <= k, and let D be as in C_i. Write u = u_i, W = N(u), s_v = s_uv. Since N(u_{i−1}) ⊆ W, D_v = ∅ for v not in W. If a_u > M both sides are 0. Otherwise, summing over A = A_u,

N_s^{G_i}(D) = Σ_{|A| = a_u} N_s^{G_{i+1}}(D^A), D^A_v = D_v ∪ s_v(A) for v in W, D^A_v = ∅ for v not in W.

D^A satisfies the hypothesis of C_{i+1}. Moreover |D_v ∪ s_v(A)| = |E_v ∪ A| with E_v = s_v^{-1}(D_v), |E_v| = |D_v| =: d_v. By C_{i+1}, then Lemma 4 for G_{i+1} and Lemma 5,

N_s^{G_i}(D) <= Σ_A f_{i+1}(|E_v ∪ A| on W, 0 off W) <= Σ_A f_{i+1}(|[d_v] ∪ A| on W, 0 off W).

Fix A. The sets [d] ∪ A, d = 0,...,M, form a chain, so one permutation π of [M] maps every one of them onto the initial segment of the same size; π fixes ∅. Relabelling all fibres of the trivial cover by π shows that the A-th term equals N_1^{G_{i+1}}([d_v] ∪ A on W, ∅ off W). The sum of these numbers over A is N_1^{G_i}([d_v] on W, ∅ off W) = f_i(d), because d_v = 0 off W. This is C_i. ∎

## Where the method stops

The nesting hypothesis is used at one point only: in the last step the sets [d_v] ∪ A (v in N(u)) and [d_v] (v not in N(u)) must form a chain. If some v outside N(u) has 0 < d_v < M this fails, and the intermediate sum Σ_A f_{i+1}(...) can be strictly larger than the trivial count. (A random test of the step without the nesting hypothesis failed for this reason, with intermediate sum 3 and trivial count 2.) So replacing D^A by its sizes loses too much for a general order of elimination.

A natural strengthening is the **list form**: N_s(D) <= f(|D|) for every cover s and every D. It implies the conjecture (D = ∅). It is proved above only for 2-group holonomy (Lemmas 2 and 3); it is not proved here in general.

## Computations

* `verify.py`: random brute-force tests, with M <= 6, at most 4 left and 5 right vertices, of (i) the list form with arbitrary gains (evidence only), (ii) Lemmas 1–3 combined, (iii) the claims C_i together with the intermediate sum of the induction step. Results are listed below.
* `potts_search.py`: a search for a counterexample at a = 1 in a larger, continuous family. Every edge of a complete graph K_n with a bipartition carries a gain and a weight t in [0,1]; an edge across multiplies by t the colourings that satisfy c_v = s(c_u), an edge inside a side multiplies by t those that do not. Such weights are limits of weights of bundles of parallel odd (across) or even (inside) paths, so a violation would give a bipartite counterexample. The normalised deficit was minimised numerically from random starts for (M,n) = (3,4), (3,5), (4,4), a few hundred starts each. It stayed positive in all runs. This is evidence only.

Results of `verify.py` (seeds 1 and 2, 150 s each): 99,412 instances of (i), 99,412 of (ii) (19,138 with strict inequality) and 166,888 of (iii) (38,484 strict). No violation.

Smallest normalised deficits found by `potts_search.py` (deficit relative to the trivial count, divided by the leading-order sum over nonflat triangles): 0.1667 for (3,4), 0.0645 for (3,5), 0.1875 for (4,4).

## Uncertain points and prior art

The proof was checked by hand and by the tests above. It has not been formalised in Lean. The equality case is not treated. Lemma 5 is close to the compression lemma used for chordal bipartite graphs in arXiv:2610.14892 (its Lemma 5.1), and Lemma 1 extends the known argument for M = 2. I found no earlier statement of the Theorem, but the literature search was limited: GitHub queries partly failed on rate limits, and Zenodo, Semantic Scholar and the Palomar registry could not be opened from this machine.

## References

* Y. Watanabe, arXiv:1109.2445. 
* Y. Watanabe, arXiv:2610.14892 (known cases and earlier work of Csikvári, Ruozzi, Kaul, Mudrock and Sharma are cited from there; those papers were not opened).
