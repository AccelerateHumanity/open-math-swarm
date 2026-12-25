# A counterexample to Conjecture 1.2 of "On non-degenerate Berge–Turán problems"

**Source.** D. Gerbner, *On non-degenerate Berge–Turán problems*, arXiv:2301.01137 (Graphs Combin. 40 (2024)), Conjecture 1.2.

**Statement.** If χ(F) > k (k ≥ 3) and n is sufficiently large, then ex_k(n, Berge-F) = ex(n, K_k, F).

**Verdict: false.** For k = 122 there is a graph F with χ(F) = 123 such that ex_k(n, Berge-F) ≥ ex(n, K_k, F) + 1 for *every* sufficiently large n. (The same proof works for k = 2^p − p + 1 for every p ≥ 7 for which there is a binary code of length p, minimum distance ≥ 4 and at least p words; p = 7 is used here.) This does not contradict the cases proved in the paper (k ≤ 4; χ(F) large in terms of k; colour-critical vertex): here χ(F) = k+1 with k large.

The proof is by hand, with one cited theorem (Ma–Qiu stability, Theorem 2.1 of the source). The finite verifications in `check_F.py` cover the colouring, the K_r-property and the embeddings, not Lemma 2. The reduction in section 1 is checked in Lean (`draft.lean`); the asymptotic part is not formalized.

## 0. Parameters

r = k = 122, p = 7, so r + p = 2^p + 1. W ⊂ {+,−}^p is the simplex code: q = 8 words, pairwise distances 4. P denotes [p].
h = r+1, m = r+q+1, M2 = hm(p−2)+2, M3 = hm(p−1)+5. δ is a constant, sufficiently large in terms of r, p, h, m. "Colours" are 0,1,…,r; "roles" (classes) are 1,…,r. Class r plays a special part ("loose class").

Let e_j(x_1,…,x_r) be the elementary symmetric polynomial. W0 := (n/r)^{r−1}. t_r(n) is the number of K_r in the Turán graph T(n,r).

## 1. The reduction

**Lemma 1.** Let every edge of F lie in a K_k of F. Let G be F-free on n vertices with N(K_k,G) = ex(n,K_k,F). Let e be a k-set of vertices which is not a clique, such that for each non-adjacent pair u,v in e, the edge uv lies in no K_k of G+uv. Then ex_k(n,Berge-F) ≥ ex(n,K_k,F)+1.

*Proof.* Let H consist of the vertex sets of all K_k of G, and e. Suppose H contains a Berge-F. Different edges of F use different hyperedges, so at most one edge of F is assigned to e, all others are edges of G. So F ⊂ G+uv for one pair uv ⊂ e, non-adjacent in G as G is F-free, and the copy of F uses uv. But then uv lies in a K_k of G+uv, a contradiction. ∎

## 2. The graph F

**Core.** Classes C_1,…,C_r, complete r-partite between them; vertices of C_l have colour l. For l < r, C_l is a disjoint union of blocks C_l^1,…,C_l^h of size δ. C_r is the disjoint union of the "private sets" D introduced below, each of size δ (there are more than h of them, so |C_l| ≥ hδ for all l).

A **standard vertex** of role ρ < r and block t is adjacent, in the core, to exactly the sets C_l^t (l ∈ [r−1]∖{ρ}) and to one private set D ⊂ C_r. Private sets of different vertices are disjoint, except that the two ends of the edges zz', a_Xb_X, a_xb_x, a_yb_y, xy below share theirs.

**Gadgets** (vertex: role, colour, block).
* (G1) for t ∈ [h], i ∈ [p−1], s ∈ [m]: an edge zz' (z = z_{t,i,s}), both standard, role i, block t; colours i, 0.
* (G2) X (role p, colour p, block 3), Y (p, 0, 1), Y' (p, 0, 2), edges XY, XY'. a_X, b_X (role 1, colours 1, 0, block 4) with a_X, b_X, X a triangle. For each l ∈ [r−1]∖{1,2,p}: s_l (role l, colour l, block 3), adjacent to Y and Y'.
* (G3) x (role p+1, colour p+1, block 1), y (role p+1, colour 0, block 1), edge xy. a_x, b_x (role 1, colours 1, 0, block 4) with a_x, b_x, x a triangle. a_y, b_y (role 1, colours 1, 2) with a_y, b_y, y a triangle; these two are not standard: in the core they are adjacent to C_l^5 for l ∈ [r−1]∖{1,2} and to their common private set, and in place of class 2 they are adjacent to c_1,…,c_δ. Here c_j is standard (role 2, colour 0, block 6), adjacent to a_y, b_y, x. For each l ∈ [r−1]∖{1,2,p+1}: s'_l (role l, colour l, block 6), adjacent to y and to all c_j.
* (G4) for every edge vv' between two vertices of G1–G3: a clique of r−2 new vertices (**g-vertices**), all adjacent to v and v' and to nothing else outside the clique; coloured with r−2 of the r−1 colours different from those of v, v'.

The colouring is proper (inspect; also `check_F.py`), so χ(F) ≤ r+1. A pair z,z' together with one core vertex from each of the r−1 classes ≠ i that they see is a K_{r+1}. So **χ(F) = r+1 = 123 > k**.

**Every edge of F lies in a K_r.** Core edges: clear. Edge from a standard vertex to the core: add one core neighbour in each other class ≠ ρ. Edge from a_y (or b_y) to the core: a_y, b_y and one core vertex from each of the classes 3,…,r. Edges between gadget vertices, and edges at g-vertices: by G4.

The gadget vertices of colour 0 (without core and g) are independent. There are M3+δ of them: hm(p−1) vertices z', and Y, Y', b_X, y, b_x, and the δ vertices c_j. A clique of r−2 g-vertices can be coloured without colour 0 (if neither v nor v' has colour 0, exactly the r−2 other non-zero colours remain; otherwise colour 0 is not allowed anyway and r−1 non-zero colours remain). So F has an (r+1)-colouring with a class of size M3+δ, thus σ(F) ≤ M3+δ.

## 3. A lower bound construction

For n large let G0 have vertex set V_1 ∪…∪ V_r ∪ B, |B| = q, |V_i| as equal as possible, V_i independent for i > p, V_i = V_i^+ ∪ V_i^− with halves of equal size up to 1 for i ≤ p, all edges between different V_i's. In V_i, i ≤ p, put a C_4-free bipartite graph between V_i^+ and V_i^− of maximum degree ≤ δ−1 with (δ−1)|V_i|/2 − O(1) edges. B = {u_w : w ∈ W} is independent; u_w is adjacent to V_i^{w_i} (i ≤ p) and to V_i (i > p). Vertices outside B are called normal. Note:
 (α) N(u) contains no edge inside any V_i, for u ∈ B;
 (β) two vertices of B have common neighbours in at most r−4 of the V_i;
 (γ) neighbours of vertices of B are normal.

**Lemma 2.** G0 is F-free.

*Proof.* Suppose φ: F → G0 is an embedding. We identify vertices with their images; "v ∈ B" means φ(v) ∈ B.

*Step 1 (core).* C_l has at least (r+1)δ − q > r(δ−1) normal vertices, so some V_i contains ≥ δ of them. If V_i contains ≥ δ vertices of C_l, it contains no vertex of C_{l'}, l' ≠ l, as this would have inner degree ≥ δ. So there is a permutation π of [r] with all normal vertices of C_l in V_{π(l)}.

Call a normal gadget vertex v of role ρ *displaced* if it is not in V_{π(ρ)}. If a standard normal v lies in V_{π(l)}, l ≠ ρ, then it is adjacent to a δ-set of C_l (a block or a private set); since inner degrees are ≤ δ−1, that δ-set meets B. In addition, for l < r, at most one normal standard vertex attached to C_l^t lies in V_{π(l)}: two of them would have ≥ δ−q ≥ 2 common inner neighbours, a C_4.

*Step 2 (no vertex of C_l, l < r, is in B).* Let u ∈ C_l^t ∩ B, l < r. Choose i ∈ {1,2}∖{l}. u is adjacent to z_{t,i,s}, z'_{t,i,s} for all s ∈ [m]; by (γ) these are normal. At most r−2 of them are displaced into a V_{π(l')} with l' < r, and those displaced into V_{π(r)} belong to at most q values of s, as the private sets are disjoint. As m > r+q, for some s both z and z' lie in V_{π(i)}. This is an edge inside V_{π(i)} within N(u), contradicting (α).

Consequently a standard normal vertex can only be displaced into V_{π(r)}, and only if its private set meets B.

*Step 3 (at most one vertex of C_r is in B).* Two such vertices would both be adjacent to all C_l, l < r, which are normal, so they would have common neighbours in r−1 parts, against (β). Let u_0 denote the vertex of C_r ∩ B if it exists. If u_0 exists, *no vertex of G1–G3 is in B*: each of these is adjacent to normal core vertices in at least r−3 of the classes 1,…,r−1, and u_0 is adjacent to all those; this contradicts (β).

*Step 4.* For i ≤ p−1 we have π(i) ∈ P: among the hm > q+1 disjoint edges z_{t,i,s}z'_{t,i,s} at most q meet B and at most one has a private set containing u_0; another one lies inside V_{π(i)}, so V_{π(i)} contains edges. Hence at most one of π(p), π(p+1), π(r) is in P.

*Step 5 (case π(p) ∉ P).* V_{π(p)} is independent.

(5a) There is no u_0. Then no standard normal vertex is displaced. If X ∈ B, then a_X, b_X are normal by (γ), so they form an edge inside V_{π(1)} in N(X), against (α). So X ∈ V_{π(p)}. As V_{π(p)} is independent, Y and Y' are not in it, so Y, Y' ∈ B. They have the common neighbours X and s_l (l ∈ [r−1]∖{1,2,p}), normal by (γ) and not displaced, so in r−3 different parts. This contradicts (β).

(5b) u_0 exists. Then all vertices of G1–G3 are normal. Since V_{π(p)} is independent, X is displaced or both Y and Y' are. A displaced standard vertex has u_0 in its private set, and those of X, Y, Y' are disjoint; so X is displaced, X ∈ V_{π(r)}, and u_0 lies in the private set of X. X has δ−1 ≥ 1 core neighbours in V_{π(r)}, so π(r) ∈ P, so π(p+1) ∉ P. But x and y are not displaced, so xy is an edge inside V_{π(p+1)}, a contradiction.

*Step 6 (case π(p) ∈ P).* Then π(p+1), π(r) ∉ P. As V_{π(r)} is independent and at most one vertex of a private set is in B, no standard normal vertex is displaced. V_{π(p+1)} is independent, so x or y is in B. If x ∈ B, then a_x, b_x are normal and form an edge inside V_{π(1)} in N(x), against (α). So y ∈ B, and u_0 does not exist (Step 3), so the core is normal. By (γ), x, a_y, b_y, s'_l are normal. a_y and b_y are adjacent to δ normal vertices of C_l for each l ≥ 3, so both lie in V_{π(1)} ∪ V_{π(2)}. They do not lie in the same part by (α). So one of them, v, lies in V_{π(2)}. The vertices c_1,…,c_δ are neighbours of v; those which are normal are not displaced and lie in V_{π(2)}, so they are at most δ−1. So some c_j ∈ B. Now y and c_j are distinct vertices of B with common neighbours x, s'_l (l ∈ [r−1]∖{1,2,p+1}), a_y, b_y, in r−1 different parts, against (β). ∎

**Count.** Let γ(x) := e_{r−1}(x) − 1, and γ0 := γ(½,…,½ (p times), 1,…,1) = 2^{−p}(2p + r − p) − 1 = (r+p)/2^p − 1 = 2^{−p} > 0. Counting the K_r of G0 with no edge inside a part and no vertex of B, with exactly one edge inside a part and no vertex of B, and with one vertex of B, we get

 ex(n,K_r,F) ≥ N(K_r,G0) ≥ t_r(n) + [ (r−1)·p(δ−1)/2 + qγ0 − o(1) ]·W0.  (1)

(An edge inside a part is in (r−1)(n/r)^{r−2}(1+o(1)) of the cliques counted; there are p(δ−1)/2·(n/r) such edges up to O(1); omitting the q vertices of B from the parts costs q(1+o(1))W0.)

## 4. Structure of extremal graphs: preparation

From now on G is an F-free graph on n vertices with N(K_r,G) = ex(n,K_r,F). Constants: F is fixed; κ > 0 is small in terms of r,p,δ; η > 0 is small in terms of F and κ; n → ∞. C_r denotes constants depending on r only. O(η) may have constants depending on F.

**4.1.** By Ma–Qiu stability G is o(n²)-close to T(n,r). Let A_1,…,A_r be a partition with the fewest edges inside the parts. Then there are o(n²) inner edges; since N(K_r,G) ≥ t_r(n) and only o(n^r) copies use inner edges, |A_i| = n/r + o(n) and only o(n²) pairs between different parts are missing. By minimality each v ∈ A_i has at least as many neighbours in every A_j as in A_i. All but o(n) vertices are *typical*: they miss o(n) vertices in each other part.

**4.2.** Every vertex v is in at least (1−o(1))W0 copies of K_r. (Take |V(F)| typical vertices S ⊂ A_1; delete v and add a new vertex joined to all common neighbours of S. A copy of F using the new vertex could use an unused vertex of S instead, so the new graph is F-free, and the new vertex is in (1−o(1))W0 copies.) For a vertex v let x_{v,i} := |N(v) ∩ A_i|/(n/r). As there are o(n²) inner edges, v is in at most (e_{r−1}(x_v)+o(1))W0 copies of K_r, so

 e_{r−1}(x_v) ≥ 1 − o(1), i.e. γ(x_v) ≥ −o(1).  (2)

In particular at most one coordinate of x_v is below some constant c_r > 0.

**4.3.** Let B be the set of vertices with at least ηn neighbours in their own part (so in all parts). Vertices outside B are *normal*, A_i* := A_i∖B. By (2) a normal v ∈ A_i misses at most C_rηn vertices of each A_j, j ≠ i.

|B| is bounded by a constant K(η,F): for u ∈ B, ∏_i x_{u,i} ≥ c(η) > 0. If |B| is large, then for a positive fraction of the r-tuples in ∏A_i the tuple lies in at least σ(F) sets ∏N_i(u); so some S ⊂ B of size σ(F) has linearly many common neighbours in each part; choosing typical ones one gets S and a K_r(|V(F)|) completely joined to S, which contains F.

The same argument for a sub-family gives, with N_i(u) := N(u) ∩ A_i,

 Σ_{u∈B} ∏_i x_{u,i} ≤ σ(F) − 1 + o(1).  (3)

**4.4 (an inequality).** For x ∈ [0,1]^r: γ(x) ≤ (r−1)∏x_i. Both sides are affine in each variable, so it is enough to check x ∈ {0,1}^r: all ones: r−1 = r−1; one zero: 0 = 0; more zeros: −1 < 0.

**4.5 (greedy embedding).** Below we place a bounded number of vertices of F at prescribed vertices and choose all other vertices of F one after the other as *typical* vertices in prescribed parts, adjacent to the at most |V(F)| relevant vertices already chosen. A normal vertex forbids at most C_rηn vertices of another part, a typical one o(n). So this works if (i) each new vertex has to be adjacent only to previously chosen vertices in other parts, and to vertices of B, and (ii) when it must be adjacent to vertices of B, the common neighbourhood of these in the part has at least ηn vertices if all other vertices it has to be adjacent to are typical, and at least a constant c' ≫ |V(F)|C_rη times n otherwise. The g-cliques for an edge vv' can be chosen if v and v' have suitably large common neighbourhoods in r−2 parts; for two normal vertices in different parts there are r−2 such parts automatically. "Role ρ ↦ part A_i" means that C_ρ is placed in A_i and the vertices of role ρ are placed there unless stated otherwise.

## 5. Structure lemmas

Let J_i := G[A_i*], e_i := e(J_i).

**(a)** *J_i does not contain N1 := M3+δ disjoint stars K_{1,δ}. Hence, after deleting at most N1(δ+1) vertices of A_i*, J_i has maximum degree ≤ δ−1, and* e_i ≤ (δ−1)|A_i|/2 + O(η)n.
*Proof.* Suppose it does. Map role r to A_i and the other roles to the other parts arbitrarily. Place all M3+δ colour-0 vertices of G1–G3 at the centres, and their private sets at the leaves; the other private sets are arbitrary typical vertices in A_i. All other gadget vertices are placed in the part of their role, with the exception of b_y, which is placed in the part of role 2. Then every edge of F has its ends in different parts, except those between centres and their leaves: the centres are pairwise non-adjacent in F, and not adjacent to C_r outside their private sets, and no gadget vertex has role r. The vertex b_y is not adjacent to C_2, and a_y, x, c_j, y are in other parts. So 4.5 gives F ⊂ G. For the second part take a maximal family of disjoint stars; the deleted vertices have inner degree ≤ ηn. ∎

Call A_i *rich* if e_i ≥ κn. By (a) a rich part contains a matching of linearly many typical inner edges (delete the O(1) vertices, then the degrees are bounded). If e_i ≥ (½+κ)|A_i|, it also contains linearly many disjoint typical inner paths with 3 vertices.

**(b)** *There are not p+1 rich parts one of which has e_i ≥ (½+κ)|A_i|.*
*Proof.* Map role p to that part and roles 1,…,p−1,p+1 to the other rich parts. Place everything in the part of its role: YXY' at a typical inner path, the edges zz', a_Xb_X, a_xb_x, a_yb_y, xy at typical inner edges, other vertices at typical vertices. These are all the edges of F inside a role. ∎

**(c)** *If there are at least two rich parts, no M2 vertices of B have linearly many common neighbours in every part. So* Σ_{u∈B} ∏x_{u,i} ≤ M2 − 1 + o(1).
*Proof.* Map roles 1 and p+1 to rich parts. Place the hm(p−2) vertices z'_{t,i,s} with 2 ≤ i ≤ p−1, and Y, Y', at the M2 vertices of S ⊂ B; no two of these are adjacent in F. All other vertices are placed at typical vertices in the part of their role; those that are F-neighbours of a vertex placed in S (these are core vertices, the z_{t,i,s} with i ≥ 2, X, the s_l, and g-vertices) are chosen in the common neighbourhood of S. The edges z_{t,1,s}z'_{t,1,s}, a_Xb_X, a_xb_x, a_yb_y, xy are placed at typical inner edges; their ends are not F-neighbours of vertices placed in S, so they need not lie in N(S). The second part is the averaging argument in 4.3. ∎

**(d) Counting.** Each copy of K_r has no inner edge and no vertex of B; or exactly one inner edge (of normal vertices) and no vertex of B; or exactly one vertex of B and no inner edge at normal vertices; the other copies are O(n^{r−2}) + O(η)W0 in number (inner edges are O(n) in number by (a); triangles inside a part are O(n); |B| = O(1)). With E := Σe_i/(n/r),

 N(K_r,G) ≤ t_r(n) + [ (r−1)E + Σ_{u∈B} γ(x_u) + O(η) + o(1) ]·W0.  (4)

(The first term is ∏|A_i*| ≤ t_r(n−|B|) = t_r(n) − (|B|+o(1))W0.) Compare with (1):

 (r−1)E + Σ_{u∈B}γ(x_u) ≥ (r−1)p(δ−1)/2 + qγ0 − O(η) − o(1).  (5)

**(e)** *There are exactly p rich parts, and each has* e_i ≥ ((δ−1)/2 − M2 − 1)·n/r.
*Proof.* Let p' be the number of rich parts. The parts which are not rich contribute at most r²κ to E.
 – p' ≤ 1: E ≤ (δ−1)/2 + small, and by 4.4 and (3) Σγ ≤ (r−1)(M3+δ). The left side of (5) is ≤ (r−1)(3δ/2 + M3 + 1) < (r−1)·7(δ−1)/2, for δ large.
 – 2 ≤ p' ≤ p−1: by 4.4 and (c) the left side is ≤ (r−1)((p−1)(δ−1)/2 + M2 + 1), too small for δ large.
 – p' ≥ p+1: by (b) E ≤ r(½+κ)+small, and Σγ ≤ (r−1)M2; too small for δ large.
So p' = p. If one rich part had fewer edges than claimed, the left side of (5) would be at most (r−1)(p(δ−1)/2 − M2 − 1 + small + M2 − 1) + O(η), a contradiction. ∎

Rename the parts such that A_1,…,A_p are rich. Since δ is large, each rich part contains linearly many disjoint typical inner edges and 3-vertex paths, where "linearly many" means at least c(F)n with c(F) independent of η.

**(f)** *For j > p there is no edge inside A_j*.*
*Proof.* Let vv' be such an edge (its ends normal, perhaps not typical). Map role p+1 to A_j, roles 1,…,p to the rich parts. Place xy at vv'; the edges zz', a_Xb_X at typical inner edges, a_xb_x and a_yb_y at typical inner edges in the neighbourhood of v and v' (these miss only C_rηn vertices of the part), YXY' at a typical inner path. ∎

**(g)** *For u ∈ B and i ≤ p there is no edge of J_i inside N(u).*
*Proof.* Let vv' be such an edge. Map role p to some A_j with j > p, role 1 to A_i, and the other roles in [p+1] to the other rich parts. Place X at u and a_Xb_X at vv'. Y and Y' are placed at typical vertices of N(u) ∩ A_j, the core neighbours of X at typical vertices of N(u) (which have to be adjacent only to u and to typical vertices); zz', a_xb_x, a_yb_y, xy at typical inner edges. For the g-cliques of Xa_X and Xb_X we need common neighbours of u and v (or v') in r−2 parts: u has at least c_r n/r neighbours in all but one part, and v misses only C_rηn vertices in each part ≠ A_i; so there are r−2 suitable parts among the r−1 parts ≠ A_i. For XY and XY' all vertices are typical apart from u, and u has ≥ ηn neighbours in each part. ∎

**(h)** *For every u ∈ B:* x_{u,i} ≥ 0.4 *for all i, and* x_{u,j} > 1 − 1/p *for j > p.* *Also* x_{u,i} ≤ ½ + ε_i for i ≤ p, where ε_i := λ_i/(δ−1) + O(η) + o(1) and λ_i := max(0, (δ−1)/2 − e_i/(n/r)) ≤ M2+1.
*Proof.* By (a) and (g), apart from O(η)n edges every edge of J_i has an end in A_i*∖N(u) and this end has degree ≤ δ−1. So e_i/(n/r) ≤ (δ−1)(1−x_{u,i}) + O(η) + o(1), which gives the upper bound. Here ε_i ≤ (M2+1)/(δ−1)+O(η)+o(1) is as small as we like, by the choice of δ. Now use (2) and the monotonicity of e_{r−1}. Up to errors that tend to 0 with ε = max ε_i: if j > p, then
 1 ≤ e_{r−1}(½,…,½,1,…,1,x_{u,j}) = 2^{−p}[1 + x_{u,j}(2p + r − p − 1)] = 2^{−p}[1 + 2^p x_{u,j}], so x_{u,j} ≥ 1 − 2^{−p}, and 2^{−p} < 1/p.
 If i ≤ p, then 1 ≤ 2^{1−p}[1 + x_{u,i}(2(p−1) + r − p)] = 2^{1−p}[1 + (2^p−1)x_{u,i}], so x_{u,i} ≥ (2^{p−1}−1)/(2^p−1) = 63/127 > 0.4. ∎

**(i)** *Any two u,w ∈ B have no common normal neighbour in at least 3 of the parts A_1,…,A_p.*
*Proof.* Suppose they have normal common neighbours in all but at most two of A_1,…,A_p. By (h) (coordinates > 1−1/p) they have linearly many typical common neighbours in each A_j, j > p. Map role p to some A_j, j > p, roles 1 and 2 to rich parts that include the exceptional ones, roles 3,…,p−1,p+1 to the other rich parts, the remaining roles to the remaining parts. Place Y at u, Y' at w, X at a typical common neighbour in A_j, s_l (l ∈ [r−1]∖{1,2,p}) at a normal common neighbour in the part of role l, a_Xb_X at a typical inner edge in N(X), and zz', a_xb_x, a_yb_y, xy at typical inner edges. The core neighbours of Y and of Y' are different vertices (blocks 1 and 2, disjoint private sets), chosen typical in N(u) resp. N(w); the core neighbours of s_l are typical neighbours of s_l, not required to be adjacent to u or w. By (h) u and w have linearly many neighbours (≥ 0.3n/r) in every part, so the g-cliques for Ys_l, Y's_l, XY, XY' exist. So F ⊂ G. ∎

**(j)** *q ≤ |B| ≤ 3^p.*
*Proof.* By (i) the sets ∏_{i≤p}(N_i(u)∩A_i*), u ∈ B, are pairwise disjoint in ∏_{i≤p}A_i*, and each has density ≥ 0.4^p − O(η) − o(1) > 3^{−p}. So |B| ≤ 3^p. All partial derivatives of e_{r−1} on [0,1]^r are ≤ r−1 (up to o(1) if coordinates are 1+o(1)), so γ(x_u) ≤ γ0 + (r−1)Σε_i. The parts j > p have e_j = 0 by (f), and E ≤ p(δ−1)/2 − Σλ_i + O(η) by (a). So (5) gives
 −(r−1)Σλ_i + |B|γ0 + 3^p(r−1)Σλ_i/(δ−1) ≥ qγ0 − O(η) − o(1).
If δ > 3^p+1 the λ-terms are together ≤ 0. So |B|γ0 ≥ qγ0 − O(η) − o(1), and |B| > q−1. ∎

**(k)** *No copy of K_r in G contains two vertices of B.*
*Proof.* Let Q be a K_r in G and J := Q ∩ B.
 If |J| = 2, J = {u,w}, then the r−2 other vertices are normal common neighbours of u and w. They lie in at most r−3 parts by (i), and at most one of them in each part, since N(u) contains no inner edge of normal vertices by (f) and (g). A contradiction.
 If |J| ≥ 3, take three vertices of J. By (h) each is adjacent to at least 0.4n/r vertices of A_1; as 3·0.4 > 1, two of them, u and w, have linearly many common neighbours in A_1. u and w are adjacent. We embed F: map role p to some A_j, j > p, role 1 to A_1, the other roles in [p+1] to the other rich parts. Place X at u, a_X at w, b_X at a typical common neighbour of u and w in A_1. The g-clique of the edge Xa_X is placed at the r−2 other vertices of Q. The core neighbours of a_X and b_X (block 4 and their private set) are typical vertices of N(w); those of X (block 3 and its private set) typical vertices of N(u); these sets are disjoint and no core vertex has to be adjacent to both u and w. Y, Y' are typical vertices of N(u) ∩ A_j; zz', a_xb_x, a_yb_y, xy typical inner edges. The g-cliques of Xb_X and a_Xb_X exist by (h), as b_X is typical. All vertices are chosen outside Q (apart from u, w and the g-clique). In F the vertex a_X is adjacent only to X, b_X, its core neighbours and g-vertices. So F ⊂ G, a contradiction. ∎

## 6. Conclusion

Let G' be obtained from G by deleting all edges with both ends in B. By (k) N(K_r,G') = N(K_r,G) = ex(n,K_r,F), and G' is F-free. By (j) |B| ≥ q = 8 ≥ p = 7; let U ⊂ B, |U| = p. By (h) every part A_j, j > p, contains linearly many common neighbours of U (each of the p vertices misses less than a 1/p-fraction, with a constant to spare). Choose typical such vertices, one in each of the r−p parts, pairwise adjacent; let C be the set of these. Put e := U ∪ C, |e| = r = k.

The non-adjacent pairs of e in G' are the pairs u,v ∈ U. In G'+uv the edge uv lies in no K_r: the common neighbours of u and v in G' are normal, lie in at most r−3 parts by (i), and there are no edges between common neighbours in the same part by (f), (g); so they contain no K_{r−2}. Since p ≥ 2, e is not a clique. All edges of F lie in a K_r. By Lemma 1

 ex_k(n, Berge-F) ≥ ex(n, K_k, F) + 1 for all sufficiently large n, k = 122, χ(F) = 123.

So Conjecture 1.2 is false. ∎

(The upper bound ex(n,K_k,F)+O(1) of Theorem 1.3 of the source is of course consistent with this.)

## 7. Verification, and what is uncertain

* `check_F.py` builds F for small parameters. It verifies the proper colouring, K_{r+1} ⊂ F, that edges lie in a K_r (all edges between gadget vertices, a random sample of the others), and that for the placements in (a), (b), (c), (g), (i), (k) every edge of F is either between different parts, or one of the inner edges stated to be available, or at a vertex of B with the pairs of B stated. Output: `ok` for (r,p,h,m,δ) = (6,4,6,2,2), (7,4,7,2,3), (9,7,6,1,2). These are not the parameters of the theorem, and the script does not test Lemma 2 or the asymptotic estimates.
* `draft.lean`: the statement, Lemma 1, and "structural ⇒ ¬ Statement" compile; `structural` (sections 2–6) is `sorry`.
* Lemma 2 and section 5 were checked by hand only and have not been refereed.
* The value k = 122 is not optimised. Nothing is claimed for small k ≥ 5.

## References

1. D. Gerbner, On non-degenerate Berge–Turán problems, arXiv:2301.01137.
2. J. Ma, Y. Qiu, Some sharp results on the generalized Turán numbers, European J. Combin. 84 (2020) 103026 (stability theorem; cited through [1], Theorem 2.1, not opened).
3. Open Math Agents, statement and reductions arxiv-2301.01137 (R1, R2; read R2 and the statement: no settlement).
