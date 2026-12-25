# Conjecture 1.2 of "On non-degenerate Berge-Turan problems" is false

**Source.** D. Gerbner, *On non-degenerate Berge-Turan problems*, arXiv:2301.01137, Conjecture 1.2:
"If chi(F) > k and n is sufficiently large, then ex_k(n, Berge-F) = ex(n, K_k, F)."

A hypergraph H is a Berge-F if there is a bijection between the edges of F and the hyperedges of H such that each
hyperedge contains its edge (V(F) embedded in V(H)). ex_k(n, Berge-F): most hyperedges in a k-uniform n-vertex
hypergraph without Berge-F. ex(n,K_k,F): most copies of K_k in an n-vertex F-free graph. k >= 3.

**Verdict: disproved (written proof below; not yet formalized).**

**Theorem.** For every k >= 130 there is a graph F with chi(F) = k+1 such that for all sufficiently large n
ex_k(n, Berge-F) >= ex(n, K_k, F) + 1.

This is consistent with the theorems of the paper (k <= 4; F with a colour-critical vertex; chi(F) large in terms of k;
difference O(1)). Below r = k, so chi(F) = r+1. No attempt was made to make k small.

Idea. In the extremal F-free graph for K_r there are 16 exceptional vertices, indexed by the Hamming code [7,4,3].
Two of them have common neighbours in at most r-3 of the r classes, so an edge between them lies in no K_r and does
not create F. Seven exceptional vertices and one common neighbour in each of the r-7 other classes
form an r-set that can be added as one more hyperedge.

## 1. The graph F

Let r >= 130, p = r-29, M = r+17, and let m be large (depending on r only; fixed in Section 5). "Big class" means
an independent set of m vertices; "complete" between two classes means all edges. F is the **join** of blocks
F_1,...,F_5,F_6 (all edges between different blocks).

* **F_1**: a big class D and M disjoint paths with 3 vertices; no other edges. chi = 2.
* **F_2**: big classes D_1, D_2, a set A_0 of 3 independent vertices, vertices u,y,z. Edges: D_1-D_2, A_0-D_2, u-D_2,
  u-A_0, uy, uz, yz, y-D_1, z-D_1. chi = 3.
* **F_3**: big classes U_1..U_7, V_1..V_7; U_i u V_i complete to U_j u V_j for i != j; vertices u, v (nonadjacent),
  u complete to all U_i, v complete to all V_i; vertices w_1..w_5, pairwise nonadjacent, w_i adjacent to u, v and to all
  U_j, V_j with j != i. chi = 8.
* **F_4**: big classes D_1..D_8, pairwise complete; for each i, M disjoint edges yz whose ends are complete to all D_j,
  j != i, and to nothing else. chi = 9.
* **F_5**: a triangle b_1b_2b_3; for i=1,2,3 a complete 7-partite graph C_i with big classes C_{i,1..7}, b_i complete to
  C_i; no other edges. chi = 8.
* **F_6**: complete p-partite graph with big classes. chi = p.

Write chi_a for the chromatic numbers. Lower bounds: F_2 has the triangle uyz, F_3 has K_8 (u and one vertex of each
U_i), F_4 has K_9, F_5 has K_8. Colourings: F_2: D_1,u -> 1; D_2,y -> 2; A_0,z -> 3. F_3: U_i,V_i,w_i -> i
and u,v -> 8. F_4: D_i,y -> i, z -> 9. F_5: C_{i,j} -> j except C_{2,1} -> 8 and C_{3,2} -> 8; b_1 -> 8, b_2 -> 1,
b_3 -> 2. So chi(F) = 2+3+8+9+8+p = 30+p = r+1.

**(1.1)** *For every edge xy of F other than b_1b_2, b_1b_3, b_2b_3, the common neighbourhood N_F(x) n N_F(y) has
chromatic number >= r-2.*

Proof. For x in F_a let delta(x) = chi_a - chi(N_{F_a}(x)). Then delta(x) = 1 for all vertices, except delta = 2 on the
isolated class D of F_1 (check: in F_2, N(u) contains A_0-D_2, N(A_0) contains u-D_2, N(D_1) contains yz, N(D_2) contains
u-A_0, N(y) contains uz; in F_3, N(U_1) contains u,U_2..U_7, N(w_1) contains u,U_2..U_7; in F_4, N(D_1) contains
y,z,D_3..D_8 with yz from i=2, N(y) contains z and seven classes; in F_5, each vertex of C_i sees b_i and six classes,
b_i sees seven classes). If x, y are in different blocks, the common neighbourhood is the join of the other blocks,
N_{F_a}(x) and N_{F_b}(y), of chromatic number r+1-delta(x)-delta(y) >= r-2. If both are in F_a, it is the join of the other
blocks with the common neighbourhood inside F_a, so we need that one to have chromatic number >= chi_a - 3. For chi_a <= 3
this is trivial. F_3 (need 5): u-U_1: six classes; U_1-U_2: five classes; U_1-V_2: five; w_1-U_2: five; w_1-u: six.
F_4 (need 6): D_1D_2: six classes; yD_2: six; yz: seven. F_5 (need 5): b_iC_i: six; inside C_i: five. F_6: p-2. []

## 2. The lower bound graph G*

Parts A_1..A_r of sizes as equal as possible, sum n-16. For j <= 7, A_j = A_j^0 u A_j^1 with | |A_j^0|-|A_j^1| | <= 1,
and a maximum matching between A_j^0 and A_j^1. All edges between different parts. B = {b_c : c in H}, H the [7,4,3]
Hamming code (16 words of {0,1}^7, pairwise distance >= 3); b_c is adjacent to A_j^{c_j} for j <= 7 and to all of A_j for
j > 7. B is independent.

Properties: (P1) edges inside parts ("inner edges") form a matching and lie only in A_1..A_7; (P2) N(b) contains no
inner edge, b in B; (P3) two vertices of B have common neighbours in at most r-3 parts; (P4) B is independent.

**Lemma 2.** If m > 2r+16, G* contains no F.

Proof. Suppose F is embedded. As B is independent and different blocks are completely joined, all vertices of F placed
in B belong to one block. A part containing vertices of two blocks contains, by (P1), exactly one vertex from each
of exactly two blocks ("shared part"); other parts containing vertices of F_a are "exclusive" for F_a.
Call a part a *home* of a big class if it contains at least 2 vertices of that class. Every big class has a home. By (P1)
a part that is a home of a class X contains no vertex complete to X. So homes are exclusive, and completely joined
classes have different homes.

*Case 1: no vertex of F is in B.* Let the cost of F_a be (number of exclusive parts) + (1/2)(number of shared parts);
the costs add up to at most r. We show cost(F_a) >= chi_a for a != 2 and cost(F_2) >= 5/2. The sum is then at
least r+1-1/2 > r, a contradiction.
 - F_1: D has a home h. No path of 3 vertices lies inside h, so M > r vertices outside h, two of them in one part, which
   is exclusive. Cost >= 2.
 - F_2: homes h_1 of D_1 and h_2 of D_2 differ. If no third part is used, u and A_0 lie in h_1 (they are complete to D_2)
   and u has 3 inner neighbours, contradiction. Cost >= 2+1/2.
 - F_3: U_i u V_i have at least 7 homes in total. If there are 8, done. If exactly 7, then home i contains at least 2 vertices of
   U_i and of V_i (other parts contain at most one vertex of each class), so u and v are outside the
   homes. If they are in one part it is exclusive, otherwise two parts cost at least 1/2 each. Cost >= 8.
 - F_4: at least 8 homes. If there are 9, done. If 8, one of them, the home of D_i, is not among A_1..A_7. The M edges yz of
   index i have no vertex in the homes of the other D_j and do not lie inside the home of D_i. So M > r vertices are
   outside the homes, two of them in one part. Cost >= 9.
 - F_5: let Z be the set of homes of all C_{i,j}; |Z| >= 7. If |Z| >= 8, done. If |Z| = 7, then every C_i has all of Z as homes, so
   b_1,b_2,b_3 are outside Z. By (P1) they are not all in one part. Two parts, one with two of them: cost >= 7+1+1/2. Three
   parts: cost >= 7+3/2.
 - F_6: p homes.

*Case 2: F_a has vertices in B.* Let T be the set of these vertices of B and O the join of the other blocks. Then O avoids
B and O lies in N(b) for b in T, so by (P2) O spans no inner edge: the parts give a proper colouring of O, and O meets at
least chi(O) = r+1-chi_a parts. F_a still has homes (m-16 > r), at least chi_a - 1 of them (1,2,7,8,7,p for a=1..6), and they are
disjoint from the parts of O. There are r parts. For a = 6 this is a contradiction. In the other cases O meets exactly chi(O) parts,
F_a has exactly chi_a - 1 homes, and these are all parts. In a proper colouring of O with chi(O) colours each block F_c uses exactly
chi_c colours, and every colour class has at least 2 vertices:
   F_1: both colours occur on each path. F_2: D_1 has one colour (otherwise y,z have the same one), D_2 has one colour (otherwise
   u and A_0 both have the colour of D_1). Then {y,z} has the colours 2 (that of D_2) and 3, so u has colour 1 and A_0 has colour 3;
   the classes D_1, D_2, A_0 have at least 2 vertices.
   F_3: the seven classes U_i u V_i are pairwise complete, so at most one of them has two colours. If none has, the 8th colour
   class is {u,v}. If U_1 u V_1 (say) has the colours 1 and 8, then u sees the six other colours and U_1, so U_1 has only one of the
   colours 1, 8; in the same way V_1 has only one; so both colours occur on whole big classes.
   F_4: all D_i are monochromatic (if D_1 has two colours then y,z of index 2 have only one colour available), the ninth colour
   occurs on each of the edges yz. F_5: C_i uses exactly the 7 colours different from that of b_i, each on a whole big class, and
   the colours of b_1,b_2 differ, so each colour occurs on a whole big class. F_6 clear.
 So no part of O can contain a vertex of F_a (it would have 2 inner neighbours), and the vertices of F_a outside B lie in the
 chi_a - 1 homes of F_a. Moreover O lies in the common neighbourhood of T, which therefore meets r+1-chi_a parts besides the homes.
 - a=1: one home h; M-16 > 0 paths avoid B, and lie inside h, contradicting (P1).
 - a=2: |T| = 1, since two vertices of B would have common neighbours in r-2 parts, against (P3). Homes h_1 of D_1, h_2 of D_2. If u is in B,
   then y,z are not, so they lie in h_2 (complete to D_1), and yz is an inner edge in N(u), against (P2). If u is not in B, u lies
   in h_1 and so do at least two vertices of A_0, against (P1).
 - a=3: all vertices of U_i u V_i outside B lie in home i, so u and v, if outside B, have no place in the homes.
   So u,v in B. Then no w_i is in B (P4), w_i lies in home i, and u,v have common neighbours in (r-7)+5 = r-2 parts, against (P3).
 - a=4: one of the 8 homes, that of D_i, is not among A_1..A_7. One of the M > 16 edges yz of index i avoids B and lies inside
   that home, against (P1).
 - a=5: the seven homes are homes of every C_i, so b_1,b_2,b_3 have no place outside B; so they are in B, against (P4). []

**Count.** Unit: q = (n/r)^{r-1}. Let e_j be the elementary symmetric polynomial. Up to O(n^{r-2}): transversal r-sets in the parts
give t_r(n) - 16q, where t_r(n) = N(K_r,T(n,r)); an inner edge lies in (r-1)(n/r)^{r-2} cliques K_r with one vertex in r-2 of the r-1
other parts, and there are 7n/(2r) inner edges; b_c lies in e_{r-1}(1^{r-7},(1/2)^7) q = ((r-7)/128 + 7/64) q cliques. So

(2.1)  ex(n,K_r,F) >= t_r(n) + (L - o(1)) q,  L = (7/2)(r-1) + 16((r-7)/128 + 7/64 - 1) = (29/8)(r-1) - 15.

## 3. Rough structure of an extremal graph

Let G be F-free on n vertices with N(K_r,G) = ex(n,K_r,F). eps > 0 is a small constant depending on F, n is large;
o(1) is for n -> infinity with eps fixed.

(3.1) *Every vertex lies in at least (1-o(1)) q copies of K_r.* and *G becomes T(n,r) after changing o(n^2) edges.* The second is the
stability theorem of Ma and Qiu (Theorem 2.1 of the paper; chi(F) > r). For the first: let V_1..V_r be the parts; all but o(n)
vertices miss only o(n) vertices of the other parts. Given v, take a set S != v of |V(F)| such vertices in V_1; the common neighbourhood of S
contains (1-o(1))q copies of K_{r-1}. Delete v and add a new vertex v' joined to exactly the common neighbourhood of S (in G-v).
The new graph is F-free since v' can be replaced by an unused vertex of S. By maximality v was in (1-o(1))q copies.

Choose the partition with the fewest inner edges; there are o(n^2) inner edges and o(n^2) missing cross pairs, and |V_i| = (1+o(1))n/r.
Put x_i(v) = |N(v) n V_i|/(n/r). Since inner edges give only o(n^{r-1}) copies of K_{r-1}, v lies in (e_{r-1}(x(v)) + o(1)) q copies.
Let B = {v : x_i(v) >= eps for all i}, A_i = V_i \ B.

* |B| <= K(eps,F): otherwise, by averaging, |V(F)| vertices of B have a common K_r(|V(F)|) (one class in each V_i) in their
  neighbourhood, and G contains K_{r+1}(|V(F)|), which contains F.
* If v is not in B, x_i(v) < eps for some i, and 1-o(1) <= e_{r-1}(x) <= prod_{j != i} x_j + (r-1)eps(1+o(1)) gives x_j >= 1-2r eps for j != i. By the
  choice of the partition v is in V_i. So v in A_i has inner degree < eps n/r and misses at most a 3r eps fraction of each other part.

(3.2) *G[A_i] has fewer than M disjoint 3-vertex paths.* Otherwise F_1 embeds in A_i (3M vertices of the paths and D), and the other blocks,
with total chromatic number r-1, embed properly in the common neighbourhood in the other r-1 parts, which has almost full size as eps is
small. So there is W_i in A_i, |W_i| < 3M, such that inner edges in A_i \ W_i form a matching; call its size mu_i n/r. Then mu_i <= 1/2+o(1). Call the vertices of
A_i \ W_i *typical* and W = u W_i. Typical vertices have inner degree at most 1+|W_i|, so by (3.1) x_i = o(1) and they miss only o(n) vertices of the other parts.
The number of edges in A_i is at most (mu_i + 3M eps) n/r.

*Embedding principle.* Typical vertices miss o(n) cross pairs. So if finitely many given vertices have the sets X_1..X_r (X_i in A_i, |X_i| >= eta n) as allowed places, a complete
multipartite graph with big classes can be chosen greedily among typical vertices in those sets. "The other blocks (with s colours) go into s parts" means: along a proper colouring.

(3.3) *Upper bound.* With x_b = x(b) and vol_b = prod_i x_{b,i},

  N(K_r,G) <= t_r(n) + [ (r-1) sum_i mu_i + sum_{b in B} (e_{r-1}(x_b) - 1) + O(eps) + o(1) ] q,   O(eps) depending only on F.

Indeed transversal cliques in the A_i: at most t_r(n-|B|) = t_r(n) - |B| q + o(q). Cliques avoiding B with exactly one pair in the same part: (r-1)(n/r)^{r-2}(1+o(1))
per inner edge. With two disjoint inner edges: O(n^2 n^{r-4}). With an inner triangle: at most O(n) eps n n^{r-3}. With one vertex of B: (e_{r-1}(x_b)+o(1))q.
With two: O(n^{r-2}).

(3.4) *If b in B, then N(b) contains no typical inner edge.* So x_{b,j} <= 1-mu_j+o(1).
Proof. Let yz be such an edge in A_j. Take i != j. Embed F_2 with u=b, A_0 in N(b) n A_i, D_1 in A_i, D_2, y, z in A_j, and the other blocks (total chromatic number r-2) in
the other r-2 parts, all inside N(b). This is possible as N(b) n A_i has at least eps n/r - K elements and y,z miss o(n). So F is in G.

(3.5) *At most 7 parts contain M or more typical inner edges.* Otherwise F_4 embeds in 8 such parts and the other blocks (r+1-9 = r-8 colours) in the others. So
mu_j = o(1) outside a set S of 7 parts, and we order the parts so that S = {1..7}.

(3.6) *Fix eta > 0. For b != b' in B, |N(b) n N(b') n A_i| < eta n for at least 3 indices i.* Otherwise choose 7 parts that include the at most 2 bad ones.
Embed F_3 there with u=b, v=b', U_i in N(b), V_i in N(b'), w_i in the common neighbourhood in five good parts; the other blocks (r+1-8 = r-7 colours)
go into the common neighbourhood in the other r-7 parts, which are good.

## 4. The optimisation

*Hamming bound.* Choose p_i in A_i uniformly, independently. For b in B let E_b be the event that p_i in N(b) for all i except at most one.
Its probability is h_b = vol_b + sum_i (1-x_{b,i}) prod_{j != i} x_{b,j} = e_{r-1}(x_b) - (r-1) vol_b (up to o(1)). If E_b and E_b' both occur, p_i is a common neighbour for
all but at most two i, so by (3.6) this has probability O(eta). Hence sum_b h_b <= 1 + O(K^2 r eta) + o(1); eta is arbitrary, so sum_b h_b <= 1+o(1). With
V = sum_b vol_b, m_0 = |B|, a = mu_1+...+mu_7 this gives

(4.1)  sum_b (e_{r-1}(x_b) - 1) <= 1 + (r-1)V - m_0 + o(1).

Also h_b = vol_b (1 + sum_i (1/x_{b,i} - 1)) >= vol_b (1 + sum_{j<=7} mu_j/(1-mu_j)) - o(1) by (3.4), and by convexity the last sum is at least 7a/(7-a). So

(4.2)  V <= (7-a)/(7+6a) + o(1),   and   vol_b <= prod_{j<=7}(1-mu_j) + o(1) <= (1-a/7)^7 + o(1),   0 <= a <= 7/2 + o(1).

So N(K_r,G) - t_r(n) <= [Phi + O(eps) + o(1)] q with Phi = (r-1)(a+V) + 1 - m_0. Let g(a) = a + (7-a)/(7+6a). Then g'(a) = 1 - 49/(7+6a)^2 > 0 for a > 0 and g(7/2) = 29/8.

* m_0 >= 17: Phi <= (29/8)(r-1) - 16 = L-1.
* m_0 <= 15, a >= 3: a + m_0(1-a/7)^7 has derivative 1 - m_0(1-a/7)^6 >= 1 - 15(4/7)^6 > 0, so Phi <= (r-1)(7/2 + m_0/128) + 1 - m_0 = L - (16-m_0)((r-1)/128 - 1) <= L - 1/128,
  as r >= 130.
* m_0 <= 15, a <= 3: Phi <= (r-1) g(3) + 1 = 3.16(r-1) + 1 < L - 1.
* m_0 = 16: Phi <= (r-1) g(a) - 15 <= L.

Compare with (2.1). For eps small and n large: |B| = 16, a >= 7/2 - delta, V >= 1/8 - delta, where delta -> 0 as eps -> 0 (g is strictly increasing). So all mu_j, j <= 7, are
near 1/2, each vol_b is at most about 1/128 and their sum is about 1/8, so each vol_b is near 1/128. As x_{b,j} <= 1-mu_j + o(1) for j <= 7 and x_{b,i} <= 1+o(1):

(4.3)  |B| = 16; mu_j is near 1/2 for j <= 7; for b in B, x_{b,j} is near 1/2 for j <= 7 and near 1 for j > 7 (all errors at most delta', as small as we like).

## 5. Exact structure

(5.1) *Every vertex of A = u A_i has fewer than C := 3+3Mr inner neighbours, and so misses only o(n) vertices in other parts.* Otherwise w in A_i has 3 typical inner neighbours. Choose j <= 7, j != i.
As mu_j is near 1/2 and w misses at most a 3r eps fraction of A_j, some typical inner edge yz of A_j lies in N(w). Embed F_2 with u=w, A_0 the 3 neighbours, D_1 in A_i, D_2 in A_j, other
blocks in the other r-2 parts, inside N(w). So F is in G, contradiction. The second statement follows from (3.1) as in (3.2).
C does not depend on m, and we fix m > 2r+16 and m > rC+16.

From now on all vertices of A miss only o(n), so the embedding principle holds with any fixed vertices of A.

(5.2) *For b in B, N(b) contains no inner edge at all* (proof of (3.4), now for all inner edges of all parts).

(5.3) *For b != b' in B, the set N(b) n N(b') n A meets at most r-3 parts.* Suppose it meets r-2 parts. For i > 7 it is almost all of A_i. It meets at least 5 of A_1..A_7. Embed F_3 in A_1..A_7 with
u=b, v=b', w_i one common neighbour in each of the five parts, U_i in N(b), V_i in N(b'), and the other blocks (r-7 colours) in A_8..A_r inside the common neighbourhood. Contradiction.

(5.4) *G[B] has no triangle.* Otherwise embed F_5 with b_1,b_2,b_3 the triangle, C_{i,j} in N(b_i) n A_j, j <= 7, and the other blocks (r-7 colours) in A_8..A_r inside N(b_1) n N(b_2) n N(b_3), which is almost all of
these parts.

(5.5) *No edge inside B lies in a K_r.* A K_r containing b,b' in B has no third vertex in B by (5.4), so its other r-2 vertices are in N(b) n N(b') n A, pairwise adjacent, so in different parts by (5.2), against (5.3).

Let G_0 be G without the edges inside B. By (5.5) N(K_r,G_0) = N(K_r,G) = ex(n,K_r,F), and G_0 is F-free. B is independent in G_0.

(5.6) *For b != b' in B, G_0 + bb' is F-free.* Suppose it contains a copy of F. The copy uses bb', as the image of an edge xy of F. N_F(x) n N_F(y) is mapped into N_{G_0}(b) n N_{G_0}(b'), which lies in A, contains no inner edge
(5.2) and meets at most r-3 parts (5.3), so its induced graph is (r-3)-colourable. By (1.1) xy is an edge of the triangle in F_5, say x=b_1, y=b_2 (F_5 is symmetric in the b_i). Let w be the image of b_3 and O the image of the
join of the other five blocks, chi(O) = r-7. Then w and O lie in N_{G_0}(b) n N_{G_0}(b'), so in A, without inner edges. Each class C_{3,j} has at least m-16 > rC vertices in A, so more than C of them in some part h_j. By (5.1) h_1..h_7 are distinct
(the classes are completely joined) and contain no vertex of O and not w (these are complete to C_3). So O u {w} lies in r-7 parts without inner edges, so it is (r-7)-colourable. But w is complete to O,
so its chromatic number is r-6. Contradiction.

## 6. The hypergraph

Choose 7 vertices b_1..b_7 of B (|B| = 16) and, by (4.3) and the embedding principle, one vertex q_i in each A_i, i = 8..r, pairwise adjacent and adjacent to all seven. Let h_0 be the set of these r vertices. Its pairs
are edges of G_0, except the pairs inside {b_1..b_7}, which are non-edges. So h_0 is not a clique of G_0. Let H consist of the vertex sets of all K_r of G_0 and of h_0. H is r-uniform and has ex(n,K_r,F)+1 hyperedges.

H contains no Berge-F: given one, each edge e of F is mapped to a pair inside its hyperedge, and distinct edges have distinct hyperedges. So at most one edge of F is assigned to h_0, and all other edges are mapped to
edges of G_0. The edge assigned to h_0 is mapped to an edge of G_0 or to a pair bb' in B. So F is contained in G_0 or in G_0+bb', against F-freeness or (5.6).

Hence ex_r(n,Berge-F) >= ex(n,K_r,F)+1 for all large n, with chi(F) = r+1 > r = k. This disproves Conjecture 1.2 for every k >= 130. []

## 7. Checks by computer

* `check_blocks.py`: chromatic numbers of the blocks (classes of size 2, multiplicity 2), statement (1.1) for every edge, the Hamming code, and the optimisation of Section 4 on a grid in exact arithmetic for r = 130, 131, 200. All passed.
* `check_blocks_embed.py N`: the block lemmas behind Lemma 2 (cost bounds in Case 1, impossibility in Case 2) with a constraint solver. EMBEDRESULT
* `check_embed.py 3 0 T`: the full embedding problem for the small analogue (N=3 in place of 7) and no extra classes. With one part more than r the solver finds an embedding at once (as it must, chi(F) = r+1); with r parts it found none, but it
  did not finish an infeasibility proof within the time limit, so this run is not evidence of a proof.

## 8. What remains uncertain

* The proof uses one cited result, the Ma-Qiu stability theorem (Theorem 2.1 of the source). It has not been formalized here; `draft.lean` contains the exact statement and the last step only as far as marked there.
* A second agent of the same project works at the same time on a different counterexample (three exceptional vertices, triangles inside three parts). I saw its check scripts, after this construction was found, and used nothing from them.

## 9. Prior art

Tracker and GitHub search (cloud/prior.py) and web searches found no proof and no counterexample. In the public repository lefttosolve2/open-math-agents there are the statement (PR 85909), a reduction to H1 and H2 (PR 142259), a proof of H1 (PR 296073), and an
open PR 292709 with a reduction R2, which I read: it only splits the statement into k = 3 and k >= 4. The result here shows that H2 is false in general (put the edge bb' red in G_0+bb').
Not accessible from this machine: Zenodo, the Palomar registry, Semantic Scholar and citation lists. Part of the GitHub search hit a rate limit.

## References

* D. Gerbner, On non-degenerate Berge-Turan problems, arXiv:2301.01137.
* J. Ma, Y. Qiu, Some sharp results on the generalized Turan numbers, European J. Combin. 84 (2018) 103026, as cited there.
