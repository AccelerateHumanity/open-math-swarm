# Conjecture 4.1 of Dewar and Vermant is true

**Source.** S. Dewar, J. Vermant, *Constructing pathological symmetric abstract rigidity matroids*,
arXiv:2610.12036v1 (8 October 2026), Conjecture 4.1.

**Statement.** For each d >= 2, there are infinitely many positive integers n for which there exists
a symmetric abstract d-dimensional rigidity matroid on K_n that is not contained in any abstract
d-rigidity matroid family.

Definitions (Section 1.1 of the paper). For 1 <= d <= n, an *abstract d-rigidity matroid* on K_n is a
matroid on the edges of K_n of rank dn - C(d+1,2) in which every copy of K_{d+2} is a circuit. It is
*symmetric* if independence only depends on the isomorphism type of the graph. A *family* is a
sequence (M_n)_{n>=N} of symmetric abstract d-rigidity matroids such that the restriction of M_n to
any copy of K_{n-1} is isomorphic to M_{n-1}.

**Verdict.** Proved. For every d >= 2 and s >= 4 there is such a matroid on n = d + 2s vertices.
The complete proof, including all the background facts, is formalised in Lean 4 (`solution.lean`,
accepted by the checker: id `own_arXiv_2610_12036_Conjecture_4_1_9e08a709`, axioms propext,
Classical.choice, Quot.sound only).

**Known before.** The case d = 2, for all n >= 13 (Corollary 1.4 of the paper, using Tyomkyn's
uniqueness theorem). The matroids used below come from the paper's own construction M_G(R_{d,n});
what is new is a direct reason, valid in all dimensions, why such a matroid cannot be extended by
even one vertex. Tyomkyn's theorem is not needed. The starting point of the argument is his "tripling
trick" (arXiv:2602.11892, Lemma 3.3).

## 1. The obstruction

*0-extensions.* In an abstract d-rigidity matroid on more than d vertices, adding to an independent
set I that avoids x at most d edges at x keeps it independent. (Lemma 3.1 of the paper. Proof: with
K_{d+2} a circuit, K_X is spanned by at most d|X| - C(d+1,2) edges for |X| >= d, and a basis of
K_{V-x} together with d edges at x spans everything; comparing with the rank, that set is a basis.)

**Lemma 1.** Let M be a symmetric abstract d-rigidity matroid on K_W with |W| >= d+1, D a circuit of
M, v' a vertex not in V(D), and v, w distinct non-adjacent vertices of D with deg_D(w) <= d+1. Let D'
be obtained from D by deleting w and joining v' to all the neighbours of v. Then D' is dependent.

*Proof.* Let e = wz be an edge of D and suppose D' is independent. D' avoids w, so by 0-extension
I = D' + {wy : y in N_D(w), y != z} is independent (at most d new edges). Then D is contained in I + e.
Let D_2 be the image of D under the transposition (v v'). It is dependent by symmetry. Edges of D not
at v are fixed (v' is not in D), and edges vy become v'y, which are in D'; so D_2 is contained in I + e
as well. An independent set plus one element contains at most one circuit, so D is contained in D_2.
But D has an edge at v and D_2 has none: contradiction. QED

**Corollary 2.** Let M be a symmetric abstract d-rigidity matroid on K_n, E a circuit of M, and v, w
distinct non-adjacent vertices of E, with deg_E(w) <= d+1. Let T be the graph on the same vertices
obtained from E by deleting the edges at w and joining w to the neighbours of v ("w becomes a twin of
v"). If T is independent in M, then M is in no family.

*Proof.* If M = M_n is in a family, then M is isomorphic to the restriction of M_{n+1} to a copy of
K_n. The isomorphism is induced by a bijection of the vertices (Section 5; this is only needed if
"isomorphic" is read as isomorphism of matroids). Apply Lemma 1 in M_{n+1}, with v' the additional
vertex. The dependent graph D' avoids w and is isomorphic to T, so by symmetry T is dependent. QED

## 2. The construction of Dewar and Vermant

Let R_d be the generic d-rigidity matroid on K_n. Let E be a graph on [n] with dn - C(d+1,2) edges
such that

(a) E - f + g is independent in R_d for every edge f and every non-edge g;
(b) E - f + g is never isomorphic to E.

Let the independent sets of M be the independent sets of R_d that are not copies of E. This is a
symmetric abstract d-rigidity matroid in which E is a circuit (Lemma 3.3 of the paper; n >= d+3).
Augmentation: if |I| < |J| and R_d provides e in J - I such that I + e is a copy of E, then J != I + e,
so there is another g in J - I, and I + g = (I + e) - e + g is independent by (a) and (b).

*Condition (b)* and the condition "T is not isomorphic to E" are read off from degrees. Say that E
has the *gap property* if no two of its degrees differ by exactly 1. If f != g, some end of f is not
an end of g, and its degree drops by one: so E - f + g is not a copy of E. In T, a neighbour z of v
that is not adjacent to w (and z != w) has degree deg_E(z) + 1: so T is not a copy of E.

## 3. The graph

*The planar graph G_s, s >= 4.* Take a path 0, 1, ..., 2s-1 and two more vertices A and B. Join A to the
even vertices and to 2s-1; join B to the odd vertices and to 0. There are 2s+2 vertices. Path vertices
have degree 3, and A and B have degree s+1. So there are (6s + 2s + 2)/2 = 4s+1 = 2(2s+2) - 3 edges.

**Lemma 3.** Every vertex set Y with 4 <= |Y| < 2s+2 induces at most 2|Y| - 4 edges.

*Proof.* Let P be the set of the k path vertices in Y, and q the number of path edges in P; q <= k-1 if
k > 0.
- No hub in Y: q <= k-1 <= 2k-4 as k >= 4.
- One hub: we need q + |P ∩ N(hub)| <= 2k-2, where k >= 3. If P is not contained in N(hub), both terms
  are at most k-1. If it is, two consecutive vertices of P have different parity, and N(A) has only
  one odd vertex, the last one, while N(B) has only one even vertex, the first one. So q <= 1, and
  1 + k <= 2k-2.
- Both hubs: we need q + k + (number of ends 0, 2s-1 in P) <= 2k. If at most one end is in P, use
  q <= k-1 (or P is empty). If both are, then P is not the whole path, so it has at least two runs and
  q <= k-2. QED

*The cone.* Let E be obtained from G_s by adding d-2 vertices adjacent to everything. Then n = d + 2s.
The number of edges is dn - C(d+1,2). The degrees are d+1, d+s-1 and n-1 = d+2s-1. As s >= 4, the gap
property holds. Take v = 1, w = 4 and z = 0 on the path: v and w are not adjacent, both have degree
d+1 in E, and z is a neighbour of v and not of w.

It remains to show (a), and that T is independent in R_d.

## 4. Independence in the generic matroid

Give vertex i homogeneous coordinates p_i in Q^{d+1}. A set F is independent at p if the only
symmetric matrix W with W p = 0 whose off-diagonal support is in F is W = 0 (equilibrium stresses).
There is one p at which every set that is independent somewhere is independent: non-vanishing of finitely
many nonzero polynomials.

*In the plane* a graph is independent if every Y with |Y| >= 2 induces at most 2|Y| - 3 edges
(Pollaczek-Geiringer, Laman). The formalisation contains a proof by 0- and 1-extensions. By Lemma 3:
- G_s and G_s - f + g (f an edge, g a non-edge) satisfy the count: for proper Y with |Y| >= 4 the number
  of edges goes up by at most one, for Y = V it is unchanged, and for |Y| <= 3 the count is trivial.
- T_0, the graph G_s with w made a twin of v, satisfies the count. Let w be in Y (otherwise Y induces a
  subgraph of G_s) and |Y| >= 4. If v is not in Y, compare with Y - w + v in G_s. If v is in Y and
  |Y| >= 5, then Y induces at most 2(|Y|-1) - 4 + 3 = 2|Y| - 3 edges. If v is in Y and |Y| = 4, it
  induces at most 3 + 2 = 5 edges.

*Cones.* Let H be a planar graph, Q in Q^{V x 3} a position, and T in Q^{V x (d-2)}. Put the cone
vertices at the first d-2 unit vectors, and vertex u of H at (T_u, Q_u). A stress W of the cone is
determined by its block S on V(H), which is a stress of H at Q: the coefficient between u and the cone
vertex i is -(S T)_{ui}, and the block on the cone vertices is T^t S T. Hence cones of independent
graphs are independent. This settles T, which is contained in the cone over T_0.

*Condition (a).* A non-edge g of E is a non-edge of G_s. Let H = G_s + g. We must show that
cone(H) - f is independent for each edge f of cone(H). All the graphs H - h (h an edge of H) are
independent at a generic Q, so either H is independent (and we are done) or it has one stress S up to
scalars, and S is nonzero on each edge. A stress W of the cone which vanishes at f has block t·S for a
scalar t; we choose T so that this forces t = 0.
- f is an edge of H: S_f != 0, so t = 0 for any T.
- f = ui with i a cone vertex: u has a neighbour x in H. Let T be 1 at (x, i) and 0 elsewhere in
  column i. The coefficient at f is -t·S_{ux}.
- f = ij with i, j cone vertices: let xy be an edge of H, let column j of T be the indicator of x and
  column i the indicator of y. The coefficient at f is t·S_{xy}.

So t = 0 and W = 0. This proves (a). By Section 2 there is a symmetric abstract d-rigidity matroid M
on K_n, n = d + 2s, in which E is a circuit, while T is independent in R_d and not a copy of E, so T is
independent in M. By Corollary 2, M is in no abstract d-rigidity matroid family. As s >= 4 is arbitrary,
this gives infinitely many n. QED

## 5. "Isomorphic" as matroids

The Lean statement uses the weakest reading: M_n restricted to K_{n-1} and M_{n-1} are isomorphic as
matroids, by any bijection of the edges. It allows more families, so the theorem is stronger. Such a
bijection is induced by the vertices when d >= 2 and n >= d+3 (n the number of vertices of the smaller
graph). By 0-extension, a circuit has all degrees at least d+1, so a circuit with C(d+2,2) edges is a
K_{d+2}. Hence copies of K_{d+2} go to copies of K_{d+2}. Two adjacent edges are in C(n-3, d-1) copies,
two disjoint edges in only C(n-4, d-2), which is less. So adjacent edges go to adjacent edges, stars go
to stars (n >= 5), and the bijection comes from a map of the vertices.

## 6. Checks

- `solution.lean`: definitions, statement and complete proof; PASS.
- `check_small.py`: for (s, d) = (4,2), (5,2), (4,3), (5,3), (4,4), with random coordinates modulo the
  prime 2^61 - 1, all exchanges E - f + g and the twin graph T have full rank, and the degree
  conditions hold.

## 7. Limits

- Only n = d + 2s with s >= 4 is proved here, which is enough for "infinitely many n". The other
  parity, and the smallest possible n, are not treated.
- Prior art: arXiv (web search and a local copy), public trackers of solved problems and GitHub were
  searched, and no solution was found. Zenodo, the Palomar registry and Semantic Scholar could not be
  opened from this machine.

## References

1. S. Dewar, J. Vermant, Constructing pathological symmetric abstract rigidity matroids,
   arXiv:2610.12036.
2. M. Tyomkyn, On plane rigidity matroids, arXiv:2602.11892.
3. V.-H. Nguyen, On abstract rigidity matroids, SIAM J. Discrete Math. 24 (2010) 363-369 (cited after 1).
4. W. Whiteley, Cones, infinity and 1-story buildings, Structural Topology 8 (1983) 53-70 (cited after 1).
