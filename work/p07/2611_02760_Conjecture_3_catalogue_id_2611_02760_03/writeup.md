# For every weakly connected oriented graph F of order at least 3 there are infinitely many F-irregular oriented graphs

**Source.** T. Dovzhenok, *Every tournament T of order at least 3 admits infinitely many T-irregular oriented graphs*, arXiv:2611.02760, Conjecture 3 (first posed by Dovzhenok, Lukashenko and Filiuta, arXiv:2512.05487).

**Statement.** For every weakly connected oriented graph F of order |F| >= 3 there are infinitely many F-irregular oriented graphs.
(Oriented graph: finite digraph without loops, multiple arcs or opposite arcs. The F-degree of a vertex v of G is the number of not necessarily induced subgraphs of G that are isomorphic to F and contain v. G is F-irregular if distinct vertices have distinct F-degrees.)

**Verdict.** The conjecture is true. `solution.lean` contains a complete Lean 4 / Mathlib proof, accepted by the project's checker (id `own_arXiv_2611_02760_Conjecture_3_c54275ab`; axioms propext, Classical.choice, Quot.sound). The proof has not been refereed.

The Lean proof uses a simplified host. Section 8 describes the differences from Sections 2-3. The original version in Sections 2-3 (with the sets omega(p)) was checked on paper only.

**Known before.** Directed cycles (arXiv:2512.05487), all tournaments (arXiv:2611.02760), and in Lean the weakly connected 3-vertex and strongly connected 4-vertex patterns (GitHub, Javiops/open-lemma, PR 8).

## 0. Conventions

f = |F| >= 3. "x ~ y" means that x, y are joined by an arc (in either direction). An *embedding* is an injective map V(F) -> V(G) that sends arcs to arcs; it *contains* v if v is in its image. Let t(v) be the number of embeddings containing v. Each copy of F is the image of exactly |Aut F| embeddings, so F-degree(v) = t(v)/|Aut F|, and it suffices to make t injective.
A *hom* is an arc-preserving map, not necessarily injective.

**Upper bound (U).** In a graph with M vertices, at most f^k M^(f-k) embeddings contain k given distinct vertices (none if k > f).

**Swap (W).** Let u, u' be non-adjacent vertices whose arcs to D^c agree (same neighbours in the same directions outside a set D). Exchanging u and u' is a bijection between the embeddings containing u, not u', and using no arc from u to D, and those containing u', not u, and using no arc from u' to D. Hence t(u) - t(u') = #{embeddings containing u, not u', using an arc from u to D} - #{the same with u, u' exchanged}.

## 1. The target H

**Lemma 1.** There is an oriented graph H such that
(H1) for every g in V(H) there are a hom phi: F -> H and distinct vertices u', a', e' of F with u' ~ a' ~ e' in F and phi(u') = g;
(H2) for P(x) = sum over homs phi: F -> H of prod_{w in V(F)} x_{phi(w)}, the polynomials dP/dx_g (g in V(H)) are pairwise distinct.

*Proof.* **F not a star** (the underlying graph is not K_{1,f-1}). Let H be an oriented graph with the fewest vertices such that a hom F -> H exists (F itself is a candidate). Every hom F -> H is onto V(H), since otherwise a vertex could be deleted from H.
(H1) Take any hom phi and u' in phi^{-1}(g). If every neighbour of u' had u' as its only neighbour, F, being connected, would be a star centred at u'. So some neighbour a' of u' has a neighbour e' != u'.
(H2) P is non-zero with non-negative coefficients, and every x_g divides it since homs are onto. Suppose dP/dx_g = dP/dx_k with g != k. In the coordinates s = x_g + x_k, d = x_g - x_k we get dP/dd = 0, so P is a polynomial q in s and the other variables. Setting x_g = 0 gives q(x_k, others) = 0 identically, so P = 0, a contradiction.

**F a star** with centre c, k arcs into c and l arcs out of c, k + l = f-1 >= 2. Let H be the directed triangle on Z_3 with arcs z -> z+1. For every z there is exactly one hom with c -> z, and it sends in-leaves to z-1 and out-leaves to z+1.
(H1) Take a leaf u', a' = c, e' another leaf, and rotate so that phi(u') = g.
(H2) P = sum_z x_z x_{z-1}^k x_{z+1}^l. If k, l >= 1, every variable divides P and the argument above applies. If kl = 0, let g, k' be the two indices compared, let j be the third index, and set x_j = 0. Exactly one term survives: P becomes x_a x_b^(f-1) with {a,b} = {g,k'}. Putting x_j = 0 commutes with the two derivatives, this polynomial is non-zero and divisible by x_g and x_k', and the argument above applies again. QED

Fix for each g a datum (phi_g, u'_g, a'_g, e'_g) as in (H1), and put alpha_g = phi_g(a'_g), eps_g = phi_g(e'_g). In H, g ~ alpha_g ~ eps_g.

## 2. The host G

Let h = |V(H)|, m = 6h+1, and I = V(H) x Z_m ("classes"; the second coordinate is the "component"). Let x_K (K in I) be positive integers, fixed later and depending only on F. Let P be a large even integer and

  b = P^4,  Q = P^2,  N = Pb = P^5.

Write [r] = {1,...,r}. The vertices of G are, for every K = (g,i) in I:

* main vertices X_K = [P] x [x_K b]; the vertex (p,v) has *level* p;
* special vertices S_K = {s_1,...,s_{P+1}}, A_K = {a_v : v in [x_K b]}, E_K = {e_j : j in [x_K b]}.

Every vertex has a *type* in V(H): g for X_K, alpha_g for S_K and A_K, eps_g for E_K. Vertices will be joined only if their types are adjacent in H, and the arc is directed as in H. So G maps homomorphically to H and is an oriented graph. It remains to say which pairs with adjacent types are joined.

* **Main-main.** X_(z,i) and X_(w,i') are completely joined if i = i' (and z ~ w in H), and not joined if i != i'.
* **Special-main.** Give each special set T belonging to K = (g,i) a set J_T = {i, i + r_T} of two components. Here r_T in {1,...,3h} is chosen once for each of the 3h pairs (g, kind of set), all different. If T, T' are different special sets then J_T != J_T': for equal i the r's differ, and for different i equality would give r_T + r_T' = 0 mod 6h+1, while 2 <= r_T + r_T' <= 6h. T is completely joined to X_(w,i') for all i' in J_T (and w ~ type(T)), with two exceptions concerning its own class K:
  - (p,v) in X_K is joined to s in S_K iff s in omega(p), where omega(p) = {s_1,...,s_p} for p <= P/2 and omega(p) = {s_{P+2-p},...,s_{P+1}} for p > P/2;
  - (p,v) in X_K is joined to a_w in A_K iff w != v.
* **Special-special.** Only S_K-E_K and A_K-E_K inside the same K: s_r ~ e_j iff j <= rQ, and a_v ~ e_j iff j <= v.

*Remarks.* |omega(p)| = p. Since omega(p) and omega(P+1-p) are complementary, every s in S_K lies in omega(p) for exactly P/2 levels p. Also (P+1)Q <= b <= x_K b, so s_r has exactly rQ neighbours in E_K. Every pair of sets other than X_K-S_K, X_K-A_K, S_K-E_K, A_K-E_K is completely joined or not joined at all; call this property (*).

|V(G)| =: M satisfies N <= M <= C N. The number of special vertices is O(b) = O(N/P). Below, C, c > 0 are constants depending only on F and x (not on P); they may change from line to line.

**Symmetries.** Two kinds of permutations are used. For K fixed:
* *level permutation* pi of [P]: (p,v) -> (pi p, v) on X_K, all else fixed. By (*) and since X_K-A_K adjacency depends only on v, it preserves all arcs except those between X_K and S_K.
* tau = tau_{v,v'}: exchanges (p,v) with (p,v') for all p, and a_v with a_v', all else fixed. It preserves all arcs except those between {a_v, a_v'} and E_K. If v > v', let R be the set of arcs a_v-e_j with v' < j <= v. Then tau is an automorphism of G - R.

**Lemma 2 (lower bounds).** Let K = (g,i), and let a in S_K u A_K, e in E_K, u in X_K with u ~ a ~ e. Let Z be a set of at most 4 vertices not containing u, a, e. For P large:
(a) at least c N^(f-3) embeddings contain u, a, e, use the arcs ua and ae, avoid Z, and have all other vertices main;
(b) at least c N^(f-2) embeddings contain u, a, use the arc ua, avoid Z, and have all vertices except a main;
(c) at least c N^(f-2) embeddings contain a, e, use the arc ae, avoid Z, and have all vertices except a, e main.
*Proof.* Use phi = phi_g, u', a', e'. Send a' to a, and u' to u (in (a), (b)), e' to e (in (a), (c)). Send the remaining vertices w of F one after another to distinct vertices of X_(phi(w),i) outside Z, choosing neighbours of a whenever w ~ a'. The vertex a is adjacent to all of X_(z,i), z ~ alpha_g, z != g; in X_K it is adjacent to at least half of the vertices (exactly half of the levels if a in S_K, all but P vertices if a in A_K). So each step has at least N/2 - P - f - 4 choices, which is at least cN. All arcs of F are respected: main-main pairs in one component and pairs e-main are completely joined when the types are adjacent (for the latter i in J_{E_K}), including e-u when e' ~ u' in F. Different choices give different embeddings. QED

## 3. Order inside each set

Fix K = (g,i). P is assumed large enough throughout.

**Lemma 3 (E).** t(e_j) > t(e_j') for j < j'.
*Proof.* e_j and e_j' are non-adjacent. By (*), and because s_r ~ e_j iff j <= rQ and a_v ~ e_j iff j <= v, each neighbour of e_j' is a neighbour of e_j. By (W) t(e_j) - t(e_j') is the number of embeddings containing e_j, not e_j', and using an arc from e_j to a vertex not adjacent to e_j'. The vertex a_j is such a neighbour, and Lemma 2(c) with a = a_j, e = e_j, Z = {e_j'} gives at least one embedding. QED

**Lemma 4 (A).** t(a_v) > t(a_v') for v > v'.
*Proof.* Embeddings containing both cancel. Embeddings containing a_v and not a_v' lie in G - a_v'; those containing a_v' and not a_v lie in G - a_v. tau maps G - a_v isomorphically onto the graph obtained from G - a_v' by deleting the arcs of R. So the difference is the number of embeddings in G - a_v' using an arc of R, which is positive by Lemma 2(c) (a = a_v, e = e_v, Z = {a_v'}). QED

**Lemma 5 (S).** t(s_r) > t(s_r') for r > r'.
*Proof.* Let L(r) be the number of embeddings containing s_r and no other vertex of S_K. All s in S_K are joined to the same number P/2 of levels of X_K. So a level permutation, together with s_r' -> s_r, is an isomorphism of G - (S_K \ {s_r'}) onto the graph obtained from G - (S_K \ {s_r}) by deleting the arcs s_r-e_j with r'Q < j <= rQ. Hence L(r) - L(r') is the number of embeddings in G - (S_K \ {s_r}) using one of these arcs. For each such j Lemma 2(c) gives at least cN^(f-2) embeddings in which e_j is the only vertex of E_K. These are different for different j, so L(r) - L(r') >= cQN^(f-2) = cP^2 N^(f-2). By (U) at most C P N^(f-2) embeddings contain s_r (or s_r') and another vertex of S_K. So t(s_r) - t(s_r') >= cP^2N^(f-2) - CPN^(f-2) > 0. QED

**Lemma 6 (X, same level).** Let u = (p,v), u' = (p,v') with v > v'. Then 0 < t(u') - t(u) <= C b N^(f-3).
*Proof.* tau is an automorphism of G - R exchanging u and u'. So
t(u') - t(u) = #{embeddings containing u', not u, using R} - #{embeddings containing u, not u', using R}.
u and u' have the same neighbours except that u' ~ a_v, u !~ a_v and u ~ a_v', u' !~ a_v'. Exchange u and u' as in (W): the embeddings that do not use the arc u'a_v (respectively ua_v') correspond to each other, and whether R is used does not change. So t(u') - t(u) = n_1 - n_2, where
n_1 = #{embeddings containing u', not u, using R and u'a_v},
n_2 = #{embeddings containing u, not u', using R and ua_v'}.
Upper bound: an embedding counted by n_1 contains u', a_v and some e_j, v' < j <= v, so by (U) n_1 <= C(v-v')N^(f-3) <= CbN^(f-3).
Lower bound: for each j in (v',v] Lemma 2(a) with u', a_v, e_j and Z = {u} gives at least cN^(f-3) embeddings in which e_j is the only vertex of E_K; these are different for different j, so n_1 >= c(v-v')N^(f-3). An embedding counted by n_2 contains the four vertices u, a_v', a_v (an end of an arc of R) and some e_j, v' < j <= v. So n_2 <= C(v-v')N^(f-4) by (U), and n_2 = 0 if f = 3. Hence n_1 > n_2 for P large. QED

**Lemma 7 (X, different levels).** If p > p' then t(p,v) > t(p',v') for all v, v'.
*Proof.* First let v = v'. Let u = (p,v), u' = (p',v); they have the same neighbours outside S_K. Classify the embeddings containing u by the set of vertices of S_K they contain.
(i) None: the numbers for u and u' are equal, by a level permutation.
(ii) At least two: at most C P^2 N^(f-3) embeddings, by (U), for each of u and u'.
(iii) Exactly one, s, and the embedding uses an arc between s and E_K. There are at most (P+1)^2 Q arcs between S_K and E_K, so by (U) there are at most C P^4 N^(f-3) such embeddings, for each of u and u'.
(iv) Exactly one, s, and no arc between s and E_K is used. These are the embeddings containing u and s in the graph G_s obtained from G - (S_K \ {s}) by deleting the arcs s-E_K. The vertex s is joined to exactly P/2 levels, and level permutations are symmetries of everything else. So the graphs G_s (s in S_K) are isomorphic by level permutations combined with s -> s', and the number of embeddings in question is a constant beta_1 if s ~ u and a constant beta_0 if s !~ u. Both depend only on v, neither on s nor on p. The total is p beta_1 + (P+1-p) beta_0.
To compare beta_1 and beta_0 take s and levels q, q' with s ~ (q,v) and s !~ (q',v). In G_s the neighbours of (q',v) are neighbours of (q,v), and s is the only additional neighbour of (q,v). By (W), beta_1 - beta_0 is the number of embeddings in G_s containing (q,v), not (q',v), and using the arc between (q,v) and s. [In (W) embeddings containing both cancel, and embeddings that contain neither s nor an arc to s correspond to each other.] By Lemma 2(b), beta_1 - beta_0 >= cN^(f-2).
Altogether t(p,v) - t(p',v) >= (p-p') c N^(f-2) - C(P^2 + P^4) N^(f-3) >= (c - 2C/P) N^(f-2), since N = P^5.
For v != v' add t(p',v) - t(p',v') >= -C b N^(f-3) = -(C/P) N^(f-2) from Lemma 6. The sum is positive for P large. QED

## 4. Separation of different sets

Let 𝒦 be the family of all the sets X_K, S_K, A_K, E_K (K in I): 4hm sets, a number independent of P. For T in 𝒦 let tau_T be its type, and J_T its set of components (J_T = {i} for T = X_(z,i)).

**Lemma 8.** For T in 𝒦 there is a polynomial L_T in the variables x = (x_K)_{K in I}, with non-negative coefficients and independent of P, such that t(v) = L_T(x) N^(f-1) + O(N^(f-1)/P) for all v in T (the constant in O depending on F and x).
*Proof.* There are O(N/P) special vertices, so by (U) the embeddings containing v and a special vertex other than v number O(N^(f-1)/P). Consider the embeddings with y -> v and all other vertices main, and sort them by the classes K(w) in I of the images of the vertices w != y. The assignment w -> K(w) =: (phi(w), i(w)) is admissible iff phi together with phi(y) = tau_T is a hom F -> H, adjacent vertices w, w' != y have i(w) = i(w'), and i(w) in J_T for w ~ y. For an admissible assignment every w has |X_K(w)| = x_K(w) N possible images, with two exceptions for w ~ y: if v in S_K and K(w) = K there are exactly x_K N/2, and if v in A_K and K(w) = K there are x_K N - P. Apart from these restrictions and injectivity, which changes each count by O(N^(f-2)), the choices are independent, because X_K-X_K' pairs are completely joined where needed. Sum over y and over the admissible assignments. L_T is the sum of the monomials prod_{w != y} x_K(w), with a factor 1/2 for each w ~ y with K(w) = K if T = S_K. QED

**Lemma 9.** The polynomials L_T (T in 𝒦) are pairwise distinct.
*Proof.* For j in Z_m substitute x_(z,j) = 1 for all z, and x_K = 0 for all K in other components. Then L_T becomes positive iff j in J_T. Indeed, if j not in J_T, every monomial contains the variable of a neighbour w of y, whose component is in J_T, and so vanishes. If j in J_T, there is a hom phi: F -> H and y with phi(y) = tau_T (by the choice of data: tau_T is g, phi_g(a'_g) or phi_g(e'_g)), and assigning all other vertices to component j is admissible and gives a positive term.
So L_T determines J_T. By Section 2 the sets J_T of the special sets are pairwise different and have two elements, and those of main sets have one element. The only remaining case is T = X_(z,i), T' = X_(w,i), z != w. For these, all vertices of an embedding with only main vertices lie in component i (F is connected), so L_T = (dP/dx_z)(x_(.,i)) and L_T' = (dP/dx_w)(x_(.,i)). These are different by (H2). QED

**Choice of x.** The product of the finitely many non-zero polynomials L_T - L_T' is a non-zero polynomial with rational coefficients, so it does not vanish at some point with positive integer coordinates. Fix x to be such a point; it depends only on F. Then the numbers L_T(x) are pairwise distinct.

## 5. Conclusion

Let P be even and large. If v, v' lie in the same set T of 𝒦, then t(v) != t(v') by Lemmas 3-7. If they lie in different sets T, T', then |t(v) - t(v')| >= |L_T(x) - L_T'(x)| N^(f-1) - O(N^(f-1)/P) > 0. So G is F-irregular. Since |V(G)| >= N = P^5 tends to infinity with P, there are infinitely many F-irregular oriented graphs, pairwise of different order. **QED**

## 6. Checks

`check_host.py P b Q` builds one component of the host (no second component, x = 1) and counts embeddings exactly by Moebius inversion over the partitions of V(F). It tests Lemmas 3-7 for all five 3-vertex patterns and six 4-vertex patterns. It does not test Section 4.

* `4 40 8`: no violation for 10 of the 11 patterns. For the out-star with 3 leaves Lemma 7 failed at 6 (level, class) pairs, and at 9 pairs with b = 100 and b = 200.
* This is a small-P effect: for that pattern the loss in Lemma 7 relative to the gain is about 8/P, whatever b is, so P = 4 is too small. With P = 8, 10, 12, 14 (b = 60) there was no violation.
* `6 80 10` for the directed path P4, and `10 55 5` for the alternating 4-cycle, the triangle with a pendant arc and the mixed 3-star: no violation.

These parameters are far from b = P^4, so the runs support the lemmas but do not prove them.

## 7. Status

The theorem is verified in Lean (statement `Swarm.Statement` in `solution.lean`). What a reader still has to judge is whether that statement says what Conjecture 3 says. It reads: for every k >= 3, every weakly connected oriented graph F on Fin k and every m there are n >= m and an oriented graph G on Fin n whose F-degrees (numbers of not necessarily induced subgraphs isomorphic to F containing the vertex) are pairwise distinct. "Infinitely many" is expressed by unbounded orders, which is equivalent because there are finitely many graphs of each order.

Prior art: no proof of the general statement was found in web searches, in GitHub issues and pull requests, or in arXiv:2612.05704 (3 December 2026), which lists only cycles and tournaments as known oriented cases. The web searches returned extracts only. Zenodo, the Palomar registry and Semantic Scholar could not be opened.

## 8. The version proved in Lean

Lemma 1, the components, the types, the sets A_K, E_K, the sets J_T and the leading-term argument of Section 4 are as above. The changes are these.

* **Parameters.** P = 4fR with R large, b = P^7, Q = P^3, N = Pb, and L = Rb = N/(4f) is the unit in the lower bounds; all indices start at 0. Main vertices (p,v) have 0 <= p < P and 0 <= v < x_K b.
* **The set S_K** is now {s_(p,t) : 0 <= t < p < P}. The vertex s_(p,t) is joined to all of X_K except level p, and to e_j iff j < (Pp+t)Q. So a main vertex of level p misses exactly p vertices of S_K, and S_K behaves like A_K: every special vertex is joined to almost all of X_K. The factor 1/2 in Lemma 8 disappears.
* **One comparison principle.** For an involution sigma of V(G) with sigma(u) = u', t(u) - t(u') equals the number of embeddings phi through u, not u', with sigma∘phi not an embedding, minus the same number with u and u' exchanged. All order lemmas use it.
* **S.** For s = s_(p,t), s' = s_(p',t') with Pp+t > Pp'+t', let sigma exchange s, s' and the levels p, p'. Embeddings on the losing side contain a second vertex of S_K, so there are at most P^2 f^2 M^(f-2) of them. The gain is at least Q L^(f-2), from the arcs s-e_j with (Pp'+t')Q <= j < (Pp+t)Q.
* **Same level.** As Lemma 6: t(p,v) < t(p,v') for v' < v.
* **Levels.** It suffices to show t(p'+1,v) < t(p',v') for all v, v'. Let sigma exchange the levels p'+1 and p', the columns v and v' (in X_K and A_K), and s_(p'+1,t) with s_(p',t) for t < p'. The only vertex of S_K without a partner is s_0 = s_(p'+1,p'). The gain is at least L^(f-2), from embeddings using the arc between (p',v') and s_0. An embedding on the losing side contains (p'+1,v) and either s_0 and a vertex of level p', or both ends of an S-E arc, or both ends of an arc a_v-e_j or a_v'-e_j. This gives at most (3 x_K b + P^4 Q) f^3 M^(f-3) embeddings, which is smaller for R large because L = Rb. No analogue of the constants beta_0, beta_1 is needed.
* **Lower bounds** (Lemma 2) come from Hall's theorem: if each of f sets has at least fL elements, there are pairwise disjoint subsets of size L.
* **(H2)** is used in this form: for g != k there is a set O of other vertices of H such that some hom F -> H has its image in O + g + k, but none has its image in O + k. Put x_g = t, x_k = 1-t, x_j = 1 on O and 0 elsewhere. If the two derivatives agreed, P would be constant in t, but it is 0 at t = 0 and positive at t = 1/2.

## References

* T. Dovzhenok, arXiv:2611.02760 (source, introduction and construction read).
* Dovzhenok, Lukashenko, Filiuta, arXiv:2512.05487 (not opened; cited from the source paper).
* T. Dovzhenok, A. Filuta, arXiv:2609.19245, undirected analogue (opening part read).
* T. Dovzhenok, arXiv:2612.05704, totally colored version (introduction and open problems read).
* Javiops/open-lemma, PR 8 (partial Lean result for small patterns).
