# The number of bars of a filtered flag complex is at most the Betti number of the Turán graph

**Source.** L. Beers, M. B. Botnan, *Extremal Betti Numbers and Persistence in Flag Complexes*, arXiv:2502.21294 (SoCG 2025), Conjecture 1:

> If G is a filtration on n vertices, then the number of intervals in the barcode of G in homology degree k satisfies |B_k^FL(G)| ≤ β_k^FL(T_{n,k+1}).

Conventions of the paper: X(G) is the flag complex of G, homology is **reduced** with coefficients in a fixed field F, a filtration is an increasing sequence G_1 ⊆ ... ⊆ G_m of graphs, B_k is the barcode of H̃_k(X(G_1)) → ... → H̃_k(X(G_m)), T_{n,k+1} is the Turán graph with k+1 parts, and β_k^FL(T_{n,k+1}) is the product of (n_i − 1) over its part sizes n_i (0 if n < k+1).
The conjecture is stated for all filtrations, not only edgewise ones. The paper settles k = 1.

**Verdict: the conjecture is true** for every k ≥ 0, every n, every field and every filtration. The proof is Zykov symmetrization, applied to a whole filtration at once.

## Setting

V is a set of n vertices. For each t = 1..m we have G_t, a graph on a subset of V, increasing in t. (Fixed vertex set V: the special case where all vertices are present from the start.) X_t = X(G_t); the empty simplex belongs to every X_t, so the augmented chain complex computes reduced homology. "v is never adjacent to u" means: in no G_t.

For a persistence module M = (M_1 → ... → M_m) of finite-dimensional spaces let g(M) be its number of bars. Every bar has one first and one last index, so with M_0 = M_{m+1} = 0

g(M) = Σ_t dim coker(M_{t−1} → M_t) = Σ_t dim ker(M_t → M_{t+1}).

**(1)** If A → B → C is exact at B (maps of persistence modules), then g(B) ≤ g(A) + g(C).
*Proof.* Let A' = im(A → B) and C' = B/A' ⊆ C. The cokernel formula gives g(A') ≤ g(A), since A' is a quotient of A. The kernel formula gives g(C') ≤ g(C), since C' ⊆ C. The kernel formula and left exactness of ker give g(B) ≤ g(A') + g(C'). ∎

**(2)** If A ⊕ C embeds in B, then g(A) + g(C) ≤ g(B) (kernel formula).

For a vertex v let X − v be the filtration with v deleted, and lk v the filtration t ↦ lk_{X_t}(v). When v is not yet present at time t, lk_{X_t}(v) is the void complex, which has no simplices at all, not even the empty one, and has zero homology. When v is present and isolated, the link is {∅}, with H̃_{−1} = F. Write g_k(X) for the number of bars in degree k. For a chain c on simplices not containing v let v·c be the cone, so ∂(v·c) = c − v·∂c.

**Lemma 1 (deletion).** g_k(X) ≤ g_k(X − v) + g_{k−1}(lk v).
*Proof.* Mayer–Vietoris for X_t = (X_t − v) ∪ star(v), whose intersection is lk v, natural in t: H̃_k(X − v) → H̃_k(X) → H̃_{k−1}(lk v) is exact in the middle (the star is a cone or void). Use (1). ∎

**Lemma 2 (twins).** Suppose u ≠ v are never adjacent and are twins, that is, lk_{X_t}(u) = lk_{X_t}(v) for all t (in particular they appear at the same time). Then g_k(X) = g_k(X − v) + g_{k−1}(lk v).
*Proof.* By Lemma 1 and (2) it suffices that (a, z) ↦ a + v·z − u·z induces an injection H̃_k(X − v) ⊕ H̃_{k−1}(lk v) → H̃_k(X), natural in t. For a cycle z we have ∂(v·z − u·z) = 0, and for z = ∂w, v·∂w − u·∂w = ∂(u·w − v·w), so the map is well defined. Suppose a + v·z − u·z = ∂w with w = w_0 + v·l, where w_0 and l do not involve v; then l is a chain of lk v. Comparing the parts that contain v gives z = −∂l. So z bounds in lk v, and then a bounds in X, say a = ∂(w_0' + v·l') = ∂w_0' + l' − v·∂l'. Hence ∂l' = 0 and a = ∂w_0' + l' = ∂(w_0' + u·l'), and u·l' is a chain of X − v because lk u = lk v. ∎

**Lemma 3 (symmetrization).** Let u, v be never adjacent. Let U be the set of all twins of u (u included; twins as in Lemma 2) and V' the set of all twins of v, and assume U ≠ V'. Then turning all vertices of V' into twins of u, or turning all vertices of U into twins of v, does not decrease g_k.
*Proof.* No two vertices of U ∪ V' are ever adjacent. For s + s' = |U| + |V'| let X(s, s') be the filtration in which s of these vertices are twins of u and s' are twins of v, and everything else is unchanged. The links p = g_{k−1}(lk u) and q = g_{k−1}(lk v) live on the other vertices and do not depend on s, s'. By symmetry assume p ≥ q. If s, s' ≥ 1, then Lemma 1 followed by Lemma 2 gives

g_k(X(s, s')) ≤ g_k(X(s, s'−1)) + q ≤ g_k(X(s, s'−1)) + p = g_k(X(s+1, s'−1)).

Lemma 2 applies because a vertex of type u is still present. Iterate until s' = 0. ∎

## Theorem

**Theorem.** g_k(X) ≤ β_k^FL(T_{n,k+1}) for every k ≥ 0.

*Proof.* The relation "u = v, or u and v are twins" is an equivalence relation on V. Twins have equal neighbourhoods at every time, so they are never adjacent. Let r be the number of classes. Then every G_t is a blow-up: between two classes it has all edges or none, a class is present entirely or not at all, and there are no edges inside a class. In particular every clique has at most r vertices. Induct on r + m (n is fixed). If m = 0 there is nothing to prove.

*Case 1: r ≤ k + 1.* No X_t has a simplex of dimension k + 1. So H̃_k(X_t) = Z_k(X_t), all maps of the persistence module are inclusions, and g_k(X) = dim Z_k(X_m). X_m is contained in the flag complex Y of the complete multipartite graph on all of V whose parts are the r classes, and Y has no (k+1)-simplex either. Hence g_k(X) ≤ dim Z_k(Y) = β_k(Y). This is 0 if r ≤ k, and Π(a_i − 1) for the class sizes a_1, ..., a_{k+1} if r = k + 1, because Y is a join of k+1 discrete sets. By Lemma 9 of the paper the product is largest for balanced sizes, where it is β_k^FL(T_{n,k+1}).

*Case 2: r ≥ k + 2 and some two classes are never adjacent.* By Lemma 3 (with these two classes as U and V') we may merge them without decreasing g_k. Other vertices that were twins stay twins, so r drops, and induction applies.

*Case 3: r ≥ k + 2 and any two classes are adjacent at some time.* Then in G_m all vertices are present and G_m is the complete multipartite graph with r parts. X_m is the join of r nonempty discrete sets, so its reduced homology is concentrated in degree r − 1 ≥ k + 1 and H̃_k(X_m) = 0. No bar of degree k reaches index m, and dropping G_m leaves the number of bars unchanged. After dropping it, m is smaller and r has not grown, so induction applies. ∎

The bound is attained by any filtration ending in T_{n,k+1}, since the last homology group is then Z_k and all bars survive to the end.

## Checks

`check.py` (run: `python3 check.py 6000`) draws random filtrations with n ≤ 8, vertices appearing at random times, and k = 0..3. It computes the bars of nonzero length over GF(2) and asserts the theorem and the symmetrization inequality g_k(X) ≤ max(g_k(u made a twin of v), g_k(v made a twin of u)). All 6000 cases passed. This is a test of the argument, not part of the proof.

## Prior art

Web searches by title, authors and content found only the paper itself. The tracker entry Open Math Agents pull 73930 concerns, according to the brief, the known Theorem 10 (a single graph). GitHub issue search was rate-limited, and Zenodo, Palomar and Semantic Scholar could not be opened, so they were not searched.

## References

- L. Beers, M. B. Botnan, arXiv:2502.21294.
- M. Adamaszek, *Extremal problems related to Betti numbers of flag complexes*, Discrete Appl. Math. 173 (2014), 8–15 (single graph case; cited through the source, not consulted here).
- A. A. Zykov, *On some properties of linear complexes*, Mat. Sbornik 24 (1949) (symmetrization; background, not consulted here).
