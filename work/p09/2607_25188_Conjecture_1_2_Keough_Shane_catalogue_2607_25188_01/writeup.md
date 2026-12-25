# The Keough–Shane conjecture on dominating sets in a graph and its complement: already settled; a second proof

**Source.** L. Keough, D. Shane, *Toward a Nordhaus–Gaddum inequality for the number of dominating sets*, Involve 12 (2019), arXiv:1808.05576, Conjecture 1.2; restated as Conjecture 1.2 in T. N. Sanh, arXiv:2607.25188.

**Statement.** Let ∂(G) be the number of dominating sets of G, and G' the complement of G. For every graph G on n vertices,

    ∂(G) + ∂(G') <= 2 (2^⌊n/2⌋ − 1)(2^⌈n/2⌉ − 1) + 2.

**Verdict.** Already solved. The conjecture is true for all n, and a complete Lean proof for all n was published by Open Math Agents in late November 2026, before this work. **No priority is claimed here.** This file records an independent second proof by a different method (induction on n), also checked in Lean (`solution.lean`; axioms propext, Classical.choice, Quot.sound only). The uniqueness of the extremal graphs is not proved here.

## Earlier work

- Keough–Shane: weaker bound for all n, degree condition for an extremal graph, computer check of the conjecture for n <= 10.
- Sanh (arXiv:2607.25188): bipartite graphs, all n.
- Repository mxym/math, `research/nordhaus-gaddum-domination-counts` (pull request 137, merged 19 November 2026): n >= 160, with the equality cases.
- **Open Math Agents, entry `arxiv-1808.05576`** (github.com/lefttosolve2/open-math-agents, files `statements/arxiv-1808.05576.lean` and `proofs/arxiv-1808.05576.lean`): the full statement for every n and every graph on Fin n. Pull requests 12925 (merged 27 November 2026), 19775 and 46888 "shorter proof" (28 November), 130738 (30 November). The statement file credits @pyaf for the formal statement. We did not establish the login of the prover, because access to the pull request pages was refused. The method, from the file's own description: split over disjoint unions; for a graph connected together with its complement, take an induced path on 4 vertices (Seinsche) and count failures by their trace on 5 or 6 vertices.

We read the statement and parts of that proof file (it contains no `sorry` or new axiom by text search), but did not recompile it. We found it only after finishing the proof below, because the first lookup used the number of Sanh's paper and not that of the original paper.

## Reformulation

N(v), N'(v) are the open neighbourhoods in G, G'. Write d(v) = |N(v)|, d'(v) = |N'(v)|, so d(v) + d'(v) = n − 1. A set fails to dominate G' exactly when it lies in some N(v). Let a(G) be the number of sets contained in some N(v), and W(G) = a(G) + a(G'). Then ∂(G) + ∂(G') = 2^(n+1) − W(G), and the conjecture is equivalent to

    W(G) >= T(n) := 2·2^⌊n/2⌋ + 2·2^⌈n/2⌉ − 4.

## The induction step

For a vertex v let A(v) be the number of sets S ⊆ V∖v with S ∪ {v} contained in some N(x), i.e. the size of the union of the power sets of N(x)∖v over x in N(v). Let B(v) be the same number in G'. Sets counted by a(G − v) do not contain v, so

    W(G) >= W(G − v) + A(v) + B(v).

T(2m) − T(2m−1) = 2^m and T(2m+1) − T(2m) = 2^(m+1). So by induction it is enough to show, for each G, that either **some** vertex v is *good*, meaning A(v) + B(v) >= 2^m (n = 2m) or >= 2^(m+1) (n = 2m+1), or W(G) >= T(n) directly. T(0) = 0, and W = 2 = T(1) for n = 1. Everything is symmetric under G <-> G'. (Keough and Shane remark that induction fails for an arbitrary added vertex; the point is that v may be chosen.)

**Tools.** For sets of vertices X, Y, Z:

- (C1) if Z ⊄ X, at least half of the subsets of Z are not inside X; if |Z∖X| >= 2, at least 3/4;
- (C2) if Z ⊄ X and Z ⊄ Y, at least 1/4 of the subsets of Z are inside neither; if Z ⊄ X ∪ Y, at least 1/2.

(For C2 take a in Z∖X, b in Z∖Y and the subsets of Z containing a and b.)

- (M) If d(x) > d(y), some v is adjacent to x, not adjacent to y, and v ≠ y. *Proof.* Otherwise N(x)∖y ⊆ N(y). If y is not in N(x) this gives d(x) <= d(y). If y is in N(x), then x is in N(y) but not in N(x), so d(y) >= d(x) − 1 + 1. Contradiction.
- (K) If G is complete bipartite with nonempty parts P, Q, then W(G) >= 2·2^|P| + 2·2^|Q| − 4: subsets of P or of Q in G, proper subsets of P or of Q in G'.
- (Z) If z in N'(v) has no neighbour in N(v), then N(z) ⊆ N'(v)∖z, so d(z) <= d'(v) − 1.

If x is in N(v), then A(v) >= 2^(d(x)−1).

## n = 2m, m >= 1

If d(x) >= m+1 for some x, any neighbour of x is good; the same holds in G'. So all d, d' <= m, i.e. d is m−1 or m. If both values occur, take x, y with d(x) = m, d(y) = m−1, so d'(y) = m; the v of (M) has A(v), B(v) >= 2^(m−1) and is good. Otherwise, up to complement, G is m-regular. Fix any v.

- If two neighbours x, x' of v have N(x) ≠ N(x'), then A(v) >= 2^(m−1) + 2^(m−2) by (C1). Here m >= 2, so v has a non-neighbour y, d'(y) = m−1, and B(v) >= 2^(m−2). So v is good.
- Otherwise all p in N(v) have the same neighbourhood Y, |Y| = m, disjoint from N(v). So V = N(v) ∪ Y, and by regularity G = K_{m,m}. Use (K).

## n = 2m+1

For n = 1 the bound was checked. Let m >= 1. If d(x) >= m+2 or d'(x) >= m+2, there is a good vertex as before. So d takes values in {m−1, m, m+1}. If both m+1 and m−1 occur, (M) gives v with A(v), B(v) >= 2^m, good. So up to complement all degrees are m or m+1. Let H, L be the vertices of degree m+1, m. For x in H: d'(x) = m−1; for y in L: d'(y) = m.

### Case 1: G is m-regular

m odd is impossible (degree sum). For m = 2 the map v -> N(v) is injective (if N(u) = N(u') = {a,b}, then u,u',a,b carry all their edges and the fifth vertex has degree 0). So a(G) >= 5 singletons + 5 pairs = 10, likewise a(G') >= 10, and 20 = T(5).

Let m >= 4 and q = 2^(m−2); good means A + B >= 8q. Fix v and write N = N(v), M = N'(v), |N| = |M| = m, and X_u = N(u)∖v for u in N, |X_u| = m−1. Claim: **A(v) >= 4q, or A(v) >= 3q and B(v) >= 5q.** Applying this to G and to G' shows that v is good.

By (Z) every z in M lies in some X_u. So the X_u are not all equal (|M| > m−1). Take X_x ≠ X_x'. By (C1), A >= 3q. Assume A < 4q. By (C2) every X_u ⊆ X_x ∪ X_x'.

*(i) |X_x'∖X_x| >= 2.* Then two sets give 3.5q, and a third distinct X_u would give 4q by (C2). So each X_u is X_x or X_x'. If x ~ x', each u in N is adjacent to x or x', so N ⊆ X_x ∪ X_x', and also M ⊆ X_x ∪ X_x'; then 2m <= 2(m−1), false. If x ≁ x', no w in N lies in X_x ∪ X_x' (it would be adjacent to x or x', and X_w would contain x or x', but x and x' lie in neither set). So X_x ∪ X_x' ⊆ M and |X_x'∖X_x| <= m − (m−1) = 1, false.

*(ii) |X_x'∖X_x| = 1.* Let Z = X_x ∪ X_x', |Z| = m. Each X_u is Z minus one element.
 First, N ∩ Z = ∅. Let w be in N ∩ Z. Then X_w = Z∖w. Take w' in N with X_w' ≠ X_w. Then w is in X_w', so w' is in X_w ⊆ Z and X_w' = Z∖w'. If some u in N were outside Z, then u ≁ w, so X_u = Z∖w contains w', so u is in X_w' ⊆ Z, a contradiction. So N = Z. But then no X_u meets M, contradicting (Z).
 So Z ⊆ M, and Z = M by size. Each u in N is non-adjacent to exactly one element of Z. Let T_z be the set of u in N missing z. The T_z partition N, and T_a, T_b are nonempty for two elements a ≠ b (those missed by x and x'). Suppose all other T_c are empty. Then such c are adjacent to all of N and have no further neighbours. So a has neighbours only in N∖T_a and possibly b, giving |T_a| <= 1; likewise |T_b| <= 1, so m <= 2, false. So there are three elements a, b, c with nonempty T, and a fourth element d in Z since m >= 4. The sets N'(z)∖v have m−1 elements, and an element of T_z lies in N'(z)∖v and in no other N'(z')∖v with z' in Z. Taking d, a, b, c in this order, (C1) gives B >= 2q + q + q + q = 5q.

### Case 2: G is (m+1)-regular

If m = 1, G = K_3: a(G) = 7, a(G') = 1, W = 8 = T(3). Let m >= 2. Fix v; |N(v)| = m+1, |N'(v)| = m−1 >= 1, |X_u| = m. Every x in N(v) has a neighbour in N(v), otherwise X_x ⊆ N'(v). Take x ~ x' in N(v); then X_x ≠ X_x' since x' is in X_x only. Also B >= 2^(m−2). With unit 2^(m−2): A >= 4 + 2 = 6, B >= 1, and good means 8. If v is not good, a third distinct set (+1) is excluded, and so is |X_x'∖X_x| >= 2 (+1). So each X_u is X_x or X_x', and the two sets differ by one element in each direction. If X_u = X_x then u ~ x', so u is in X_x', and u is not in X_u = X_x. Similarly in the other case. So N(v) lies in the symmetric difference, m+1 <= 2, false.

### Case 3: H and L are both nonempty

**(α)** If u has two neighbours in H with distinct neighbourhoods and a non-neighbour in L, then u is good: A >= 2^m + 2^(m−1), B >= 2^(m−1).

Assume no vertex is good and G is not K_{m,m+1}. By (M) there are v, x in H, y in L with v ~ x, v ≁ y, v ≠ y. By (α) all neighbours of v in H have the neighbourhood N(x). Let N = N(v), M = N'(v).

**(a) N(u) ⊆ N(x) for all u in N.** Then N ∩ N(x) = ∅ (if w is in both, x is in N(w) ⊆ N(x)). By sizes |N| = m, so v is in L, and V = N ∪ N(x).

- N(x) ⊆ L. Let z in N(x) have degree m+1. Then z has a neighbour z' outside N, so z' is in N(x), and z' ≠ v because z is not in N. Now z' has the H-neighbours x and z, with v in N(x) but not in N(z), and the non-neighbour v in L. This contradicts (α).
- If N(u) = N(x) for all u in N, then each z in N(x) is adjacent to all of N and has degree m, so G = K_{m,m+1}, for which (K) gives the bound.
- Otherwise some r in N has N(r) ≠ N(x), and N(r) = N(x)∖a. (Each u in N misses at most one element of N(x), because d(u) >= m.) As a misses r and has degree m, it has a neighbour a' in N(x). As a' has the neighbour a and degree m, it misses some r' in N. The vertices x, r, r' are distinct, so m >= 3 and there is z in N(x)∖{v, a, a'}, adjacent to r and r'. The sets N'(z)∖v, N'(a)∖v, N'(a')∖v have m−1 elements; r lies in the second and not in the first, r' in the third and in neither of the others. So B >= 2^(m−1) + 2^(m−2) + 2^(m−2) = 2^m. With A >= 2^m, v is good. Contradiction.

**(b) Some r in N has N(r) ⊄ N(x).** Every such vertex is in L. So A >= 2^m + 2^(m−2). Also B >= 2^(m−1).

*(b1) N'(h) ⊆ N'(y) for all h in M.* If h in M were in N'(y), then y would be in N'(h) ⊆ N'(y), false. So M ∩ N'(y) = ∅. Two distinct h, h' in M are adjacent (else h' is in N'(h) ⊆ N'(y)). Every e in E := N∖N'(y) is adjacent to all of M (else e is in N'(h)). Put Y = N'(y)∖v, |Y| = m−1, Y ⊆ N.

- *v in L.* |N| = |M| = m, |E| = 1, E = {e}. N(e) contains v and M, so N(e) = M ∪ v and e is in H. As r is in L, r ≠ e, so r is in Y. r has degree m, r ≁ e, and r has at most the m−1 neighbours v and Y∖r outside M, so r has a neighbour h in M. h is adjacent to M∖h, e and r, so h is in H; h ≠ y since r ≁ y. Now y has the H-neighbours e and h, with v in N(e) but not in N(h), and the non-neighbour v in L. This contradicts (α).
- *v in H.* |N| = m+1, |M| = m−1, |E| = 2. Some e in E is adjacent to some s in Y: otherwise each s in Y has a neighbour in M (the others number at most 1 + (m−2)), not equal to y. Since |Y| = m−1 > m−2 = |M∖y|, some h in M has two neighbours in Y, and d(h) >= (m−2) + 2 + 2 = m+2, false. So e is adjacent to v, M and s, and e is in H. Now s has the H-neighbours v and e, with v in N(e) but not in N(v), and the non-neighbour y in L. This contradicts (α).

*(b2) Some h in M has N'(h) ⊄ N'(y).* As |N'(h)∖v| >= m−2 and this set is nonempty, m >= 2, and (C1) gives B >= 2^(m−1) + 2^(m−3).

- Since v is not good, A < 2^m + 2^(m−2) + 2^(m−3). By (C1), N(r)∖N(x) has just one element. By (C2), every u in N with N(u) ⊄ N(x) has N(u) = N(r).
- x ~ r. Suppose not. If s were in N ∩ N(x), then x is in N(s), so N(s) ⊄ N(x) and N(s) = N(r), so x ~ r, false. So N ∩ N(x) = ∅ and by sizes V = N ∪ N(x). Let w be in N(r)∖N(x). Then w is in N, and r is in N(w) but not in N(x), so N(w) = N(r) contains w, false.
- So N(r)∖N(x) = {x}, and N(u) ⊆ N(x) ∪ {x} for all u in N. If z in M were outside N(x), it would have no neighbour in N, and (Z) gives m + 1 <= |M| <= m, false. So M ⊆ N(x). Since N(x) also contains v and r, |M| <= m−1, so v is in H and |N| = m+1 >= 3.
- Take u in N, u ≠ x, r. Then u ≁ r: otherwise u is in N(r)∖x ⊆ N(x), so x is in N(u), so N(u) = N(r) contains u, false. And u is in L, since otherwise N(u) = N(x) contains r. Now r has the H-neighbours x and v, with v in N(x) but not in N(v), and the non-neighbour u in L. This contradicts (α).

This completes the proof. ∎

## Checks

- `solution.lean`: complete formal proof; checker output `PASS id=own_arXiv_2607_25188_Conjecture_1_2_0e705ba8`. The formal statement quantifies over all finite types V and all simple graphs on V, and is written in the integers.
- `step.cpp`: reads graph6 from nauty's `geng`. For all graphs with 2 <= n <= 8 and all graphs with n = 9 and degrees in {4,5}, the conjecture held. In that range the graphs with no good vertex are exactly those the proof treats directly: K_{m,m}, K_{m,m+1}, C_5 and K_3, and their complements. This check is not used in the proof.

## What was not done

- Equality cases are not determined for general n.
- arXiv, Zenodo, Semantic Scholar and the Palomar registry could not be searched directly from this machine, and some GitHub searches were refused by rate limits.
- The Open Math Agents proof was not recompiled.

## References

1. L. Keough, D. Shane, arXiv:1808.05576; Involve 12 (2019), no. 7.
2. T. N. Sanh, arXiv:2607.25188 (2026).
3. S. Wagner, A note on the number of dominating sets of a graph, Util. Math. 92 (2013) 25–31 (cited through 1).
4. github.com/mxym/math, research/nordhaus-gaddum-domination-counts (19 November 2026), n >= 160.
5. github.com/lefttosolve2/open-math-agents, entry arxiv-1808.05576 (27–30 November 2026), all n.
