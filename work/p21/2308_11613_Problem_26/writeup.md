# Star-plus-matching ascending decompositions: a negative answer

**Source.** K. Katsamaktsis, S. Letzter, A. Pokrovskiy, B. Sudakov, *Ascending Subgraph Decomposition*, arXiv:2308.11613v2, Problem 26 (concluding remarks).

**Statement.** "Does every sufficiently large graph G with C(m+1,2) edges have an ascending subgraph decomposition H_1, ..., H_m, where each H_i is a disjoint union of a star and a matching?" Here E(G) is partitioned into H_1, ..., H_m, e(H_i) = i, and H_i is isomorphic to a subgraph of H_{i+1}. "Disjoint union" is vertex-disjoint (the paper says "edge-disjoint union" when it means that, and calls the matching part "isolated").

**Verdict.** No. For every m >= 5 there is a graph with C(m+1,2) edges in which already H_m does not fit.

## Proof

**Lemma.** Let G be bipartite with sides A, B of size at most a, and let H be a subgraph of G that is the vertex-disjoint union of a star and a matching. Then e(H) <= a.

*Proof.* Let c be the centre of the star (if the star is a single edge, either end; if there is no star, any vertex). Every vertex of H other than c has degree at most 1 in H: a leaf has only the neighbour c, and a matching vertex has only its partner. Let Y be the side of G not containing c. Each edge of H has exactly one end in Y, and each vertex of Y is in at most one edge of H. So e(H) <= |Y| <= a. QED

**Theorem.** For every m >= 5 there is a graph G with C(m+1,2) edges in which no subgraph with m edges is a disjoint union of a star and a matching. In particular G has no decomposition as in Problem 26.

*Proof.* Put a = m-1. Then a^2 - m(m+1)/2 = (m^2 - 5m + 2)/2, which is 1 for m = 5 and increases for m >= 3, so K_{a,a} has at least C(m+1,2) edges. Let G be any subgraph of K_{a,a} with exactly C(m+1,2) edges. By the Lemma a star plus a matching in G has at most a = m-1 < m edges. QED

## Remarks

1. **The gap is linear in m.** Taking a = ceil(sqrt(C(m+1,2))), so a is about m/sqrt(2), no H_i with i > a fits. When C(m+1,2) = a^2 (m = 8, 49, 288, ...), G = K_{a,a} itself is a counterexample.
2. **A non-bipartite example** (the idea this work started from). Let n = 5p, p >= 3, and let G be the complete p-partite graph with parts of size 5 plus one edge inside each of 3 parts. Then e(G) = C(n,2) - 2n + 3 = C(n-2,2), so m = n-3. Take a star with centre c and s leaves plus a disjoint matching with t edges. The nonneighbours of c lie in its own part. If c is on an added edge, deg c = n-4 and no edge joins two nonneighbours, so each matching edge uses a neighbour of c, s + t <= deg c = n-4. Otherwise deg c = n-5 and at most one edge joins two nonneighbours, so s + (t-1) <= n-5. Either way e(H) <= n-4 < m. (A matching alone has at most n/2 edges.)
3. **What is not affected.** The theorem of the paper (pieces that are a star plus components of bounded size) and the star-forest conjecture (Conjecture 25) are untouched: K_{a,a} contains star forests with 2a-2 edges. Only the wish that all the small components be single edges fails. We do not know whether components with at most 2 edges suffice.

## Checks

- `solution.lean` in this folder: formal statement of Problem 26 and a proof of its negation, including the version for every m >= 5 (`no_large_piece`).
- `check.py`: exact maximum of star plus disjoint matching (all centres, all leaf sets, maximum matching on the rest). For m = 5, 6, 7, 8 and 20 random choices of G in K_{m-1,m-1} each, the maximum was m-1. For the example in Remark 2 with n = 15 (78 edges, m = 12) it is 11.

## Prior art and uncertainty

Web searches (several phrasings, title, authors) and a local index of recent arXiv papers and public trackers showed no earlier answer. Zenodo, the Palomar registry and Semantic Scholar could not be opened, and GitHub issue searches were cut off by rate limits in this session. The argument is short, so it may well have been noticed before. The mathematics itself is not in doubt.

## Correction (December 25, 2026): not first

Zixuan He, 'An unbounded obstruction to star-and-matching ascending decompositions', Zenodo, 1 December 2026, https://doi.org/10.5281/zenodo.24700605 , answers the question in the same way (we read the abstract, which contains the whole construction).

Our work was found independently and is checked in Lean, but it is not the first.

## References

- K. Katsamaktsis, S. Letzter, A. Pokrovskiy, B. Sudakov, Ascending Subgraph Decomposition, arXiv:2308.11613.
- J. M. Aroca, A. Llado, On star-forest ascending subgraph decomposition, arXiv:1512.02161 (related work on bipartite graphs).
