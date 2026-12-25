# The bound of Lemma 3.3 fails for hypergraphs with one isolated vertex

**Source.** A. C. Burgess, C. W. Jones, D. A. Pike, *Extending Graph Burning to Hypergraphs*, arXiv:2403.01001v2, Section 5, remark on Lemma 3.3.

**Statement.** "It seems like the bound from Lemma 3.3 also applies to disconnected hypergraphs with up to one isolated vertex, although a proof for this eludes us." That is: if H is disconnected with connected components G_1, ..., G_k, at most one of which is an isolated vertex, then

    b(H) <= b(G_1) + ... + b(G_k) - k + 1.

Lemma 3.3 of the paper is this bound when no component is an isolated vertex.

**Verdict.** False, already for graphs. The smallest graph counterexample is H = P_4 + K_1, with b(H) = 3 and bound 2. There are counterexamples for every number k >= 2 of components.

**Priority.** The counterexample P_4 + K_1 is not new here. It was already recorded, with the same argument, in the public repository FlareZ123/sniper (file cited below, dated 2026-12-05). In our project it was found in a preliminary screening of the paper and checked here before that file was found. This note adds a Lean proof, counterexamples for every k, and the corrected bound with + 2; we did not find these three in the files we searched there, but did not check the whole repository.

**Conventions (from the paper).** F_0 is empty. In round r a vertex v catches fire if some non-singleton edge containing v has all its other vertices in F_{r-1}; simultaneously the arsonist burns one source outside F_{r-1}. F_r is the set on fire after round r, and b(H) is the least r for which F_r can be all of V(H). On graphs this is ordinary graph burning.

## The counterexample

Let H be the path 0-1-2-3 together with an isolated vertex 4.

- b(P_4) = 2: burn 1, then 3 (0 and 2 catch fire in round 2). One round burns one vertex, so 1 is not enough.
- b(K_1) = 1. With k = 2 the conjectured bound is 2 + 1 - 2 + 1 = 2.
- Two rounds do not suffice: F_1 = {u}, and F_2 consists of u, its neighbours and one more source. As the maximum degree is 2, |F_2| <= 4 < 5.
- b(H) = 3: the sources 1, 4, 3 work. F_2 = {0,1,2,4}, and 3 is burned in round 3.

So b(H) = 3 > 2.

## Counterexamples for every k >= 2

Let H_t be t disjoint copies of P_4 and one isolated vertex w, with t >= 1. Here k = t + 1 and the bound is 2t + 1 - (t + 1) + 1 = t + 1. We show b(H_t) = t + 2.

*Lower bound.* Suppose t + 1 rounds suffice. Each of the t + 1 components needs a source, so each contains exactly one. The source on w uses one round, so one of the two last rounds t, t + 1 has its source on a path. This path has no other source, and its fire spreads for at most one round, so at most 3 of its 4 vertices burn. Contradiction. (With fewer rounds some component has no source.)

*Upper bound.* Burn the second vertex of each path in rounds 1, ..., t, then w in round t + 1, then the far end of the last path in round t + 2. A path burned from its second vertex is completely on fire two rounds later, so everything burns by round t + 2. The far end of the last path is not on fire after round t + 1, so its choice as a source is legal.

The excess here is always 1. For k = 2 there are also counterexamples with b arbitrarily large: P_{m^2} + K_1, m >= 2, where the bound is m. In m rounds the path would have to be burned with at most m - 1 of the radii 0, ..., m - 1; these burn at most m^2 - 1 vertices, since a radius j burns at most 2j + 1 and all m radii together burn at most m^2. So b >= m + 1.

## What remains true

The excess cannot exceed 1 where Lemma 3.3 applies. Let exactly one component be an isolated vertex w, let k >= 2, and let H' be H without w, with k - 1 components of total burning number S'. Lemma 3.3 (trivially if k = 2) gives b(H') <= S' - (k - 1) + 1. Lemma 3.2 gives b(H) <= b(H') + 1. As S = S' + 1 is the full sum,

    b(H) <= S - k + 2,

and H_t shows that this is attained for every k >= 2. This short consequence relies on the paper's Lemmas 3.2 and 3.3 and is not part of the Lean file.

*Side remark.* The paper calls a vertex isolated if it lies in no edge, and allows singleton edges. A vertex whose only edge is a singleton is then not isolated but has burning number 1, and the proof of Lemma 3.3 uses that non-isolated components have burning number at least 2. So Lemma 3.3 should be read without such components. The counterexamples above are simple graphs and do not depend on this point.

## Verification

- `solution.lean` contains the definitions, the statement and a proof of its negation, using H = P_4 + K_1 and Mathlib's `Hypergraph`.
- `check.py` computes exact burning numbers by breadth-first search. It gives b(H_t) = 3, 4, 5 for t = 1, 2, 3 (bounds 2, 3, 4), and b(P_4 + K_1) = 3, b(P_9 + K_1) = 4. Over labelled vertex sets with a fixed isolated vertex and no other isolated vertex, it finds no violation among graphs on at most 4 vertices and 15 violations among the 41 graphs on 5 vertices. Among hypergraphs with all edges of size at least 2 there are 3 violations of 12 on 4 vertices (for example, edges {0,1}, {0,1,2} plus an isolated vertex) and 964 of 1993 on 5 vertices. The excess was never more than 1.

## Prior art and limits of the search

- Settled in: github.com/FlareZ123/sniper, `problems/hypergraph-burning-density-and-sources/im-results/density-and-optimal-source-counterexamples-agent29.md`, paragraph "One isolated vertex" (Agent 29, dated 2026-12-05), read at commit 45f5eec7cb99ce77184f13448005e822bca3db9c. It is repeated in that folder's README and in a review file there. The authors call the example elementary and do not count it as a new solution.
- Web searches for the paper, its authors and the content found no other resolution. The later papers arXiv:2602.13149 and arXiv:2608.25627 were text-searched for "isolated" and "disconnected", without a relevant hit.
- Not opened: Zenodo, Semantic Scholar, the Palomar registry, the related Memorial University thesis, and the journal version of the paper (Ars Math. Contemp. 26 (2026) P3.07, as cited in the repository above), whose text may differ from arXiv v2. The GitHub issue search was only partly available because of rate limits.

## References

1. A. C. Burgess, C. W. Jones, D. A. Pike, Extending Graph Burning to Hypergraphs, arXiv:2403.01001v2.
2. FlareZ123/sniper, GitHub repository, file and commit as above.
