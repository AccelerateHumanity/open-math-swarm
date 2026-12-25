# Referee report, literature lens: Erdos111.erdos_111.variants.one_add_eps

Verdict: NOT refuted. The sources I could reach show no earlier resolution of the single-graph variant, no earlier
statement of the conditional result, and no known theorem that it contradicts. This is not evidence of novelty.

## Read directly
- The Lean statement and the write-up. The clone of formal-conjectures (main fetched today, last change to 111.lean is PR #6635) still
  tags the variant `research open`.
- Local PR index: #3785, #6635, #8462, #8927, #9160. None claims the single-graph variant.
- C. Lambie-Hanson, arXiv:1902.08177v2 (introduction to section 5). The write-up attributes the restricted-colouring device correctly: proof of
  Theorem A, one down-edge per index k with tau(alpha)=k, base relation from club guessing. The paper bounds chromatic numbers of
  finite subgraphs, not edge-deletion numbers, so it does not contain the claim.
- github.com/plasma-ai/erdos-111 README: h_G(n)/n -> infinity for every graph that is not countably colourable; no rate.
  Compatible with O(n log n).
- github.com/lean4human/L4H-20261215-202734-94D0-ErdosNearLinearBipartizationEdgeDeletion (README, theorem list of the Lean proof; not built):
  strict bound m^{1+eps} for all m, graph depending on eps, by shift graphs, tree of colourings and a weighted 2-colouring.
- github.com/RasmusRahbekOestergaard-New/ErdosMath, Problem111 (searched by keyword): nothing on the single-graph variant.

## Search extracts only
- Clary's epsilon-dependent theorem (MathWorld, Chromatic Number). The extract gives arXiv:2611.13580 for it, but that number is
  an unrelated paper (Choi and Sieniawski, on cycles of length 0 mod k), so do not cite it. The extract says the graph may depend on eps.
- Zenodo 24715360 and 24730732: h_G(n) >= c n log n for abelian Cayley graphs and for Cayley graphs with conjugation-invariant generators,
  of uncountable chromatic number. No conflict with an O(n log n) upper bound for another graph.
- Zenodo 25091168 (bipartisation budgets): concerns smaller budgets.
- 1337isnot1337/solved-conjectures issue #1014: O_k(n^{1+1/k}) for shift graphs. Full text not read.
- Erdos, Hajnal, Szemeredi 1982: n^{3/2} construction and linear lower bound.
- Komjath and Shelah, arXiv:math/0212064: consistency result on chromatic numbers of finite subgraphs, not on edge deletion.

## Consistency with known theorems, and hand check
- The bound (k-1)n+(k+1)n^{1+1/(k+1)}, optimised to O(n log n), is superlinear, as the Plasma theorem requires.
- I also read the proof line by line (outside the main lens) and found no error: the homogeneity argument for chi >= aleph_1, the bound of at most i
  forbidden first entries against i+1 candidates, the induction in the counting lemma, and the passage to h_G.

## Remarks (not flaws)
- The counting lemma is close to Clary's bound (2k-1)n^{1+1/k} for shift graphs, which was proved by a weighted inductive 2-colouring, and the
  tree-of-colourings step is also in that work. The part not found elsewhere is one graph for all eps from omega-sequences and an omega-Erdos cardinal.
  The write-up should credit the lemma as a variant of Clary's.
- The result is conditional and must not be recorded as a solution of the target.

## Not opened or not searched
erdosproblems.com (page and forum), the Palomar registry, Zenodo and Semantic Scholar (blocked). GitHub issue and PR search was rate limited: NOT SEARCHED.
Clary's own paper or repository was not seen.
