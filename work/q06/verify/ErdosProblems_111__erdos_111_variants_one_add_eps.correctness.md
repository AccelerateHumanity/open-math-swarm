# Correctness check: Erdos111.erdos_111.variants.one_add_eps (conditional result)

Verdict: not refuted. The conditional theorem holds as written. It does not prove the target, and the write-up says so.

## Steps checked by hand

- Formal statement: `maxSubgraphEdgeDistToBipartite` is the sup over finite n-vertex subgraphs of the least number of deleted edges;
  `chromaticCardinal` is the least size of a colour type in the same universe. The write-up's h_G and chi agree with these.
- Well-order: order W by first entry, then well-order each fibre. x E_i y gives x_0 < x_1 = y_0, so x comes before y and g|x is defined.
- Down-arcs: properties (a), (b), (c) follow directly from the recursion.
- chi <= aleph_1: countably many down-neighbours, well-founded, no edges inside a fibre. Greedy colouring works.
- chi >= aleph_1: from kappa -> (omega)^{<omega}_2, one colouring of [kappa]^{<omega} (sets of size i+2 coloured by P_i) gives one
  H of type omega homogeneous for all P_i. (h_n) lies in W, so its colour i has [H]^{i+2} inside P_i. With N = i+1, the sets
  {h_a, h_N..h_{N+i}} have size i+2, their witnesses satisfy x_{j+1} = y_j for j <= i, and their i+1 distinct first entries beat the
  at most i forbidden ones. The arc of index i therefore exists and is monochromatic. The indices are right.
- Counting lemma: base k = 0 is N*M. In the step, |E| <= N/D and the weight on E is <= M. An exceptional w gives a phi-monochromatic pair
  (e', e), from which w is recovered, with weight b(e'), the upper-vertex weight. The case k = 1 (all pairs related in L^1) also works.
  Sum: DM + (k-1)DM + (N/D^k)M. With D = N^{1/(k+1)} this is (k+1)N^{1/(k+1)}M.
- Upper bound: indices 0..k-2 cost at most (k-1)n. Index >= k-1 gives t(v')_{j+1} = t(v)_j for j < k. By (b) each v has at most one
  down-neighbour of a given type, so mu(u) bounds the edges for each pair of types. The constants are right.
- Consequences: k+1 = ceil(log n) gives O(n log n); fixed k with 1/(k+1) < eps gives O(n^{1+eps}).
- Citation: Lambie-Hanson, arXiv:1902.08177, proof of Theorem A (section 4, read in full text) does use the restricted-colouring device
  (tau joined to at most one restriction for each colour k), as credited.

## Computation (own code)

`scratch/verify/e111/check.py`
- Lemma: 20000 random weighted instances, k = 0..5, two values of D each (40000 checks), no violation; largest cost/bound ratio 1.0
  (within rounding).
- Final bound: finite graphs on truncated increasing sequences with arcs chosen to satisfy (a)-(c), 12002 checks, no violation.
- This tests only the finite parts. The infinite part was checked by hand.

## Limits

- The target itself (without the large-cardinal hypothesis) stays open here.
- Not checked in Lean.
- Not opened: erdosproblems.com, the Palomar registry, Zenodo, Semantic Scholar. Clary's result was seen only in the docstring.
- GitHub issues and pull requests were not searched, except the local pull-request index. No WebSearch was done. Novelty was not assessed.
