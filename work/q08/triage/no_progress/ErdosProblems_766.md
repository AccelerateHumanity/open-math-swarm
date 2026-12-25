# Erdős 766: the two estimate questions

Targets: `Erdos766.erdos_766.parts.i`, `Erdos766.erdos_766.variants.minExtremalNumber_estimate`.

Formal statement (both): for all naturals k < l <= floor(k^2/4), n -> F(n;k,l) is Theta(answer k l) as n -> infinity, with
F = `forcingNumber` (f_1 of Erdős 1964) in parts.i and F = (`minExtremalNumber`).toNat in the variant. `answer` is a free
placeholder, so a solution needs an explicit formula; `answer := F` would be a restatement. No edge-case flaw was found
(the range is empty for k <= 4; the minimum is over a nonempty set in the range, so `toNat` is harmless).
Neither target is settled here. No Lean was written.

## Prior claims read

Two pull requests to lefttosolve2/open-math-agents contain Lean files for these exact targets. I read the headers,
definitions and final theorems, not every lemma, and did not compile them.
- PR 264558 (open in our search), commit 1d6b4f899bdae518cc9105c9aeb073d429e2159c (variant). `answer k l n` is the number of j < C(n,2) for which an
  inclusion-exclusion table over sets of pairs of [n] has nonzero last entry. Its lemma `score_ne` says that this entry is nonzero iff
  there is a graph with j+1 edges avoiding the pattern. So, up to an O(kn) error, the answer counts the edge numbers
  attained by pattern-free graphs: the definition of the extremal number, evaluated by exhaustive counting.
- PR 263900 (state not checked), commit bb7f4b541faf6ce195ea071dba9ca9fb7529f64e (parts.i). Same method: the largest row width d for which an
  m x m array (m = floor(n/2)) with d entries per row avoids the dense rectangles, times m; correct up to a factor 36.

Both headers say that finding simple growth exponents remains open. In my judgement they re-encode the extremal quantity
and do not answer the question. (The regular-array reduction and the constant 36 may be of independent interest.)

## The variant contains the K_{t,t} problem

Claim. Let k >= 5, a = floor(k/2), b = k - a, l = ab = floor(k^2/4). For all large n,
minExtremalNumber n k l = ex(n; K_{a,b}). In particular minExtremalNumber n 8 16 = ex(n; K_{4,4}).

Proof. Let G have k vertices and l edges.
1. If G is bipartite with parts of sizes p+q = k, then l <= pq <= floor(k^2/4) = l, so pq = l, {p,q} = {a,b}, and G = K_{a,b}.
2. If G is not bipartite, the balanced complete bipartite graph on n vertices does not contain G, so ex(n;G) >= floor(n^2/4).
3. K_{a,b} has k vertices and l edges, and ex(n;K_{a,b}) = o(n^2) by Kővári-Sós-Turán, so it is below floor(n^2/4) for large n.
Hence the minimum is attained at K_{a,b}. QED

So an explicit answer to the variant includes the order of magnitude of ex(n; K_{t,t}) for every t >= 3 (k = 2t, l = t^2).
For t = 4 the bounds usually quoted are c n^{5/3} and C n^{7/4}. The web search extracts I saw list even
ex(n;K_{4,4})/n^{5/3} -> infinity as open; I found no later resolution.

This argument does not transfer to parts.i, where the forbidden family contains all k-vertex graphs with l edges.

## First case of parts.i (elementary)

(k,l) = (5,6) is the first nonempty case, and f_1(n;5,6) = Theta(n^{3/2}).
Upper bound: K_{2,3} has 5 vertices and 6 edges, so f_1 <= ex(n;K_{2,3}) + 1 = O(n^{3/2}).
Lower bound: a 5-vertex graph of girth >= 5 is a forest (<= 4 edges) or contains a C_5 on all vertices, and any chord would make
a shorter cycle, so it has <= 5 edges. Hence a graph of girth >= 5 with c n^{3/2} edges (a projective plane incidence graph plus isolated
vertices), and each of its subgraphs, contains no 5-vertex 6-edge graph; so f_1 exceeds its number of edges. QED

General bounds for f_1: O(n^{2-1/a}) from K_{a,b} as above, and Omega(n^{2-(k-2)/(l-1)}) by random deletion. They do not
match in general; for (8,16) the exponents are 7/4 and 8/5.

## Sources not opened

erdosproblems.com, the 1964 paper, the Palomar registry and Zenodo (blocked here); several GitHub searches were rate-limited.
Checks were by hand only.
