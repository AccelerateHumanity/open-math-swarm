# Arxiv.«2611.07082».k4_free_balanced_bipartition

Status: still open as far as we can tell. Below: a conditional special case, and a numerical search that found no counterexample.

## Formal statement
For every real eps > 0 there is N such that for all n >= N and every K4-free graph G on Fin n there is a finset A with
| |A| - |A^c| | <= 1, e(A) <= (425/6498 + eps) n^2 and e(A^c) <= (425/6498 + eps) n^2.
Here `innerEdges G A` = e(A) counts edges with both ends in A. We found no formalization flaw; it matches the description
of Conjecture 2.3 of arXiv:2611.07082 (Buczek, Grzesik, Kuc) in issue 9814 of formal-conjectures.

## Prior work (what we could read)
- Best general bound known to us: 0.0671 n^2 + o(n^2) (the source paper, seen only in search extracts). PR 10961 of
  formal-conjectures adds a bound strictly below 0.0671; that does not settle the target.
- Open Math Agents repository (Lean files read, not run by us): `reductions/arxiv-2611.07082.R1.lean` (bipartite graphs),
  `proofs/arxiv-2611.07082.R1.H1.lean` (triangle-free graphs), `reductions/arxiv-2611.07082.R2.lean` (3-colourable graphs, and,
  using cited estimates, spanning subgraphs of the join of an independent set with a regular triangle-free graph). The last class
  contains the sharp example: an independent set of weight 32/57 joined to a balanced C5 blow-up of weight 25/57.

## Conditional special case: graphs with nearly equal degrees
Input (B): every K4-free graph on n vertices has a balanced bipartition with e(A) + e(A^c) <= n^2/9 + o(n^2).
This is attributed to Balogh, Buczek, Grzesik, Kuc, "Balanced bipartite distance of K4-free graphs", arXiv:2605.05346.
We could not open that paper; we rely on search extracts for its statement.

Claim. Assume (B). For graphs with, for some real c,  sum_v |d(v) - c| <= (128/3249) n^2,
the conclusion of the conjecture holds. In particular it holds if maxdeg - mindeg <= (256/3249) n = (16/57)^2 n.
It is enough that these hypotheses hold up to o(n^2), respectively o(n).

Proof. We may take 0 <= c <= n (replacing c by its nearest point in [0,n] does not increase the sum). Take A from (B).
Since sum_{v in A} d(v) = 2e(A) + e(A,A^c), and likewise for A^c,
  e(A) - e(A^c) = (1/2) ( sum_{A} (d(v)-c) - sum_{A^c} (d(v)-c) + c(|A| - |A^c|) ),
so |e(A) - e(A^c)| <= (1/2) S + n/2 with S = sum_v |d(v) - c|. Hence
  max(e(A), e(A^c)) = ( e(A) + e(A^c) + |e(A) - e(A^c)| )/2 <= n^2/18 + S/4 + o(n^2).
As 1/18 = 361/6498, this is at most (425/6498) n^2 + o(n^2) when S/4 <= (64/6498) n^2, i.e. S <= (128/3249) n^2.
For the second form take c = (maxdeg + mindeg)/2, so S <= n (maxdeg - mindeg)/2. QED

Consistency check: in the sharp example degrees are 25n/57 (weight 32/57) and 42n/57 (weight 25/57), so
min_c S = (25/57)(17/57) n^2 = (425/3249) n^2, outside the range of the claim, as it must be.
Consequence: under (B) a counterexample needs min_c S > (128/3249) n^2; regular K4-free graphs satisfy the stronger bound 1/18.
The argument is short and uses (B) as a black box; we do not claim that it is new. It is not checked in Lean.

## Search for counterexamples (numerical, not a proof)
Scripts: scratch/Arxiv_2611_07082_DenseHalfK4Free/es.cpp and orb.cpp. For a weighted reduced graph with part sizes w and
densities p on a K4-free pattern, the value is min over fractional halves x of max(q(x), q(w-x)), q(x) = sum_{ij} p_ij x_i x_j.
- es.cpp: random maximal K4-free patterns, hill climbing over pattern and weights. The inner minimum is computed by enumerating
  points with at most three fractional coordinates. Runs: 16818 (k=6), 12847 (k=7), 7163 (k=8), 3786 (k=8, variable densities),
  2952 (k=9), 1492 (k=10). Best values approach 0.0654047 from below; none exceeded 425/6498 = 0.06540474.
  The program returns 0.065404740 on the known example.
- orb.cpp: 53167 random patterns invariant under a cyclic group (up to 3 orbits of length 5 to 17 and up to 3 fixed
  points), weights constant on orbits, heuristic inner minimum. Best 0.06540388, again the C5 example.
Limits: hill climbing can miss optima, and three fractional coordinates need not suffice when the degree constraint is active;
both programs can only overestimate the inner minimum of a given weighted graph.

## Uncertain
The general conjecture; the exact wording of (B); arXiv, Zenodo, Palomar and Semantic Scholar could not be opened.
