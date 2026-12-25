# Referee report: arXiv:2511.08665, Question 4.3.6

**Verdict: not refuted.** YES for n = 8, 9, 10, 11 holds when the H_λ may have any number of vertices.

## Statement
- Read in the PDF, pp. 31-33. The question says "n-vertex graphs G and {H_λ | λ ⊢ n}", which is ambiguous.
- Examples 4.3.2-4.3.5 (which the question extends: "whether the same is true for n = 8") use H's with fewer than n
  vertices, starting with a single looped vertex. Proposition 4.3.1 also puts no size condition on H. So the claim's reading
  is the one that fits the paper. The literal reading (all |V(H)| = n) has a different answer for n = 10, 11, so any
  announcement must state the reading.

## Recomputed with new code (`referee/ref_check.py`)
Method: rooted-tree transfer DP for forest components, vertex-by-vertex assignment otherwise; true coefficients d·c;
rank and determinant with exact fractions. The coefficient formula was compared with the definition (sum over all maps
and all labellings) on every H of the paper's n = 4 and n = 5 examples.

| case | rank over Q |
|---|---|
| paper, n = 4 / n = 5 | 5 of 5 / 7 of 7 (padded to n vertices: 3 / 5) |
| n = 8, 9, all H on n vertices | 22 of 22, 30 of 30 |
| n = 8, 9, 10, 11, H on 1..n vertices | 22, 30, 42, 56: all full |

In the last row the number of H's with k vertices equals the number of partitions of length k, and the matrix is block triangular.
The length-2 columns have rank 5 for n = 10, 11, the largest value that Proposition 4.3.1's argument allows.

## Strict reading, checked by hand
- Isolated unlooped vertex: X_G^H = p_1 X_{G-v}^H when |V(H)| >= n; p(n-1) < p(n), so no spanning.
- Otherwise a surjection onto a 2-vertex graph rules out an unlooped isolated image vertex. Four types remain, against
  floor(n/2) >= 5 partitions of length 2 for n >= 10. Correct.
- Wording: "every vertex has a neighbour" must count a looped vertex as its own neighbour, since G may have loops here.

## Prior art
- the-omega-institute/trureturing: I read the problem file, the literature note, the final Lean theorem and the definition
  `HasSpanningFamily` (targets on `Fin n`), but did not compile it. It proves the strict reading: yes for 8, 9; no for n >= 10.
  Hence **yes for n = 8, 9 is already known**, and only n = 10, 11 with smaller H can be new. No conflict.
- Nothing else found by web search (extracts only) or `cloud/prior.py`. Some GitHub queries hit the rate limit. Zenodo,
  Semantic Scholar and the Palomar registry could not be reached. Novelty for n = 10, 11 is therefore not certain.

## Remarks (not flaws in the result)
- `draft.lean` still contains `sorry`; there is no formal proof.
- I did not rerun the authors' `verify.cpp` or `exact_check.py`; my computation is separate.
