# Referee report (correctness): LatinTableau.SimpleGraph.LatinTableauConjecture

**Verdict: not refuted.** The partial claim holds under this lens. The conjecture itself stays open. Nothing was checked in Lean.

## Statement
Read: `LatinTableau.lean`, `YoungDiagram.toSimpleGraph`, `CDSColorable`, `indepNumK`. The graph and the condition "cells of colour < k = S_k for all k" match
arXiv:2408.04086. `Fin k -> Set V` allows overlapping or empty sets, which does not change S_k. k = 0 and the empty diagram are harmless.

## Theorem 1, step by step
- Start set F_0 (a classes of a proper D-colouring): deg - b <= deg_F0 <= a. Correct.
- Exchange: more M-edges than F-edges forces an open trail with both end edges in M, hence odd length, hence distinct ends (bipartite). An unpaired
  M-edge at an end gives deg_F + 1 <= deg_M <= a. Degrees never fall, so the lower bounds survive. Correct, so |F| = S_a.
- E\F has degrees <= b and S_D - S_a edges. Equitable colouring of both parts is standard, and a multiset of a integers with spread <= 1
  is determined by its sum. Correct, including a = 0 and a = D. Uses that delta is weakly decreasing (de Werra, quoted as Prop. 1 of the paper).
- Sharpness: the 9-cell board of Figure 2 (picture inspected) has only one independent 5-set; the other four cells contain at most 2
  independent cells, so (5,3,1) is impossible. Correct.

## Proposition 2
Necessity is counting. The three sufficiency steps (balanced colouring by colour, by row, by column) were checked by hand and are correct.

## Own computations (`work/q10/scratch/verify/latin_check.py`, no code reused)
- Coverage: 247/251, 801/923, 2255/3431, 5587/12869, 12363/48619 for n = 5..9. Same as claimed.
- Proof of Theorem 1 run as an algorithm on random bipartite graphs and Young diagrams with sides <= 9, S_k from max-flow: |F| = S_a with the degree
  bounds in all 509,993 (graph, a) cases; class sizes equal delta in all 215,867 cases where the hypothesis holds. The corner formula agreed with max-flow.
- Exhaustive 3-row-length set, blocks <= 7: 58,996 diagrams, 23,285 covered by the theorem, 35,711 solved with CP-SAT, no counterexample. For a random
  3,647 of them the explicit tableau was built through Proposition 2 and checked cell by cell.
- The instance r=[1,4,1,12], w=[12,2,4,1] (HiGHS "infeasible"): explicit tableau built and checked.
- Own random sample, 4-8 distinct row lengths, blocks <= 25: 66,123 diagrams solved, none failed; 6,493 explicit tableaux built.

## Not independently confirmed
- The author's random samples were not re-run. The totals 179,802 and 83,718 match the sums in `r1.txt`, `r2.txt`, which contain no failure. The sampler
  favours small blocks and block sizes of 1, so "blocks <= 30" is an upper bound, not a uniform range.
- That HiGHS returned false infeasibility was not re-run; only the feasibility of the quoted instance was confirmed.
- GitHub pull requests 268283, 305843 and 11680 were not opened (search was rate limited), and 2511.10548, 2610.29291, math/0205288 were not opened.
  Of arXiv:2408.04086, Sections 1 to 3.2 were read, not the Section 4 case analysis. Novelty is outside this lens.

## Minor
All diagrams in the 9x9 box were already covered by the paper's 12x12 check; the write-up says so, the short claim does not.
