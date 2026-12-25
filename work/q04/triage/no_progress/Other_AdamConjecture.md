# Ádám's conjecture for tournaments: `AdamConjecture.adam_conjecture.variants.tournament`

**Status: not resolved.** Below: prior art, and one explicit example showing that a natural proof strategy fails.

## Formal statement
For every finite type `V : Type` and digraph `G` on `V` with `G.IsTournament` and `0 < numDirectedCycles G`, there are
`u v` with `G.Adj u v` and `numDirectedCycles (reverseArc G u v) < numDirectedCycles G`.
The formalization is faithful (loopless, one arc per pair; cycles counted as cyclic permutations following arcs). No flaw found.

Write N(x,y) for the number of simple directed paths from x to y. Reversing u→v destroys N(v,u) cycles and creates
N(u,v) − 1. So the arc u→v is *good* (its reversal decreases the count) iff N(v,u) ≥ N(u,v).

## Prior art found
* Reid (1984), as cited by Salas (thesis, CSU San Bernardino, 2016): true for arc-connectivity 2. Not read by us; known through citations.
* The public repository lefttosolve2/open-math-agents (cloned December 2026, read but not compiled here) contains `sorry`-free Lean files that state:
  - `reductions/opg-adams-conjecture.R3.lean`: true for arc-connectivity 0, 1, 2;
  - `proofs/opg-adams-conjecture.R3.H1.lean`: true for arc-connectivity exactly 3 (Reid's conjecture);
  - `reductions/opg-adams-conjecture.R3.H2.R2.lean`: true for arc-connectivity ≥ 4 if deleting some vertex destroys strong connectivity.
  In the files on its main branch the remaining case (arc-connectivity ≥ 4) is only reduced to further hypotheses, not proved.
* Any proof for a vertex of out-degree at most 3 is therefore already covered there.

## Experiment: the minimum-out-degree rule
Let u have minimum out-degree, O its out-neighbours, I its in-neighbours. Some arc u→w is good if
  (*) Σ_{w∈O} N(u,w) ≤ Σ_{w∈O} N(w,u).
In T−u this says: the number of paths starting and ending in O (one-vertex paths included) is at most the number of paths from O to I.
* (*) holds at every minimum-out-degree vertex of every strong labelled tournament on 4 to 7 vertices (exhaustive), and of
  random samples of strong tournaments with 8, 9, 10 vertices (881299, 186135, 28786 of them). Program `rules.cpp`.
* Simulated annealing (`drule.cpp`, n ≤ 13, out-degree 3, 4, 5) did not break it.
* The rule "every arc u→v with d+(v) ≥ d+(u) is good" fails already on 7 vertices.

## (*) and the rule itself are false in general: an explicit 20-vertex tournament
Vertices u, o_0..o_6, i_1..i_12. Arcs:
u→o_a for all a; o_a→o_{a+1}, o_{a+2}, o_{a+4} (indices mod 7); i_r→i_s for r<s; i_r→u for all r;
o_a→i_r for r ≤ 4; i_r→o_a for r ≥ 5.
Out-degrees: u: 7; each o_a: 7; i_1..i_4: 12, 11, 10, 9; i_5..i_12: 15, ..., 8. So u has minimum out-degree 7. For every a,

  N(u,o_a) = 34881399085 > 34708239864 = N(o_a,u),

so reversing ANY arc leaving u strictly increases the number of directed cycles (by 173159220).
This is not a counterexample to the conjecture: 73 of its 190 arcs are good, among them all o_a→i_r (r ≤ 4) and all o_a→o_b.

**Two independent checks.** (1) `full.cpp`: subset dynamic program computing all N(x,y) on the 20 vertices.
(2) `family.py`: closed formula. With k entries (here 4) and m vertices i_r, let R_j be the number of ordered sequences of j disjoint
nonempty directed paths in the tournament on O, and H(q,j,h) = Σ_i (−1)^i C(h,i) (j+1−i)^q the number of maps from a q-set to
{0,...,j} hitting h prescribed values. A path splits into runs in O and increasing chains in I; each chain starts at an entry
i_1..i_k, and a chain followed by a run must contain a non-entry. Hence
  Σ N(u,o) = Σ_{j≥0} R_{j+1} H(k,j,j) H(m−k,j,j),   Σ N(o,u) = Σ_{j≥1} R_j H(k,j,j) H(m−k,j,j−1).
The formula agrees with brute-force path enumeration in 7 smaller cases, and for m = 12 gives 244169793595 = 7·34881399085 and
242957679048 = 7·34708239864, matching (1). In this family (O = QR_7, k = 4, m ≥ 11) the first failure is m = 12, and the ratio
tends to R_5/R_4 = 35280/34608 = 1.019... > 1. The same construction with regular O on 3 or 5 vertices has limits 0.5 and 0.8.

**Meaning.** An argument that picks an arc at an arbitrary minimum-out-degree vertex, as works for small out-degree, cannot prove the
conjecture in general. The example does not exclude rules using other vertices (here the o_a also have out-degree 7, and arcs leaving them are good).

## Search for counterexamples
Annealing over tournaments on 7 to 10 vertices, minimising the number and size of good arcs, never went below 6 good arcs. No counterexample found.
An unchecked earlier agent report gives an exhaustive check up to 8 vertices.

## Not checked
GitHub issues and pull requests (rate-limited), Zenodo and the Palomar registry (blocked), the full text of Reid, Salas and Thomassen.
The Lean files listed above were not compiled by us.

Scripts: `work/q04/scratch/Other_AdamConjecture/` (`a.h`, `rules.cpp`, `ls.cpp`, `drule.cpp`, `family.py`, `full.cpp`).
