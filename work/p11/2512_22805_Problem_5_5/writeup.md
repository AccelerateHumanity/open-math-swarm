# Every graph is proper conflict-free (2·degree+1)-choosable

**Source.** Y. Wang, X. Zhang, *Proper conflict-free choosability of planar graphs*, arXiv:2512.22805v1, Problem 5.5:
"Is every graph proper conflict-free (2·degree+1)-choosable?"

**Verdict.** Yes. The proof is the known greedy argument of Cranston and Liu, applied with degree-dependent lists.
This is a short observation, not a new method.

## Statement

Graphs are finite and simple. Let L assign to each vertex v a set of at least 2d(v)+1 colours. Then there is a proper
colouring φ with φ(v) ∈ L(v) for all v such that, for every non-isolated v, some colour appears exactly once on the
open neighbourhood N(v). (The paper's Section 5 definition has |L(v)| equal to 2d(v)+1; larger lists follow by taking subsets.)

## Proof

Order the vertices v_1, ..., v_n arbitrarily. For each non-isolated u let f(u) be the neighbour of u that comes first
in the order. Colour the vertices in order. When colouring v, choose a colour in L(v) different from

1. φ(u), for each neighbour u of v that is already coloured;
2. φ(f(u)), for each neighbour u of v such that f(u) is already coloured.

Each neighbour u of v contributes at most one colour to (1) and at most one to (2), so at most 2d(v) colours are
forbidden and L(v) contains an allowed one.

By (1) the colouring is proper. Let u be non-isolated and let w ≠ f(u) be another neighbour of u. Then w is coloured
after f(u), and u is a neighbour of w, so by (2) φ(w) ≠ φ(f(u)). Hence the colour φ(f(u)) appears exactly once on
N(u). ∎

## Relation to earlier work

- Cranston and Liu (arXiv:2211.02818, Proposition 3) use this greedy colouring to get d + Δ(H) + 1 colours for a
  d-degenerate graph G and a hypergraph H, hence 2Δ+1 colours for proper conflict-free colouring. They modify an
  observation of Pach and Tardos.
- Kashima, Škrekovski and Xu (arXiv:2509.12560, Proposition 2) use it with lists: d-degenerate graphs are
  (degree+d+1)-choosable. In their proof, v_i has at most d colours forbidden by earlier neighbours and at most d(v_i)
  by first neighbours. Bounding the first number by d(v_i) instead of d gives the statement above at once, for any order.

We did not find the (2·degree+1) statement recorded as proved anywhere. Given how close it is to these proofs, it may
well be known to experts.

## Checks

- `solution.lean`: statement and proof in Lean 4 with Mathlib, accepted by the project's checker
  (id `own_arXiv_2512_22805_Problem_5_5_2ad1fa30`; axioms propext, Classical.choice, Quot.sound). Colours are natural numbers and
  lists are finite sets; an infinite list can be replaced by a finite subset. The induction there keeps, for each vertex
  with a coloured neighbour, one neighbour of uniquely occurring colour, which is f(u) above.
- `check.py`: runs the greedy colouring on 20000 random graphs with at most 14 vertices, random orders and random lists
  of size 2d(v)+1, and tests the result directly. No failure.

## What remains uncertain

Only novelty. Searched: the web; the text (by pattern, not read in full) of arXiv 2211.02818, 2508.20521, 2509.06280, 2509.12560, 2601.15611,
2608.29375, 2609.11249, 2610.41668; and the files on proper conflict-free colouring in the repository
1337isnot1337/solved-conjectures, whose list theorem concerns lists of size hΔ+1 for large Δ, not degree-dependent lists.
Not searched: Zenodo, the Palomar registry and Semantic Scholar (unreachable). GitHub issue search was partly rate limited,
and the text of issue 887 of that repository, which cites 2512.22805 and whose title concerns the Δ+1 conjecture, could not be opened.

The paper's Problem 5.6 and Conjectures 1.2 and 1.3 are not addressed.
