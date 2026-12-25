# Conjecture 1.3 (2) of LaClair's "Invariants of Binomial Edge Ideals via Linear Programs" is false

**Source.** A. LaClair, arXiv:2304.13299v2, Conjecture 1.3 (2); journal version J. Algebraic Combin. (2025), doi 10.1007/s10801-025-01439-x.

**Statement.** For a finite simple graph G = (V,E), PP_{G,Q} is the maximum of sum_e x_e over rational x_e >= 0 with

- sum of x_e over the edges of G[U] at most |U|-1, for every U in V with |U| >= 2;
- sum of x_e over the edges at v at most 2, for every vertex v.

Conjecture 1.3 (2): PP_{G,Q} lies in Z[1/2] for every graph G.

**Verdict.** False. There is a connected graph with 9 vertices and 11 edges with PP_{G,Q} = 23/3.

## The counterexample

G has vertices 0,...,8 and graph6 code ``H?`DBRQ``. Its edges and an optimal solution x are

| edge | 04 | 06 | 08 | 15 | 17 | 18 | 26 | 27 | 38 | 47 | 68 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| x | 1 | 2/3 | 1/3 | 1 | 2/3 | 1/3 | 1 | 1 | 1 | 1/3 | 1/3 |

**Lower bound.** The sum is 23/3. The vertex sums at 0,...,8 are 2, 2, 2, 1, 4/3, 1, 2, 2, 2, all at most 2.
The 502 subset constraints are checked exactly by `verify.py`, and by the Lean kernel in `solution.lean`.

**Upper bound.** For any feasible x, add up

- 1/3 of the constraints for U = {0,4}, {2,6}, {3,8} (right side 1 each) and {0,2,4,6,7} (right side 4);
- 2/3 of the constraint for U = {1,5} (right side 1);
- 1/3 of the degree constraints at 0, 1, 6 and 2/3 of those at 7, 8 (right side 2 each).

On the left every edge gets coefficient exactly 1:

- 04: 1/3 + 1/3 + 1/3 (U={0,4}, the 5-set, vertex 0)
- 06: 1/3 + 1/3 + 1/3 (the 5-set, vertices 0 and 6)
- 08: 1/3 + 2/3; 17: 1/3 + 2/3; 18: 1/3 + 2/3; 68: 1/3 + 2/3 (vertices)
- 15: 2/3 + 1/3 (U={1,5}, vertex 1)
- 26: 1/3 + 1/3 + 1/3 (U={2,6}, the 5-set, vertex 6)
- 27: 1/3 + 2/3; 47: 1/3 + 2/3 (the 5-set, vertex 7)
- 38: 1/3 + 2/3 (U={3,8}, vertex 8)

The right side is 1/3+1/3+1/3 + 4/3 + 2/3 + 2(1/3+1/3+1/3+2/3+2/3) = 3 + 14/3 = 23/3.
So sum_e x_e <= 23/3, and PP_{G,Q} = 23/3.

**Not dyadic.** If 23/3 = k/2^n then 3 divides 23 * 2^n, which is impossible. QED

## Lean

`solution.lean` states the linear program for an arbitrary finite simple graph and proves the negation of the conjecture.
It was accepted by the checker with id `own_arXiv_2304_13299_Conjecture_1_3_2_1d636499` (mode disproof; axioms propext, Classical.choice, Quot.sound).

## Survey of small graphs (numerical, not part of the proof)

`small_graphs.py` (nauty geng and the HiGHS solver in floating point, values then recognised as fractions) finds that all
connected graphs on 2 to 8 vertices have PP_{G,Q} in Z or (1/2)Z: half-integers occur for 1, 4 and 48 graphs on 6, 7 and 8
vertices. This suggests that 9 vertices is the smallest possible for a connected counterexample.

## What this does not settle

- Part (1) of the conjecture, lct(J_G) = PP_{G,Q}, is not addressed. Corollary 3.14 of the paper gives lct(J_G) <= 23/3 for
  this graph, and part (1) would force equality. A public submission (lefttosolve2/open-math-agents, PR 205792) proves
  in Lean an equality of two linear-programming values, and argues informally in a comment, via jet schemes, that one of them
  is the log canonical threshold. We did not check that argument. That file does not mention part (2).
- The journal version could not be opened, so we do not know whether the conjecture was reworded there. The statement
  refuted is the one in arXiv v2.
- No earlier counterexample was found by web search or in the trackers and repositories we could query. Zenodo, Semantic
  Scholar and the Palomar registry were unreachable, and part of the GitHub search was rate-limited.

## References

- A. LaClair, Invariants of Binomial Edge Ideals via Linear Programs, arXiv:2304.13299.
- C. Blanco, S. Encinas, A procedure for computing the log canonical threshold of a binomial ideal, arXiv:1405.3942 (cited, not read).
