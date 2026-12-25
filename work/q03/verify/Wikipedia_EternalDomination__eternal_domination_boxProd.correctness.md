# Correctness review: EternalDomination.eternal_domination_boxProd (partial claim A-D)

Verdict: not refuted. The claim is a partial result; the question itself stays unsettled.

## Proofs, checked line by line
- Formal statement: one guard moves, configurations are finsets, infimum over a nonempty set ({univ}); empty graph gives 0. No edge case found.
- Monotonicity and additivity: correct (the maximum-trace argument also handles attacks inside S answered from outside S).
- A: correct. I x V(H) induces a(G) disjoint copies of H.
- B: correct. Both inequalities, (sum over T_j of c_x) + |U_j| >= t(H) and r_h <= m_h (exchange in an optimal cover), hold.
- C: correct, including p < q (second coordinates 0..p, p <= q-1) and p = q. Uses the bound g <= a(a+1)/2.
- D, reduction: correct, including K_1 components and the two graphs with g < t (they have 10 vertices, so G0 = G).
- 14 -> 15 step: correct. A guard on an independent set I cannot answer an attack on I.

## Recomputed with my own code (work/q03/scratch/verify/ed/)
- `enum.cpp` (clique covers counted by inclusion-exclusion, g by worklist deletion), on all connected graphs from nauty-geng (11,716,571 on 10 vertices): 1, 0, 8, 7, 353, 5159 critical graphs on 5..10 vertices. The list with (n, t, a, g) is identical to the claimed one; g < t only for `IEhbtj{ro`, `IEhbtn{ro` (a = g = 3, t = 4).
- `pairs.cpp` (row re-optimisation with an exact independent-set table, every set verified): 15,282,156 pairs, target t(G)t(H). Only the four stated pairs with C5 fail.
- `exact.py` (exact transfer computation): a(C5 box H) = 14 exactly for the four graphs. Own attacker search from an independent 14-set: attacker wins within 3, 2, 2, 3 attacks.

## Remark, not a flaw in the result
The claimant's `prod.cpp` sets `x.t=g`, so it tested the target g(G)g(H), not t(G)t(H) as the write-up says (its header comment also says theta*theta). The two differ only for pairs containing one of the two exceptional graphs. g*g suffices for D, and my run confirms the stated t*t version for all those pairs too.

## Limits
Both enumerations rely on nauty-geng. Problem 10.7 was read in the text of arXiv:1407.5228. The AKCE 2020 paper was seen only as search extracts. Zenodo and the Palomar registry could not be opened. This review did not search for an earlier resolution of the question. Nothing was checked in Lean.
