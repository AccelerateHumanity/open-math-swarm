# Arxiv/2612.11566/LineAllEvenSets.lean

Status: both targets remain open. This note records prior art and search evidence. It contains no proof.

## Formal statements
- `Arxiv.«2612.11566».no_all_even_set_in_R3`: every finite nonempty S in EuclideanSpace R (Fin 3) has u != 0 with an odd number of distinct values <p,u>, p in S.
- `Arxiv.«2612.11566».smallest_non_planar_line_all_even`: `IsLeast {n | exists S, IsLineAllEven S, affineSpan S = top, ncard S = n} answer`.

Both match the source as far as search extracts show. The `ncard` counts are images of finite sets, u = 0 is excluded and S is nonempty, so there is no junk value. No formalization flaw found.

## Prior art (GitHub text read; the two arXiv papers seen only as search extracts)
- Neither target is settled in any source we could reach.
- Minimum: 12 <= min <= 40. The upper bound 40 is from arXiv:2612.11566. Exclusion of n = 10 is claimed independently by J. Bronder (github.com/Aargau/line-all-even-r3, 9 Dec 2026, conditional on Theorem 8.1 of arXiv:2610.38864) and in Lean by the-omega-institute/trureturing PR 42236. We did not check or run either.
- All-even: open-math-agents PR 309058 reports by SAT that {0..2}^3 and {0..3}^3 have no all-even subset; PR 347056 is a statement only.

## Searches here (scripts lae.py, t1.py to t5.py)
Method: SAT with native XOR constraints. For each secant direction, sum over occupied lines of (points - 1) must be even, and |S| must be even. Planar solutions are blocked one plane at a time. Coordinates are reduced modulo a 50-bit prime; sqrt5, roots of unity and "generic" scales are represented there. An accidental coincidence modulo the prime is very unlikely but not excluded, and solver UNSAT answers have no proof certificate. So everything below is evidence, not proof.

Control: with S8 = {(+-1,+-1), four axis points over Q(sqrt5)} and with a 10-point integer planar set, the lift {(k p, k)} with k in {-t^2,-1,1,t,t^2}, t generic, is line-all-even (40 and 50 points). Moving one point of the 50-point set breaks it. The solver recovers both sets.

No spanning line-all-even subset of any size (hence no all-even subset) was found in, i.e. the solver returned UNSAT for:
- {0,1,2}^3 and {0,1,2,3}^3 (no symmetry assumed);
- {-2..2}^3 with symmetry inversion, C3, C3 x inversion, two reflections, T, or Th; {-3..3}^3 with the same groups except C3 alone (timeout);
- prisms of concentric regular 5- and 10-gon rings (radii 1, phi, phi^2, 1/phi, plus axis) on 3 to 6 heights, with 5-fold symmetry (also with reflections or inversion);
- hexagonal-lattice prisms on 3, 4 or 5 layers with C3, C3v, C6 or C6v symmetry (5 layers with C3 alone: timeout);
- some cones over pentagonal and hexagonal pools with 5- or 3-fold symmetry; see t3.log for exact cases and timeouts.

With at most 38 points, UNSAT for all subsets of S8 x K and A10 x K (cone lifts), K = {+-1,+-t,+-t^2,+-t^3}, t generic. Both contain the known 5|A|-point lifts.

Timeouts (nothing learned): {-3..3}^3 with C3; most unsymmetrized cones over the 5x5 grid; several larger scale sets in t4.log.

Three-layer family: 50064 parameter choices with at most 38 points, built from identities aa* + cc* = 1 over F2[Z^2] (layers g a^2, ac, g* c*^2; heuristic, since triple collisions are ignored); none was line-all-even.

## What remains open
Both targets, including every size from 12 to 38. Unsymmetrized sets beyond the pools above are not covered.
