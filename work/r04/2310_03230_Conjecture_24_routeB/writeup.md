# Conjecture 24 of "The squish map and the SL_2 double dimer model" (route B)

**Source.** L. Foster, B. Young, arXiv:2310.03230v2, Conjecture 24 (Section 5.1).

**Statement (as printed).** "If n = 3 or n = 6, then the contribution of L is 0 unless there exists a signed tiling of L
by stones, bones and snakes - in which case, the contribution is (-1)^s I, with s being the number of stones used in
the signed tiling." (a = b = c = ω, a primitive n-th root of unity.)

**Verdict.**
* The sign rule is false. Route A of this project had an accepted Lean disproof first
  (`own_arXiv_2310_03230_Conjecture_24_1d2d02d1`); on this point the present file is a duplicate, found independently.
* What this file adds is a Lean proof of the rest: for every counterclockwise loop L the matrix product is I or -I if a
  signed tiling exists and has trace 0 if none exists (`corrected`), and a signed tiling exists iff the numbers of
  hexagons of the three colours have equal parity (`tilable_iff`). This includes the direction that arXiv:2509.21700
  leaves open. It is the theorem of Section 3 of route A's write-up, with a different proof.

## Conventions

Figure 11 of the paper: directions 60, 120, 180 degrees carry α, β, γ and the opposite directions the inverses; new
factors go on the left. (The brief had the mirror image of this.) Points of the triangular lattice are pairs (a, b) =
a u + b v with u, v the unit vectors at 60 and 120 degrees. Hexagon centres are the points with 3 | a - b, vertices the
others. The colour of a hexagon is its first coordinate mod 3 (for centres a ≡ b mod 3).

## The sign rule fails for every loop that has a signed tiling

For the bone B = {(0,0), (1,1), (2,2)},

    1_B = stone{(0,0),(1,1),(-1,2)} + stone{(1,1),(2,2),(0,3)} - stone{(1,1),(0,3),(-1,2)}.

So B has signed tilings with s = 0 and with s = 3. More generally, adding these three stones and minus the bone to any
signed tiling of any region gives another signed tiling with three more stones. Hence (-1)^s takes both values for every
loop with a signed tiling, and no such loop satisfies the rule (`three_more_stones`, `sign_rule_fails`).

## The true part

Put t = iω. For n = 3 and n = 6 we have ω^4 + ω^2 + 1 = 0, so t^4 = t^2 - 1, 1/t = t - t^3 and
-iω - i/ω = 1/t - t = -t^3. Everything below holds in Z[t]/(t^4 - t^2 + 1).

**1. Tilings.** Two stones sharing two hexagons show that, modulo tiles, a hexagon is unchanged by the translations
(3,0) and (0,3), so only its colour matters: classes c_0, c_1, c_2. A stone gives c_0 + c_1 + c_2 = 0. Snakes give
2c_i + 2c_j = 0 for i ≠ j, hence 2c_k = 0. Bones give nothing new. Define κ(h) in V = (Z/2)^2 to be (1,0), (0,1), (1,1)
for colours 0, 1, 2. Every tile has κ-sum 0, and by induction on the number of hexagons the indicator of a region R is
congruent to a representative of the sum of κ over R. So R has a signed tiling iff that sum is 0, iff N_0 ≡ N_1 ≡ N_2
mod 2.

**2. Gauge.** Let q(0) = I and

    q(1,0) = [[0, -t^2], [1-t^2, 0]],  q(0,1) = [[t^2, -1], [t^2, -t^2]],  q(1,1) = [[1-t^2, t^2-1], [1, t^2-1]].

Then q(z) q(y) = ± q(z+y), and q(z) has trace 0 for z ≠ 0. There are matrices g(v) of determinant 1, depending only on
the vertex v mod 3, and a function c on directed edges with values in V, also depending only on residues mod 3, with

    conn(v,w) g(v) = ± g(w) q(c(v,w)),    c(w,v) = c(v,w).

The 18 cases mod 3 are listed in the Lean definitions `gau` and `cls` (found with `gauge.py`). By induction on the
length, the product M along a walk from u to v satisfies M g(u) = ± g(v) q(sum of c). So a closed walk has M = ± I when
the sum of c is 0, and otherwise M is ± a conjugate of some q(z) with z ≠ 0 and has trace 0.

**3. Stokes.** The sum of c over the six edges of a hexagon h is κ(h). For a directed edge e let
f(e) = (number of times L traverses e) - (1 if the hexagon on the left of e is inside L, else 0). For a counterclockwise
simple loop f(e) = f(reverse of e). So the terms f(e) c(e) cancel in pairs in V, the total is 0, and the sum of c over L
equals the sum of κ over the hexagons inside L.

Steps 1 to 3 together prove the theorem. No induction on the shape of the region is used.

## Checks

* `gauge.py`: exact arithmetic in Z[t]/(t^4 - t^2 + 1); q, g, c and the edge sums κ.
* `verify.py 9`: all simply connected fixed polyhexes with at most 9 hexagons (97951 loops, 23991 of them with N_0 ≡ N_1 ≡ N_2
  mod 2), exact arithmetic: ± I exactly in that case, trace 0 otherwise. No exception. The same run shows that
  the sign is not a function of the multiset {N_0, N_1, N_2}.

## The Lean file (`solution.lean`)

* `Statement`: n = 3 or 6, any primitive ω, any `IsCycle` in the hexagonal graph, R the set of hexagons inside; "contribution 0"
  is trace 0, and the matrix product is (-1)^s • 1 for every signed tiling with s stones.
* "Inside" (`Encloses`) is defined by the boundary property: crossing an edge of the loop from left to right changes the
  indicator of R from 1 to 0, and crossing any other edge does not change it. This also fixes the counterclockwise orientation.
  `encloses_unique` proves that at most one finite R has the property. That every counterclockwise simple loop has such
  an R is the Jordan curve theorem for the lattice; it is standard and is not proved in the file.
* `solution : ¬ Statement` (loop around a bone), `corrected`, `tilable_iff`, `three_more_stones`, `sign_rule_fails`, `encloses_unique`.

## What remains open or uncertain

* A formula for the sign in terms of L, and Conjecture 19 of arXiv:2509.21700 (tiles added one at a time along the boundary;
  its Example 20 already notes that the order matters), are not treated.
* Prior art: arXiv:2509.21700 was read in the text version. Web and GitHub searches found no resolution. Foster's 2024 thesis and
  2026 slides appeared only as search extracts. Zenodo, the Palomar registry and Semantic Scholar could not be opened.

## References

* L. Foster, B. Young, The squish map and the SL_2 double dimer model, arXiv:2310.03230.
* L. Foster, Stones, Bones, and Snakes: Tilability of the hexagonal grid via the double dimer model, arXiv:2509.21700.
