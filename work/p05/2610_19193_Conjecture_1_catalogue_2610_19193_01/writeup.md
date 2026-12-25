# Conjecture 1 of O'Kuhn and Slaughter (Mondrian art problem, seven rectangles)

**Source.** C. O'Kuhn, F. Slaughter, *A Bounded-Defect Construction for the Mondrian Art Problem*, arXiv:2610.19193v1, Conjecture 1.

**Statement.** Let M_7(n) be the minimum of (largest area - smallest area) over all partitions of the n x n square into exactly seven pairwise noncongruent (rotation included) axis-parallel rectangles with positive integer sides. Then liminf M_7(n) = 280 as n tends to infinity.

The paper prints "For partitions with seven pairwise noncongruent integer-sided rectangles, ... liminf M(n) = 280". We read M(n) as restricted to seven rectangles, as the sentence says. The result says nothing about partitions with other numbers of rectangles.

**Verdict.** True. Proved below, and proved in Lean 4 / Mathlib (`solution.lean`, checker id `own_arXiv_2610_19193_Conjecture_1_1ae7263e`, axioms `propext`, `Classical.choice`, `Quot.sound` only). In fact M_7(n) >= 280 for every n >= 10^6, and there is equality for infinitely many n. The threshold 10^6 is not optimised.

The upper bound (defect 280 for infinitely many n) is Theorem 1 of the paper; the lower bound over all layouts is new here, as far as we could find.

## Proof of the lower bound

Let n >= 10^6 and suppose a partition into seven noncongruent rectangles has defect at most 279. The areas sum to n^2, so every area is within 279 of n^2/7. All sides are at most n, so all sides are at least 1000. Only the sides are assumed to be integers; the positions may be real.

### Step 1: classification of the layouts

Claim: every partition of a square into seven rectangles contains one of the following.

- (F) Two rectangles that share a full common side.
- (P) A pinwheel: four rectangles [x0,x2]x[y0,y1], [x2,x3]x[y0,y2], [x1,x3]x[y2,y3], [x0,x1]x[y1,y3], or the mirror image.
- (S) Up to a symmetry of the square, the layout [0,p]x[0,y2], [p,n]x[0,y4], [0,q]x[y5,n], [q,n]x[y4,n], [m,p]x[y2,y4], [m,q]x[y4,y5] (and [0,m]x[y2,y5]).
- (B) Up to a symmetry of the square, the layout of the paper: R1=[a,n]x[0,d], R2=[0,a]x[0,f], R3=[0,c]x[f,n], R4=[c,n]x[e,n], R5=[b,n]x[d,e], R6=[a,b]x[d,f], R7=[b,c]x[e,f].

This is a finite search. Fill the square from below and keep the skyline (the list of maximal intervals with the height reached). If an interval is lower than both neighbours (the borders count as higher), the rectangle containing its lower left corner has that corner as its own lower left corner, and it does not extend beyond the interval. So its right side is either the end of the interval or a new abscissa inside it. When an interval has been filled, its height is compared with the neighbouring heights (less, equal, greater), unless the order is already known. Only these comparisons are branched on, and the coordinates are symbols, so the search does not depend on n. It stops when (F) holds. It visits about 1400 states (`sky.py`), and every surviving complete layout contains (P), (S) or (B). In Lean the search is the function `run`, evaluated by the kernel in `run_ok`; its soundness for arbitrary real tilings is `sound`.

Independent check: `types7.py` enumerates the segment types of dissections into N rectangles and finds 1, 2, 6, 22, 92, 422, 2074 classes for N = 1..7 (the known numbers of weak classes). For N = 7, 32 classes avoid (F).

### Step 2: (F), (P) and (S) are impossible

(F) If two rectangles share a full side of length w >= 1000, their other sides differ by at least 1 (they are not congruent), so the areas differ by at least 1000.

(P) Let A, B, C, D be the bottom, right, top and left arms. Put s = w_A - w_C = w_D - w_B and t = h_A - h_C = h_B - h_D. Then

- A - C = s h_C + t w_A,
- D - B = s h_D - t w_B.

Here (s,t) is not (0,0), as A and C are not congruent. If s and t have the same weak sign, |A - C| >= 1000; otherwise |D - B| >= 1000.

(S) Let 1, 2, 3, 4 be the bottom left, bottom right, top left and top right rectangles, and 5, 6 the lower and upper middle ones. Put s = w1-w3 = w4-w2 = w5-w6, u = h1-h3 and t = h5-h6. As h2 = h1+h5 and h4 = h3+h6, h2-h4 = u+t. Then

- area1 - area3 = s h3 + u w1,
- area5 - area6 = s h6 + t w5,
- area2 - area4 = -s h4 + (u+t) w2.

If s > 0, the first two lines force u < 0 and t < 0, and the third is then at most -1000. The case s < 0 is the same with signs changed. If s = 0, the first line gives u = 0, so rectangles 1 and 3 are congruent. Every case is a contradiction.

### Step 3: the layout (B)

Write r = sqrt(19). The exact equal-area solution with side n is

a = (7-r)n/15, b = 2n/5, c = (7+r)n/15, d = (8-r)n/21, e = (13-r)n/21, f = (7+r)n/14.

Let W_i, H_i be its sides, so W_i H_i = M := n^2/7, and let u_i, v_i be the differences between the actual and the exact sides.

**Identity.** Sum u_i v_i = 0. Indeed Sum w_i(x) h_i(y) = n^2 holds identically when the abscissas x and the ordinates y are varied independently. Apply this to the difference, whose border coordinates are all 0.

**One-sided bound.** u_i v_i M <= 279^2. We have u_i H_i + v_i W_i + u_i v_i = eps_i with |eps_i| <= 279, and (u_i H_i)(v_i W_i) = u_i v_i M. If u_i, v_i > 0, all terms are positive, so u_i H_i and v_i W_i are at most 279. If both are negative, then |u_i| < W_i and |v_i| < H_i give u_i v_i < |u_i| H_i and u_i v_i < |v_i| W_i, while |u_i| H_i + |v_i| W_i <= 279 + u_i v_i; so again both are at most 279.

**Two-sided bound.** As the sum is zero, u_i v_i M >= -6*279^2. Hence |u_i H_i + v_i W_i| <= 280 and (u_i H_i - v_i W_i)^2 <= 280^2 + 24*279^2 < 1400^2, so |u_i H_i| and |v_i W_i| are at most 1000. The sides of the exact solution that are used are at least n/7, so the deviations of a, c, d, f, b and e-d are less than 1/100.

**Integrality.** The following integers have absolute value less than 1, so they vanish:

5b - 2n, 21(e-d) - 5n, 21d - 15a - n, 14f + 15a - 14n.

Put q = 3b - 5(e-d) and t = 105q - f - a, which are integers. Then n = 105q, a = 14t, b = 42q, d = 10t+5q, f = 105q-15t. (This is the parametrisation of the paper with p = 7q-2t.) Therefore

area(R6) - area(R2) = 280 (15q^2 - 14qt + 2t^2).

The left side has absolute value at most 279, so 15q^2 - 14qt + 2t^2 = 0, that is (2t-7q)^2 = 19q^2 with q > 0. This contradicts the irrationality of sqrt(19). QED

## Upper bound

This is the construction of the paper with p = q+2v and 7q-p = 2u, so u+v = 3q. The condition p^2 - 19q^2 = -2 becomes 9q^2 = 2v^2+2qv+1. It has the solution (q,v) = (3,5) and is preserved by (q,v) -> (209q+78v, 351q+131v). The areas lie in [1575q^2-175, 1575q^2+105], so the defect is at most 280 for the infinitely many n = 105q. The Lean file checks the tiling, the noncongruence and the defect.

## Lean

`Rect` has a real corner and natural number sides. `IsMondrian n R` says that the sides are positive, the closed rectangles have union [0,n]^2, the interiors are pairwise disjoint, and the rectangles are pairwise noncongruent. `minDefect k n` is the infimum of the defect in the extended natural numbers (top if there is no partition, which does not affect a finite liminf). `Statement` is `liminf (fun n => minDefect 7 n) atTop = 280`.

## Prior art and what was not checked

- GitHub searches found no treatment of this statement. Issue 22797 of the-omega-institute/trureturing is, by its title, about Conjecture 2 (rectangular canvases). A search for the arXiv number itself in GitHub issues was refused by a rate limit.
- An issue title in jaredec/todayinai (no. 248, 17 December 2026) reports a perfect partition of a square into 42 rectangles. We saw the title only and did not check it. It would concern partitions without a bound on the number of rectangles, not this statement.
- Web searches gave no resolution. arXiv listings, Zenodo, Semantic Scholar and the Palomar registry could not be opened.

## References

1. C. O'Kuhn, F. Slaughter, arXiv:2610.19193 (2026).
2. C. Dalfo, M. Fiol, N. Lopez, A. Martinez-Perez, *Decompositions of a rectangle into non-congruent rectangles of equal area*, Discrete Math. 344 (2021) 112389, arXiv:2007.09643 (cited through [1]).
3. B. Descartes, *Division of a square into rectangles*, Eureka 34 (1971) 31-35 (cited through [1]).
