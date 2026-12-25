# Conjecture 2.2 of arXiv:2303.03291 is true

**Source.** G. Dobrovolska, *Combinatorial wall-crossing for the sign representation of prime size*,
arXiv:2303.03291v1 (2023), Conjecture 2.2.

**Verdict.** Proved. The statement and the proof below are formalized in Lean 4 / Mathlib (`solution.lean`), accepted by
the checker with id `own_arXiv_2303_03291_Conjecture_2_2_2e0abe68` (axioms: `propext`, `Classical.choice`, `Quot.sound`).

## Statement and conventions

`M_e` is the generalized Mullineux involution: for `mu = nu ∪ e*rho` with `nu` `e`-regular,
`M_e(mu) = M_e(nu) ∪ e*(rho^t)`. Crossing a wall of denominator `e` is

    T_e(mu) = (M_e(mu))^t      (first M_e, then transpose).

This is Definition 2.15 of Dimakis-Yue (arXiv:1711.05006). The other order, `M_e(mu^t)`, is not meant: it does not send
`(1^p)` to `(p)` at `1/p` for `p >= 3`.

Let `p` be prime. Start with `(1^p)` and cross the walls (the fractions in `(0,1)` with denominator at most `p`) in
increasing order.

1. For `1 <= m < p`, the partition is `(1^p)` just left of `m/p` and `(p)` just right of it.
2. Let `m+1 < p`, let `f/g` be the first wall right of `m/p`, and `p = (g-1)x + y` the division with remainder. Put
   `P_0 = ((g-1)^x, y)`. From `P_i = (a^c, b^d)` with `b > 0` put `P_{i+1} = ((a-b)^{c(k+1)+dk}, l^{c+d})`, where
   `b = k(a-b) + l` is the division with remainder. Then there are walls `f/g = w_0 < ... < w_N` in `(m/p, (m+1)/p)`
   such that `w_i` has denominator `a+d`, `w_{i+1}` has denominator `c+d+a-b`, the partition is `P_i` right of every wall
   in `[w_i, w_{i+1})`, and `P_N = (1^p)` from `w_N` up to `(m+1)/p`.

For `m = p-1` there is no wall between `(p-1)/p` and `1`, so the algorithm has nothing to do there.

*Misprint.* In the fourth equation of system (1) of the paper, `a + b - l` must be `a - b - l`, as in Example 2.1.
That equation is a consequence, not part of the algorithm.

## The Mullineux map

The proof uses Mullineux's combinatorial definition. The `e`-rim of `lambda` is the union of segments of the rim of `e` boxes
each (the last may be shorter); each segment starts at the end of the row below the last row of the previous one. Let `A`
be the number of its boxes, `R` the number of rows of `lambda`. Then `M_e(lambda)` is the `e`-regular `mu` which, at every stage of
successive removal of `e`-rims, has the same `A` and has `S = A - R + eps` rows (`eps = 0` if `e | A`, otherwise `1`).
These data determine `mu` (proved in the Lean file, lemma `rel_unique`). So to show `M_e(lambda) = mu` it is enough to
exhibit an `e`-regular `mu` with the right data.

**Lemma 1 (large denominators).** If `lambda = (a^c, b^d)` with `a > b` has largest hook length `a+c+d-1 < e` (for a rectangle
`(a^c)`: `a+c-1 < e`), then `M_e(lambda) = lambda^t`, so `T_e(lambda) = lambda`.

*Proof.* The `e`-rim is the whole rim, for `lambda` and for `lambda^t`. Both have `A = a+c+d-1 < e` boxes, and the numbers of rows are
`c+d` and `a`, with sum `A+1`. After removing the rims, `((a-1)^{c-1}, (b-1)^d)` and its transpose remain. Use induction.
The regularity conditions are clear, since all multiplicities are less than `e`. ∎

**Lemma 2 (jump).** Let `a > b >= 0`, `c >= 1`, `d >= 0`, `A = a-b`, `D = c+d`, `e = A+D`, `b = kA+l` with
`0 <= l < A`, `K = kD+c`. Then `T_e(a^c, b^d) = (A^K, l^D)`.

*Proof.* The transpose of the right side is `mu = ((K+D)^l, K^{A-l})`. We show that `lambda = (a^c, b^d)` and `mu` have corresponding
data, by induction on `b`.

If `b = 0`, then `lambda = (A^c)`, `mu = (c^A)`, and Lemma 1 applies because `A+c-1 < e`.

Let `b >= 1`. Walking the rim of `lambda` from the end of the first row down to the end of the last row takes exactly
`(a-b)+(c+d) = e` boxes, so the `e`-rim is one full segment: `A(lambda) = e`, `R = D`. What remains is
`lambda' = ((a-1)^{c-1}, (b-1)^{d+1})`. The same count for `mu` (if `l >= 1`: `D + A = e`; if `l = 0`: `mu = (K^A)` with `K > D`, since
then `k >= 1`, and the segment ends in the last row after `D+1` boxes of it) gives `A(mu) = e`, `R = A`, and `D + A = e + 0`, as
required. What remains of `mu` is

- `((K+D-1)^{l-1}, (K-1)^{A-l+1})` if `l >= 1`,
- `((K-1)^{A-1}, K-D-1)` if `l = 0`.

If `c >= 2`, `lambda'` has the same `A` and `D`, and `b-1 = kA+(l-1)` or `(k-1)A+(A-1)`. The corresponding `K' = k'D+(c-1)` is
`K-1` or `K-1-D`. So the remainder of `mu` is the partner of `lambda'`. If `c = 1`, `lambda' = ((b-1)^D)`. For `b-1 < A` one checks
that the remainder of `mu` is `(D^{b-1})` and uses Lemma 1. For `b-1 >= A` read `lambda'` as `(a'^D, b'^0)` with
`a' = b-1`, `b' = b-1-A`: again `A` and `D` are the same, and `K' = K-1` or `K-1-D`. All multiplicities are less than `e`,
so everything is `e`-regular. ∎

With `(a,c,b,d) = (p, 1, p-g+1, 0)`, Lemma 2 gives `T_g(p) = ((g-1)^x, y)`, the first step of the algorithm.
Also `T_p(1^p) = (p)`, since `(1^p) = p*(1)`.

## The walls

**Lemma 3.** If `r'/s' > r/s` and `r's - rs' = 1`, every fraction strictly between them has denominator at least `s+s'`.
(`n = s(r'n - ts') + s'(ts - rn)` for the fraction `t/n`.)

Fix `m` with `m+1 < p` and suppose the partition right of `m/p` is `(p)`.

*First wall.* Let `pf = mg+1` with `0 <= g < p`. Then `g >= 2` because `m+1 < p`, and `m/p < f/g < 1`. By Lemma 3 no wall lies
between `m/p` and `f/g`. So `f/g` is the closest wall and right of it the partition is `P_0`.

*Invariant.* Let `P = (a^c, b^d)` be the partition right of the wall `q = r/(a+d)`, where `b < a`, `c,d >= 1`,
`ac+bd = p`, `a+d < p`, and

    p r  = m(a+d) + d,
    p r' = m(a-b+c+d) + c+d      for some integer r'.

For `P_0` this holds with `r' = (x+1)f - m`. Computing the determinant,

    p ( r'(a+d) - r(a-b+c+d) ) = (c+d)(a+d) - d(a-b+c+d) = ac + bd = p,

so `q' = r'/(a-b+c+d)` and `q` are in lowest terms and are neighbours in the sense of Lemma 3. Also
`q < (m+1)/p`, because `d < a+d`.

*Case `b > 0`.*
- `a-b+c+d < p`: the difference `ac+bd-(a-b+c+d) = (a-1)(c-1) - 1 + b + d(b-1)` is nonnegative, and zero only for `b = c = 1`,
  where `a-b+c+d = a+d < p`. So `q'` is a wall.
- A wall strictly between `q` and `q'` has denominator at least `(a+d)+(a-b+c+d) >= a+c+d`, so it does not change `P`, by Lemma 1.
- At `q'` Lemma 2 gives the partition `P' = ((a-b)^{c(k+1)+dk}, l^{c+d})`.
- The invariant holds for `P'` and `q'`, with new second integer `r'' = (k+2)r' - r`; the area is again `p`, and
  `P' != P` because the largest part decreases from `a` to `a-b`.

*Case `b = 0`.* Then `ac = p` and `a < p`, so `a = 1` because `p` is prime, and `P = (1^p)`. Now
`pr = (m+1)(1+d) - 1`, so `q` and `(m+1)/p` are neighbours, and a wall between them would have denominator greater than `p`.
So the partition left of `(m+1)/p` is `(1^p)`.

Since `a` decreases, the second case is reached. This proves part 2 for `m`, and that `(1^p)` stands left of `(m+1)/p`; then `(p)` stands
right of it. No wall is smaller than `1/p`, so induction on `m` proves everything. ∎

## Checks

`check.py` computes `M_e` by a different method (Kleshchev's good-node recursion). It verifies that for all `e`-regular
partitions of `n <= 9` this agrees with the rim relation used in the Lean file and that the partner is unique, and then verifies the
conjecture for all primes `p <= 101` (`python3 check.py 101`).

In the Lean file, `eRim`, `MullineuxRel`, `mullineux`, `genMullineux`, `cross` are the definitions above. `mullineux` is defined
as "the" regular partition with the corresponding symbol; existence is proved for all partitions that occur, uniqueness in general.

## Prior art and what remains uncertain

- Dobrovolska's earlier paper arXiv:1809.07206 (Conjecture 4.1) has a weaker form of the statement for prime size.
- Web searches (title, author, content, 2024-2026) and GitHub searches found no proof. Zenodo, the Palomar registry and
  Semantic Scholar could not be reached, so citations of the paper were not checked there. G. Yue's 2020 MIT thesis on combinatorial
  wall-crossing appeared in a search and was not opened; it predates the conjecture's 2023 paper.
- For non-prime `e` the paper does not define `M_e` separately; we use Mullineux's combinatorial rule for every `e >= 2`. That it agrees
  with the good-node definition for all `e` is a known theorem in the literature; here it was only tested for `n <= 9` and is not proved in Lean.
- The general conjecture of Bezrukavnikov (Conjecture 1.1 there) is not addressed.

## References

- G. Dobrovolska, arXiv:2303.03291; *Some remarks on combinatorial wall-crossing*, arXiv:1809.07206, Electron. J. Combin. 29(1) (2022), P1.36.
- P. Dimakis, G. Yue, *Combinatorial wall-crossing and the Mullineux involution*, arXiv:1711.05006, J. Algebraic Combin. 50 (2019), 49-72.
- G. Mullineux, *Bijections of p-regular partitions and p-modular irreducibles of the symmetric groups*, J. London Math. Soc. 20 (1979), 60-66 (cited from memory, not opened).
- B. Ford, A. Kleshchev, *A proof of the Mullineux conjecture*, Math. Z. 226 (1997), 267-308 (cited from memory, not opened).
