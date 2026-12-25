> **Already announced elsewhere** (12 Nov 2026, Zenodo record 24169702); see "Prior art" below.

# Real-rootedness of the positive and negative Eulerian polynomials

**Source.** J. Fulman, G. B. Kim, S. Lee, T. K. Petersen, *On the joint distribution of descents and signs of
permutations*, arXiv:1910.04258v2, Conjecture 1.3. Repeated as Conjecture 9 in arXiv:2404.01783 (2024).

**Statement.** For `w` in `S_n` let `des(w) = #{i < n : w(i) > w(i+1)}`. Let `A_n^+(t)` and `A_n^-(t)` be the sums of
`t^(des(w)+1)` over even and odd permutations. Then `A_n^+` has only real roots for `n >= 1`, and `A_n^-` for `n >= 2`
(`A_1^- = 0` is excluded).

**Verdict.** True. The proof below is complete. It is also formalized in Lean 4 with Mathlib (`solution.lean`, checker id
`own_arXiv_1910_04258_Conjecture_1_3_c05d8785`, axioms propext, Classical.choice, Quot.sound only).
Previously known: `n <= 100` by computer (the authors).

## Notation

`e = +1` or `-1`, `A^e = A_n^+` or `A_n^-`, `h = ceil(n/2)`, `d = n - h = floor(n/2)`. `s(e) = 1` if `e = +1` and `2` if `e = -1`.
For `0 < q < 1` put `S_k(q) = sum_{i>=0} i^k (-q)^i`.

## 1. Generating function (Theorem 1.1 of the source; reproved in the Lean file)

    2 A^e(t) = (1-t)^(n+1) sum_{k>=0} (k^n + e k^h) t^k.                                   (1)

Sort each `f : [n] -> {0..k-1}` stably; let `w` be the sorting permutation. The `f` with sorting permutation `w`
correspond to sequences `g = f o w`, weakly increasing and strictly increasing at the descents of `w`; induction on `n`
gives `sum_k #{f} t^k = t^(des w+1)/(1-t)^(n+1)`. The sign of `w` is `(-1)^inv(f)`, and `sum_f (-1)^inv(f) = k^h`: for
fixed remaining entries, exchanging unequal values of the first two entries reverses the sign, equal first two entries
contribute a factor `k`, and one continues with `n-2`.

So for `0<q<1`, `A^e(-q)` has the sign of `H_e(q) := S_n(q) + e S_h(q)`.

## 2. It is enough to find sign changes in (-1, 0)

**Lemma 1.** Let `n >= 3`. Suppose there are `0 < q_1 < ... < q_h < 1` such that for both signs `e`,
`(-1)^j A^e(-q_j) > 0` for `s(e) <= j <= h`. Then `A^+` and `A^-` have only real roots.

Proof. By the intermediate value theorem `A^e` has at least `h - s(e)` distinct roots in `(-1,0)`. Reversing `w` gives
`A^e(t) = t^(n+1) A^{e'}(1/t)`, where `e' = e * sign(reversal)`. Hence `A^e` has at least `h - s(e')` distinct roots in
`(-inf,-1)`. By (1), `t^{s(e)}` divides `A^e`; by reciprocity `deg A^e <= n+1-s(e')`. So, with multiplicity, the number of
real roots is at least `s(e) + (h-s(e)) + (h-s(e')) = 2h - s(e') >= n - s(e') >= deg A^e - 1`. A real polynomial with all but
at most one of its roots real has only real roots. QED

For `n = 1, 2` the polynomials are `A_1^+ = t`, `A_2^+ = t`, `A_2^- = t^2`.

## 3. The points for n >= 50

Write `q_j = exp(-u_j)` for `1 <= j <= h`, where

* `u_j = n/j` if `4j^2 <= n`;
* `u_j = pi cot(theta_j)`, `theta_j = j pi/(n+1)`, if `4j^2 > n` and `j <= n/2`;
* `u_h = pi cot(theta_h)`, `theta_h = pi/2 - pi/(6(n+1))`, if `n` is odd (then `h = (n+1)/2`).

The `u_j` are positive and strictly decreasing. Within each kind this is clear (`theta_j` increases and stays below `pi/2`).
At the change from the first to the second kind, `tan x > x` gives
`u_{j+1} < pi/theta_{j+1} = (n+1)/(j+1) <= n/j = u_j`, since `j <= n`.

### 3a. Points with 4j^2 <= n (excluding j = 1 when e = -1)

Let `a_i = i^n q^i` with `q = exp(-n/j)`, and `x = 1/j`. For `0<=x<=1`,
`1+x <= exp(x - x^2/4)` and `1-x <= exp(-x - x^2/2)`. As `n x^2 >= 4`:

* `i >= j`: `a_{i+1}/a_i = ((1+1/i) e^{-x})^n <= ((1+x)e^{-x})^n <= exp(-n x^2/4) <= e^{-1} < 0.368`;
* `i+1 <= j`: `a_i/a_{i+1} = ((1-1/(i+1)) e^x)^n <= ((1-x)e^x)^n <= exp(-n x^2/2) <= e^{-2} < 0.136`.

Let `b_i = (i^n + e i^h) (-q)^i`. Then `b_0 = 0`, `|b_1| <= 2a_1`, and `|b_i| <= 1.01 a_i`, `|b_i| >= 0.99 a_i` for `i >= 2`,
because `i^{h-n} <= 2^{-25}`.

* Lower terms: `|sum_{i<j} b_i| <= 0.35 a_j`. For `j = 1` the sum is 0. For `j = 2` it is at most `2 a_1 <= 0.272 a_2`. From
  `m` to `m+1`: `(0.35 + 1.01)*0.136 < 0.35`.
* Upper terms: `|sum_{i>j} b_i| <= 1.01 * 0.368/(1-0.368) a_j < 0.60 a_j`.
* Main term: `(-1)^j b_j >= 0.98 a_j` (for `j=1`, `e=+1` it is `2a_1`).

As `0.98 > 0.95`, `(-1)^j H_e(q_j) > 0`.

### 3b. Points with 4j^2 > n

Lipschitz summation (the expansion of the series over its poles; in Mathlib `EisensteinSeries.qExpansion_identity`, used at
`z = 1/2 + iu/(2 pi)`) gives for `u > 0`, `k >= 1`

    S_k(e^{-u}) = k! sum_{m in Z} (u - i pi (2m+1))^{-(k+1)}.                               (2)

Let `u = pi cot(theta)`, `0<theta<pi/2`, `r = pi/sin(theta)`, `sigma = sin^2(theta)`. The terms `m = 0, -1` have
`u -+ i pi = r e^{-+ i theta}` and add up to `2 r^{-(k+1)} cos((k+1)theta)`. For the others, with `|2m+1| = 2l+1`, `l >= 1`,
`|u - i pi(2m+1)|^2 = r^2 (1 + 4l(l+1) sigma)`, and by Bernoulli's inequality (exponent `(k+1)/2 >= 1`)

    (r/|u - i pi(2m+1)|)^(k+1) = (1+4l(l+1)sigma)^{-(k+1)/2} <= 1/(2 l(l+1) sigma (k+1)).

Since `sum_{l>=1} 1/(l(l+1)) = 1` and every `l` occurs twice,

    | r^(k+1) S_k/k! - 2cos((k+1)theta) | <= 1/(sigma (k+1)).                               (3)

At our points `sigma >= n/(n+1)^2`: for `theta = j pi/(n+1)`, `sin(theta) >= 2 theta/pi = 2j/(n+1)` and `4j^2 > n`; for
`theta_h`, `sin(theta_h) >= 1 - 1/(3(n+1)) >= 2/3` and `n/(n+1)^2 <= 1/4`. Hence the right side of (3) is at most `(n+1)/n <= 1.02` for `k = n`, and at
most `2.04` for `k = h`, because `h+1 >= (n+1)/2`. So `|r^(h+1) S_h/h!| <= 4.04`. Moreover

    r^(n+1) H_e/n! = r^(n+1) S_n/n! + e P * (r^(h+1) S_h/h!),     P = (h!/n!) r^d.

As `n! >= h! (h+1)^d`, `P <= (r/(h+1))^d`, and `(r/(h+1))^2 <= pi^2 (n+1)^2/(n (h+1)^2) <= 4 pi^2/50 < 0.889^2`. As `d >= 25`,
`P <= 0.889^25 < 0.06`. So

    | r^(n+1) H_e/n! - 2cos((n+1)theta) | <= 1.02 + 0.06*4.04 < 1.27.

Finally `(-1)^j 2cos((n+1)theta_j) = 2` for `theta_j = j pi/(n+1)`, and `= 2cos(pi/6) > 1.6` for `j = h` in the odd case.
Therefore `(-1)^j H_e(q_j) > 0`. With Lemma 1 the conjecture holds for all `n >= 50`.

## 4. The cases 3 <= n <= 49

For each such `n` the theorem `chk_n` in `solution.lean` lists `h` rational numbers `q_1 < ... < q_h` in `(0,1)` that satisfy the
hypothesis of Lemma 1; Lean's kernel verifies the signs in integer arithmetic. `gen_points.py` finds the points and
checks them in exact rational arithmetic. (The authors had already verified `n <= 100`.)  QED

## Files and checks

* `solution.lean`: the full formal proof, including (1) from the definition by permutations. The formal statement says that
  every complex root has imaginary part 0; for a zero polynomial this would be false, so it also contains nonvanishing.
* `check_bounds.py`: brute force of (1) for `n <= 7`; signs at the points of section 3, their order and bound (3) (for `k = n`) for `50 <= n <= 90`: no violation.
* `gen_points.py`: the points of section 4.

## Remarks

* The proof treats all `n` directly; the reduction to even `n` from the source is not used.
* It does not show interlacing (the source notes that interlacing of `A_n^+` and `A_n^-` fails in general).
* The type B analogue in Section 5 of the source is not treated here.

## Prior art and what remains uncertain

**Correction (found in a second search).** PRIORITY: an earlier proof is announced in D. Bhattacharjee, 'Parity Families of Lattice Paths and Real-Rooted Signed Eulerian Polynomials', Zenodo record 24169702, v3.0.0, 12 Nov 2026 (preprint, with a Lean certificate according to its abstract). Only search extracts were seen; Zenodo is blocked here, so its proof was not checked. The proof in this folder was found independently, but must not be presented as the first.

The first round of web searches by title, authors and content had found no proof; arXiv:2404.01783 still calls it a conjecture. Not searched, because
the hosts are blocked here: Zenodo, the Palomar registry, Semantic Scholar citations. One GitHub query (issues naming the paper) failed on
a rate limit. An earlier or simultaneous proof elsewhere can therefore not be excluded. The mathematics is machine-checked.

## References

1. J. Fulman, G. B. Kim, S. Lee, T. K. Petersen, arXiv:1910.04258.
2. *Synchronicity of descent and excedance enumerators in the alternating subgroup*, arXiv:2404.01783.
3. J. Desarmenien, D. Foata, *The signed Eulerian numbers* (cited as [8] in the source; not consulted here).
