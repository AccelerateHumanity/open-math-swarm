# Conjecture 6.1 of arXiv:2609.11072 is false (it holds only for l = 6 and l = 7)

**Source.** Ce Xu, Jianqiang Zhao, *Rational Approximations for Reciprocals of Multiple Zeta Values and Trivariate Cauchy Numbers*, arXiv:2609.11072v1, Section 6, Conjecture 6.1.

**Definitions.** (x/log(1+x))^l = 1 + sum_{n>=1} G_n^{(l)} x^n. By Theorem 5.1 of the paper there is, for each l >= 1, a least positive integer Gr(l) with (-1)^{n-1} G_n^{(l)} > 0 for all n >= Gr(l).

**Conjecture 6.1.** For all l >= 5: 0.47·3^l < Gr(l) < 0.477·3^l. (Posed in the paper as "we would like to know if the following conjecture always holds".)

**Verdict: disproved.**

- *Lean-checked* (`solution.lean`, checker id `own_arXiv_2609_11072_Conjecture_6_1_fbf1f5c9`, standard axioms only): the negation of the conjecture. The file also proves that for **every** l >= 28, Gr(l) exists and Gr(l) < 0.47·3^l (`lower_bound_fails`), and that for l >= 28 the sign is right for all n >= e^{l+2}+1 (`sign_large`), so Gr(l)/3^l -> 0.
- *Proof below plus ball arithmetic* (not in Lean): the lower bound fails for l = 5 and for every l >= 8. The conjecture's inequalities hold exactly for l = 6 and l = 7.

The printed range already fails on the paper's own value Gr(5) = 113 < 114.21 = 0.47·3^5. That alone could be a slip in the range; the result here shows that no change of the starting value of l repairs the conjecture, since true growth is at most of order e^l.

## 1. The coefficients as averages

Since x/log(1+x) = int_0^1 (1+x)^s ds, multiplying l copies gives

  G_n^{(l)} = E[ binom(S,n) ],  S = X_1+...+X_l, X_i independent uniform on [0,1].      (1)

(The Lean proof is purely formal: with g_n = int_0^1 binom(x,n) dx, differentiating Vandermonde's identity gives d/dx binom(x,n) = sum_{i+j=n} binom(x,i)·[x^j]log(1+x); integrating over [0,1] gives (sum g_n x^n)·log(1+x) = x.)

Put N = n-1 and R_N(s) = prod_{i=1}^{N} (1 - s/i). Then (-1)^{n-1} binom(s,n) = (1/n)·s·R_N(s). So we must show E[S R_N(S)] > 0.

## 2. Pointwise lower bound

Let a = log N, 3 <= l <= N, 0 <= s <= l. Bernoulli's inequality compares 1 - s/i with (1-1/i)^s: >= for 0<=s<=1, <= for s>=1. Multiplying over i = 2..N:

- 0<=s<=1: R_N(s) >= (1-s) N^{-s}.
- 1<=s<=2: 0 >= R_N(s) >= (1-s) N^{-s} (the factors with i>=2 are nonnegative).
- 2<=s<=3: R_N(s) >= 0 (exactly two factors are <= 0).
- 3<=s<=l: |R_N(s)| <= (l/N)^s. Indeed |R_l(s)| <= 1 on [0,l], by induction on l: for s<=1 or s<=l-1 use R_l(s) = R_{l-1}(s)(1-s/l), and otherwise R_l(s) = ((1-s)/l)·R_{l-1}(s-1) with |1-s| <= l-1. The factors with i>l are in [0,(1-1/i)^s], and their product is at most (l/N)^s.

Hence for every nu <= a - log l, with K = exp(-3(a - log l - nu)),

  s R_N(s) >= s e^{-as} - s^2 e^{-as} - K s e^{-nu s}   on [0,l].                       (2)

(For s>=3: s e^{-as} <= s^2 e^{-as}, and (l/N)^s = e^{-(a-log l)s} <= K e^{-nu s}.)

## 3. Exponential averages

Let e_j(l,a) = E[S^j e^{-aS}] and A_j(a) = int_0^1 x^j e^{-ax} dx. Explicit integration gives A_0 <= 1/a, A_1 <= A_0/a, A_2 <= 2A_1/a. From

  e_0(l+1) = A_0 e_0,  e_1(l+1) = A_0 e_1 + A_1 e_0,  e_2(l+1) = A_0 e_2 + 2A_1 e_1 + A_2 e_0

one gets by induction on l

  e_0 <= a^{-l},  e_1 <= (l/a) e_0,  **e_2 <= ((l+1)/a) e_1**,

and, with v = 1-(1+a)e^{-a}, e_1 >= (l/a)(v/a)^l. (Induction for e_2: the two copies of A_1 e_1 are bounded once by (A_0/a) e_1 and once by A_1 (l/a) e_0.)

Averaging (2): n(-1)^{n-1}G_n^{(l)} >= (1-(l+1)/a) e_1(l,a) - K e_1(l,nu). Choosing nu = (l+1)/3 (allowed when a - log l >= (l+1)/3), the right side is positive as soon as a > l+1 and

  v^l (1-(l+1)/a) > l^3 e^{l+1-3a} (3a/(l+1))^{l+1}.                                    (3)

The left side of (3) increases with a and the right side decreases for a > (l+1)/3. So if (3) holds for one n it holds for all larger n. Thus a = log(n-1) slightly above l+1 suffices, whereas log(0.47·3^l) = 1.0986 l - 0.755. That is why the conjecture fails.

**All l >= 28 (Lean).** For a >= l+2: (a/(l+1))^{l+1} <= e^{a-l-1}, so the right side of (3) is at most l^3 3^{l+1} e^{-2a} <= l^3 3^{l+1}/7^{l+2}. The left side is at least 1/(2(l+2)). The needed 2(l+2) l^3 3^{l+1} < 7^{l+2} holds for l >= 28 by induction. Finally the largest integer M < 0.47·3^l satisfies M-1 >= e^{l+2} for l >= 28, because e^{30} < 1.07·10^{13} while 0.47·3^{28} > 1.075·10^{13}, and 3 > e. So Gr(l) <= M < 0.47·3^l.

**18 <= l <= 27.** Take n = floor(0.47·3^l), a = log(n-1). Condition (3) holds by numerical evaluation at 40 digits (`check_analytic.py`; that script evaluates the left side with (1-(1+a)e^{-a})(1-e^{-a})^{l-1} in place of v^l, which is also a valid bound because e_1 = l A_1 A_0^{l-1}). Tightest case l = 18: left 1.05e-3, right 2.0e-4. It fails for l <= 17, where the finite method below is used.

## 4. Small l

Split (1) by the integer part of S: I_k(n) = int_k^{k+1} B_l(s) |binom(s,n)| ds, B_l the density of S. For n >= l, (-1)^{n-1} binom(s,n) has sign (-1)^k on (k,k+1), so

  (-1)^{n-1} G_n^{(l)} = I_0 - I_1 + I_2 - I_3 + ...  >= D(n) := I_0(n) - I_1(n) - I_3(n) - ...

**Lemma.** If D(n) > 0 for some n >= l, then D(m) > 0 for all m >= n.
*Proof.* |binom(s,n+1)| = |binom(s,n)|·(n-s)/(n+1). So I_0(n+1) >= ((n-1)/(n+1)) I_0(n) and I_k(n+1) <= ((n-1)/(n+1)) I_k(n) for k >= 1. Hence D(n+1) >= ((n-1)/(n+1)) D(n) > 0. ∎

So one rigorous evaluation of D handles the whole infinite tail. `finite.py` evaluates D with ball arithmetic (python-flint). For l <= 10 it also certifies the signs of all G_n below that point from the power series in ball arithmetic. Output (`finite_output.txt`):

| l | D(n)>0 from n = | Gr(l) | Gr(l)/3^l | 0.47·3^l |
|---|---|---|---|---|
| 3 | 12 | 11 | 0.4074 | 12.69 |
| 4 | 40 | 36 | 0.4444 | 38.07 |
| 5 | 126 | 113 | 0.4650 | 114.21 |
| 6 | 378 | 346 | 0.4746 | 342.63 |
| 7 | 1099 | 1030 | 0.4710 | 1027.89 |
| 8 | 3138 | 2995 | 0.4565 | 3083.67 |
| 9 | 8862 | 8580 | 0.4359 | 9251.01 |
| 10 | 24854 | 24303 | 0.4116 | 27753.03 |
| 11..17 | 69346, 192743, 534082, 1476245, 4072096, 11213244, 30832883 | at most these | | 83259, 249777, 749331, 2247995, 6743986, 20231958, 60695876 (rounded down) |

The values for l = 3..7 agree with the paper. Since 0.477·3^6 = 347.73 and 0.477·3^7 = 1043.20, the conjectured inequalities hold for l = 6, 7. They fail for l = 5 and 8..17 by the table and for l >= 18 by Section 3.

## 5. What is and is not proved

- The disproof, and the failure for every l >= 28, are verified in Lean. The cases l = 5 and 8..27 rest on the short arguments above plus computations outside Lean (ball arithmetic for l <= 17, 40-digit floating point for 18..27).
- Only an upper bound of order e^l is proved. A saddle-point heuristic suggests log Gr(l) = l + O(1), but no matching lower bound is proved here.
- The Lean statement says: for all l >= 5 and every g that is the least element of {N > 0 : (-1)^{n-1}G_n^{(l)} > 0 for all n >= N}, the two inequalities hold. This is not vacuous: the disproof constructs such a g.

## Prior art

Searched on 2026-12-25: our tracker lookup and two web searches in this session (and two by an earlier scout) found no treatment of Conjecture 6.1. The one tracker hit (lefttosolve2/open-math-agents PR 239052) was opened: it proves Conjecture 1.3 of the same paper, a different statement. Not searchable from this machine: Zenodo, Semantic Scholar, the Palomar registry; GitHub issue search was rate limited.

## Files

`solution.lean` (accepted proof), `check_analytic.py` (random test of (2) in the case split form, and condition (3)), `finite.py`, `finite_output.txt`.
