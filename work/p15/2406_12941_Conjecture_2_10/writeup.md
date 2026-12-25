# Conjecture 2.10 of "Metered Parking Functions": partial results

**Source.** S. Daugherty, P. E. Harris, I. Klein, M. McClinton, *Metered Parking Functions*, arXiv:2406.12941; Integers 25 (2025), A73. (The arXiv version was read.)

**Conjecture 2.10.** If t1 < t2, then mpf_{m,n}(t2) <= mpf_{m,n}(t1).

**Definitions.** There are n spots and m cars. Car i prefers a_i in [n] and takes the first free spot >= a_i; it fails if there is none. After car j parks, car j-t leaves, so cars i-t,...,i-1 are on the street when car i arrives. mpf_{m,n}(t) counts the lists in [n]^m for which no car fails.

**Verdict: partial. The conjecture remains open in general.** Proved here:

- **Theorem A.** mpf_{m,n}(t) <= mpf_{m,n}(1) for all t >= 1 and all m, n. (With mpf(0) = n^m, the conjecture holds whenever t1 <= 1.)
- **Theorem B.** If n+1 >= 2(t+1)^2 (m-t-2), then mpf_{m,n}(t+1) <= mpf_{m,n}(t). Hence for each m the whole conjecture holds for all n >= max(m, 8(m-1)^3/27).
- **Theorem C (computer-assisted, exact integers).** The conjecture holds for n <= 8 and all m.
- **Theorem D (computer-assisted, exact).** The conjecture holds for m <= 7 and all n.

Two easy facts are used throughout.

- (F1) If m <= n, mpf_{m,n}(m-1) <= mpf_{m,n}(t) for every t, and mpf_{m,n}(t) is constant for t >= m-1 (paper, Propositions 2.4 and 2.9).
- (F2) If m > n and t >= n, then mpf_{m,n}(t) = 0 (paper, Proposition 2.3).

So the step t -> t+1 is known when t >= m-2: for m <= n by F1; for m > n because t+1 >= m-1 >= n gives 0.

## Lemma 1 (block bound)
Let 1 <= k <= t+1, and start from any set of older cars on the street, leaving in any way. The number of preference lists of the next k cars for which all k park is at most |PF_{k,n}|, which is (n-k+1)(n+1)^{k-1} if k <= n and 0 otherwise.

*Proof.* None of the k new cars leaves before the last of them has parked, so they occupy distinct spots, each at least the car's preference. Hence at most n-v+1 of them prefer a spot >= v, for every v. This is the characterisation of (k,n)-parking functions. QED

## Theorem A
The case n = 1 is immediate (mpf_{m,1}(t) is 1 for m <= 1 and 0 for m >= 2, t >= 1). Let n >= 2 and define c_0 = 1, c_1 = n, c_{m+1} = n c_m - c_{m-1}. The sequence is positive and nondecreasing.

**Step 1: mpf_{m,n}(1) >= c_m.** Write r_m = mpf_{m,n}(1), and let M_m(x) be the number of these lists whose last car parks in x (M_m(0) = 0). From the state {p}, spot x != p is reached by 1 preference, or by 2 if x = p+1. So M_1(x) = 1, and for m >= 1

    M_{m+1}(x) = r_m - M_m(x) + M_m(x-1),     r_{m+1} = n r_m - M_m(n).

Put R = sum_{m>=0} r_m z^m, G_x = sum_{m>=1} M_m(x) z^m and y = z/(1+z). The first relation gives (1+z)G_x = zR + zG_{x-1}, hence G_x = zR(1-y^x). The second gives

    R = 1/(1 - nz + z^2 - z^2 y^n).

Therefore r_{m-1} - M_m(n) is the coefficient of z^m in zR y^n = z^{n+1} R/(1+z)^n. Now

    (1+z)^n / R = (1+z)^n (1 - nz + z^2) - z^{n+2} =: 1 - P(z).

The coefficients of P are nonnegative. The coefficient of z^k in (1+z)^n(1-nz+z^2) is C(n,k) - nC(n,k-1) + C(n,k-2).

- k = 1: it is 0.
- 2 <= k <= n: C(n,k)/C(n,k-1) = (n-k+1)/k <= (n-1)/2 and C(n,k-2)/C(n,k-1) = (k-1)/(n-k+2) <= (n-1)/2, so it is negative.
- k = n+1: it is -n + n = 0.
- k = n+2: it is 1, cancelled by -z^{n+2}.

So R/(1+z)^n = 1/(1-P) has nonnegative coefficients, M_m(n) <= r_{m-1}, and r_{m+1} >= n r_m - r_{m-1} for m >= 1.

All r_m are positive (n >= 2, one spot occupied). Induction gives r_{m+1}/r_m >= n - r_{m-1}/r_m >= n - c_{m-1}/c_m = c_{m+1}/c_m, starting from r_1/r_0 = c_1/c_0. Hence r_m >= c_m.

**Step 2: mpf_{m,n}(t) <= c_m for t >= 2.** Lemma 1 with k = 3 gives mpf_{m+3,n}(t) <= (n-2)(n+1)^2 mpf_{m,n}(t) = (n^3-3n-2) mpf_{m,n}(t). (For n = 2 both |PF_{3,2}| and the factor are 0.) Extend c by c_{-1} = 0, c_{-2} = -1, c_{-3} = -n. The recurrence gives c_{m+3} + c_{m-3} = (n^3-3n) c_m, and c_{m-3} <= 2c_m for all m >= 0, so c_{m+3} >= (n^3-3n-2) c_m. For m = 0, 1, 2 the two sides of the claim are equal: 1, n, n^2-1. Induction in steps of 3 finishes the proof. QED

## Theorem B
Let N = n+1 and put the spots on a circle Z_N. Cars have independent uniform preferences in Z_N and drive clockwise; the meter is t <= n, so a free spot always exists. A list in [n]^m is a t-metered parking function exactly when it is a circular list for which spot 0 is never used. Let x_i be the expected number of distinct spots used by the first i cars. By rotation invariance

    mpf_{m,n}(t) = N^{m-1} (N - x_m).                                  (1)

When car i arrives, let O be the set of occupied spots, |O| = min(t,i-1), and D the set of spots used before but now free. Car i parks in D exactly when its preference is in D, or is in O with the next free spot in D. Let Y_i be the number of spots of O whose next free spot lies in D, and y_i = E Y_i. Then

    x_i = (1-1/N) x_{i-1} + 1 + (min(t,i-1) - y_i)/N.                  (2)

Write s = t+1, use primes for the meter s, and set d_i = x'_i - x_i. For i <= t+1 the processes agree, so d_i = 0. For i >= t+2, (2) gives

    d_i = (1-1/N) d_{i-1} + (1 + y_i - y'_i)/N.

So if y'_i <= 1 for all i <= m, then d_m >= 0, which by (1) is the claim.

**Bound on y'_i.** If car k is on the street, car j has left, and the next free spot after p_k is p_j, then p_j - p_k (mod N) is in {1,...,s}, because the spots p_k,...,p_j - 1 are all occupied. Also j < k. Condition on everything before car k. Car k drives past at most s spots, so its preference is one of the 2s values p_j - 2s,...,p_j - 1, and the probability is at most 2s/N. There are s choices of k and max(0,i-1-s) choices of j, so

    y'_i <= 2 s^2 max(0,i-1-s)/N <= 2 s^2 (m-1-s)/N   (for m-1 >= s).

This is at most 1 when n+1 >= 2(t+1)^2(m-t-2). For t <= m-3 this hypothesis also forces n >= s, as needed. For t >= m-2 the statement is the known case above. QED

**Corollary.** The maximum of 2s^2(m-1-s) over real s in [0,m-1] is 8(m-1)^3/27. So for n >= max(m, 8(m-1)^3/27) every step t -> t+1 holds, and with it the conjecture.

## Theorem C: n <= 8, all m
Let V^t_S(k) be the number of ways for k further cars to park under meter t from the state S (ordered list of occupied spots). Suppose for some k that

    max_S V^{t+1}_S(k) <= min_S V^t_S(k)      (S over all reachable states),   (3)

and mpf_{j,n}(t+1) <= mpf_{j,n}(t) for j <= k. Then for every m

    mpf_{m+k}(t+1) <= max V^{t+1}(k) mpf_m(t+1) <= min V^t(k) mpf_m(t) <= mpf_{m+k}(t),

so the inequality holds for all m by induction. `cert.py` finds such k in exact integers for 3 <= n <= 8 and 1 <= t <= n-2:

| n | k for t = 1, 2, ..., n-2 |
|---|---|
| 3 | 4 |
| 4 | 4, 6 |
| 5 | 5, 8, 8 |
| 6 | 6, 10, 12, 11 |
| 7 | 7, 12, 15, 16, 14 |
| 8 | 8, 15, 20, 21, 21, 18 |

Steps with t+1 >= n follow from F1 and F2; n <= 2 follows from Theorem A, F1 and F2.

## Theorem D: m <= 7, all n
*Polynomiality.* Let U be the set of all spots used, with maximal runs of lengths c = (c_1,...,c_r). A car only drives past occupied spots, so its preference and its spot lie in the same run. Hence the number of lists with used set U depends only on c (for fixed m, t); call it w(c). There are binom(n+1-|c|, r) sets U with run lengths c when n+1 >= |c|, and |c| <= m. So for n >= m-1, mpf_{m,n}(t) = sum_c w(c) binom(n+1-|c|, r) is a polynomial in n of degree at most m.

`smallm.py` interpolates these polynomials from n = m-1,...,2m-1. It checks t against t+1 for every n up to the bound in Theorem B, and handles n < m-1 directly. Larger n is Theorem B. For m <= 3 every step has t = 0 or t >= m-2. QED

## Checks
- `verify.py`: transfer DP against brute force; the generating function and sign pattern in Theorem A; both chains in Theorem A; identities (1) and (2) and the bound on y_i, exhaustively for small (N,m).
- `cert.py`, `smallm.py`: Theorems C and D.
- `sweep.py`: no violation for n <= 7, m <= 30.

## Evidence only (not proved)
- The ratio mpf_{m+1,n}(t)/mpf_{m,n}(t) was nonincreasing in t in every case tested (n <= 6, m < 24; n = 7, m < 16) (`ratio_t.py`). This is stronger than the conjecture.
- Let the number t_i of cars seen by car i vary, with t_{i+1} <= t_i + 1. Increasing one t_i never increased the count (`nested.cpp`: n=3, m<=13; n=4, m<=11; n=5, m<=10). With arbitrary visibility sets instead of nested windows this fails already for m=4, n=2.
- In the exchange argument for a single t_i, the difference was nonnegative for each fixed ordered list A of the intermediate cars' spots (`perA.py`), although individual terms can be negative.

## What remains open
Steps t -> t+1 with t >= 2, n >= 9, m >= 8 and n+1 < 2(t+1)^2(m-t-2). There is no Lean formalisation of these partial results.

## Prior art
Web searches, the issue-tracker lookup and a local clone of facebookresearch/atlas-lean (which formalises other results of this paper) showed no proof or counterexample. The search was incomplete:

- Later GitHub issue searches were rate-limited.
- Zenodo, the Palomar registry and Semantic Scholar were blocked.
- One web search listed a page "alphaxiv.org/abs/2612.parking-interlacing" (labelled "Submitted 20 Dec 2026"). It could not be opened and a second search did not find it, so its content is unknown. **It should be checked before any claim of novelty.**
