# Han–Xiong Conjecture 6.5 (arXiv:2606.01919): H_k(q) >= 0 for k >= 19

## Source and exact statement
G.-N. Han, H. Xiong, "The 1/2-Conjecture for q-Binomial Coefficients with Fractional Index",
arXiv:2606.01919v2, Conjecture 6.5, with H_k defined in eq. (30):

    H_k(q) = sum_{l=1}^{floor(k/2)} q^{2l(l+1)} [k;2l]_q  -  sum_{l=1}^{floor(k/4)} q^{l(8l+3)} [k;4l]_q .

Conjecture: for every k >= 19, every coefficient of H_k(q) is nonnegative.
The scout's brief is accurate. The paper checked 19 <= k <= 150 and reports a negative
coefficient for every 4 <= k <= 18 (Remark 6.4). The weaker statement H_k/(1-q) >= 0 is what
Prop. 6.2 (r = 1/4, k <= 150) needs.

## Verdict: partial (computational extension only; no proof for all k)
What is established here:

**Proposition.** H_k(q) has nonnegative coefficients for every 19 <= k <= 900.
For 1 <= k <= 110 an exact big-integer computation also confirms that H_k has a negative
coefficient exactly for k = 4,...,18 (as the paper says).

This extends the authors' range 19 <= k <= 150 to 19 <= k <= 900. Because H_k >= 0 implies
H_k/(1-q) >= 0, it also gives the r = 1/4 case of the 1/2-Conjecture (Prop. 6.2) for
k <= 900. This is a finite check, not a proof of the conjecture.

## Method
* `exact.py`: builds all [n;j]_q by q-Pascal, [n;j] = [n-1;j-1] + q^j [n-1;j], with Python
  integers. It forms H_n and lists the n with a negative coefficient. Run for n <= 110
  (`exact110.out`).
* `fcheck.cpp`: writes H_k = A - B, where A = sum_l q^{2l(l+1)}[k;2l] and
  B = sum_l q^{l(8l+3)}[k;4l]. It computes A and B in IEEE double using only additions of
  nonnegative numbers (q-Pascal, then the shifted sums). Each computed coefficient is the exact
  one times a product of at most about 2k factors (1+delta) with |delta| <= u = 2^-53. So the
  relative error is at most eps = (4k+20)u (a generous bound on gamma_{2k+O(1)}). There is no
  underflow, since every quantity is an integer >= 1 or exactly 0. Overflow is guarded by
  `isfinite`: the largest coefficient is about binom(900,450), roughly 1e269, below 1.8e308.
  The program accepts degree d only if A_d >= B_d (1+eps)/(1-eps). That gives
  A_d(true) >= A_d/(1+eps) >= B_d/(1-eps) >= B_d(true). Exact zeros stay exact.
  Runs: k = 22..450 (`fcheck450.out`), 451..700 (`fcheck700.out`), 701..900 (`fcheck900.out`).
  Every k is "ok". For k = 19, 20, 21 some coefficient of H_k is exactly 0 (A_d = B_d), so the
  margin test cannot decide them, and they are covered by the exact computation.
* Observed: for every 26 <= k <= 900 the maximum of B_d/A_d is 64/69 = 0.92754, reached at
  d = 27. There [q^27] A = 12 + 54 + 3 (l = 1,2,3) and [q^27] B = 64 (l = 1).

Run with: `g++ -O2 -o fcheck fcheck.cpp; ./fcheck 450 22` and `python3 exact.py 110`.

## Why no proof
The positive term with index 4l is q^{8l^2+4l}[k;4l], so

    H_k = sum_{m odd} q^{2m(m+1)}[k;2m] - sum_l q^{8l^2+3l}(1-q^l)[k;4l].

The l-th negative term has coefficients of order e^{4l-2} (difference of partitions into at most
4l parts). The neighbouring odd term m = 2l-1 grows only like e^{4l-3}, so it cannot dominate
for large degree. The term m = 2l+1 starts too late (shift 8l^2+12l+4) to dominate at small
degree. Any proof therefore has to split the degree range and also control the truncation by the
box k - 4l. I did not find a uniform inequality, and the conjecture remains open beyond k = 900.

## Lean
`draft.lean` holds a faithful statement: the Gaussian binomial is defined by q-Pascal in
Polynomial ℤ, H as in eq. (30), and Statement is ∀ k ≥ 19, ∀ d, 0 ≤ (H k).coeff d. The proof is
`sorry`. It compiles in probe mode. Nothing was submitted.

## Prior-art search
cloud/prior.py found two open issues in the-omega-institute/trureturing (#12778, "Settle Han–Xiong
H_k numerator positivity Conjecture 6.5", and #20130), seen only as titles and open status (API
rate-limited). I could not see any resolution in the local clone of that repository. It also found
a VibeMathed tracker entry, "Han-Xiong Integer Trace Conjecture (partial)", and an unidentified
"aim/rj" mention. Web search found only the paper and Ono, arXiv:2608.00323 (seen as a search
extract), with no proof of Conjecture 6.5. Zenodo, the Palomar registry and Semantic Scholar
were blocked and NOT searched.

## References
* G.-N. Han, H. Xiong, arXiv:2606.01919.
* K. Ono, On a conjecture of Han and Xiong for fractional Gaussian binomial coefficients, arXiv:2608.00323.

---

## Second agent: counterexample search and a per-l reduction

### Combinatorial form
Expand (q^{r+1};q)_k = sum_s (-1)^s q^{s(s+1)/2 + rs}[k;s]. Then q^{j(j+1)/2}[k;j] = sum over j-subsets
S of [k] of q^{sum S}, so

  [q^d] H_k = #{S ⊆ [k] : |S| = 2m >= 2, sum S + m = d} - #{S ⊆ [k] : |S| = 4l >= 4, sum S + l = d}.

Write O_m = q^{2m(m+1)}[k;2m] (m odd), A_{2l} = q^{8l^2+4l}[k;4l] and B_l = q^{8l^2+3l}[k;4l] = q^{-l}A_{2l}.
Then H_k = sum_{m odd} O_m - sum_l (B_l - A_{2l}).

### Why a counterexample is implausible (heuristic, not a proof)
In the bulk of the degree range, for fixed d the subset size j = |S| has a smooth distribution of width
about sqrt(k). So the sizes j ≡ 0 (mod 4) carry about half of the even sizes, and the ratio B_d/A_d tends to 1/2.
That matches the observed value of about 0.5 in the middle. Near the bottom (degree d fixed, k → ∞) the
coefficients stabilize to those of the limit series. Near the top they stabilize in each residue class of k mod 4,
by complementation S → [k]\S. Both ends were checked over very long ranges (k <= 900, all degrees), with
the worst ratio 64/69 at d = 27. I found no regime where the ratio could drift above 1. I did not search beyond
k = 900.

### Reduction lemma (rigorous, elementary)
Let L = floor(k/4) and O_m := 0 if 2m > k. Define, for 1 <= l <= L,

  T_l := w_lo(l) O_{2l-1} + w_hi(l) O_{2l+1} - (B_l - A_{2l}),
  w_lo(1) = 1, w_lo(l) = 1/2 (l >= 2), w_hi(L) = 1, w_hi(l) = 1/2 (l < L).

Each odd m is used with total weight <= 1: m = 1 only by l = 1 (weight 1). m = 2l+1 with 1 <= l < L is used by l
(weight 1/2) and by l+1 (weight 1/2). m = 2L+1 is used only by L (weight 1). Larger odd m are not used. Hence

  H_k = sum_{l=1}^{L} T_l + (nonnegative combination of the odd terms O_m),

so **if T_l >=_q 0 for every 1 <= l <= L, then H_k >=_q 0.** Each T_l involves only three neighbouring
q-binomials [k;4l-2], [k;4l], [k;4l+2].

### Computation (split.py, exact rational arithmetic; output split100.out)
* For every 23 <= k <= 100 and every 1 <= l <= floor(k/4), T_l >=_q 0. So for these k, H_k >= 0 holds
  "locally in l".
* The worst ratio (B_l - A_{2l})_d / (w_lo O_{2l-1} + w_hi O_{2l+1})_d is 20/27 = 0.7407 at l = 1, d = 27 for
  all 27 <= k <= 100. For 2 <= l <= L-1 the worst is 0.4443 (at l = 2, d = 99) for large k. Equality (ratio 1)
  occurs only for l = L when k = 4L (k = 24, 28). This is still allowed, and it could be relaxed by moving
  weight from l = L-1.
* For k = 19..22 the per-l scheme fails at l = 1 (and at l = 5 for k = 20), although H_k >= 0. These k are
  covered by the exact check.

### What this changes and what remains
The conjecture for k >= 23 is reduced to a family of three-term inequalities

  q^{8l^2+3l}(1-q^l)[k;4l] <=_q w_lo q^{8l^2-4l}[k;4l-2] + w_hi q^{8l^2+12l+4}[k;4l+2],

with margin (ratio <= 0.75 at l = 1 and <= 0.45 for interior l, on the tested range). The numerator
(1-q^l)[k;4l] is the l-step difference of the rank sequence of the box L(4l, k-4l). Its positive part lives
below the middle rank. The obstacle to a full proof is the same as before: no explicit symmetric chain
decomposition or injection is known for general boxes L(4l, k-4l). A proof for fixed l (for example l = 1,
which uses partitions into at most 4, 2 and 6 parts) looks feasible but laborious. A proof uniform in l is
what remains open. I did not prove the conjecture, and I did not find a counterexample.
