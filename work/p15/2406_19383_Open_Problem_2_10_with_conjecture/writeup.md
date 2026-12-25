# Transience of the supercritical generalized elephant random walk

**Source.** K. Maulik, P. Roy, T. Sadhukhan, *Asymptotic Properties of Generalized Elephant Random Walks*,
arXiv:2406.19383v2, Open Problem 2.10 (with conjecture).

**Verdict.** The conjecture is true. Complete proof below, checked in Lean
(`solution.lean`, id `own_arXiv_2406_19383_Open_Problem_2_10_con_ee3e65d1`; axioms propext, Classical.choice, Quot.sound).

**How new this is.** The main idea is not new. Menshikov and Volkov (*Urn-related random walk with drift
rho x^alpha / t^beta*, Electron. J. Probab. 2008, arXiv:0711.2373), Theorem 1(i) and Corollary 1(ii), prove
transience of processes on R+ whose drift is at least rho X_t/t with rho > 1/2 whenever X_t >= a, using the
function t/X_t^2. The conjecture appears to follow from that theorem by a short localization: S_n/n -> 0, so from
some random time on the walk agrees with one whose h is replaced by a linear function outside a neighbourhood of 1/2
(when h is not symmetric, |S_n| alone is not Markov, a minor point). We only sketch that route.
arXiv:2406.19383 cites the paper of Menshikov and Volkov, but only for the link with urns; we found no
place where the conjecture is stated as settled. The proof below is self-contained, uses the bounded variant
n/(Bn+s^2) of their function, and needs neither the localization nor S_n/n -> 0.

## Statement

p, q in (0,1), f:[0,1]->[0,1], h(x) = (1-p)+(2p-1)f(x). S_0 = 0, S_n = X_1+...+X_n, X_i = +-1, P(X_1=1)=q and, for
n>=1, P(X_{n+1}=1 | X_1..X_n) = h(V_n/n), V_n = #{i<=n : X_i=1}. Assume that 1/2 is the unique fixed point of h in
(0,1), that sup_C (y-1/2)(h(y)-y) < 0 for every closed C in (0,1)\{1/2}, that h is differentiable around 1/2 and that
h'(1/2) > 1/2. **Then almost surely S_n = 0 for only finitely many n.**

The proof uses only: 0 <= h <= 1, h(1/2) = 1/2, and h'(1/2) > 1/2 exists. Uniqueness of the fixed point, the
downcrossing condition and differentiability away from 1/2 are not needed (the conclusion "finitely many zeros"
holds without them). The case h'(1/2) = 1 is included.

## Proof

Choose 1/2 < a < h'(1/2) and d > 0 with (h(y)-1/2)(y-1/2) >= a (y-1/2)^2 for |y-1/2| < d. Put
B = max(1, 4/(2a-1)) and U(n,s) = n/(Bn+s^2), so 0 <= U <= 1/B <= 1 and, for n>=1, U(n,s) = 1/B iff s = 0.
Given S_n = s, V_n/n = (1+s/n)/2; let m = 2h(V_n/n)-1 be the conditional mean of X_{n+1}. If |s| < dn, then
n s m >= a s^2.

**Step 1 (|s| < dn, n >= B+1).** Let t = s^2, D = Bn+t, P = B(n+1)+(s+1)^2, Q = B(n+1)+(s-1)^2. Then
E U(n+1,S_{n+1}) = (n+1)(D+B+1-2sm)/(PQ), and expanding gives the identity

    n P Q - B n^2 - (n+1) D (D+B+1-2sm)
      = [2sm D(n+1) - 2a t D] + (2a-1) t^2 + n t ((2a-1)B - 4) + t (n-B-1) + n(B+1).

Every term on the right is >= 0 (the first since sm >= 0 and (n+1)sm >= a t). Dividing by DPQ,

    E U(n+1,S_{n+1}) <= U(n,s) - B n^2/(DPQ).

If also t <= Bn, then D <= 2Bn and P, Q <= 6Bn, so the decrease is at least c/n with c = 1/(72 B^2).

**Step 2 (dn <= |s| <= n, n >= 1).** For either value of X_{n+1}, writing P for the new denominator,
(n+1)D - nP <= (B+3)n^2, D >= d^2 n^2 and P >= d^2 n^2/2. So U(n+1,S_{n+1}) <= U(n,s) + C/n^2, C = 2(B+3)/d^4,
whatever h is there.

**Step 3.** Take N > max(B+1, B/d^2 + 1). For n >= N, t <= Bn forces |s| < dn, so with r_n = (c/n) 1{S_n^2 <= Bn}
and e_n = C/n^2,

    E[U(n+1,S_{n+1}) | X_1..X_n] <= U(n,S_n) - r_n + e_n.

For n < N put r_n = 0, e_n = 1 + C/n^2 (C/0^2 read as 0); the inequality holds as U <= 1. Now
M_n = U(n,S_n) + sum_{k<n} r_k - sum_{k<n} e_k is a supermartingale bounded below, since sum e_k < oo; so it converges
a.s. The inequality remains true with r = 0, so U(n,S_n) - sum_{k<n} e_k also converges a.s. Hence almost surely
**U(n,S_n) converges and sum r_k < oo.**

**Step 4.** On this event suppose S_n = 0 infinitely often. Then U(n,S_n) = 1/B infinitely often, so the limit is
1/B, so eventually U(n,S_n) > 1/(2B), that is S_n^2 < Bn. Then r_n = c/n for all large n and sum r_n = oo, a
contradiction. QED

## Checks

- `solution.lean`: the whole proof, with the law of the walk stated through conditional probabilities given
  sigma(X_1..X_n). Closed sets C are taken closed in R, which asks less of h than relatively closed sets.
  All hypotheses of the paper are in the statement, including those the proof does not use.
  That such walks exist (Ionescu-Tulcea) is standard and is not proved in the file; the hypotheses on f are met,
  for example, by f(x) = x, p = 7/8.
- `sim.py`: the inequality of Step 3 holds at every grid point tested for an asymmetric h that is discontinuous away
  from 1/2. In a simulation (4000 walks, 10^5 steps) the fraction with a zero after time 10, 100, 1000, 10^4, 5*10^4 is
  0.269, 0.142, 0.071, 0.029, 0.013 for slope 0.8, against 0.908, 0.846, 0.742, 0.562, 0.324 for slope 0.3.

## What was not checked

Zenodo, the Palomar registry and Semantic Scholar (citing papers) could not be opened. GitHub search answered for the
arXiv number and for "generalized elephant random walk" (nothing found); the other two phrasings hit the rate limit.
Web searches gave extracts only; no proof of the conjecture was seen.

## References

- K. Maulik, P. Roy, T. Sadhukhan, arXiv:2406.19383v2.
- M. Menshikov, S. Volkov, arXiv:0711.2373, Electron. J. Probab. (2008).
- N. P. N. Ngoc, arXiv:2609.06641 (transience for the different two-memory-channel walk).
