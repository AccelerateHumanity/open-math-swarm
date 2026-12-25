# Verification (correctness lens): Erdos1143.erdos_1143, partial claim extremal(alpha,u) >= u^{6/11}

Verdict: not refuted. The argument holds.

## Formal statement
- k = floor(alpha * M) with M = max P and alpha >= 3. Since 3M is an integer and is at most alpha*M, k >= 3M.
- `multiples P a k` is the set of x in (a, a+k] that some p in P divides.
- `F` takes the inf over every a in N, including a = 0.
- `extremal` takes the inf over nonempty sets of u primes. For u >= 1 this set is nonempty.
- A uniform lower bound on |multiples P a k| therefore passes to F and then to extremal. The bound u^{6/11} is a lower bound only. The Θ-target stays open, which matches the claim being labelled partial.

## Reduction
- Each p in P has p <= M <= k/3. Take x_p = (floor(a/p)+1)p, so x_p <= a+p. Then x_p + 2p <= a+3p <= a+k, so x_p, x_p+p and x_p+2p all lie in S.
- Let G = {(x_p, x_p+2p) : p in P}, a subset of S x S. The differences -2p are distinct for distinct primes, so #G = u, and (10) of the paper holds with nothing removed.
- The sums are 2(x_p+p), which lie in 2·S, so #C <= N. Also #A = #B = N.

## Katz–Tao, Theorem 1.1, bound (4)
I read the arXiv text, math/9906097v3, in full (Sections 1 to 3).
- The hypotheses hold in any abelian group, and Z is one. The statement has no implicit constant.
- Lemma 2.1 is exact: the factor 2^{-n} is removed by the tensor-power trick.
- I rechecked the arithmetic of Section 3:
  - #V >= #G^2/N.
  - #S >= #V^4/(N^2 · N^2 · N^2).
  - The map g : S -> V × A × B is injective. I rederived this myself: a3 - b'3 = a2 - b3 + b0 - b'0.
  - So #S <= N^2 #V, hence #V^3 <= N^8, hence #G <= N^{11/6}.
- Therefore u <= N^{11/6}, so N >= u^{6/11}.

## Computation
Script: /home/user/open-math-swarm/work/q07/scratch/verify/v1143.py (my own code). It ran 3000 random instances with u up to 60, primes below 3000, alpha in {3, 3.0001, 3.5, 4, pi}, and random a. In each instance it checked:
- k >= 3M;
- the three multiples lie in S;
- the u differences are distinct;
- the sums number at most N;
- u <= N^{11/6}.

All checks passed. This is only a sanity check: random sets are far from extremal.

## Caveats
- "Improving 2 sqrt(u)" holds only asymptotically. For small u, 2 sqrt(u) is larger than u^{6/11}; the crossover is near u ≈ 4^{11}. The true bound is the max of the two.
- I did not check the "limits of the method" remarks (Lemm) or the Ruzsa upper bound; they are not part of the claim.

## Sources
- Read in full: arXiv math/9906097v3.
- Seen only through a web search, which found nothing on problem 1143: erdosproblems.com.
- Not opened: issue 1976, PR 6007, the Plasma wiki, arXiv:math/0102135, arXiv:1404.3745.
- The sources I reached show no earlier statement of this bound. That does not show it is new.
