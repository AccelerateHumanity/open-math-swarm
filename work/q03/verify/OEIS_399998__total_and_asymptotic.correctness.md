# Correctness check: OeisA399998.total_and_asymptotic (partial claim)

Verdict: **not refuted** as a partial, conditional claim. The target remains open: the bound on E is unproved.

## Statement
Read in `/root/lab/fc/FormalConjectures/OEIS/399998.lean`. `a n = none` from the first failed lookup on; the target is
totality plus a(n) ~ 2^(1/4) sqrt n, equivalent to totality plus R(n) -> sqrt 2. If R has no limit, the target is false.

## Proof steps checked by hand
- Identity (*): follows from S(a(T)+1) = S(a(T)) + F(a(n+1)). Also checked by own Python code for n < 300000.
- Only possible limit is sqrt 2: correct for finite positive L. Each difference F(a(n))-F(a(n+1)) is o(sqrt n),
  the path has a(n) = O(sqrt n) vertices, so E(n) = o(n) and L^2 = 2.
- Lemma (i), (ii): correct.
- Step A: correct. a(n) >= 36000 follows from S(36000) <= 1.2508e9 < 1.29705e9. Losses 0.0031, 0.0006, 0.00015, ... sum below 0.0045;
  final bounds b >= 1.032, g <= 1.938. Cosmetic: for n in (Y_i, Y_{i+1}] the bound uses l_i and g_i, so the recursion should be written
  as a minimum over i <= j; the induction and the stated constants are unaffected.
- Step B: correct. Window conditions hold and R >= 1.5237.
- Step C: correct. Window ratios q_2 >= 7e7, q_3 >= 2e11, q_j >= 10^(3j+1) hold. The first step starts from a lower bound on R, so it loses
  only the 1/(1-t^-2) factor (0.0101), as stated. Total loss below 0.011 gives R >= 1.50 and R <= 1.34 on
  infinitely many windows, which implies the claimed 1.49 and 1.34.
- Totality remark: correct.

## Independent computation
Own streaming C program (ring buffer, exact integers for a, S, E), run to n = 3.18e11, about 245 times beyond the claim's range. No failed lookup.
- S(1024)=762576, S(3578272)=8393241924326, S(1.3e9)=1068630967866261470: all match.
- 1024 < n <= 1.3e9: R in [1.223796, 1.928979]; last n with R > 1.30 is 3578271. Both match. Table rows agree.
- The hypothesis |E| <= n/(ln n)^2 last fails at n = 26383721 for n <= 1.3e9, and holds at every n from 1.3e9 to 3.18e11.

| n up to | R range in block | max abs(E)(ln n)^2/n in block |
|---|---|---|
| 1.52e9 | 1.26057 - 1.26222 | 0.131 |
| 1.21e10 | 1.28717 - 1.29859 | 0.041 |
| 9.72e10 | 1.37368 - 1.38895 | 0.017 |
| 1.94e11 | 1.40135 - 1.41190 | 0.012 |
| 2.75e11 | 1.41186 - 1.42171 | 0.0102 |
| 3.18e11 | 1.42168 - 1.42551 | 0.0086 |

So R really does pass through sqrt 2 and keep rising, as the claim predicted from data below 1.3e9.
This is evidence, not proof.

## Error found (side remark only)
Section 4 puts the crossing of 1.4142 "near n = 2.5e11". The write-up's own predictor K^2/S(K) crosses at K = 545381, n = 2.10e11.
The computed R crosses in the block 1.94e11 - 2.75e11. Change to 2.1e11. Nothing depends on it.

## Not checked
- The E bound for all n: unproved, and stated as such. Without it there is no disproof.
- Prior art and the cited sources: outside this lens; none of the web pages or the Lean4Human README was opened by me.
- Values of R near 1e14 and 1e18 are only extrapolations, conditional on E staying small.

Scripts: `/home/user/open-math-swarm/work/q03/scratch/verify/` `ref_399998.c` (output `ref_399998.out`), `s.py`, `const_399998.py`, `cross.c`.
`const_399998.py` charges Step C's first step the larger loss of the opposite case, so it prints 1.4894/1.3428; the hand check with the right case gives 1.50/1.34.
