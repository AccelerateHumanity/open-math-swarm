# Conjecture 3 of "A note on cube-free problems" is false for every d >= 5 and true for d <= 4

**Source.** Y. Meng, *A note on cube-free problems*, arXiv:2311.12318v2, Conjecture 3 (journal version: *On cube-free problems*, Electron. J. Combin. 33(1) (2026), P1.16).

**Statement.** Let d | N and let A be a {x, 2x, ..., (d-1)x}-free subset of Z_N (no x in Z_N has x, 2x, ..., (d-1)x all in A). Then |A| <= (d-1)N/d. We take d >= 2, so that the pattern is nonempty.

**Verdict: disproved.** In fact, for d >= 2:

> **Theorem.** The bound holds for all N divisible by d if and only if d <= 4. For each d >= 5 there is a multiple M of d such that the bound fails for every positive multiple N of M.

The paper proves the bound when N is a prime power and when d is the smallest prime factor of N; neither case conflicts with the counterexamples. **Conjecture 2 of the paper (d-cube-free sets) is not refuted**: Conjecture 3 implies it, but not conversely, and the sets below are not claimed to be d-cube-free.

Convention: some progressions x, 2x, ... have repeated terms or x = 0. The counterexamples below meet the condition for *all* x, degenerate ones included, so they are counterexamples under either reading.

## Reformulation

Let H be the complement of A. Then A is free iff H meets {x, 2x, ..., (d-1)x} for every x; call such an H *hitting*. The bound says |H| >= N/d.

## Smallest example checked by hand: d = 5, N = 40

H = {0,4,8,12,20,28,36} has 7 < 8 elements, so |A| = 33 > 32. Write x = 2^a u with u odd (0 lies in H).
If a <= 2, then 2^(2-a) x is 4 times an odd number, so it is congruent mod 40 to one of 4, 12, 20, 28, 36.
If a >= 3, then x is a multiple of 8, i.e. 0, 8, 16, 24 or 32, and 8 = 1*8 = 3*16 = 2*24 = 4*32 mod 40.

## Counterexamples for all d >= 5

Put v = v_2(n), w = v_3(n) (infinite for n = 0). Let k >= 1 be such that 2^(k+1) < d <= 2^(k+2), and put m = k+2, q = 2^m >= 8, so q/2 < d <= q. All conditions below depend only on divisibility of n by divisors of N, so they are well defined on Z_N.

**Case 1: d <= 3q/4.** Let N be a multiple of 2^(2m-1) d and H = {n : v = m-1 or v >= 2m-1}.

*Hitting.* The multipliers 1, 2, ..., 2^(m-1) are at most d-1, since 2^(m-1) = q/2 < d. If v(x) <= m-1, one of them brings v to m-1. If v(x) >= m, multiplying by 2^(m-1) gives v >= 2m-1.

*Size.* |H|/N = 1/q + 2/q^2, and 1/q + 2/q^2 < 4/(3q) <= 1/d because q > 6.

**Case 2: 3q/4 < d <= q.** Let N be a multiple of 9 * 2^(3m) * d and let H consist of the n with

- w = 0 and (v = m, or v = 2m, or v >= 3m);
- w = 1 and (v = m-2, or v = 2m-1, or v >= 3m-1);
- w >= 2 and (v = m-1, or v = 2m-1, or v >= 3m-1).

*Hitting.* The multipliers 2^i (0 <= i <= m-1) and 3*2^i (0 <= i <= m-2) are at most d-1, because 3*2^(m-2) = 3q/4 < d. Let a = v(x).

- w = 0. If a = 0, then 3*2^(m-2) x has w = 1, v = m-2. If 1 <= a <= m, reach v = m. If m < a <= 2m, reach v = 2m. If a > 2m, multiplying by 2^(m-1) gives v >= 3m.
- w = 1. If a <= m-2, reach v = m-2. If a = m-1, then 3x has w >= 2, v = m-1. If m <= a <= 2m-1, reach v = 2m-1. If a >= 2m, multiplying by 2^(m-1) gives v >= 3m-1.
- w >= 2. If a <= m-1, reach v = m-1. If m <= a <= 2m-1, reach v = 2m-1. If a >= 2m, multiplying by 2^(m-1) gives v >= 3m-1.

*Size.* The classes w = 0, w = 1, w >= 2 have densities 2/3, 2/9, 1/9, independently of v. Hence

|H|/N = (2/3)(1/(2q) + 1/(2q^2) + 1/q^3) + (2/9)(2/q + 1/q^2 + 2/q^3) + (1/9)(1/q + 1/q^2 + 2/q^3) = (1/q) (8/9 + 2/(3q) + 4/(3q^2)).

The bracket decreases in q and equals 143/144 at q = 8. So |H| < N/q <= N/d. QED

Case 1 alone, repeated periodically (v = m-1 mod m), has limiting density 1/(q-1), so it handles exactly the d <= q-2. The prime 3 is needed only for d = q-1 and d = q.

## The bound is true for d <= 4

**d = 2.** The condition says that A is empty.

**Doubling inequality.** For h >= 0 on Z_N, sum_x h(2x) <= 2 sum_x h(x), since each y has at most two halves.

**d = 3.** (Already in the paper.) With h the indicator of H, N <= sum_x (h(x) + h(2x)) <= 3|H|.

**d = 4.** We show |H| >= N/4 for *every* N >= 1 (4 | N is not needed), by strong induction on N, whenever H meets every {x, 2x, 3x} in Z_N.

- *3 does not divide N.* Multiplication by 3 permutes Z_N, so N <= sum (h(x) + h(2x) + h(3x)) <= |H| + 2|H| + |H|.
- *N = 3M.* Let H_0 be the part of H outside 3Z_N and H_1 = H ∩ 3Z_N. Sum h(x) + h(2x) + h(3x) >= 1 over the 2M elements x outside 3Z_N. The first two terms give at most 3|H_0| by the doubling inequality, because 2x is again outside 3Z_N. The third gives sum over all x of h(3x), which is 3|H_1|, minus R, where R is the sum of h(3x) over x in 3Z_N. So 2M <= 3|H| - R.
  - *3 | M, M = 3L.* The map x -> 3x from 3Z_N to 9Z_N is 3-to-1, so R = 3|H ∩ 9Z_N|. The subgroup 9Z_N is a copy of Z_L in which H is hitting, so by induction |H ∩ 9Z_N| >= L/4. Hence 3|H| >= 6L + 3L/4, i.e. |H| >= 9L/4 = N/4.
  - *3 does not divide M.* The map x -> 3x permutes 3Z_N, a copy of Z_M, so R = |H_1|, and |H_1| >= M/4 by the first case. Hence 3|H| >= 2M + M/4, i.e. |H| >= 3M/4 = N/4. QED

The constant 1/4 cannot be improved: for N = 4*9^j the set H = {n : v_3(n) odd, or 9^j | n} meets every {x, 2x, 3x} (if v_3(x) is even and less than 2j, then 3x is in H) and has N/4 + 3 elements, so its density tends to 1/4. (Corrected after review: an earlier version named H = 4Z_N, which misses {1,2,3}. This remark is not part of the Lean file.)

## Verification

**Lean 4.** `solution.lean` proves `solution : ¬ Statement`, and also `counterexamples` (all d >= 5, every multiple of M), `bound_three`, `bound_four`, and the full answer `boundFor_iff : 2 ≤ d → (BoundFor d ↔ d ≤ 4)`. The checker accepted it (id own_arXiv_2311_12318_Conjecture_3_4c0914cb) with only the standard axioms propext, Classical.choice, Quot.sound.

**Numerical.** `verify.py` checks, by direct enumeration, the d = 5, N = 40 set and the general construction for every d = 5, ..., 16 (for example d = 8, N = 36864: |H| = 4576 < 4608). With an integer-programming solver (OR-Tools CP-SAT) it also computes minimum hitting sets. For d = 4 the minimum is at least N/4 for all N <= 48 except N = 46 and 47, where the solver ran out of time without deciding (the proof covers them). For d = 5 the minima at N = 5, 10, ..., 40 are 2, 3, 4, 5, 7, 7, 10, 7, so according to the solver N = 40 is the smallest counterexample for d = 5 (with x = 0 included in the condition).

## Prior art and what remains uncertain

- The tracker entries found for this paper (open-math-agents pull requests 15717, 11077, 32129, 194094) concern the d = 3 case. Pull requests 15717 and 32129 were opened afterwards: both prove only the known bound for 3-cube-free sets; 11077 and 194094 were not opened in that second check. Web searches found no earlier counterexample.
- arXiv:2611.23559 (3-cube-free sets in cyclic groups) was searched by keyword, and only d = 3 material turned up. arXiv:2612.11149 (density of sets without {n,2n,3n}) treats the interval {1,...,N}, a different normalization from the d = 4 case here.
- The full text of the journal version could not be opened; whether it still contains this conjecture was not checked. Its numbering is shifted relative to arXiv. Zenodo, Semantic Scholar and the Palomar registry could not be searched, and some GitHub searches were rate limited.
- Not addressed: the optimal density for d >= 5, the smallest counterexample N for each d >= 6, and Conjecture 2.

The d = 5, N = 40 counterexample came from an earlier scouting pass of this project; the general construction, the d = 4 proof and the formalization were done in this pass.

## References

1. Y. Meng, A note on cube-free problems, arXiv:2311.12318v2; On cube-free problems, Electron. J. Combin. 33(1) (2026), P1.16.
2. 3-Cube-Free Sets in Cyclic Groups, arXiv:2611.23559.
3. An exact formula for the density of sets without {n,2n,3n}, arXiv:2612.11149.
