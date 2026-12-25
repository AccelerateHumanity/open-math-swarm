# The order table for (a,-1)-Fibonacci sequences: Conjecture 5.2 of Benfield and Lippard

**Source.** B. Benfield, O. Lippard, *Connecting Zeros in Pisano Periods to Prime Factors of
K-Fibonacci Numbers*, arXiv:2407.20048v2, Conjecture 5.2 and Table 8.

**Verdict.** False as printed (no restriction on a). True under the hypotheses of the paper's
Theorem 4.27, which the conjecture refers to. The exact set of valid a is determined.

## Statement

U_0 = 0, U_1 = 1, U_{n+2} = a U_{n+1} - U_n. For m > 1 let pi(m) be the least period mod m and
omega(m) the number of 0 <= n < pi(m) with m | U_n.

> Conjecture 5.2. "The multiplication table in Theorem 4.27 also applies to (a,b)-Fibonacci
> sequences when b = -1, in a slightly altered form": omega(lcm[m,n]) = 1 if
> omega(m) = omega(n) = 1, and 2 in the three other cases (Table 8).

The conjecture states no condition on a. Theorem 4.27, for b = +1, assumes "K odd, or K even and
m, n odd". It is not clear whether the authors meant to carry this over. Both readings are settled:

**Theorem.**
1. If a is odd, or if m and n are both odd, Table 8 holds.
2. If a is even and a is not 0 or 2, then m = 2, n = |a-1| violates Table 8:
   omega(2) = 1, omega(n) = 2, omega(2n) = 1.
3. Hence Table 8 holds for all m, n > 1 if and only if a is odd, a = 0 or a = 2.

Smallest nondegenerate example: a = 4, m = 2, n = 3. The sequence is 0, 1, 4, 15, 56, 209, 780, 2911, ...
- mod 2: 0,1 repeated; period 2, one zero, omega = 1.
- mod 3: 0,1,1,0,2,2 repeated; omega = 2.
- mod 6: 0,1,4,3,2,5 repeated; omega = 1, while Table 8 predicts 2.

## Proof

The map (x,y) -> (y, ay-x) is a bijection of (Z/m)^2, so the sequence is purely periodic, and
pi(m) | p iff U_p = 0 and U_{p+1} = 1 mod m. By CRT, pi(lcm[m,n]) = lcm[pi(m), pi(n)]. We use

- U_{n+k} = U_n U_{k+1} + U_{n+1} U_k - a U_n U_k and U_{n+k+1} = U_{n+1} U_{k+1} - U_n U_k,
- U_{n+1}^2 - a U_{n+1} U_n + U_n^2 = 1.

**Step 1.** *If m | U_z then pi(m) | 2z.* The formulas give U_{2z} = 0 and
U_{2z+1} = U_{z+1}^2 = 1 mod m. So a zero 0 <= z < pi(m) is 0 or pi(m)/2. Therefore omega(m) is 1 or 2,
and omega(m) = 2 iff pi(m) = 2k with m | U_k. In particular pi(m) odd implies omega(m) = 1.

**Step 2.** *If a or m is odd, then omega(m) = 1 iff pi(m) is odd.* Suppose pi(m) = 2k. Put x = U_k,
y = U_{k+1}. Modulo m, U_{2k} = 0 gives A := x(2y - ax) = 0, and U_{2k+1} = 1 gives
B := y^2 - x^2 - 1 = 0. With y^2 - axy + x^2 = 1 one checks

    2x = yA - xB,      ax = xA + (y - ax)B.

So m | 2U_k and m | aU_k. If a or m is odd, m | U_k, and omega(m) = 2 by Step 1.

**Part 1.** Let L = lcm[m,n]. In case 1 either a is odd or m, n, L are all odd, so Step 2 applies to
all three moduli. pi(L) = lcm[pi(m), pi(n)] is odd iff pi(m) and pi(n) both are. So omega(L) = 1 iff
omega(m) = omega(n) = 1; otherwise omega(L) = 2 by Step 1.

**Part 2.** Let a be even, not 0 or 2, and n = |a-1|, which is odd and at least 3.
- U_2 = a and U_3 = a^2-1 give pi(2) | 2.
- U_6 = a(a-1)(a+1)(a^2-3) and U_7 - 1 = (a-1)(a+1)(a^4-4a^2+2) give pi(n) | 6.
- pi(n) does not divide 2, since U_2 = a = 1 mod n. It does not divide 3, since
  U_4 = a^3-2a = -1 mod n and n does not divide 2. So pi(n) = 6. As n | U_3 = (a-1)(a+1), omega(n) = 2.
- For M = 2 and M = 2n we have pi(M) | 6. If omega(M) = 2, then pi(M) = 2k with k | 3 and U_k even.
  But U_1 = 1 and U_3 = a^2-1 are odd. So omega(2) = omega(2n) = 1.

**Part 3.** For a = 2, U_n = n, so pi(m) = m and omega(m) = 1 always. For a = 0 the sequence is
0,1,0,-1 repeated, so omega(2) = 1 and omega(m) = 2 for m > 2; lcm[m,n] = 2 only for m = n = 2. The table
holds in both cases. The rest is parts 1 and 2. QED

## Remark on a = -2

The paper says omega(m) = 1 for all m > 1 when a = -2 (also in Conjecture 5.3(i)). By part 2 with
a = -2, omega(3) = 2: the sequence 0,1,-2,3,-4,5,... mod 3 is 0,1,1,0,2,2 repeated. So this claim is
incorrect, and a = -2 is a counterexample to Table 8 as well.

## Verification

- `solution.lean`: `solution : ¬ Statement` (the printed form), and, in the same file, `table_of_odd`
  (part 1), `counterexample` (part 2) and `table_iff` (part 3).
- `check.py`: direct count from the definitions for -15 <= a <= 15 and 2 <= m, n < 60. It asserts the
  three parts and Step 2. All assertions pass.

## Prior art and uncertainty

A tracker lookup made when the problem was selected found work on other statements of this paper
(Conjectures 4.33 and 5.3, Question 4.34) and nothing on Conjecture 5.2. The repeat of that lookup for
this write-up did not complete, so there was no fresh search. The journal version (Fibonacci Quarterly
63, 2025) was not read; it may state the conjecture differently. The mathematics is elementary, and
earlier independent proofs may exist.

## References

- B. Benfield, O. Lippard, arXiv:2407.20048.
- M. Renault, results on period, rank and order of (a,b)-Fibonacci sequences, as cited there.
