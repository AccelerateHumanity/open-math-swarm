# Referee report (correctness): Erdos1131.erdos_1131.parts.i, partial claim

Verdict: NOT REFUTED. The partial claims hold. They do not resolve part i, and the write-up says so.

Own code (nothing reused): work/q07/scratch/verify/e1131/ (alg.py, bb.cpp, num.py).

## Checked by hand
- Formal statement: matches the functional used; M 0 = 0, M 1 = 2. The target asks for one function of all n; that is not given.
- Item 1: affine stretching argument, strictness, use of Fejer's bound 2-2/(2n-1) < 2, and blow-up of tr K^{-1} at coinciding nodes are correct.
- Inequality tr K^{-1} >= 2 tr B - tr(B^2 K), Bernstein bounds, second-order Taylor bound, Hessian formula 2tr(R Gi R Gj R) - tr(R^2 Gij), symmetry reductions: correct.
- Local convexity on a reflection-invariant cube, with everything outside excluded, gives a unique symmetric minimizer: correct.
- Galois part: irreducible mod p; Frobenius power is a 17-cycle (degree 20) or a 23-cycle (degree 27); primitivity; Jordan (17 <= 17, 23 <= 24); simple factor plus constant leading coefficient gives p in Q(s); maximal point stabilizer; y irrational because another real conjugate gives a different value: correct.

## Recomputed
- n=3: I - 8/5 = 4a^2(9-a^2)/(15(1-a^2)^2).
- n=4, 5: the stated node equations and value polynomials, by exact resultants. Values 1.71075810740114, 1.77260933995372. The n=4 two-variable resultant has only the roots 0 and +-0.430664711410 in (-1,1); b=0 is impossible since x(x-1)(7x-5)+2 > 0 on (0,1).
- Branch and bound with outward-rounded interval arithmetic in C++ (cos/sin from libm widened by 4e-16), which removes the "not directed rounding" caveat up to libm accuracy and correctness of this code:

| n | cube half-width | boxes outside (all above I* + 1e-9) | Hessian boxes (all positive definite) |
|---|---|---|---|
| 4 | 0.004 | 337 | 7 |
| 5 | 0.004 | 3707 | 127 |
| 6 | 0.004 | 52898 | 8191 |
| 7 | 0.003 | 880237 | 502203 |

- n=6, 7 elimination by a different derivation (trace over the conjugates of u=x^2). The factors of degree 20 and 27 are simple; irreducible mod 103 and mod 29. Cycle types: (1,2,17) mod 197 for n=6, (2,2,23) mod 113 for n=7; both also give the required prime cycles.
  s = 0.636826841260518, 0.874789395073943; values 1.81236730468662278094, 1.84016479231545596813.
  Conjugate values -0.19153197..., 1.76832518....
- Uncertified values n=8, 9, 10 in the write-up agree with my random-start minimization.
- c* = Gamma(1/4)^4/(16 pi^2) = 1.0942198..., as in the abstract and Theorem 1.4 of arXiv:2612.04889v2 (abstract and introduction read; proof not checked).

## Remarks (not flaws)
- "No formula in radicals for all n" excludes only formulas whose value at every n is a radical expression over Q; special functions or roots of explicit polynomials stay possible. The write-up states this.
- Results for n=5, 6, 7 remain computer-assisted.
- Not opened: Brutman-Toledano 1997, Szabados 1966, ESVV 1994, erdosproblems.com, Zenodo, Palomar. By the introduction of arXiv:2612.04889, Brutman-Toledano computed the minima numerically with high precision, so the decimal values of the small cases are likely in that paper. This report makes no priority statement.
