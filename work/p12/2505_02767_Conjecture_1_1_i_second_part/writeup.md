# Counterexamples to the second assertion of Conjecture 1.1(i) of arXiv:2505.02767

**Source.** Z.-W. Sun, *A family of polynomials and related congruences and series*, arXiv:2505.02767v4, Conjecture 1.1(i), second sentence.

**Definition (paper).** A sequence (P_n(q))_{n>=0} of polynomials with integer coefficients is q-log-convex if for each positive integer n all coefficients of P_{n-1}(q) P_{n+1}(q) - P_n(q)^2 are nonnegative.

**Statement.** For each integer m >= 2, the sequence P_n(q) = sum_{k=0}^n C(n+k,k)^m q^k (n >= 0) is q-log-convex.

**Verdict.** False as stated. It fails for every m >= 4, already at n = 23. The cases m = 2 and m = 3 are not settled here.

## The q^2 coefficient

For n >= 3 the polynomials P_{n-1}, P_n, P_{n+1} all contain q^0, q^1, q^2, with coefficients 1, (r+1)^m, C(r+2,2)^m in P_r. With N = n+1, the coefficient of q^2 in P_{n-1}P_{n+1} - P_n^2 is

    c(n,m) = (N(N-1)/2)^m + ((N+1)(N+2)/2)^m - 2 (N(N+1)/2)^m + (N^2-1)^m - N^(2m).

## Theorem 1. For every m >= 4 the q^2 coefficient of P_22 P_24 - P_23^2 is negative.

Here N = 24 and

    c(23,m) = A_m - B_m,   A_m = 276^m + 325^m - 2*300^m,   B_m = 576^m - 575^m.

*m = 4.* The coefficients of q^0, q^1, q^2 are
1, 279841, 5802782976 in P_22; 1, 331776, 8100000000 in P_23; 1, 390625, 11156640625 in P_24. So

    c(23,4) = 5802782976 + 11156640625 + 279841*390625 - 2*8100000000 - 331776^2 = -2999950 < 0.

This alone disproves the conjecture.

*m >= 5.* We show by induction that (a) 50*300^m <= 251 B_m and (b) A_m < B_m.

For m = 5, 251 B_5 - 50*300^5 = 16165682856251 > 0 and A_5 - B_5 = -180992551500 < 0.

Suppose (a) and (b) hold for m. Since B_{m+1} = 576 B_m + 575^m >= 576 B_m, multiplying (a) by 300 gives (a) for m+1. Also

    A_{m+1} = 325 A_m - 49*276^m + 50*300^m <= 325 A_m + 251 B_m < 576 B_m <= B_{m+1},

which is (b) for m+1. (The identity holds because 276 - 325 = -49 and -2*300 + 2*325 = 50.) QED

## Theorem 2. For each fixed m >= 4, the q^2 coefficient is negative for all sufficiently large n. For m = 4 it is negative exactly for n >= 23, among n >= 3.

(N(N+1)/2)^m is a polynomial in N of degree 2m with leading coefficient 2^(-m), and the first three terms of c(n,m) are its second central difference, so their sum is 2m(2m-1) 2^(-m) N^(2m-2) + O(N^(2m-3)). Also (N^2-1)^m - N^(2m) = -m N^(2m-2) + O(N^(2m-4)). Hence

    c(n,m) = m ( (2m-1)/2^(m-1) - 1 ) N^(2m-2) + O(N^(2m-3)).

The bracket is negative for m >= 4, because 7 < 8 at m = 4 and each step in m adds 2 to the left of 2m-1 < 2^(m-1) and doubles the right. For m = 2, 3 the bracket is positive (1/2 and 1/4), so this coefficient gives no asymptotic obstruction there.

For m = 4, with N = 24 + t,

    8 c(n,4) = -(4t^6 + 492t^5 + 24272t^4 + 601932t^3 + 7562500t^2 + 39939984t + 23999600),

which is negative for all t >= 0. For 3 <= n <= 22 the value is nonnegative by direct computation. QED

## Computations

`verify.py` and `verify2.py` in this folder use exact integer arithmetic (`verify2.py` needs sympy).

- They multiply out the full polynomials and confirm the values above. For m = 4 no coefficient of any degree is negative for 1 <= n <= 22.
- For m = 4,...,12 the first n at which some coefficient is negative is 23, 7, 5, 4, 4, 4, 4, 3, 3.
- For m = 2 and m = 3 no coefficient is negative for 1 <= n <= 250. This is evidence, not proof.

## Lean

`solution.lean` proves the negation of the statement, and also Theorem 1 (`coeff_two_neg`, `not_qLogConvex`: failure for every m >= 4). Theorem 2 is not formalized.

## What remains open or uncertain

- The cases m = 2 and m = 3.
- The other assertions of Conjecture 1.1: sum_k C(n,k)^3 q^k for n >= 8, and part (ii). Nothing here bears on them.
- Prior art: web searches found no earlier proof or counterexample. The one tracker entry for this paper (lefttosolve2/open-math-agents, pull request 66605) was read; it formalizes Theorem 1.1(i) and an identity of (1.5), not this conjecture. GitHub issue search was rate-limited, and Zenodo, the Palomar registry and Semantic Scholar could not be reached, so they were not searched.

## References

1. Z.-W. Sun, *A family of polynomials and related congruences and series*, arXiv:2505.02767.
