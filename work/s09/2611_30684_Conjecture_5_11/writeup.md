# Conjecture 5.11 of arXiv:2611.30684 (Y. Cho): partial result

**Verdict: partial.** The conjecture is not settled. It is proved below for n <= 2, for all rectangles
lambda = (m^k, 0^(n-k)), and more generally whenever two "parity blocks" are rectangular. It is
verified by exact computer algebra well beyond the author's range, with no counterexample.

## Statement
p_0=1, p_{m+1} = x p_m - l_m p_{m-1}, with
l_m = (1+Aq^{m-1})(1+Cq^{m-1})(1-ACq^{m-2})[m]_q / ((1-ACq^{2m-3})(1-ACq^{2m-1})).
For lambda in Par_n put S(lambda) = {lambda_i+n-i}. The coefficient of the Schur polynomial 1 in
p_lambda(x_1..x_n) is c_lambda = det([x^{n-j}] p_{lambda_i+n-i}).
Conjecture 5.11: the minimal numerator of c_lambda has nonnegative integer coefficients up to one overall sign.
Source check: n <= 6, lambda_1 <= 6. (The brief agrees with the paper.)

## 1. Reduction to parity blocks
p_m has only powers of the parity of m. For e in {0,1} and a finite set U of a nonnegative integers let
E^e_U = det([x^{2j+e}] p_{2u+e}), u in U, 0 <= j < a (E = 1 if a = 0).
Then c_lambda = 0, or c_lambda = +-E^0_U E^1_V where U = {s/2 : s in S even}, V = {(s-1)/2 : s in S odd},
with |U| = ceil(n/2), |V| = floor(n/2).

**Lemma 1.** All E^e_U lie in Z[A,C,q][1/(1-ACq^i), i odd >= 1]. If f in this ring is nonzero and
f*prod_{i in I}(1-ACq^i) = +-N, N a polynomial with nonnegative coefficients, then N is, up to sign,
the minimal numerator of f. If this holds for f and g, it holds for fg, with N_f N_g.
*Proof.* First claim: the l_m, m >= 1, lie in the ring (for m = 1 the factor 1-ACq^{-1} cancels). Each
1-ACq^i is irreducible (of degree one in A, with coprime coefficients 1 and -Cq^i) and vanishes at A=C=q=1,
where N > 0. So N is coprime to the product, whose constant term is 1. The last claim applies this to N_f N_g. QED

Hence the conjecture follows from (and is checked through) the same statement for single blocks E^e_U.

## 2. Theorem
**Theorem.** Let U = {0,...,a+m-1} \ {k,...,k+m-1} with 0 <= k <= a-1, m >= 0 (the partition of U is the rectangle
(m^{a-k})). Then the minimal numerator of E^e_U has nonnegative integer coefficients up to sign.

*Proof.* If m = 0 then E = 1. Let m >= 1. Let nu_{n,k} be defined by x^n = sum_k nu_{n,k} p_k. We use three facts from the paper:
(F1) = (3.5): nu_{n,k}(A,Cq^2) = nu_{n,k}(A,C) - eta_k(A,C) nu_{n,k+2}(A,C), with eta_k independent of n;
(F2) tau_{n,k} = (ACq^{2k+1};q^2)_{(n-k)/2} nu_{n,k} is a polynomial;
(F3) = Theorem 3.2 and (3.7): tau_{n,k}(A,C) = tau_{n-1,k-1}(A,Cq^2) + [k+1](1+Aq^k)(1+C) tau_{n-1,k+1}(A,C).

*Step 1 (complementary minors).* P = ([x^{2j+e}]p_{2u+e}) and M = (nu_{2r+e,2c+e}), indices 0..a+m-1, are
mutually inverse and unitriangular. By Jacobi's identity for minors of an inverse,
E^e_U = +-det(nu_{2r+e,2c+e}), a <= r <= a+m-1, k <= c <= k+m-1.
The columns are consecutive; this is what the argument needs.

*Step 2 (shifts).* Put K = k+m-1. In column c replace C by Cq^{2(K-c)}. By (F1), applied K-c times, the new column c is
the old column c plus a combination, with coefficients independent of the row, of the old columns c+1,...,K. So the
determinant does not change.

*Step 3 (denominators).* With t = ACq^{2e+1}, (F2) gives
nu_{2r+e,2c+e}(A,Cq^{2(K-c)}) = tau_{2r+e,2c+e}(A,Cq^{2(K-c)}) (t;q^2)_{c+K} / (t;q^2)_{r+K},
because ACq^{2(2c+e)+1+2(K-c)} = t q^{2(c+K)} (if r < c both sides are 0). Row and column factors come out, so
E^e_U = +- N / D, N = det(tau_{2r+e,2c+e}(A,Cq^{2(K-c)})),
D = prod_{r=a}^{a+m-1}(t;q^2)_{r+K} / prod_{c=k}^{k+m-1}(t;q^2)_{c+K}.
As k <= a-1, D is a product of factors 1-ACq^i, i odd.

*Step 4 (positivity).* Iterating (F3), tau_{n,h'}(A,C) is the sum over paths with steps +-1 staying >= 0, from (-n,0) to
(0,h'), where a down step from height h+1 to height h has weight [h+1](1+Aq^h)(1+Cq^{2w}), w = number of up steps after it.
If R steps remain after it, then w = (R+h'-h)/2. In column c we have h' = 2c+e and C is replaced by Cq^{2(K-c)},
so the exponent of q beside C is
2w+2(K-c) = R+2c+e-h+2K-2c = R+e+2K-h.
It does not depend on c. So the weight of a step depends only on its position, and N is an
ordinary Lindstroem-Gessel-Viennot determinant with sources (-(2r+e),0) and sinks (0,2c+e). All sources and all sinks have one
parity, so two paths that change their order share a vertex. If a source further left is joined to a lower sink than a source
further right, the paths change order: the first path is at height >= 0 above the start of the second, and ends below it.
So only the order-preserving pairing has vertex-disjoint families, and N is a sum of products of the weights with sign +.
Hence N has nonnegative integer coefficients. If N = 0 there is nothing to prove; otherwise Lemma 1 applies. QED

**Corollary.** Conjecture 5.11 holds
(a) for n <= 2 and every lambda;
(b) for lambda = (m^k,0^(n-k)), all m, k, n (in particular for one-row partitions (m,0,...,0) and columns (1^k,0,...,0));
(c) whenever each of the sets U, V of Section 1 is an interval {0,...,k-1} together with an interval {k+m,...,a+m-1}.
*Proof.* (c) is the Theorem with Lemma 1 (k = a gives E = 1). (a): if c_lambda is nonzero, then |U| <= 1 and |V| <= 1, and {u} is the case a=1, k=0, m=u.
(b): S(lambda) = {0,...,n-k-1} u {n-k+m,...,n+m-1}, an interval with a block of m consecutive integers removed; its even part and its
odd part have the same form. QED

The method is the paper's own (Theorem 5.1, Remark 5.10) after passing to complementary minors. It does not extend directly: for a
general U the columns in Step 1 are not consecutive, so Step 2 is not available.

**Remark (C = 0).** For C = 0 the l_m = (1+Aq^{m-1})[m] have nonnegative coefficients, and c_lambda is, up to sign, a sum of products of l_m by
the usual path model. So the terms of the minimal numerator free of C (or, by symmetry, free of A) always have the right sign once
the denominator is a product of factors 1-ACq^i, which Lemma 1 gives.

## 3. Computer check (exact, FLINT polynomials in A, C, q)
`full.py U a` computes the minimal numerator of every block E^e_U with U in {0,...,U}, |U| <= a. Runs: (14,2), (10,3), (7,6), (5,4).
No numerator with mixed signs. Largest element of S(lambda) is lambda_1+n-1, so with Lemma 1 the conjecture is verified for
- n <= 4 and lambda_1+n <= 30;
- n <= 6 and lambda_1+n <= 22 (so lambda_1 <= 16 for n = 6);
- all n with lambda_1+n <= 16 (blocks of size 7 or 8 inside {0,...,7} are covered by the Theorem).

`full.py 12 4 C0` checks C = 0. `rec.py` tests the recurrence below and prints factored denominators.
`rect.py` checks F1 and F3 for n <= 11 and Steps 1-4 (equality of the minimal numerator with +-N, and D) on 70 rectangles.

## 4. Observations, not proved
- Checked for n = 2,...,7: p_n(x;A,C) = x p_{n-1}(x;A,Cq^2) - g p_{n-2}(x;A,Cq^2), g = [n-1](1+Aq^{n-2})(1+C)/(1-ACq^{2n-3}).
  Its path weights depend on both ends of a path, so it does not give a planar path model for general lambda.
- For e = 0 and U = {u_1<...<u_a}, the denominators computed suggest a product with a factor 1-ACq^{2(u_i+u_j)-1} removed for each pair i<j.

## 5. What remains open
The conjecture for non-rectangular blocks, first for n = 3 with two entries of S(lambda) of equal parity.
There is no Lean formalization, because the conjecture itself is not settled.

## Prior art and sources
Searched: the prior.py lookup (nothing for the number; several GitHub queries failed on rate limits) and two web searches (nothing).
Not reachable: Zenodo, the Palomar registry, Semantic Scholar. Read: arXiv:2611.30684 v1, the parts used here. arXiv:2609.24091 and 2606.14241
were seen only as search extracts.

- Y. Cho, Positivity and multivariate extensions of two-parameter Askey-Wilson moments, arXiv:2611.30684.
