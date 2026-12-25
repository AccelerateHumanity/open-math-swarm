# Conjecture 5.8 of arXiv:2304.06620: proved for every prime e; a counting inequality that would give the odd case in general

**Source.** A. Karandikar, A. Dutta, *Improved lower bounds for Queen's Domination via an
exactly-solvable relaxation*, arXiv:2304.06620 (Electron. J. Combin. 31(4), 2024, P4.38), Question 5.7
and Conjecture 5.8.

**Verdict: partial.** The conjecture for general e is still open. Proved here (on paper, not in Lean):
- Theorem 1: the full conjecture (odd and even p) when e is prime.
- Theorem 2: the odd-p part when e = q^k is a prime power and q does not divide binom(p, (p-1)/2).
- Theorem 3: the odd-p part for all e follows from one inequality (★) about a single set.
  (★) is proved for primes, and checked by computer otherwise; it is not proved in general.

No counterexample was found.

## Statement
Let e >= p >= 2 and 0 = C_0 < ... < C_p = e, 0 = R_0 < ... < R_p = e be integers. Suppose for all i, j that
(i) C_i + R_j mod e is in both {C_i} and {R_j}, or
(ii) C_i - R_j mod e is in {C_i} and R_j - C_i mod e is in {R_j}.
Conjecture: if p is odd, (a) C_i = R_i for all i and (b) C_i + R_{p-i} = e for all i. If p is even, (a) or (b) holds.

**Reformulation.** Reduce mod e. Then C, R are subsets of G = Z/e, both of size p =: n, both containing 0, with

(H) for all c in C, r in R: c+r ∈ C∩R, or (c-r ∈ C and r-c ∈ R).

(a) says C = R; (b) says R = -C.

**Notation.** U = R ∪ -R. For C ⊆ G let D(C) = {y : for all c in C, c+y ∈ C or c-y ∈ C}. Then D(C) = -D(C) and 0 ∈ D(C).

**Lemma 0.** Under (H): C ∪ -C = R ∪ -R = U, and U ⊆ D(C) ∩ D(R).
*Proof.* Take r = 0 in (H): c ∈ R or -c ∈ R. So C ⊆ R ∪ -R. Taking c = 0 gives R ⊆ C ∪ -C. Hence the two
unions agree. For r ∈ R and every c ∈ C, (H) gives c+r ∈ C or c-r ∈ C, so r ∈ D(C). The same argument gives
C ⊆ D(R). Both D's are symmetric. ∎

**Consequence.** If |U| <= n, then R = U = C, so C = R = -R and both (a) and (b) hold.

## Theorem 1. The conjecture holds when e = q is prime.

If n = q, then C = R = G and all is clear. If q = 2, then n = 2 = q. So let q be odd and 2 <= n < q.
Then U is symmetric, contains 0 and has odd size.

**Lemma 1.** If C ⊆ F_q with |C| = n < q, D ⊆ D(C), D = -D and 0 ∈ D, then |D| <= n+1.
*Proof.* Suppose |D| >= n+2. The polynomial P(x,y) = ∏_{c∈C} (x+y-c)(x-y-c) vanishes on C × D. It has degree 2n,
with top part (x²-y²)^n, in which x^{2i} y^{2n-2i} has coefficient ± binom(n,i), nonzero mod q since n < q.
- n odd: take i = (n-1)/2, the monomial x^{n-1} y^{n+1}. Here n-1 < |C| and n+1 < |D|.
- n even: |D| is odd, so |D| >= n+3. Take i = (n-2)/2, the monomial x^{n-2} y^{n+2}. Here n+2 < |D|.

Alon's Combinatorial Nullstellensatz gives a point of C × D where P is nonzero, a contradiction. ∎

**n odd.** |U| is odd and at most n+1, so |U| <= n. The consequence of Lemma 0 gives (a) and (b).

**n = 2k even.** |U| <= n+1. If |U| <= n we are done. So let |U| = n+1. Then C and R are each U minus one
nonzero element. Write C = U∖{-a}, R = U∖{-b}, with a, b ∈ U nonzero. We must show b = ±a
(b = a gives C = R; b = -a gives R = -C). For n = 2, U = {0,a,-a}, so this is clear. Let n >= 4 and suppose b ≠ ±a. Put

M = C ∩ R = U∖{-a,-b},  N = C ∩ (-R) = U∖{-a,b}.

Both have size n-1. Since U sums to 0: ΣM = a+b, ΣN = a-b, ΣC = a, ΣR = b. By (H), the polynomial
F(x,y) = x ∏_{m∈M}(x+y-m) ∏_{m∈N}(x-y-m) vanishes on C × R. Consider the functional

L(f) = Σ_{c∈C, r∈R} f(c,r) / ( ∏_{c'≠c}(c-c') ∏_{r'≠r}(r-r') ).

So L(F) = 0. By the standard identity for such sums, L(x^i y^j) = h_{i-n+1}(C) h_{j-n+1}(R), where h is the complete
homogeneous symmetric polynomial, h_0 = 1, h_1 = sum of the elements, and h_t = 0 for t < 0. As deg F = 2n-1, only
three monomials contribute:
- x^n y^{n-1}: its coefficient is that of x^{n-1}y^{n-1} in (x²-y²)^{n-1}. This is 0 because n-1 is odd.
- x^{n-1} y^n: its coefficient is that of x^{n-2}y^n in (x²-y²)^{n-1}, namely (-1)^k binom(n-1,k). It is multiplied by h_1(R) = b.
- x^{n-1} y^{n-1}: the part of F/x of degree 2n-3 is -(x²-y²)^{n-2}[(a+b)(x-y) + (a-b)(x+y)] = -(x²-y²)^{n-2}(2ax - 2by).
  Its coefficient at x^{n-2}y^{n-1} is 2b (-1)^{k-1} binom(n-2,k-1).

Since binom(n-1,k) = ((n-1)/k) binom(n-2,k-1) = (2(n-1)/n) binom(n-2,k-1),

0 = L(F) = (-1)^{k-1} b [2 binom(n-2,k-1) - binom(n-1,k)] = (-1)^{k-1} (2/n) binom(n-2,k-1) b.

As n < q and q is odd, the factor is nonzero mod q, so b = 0, a contradiction. ∎

## Theorem 2. Let e = q^k with q prime, let n = p be odd, and suppose q does not divide binom(n,(n-1)/2). Then C = R = -R.

(For example, this covers every odd p < q.)

*Proof.* Suppose |U| > n. If t ∈ U had order 2, then t ∈ R, and by Lemma 0 c+t = c-t ∈ C for all c ∈ C. Then C would be a union of
cosets of {0,t} and n would be even. So U has no element of order 2, |U| is odd, and |U| >= n+2. The number m of classes {y,-y} in U
is therefore at least (n+3)/2.

Let ζ be a primitive e-th root of unity in the complex numbers. Write G multiplicatively through c ↦ ζ^c, so C ⊆ μ_e and U ⊆ μ_e.
For y ∈ U put w_y = y + 1/y. These are m distinct numbers, one for each class. Let W(w) = ∏ (w - w_y) over the m classes. For x ∈ C put

Φ_x(w) = ∏_{c∈C} (w - x/c - c/x).

For y ∈ U we have xy ∈ C or x/y ∈ C, so some factor vanishes at w_y. Hence W divides Φ_x, and Φ_x/W is a polynomial of degree n-m.
Expand Φ_x(w)/W(w) = Σ_{j>=0} E_j(x) w^{n-m-j} at w = ∞. Then E_j(x) = 0 for every x ∈ C and every j > n-m.

Take j = (n-1)/2. This is allowed, since n-m <= (n-3)/2. By definition E_j(x) = Σ_{i<=j} (-1)^i e_i({x/c + c/x : c ∈ C}) g_{j-i}, with
constants g and g_0 = 1. So E_j is a Laurent polynomial in x with exponents between -j and j, and its coefficient at x^j is
(-1)^j e_j({1/c : c ∈ C}). The polynomial x^j E_j(x) has degree at most 2j = n-1 and has the n distinct roots x ∈ C, so it is zero. Hence
e_j({1/c : c ∈ C}) = 0.

Every power of ζ is congruent to 1 modulo the prime of Z[ζ] above q. So 0 = e_j ≡ binom(n,j) mod that prime, that is
q | binom(n,(n-1)/2), a contradiction. So |U| <= n, and Lemma 0 finishes the proof. ∎

## Theorem 3. A counting inequality that implies the odd case
For a nonempty subset C of a finite abelian group let H(C) be its stabiliser. Consider

(★) |D(C)| <= |C| + |H(C)|.

**If (★) holds in all finite cyclic groups, Conjecture 5.8 holds for all e and all odd p.**
*Proof.* Let H = H(C). C and D(C) are unions of H-cosets, and the image of D(C) in G/H is D(C/H), where C/H has trivial stabiliser.
An element of order 2 in D(C/H) would stabilise C/H (as in Theorem 2). So there is none, and |D(C)|/|H| is odd.
As |C| = n is odd, |C|/|H| is odd as well. By (★), |D(C)|/|H| <= |C|/|H| + 1, and by parity |D(C)| <= |C| = n. So |U| <= n, and Lemma 0 applies. ∎

(★) resembles Kneser's theorem. Lemma 1 is (★) for groups of prime order. Equality is common, for instance
C = {0,1,3,4}, D(C) = {0,±1,±3} in Z/e for large e.

**Evidence for (★), not a proof.** `dstar.cpp` checks every C containing 0, with no violation, in Z/e for 2 <= e <= 27 and in
Z2², Z3², Z2×Z4, Z2³, Z4², Z2²×Z4, Z2⁴, Z3×Z6, Z2×Z10, Z2×Z8, Z5², Z2×Z12, Z2²×Z6, Z3³. `climb.py 2` ran 43929 local searches in Z/e
with random e from 20 to 200 (300 seconds). The largest value of |D(C)| - |C| - |H(C)| found was 0, reached 13783 times. An earlier 700-second run
with seed 1 was stopped by a time limit before it printed its totals.

## Checks of the proofs
`checks.py`:
- compares L(F) with the closed formula on 610 random instances, q from 7 to 101 (C, R need not satisfy (H) for this identity);
- confirms Lemma 1 exhaustively for primes q <= 17;
- confirms the bound |D(C)| <= n of Theorem 2 exhaustively for selected (e,n) with e = 8, 16, 9, 25, 49.

An earlier SAT run of this project (branch cloud/p19, not rerun here) reports the conjecture for all e <= 60.

## What remains open
Conjecture 5.8 for composite e, apart from the cases of Theorem 2. For odd p, (★) would suffice. For even p, (★) alone is not enough;
the second half of the proof of Theorem 1 would also need a composite version.

## Relation to route B
Route B (folder ending in routeB) shows separately that the odd-p part is equivalent to Conjecture 5.10. Its notes say that it checked
Lemma 1 and the odd case of Theorem 1 here line by line. The even case and Theorems 2 and 3 have been checked only by their author.

## Lean
`draft.lean` contains the statement only and compiles with `sorry`. Theorems 1 to 3 are not formalised.

## Prior art and sources
The paper's Section 5 was read. The project's lookup and two web searches found no resolution. Several GitHub queries were rate-limited; Zenodo,
Semantic Scholar and the Palomar registry are blocked here and were not searched. The method in Theorem 1 is the usual one
of N. Alon, *Combinatorial Nullstellensatz*, Combin. Probab. Comput. 8 (1999), cited from memory. I did not make a separate literature search for (★).
