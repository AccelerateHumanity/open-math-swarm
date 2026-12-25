# Simple groups of the same order with incomparable order sequences

**Source.** P. J. Cameron, H. K. Dey, *On the order sequence of a group*, arXiv:2310.06516v2, Question 8.5:
"Let G and H be two non-isomorphic (non-abelian) simple groups of the same order. Is it true that either
os(G) dominates os(H) or vice versa?" Here os(G) is the non-decreasing list of element orders, and os(G)
dominates os(H) if each entry of os(G) is at least the corresponding entry of os(H). The paper records that
os(A8) dominates os(PSL(3,4)) and that the pairs PSp(2n,q), POmega(2n+1,q) (q odd, n >= 3) were not known.

**Verdict: the answer is no.** The smallest instance of the family below is PSp(6,5), Omega(7,5).

**Theorem.** Let n >= 3 and let p = 1 (mod 4) be a prime. Then neither of os(PSp(2n,p)), os(Omega(2n+1,p))
dominates the other.

For a group X let N_X(m) be the number of elements of order at most m. For |G| = |H|, os(G) dominates os(H)
if and only if N_G(m) <= N_H(m) for all m. Write P = PSp(2n,p) and O = Omega(2n+1,p); both are simple, of
order |Sp(2n,p)|/2. The theorem follows from:

- (A) N_P(2) > N_O(2) (true for every prime power q = 1 mod 4). So os(P) does not dominate os(O).
- (B) P has an element of order p^n + p, and every element of O has smaller order (true for every prime p >= 5).
  With m = p^n + p - 1 this gives N_O(m) = |O| > N_P(m). So os(O) does not dominate os(P).
  It also shows again that P and O are not isomorphic.

## Proof of (A)

Let q = 1 (mod 4) and x = 1/q <= 1/5. We use |Sp(2m,q)| = |SO(2m+1,q)| = q^(m^2) prod_{i<=m} (q^(2i)-1),
|O+(2k,q)| = 2 q^(k(k-1)) (q^k - 1) prod_{i<k} (q^(2i)-1).

*Lower bound for P.* Take g in Sp(2n,q) with g^2 = -1. As -1 = i^2 in F_q, the eigenspaces of g for i, -i are
complementary Lagrangian subspaces, so there are |Sp(2n,q)|/|GL(n,q)| such g, forming one class. The images in P
are involutions, and g, -g have the same image. Hence P has at least

    |Sp(2n,q)| / (2|GL(n,q)|) = (1/2) q^(n(n+1)/2) prod_{i<=n} (q^i+1) = (1/2) q^(n^2+n) prod_{i<=n} (1+x^i)
                             >= (1/2) q^(n^2+n) (1+x)(1+x^2)

involutions.

*Exact count for O.* An involution of SO(2n+1,q) is -1 on a nondegenerate subspace W of dimension 2k,
1 <= k <= n, and 1 on its complement. It is a product of the reflections in an orthogonal basis of W, so its
spinor norm is disc(W) modulo squares, and it lies in O iff disc(W) is a square. Since -1 is a square this means
that W is of plus type. The stabiliser of W in SO(2n+1,q) has order |O+(2k,q)| |SO(2n-2k+1,q)|. So the number is
I_k = |SO(2n+1,q)| / (|O+(2k,q)| |SO(2n-2k+1,q)|), and expanding,

    I_k = (1/2) q^(2k(2n+1-2k)) (1+x^k) prod_{i=n-k+1}^{n} (1-x^(2i)) / prod_{i=1}^{k} (1-x^(2i)).

The quotient of products is at most 1/prod_{i>=1}(1-x^(2i)) < 1/(1-x^2-x^4), by the pentagonal number theorem.
Put t = 2k - n; then 2k(2n+1-2k) = n^2 + n - t(t-1). All t have the parity of n, and on the even integers, as on
the odd ones, t(t-1) takes the values 0, 2, 6, 12, 20, ..., each once. The value 0 occurs for 2k in {n, n+1}, where
k >= 2 because n >= 3, so there 1+x^k <= 1+x^2. For the other k use 1+x^k <= 1+x. As
x^6 + x^12 + x^20 + ... <= 2x^6,

    sum_k I_k <= (1/2) q^(n^2+n) [1 + x^2 + (1+x)(x^2 + 2x^6)] / (1 - x^2 - x^4).

*Comparison.* Since (1+x^2)(1-x^2-x^4) = 1 - 2x^4 - x^6,

    (1+x)(1+x^2)(1-x^2-x^4) - [1 + x^2 + (1+x)(x^2+2x^6)]
        = x - 2x^2 - x^3 - 2x^4 - 2x^5 - 3x^6 - 3x^7
        = x (1 - 2x - x^2 - 2x^3 - 2x^4 - 3x^5 - 3x^6) > 0     for 0 < x <= 1/5,

because the last bracket decreases in x and exceeds 1/2 at x = 1/5. So P has more involutions than O. QED (A)

For n = 3, q = 5: 153969375 involutions in PSp(6,5) against 138345375 in Omega(7,5).

## Proof of (B)

*An element of P.* Sp(2,p) x Sp(2n-2,p) <= Sp(2n,p). Let u in Sp(2,p) have order p, and let s have order p^(n-1)+1 in
Sp(2,p^(n-1)) <= Sp(2n-2,p). If (u,s)^j = 1 or -1, then u^j = 1 or -1, so u^j = 1 since u^j is unipotent. So
p | j and s^j = 1. Hence the image of (u,s) in P has order p(p^(n-1)+1) = p^n + p.

*The spinor lemma.* Let s in SO(2d,p) have irreducible characteristic polynomial, with eigenvalue lambda of
order dividing N = p^d + 1 (lambda != 1, -1). If s has order N, its spinor norm is not trivial.
Proof. By Zassenhaus' formula, as -1 is not an eigenvalue, the spinor norm is det((1+s)/2) = det(1+s) modulo
squares (the dimension is even). This determinant is the norm from K = F_(p^(2d)) to F_p of 1+lambda. The
conjugate of lambda over L = F_(p^d) is 1/lambda, so the norm from K to L is y = (1+lambda)^2/lambda. The norm
from L to F_p of y is a square iff y is a square in L. Choose mu (in an extension) with mu^2 = lambda; the square
roots of y are +-(mu + 1/mu). These lie in L iff mu^(p^d) is mu or 1/mu. The first gives lambda in L, so
lambda = +-1, excluded. The second says mu^N = 1, i.e. lambda is a square in the cyclic group of order N, so its
order divides N/2 (N is even). QED

*Upper bound for O.* Let p >= 5, g in O, g = su = us with s semisimple, u unipotent of order p^j. Let V be the
natural module, dim V = 2n+1. Then V is the orthogonal sum of V+ (s = 1), V- (s = -1), and V_1, ..., V_r, where s
has on V_i the eigenvalues conjugate to lambda_i or its inverse, lambda_i != +-1. Here dim V_i = 2 d_i m_i
and the order a_i of lambda_i divides N_i = p^(d_i) + 1 or p^(d_i) - 1; m_i is the multiplicity of each eigenvalue.
As det s = 1, dim V- = 2l is even, so dim V+ = 2k+1 is odd, and k + l + sum d_i m_i = n. Let S = sum d_i <= n.

All N_i are even, so for r >= 1

    ord(s) <= lcm(N_1,...,N_r) <= N_1...N_r / 2^(r-1) <= (6/5)(3/5)^(r-1) p^S,                          (1)

and ord(s) <= 2 for r = 0.

- j = 0. If r = 0 the order is at most 2; if r = 1 at most p^n + 1; if r >= 2 at most (18/25) p^n by (1).
- j >= 1, general remark. Some Jordan block of u has size > p^(j-1), on one of the summands. On V+ the size is at
  most 2k+1, on V- at most 2l, on V_i at most m_i (u is linear over the field generated by s). So
  k >= p^(j-1)/2, or l > p^(j-1)/2, or m_i - 1 >= p^(j-1). In all cases S <= n - (p^(j-1)+1)/2.
- j >= 2. Then (p^(j-1)+1)/2 >= j+1 as p >= 5, so S <= n-j-1 and n >= j+1. By (1) the order of g is at most
  p^j (6/5) p^(n-j-1) = (6/5) p^(n-1) < p^n if r >= 1, and at most 2p^j <= 2p^(n-1) < p^n if r = 0.
- j = 1. Now S <= n-1. If r = 0 the order is at most 2p < p^n. If r >= 2 it is at most p (18/25) p^(n-1) < p^n. If
  r = 1 and d_1 <= n-2 it is at most p (6/5) p^(n-2) < p^n. There remains r = 1, d_1 = n-1. As n >= 3, m_1 = 1, so
  u is trivial on V_1, and k + l = 1. If l = 1, then dim V+ = 1 and dim V- = 2, but a 2-dimensional orthogonal
  group has order prime to p, so u = 1, a contradiction. So k = 1, l = 0, and g = u' + s_1 with u' of order p in SO(V+)
  and s_1 in SO(V_1). The order of g is p a_1. If a_1 divides p^(n-1) - 1, it is less than p^n. Otherwise
  a_1 divides p^(n-1)+1. The spinor norm of u' is trivial, since u' has odd order, so that of s_1 is trivial as
  g is in O. By the spinor lemma a_1 != p^(n-1)+1, so the order of g is at most p (p^(n-1)+1)/2 < p^n.

So every element order in O is at most p^n + 1 < p^n + p. QED (B)

## Independent check and further data

`tables.g` (output `tables.out`) computes the exact order statistics from the GAP character table library.

| pair | first m with N_P(m) > N_O(m) | first m > 1 with N_P(m) < N_O(m) | largest orders |
|---|---|---|---|
| PSp(6,5), Omega(7,5) | m=2: 153969376 > 138345376 | m=4: 17566281876 < 215584857876 | 130, 78 |
| PSp(8,3), Omega(9,3) | m=4: 13208666412672 > 11147771774592 | m=2: 1284001552 < 2414735632 | 90, 60 |
| PSp(6,3), Omega(7,3) | none | m=2: 196912 < 354160 | 36, 20 |

So the pair PSp(8,3), Omega(9,3) is also incomparable (from the tables), while os(PSp(6,3)) dominates
os(Omega(7,3)). The table for p = 5, n = 3 agrees with the theorem: 130 = 5^3 + 5, and the involution counts match.
`checks.py` compares the involution formulas with these three tables, checks (A) for ten prime powers and
3 <= n <= 11, and checks the spinor lemma by brute force in seven cases.

## What is not settled

The question as asked is answered (no). We do not decide which of the remaining pairs are comparable: q = 3 (mod 4)
apart from the two pairs in the table, and q = 1 (mod 4) not prime, where (A) holds but (B) is not available
(for q = 9, n = 3 the largest element orders of the two groups agree, by arXiv:2611.37698).

Lean: `draft.lean` has the statement and a checked reduction to eight facts on PSp(6,5) and Omega(7,5)
(simplicity, orders, involution counts, element orders), which are still `sorry`. It is not a formal proof.

Prior art: web searches, the texts of arXiv:2411.10797, 2610.24950 and 2611.37698 and a search of GitHub issues for the
arXiv number found no answer to the question. Zenodo, the Palomar registry and citation lists could not be opened, and
the GitHub issue searches by content were rate limited.

## References

- P. J. Cameron, H. K. Dey, On the order sequence of a group, arXiv:2310.06516.
- M.-S. Lazorec, On two problems about order sequences of finite groups, arXiv:2411.10797.
- Largest element orders do not characterize finite simple groups, arXiv:2611.37698.
- H. Zassenhaus, On the spinor norm, Arch. Math. 13 (1962), 434-451 (cited from memory).
- D. E. Taylor, The Geometry of the Classical Groups, Heldermann, 1992 (orders, simplicity; cited from memory).
- T. Breuer, The GAP Character Table Library (as packaged for GAP 4.12).
