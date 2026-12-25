# Fox's trapezoidal conjecture for all Turk's head knots

**Source.** A. Di Prisa, O. Şavk, *Turk's head knots and links: a survey*, arXiv:2409.20106, Problem G (Section 6.4).

**Statement.** Th(p,q) (p >= 3, q >= 2) is the closure of (s_1 s_2^{-1} s_3 s_4^{-1} ... s_{p-1}^{+-1})^q; it is a knot iff gcd(p,q)=1.
Problem G asks to verify, for all these knots, that Delta(t) = +- sum_{i=0}^{2n} a_i (-t)^i with a_i > 0 satisfies
a_0 < ... < a_{n-r} = ... = a_{n+r} > ... > a_{2n} for some integer 0 <= r <= n.

**Verdict.** Proved for all p, q, with r = 0. Known before: p = 3 (AlSukaiti-Chbili, as cited in the survey), p = 4 (Saurabh, arXiv:2606.15256).
For links with gcd(p,q) > 1 the same proof shows that the coefficients strictly increase up to the middle, where
there are two equal middle coefficients if (p-1)(q-1) is odd. Log-concavity is *not* proved here.

**Lean.** `solution.lean` proves the knot statement from the Alexander matrix 1 - Burau(braid); checker id
`own_arXiv_2409_20106_Problem_G_Section_6_4_29083575`. It uses no product formula from the literature. The only topological input,
contained in the definition `IsAlexanderPolynomial`, is the classical fact (Artin, Fox) that 1 - Burau(b) is an Alexander matrix of the closure of b.

## Proof

Put y = -t. Call a real polynomial a(y) = sum a_k y^k *peaked of degree N* if a_k = a_{N-k}, a_k = 0 outside [0,N], and a_{k-1} < a_k whenever 0 <= k <= N/2.

### 1. Product formula
Let B be the p x p Burau matrix of s_1 s_2^{-1} ... , with block [[1-t, t],[1,0]] for s_i and the inverse block for s_i^{-1}. The Alexander polynomial
generates the ideal of (p-1)-minors of 1 - B^q. B fixes the column (1,...,1) and the row (1,t,...,t^{p-1}); so all cofactors of 1 - B^q
are unit multiples of the last one, d.

*Reduction to S.* With S = 1 + B + ... + B^{q-1}, 1 - B^q = (1-B)S. All rows of adj(1-B) are equal, and q adj(S)1 = adj(S)S1 = det(S)1. Hence
q d = det(S) h, where h is the last cofactor of 1 - B. Also det S = prod_{w^q=1, w != 1} det(B - w).

*Characteristic polynomial.* Let C_m be the matrix for m letters on m+1 strands, H_m(x) the minor of x - C_m without last row and column, and G_m(x) the determinant of
x - C_m with its last column replaced by that of C_m. Then det(x - C_m) = x H_m - G_m, H_0 = G_0 = 1, and expansion along the last row gives

- letter s: H' = xH - (1-t)G, G' = tG;
- letter s^{-1}: H' = xH, G' = (1 - 1/t)xH + G/t.

At x = 1 this gives h = t^{floor(p/2)}. Two steps have trace x(x + 1/x + t + 1/t - 2) and determinant x^2, so with Z = x + 1/x + t + 1/t - 2

- det(x - B) = (x-1) x^k P_k(Z) for p = 2k+1, where P_0 = 1, P_1 = Z+1;
- det(x - B) = (x-1)(x+t) x^k Q_k(Z) for p = 2k+2, where Q_0 = 1, Q_1 = Z;

both with F_{n+2} = Z F_{n+1} - F_n. From F(2cos a) sin a = sin((k+1)a) + e sin(ka) (e = 1, 0), the k roots are 2cos(2 pi j/p), 1 <= j <= k.
Put c_j = 2 + 2cos(2 pi j/p) >= 0. Then t(Z + 2 - c_j) = y^2 + (c_j - x - 1/x) y + 1. Taking the product over w, up to a unit,

Delta = D(y) := [1 + y + ... + y^{q-1} if p is even] * prod_{j=1}^{k} A_q^{(c_j)}(y),   A_q^{(c)}(y) = prod_{w^q=1, w != 1} (y^2 + (c - w - 1/w) y + 1).

### 2. A_q^{(c)} is peaked of degree 2(q-1) for every real c >= 0
*Recurrence.* Choose a, b with ab = y and a^2 + b^2 = y^2 + cy + 1. Then A_q = (sum_{i<q} a^i b^{q-1-i})^2, whence
A_0 = 0, A_1 = 1, A_{n+2} = (y^2 + cy + 1)A_{n+1} - y^2 A_n + 2y^{n+1}. In particular A_n is palindromic of degree 2(n-1).

*The centre.* Let u_0 = 1, u_1 = K := y^2+cy+1, u_{m+2} = K u_{m+1} - y^2 u_m. By induction, using u_{m+1}^2 + y^2 u_m^2 - K u_{m+1}u_m = y^{2m+2},
A_{2m+2} = (K+2y)u_m^2 and A_{2m+3} = (u_{m+1} + y u_m)^2.
If w is palindromic of degree N with w_0 != 0, the coefficients of w^2 satisfy
2([y^N] - [y^{N-1}])w^2 = w_0^2 + w_N^2 + sum_i (w_i - w_{i+1})^2 > 0.
Apply this to w = u_{m+1} + y u_m; for even index write (K+2y)u_m^2 = ((1+y)u_m)^2 + c y u_m^2 and apply it to (1+y)u_m and to u_m, using c >= 0.
So the middle coefficient of A_n (at n-1) is strictly larger than its neighbour.

*All other differences.* Let D_n(k) = [y^k]A_n - [y^{k-1}]A_n. For k <= n the recurrence gives

D_{n+2}(k) - D_{n+1}(k) = c D_{n+1}(k-1) + ( D_{n+1}(k-2) - D_n(k-2) ).

By induction on n, D_n(k) >= 0 for k <= n-1 and D_{n+1}(k) >= D_n(k) for k <= n-1 (the case k = n-1 of the first claim is the centre statement).
Hence, for 0 <= k <= n-1, D_n(k) >= D_{k+1}(k) > 0. This is the claim.

### 3. Products
Let a be peaked of degree N, and let b be palindromic of degree M <= N, weakly increasing up to the middle, with b_0 > 0. Then ab is peaked of degree N+M.
Put e_j = b_j - b_{j-1}, so e_{M+1-j} = -e_j. Then

2((ab)_k - (ab)_{k-1}) = sum_{j=0}^{M+1} e_j (a_{k-j} - a_{k-(M+1-j)}).

For 2k <= N+M every term is >= 0: if 2j <= M+1, then e_j >= 0 and k-j is at least as close to N/2 as k-M-1+j; if 2j > M+1, both factors change sign.
For k >= 0 the term j = 0 is b_0(a_k - a_{k-M-1}) > 0, because 0 <= k <= N and a_k is strictly larger than every coefficient at an index strictly farther from N/2.

### 4. Conclusion
p >= 3 gives k >= 1. Start with A_q^{(c_1)}, multiply by the other A_q^{(c_j)} (degree 2(q-1)), and for even p by 1 + ... + y^{q-1} (degree q-1); M <= N holds each time.
So D is peaked of degree (p-1)(q-1). When gcd(p,q) = 1 this degree is an even number 2n, and a_0 < ... < a_n > ... > a_{2n}, with a_0 > 0. QED

## Checks
`check.py`: exact symbolic cofactors of 1 - B^q against floating-point values of D, with alternating signs, for 2 <= p <= 6 and small q; peakedness and
the monotonicity D_{n+1}(k) >= D_n(k), in exact rational arithmetic, for c = 0, 0.05, ..., 5 and n <= 25; the conclusion in floating point for 3 <= p <= 30, 2 <= q <= 30.
Sample values, first half: Th(3,2) 1,3; Th(3,4) 1,5,10,13; Th(4,3) 1,7,18,23; Th(5,3) 1,10,39,80,101.

## What remains uncertain
The mathematics is checked in Lean; the fact quoted under "Lean" above is classical and is not formalized. Priority: Zenodo (including 10.5281/zenodo.23568322), the Palomar
registry and Semantic Scholar could not be opened, and some GitHub searches hit the rate limit. Web searches found only p = 3 and p = 4.

## References
- arXiv:2409.20106 (source); arXiv:2606.15256 (p = 4; parts of the text read).
- arXiv:2610.32269, W. A. Stanggassinger, Lemma 3: the product formula, derived there from the reduced Burau representation; re-derived above.
- J. Birman, *Braids, Links, and Mapping Class Groups*, for the Burau matrix and the Alexander polynomial of a closed braid (cited, not consulted).
