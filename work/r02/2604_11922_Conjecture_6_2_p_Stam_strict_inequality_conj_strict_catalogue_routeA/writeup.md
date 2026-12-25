# Strict p-Stam inequality for 1 < p < 2 (arXiv:2604.11922, Conjecture 6.2): two proved cases, and a counterexample to a proposed matrix reduction

**Verdict: partial.** The conjecture is neither proved nor refuted in general. Proved here:

* **Theorem 1.** For every n >= 2 and p in (1,2): if f, g have simple real roots and h = f [+]_n g has a root set symmetric about its centre, then g_p(f,g) > 0. This covers all pairs of symmetric polynomials, and all pairs g(x) = (-1)^n f(c-x) with f arbitrary.
* **Theorem 2.** For n = 3 and every p in (1,2), g_p(f,g) > 0 for all f, g with simple real roots. In fact |s(h)|_p^{-2} >= |s(f)|_p^{-2} + |s(g)|_p^{-2}.
* **Proposition 3.** The matrix inequality (B) (arbitrary doubly stochastic matrices with the Euclidean contraction property), which had been proposed in our notes as a route to the whole conjecture, is false: explicit 25 x 25 example at p = 6/5. So is its one-matrix form (A). This does not refute the conjecture.

A numerical search for counterexamples to the conjecture (n up to 20) found none; see the last section. No Lean proof was written.

## Statement and conventions

Conjecture 6.2: "For every p in (1,2), every n >= 3, and every pair of monic real-rooted polynomials f, g of degree n, g_p(f,g) > 0." Here q = p/(p-1), s_i(f) = sum_{j != i} 1/(a_i-a_j), Phi_{n,p}(f) = |s(f)|_p^p, and
g_p(f,g) = Phi(h)^{-1/(p-1)} - Phi(f)^{-1/(p-1)} - Phi(g)^{-1/(p-1)} = |s(h)|_p^{-q} - |s(f)|_p^{-q} - |s(g)|_p^{-q}, h = f [+]_n g.
Phi is defined only for simple roots, so f and g are taken with simple roots. (With 1/Phi = 0 at repeated roots, f = (x-a)^n would give equality trivially; that is not what is meant.)

**Facts used**, for f, g with simple roots alpha, beta; gamma = increasing roots of h, A = d gamma/d alpha, B = d gamma/d beta, u = s(f), v = s(g), s = s(h):

* (F1) A and B are doubly stochastic with all entries strictly positive (Hashemi-Hyun, arXiv:2609.10367, Theorem 5.1); gamma is simple.
* (F2) s = Au = Bv (score transport, arXiv:2602.15822; used in 2609.10367, Cor. 3.2 and Thm 5.2).
* (F3) (x,y) -> Ax+By is a Euclidean contraction on pairs of mean-zero vectors (2602.15822, Section 5; 2609.10367, Theorem 1.1). Hence |A^T z|_2^2+|B^T z|_2^2 <= |z|_2^2 for every mean-zero z, real or complex: A^T z, B^T z are mean-zero, and with J = [A B], |J^T z|^2 = <z, J J^T z> <= |z| |J^T z|; for complex z add the real and imaginary parts.

## Theorem 1

Suppose the roots of h are symmetric about their mean. Then s_{n+1-i} = -s_i. Scale so that |s|_p = 1 (common dilation). Let z_i = |s_i|^{p-1} sgn s_i, so |z|_q^q = |s|_p^p = 1 and <s,z> = 1.

**Claim.** M := (|A^T z|_q^q + |B^T z|_q^q)^{1/q} < 1.

Proof. Let X = J^T z in R^{2n}; we may assume X != 0. For w in the strip 0 <= Re w <= 1 put (zero coordinates are kept zero)

zeta_w = (sgn(s_i) |s_i|^{pw/2})_i,   eta_w = (sgn(X_k) (|X_k|/M)^{q(1-w/2)})_k,   F(w) = sum_k (J^T zeta_w)_k (eta_w)_k.

F is bounded and analytic in the strip. At theta = 2/q in (0,1): p theta/2 = p-1 and q(1-theta/2) = q-1, so zeta_theta = z and F(theta) = sum |X_k|^q/M^{q-1} = M.

* Re w = 0: |zeta_w|_inf <= 1, and columns of A, B are nonnegative with sum 1, so |J^T zeta_w|_inf <= 1; and |eta_w|_1 = sum (|X_k|/M)^q = 1. So |F| <= 1.
* Re w = 1: |zeta_w|_2^2 = |s|_p^p = 1. **Since s is antisymmetric, so is zeta_w; hence zeta_w has mean zero** and (F3) gives |J^T zeta_w|_2 <= 1; and |eta_w|_2 = 1. So |F| <= 1.

By the three lines theorem M = F(theta) <= 1. If M = 1, then |F| has an interior maximum, so F is constant, and F(0) = 1. But F(0) = sum_k (J^T sgn s)_k (eta_0)_k with weights |eta_0,k| = |X_k|^q adding to 1, so |(J^T sgn s)_k| = 1 for some k. This is impossible: s is nonzero with sum zero, so sgn s takes both values 1 and -1, and each column of A or B has strictly positive entries with sum 1. []

**Conclusion.** By Hoelder, 1 = <s,z> = <u, A^T z> <= |u|_p |A^T z|_q, so |u|_p^{-q} <= |A^T z|_q^q; likewise for v. Adding, |u|_p^{-q}+|v|_p^{-q} <= M^q < 1 = |s|_p^{-q}, i.e. g_p(f,g) > 0. []

**When it applies.** If f and g are both symmetric about their centres so is h, because [+]_n commutes with translations and with x -> -x. If g(x) = (-1)^n f(c-x), then h is symmetric by commutativity. The mean-zero property of zeta_w on the whole line Re w = 1 is the only place where symmetry is used.

## Theorem 2 (n = 3)

Translate so that f = x^3 - ax + b, g = x^3 - a'x + b', with a, a' > 0. For n = 3 and vanishing x^2-coefficients the definition gives h = x^3 - (a+a')x + (b+b').

**Coordinates.** Put -b = 2(a/3)^{3/2} tau. Simple real roots means |tau| < 1. With tau = cos x, x in (0,pi), the roots are alpha_i = 2 sqrt(a/3) cos(phi_i), phi_i = x/3 + 2 pi i/3. The score is s_i = f''/(2f')(alpha_i) = 3 alpha_i/(3 alpha_i^2 - a), and sin 3phi = sin phi (4cos^2 phi - 1) gives

s_i = sqrt(3/a) w_i(x)/sin x,   w_i(x) = sin(2x/3 + 4 pi i/3).

So P(f) := |s(f)|_p^{-2} = (a/3) R(tau), with R(cos x) = sin^2 x/|w(x)|_p^2. R is continuous and positive on (-1,1), and even (reflect f).

**Lemma.** For p in (1,2), R is strictly concave on (-1,1).

Proof. We show: for each tau_0 in (-1,1) there is a C^2 function R_0 near tau_0 with R <= R_0, R_0(tau_0) = R(tau_0), R_0''(tau_0) < 0. This suffices: if R were not strictly concave, there would be a chord, with affine function l, such that R - l vanishes at its ends and is <= 0 somewhere inside, so R - l has an interior minimum on the chord at some tau_0; then R_0 - l >= R - l has a local minimum at tau_0, contradicting R_0'' < 0.

By evenness let tau_0 = cos x_0, x_0 in (0, pi/2], y = 2x_0/3 in (0, pi/3]. Up to order, w(x_0) = (S, T', -(S+T')) with S = sin y > 0, T' = sin(pi/3 - y) >= 0, S+T' = cos(y - pi/6). Let z = c(S^{p-1}, T'^{p-1}, -(S+T')^{p-1}) with c > 0 chosen so that |z|_q = 1; then <w(x_0),z> = |w(x_0)|_p, and <w(x),z> <= |w(x)|_p for all x. Writing y' = 2x/3 and v' = y' - pi/6, and using sin y' = (cos v' + sqrt3 sin v')/2, sin(pi/3 - y') = (cos v' - sqrt3 sin v')/2, we get for x near x_0

<w(x),z> = r cos(v' - phi), r > 0, tan phi = sqrt3 (S^e - T'^e)/(S^e + T'^e + 2(S+T')^e), e = p-1 in (0,1).

*Position of phi.* Let v = y - pi/6 in (-pi/6, pi/6]; then tan v = (S-T')/(sqrt3 (S+T')). We claim phi lies between 0 and v. By the symmetry S <-> T' and homogeneity let S >= T', S+T' = 1. Clearly phi >= 0. D(t) = (1/2+t)^e - (1/2-t)^e satisfies D(0) = 0, D(1/2) = 1, and D' = e[(1/2+t)^{e-1} + (1/2-t)^{e-1}] is increasing on [0,1/2) as t^{e-1} is convex. So D is convex and D(t) <= 2t, i.e. S^e - T'^e <= S - T'. Also S^e + T'^e + 2 >= S + T' + 2 = 3. Hence tan phi <= (S-T')/sqrt3 = tan v.

*Second derivative.* R_0(cos x) := sin^2 x/(r^2 cos^2(2x/3 - pi/6 - phi)) is >= R near tau_0 with equality at tau_0. Put T = tan(2x/3 - pi/6 - phi), c = cot x. Then L := d(log R_0)/dx = 2c + (4/3)T and
R_0''(tau) = (R_0/sin^2 x)(L^2 + dL/dx - cL) = (R_0/sin^2 x)(4cT + (8/3)T^2 - 10/9),
since dL/dx = -2(1+c^2) + (8/9)(1+T^2). So R_0''(tau_0) < 0 iff 18cT + 12T^2 < 5 at x_0. By the previous step T = tan(v - phi) lies between 0 and tan v, and c >= 0.

  - If v <= 0, then T <= 0 and |T| <= tan(pi/6), so 18cT + 12T^2 <= 4 < 5.
  - If v in (0, pi/6], the left side is increasing in T >= 0, so it is at most its value at T = tan v. Let r_1 = 6v/pi in (0,1]. By convexity of tan, tan v <= r_1/sqrt3. Since x_0 = 3v/2 + pi/4, c = tan(pi/4 - 3v/2) <= 1 - r_1, again by convexity of tan on [0,pi/4]. So the left side is at most 6 sqrt3 r_1(1-r_1) + 4r_1^2 = 6 sqrt3 r_1 - (6 sqrt3 - 4) r_1^2 <= 27/(6 sqrt3 - 4) < 4.23 < 5. []

**Conclusion.** R is even and concave, so nonincreasing in |tau|. Let lambda = a/(a+a'), mu = 1 - lambda. The parameter of h is tau_h = lambda^{3/2} tau + mu^{3/2} tau', so |tau_h| <= lambda|tau| + mu|tau'| < 1, and
R(tau_h) >= R(lambda|tau| + mu|tau'|) >= lambda R(tau) + mu R(tau').
Multiplying by (a+a')/3: P(h) >= P(f) + P(g). Since q/2 > 1 and P(f), P(g) > 0,
|s(h)|_p^{-q} = P(h)^{q/2} >= (P(f)+P(g))^{q/2} > P(f)^{q/2} + P(g)^{q/2}. So g_p(f,g) > 0. []

(The case n = 3, p = 3/2, non-strict, had been reported earlier with a machine-written Lean proof, trureturing PR 6314, not opened by us. The superadditivity of |s|_p^{-2} does not extend to all n: numerically it fails for n = 6 near f = g.)

## Proposition 3: the abstract matrix inequality is false

(B) said: if A, B are doubly stochastic, AA^T + BB^T <= I on mean-zero vectors, and s = Au = Bv with u, v mean-zero, then (|s|_p/|u|_p)^q + (|s|_p/|v|_p)^q <= 1 for 1 < p < 2.
(A) said: (|Ju|_p/|u|_p)^q <= c^2, with c the norm of the doubly stochastic J on mean-zero vectors.

Take n = 25 and split the rows into R+ (20 rows), R- (5 rows) and the columns into C+ (14), C- (2), C0 (9). Let A = B = J with constant blocks

| | C+ | C- | C0 |
|---|---|---|---|
| R+ | 1/20 | 0 | 1/30 |
| R- | 0 | 1/5 | 1/15 |

* Row sums: 14/20 + 9/30 = 1 and 2/5 + 9/15 = 1. Column sums: 20/20, 5/5, 20/30 + 5/15 = 1.
* Rows within a block are equal, so J^T kills mean-zero vectors supported in R+ or in R-. The mean-zero vectors orthogonal to all of these are the multiples of z = (1/20 on R+, -1/5 on R-). J^T z = (1/20 on C+, -1/5 on C-, 1/30 - 1/15 = -1/30 on C0), so |J^T z|^2 = 14/400 + 2/25 + 9/900 = 1/8, while |z|^2 = 1/20 + 1/5 = 1/4. Moreover JJ^T z is constant on R+ and on R- and mean-zero, so it is z/2. So c^2 = 1/2 and AA^T + BB^T <= I on mean-zero vectors.
* u = v = (1/14 on C+, -1/2 on C-, 0 on C0) is mean-zero and Ju = z.
* For p = 6/5, q = 6: (|z|_p/|u|_p)^q = ((20^{-1/5} + 5^{-1/5})/(14^{-1/5} + 2^{-1/5}))^5 = 0.50526... > 1/2.

So (A) fails, and in (B) the left side is 1.0105... > 1. The script `abstract_flat.py` finds block examples of this type from n = 17 on (p near 1) and for p = 3/2 at n = 43. Earlier tests with n <= 7 could not see them. Consequence: a proof of the conjecture for all n must use more about the Jacobians than (F1)-(F3). The matrices above are not claimed to be Jacobians of a convolution.

## Search for a counterexample to the conjecture

`opt.cpp` works in 113-bit arithmetic with exact gradients and minimises, over both root vectors and their relative scale,
E = (H - F - G)(F + G)/(FG), F, G, H = Phi^{-1/(p-1)} of f, g, h.
Then the conjecture is E > 0; unlike the ratio H/(F+G), E does not tend to its critical value when one polynomial is negligible. Starts: random, skewed, two-block and nearly uniform root sets. Grid: n in {3,4,5,8,12,20} for p in {1.02,1.1,1.2,1.4,1.7,1.99} (12 starts of each of 2 kinds), n in {10,16,20} for p in {1.05,1.5,1.9} (6 starts of each of 4 kinds), and smaller runs. No negative value occurred. For each (n,p) the best value was reached from most starts and from every kind of start used, at (where the roots were printed) f = g symmetric. Some runs stopped at larger positive values (for n = 10, p = 1.05 several near 9.350 against the minimum 6.752), so other local minima are not excluded, and for n = 20 some starts were lost because the root finder failed. Examples of min log E: n = 20: 14.45 (p = 1.02), 0.433 (p = 1.5), -4.268 (p = 1.99).

This suggests a sharper statement (observation, not proved): **E is minimised, for fixed n and p, at f = g with f symmetric.** There Theorem 1 gives E > 0, so this observation would imply the conjecture.

## Checks and limits

`verify.py` tests numerically (60 digits): (F1), (F2), the antisymmetry and the claim of Theorem 1 on 60 symmetric-output pairs with n <= 8; the formulas, the bound on 18cT+12T^2 and superadditivity for n = 3 on 400 pairs; and the 25 x 25 example. (F1)-(F3) are quoted from the two cited papers, not reproved. The proofs have not been checked by a second person or in Lean.

Prior art: a search on arXiv number, title and wording found no proof or counterexample for 1 < p < 2. The GitHub issue search by wording worked and, judging by titles, showed only p = 2 results and the n = 3, p = 3/2 report; the GitHub search by arXiv number was cut by a rate limit. Zenodo, the Palomar registry and Semantic Scholar were not reachable.

## References

* B. Hashemi, Spectral Structure in Finite Free Information Inequalities and p-Stam Phase Transitions, arXiv:2604.11922.
* J. Garza-Vargas, N. Srivastava, Z. Stier, finite free Stam inequality, arXiv:2602.15822.
* Hashemi, Hyun, When Finite Free Curves Split, arXiv:2609.10367.

Reproduce: `python3 verify.py` (mpmath, numpy); `python3 abstract_flat.py`; `g++ -O2 opt.cpp -o opt -lquadmath && ./opt n p starts seed mode [maxit]`.
