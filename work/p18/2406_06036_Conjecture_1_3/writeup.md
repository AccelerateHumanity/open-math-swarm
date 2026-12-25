# Property S holds for all alternating groups

**Source.** A. Ayyer, H. K. Dey, D. Paul, *How large is the character degree sum compared to the character table sum for a finite group?*, arXiv:2406.06036v1, Conjecture 1.3: "Property S holds for all alternating groups."

**Definitions (from the paper).** s(G) is the sum of all entries of the complex character table of G (one column per conjugacy class). Gamma_e(G) is the sum of the degrees of the irreducible characters. Property S is s(G) <= 2 Gamma_e(G).

**Verdict.** Claimed proof, for every n. The argument also gives s(A_n)/Gamma_e(A_n) -> 1. No Lean proof yet (statement and some elementary lemmas only, in `draft.lean`). Not refereed.

## Notation

- t_n: number of x in S_n with x^2 = 1; t_0 = t_1 = 1, t_n = t_{n-1} + (n-1) t_{n-2}. As is classical, t_n is the sum of the degrees of the irreducible characters of S_n.
- For a partition mu of n: m_j its multiplicities, z_mu = prod_j j^{m_j} m_j! the centraliser order, and Gamma_mu the number of square roots in S_n of a permutation of type mu. All irreducible characters of S_n are afforded by real representations, so by Frobenius-Schur Gamma_mu = sum over lambda of chi_lambda(mu).
- s_n = sum over all mu of Gamma_mu (this is s(S_n)), and s'_n = s_n - t_n, the sum over mu != 1^n.
- c = c_n: number of self-conjugate partitions of n = number of partitions of n into distinct odd parts.
- T(mu) = sum of chi_lambda(mu) over self-conjugate lambda; F = T(1^n) >= 0.
- e_mu for even mu: 2 if the parts of mu are distinct and odd, otherwise 1. It is the number of A_n-classes of type mu (n >= 2).
- W_n = sum of e_mu sqrt(z_mu) over even mu != 1^n. Z_n = sum of sqrt(z_mu) over all mu, and Z'_n = Z_n - sqrt(n!). Clearly W_n <= 2 Z'_n.

## (R) Reduction

Let n >= 2. Restricted to A_n, chi_lambda = chi_lambda' is irreducible if lambda is not self-conjugate, and is chi_lambda^+ + chi_lambda^- if it is; this lists Irr(A_n) once each. So for every g in A_n of type mu

  sum over chi in Irr(A_n) of chi(g) = (Gamma_mu + T(mu))/2.

This holds on each half of a split class too, because both chi_lambda^+ and chi_lambda^- are summed. Hence

  2 Gamma_e(A_n) = t_n + F,  2 s(A_n) = sum over even mu of e_mu (Gamma_mu + T(mu)).

Odd permutations have no square roots, and a permutation with distinct odd cycle lengths has exactly one. So sum e_mu Gamma_mu = s_n + c. By Cauchy-Schwarz and column orthogonality in S_n, |T(mu)| <= sqrt(c z_mu). Therefore

  2 s(A_n) <= t_n + F + s'_n + c + sqrt(c) W_n,

and **Property S for A_n follows from**

  (*)  s'_n + c_n + sqrt(c_n) W_n <= t_n + F.

## Cases 1 <= n <= 59

- n = 1: trivial. n = 2: c = s' = 0.
- n = 3: s' = 1, c = 1, W = 2 sqrt 3, F = 2, t = 4: 5.47 <= 6.
- n = 4: s' = 3, c = 1, W = sqrt 8 + 2 sqrt 3, F = 2, t = 10: 10.30 <= 12.
- 5 <= n <= 59: `verify.py` evaluates the left side of (*) from product generating functions. Divided by t_n it is at most 0.606 (at n = 5; column "sharp" of `verify_output.txt`), so (*) holds with F dropped. This is floating point, but the margin is far beyond rounding error.

As an independent check, `verify.py` also computes s(A_n) and Gamma_e(A_n) exactly by Murnaghan-Nakayama for 2 <= n <= 20. Property S holds each time; the largest ratio is 4/3, at n = 4. For A_5 it gives 19 and 16, matching the known table. These values are not needed for the proof.

## Case n >= 60

**(A) c_n <= exp(pi sqrt(n/6)).** For u > 0, c_n e^{-nu} <= prod_{k>=1} (1 + e^{-(2k-1)u}). The function f(v) = log(1 + e^{-v}) is convex, so 2u f((2k-1)u) <= integral of f over [(2k-2)u, 2ku]. Summing over k and using that the integral of f over [0, infinity) is pi^2/12 gives log c_n <= nu + pi^2/(24u). Take u = pi/sqrt(24n). In particular sqrt(c_n) <= exp(0.6413 sqrt n).

**(B) t_n >= 0.6 sqrt(n!) exp(0.8 sqrt n) for n >= 60.** At n = 60 and 61 the ratio t_n / (sqrt(n!) e^{0.8 sqrt n}) is 0.609 and 0.614. For n >= 62, by induction and the recurrence, it is enough that, with b = 0.8,

  e^{-b(sqrt n - sqrt(n-1))}/sqrt n + sqrt(1-1/n) e^{-b(sqrt n - sqrt(n-2))} >= 1.

Use sqrt n - sqrt(n-1) <= 1/(2 sqrt(n-1)), sqrt n - sqrt(n-2) <= 1/sqrt(n-2), e^{-y} >= 1-y and sqrt(1-1/n) >= 1-1/n. The left side is at least 1 + 1/sqrt n - b/(2 sqrt(n(n-1))) - 1/n - b/sqrt(n-2). After multiplying by sqrt n, this is >= 1 provided

  1 - b sqrt(n/(n-2)) >= 1/sqrt n + b/(2 sqrt(n-1)).

At n = 62 this reads 0.1867 >= 0.1783. The left side increases with n and the right side decreases.

**(C) Z_n <= 3 sqrt(n!) for all n, and Z'_n <= sqrt(n!)/2 for n >= 60.** Let mu != 1^n, let j >= 2 be its smallest part other than 1, and let mu^- be mu with one part j removed. Then z_mu = j m_j z_{mu^-} <= n z_{mu^-}, and for fixed j the map mu -> mu^- is injective. So

  Z'_n <= sqrt n * sum_{i=0}^{n-2} Z_i.

Put R_m = (sum_{i<=m} sqrt(i!))/sqrt(m!). Then R_m = 1 + R_{m-1}/sqrt m; R_8 < 1.6, hence R_m <= 1.6 for all m >= 8. The bound Z_n <= 3 sqrt(n!) is checked directly for n <= 10 (the maximum is 2.748, at n = 4). For n >= 11, induction gives Z'_n <= 3 * 1.6 * sqrt n * sqrt((n-2)!) = 4.8 sqrt(n!)/sqrt(n-1) <= 1.52 sqrt(n!), so Z_n <= 3 sqrt(n!). For n >= 60, R_{n-2} <= 1 + 1.6/sqrt 58 < 1.22, so Z'_n <= 3.66 sqrt(n!)/sqrt 59 < sqrt(n!)/2.

**(D) s'_n <= t_{n-1} for n >= 1.**

*Facts about t.*
 (i) t is nondecreasing, so t_m >= m t_{m-2} for m >= 2. Hence t_{k+j} >= (k+j) t_{k+j-2} >= (k+j) t_k for j >= 2.
 (ii) sqrt m <= t_m/t_{m-1} <= sqrt m + 1. Induction with r_m = 1 + (m-1)/r_{m-1}: the upper bound for r_{m-1} gives r_m >= sqrt(m-1) + 1/(sqrt(m-1)+1) >= sqrt m, and the lower bound gives r_m <= 1 + sqrt(m-1).
 (iii) U_m = sum_{i<=m} t_i satisfies U_m <= 2 t_m for m >= 1. This is direct for m <= 4, and then U_m/t_m <= 1 + 2/sqrt m <= 2.

*Recursion for square roots.* Let mu != 1^n, let j >= 2 be its smallest part other than 1, m = m_j, g of type mu, and C a j-cycle of g. If x^2 = g, then x permutes the cycles of g and preserves their lengths.
 - If x maps C to itself, then x restricted to C is a power of g restricted to C. This requires j odd, and then x on C is unique.
 - If x maps C to another j-cycle C', there are m-1 choices of C' and j choices for the image of one chosen point of C. After that x is determined on C and C'.

So Gamma_mu = [j odd] Gamma_{mu - j} + j(m-1) Gamma_{mu - 2j}, the second term being absent if m = 1. Here j(m-1) <= n-j, and for fixed j both removals are injective. Summing over mu,

  s'_n <= sum_{odd j, 3<=j<=n} s_{n-j} + sum_{2<=j<=n/2} (n-j) s_{n-2j}.

*Induction.* For 1 <= n <= 17 the claim s'_n <= t_{n-1} is checked directly (column "s'/i_(n-1)"; the largest value is 0.75, and s'_1 = 0). Let n >= 18 and suppose the claim holds below n. Then s_i <= 2 t_i for all i < n (also for i = 0). By (i), (n-j) t_{n-2j} <= t_{n-j}. So, by (iii) and (ii),

  s'_n <= 2( t_{n-2} + 2 U_{n-3} ) <= 2( t_{n-2} + 4 t_{n-3} ) <= 2 t_{n-1} ( 1/sqrt(n-1) + 4/sqrt((n-1)(n-2)) ) <= 0.98 t_{n-1}.

(The paper's proof of Theorem 3.10 gives the same bound s_n <= t_n + t_{n-1} for n >= 4; (D) keeps this write-up self-contained.)

**Conclusion for n >= 60.** By (D) and (ii), s'_n <= t_n/sqrt n <= 0.130 t_n. By (C), sqrt(c) W_n <= 2 sqrt(c) Z'_n <= sqrt(c) sqrt(n!). By (A) and (B),

  sqrt(c) sqrt(n!)/t_n <= e^{-0.1587 sqrt n}/0.6 <= 0.488.

Also sqrt(c) <= 0.01 sqrt(n!), since n! >= (n/e)^n, so c <= 0.01 sqrt(c) sqrt(n!). The left side of (*) is then at most (0.130 + 1.01 * 0.488) t_n < 0.63 t_n. So (*) holds, and Property S holds for A_n. QED

**Corollary.** s(A_n)/Gamma_e(A_n) -> 1. Indeed |2 s(A_n) - 2 Gamma_e(A_n)| <= s'_n + c + sqrt(c) W_n, and the estimates above show this is o(t_n), while 2 Gamma_e(A_n) >= t_n.

## Verification code

`verify.py` (run as `python3 verify.py 20`); its output is `verify_output.txt`. In the bound table, "crude" is the left side of (*) divided by t_n with W_n replaced by 2 Z'_n, "sharp" uses W_n itself, and "kappa" is t_n/(sqrt(n!) e^{0.8 sqrt n}). The code writes i_n for t_n.

## What remains uncertain

- The proof has been checked by its author (an AI agent) and numerically, not by a referee or by Lean.
- The range 5 <= n <= 59 uses floating-point evaluation of one explicit inequality, with a margin of about 40 percent or more.
- Prior art: web searches found only the source paper and its FPSAC 2024 abstract and poster. A GitHub issue and repository search (after earlier rate limits) found nothing that names the paper; its two hits only state the character tables of A_4 and A_5. Zenodo, Palomar and Semantic Scholar could not be reached, so an existing proof elsewhere cannot be excluded.

## References

- arXiv:2406.06036 (statement, definitions, Theorem 3.10).
- Standard facts used without proof: Frobenius-Schur count of square roots; realisability of the representations of S_n over the reals; restriction of characters from S_n to A_n; column orthogonality; the bijection between self-conjugate partitions and partitions into distinct odd parts. See for example James and Kerber, *The Representation Theory of the Symmetric Group* (cited from memory, not opened here).
