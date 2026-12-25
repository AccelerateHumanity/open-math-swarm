# arXiv:2604.11922, Conjecture 6.2 (p-Stam strict inequality): partial result

## Source and statement
B. Hashemi, "Spectral Structure in Finite Free Information Inequalities and p-Stam Phase Transitions",
arXiv:2604.11922 (v2), Conjecture 6.2: for every p in (1,2), every n >= 3 and every pair of monic
real-rooted f, g of degree n, g_p(f,g) > 0, where (eqs. (6)-(8), Def. 2.1)
Phi_{n,p}(f) = sum_i |sum_{j!=i} 1/(a_i-a_j)|^p and
g_p(f,g) = Phi(f [+]_n g)^{-1/(p-1)} - Phi(f)^{-1/(p-1)} - Phi(g)^{-1/(p-1)}.
Phi needs simple roots; with the convention 1/Phi = 0 at repeated roots, f=(x-a)^n gives g_p = 0, so the
strict statement is read for f, g with simple roots. The brief's description of the statement is accurate.
(Minor correction: for n=3 the problem up to translation and common dilation has 3 real parameters,
(sigma_1,tau_1,sigma_2,tau_2) modulo scaling, not one.)

## Prior art
prior.py (arXiv number and phrases), two WebSearch queries: no proof or counterexample for 1<p<2 seen.
Open Math Agents PRs 50675/46233 concern Conjecture 4.1 only (proved in arXiv:2609.10367, Thm A.1).
Not reachable: Zenodo, Palomar registry, Semantic Scholar; one GitHub phrase query rate-limited.

## Verdict: partial (the conjecture remains open)

### Proposition (strict positivity in the small-dilation regime)
Let 1<p<2, n>=2, f, g monic with simple real roots, and g_eps(x) = eps^n g(x/eps). Then
g_p(f,g_eps) = C eps^2 + o(eps^2) - eps^q F(g),
with q = p/(p-1) > 2 and an explicit C > 0; hence g_p(f, g_eps) > 0 for all sufficiently small eps > 0
(by symmetry also for f small against g).

Proof. Write F = Phi^{-1/(p-1)}. Phi is translation invariant and f [+] (g translated by c) is f [+] g
translated by c, so assume g centred (sum of roots r_i = 0). F(g_eps) = eps^q F(g) since Phi(g_eps) = eps^{-p} Phi(g).
Writing g = G(D) x^n, one has f [+]_n g = G(D) f (standard, equivalent to the coefficient formula).
For g_eps centred, G_eps(D) = 1 + eps^2 beta D^2 + O(eps^3) (polynomial in eps), with
beta = e_2(r)/(n(n-1)) = -|r|^2/(2n(n-1)). So h_eps := f [+] g_eps = f + eps^2 beta f'' + O(eps^3)
(coefficientwise). Since f has simple roots, the roots of h_eps are analytic in eps near 0 and
a_i(eps) = a_i - eps^2 beta f''(a_i)/f'(a_i) + O(eps^3) = a_i + kappa eps^2 s_i + O(eps^3),
with s_i = f''(a_i)/(2f'(a_i)) = sum_{j!=i} 1/(a_i-a_j) and kappa = |r|^2/(n(n-1)) > 0 (g is not a
point mass because its roots are simple).
Along a -> a + t s: ds_i/dt = -sum_{j!=i} (s_i-s_j)/(a_i-a_j)^2, so with phi(x)=|x|^{p-2}x (C^1 off 0,
and |x|^p is C^1 everywhere for p>1)
d/dt Phi = p sum_i phi(s_i) ds_i/dt = -(p/2) sum_{i!=j} (phi(s_i)-phi(s_j))(s_i-s_j)/(a_i-a_j)^2 =: D.
phi is strictly increasing, and s is not constant (sum s_i = 0 and s_1 < 0 for the smallest root), so D < 0.
Hence Phi(h_eps) = Phi(f) + kappa D eps^2 + O(eps^3) (Phi is C^1, the root curve analytic; o(eps^2) suffices),
and F(h_eps) - F(f) = C eps^2 + o(eps^2), C = -(1/(p-1)) Phi(f)^{-1/(p-1)-1} kappa D > 0.
Thus g_p(f,g_eps) = C eps^2 + o(eps^2) - eps^q F(g) > 0 for small eps, as q > 2. QED

Remark: at p=2, q=2 and the two terms are of the same order (consistent with Hermite equality there);
for p>2, q<2 and the term -eps^q F(g) dominates, so g_p(f,g_eps) < 0 for small eps: this gives a second
proof that the p-Stam inequality fails for every p>2, n>=2, at EVERY simple pair (f,g) after shrinking g
(not only at the Hermite pair of Prop. 5.5 of the paper).

Numerical check (smalleps.py, 60 digits, n=5): g_p(f,g_eps)/eps^2 converges to C for p=1.05,1.3,1.7,1.95.

### What this does and does not show
It rules out equality / violation near the boundary where one polynomial is negligible (the regime in
which the infimum of the ratio is 1). It does not prove the conjecture for any n on the full domain.
Reductions considered: the conjecture would follow from ||[J_f J_g]||_{l^p -> l^p} <= 1 on the
separately centred subspace V (optimise s = J_f(a u) + J_g(b v), a+b=1); Riesz-Thorin does not apply
directly since the extension T P_V has l^1 norm up to 2(1-1/n). Not pursued further.

## References
arXiv:2604.11922; arXiv:2609.10367 (Hashemi-Hyun); arXiv:2602.15822 (Garza-Vargas, Srivastava, Stier).

## Second pass (counterexample side): extended search, and re-check of the Proposition

### Re-check of the Proposition
I re-derived each step independently. (i) The identity f [+]_n g = G(D) f, with G(D) = sum_k (-1)^k b_k (n-k)!/n! D^k,
reproduces the coefficient formula of Def. 2.1 term by term. (ii) For g centred, e_2(r) = -|r|^2/2, so G_eps(D) = 1 + eps^2 beta D^2 + O(eps^3)
with beta = -|r|^2/(2n(n-1)). (iii) At a simple root, f''(a_i)/f'(a_i) = 2 s_i, so the root shift is -2 beta eps^2 s_i = kappa eps^2 s_i.
(iv) ds_i/dt = -sum_{j!=i}(s_i-s_j)/(a_i-a_j)^2 and the symmetrised formula for D are correct; D < 0 because phi is strictly increasing
and s_1 < 0 = mean(s). (v) Phi is C^1 in the roots for p > 1, so Phi(a(eps)) = Phi(a) + kappa D eps^2 + o(eps^2). (vi) F(g_eps) = eps^q F(g).
All steps hold; the only hypotheses used are: f has simple roots, g is not of the form (x-c)^n (needed for kappa > 0), and 1 < p < 2.
(If g has a repeated root, F(g) = 0 and the conclusion is even easier.) The p > 2 by-product needs g with simple roots (F(g) > 0).

### Extended counterexample search (search2.py, output in search_output/)
Objective: rho(f,g) = log F(f [+] g) - log(F(f)+F(g)) (rho > 0 iff g_p > 0), minimised over the root shapes of f and g
with the variance ratio lam = var(g)/var(f) held FIXED (otherwise every optimiser just drifts to lam -> 0, where rho -> 0 by the
Proposition). Nelder-Mead from random starts; configurations where f [+] g has a relative root gap below 1e-5 are rejected
as unreliable in double precision; every minimum below 1e-6 was recomputed in 80-digit arithmetic (mpcheck.py).
Ranges, including odd degrees and p closer to 1 and 2 than in the paper (which used even n in {6,...,20} and p in {1.05,...,1.8}):
- n = 3, 4, 5, 7: p in {1.001, 1.01, 1.05, 1.2, 1.5, 1.8, 1.95, 1.99, 1.999}, lam in {1e-4, 1e-3, 1e-2, 0.1, 0.3, 1};
- n = 6, 9: p in {1.01, 1.5, 1.9, 1.99}, lam in {1e-3, 1e-2, 0.1, 1}.
Result: every minimum is positive, with a clear margin at fixed lam. Examples (n=7): p=1.5, lam=1: 0.3326; p=1.999, lam=1: 3.47e-4
(the Hermite value there is (q/2-1)log 2 = 3.47e-4); p=1.01, lam=1: 9.44. The minima scale linearly in lam for small lam,
as the eps^2 term of the Proposition predicts (lam = eps^2). For p <= 1.2 the minimiser moves g toward the boundary where
g has a double root (F(g) -> 0), where the deficit tends to F(f [+] g) - F(f) > 0; for p >= 1.5 the minimisers are close to
Hermite-like shapes. The smallest values (5.1e-7 at p=1.999, lam=1e-4) were confirmed in 80 digits.
A separate check of the p -> 1 regime (p1.py): the minimum over pairs of max(log Phi_1(f)/Phi_1(h), log Phi_1(g)/Phi_1(h))
is about 0.29-0.35 for n = 3,...,8, so the l^1 Fisher information cannot be nearly preserved for both inputs at once and
no counterexample arises as p -> 1+. (One apparently negative double-precision value at n = 6 was a root-finding error;
recomputed in 80 digits both log-ratios are about 1.1.)
Conclusion of the search: no counterexample; the numerical picture strongly suggests the conjecture is true, with deficit
going to 0 only in the degenerate regimes (one polynomial negligible, or a root collision, where the limit value is still
positive or covered by the Proposition). This is evidence, not proof.

### Sources not reached
Zenodo, the Palomar registry, Semantic Scholar (blocked); arXiv web pages were seen only as search extracts (papers read
from the local bulk copy). WebSearch (two further queries, Dec 2026): no proof or counterexample for 1<p<2.
