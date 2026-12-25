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
