# arXiv:2605.10608, Conjecture 6.4 (= Conjecture 1.1): already solved

**Source.** R. Mickler, *Hidden Structure of Jack Littlewood-Richardson Coefficients*, arXiv:2605.10608v1.

**Statement (pivot reading).** Let lambda' arise from lambda by moving one removable box from row a to a lower row b,
with pivot box p = (a, lambda_b + 1), and let h = alpha(lambda_a - lambda_b - 1) + (b - a) be the shared hook.
If two triples differ by such a move in exactly one slot, then g_{mu1 nu1;lambda1} = g_{mu2 nu2;lambda2} mod h, where
g_{mu nu;lambda} = <J_mu J_nu, J_lambda>_alpha. In the printed statement b1 and b2 must be read as this common pivot box
(Def. 6.1 of the paper, "pivot at b in sigma1 cap sigma2").

**Verdict: already_solved**, by the author of the conjecture: R. Mickler, *Congruences of shifted Jack
Littlewood-Richardson coefficients*, arXiv:2606.17822 (v3, 7 Dec 2026, was read here), Theorem 1. It says explicitly that
it proves Conjectures 6.4 and 6.6 of 2605.10608. The ordinary case is its Corollary 2 and the remark after it.

**Argument there for the ordinary case (we followed each step; Lassalle's and Knop-Sahi's theorems taken as cited).**
1. With z_i(lambda) = alpha lambda_i - i, z_a(lambda) - z_b(lambda') = h and z_b(lambda) - z_a(lambda') = -h; all other
   coordinates agree. So F(lambda) = F(lambda') mod h for each shifted symmetric F with coefficients in Q[alpha^{+-1}].
2. Lassalle: sh(p_mu)(lambda) = alpha^{-|lambda|} <e^{p_1} p_mu, J_lambda> is alpha-shifted symmetric. Its values are Laurent
   in alpha (Knop-Sahi), and partitions are Zariski dense, so its coefficients are Laurent.
3. For |mu| = |lambda|, [p_mu] J_lambda = z_mu^{-1} alpha^{|lambda|-l(mu)} sh(p_mu)(lambda). By 1, and since h is coprime to
   alpha, J_lambda = J_lambda' mod h coefficientwise. Pairing with polynomial data gives the congruence in every slot.

**Scope.** Conjecture 6.6 (shifted Jacks) is proved there too. For Macdonald polynomials the paper proves a normalized congruence
and explicitly does not claim equivalence with Conjecture 6.9.

**Other prior art checked.** `statements/arxiv-2605.10608.lean` in lefttosolve2/open-math-agents formalizes the strong Stanley
conjecture, not this statement. Zenodo, Palomar and Semantic Scholar could not be reached, and the GitHub keyword search was
rate-limited. No Lean proof was attempted and no new computation was run.
