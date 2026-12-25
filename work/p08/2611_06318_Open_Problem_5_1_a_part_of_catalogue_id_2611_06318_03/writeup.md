# Open Problem 5.1(a) of arXiv:2611.06318: the literal answer is no, because the core of the datum is not controlled

**Source.** R. Ben Belgacem, M. Majdoub, *Critical decay and amplitude threshold for a porous medium
equation with a singular weighted source*, arXiv:2611.06318 (v2 read), Section 5.2, Open Problem 5.1(a).

**Verdict.** Ill-posed as printed. The literal question has the answer "no", for a reason the authors
clearly did not intend: the condition concerns only large r, while blow-up can be forced by u_0 on a bounded set. The
construction is essentially the paper's own proof of Proposition 1.2. This is a remark, not a solution of the
problem the authors have in mind. Section 3 identifies what remains when the core is controlled.

## 1. Statement

N >= 3, m > 1, -2 < sigma < 0, p > p_c = m(sigma+N)/(N-2), a := alpha_c = (sigma+2)/(p-m), and

    u_t = Delta(u^m) + |x|^sigma u^p,   u(0) = u_0 >= 0.                                  (1.1)

The solution is the monotone limit of the solutions u_eta of the regularised problems

    u_t = Delta(u^m) + (|x|^2+eta^2)^{sigma/2} u^p/(1+eta u^{p-1}),  u(0) = u_0 1_{B(0,1/eta)},   (R_eta)

and T_max(u_0) is the supremum of the T for which u_eta is bounded on (0,T) x R^N uniformly in eta (Assumption 2.1).
Data lie in A_r = L^{r+1} ∩ L^infty (nonnegative) for some r > r_0 = N(p-m)/(sigma+2) - 1; note N/a = r_0+1.
Put phi = min{1,|x|^{-a}} and L_* = sup{L>0 : T_max(L phi) = infinity}; by the paper 0 < L_* < infinity.

> **5.1(a).** Let u_0(x) = |x|^{-a} l(|x|) for |x| >= 1, with l slowly varying and l(r) -> L_*.
> Is it true that l(r) <= L_* for all large r implies global existence?

## 2. The literal answer is no

Facts used, all quoted from the paper:

* (B) comparison: u_{0,1} <= u_{0,2} implies T_max(u_{0,2}) <= T_max(u_{0,1});
* Theorem 2.1(b) (Iagar-Laurencot): bounded compactly supported data with
  E(v) = (1/2)||grad v^m||_2^2 - (m/(m+p)) ∫|x|^sigma v^{m+p} < 0 have T_max < infinity;
* Lemma 2.8: let zeta be smooth, 0 <= zeta <= 1, zeta not 0, supp zeta in {1<|x|<2}. For M, lambda > 0,
  E(M zeta(./lambda)) < 0 if and only if M^{p-m} lambda^{sigma+2} > M_0^{p-m}, where M_0 depends only on
  N, m, p, sigma, zeta. (By scaling the two terms of E are proportional to M^{2m} lambda^{N-2} and
  M^{m+p} lambda^{N+sigma}.)

**Proposition 1.** Let l_0 : [1,infinity) -> (0,infinity) be any measurable function, slowly varying at infinity, with
l_0(r) -> L_*, and let eps > 0. There are R >= 1 and u_0, in A_r for every r > r_0, such that

    sup u_0 = eps,   u_0(x) = |x|^{-a} l_0(|x|) for |x| >= R,   T_max(u_0) < infinity.

*Proof.* Since r^{-a} l_0(r) -> 0 and sigma+2 > 0, choose R >= 1 with r^{-a} l_0(r) <= eps for all r >= R and
(R/2)^{sigma+2} eps^{p-m} > M_0^{p-m}. Set u_0 = eps on B(0,R) and u_0 = |x|^{-a} l_0(|x|) for |x| >= R.
Then sup u_0 = eps. As l_0 is bounded near infinity, u_0 <= C|x|^{-a} there, and a(r+1) > N for r > r_0, so
u_0 is in A_r. The function v(x) = eps zeta(2x/R) is supported in {R/2 < |x| < R}, so 0 <= v <= u_0.
By Lemma 2.8 with M = eps and lambda = R/2, E(v) < 0, hence T_max(v) < infinity by Theorem 2.1(b), and
T_max(u_0) <= T_max(v) < infinity by (B). ∎

The function l(r) = r^a u_0 on [1,infinity) equals l_0 for r >= R, so it is slowly varying with limit L_*, and u_0 has the form (5.2).

* With l_0 = L_* we get l(r) = L_* for all large r and blow-up. So the answer to (a) as printed is **no**.
  (A Lipschitz example: max{eps min(1,(|x|/lambda)^{-k}), min(eps, L_*|x|^{-a})}, k > a, lambda large.)
* With l_0 < L_*, approaching L_* at any slowly varying rate, the answer is still no, also for arbitrarily small sup norm.
  No condition on l near infinity alone, of the type "l below L_*", can imply global existence.
* The same applies to (b): l_{delta,beta} describes u_0 only for large r, and for *every* (delta,beta)
  some choice of the core gives blow-up. The set asked for in (b) therefore depends on the core, which has to be prescribed.

**What is already in the paper.** For eps >= L_* the case l_0 = L_* is the datum in the paper's proof of
Proposition 1.2 with gamma = alpha_c, L = L_*: for k > alpha_c that datum equals L_* phi for large |x|. The paper also
says in Remark 5.2 that the tail amplitude alone does not decide the outcome, and Proposition 5.1(i)
has a smallness condition on the core. What is added here is only the observation that this answers 5.1(a) as printed,
with any l_0 and any small sup norm.

## 3. The version with a controlled core

The natural repair is to ask also that the core lies below the plateau of a rescaled phi: for some R >= 1,

    l(r) <= L_* for r >= R   and   u_0 <= L_* R^{-a} on B(0,R).                          (C)

**Proposition 2.** The following are equivalent.
(i) Every u_0 of the form (5.2) with l(r) -> L_* that satisfies (C) for some R >= 1 has T_max(u_0) = infinity.
(ii) T_max(L_* phi) = infinity, that is, the supremum defining L_* is attained.

*Proof.* (i) => (ii): L_* phi satisfies (C) with R = 1 and l = L_*.

(ii) => (i): (C) says u_0 <= w, where w(x) = L_* min{R^{-a},|x|^{-a}} = R^{-a} L_* phi(x/R). By (B) it is enough that
T_max(w) = infinity, so we need invariance of {T_max = infinity} under w_0 -> mu^a w_0(mu x), here with mu = 1/R.
Consider the problem with three parameters

    u_t = Delta(u^m) + (|x|^2+b^2)^{sigma/2} u^p/(1+c u^{p-1}),   u(0) = w_0 1_{B(0,1/d)}.    P(b,c,d; w_0)

If u solves P(b,c,d; w_0), then mu^a u(mu^{a(m-1)+2} t, mu x) solves P(b/mu, c mu^{-a(p-1)}, d mu; mu^a w_0(mu .)),
because a p = a m + 2 + sigma. Hence the solution of (R_eta) for the rescaled datum is the rescaling of the solution of
P(b,c,d; w_0) with (b,c,d) = (mu eta, mu^{a(p-1)} eta, eta/mu). The source is nonincreasing in b (as sigma < 0) and
in c, and the datum is nonincreasing in d. By the comparison principle that gives monotonicity in eta, this solution is at most the solution of (R_{eta'}) for w_0,
where eta' in (0,1) is at most min(b,c,d). If T_max(w_0) = infinity, the latter are bounded on every
(0,T) x R^N uniformly in eta', so the rescaled solutions are bounded uniformly in eta on bounded time intervals. ∎

(The comparison principle is used here for the three-parameter problem. The source is, as for (R_eta), locally Lipschitz in u with a bounded
weight, so the argument quoted in the paper for (R_eta) is the same; I did not have the text of Iagar-Laurencot and rely on
the paper's account of it.)

So with the core controlled, (a) is the question whether the threshold is attained. The paper gives T_max(A phi) = infinity
when the Joseph-Lundgren condition fails (Proposition 1.3), where A is the amplitude of the singular steady state, but
L_* > A is expected there; when the condition holds, L_* = A is Conjecture 5.1. I have no result on attainment, so this
version stays **open**, and so does (b) with a prescribed core.

## 4. Checks

`check_energy.py` (radial quadrature, no PDE solved) confirms the scaling formula for E and, for four choices of (N,m,sigma,p)
with p > p_c, eps in {1, 0.1, 0.01} and two sample values in place of the unknown L_*, that the bump of Proposition 1 has
negative energy and lies below u_0, and that sup u_0 <= eps. All assertions passed. The proof does not depend on this.

No Lean formalisation: a faithful statement needs the regularised porous medium flow and T_max, and the proof uses
the negative-energy blow-up theorem and comparison for it, none of which is in Mathlib.

## 5. Uncertainty and prior art

The proof of Proposition 1 depends on results quoted from the paper and from Iagar-Laurencot, not reproved here.
Web searches (title, authors, content) and our tracker copies showed no later work settling the problem. The keyword searches
of GitHub issues failed (rate limit); Zenodo, the Palomar registry and Semantic Scholar could not be opened.

## References

* R. Ben Belgacem, M. Majdoub, arXiv:2611.06318v2: Assumption 2.1, Theorem 2.1(b), Lemma 2.8, Propositions 1.2, 1.3, 5.1, Remark 5.2.
* R. G. Iagar, Ph. Laurencot, reference [29] of that paper (well-posedness, comparison, negative-energy blow-up); known to me only through the paper.
