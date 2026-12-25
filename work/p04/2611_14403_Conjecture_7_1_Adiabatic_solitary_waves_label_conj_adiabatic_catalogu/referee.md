# Referee report: Conjecture 7.1 of arXiv:2611.14403

**Verdict: not refuted.** I re-derived the existence proof by hand and found no false step. One citation in the "consequently" clause does not cover N=1 as quoted. The gap is routine and is filled below. This is an AI referee's check, not a formal or human peer review.

## Statement
Compared with p. 29 of the paper: it matches. Theorem 1 is stronger (fixed phase, rate). The reduction (7.4)-(7.5), including q=beta(1-beta)/(4(1+kappa tau)^2) and the sign of the potential, was recomputed. p<p_s(a) iff beta<1/2 (and p<1+4/N) is correct.

## Steps re-derived
- **Lemma 2, Prop. 3.** Recursion (3a),(3b), the order in which theta_j is fixed, and the barrier L_+(r^{m+1}R) are correct. The remainder estimate holds in both regions (Taylor where (1+|y|)^m<=s, decay of R elsewhere).
- **(9)-(12).** Signs and bounds are correct. In (11) the case |delta|>|A|/2 works for p<=2 and for p>2 (then N<=3). C_1 is independent of J. For small p, boundedness of |y||A|^{p-1} needs |A|^{p-1}<=R^{p-1}+|A-R|^{p-1} and the polynomial-times-R form of A-R, not just (4); this is immediate.
- **Identity (13).** Re-derived term by term. The sign of -(q'/2)||y delta||^2 is favourable backward in time.
- **N-term for p<2.** The split into two regions and the use of Young's inequality are correct.
- **(15) and bootstrap.** Constants recomputed: (q/2)m^2<=2cC_1^2 s^{-2k}/(k-1)^2, F=O(s^{-2k-1}), mass terms O(s^{-2k-2}) with K=k+2. The choice k, then J, then s_* is not circular.
- **Limit.** Compactness Sigma into L^2, L^2 continuous dependence, the phase bound O(s^{1-k}) and the final gauge rotation are correct. Non-scattering follows from Prop. 7.4 (p<p_s implies p<1+4/(N+2a)).
- **Prop. 5** (N=1, removing a(p-1)>1/2). Exponents are correct: 3/4=(5-p)/4+(p-2)/4, and l*a(p-1)>1 iff p>p_s(a).

## Remark to be repaired in the write-up (not fatal)
Section 7 takes scattering solutions in the gap from Remark 1.4(ii), but that remark opens with "Let theta=1 and N>=2". For N=1 the paper as quoted does not supply them. A short argument does: by the lens transform of Remark 7.1(iv), v corresponds to i W_s+W_yy+(1-s)^{-(2-sigma-alpha)}|W|^{p-1}W=0 on [0,1), and 2-sigma-alpha<1 iff p>p_ns(a). The coupling is then integrable at s=1. Since H^1(R) is embedded in L^infinity, ||f(W)||_{Sigma}<=C||W||_{H^1}^{p-1}||W||_{Sigma} and f is Lipschitz in L^2 on H^1-balls. A fixed point on [1-eps,1] therefore gives a solution with any prescribed W(1) in Sigma, W(1)!=0. This is a non-trivial v that scatters, and it extends to t=0 by global well-posedness. For N>=2 the claim still depends on the citation of Bamri-Tayachi, Theorem 1.9, which I could not open either.

Also, the write-up says draft.lean contains the statement only. It also contains lemmas on the abstract bootstrap; the main theorem is still `sorry`.

## Own computations (referee/ref.py, referee/direct.py; independent code, N=1)
- J=4, (p,beta)=(3,.2),(3,.4),(1.5,.3),(2.2,.25),(4,.1): residual slopes 5.0-5.1, as predicted (J+1=5). For p=4 this needs the finer grid (n=900, L=30); on the default grid the slope is spoiled by a resolution floor of about 3e-8.
- Identity (13) for a generic perturbation: the finite-difference derivative converges to the right side at second order in the step (relative error about 1e-3, 3e-4, 8e-5 for H=2e-2, 1e-2, 5e-3; p=3, beta=.2).
- Direct split-step solution of the v-equation in the original variables (p=3, beta=.2, t from 60 to 1500), started on A: the distance to the orbit of v_app falls from 9.9e-4 to 2.2e-5, with distance*s^2 constant (0.38-0.39), as the term s^{-2}a_2 predicts.

These runs test formulas; they prove nothing.

## Prior art
The repository lookup returned no hit. Its GitHub issue search for the arXiv number was rate limited both times; two content phrasings went through with no result. Four web searches (extracts only) showed no proof. Zenodo, Palomar and Semantic Scholar were blocked. Novelty is therefore not established, only not contradicted.

## Relied on, not reproved
Well-posedness in L^2/H^1/Sigma for p<1+4/N, the energy identity in Sigma, uniqueness, non-degeneracy and Weinstein coercivity of the ground state, and Theorem 1.3 of the paper.
