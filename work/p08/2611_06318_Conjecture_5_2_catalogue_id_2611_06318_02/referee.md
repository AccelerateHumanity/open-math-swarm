# Referee report: Conjecture 5.2 of arXiv:2611.06318v2 (catalogue id 2611.06318-02)

**Verdict: the disproof holds (not refuted).**

## Statement
I compared against the paper text (v2, Section 5.1). Conjecture 5.2 says: under the hypotheses of Conjecture 5.1
(N>=3, m>1, sigma in (-2,0), p Joseph-Lundgren: p>p_** and (5.1)), for u_0 in A_r with u_0<=S and
|x|^{alpha_c}u_0 -> A, the solution is global and |x|^{alpha_c}u(t,x) -> A, locally uniformly in R^N\{0}.
This matches the claim. "The solution" is the monotone limit of Assumption 2.1. No extra hypothesis on u_0 appears.

## Main counterexample: B_c = A(c+|x|^theta)^{-1/(p-m)}
* **Identity.** I re-derived it by hand. With V=A^m R^{-beta} and R=c+r^theta:
  V''+(N-1)V'/r = -A^m a[(N+sigma) r^sigma R^{-beta-1} - (a+theta) r^{sigma+theta} R^{-beta-2}], and
  B^p = A^m kappa R^{-beta-1}. The sum is A^m a r^sigma R^{-beta-2}(a+theta)(r^theta - R) = -c a(a+theta) A^m r^sigma R^{-beta-2}.
  Independent check: `referee/ref_identity_mp.py` uses mpmath numerical differentiation at 60 digits on 300 random
  admissible sets, with radii from 1e-3 to 1e3. The largest relative error is 2.9e-55.
* **Supersolution on all of R^N (Def. 2.2).** v>0. v^m is bounded with |grad v^m| ~ r^{theta-1}, so v^m is in H^1_loc.
  The flux through the sphere of radius eps is O(eps^{N+sigma}) -> 0, so there is no Dirac mass at 0.
  |x|^sigma v^p is in L^1_loc because sigma>-2.
* **Admissibility.** v is bounded and v <= A|x|^{-alpha_c}. Since alpha_c(r+1)>N exactly when r>r_c, B_c is in L^{r+1}.
  We have B_c<S, and |x|^{alpha_c}B_c = A(r^theta/(c+r^theta))^{1/(p-m)} -> A. Also p_** > p_c, since sigma>-2, so every JL exponent has p>p_c.
* **Lemma 2.4.** I read the statement. (H1) holds, (H2) holds in its second alternative (v in L^inf(B1), v^m in H^1(B1),
  supersolution in R^N), and (H3) holds with equality. The paper itself uses exactly this pattern in Corollary 1.3,
  Proposition 1.3 and Theorem 1.9. It gives u<=B_c. The blow-up alternative of Assumption 2.1(A) then gives T_max=inf.
  On a compact K in R^N\{0}, |x|^{alpha_c}u <= A(1-delta_K), so u does not converge to A. The conjecture fails for all admissible parameters.

## Side results (checked by hand)
* **Prop. 3.** It uses (1+z)^{-g} >= 1-gz and the choice c <= k(p-m)r_0^theta. Inside the ball of radius r_0 it uses B_c(r_0) -> S(r_0). Correct.
* **Prop. 4.** The Emden reduction y''+dy'-kappa y+y^q=0 is correct, with sigma-aq=-a-2. So is
  w''+dw'+lambda1 lambda2 w = h >= 0, where Y^q=kappa Y. Writing g=w'+lambda1 w gives g'+lambda2 g=h, and the sign argument and the monotonicity of y are correct.
  The cases are complete, including equality in (5.1), where the roots are real. This is the classical fact that under the JL condition the regular steady states lie below the singular one. It gives a second, stationary counterexample. The paper's own Remark 3.4 reports this numerically and does not notice the conflict with Conjecture 5.2.
* **Cor. 5 / theta<lambda1.** The scaling lambda^a V(lambda r) and the inequalities P(theta)=theta(theta+a)>0 and lambda2>theta are correct.
  I checked the rate bound under strict (5.1) only at the level of the sketch. It is not needed for the disproof.

## Minor remarks (not flaws)
* The Lean draft has one `sorry`, the comparison lemma. The disproof is therefore not Lean-verified, as the write-up says.
* The disproof relies on the paper's Lemma 2.4 and Assumption 2.1, that is, on reference [29] and Otto's chain rule. This is legitimate, since the conjecture is posed inside that framework.

## Prior art
* `cloud/prior.py` found nothing on the arXiv number or the content. Most GitHub content queries failed on the search quota.
  Zenodo, Palomar and Semantic Scholar were blocked and not searched.
* Two web searches returned only the paper itself and unrelated work. I saw extracts only.
* In the semilinear case (m=1, sigma=0), it is classical that for p >= p_JL convergence to the singular state depends on finer tail
  asymptotics, not on the amplitude alone (Gui-Ni-Wang, Polacik-Yanagida, Fila-Winkler-Yanagida). This makes the conjecture's failure
  expected. I found no source that states this counterexample for the weighted porous medium equation.
