# Conjecture 1.10 of "Online Permutation Embedding" (alternating increasing permutations minimise beta)

**Source.** D. J. Altschuler, Q. Dubroff, K. Tikhomirov, *Online Permutation Embedding: Optimal Stopping and
Scaling Laws*, arXiv:2608.19050 (20 August 2026), Conjecture 1.10 (parts 1, 2, 3).

**Verdict.** All three parts are true. The proof is analytic apart from a finite check
(`verify.py`, interval arithmetic; at most 330 values of the recursion).

## Statement

Pi_k is the set of permutations of [k]. beta(pi) is the least expected time of an online algorithm that reads i.i.d.
Uniform[0,1] numbers and irrevocably selects a subsequence order-isomorphic to pi.
Alt_{2m} = (2,1,4,3,...,2m,2m-1), Alt_{2m+1} = (2,1,...,2m,2m-1,2m+1), Alt_1 = (1).

1. c_alt = lim beta(Alt_n)/n^2 exists and equals min_{0<x<1} (1+x)(1-log x)/(8(1-x)) = 0.48831...
2. c_- := lim_k min_{pi in Pi_k} beta(pi)/k^2 equals c_alt.
3. For every k >= 1, beta(Alt_k) = min_{pi in Pi_k} beta(pi).

## What is used from the paper

The Bellman equation (Theorem in Section 3 of the paper): beta(empty)=0 and
beta(pi) = G(beta(L), beta(R)), where L, R are the patterns of the entries of pi below / above pi(1), and G(p,q)
(p,q >= 0) is the g with F(g;p,q)=1, where

    F(g;p,q) = int_0^1 ( g - p/x - q/(1-x) )_+ dx.

F is continuous and nondecreasing in g, nonincreasing in p and q, symmetric in (p,q); for 0<g<g',
(g-f)_+ <= (g/g')(g'-f)_+ for f >= 0, so F(g) <= (g/g')F(g') and the root of F=1 is unique. Hence
F(g;p,q)<=1 iff g<=G(p,q), F(g;p,q)>=1 iff g>=G(p,q), and G is symmetric and nondecreasing in both arguments.

Put b_0=0, b_1=1, b_k=G(1,b_{k-2}) for k>=2, so b_k = beta(Alt_k) (the first entry is 2, L=(1), R=Alt_{k-2}).
Put S_k = sqrt(b_k) and P(s,t) = sqrt(G(s^2,t^2)); so S_k = P(1,S_{k-2}).

## Three lemmas

**Lemma 1.** For fixed s >= 0 the function t -> P(s,t)-t is nonincreasing on [0,infinity).

*Proof.* Let m=P(s,t), r>0, m'=m+r, t'=t+r, lambda=m/m' in (0,1). Restrict to x'=lambda x, 0<x<1:

    F(m'^2;s^2,t'^2) >= int_0^1 ( m m' - s^2/x - lambda t'^2/(1-lambda x) )_+ dx.

With z=m(1-x)>0 one has lambda/(1-lambda x) = m/(z+r), and by Cauchy-Schwarz (t+r)^2/(z+r) <= t^2/z + r. So the
integrand's argument is at least m(m+r) - s^2/x - t^2/(1-x) - m r = m^2 - s^2/x - t^2/(1-x), and the integral is at
least F(m^2;s^2,t^2)=1. Hence P(s,t+r) <= m+r. QED

**Lemma 2.** Let d(0)=1/sqrt 2 and, for s>0, d(s)=s cosh u, where u>0 is the root of s^2(sinh 2u - 2u)=1. Then
P(s,t) >= t+d(s) for all t>=0. Also P(s,t)>=s+t.

*Proof.* d=d(s) satisfies int_0^infinity (2d - s^2/y - y)_+ dy = 1 (the roots are s e^{+-u}). Let m=t+d.
By AM-GM t^2/(1-x) >= 2tm - m^2(1-x), so m^2 - t^2/(1-x) <= 2md - m^2 x, and with y=mx
F(m^2;s^2,t^2) <= int_0^m (2d - s^2/y - y)_+ dy <= 1. So G >= m^2. The last claim: s^2/x+t^2/(1-x)>=(s+t)^2, so
F((s+t)^2;s^2,t^2)=0. QED

**Lemma 3.** S_k is nondecreasing, and D_k := S_{k+2}-S_k is nonincreasing in k. Consequently, for all j>=0, n>=0:
(a) S_{n+j+1}-S_n does not increase when n is replaced by n+2;
(b) X_j := S_{2j+1}-2S_j and Y_j := S_{2j+2}-S_j-S_{j+1} do not increase when j is replaced by j+2.

*Proof.* S_0<=S_1<=S_2 and P(1,.) is monotone, so S is nondecreasing by induction. D_k=P(1,S_k)-S_k is nonincreasing by Lemma 1.
(a) The change is D_{n+j+1}-D_n<=0. (b) X changes by D_{2j+1}+D_{2j+3}-2D_j<=0, Y by
D_{2j+2}+D_{2j+4}-D_j-D_{j+1}<=0. QED

## Part 3

**Proposition.** G(b_j,b_n) >= b_{j+n+1} for all j,n>=0.

*Proof.* By symmetry j<=n. For j=1 it is an equality. For j=0 and n=0,1 too (b_1=G(0,0)=1, b_2=G(1,0)). In the other cases the claim says
P(S_j,S_n) - S_n >= S_{n+j+1}-S_n. Let J=130 and N_j=max(j,60). The program `verify.py` certifies with interval arithmetic:

* (F1) F(b_{j+n+1};b_j,b_n)<=1 for j in {0,2,3,...,J-1}, j<=n<N_j (1769 cases, always 1-F>0.0049);
* (F2) S_{n+j+1}-S_n <= d(S_j) for those j and n in {N_j,N_j+1} (slack at least 0.00029);
* (F3) X_j<0, Y_j<0 for j in {J,J+1}.

Let j<J. For n<N_j use (F1). For n>=N_j, (F2) and Lemma 3(a) give S_{n+j+1}-S_n<=d(S_j), and Lemma 2 gives
d(S_j)<=P(S_j,S_n)-S_n. Let j>=J. By (F3) and Lemma 3(b), X_j<=0 and Y_j<=0, i.e. S_{n+j+1}-S_n<=S_j for n=j and
n=j+1, hence for all n>=j by Lemma 3(a); and S_j<=P(S_j,S_n)-S_n by Lemma 2. QED

By strong induction beta(pi)>=b_k for pi in Pi_k: if |L|=j, |R|=n, j+n+1=k, then
beta(pi)=G(beta(L),beta(R))>=G(b_j,b_n)>=b_k=beta(Alt_k). This is part 3, and part 2 follows from it once the limit in part 1 exists.

## Part 1

Let u>0 be the root of sinh 2u - 2u = 1 and d=d(1)=cosh u. By Lemma 2, D_k>=d, so S_k -> infinity, and D_k decreases to a limit
d'>=d. Suppose d'>d. Put t=S_k, m=t+d'; then m<=S_{k+2}, so F(m^2;1,t^2)<=1. Substitute x=y/m and keep only
y in [e^{-u},e^u]; for m>=2e^u, 1/(1-y/m)<=1+y/m+2y^2/m^2, and t<=m, m-t^2/m=2d'-d'^2/m, give

    1 >= F(m^2;1,t^2) >= int_{e^{-u}}^{e^u} ( 2d' - 1/y - y - (d'^2+2y^2)/m ) dy.

As k -> infinity the right side tends to 1 + 2(d'-d)(e^u-e^{-u}) > 1, a contradiction. So D_k -> cosh u, S_k/k -> cosh(u)/2
and beta(Alt_k)/k^2 -> cosh^2(u)/4.

Substitute x=e^{-2v}, v>0, in the function of part 1: it becomes H(v)=(1+2v)coth(v)/8, and
H'(v) = (sinh 2v - 2v - 1)/(8 sinh^2 v). The numerator is increasing in v, so H has its unique minimum at v=u, where
1+2u=sinh 2u and H(u)=2 sinh u cosh u coth u/8=cosh^2(u)/4. With u=0.864558..., this is 0.48831... QED

## Check of the finite part

`python3 verify.py` (needs mpmath; `rot.py` supplies floating point guesses only) encloses b_k for k<=330 in intervals of
width below 2e-19 and verifies every inequality in (F1)-(F3) with outward rounding. Every guessed bound is certified by the sign of
F-1 evaluated in interval arithmetic. `explore.py` is non-rigorous exploration.

## Prior art

* *EPOCH: Reliable Discovery through Evidence-Governed Search*, arXiv:2610.06986v2, Appendix J.6: derives the constant cosh^2(u)/4
  and the k log k correction for the alternating family as a "candidate", stating that the uniform error control
  is still needed, checks finite optimality for k<=5000, and says that extremality among all permutations is unresolved.
* the-omega-institute/trureturing, GitHub issue 26597 (4 November 2026): a preregistration for part 1; the issue text could not be opened,
  and no corresponding file was found by name in the repository.
* No proof of parts 2 or 3 was found. Zenodo, Semantic Scholar and the Palomar registry could not be searched from this machine.

## Formal proof

`solution.lean` (Lean 4 with Mathlib) states and proves the whole conjecture and was accepted by the project's checker
(id `own_arXiv_2608_19050_Conjecture_1_10_103d28a1`; axioms propext, Classical.choice, Quot.sound only).
It does not rely on the paper or on `verify.py`: beta(pi) is defined there as the infimum of the expected run-time over all families of
stopping times for an i.i.d. uniform stream, and the Bellman equation is proved from that definition (`beta_eq`). The finite check is redone in the
Lean kernel with integer certificates at scale 2^44 (generated by `gen.py`), with J=86, 271 direct cases, and
S_k bounded for k<=176. In the formal statement permutations act on {0,...,k-1}, and the approximate value is recorded as |c-0.4883|<0.00005.

## What remains uncertain

The mathematics is complete and machine-checked. What the checker cannot judge is whether the formal definitions express the paper's;
they are at the section "The probabilistic model and the statement" of `solution.lean`. The lower-bound proof covers algorithms adapted to the stream
(the paper's basic definition); the paper notes that extra randomisation does not change the optimum. The prior-art search was limited as described above.
