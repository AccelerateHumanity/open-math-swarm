# Referee report: arXiv:2401.01135, Conjecture 54

**Verdict: the proof holds. Not refuted.**

## Statement
I compared the brief with the paper (v2, local text, around line 4119). Conjecture 54 reads: "Let C_f be the linear code in Theorem 40 such that (e, eps*eta0(-1)) != (2,-1). Then the minimum weight codewords in C_f (or C_f^perp) hold a 1-design." Theorem 40 assumes f in RF and e >= 2, and C_f is the code of Eq. (5). The brief matches. The excluded case is the one where Corollary 41 already gives 2-designs through Assmus-Mattson. So the exclusion is about what had been proved, not about the claim failing there.

## Step-by-step re-derivation
1. sigma_y(W_g(beta)) = eps_g eta0(y)^e sqrt(p*)^e zeta^{y g*(beta)}. This follows from sigma_y(sqrt p*) = eta0(y) sqrt p*, a standard Gauss-sum fact. Correct.
2. W_{f*}(z) = q zeta^{f(-z)}/(eps sqrt(p*)^e) = eps eta0(-1)^e sqrt(p*)^e zeta^{f(-z)}. I re-derived this by inverse Fourier, using q = eta0(-1)^e (p*)^e. Correct.
3. The parametrisation is injective because a bent function is not affine. Correct.
4. The number of zeros of a(f + Tr(b'x) + c') is p^{e-1} + (eps sqrt(p*)^e/p) sum_{y!=0} eta0(y)^e zeta^{y u}, with u = f*(-b') + c'. I rechecked this with the substitution y -> ya. So the weight depends only on u. Correct.
5. Vanishing at x0 fixes c'. Then M_{x0}(s) = #{beta : f*(beta) + Tr(beta x0) = f(x0) + s}. Expanding by orthogonality and applying (1) to f* at the point -x0 gives zeta^{y f**(-x0)} = zeta^{y f(x0)}, which cancels the f(x0) term. So M is independent of x0. The words with a = 0 are affine, and their incidence is clearly constant. Correct.
6. On the dual side, the punctured code C' at x0 has a weight distribution independent of x0. Puncturing is injective because every nonzero weight is at least 2 (e >= 2). (C')^perp is the dual code shortened at x0. MacWilliams then shows that the number of dual words of weight w vanishing at x0 is constant. This is the standard argument and it is correct.
7. Minimum-weight words with the same support are proportional, so the block counts are the codeword counts divided by p-1. lambda >= 1 holds because the codes are nonzero (e+2 < q). Correct.

One cosmetic slip: Section 2 of the write-up says "e >= 1", but the injectivity of puncturing in step 6 uses e >= 2. The conjecture assumes e >= 2, so this does not matter.

## Independent computation
I wrote referee/check.py from scratch, with my own field arithmetic. It builds all p^{e+2} codewords, checks bentness by a full Walsh spectrum, checks that the point incidence is constant for every weight class of C_f, and enumerates every 3-subset of coordinates to find the weight-3 dual words directly. Cases:
- p=3: e=2,3,4
- p=5: e=2
- p=7: e=2
- functions: Tr(x^2), Tr(w x^2), and the non-RF f(x) = Tr((x+1)^2) + Tr(x) + 1
- the Coulter-Matthews function Tr(x^14) over F_81
- Example 53

Every case passes. The values match the paper:
- Example 48: 1-(27,15,15), with lambda_perp = 4
- Example 50: 1-(25,16,16), with lambda_perp = 12
- Example 52: 1-(49,36,36), with lambda_perp = 30
- Example 53: 1-(81,51,102), with lambda_perp = 10
- the excluded case (e=2, eps*eta0(-1) = -1): no weight-3 dual words, and d = p^2-p-1 = 19 for p=5, as in Corollary 41.

## Prior art
I ran cloud/prior.py. The only hit was an arXiv-notification issue, and it is irrelevant. GitHub search was partly rate-limited. Zenodo, Palomar and Semantic Scholar are blocked, so I could not check papers that cite the source. Several web searches returned only the source paper (abstract and extracts, not read in full) and unrelated work. I found no resolution of Conjecture 54. The method (constant incidence for every weight class, transferred to the dual by MacWilliams on punctured and shortened codes) is classical. Its application here appears new, but novelty cannot be confirmed because the citing-paper search was blocked.
