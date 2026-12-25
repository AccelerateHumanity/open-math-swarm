# Referee report: Problem 8(i) of arXiv:2611.21947

**Verdict: not refuted.** Every step was re-derived by hand; no false step in the proof and no gap that is not routine.

## Statement
Definition 1 and Problem 8 were read in the paper's text. The write-up and the Lean `Statement` agree with them (positive ratio, affine a,
bodies with interior). `sInf` over the empty set is handled by `ratios_nonempty`. No conflict with the paper: d(M,T) = n for symmetric M
(Corollary 3), d(C,T) <= n+2 (Theorem 10), and the pentagon has d(F,T) > 2 for n = 2.
`core` is what Section 3 gives: the contradiction starts from F_K(y) <= n + eps^3, so for a small eps every inscribed simplex has
F_K > n + eps^3, and 1 - sum c_i >= F_K.

## Steps checked
* (0.1)-(0.4), Lemma 1 (sum c_i = 1 - lambda), Lemma 2: correct.
* Prop. 3, interpolation: degrees fit (2(k-1)+2r+2 = 2m with r = m-k >= 0; phi has degree -1); the case split on w is complete.
* Prop. 3(a): dimensions equal, d_x Phi = 1 - HN; finiteness from compactness in X. Correct.
* Prop. 3(b): dim W = n(2n+2-k); strict drop for Y holds because x'_j (j not in sigma(I)) is free in W and the facet opposite x'_sigma(i) keeps
  n-1 >= 1 other vertices; the 2n+2-k directions in Psi are pairwise non-parallel on Y. Projection has dimension <= dim P - 1. Correct.
* Section 2: rows of a sum to 0, tr a^2 = 8, gamma_i orthogonal to nu_i, g odd with even gradient, x^a and -x^a treated consistently.
* Section 3: (3.1), Step 1, (3.2) and Step 3 correct; the last line is 0 >= -2<N beta,beta> = 16.

## Remarks (none breaks the result)
1. The summary's "at least n + 16 eps^2" is slightly too strong. What is proved is liminf (min F - n)/eps^2 >= 16, so n + c eps^2 for each c < 16
   and small eps. Do not use the constant 16 as a Lean target; n + eps^3 (or n + eps^2) is enough.
2. Step 1 cites the theorem on summands of balls. It can be avoided: m_i -> 0 and, for small w,
   h_eps(nu'+w) <= h_eps(nu') + <grad h_eps(nu'),w> + (C/2)|w|^2, hence slack_i >= <w,m_i> - (C/2)|w|^2; w = m_i/C gives
   slack_i >= |m_i|^2/(2C). This is the same inequality as in Step 2, so one lemma serves both steps.
3. Hint 5 (part (b) without dimension theory) is sound if done in this order: finitely many nondegenerate critical simplices first; then one pair and
   one shared line at a time, each change small enough to keep nondegeneracy, the number of critical simplices, and the lines already separated.
   For x^a, x^b with a shared line i, choose k with nu_k(x^a) not on a line of x^b (exists, otherwise x^b = +-x^a). The (i,k) block at H = 0 is
   c -> -<nu_i,c> nu_k, not parallel to nu_i when <nu_i,c> != 0. The Hessian change (1-s)H is made with a cut-off, for small s only.
4. Hints 1, 2 and 4 are correct as stated.

## Computation
`referee_check.py`: (0.2), (0.3), hint 1 and (2.1) for n = 3, 4, 6; the right side of (3.2) at w = 2N beta equals 16 for random t and random
H_i >= 0 with H_i nu_i = 0; the interpolation map has full rank 24 for n = 3, k = 8, degree 16 (random directions).
`check_generic.py` was rerun: (F-n)/eps^2 = 1.44 to about three digits for eps = 1e-4 and 2e-5, as claimed (n = 3, 4, 5). Four n = 5 runs at
eps = 1e-3 leave the neighbourhood, as the write-up says.

## Not checked
The draft was read but not compiled: the Mathlib build files were missing on the machine at that time. The claim that it compiles with one `sorry`
is therefore unconfirmed here. `check_perturbation.py`, cited in Section 5, is not in the brief folder, so those numbers were not reproduced.
Prior art was not searched.
