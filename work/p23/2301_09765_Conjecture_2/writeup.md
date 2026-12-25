# Conjecture 2 of "Enumeration of multi-rooted plane trees"

**Source.** A. Al Ghabra, K. Gopala Krishna, P. Labelle, V. Shramchenko, arXiv:2301.09765v3, Conjecture 2, eq. (34); Arnold Math. J. 10 (2024), 35-64.

**Statement.** For integers n, r, s with n >= 0,

    sum_{k=0}^{n} C(2n-2k+s, n-k) C(2k+r, k) = sum_{k=0}^{[n/2]} C(2n+2+r+s, n-2k).

C(a,k) = a(a-1)...(a-k+1)/k!. The paper computes negative upper entries by C(-a,b) = (-1)^b C(a+b-1,b), which agrees with this.

**Verdict: already solved.** The identity is true, and it follows at once from a theorem published ten years before the conjecture. The source paper does not cite that theorem. We found no text that points out the connection. The proof and Lean formalization below are a verification, not a new theorem.

## Prior art

R. Duarte and A. Guedes de Oliveira, "Short note on the convolution of binomial coefficients", arXiv:1302.2100 (journal version: J. Integer Seq. 16 (2013), Article 13.7.6), Theorem 1, eq. (5): for integers a, n >= 0 and real k, l,

    sum_{i+j=n} C(ai+k-l, i) C(aj+l, j) = sum_{i=0}^{n} (a-1)^(n-i) C(an+k+1, i).

Take a = 2, k = r+s, l = r. The left side is the left side of the conjecture, and the right side is sum_{i=0}^{n} C(2n+1+r+s, i). By Pascal's rule this equals sum_k C(2n+2+r+s, n-2k); that is eq. (37) of the source paper itself.

The case z = 2, x = r, y = 2n+s of the older Jensen identity
sum_k C(x+kz,k) C(y-kz,n-k) = sum_k C(x+y-k,n-k) z^k
(stated as (1.3) in V. J. W. Guo, arXiv:1005.2745) also gives sum_k 2^k C(2n+r+s-k, n-k), another form of the same number.

## A short self-contained proof (the one checked in Lean)

Let L(n,r,s) be the left side and S(a,m) = sum_{k=0}^{[m/2]} C(a,m-2k), so the claim is L(n,r,s) = S(2n+2+r+s, n). Induct on n; both sides are 1 for n = 0. Let n >= 1.

1. Pascal's rule C(2k+r+1,k) = C(2k+r,k) + C(2(k-1)+(r+2),k-1), for k >= 1, gives L(n,r+1,s) = L(n,r,s) + L(n-1,r+2,s).
2. Pascal's rule gives S(a+1,n) = S(a,n) + S(a,n-1). With a = 2n+2+r+s, the last term is S(2(n-1)+2+(r+2)+s, n-1), which is L(n-1,r+2,s) by induction.
3. So D(r,s) = L(n,r,s) - S(2n+2+r+s,n) satisfies D(r+1,s) = D(r,s). Since L(n,r,s) = L(n,s,r), also D(r,s+1) = D(r,s). Hence D is constant on Z x Z.
4. Evaluate at r = s = -n-1. With i+j = n the summand is C(i-j-1,i) C(j-i-1,j). If i > j the first factor has upper entry in [0,i-1] and vanishes; if i < j the second one does. If i = j the summand is C(-1,i)^2 = 1. So L = 1 for n even and 0 for n odd. Also S(0,n) = sum_k C(0,n-2k) is 1 for n even and 0 for n odd. So D = 0. QED

## Verification

- `solution.lean`: accepted by the checker, id `own_arXiv_2301_09765_Conjecture_2_e2a0f67d`, axioms propext, Classical.choice, Quot.sound.
- `check.py` (exact arithmetic): the identity for n <= 14, |r|,|s| <= 35; step 1 and step 4; the prior-art forms for n <= 11, |r|,|s| <= 20.

## What was not checked

The arXiv version of Duarte and Guedes de Oliveira was read (statement of Theorem 1 and part of the proof); the journal version and Jensen's original paper were not. Zenodo, the Palomar registry and Semantic Scholar could not be opened, and some GitHub searches hit a rate limit.
