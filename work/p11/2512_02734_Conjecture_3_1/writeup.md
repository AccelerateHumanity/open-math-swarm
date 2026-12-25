# Symmetric M-biquadratic tensors need not be SOS

**Source.** Sum of Squares Decompositions for Structured Biquadratic Forms, arXiv:2512.02734v2, Conjecture 3.1:
"A symmetric biquadratic M-tensor is an SOS tensor."

**Verdict.** False. The symmetric tensor of Choi's 1975 form is a 3 x 3 counterexample.
Lean: `solution.lean`, accepted by the checker (`theorem solution : ¬ Statement`).

## Definitions (Sections 2 and 3 of the paper)

A = (a_{ijkl}), i,k in [m], j,l in [n], is symmetric if a_{ijkl} = a_{kjil} = a_{klij}. Its form is
P(x,y) = sum a_{ijkl} x_i x_k y_j y_l. It is SOS if P is a finite sum of squares of bilinear forms.
Diagonal entries are the a_{ijij}. A is a Z-tensor if all other entries are <= 0; then A = alpha I - B with B
entrywise nonnegative, and A is an M-tensor if alpha >= lambda_max(B), the largest M-eigenvalue of B
(lambda with B.yxy = lambda x, Bx.xy = lambda y, |x| = |y| = 1).

## Counterexample

Let m = n = 3, indices mod 3:

- a_{iiii} = 1, a_{i,i+1,i,i+1} = 2, a_{i,i+2,i,i+2} = 0;
- a_{iikk} = a_{ikki} = -1/2 for i != k;
- all other entries are 0.

The symmetry is immediate, and all off-diagonal entries are <= 0. The form is

C = sum_i x_i^2 y_i^2 - 2(x1x2y1y2 + x2x3y2y3 + x3x1y3y1) + 2(x1^2y2^2 + x2^2y3^2 + x3^2y1^2).

**C >= 0.** We have the identity

C = (x1y1 - x2y2 + x3y3)^2 + 2(x3y1 - x1y3)^2 + 2 x2^2y3^2 + 2 x1^2 (y2^2 - y3^2),

so C >= 0 if y2^2 >= y3^2. C is invariant under the simultaneous cyclic shift of the indices of x and y, so also
C >= 0 if y3^2 >= y1^2, or if y1^2 >= y2^2. One of the three holds, since otherwise y3^2 > y2^2 > y1^2 > y3^2.

**M-tensor.** Put alpha = 2 and B = 2I - A. The diagonal entries of B are 1, 0, 2 and the others are 0 or 1/2, so
B >= 0. If lambda is an M-eigenvalue of B with vectors x, y, then
lambda = B(x,y) = 2|x|^2|y|^2 - C(x,y) <= 2. For x = e1, y = e3 the eigenvector equations hold with lambda = 2,
because b_{1313} = 2 and b_{i313} = b_{1j13} = 0 for i != 1, j != 3. Hence lambda_max(B) = 2 = alpha.

**Not SOS.** Suppose C = sum_r f_r^2 with f_r = sum_{ij} c^r_{ij} x_i y_j. The coefficients of
x1^2y3^2, x2^2y1^2, x3^2y2^2 in C are 0, so c^r_13 = c^r_21 = c^r_32 = 0 for all r. The coefficient of x1x2y1y2 is
2 sum_r (c^r_11 c^r_22 + c^r_12 c^r_21) = -2, so sum_r c^r_11 c^r_22 = -1. In the same way
sum_r c^r_22 c^r_33 = sum_r c^r_33 c^r_11 = -1. Also sum_r (c^r_ii)^2 = 1 for each i. Therefore

sum_r (c^r_11 + c^r_22 + c^r_33)^2 = 3 - 6 = -3 < 0,

a contradiction. QED

(The Lean proof ends differently: from the same data sum_r (c^r_11 + c^r_22)^2 = 0 and cyclically, so all c^r_ii vanish,
against sum_r (c^r_11)^2 = 1.)

## Remarks (not in the Lean file)

1. *Strong M-tensors.* A + eps I is a strong M-tensor for eps > 0, and it is not SOS for small eps, for instance
   eps = 1/20. Now the sums of (c_13)^2, (c_21)^2, (c_32)^2 are eps, those of (c_12)^2, (c_23)^2, (c_31)^2 are 2 + eps, and by
   Cauchy-Schwarz sum_r c_11 c_22 <= -1 + sqrt(eps(2+eps)), and cyclically. So
   sum_r (c_11+c_22+c_33)^2 <= 3(1+eps) - 6 + 6 sqrt(eps(2+eps)), which is < -0.9 for eps = 1/20.
2. *Size.* PSD biquadratic forms with m = 2 or n = 2 are SOS (classical, Calderon 1973), so 3 x 3 is the least size.
3. *Two meanings of "symmetric".* The paper calls Choi's form not symmetric in the sense of its Section 4: the form is not
   invariant under permutations of the x-variables and of the y-variables. Conjecture 3.1 concerns symmetric *tensors*
   (condition (1) of Section 2), which every biquadratic form has. There is no conflict with Theorem 4.5 of the paper.
4. Conjecture 3.2 (B_0-tensors) is not addressed.

## Verification

`verify.py` checks exactly the symmetry, the signs, B >= 0, the form and the identity, and tests C >= 0 on 200000
random integer points.

## Credit and uncertainty

The form, its nonnegativity and the fact that it is not SOS are Choi's; the paper itself cites this form. What is
added is the observation that its tensor is an M-tensor. We found no earlier published disproof, but Zenodo, the Palomar
registry and citation indexes could not be searched, most GitHub issue queries were refused by a rate limit, and the journal version (doi:10.1007/s42967-026-00586-7) was not
read; its text may differ from the arXiv version. Choi's paper and Calderon's were not opened; the proofs above do not depend on them.

## References

- arXiv:2512.02734v2 (the source).
- L. Qi, C. Cui, arXiv:2502.06447v2 (M-biquadratic tensors; Section 5).
- M.-D. Choi, Positive semidefinite biquadratic forms, Linear Algebra Appl. 12 (1975) 95-100.
- A. P. Calderon, A note on biquadratic forms, Linear Algebra Appl. 7 (1973) 175-177.
