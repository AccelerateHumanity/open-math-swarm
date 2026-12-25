# Conjecture 4.7 of arXiv:2512.02734 is false

**Source.** "Sum of Squares Decompositions for Structured Biquadratic Forms", arXiv:2512.02734v2, Conjecture 4.7.

**Statement.** "A 3 × 3 symmetric PSD biquadratic form can always be expressed as the sum of at most five squares of
bilinear forms." Symmetric (Definition 4.1) means invariant under all permutations of (x1,x2,x3) and, separately, of (y1,y2,y3).

**Verdict: disproved.** The form

    Q(x,y) = |x|^2 |y|^2 - (1/9) (x1+x2+x3)^2 (y1+y2+y3)^2

is symmetric and PSD, and needs exactly six squares. After scaling by 9/8 it is the monic symmetric form with
a = b = c = -1/8. The Lean file `solution.lean` proves the negation of the conjecture (checker: PASS,
id `own_arXiv_2512_02734_Conjecture_4_7_b454cd6c`, mode disproof).

## 1. Proof that Q is a counterexample

*Biquadratic, symmetric, PSD.* The first two are clear. By Cauchy-Schwarz (sum x)^2 <= 3|x|^2 and (sum y)^2 <= 3|y|^2, so Q >= 0.

*Change of variables.* Apply to both x and y an orthogonal map taking (1,1,1)/sqrt(3) to the first basis vector. Bilinear forms
go to bilinear forms, so the number of squares does not change, and with coordinates indexed 0,1,2, Q becomes

    P(x,y) = |x|^2 |y|^2 - x0^2 y0^2.

*Six squares suffice.*

    P = (x0y1)^2 + (x0y2)^2 + (x1y0 - x2y1)^2 + (x2y0 + x1y1)^2 + (x1y2)^2 + (x2y2)^2.

*Five do not.* Suppose P = f_1^2+...+f_5^2 (fewer squares: pad with zeros). Let c_ij in R^5 be the vector of coefficients of
x_i y_j in f_1,...,f_5. Comparing coefficients gives

- c_00 = 0 and |c_ij| = 1 for all other (i,j);
- vectors in the same row (c_ij, c_il) or in the same column (c_ij, c_kj) are orthogonal;
- c_ij.c_kl + c_il.c_kj = 0 for i != k, j != l.

Since c_00 = 0, the last relation with an index pair (0,0) gives c_0j.c_k0 = 0 for j,k in {1,2}. So c_01, c_02, c_10, c_20 are
orthonormal. Complete them by e to an orthonormal basis of R^5. The row and column relations kill two coordinates of each remaining
vector, and the relations c_01.c_k2 + c_02.c_k1 = 0 and c_10.c_2l + c_20.c_1l = 0 identify the others up to sign. Hence there are reals with

    c_11 =  p  c_02 + q  c_20 + r  e
    c_12 = -p  c_01 + q' c_20 + r' e
    c_21 =  p' c_02 - q  c_10 + s  e
    c_22 = -p' c_01 - q' c_10 + s' e

The remaining relations are

    (1) qq' + rr' = 0,  (2) pp' + rs = 0,  (3) pp' + r's' = 0,  (4) qq' + ss' = 0,  (5) rs' + r's = 0,
    p^2+q^2+r^2 = p^2+q'^2+r'^2 = p'^2+q^2+s^2 = p'^2+q'^2+s'^2 = 1.

From (1),(4): rr' = ss'. Multiply (5) by r' and substitute: s(s'^2 + r'^2) = 0. If s = 0, then (1)-(5) give rr' = 0, r's' = 0, rs' = 0.
If r' = s' = 0, then (2),(3) give rs = 0. In both cases at most one of r,r',s,s' is nonzero, so qq' = 0 and pp' = 0.
Suppose p = q = 0. Then r^2 = 1, so r' = s = s' = 0, and the other norm equations give q'^2 = 1, p'^2 = 1, p'^2 + q'^2 = 1, a contradiction.
The other three choices (one of p,p' and one of q,q' vanishing) are the same up to relabelling. QED

## 2. The conjecture fails on a whole facet, and on an open set

**Proposition.** Every monic symmetric 3 x 3 form in the open facet 1+2a+2b+4c = 0 of the PSD tetrahedron (other three inequalities
strict; vertices (-1/2,-1/2,1/4), (-1/2,1,-1/2), (1,-1/2,-1/2)) has SOS rank exactly 6. (This part is proved here by hand, not in Lean.)

*Proof.* Write R^3 = R e0 + W with e0 = (1,1,1)/sqrt(3), and let e1,e2 be an orthonormal basis of W. The form has the Gram matrix G0 acting as
0 on e0⊗e0, as α = 1-a+2(b-c) on W⊗e0, as β = 1-b+2(a-c) on e0⊗W and as γ = 1-a-b+c on W⊗W, with α,β,γ > 0. Every Gram matrix is G0 + D, with D in the
9-dimensional space spanned by A⊗B, A and B skew 3 x 3. As the form vanishes at (e0,e0), a PSD Gram matrix kills e0⊗e0, which removes the four
components E_0i⊗E_0j. What is left couples W⊗e0 to W⊗W by ±J⊗v^T, couples e0⊗W to W⊗W by ±u^T⊗J, and adds tJ⊗J on W⊗W, where u,v are in R^2,
t is real and J is the rotation by 90 degrees. The first two blocks are positive definite of total size 4, so by the Schur complement the rank is 4 + rank S with

    S = γ I + t J⊗J - (1/α) I⊗vv^T - (1/β) uu^T⊗I   (4 x 4, PSD).

Rotate W in each factor (this commutes with J) so that u,v point along the first axis; put ρ = |v|^2/α, σ = |u|^2/β. Then S splits into the 2 x 2 blocks
[[γ-ρ-σ, ±t],[±t, γ]] and [[γ-σ, ±t],[±t, γ-ρ]]. The first is nonzero since γ > 0. If rank S <= 1, the second is zero, so ρ = σ = γ and the first
has diagonal entry -γ < 0, contradicting S PSD. So the rank is at least 6. Taking t = 0, σ = 0, ρ = γ gives S = diag(0,γ,0,γ) and rank exactly 6. QED

The set of forms that are sums of at most five squares is closed (the coefficients of the f_p are bounded by the values of the form). Hence each form of the open facet
has a neighbourhood in which no form is a sum of five squares. In particular the conjecture also fails for strictly positive forms in an open subset of the tetrahedron.

By arXiv:2602.07844 every 3 x 3 SOS biquadratic form is a sum of at most six squares, so 6 is the correct bound for symmetric forms. (I did not check that paper's
proof; nothing above depends on it.)

## 3. Checks

`verify.py` confirms the six-square identity symbolically. As independent evidence it also runs least-squares fits: for the monic multiple of Q the best residual found with five
squares is about 0.0198 (30 restarts), and with six about 1e-23. At five random points of the open facet the best five-square residuals stay between 3e-4 and 2e-2, and the
six-square residuals are below 1e-16.

## 4. What remains uncertain

The disproof is complete and checked in Lean; Section 2 is checked by hand and numerically only. I found no earlier solution, but the prior-art search was incomplete:
Zenodo, Semantic Scholar and the Palomar registry could not be reached, and some GitHub searches were rate limited. One GitHub hit, PastaPastaPasta/math PR 2 (two-cut rank and SOS complexity of
biquadratic forms), was searched as text: it mentions neither this paper nor symmetric biquadratic forms.
The exact description of all symmetric forms that need six squares is not determined here.

## References

- arXiv:2512.02734v2, Sum of Squares Decompositions for Structured Biquadratic Forms (Definition 4.1, Theorems 4.2-4.5, Conjecture 4.7).
- arXiv:2601.04965v3 (a non-symmetric 3 x 3 form of SOS rank 6; same orthogonality method for lower bounds).
- Y. Xu, C. Cui, L. Qi, arXiv:2601.19195v3, On the SOS Rank of Simple and Diagonal Biquadratic Forms (eight-term simple forms, such as P above, are sums of at most six squares, Proposition 2.3).
- arXiv:2602.07844v2 (every 3 x 3 SOS biquadratic form is a sum of at most six squares).
