# The q-deformed hit conjecture of Hivert and Thiery

**Source.** V. Dotsenko, *Twisted logarithmic de Rham complexes and the rational hit conjecture*, arXiv:2610.26028v1,
Conjecture 2 (= Hivert-Thiery, arXiv:0812.3056, Conj. 2) and its reformulation, Conjecture 20.

**Statement.** Let n >= 1 and let alpha be a complex number not of the form -r/s with r in {1..n}, s in N, r <= s. Put
D_{alpha,k} = sum_i (z_i^k + alpha z_i^{k+1} d/dz_i). Then R/sum_{k>=1} D_{alpha,k} R, with R = C[z_1..z_n], is isomorphic,
as a graded S_n-module, to the coinvariant ring of S_n.
(Conjecture 20 is the case alpha != 0, mu = 1/alpha. Theorem 25 of the source has it when r mu is not in {0,-1,-2,..} for r=1..n.)

**Verdict.** True. Complete proof below; it does not use logarithmic forms or homology, and does not use Theorem 25.

## Setup

R_d = homogeneous polynomials of degree d (R_d = 0 for d<0). For nu in C^n put t_i = alpha z_i d/dz_i + nu_i (these commute and are
diagonal on monomials) and, for k >= 0, D_k = sum_i t_i z_i^k (first multiply, then apply t_i).
I(nu)_d = sum_{k>=1} D_k R_{d-k}, and h(nu,d) = dim R_d/I(nu)_d. By Euler, D_0 = alpha d + sum nu on R_d.
Let c_n(d) be the coefficient of q^d in prod_{i=1}^n (1+q+...+q^{i-1}).

Condition (G): if J is a nonempty subset of {1..n}, s >= 0 an integer and alpha s + sum_{J} nu_i = 0, then s < |J|.

## Lemma 1 (upper bound). If (G) holds, then h(nu,d) <= c_n(d) for all d.

Induction on n; n = 0 is clear. For 1<=k<=n+1 let T_k={1..k-1}, z_{T_k} = prod_{i<k} z_i, F_k = I_d + z_{T_k} R_{d-k+1}. So
F_1 = R_d.

(a) F_{n+1} = I_d, i.e. z_1...z_n g is in I_d for g in R_{d-n}. Let w = alpha d + sum nu. If w=0 then d<n by (G) with J everything,
so g=0. If w != 0: from prod_j (z_i - z_j)=0 we get sum_{l=0}^n c_l z_i^l = 0, c_l homogeneous of degree n-l and
c_0 = +- z_1...z_n. Hence 0 = sum_l D_l(c_l g), so w c_0 g = D_0(c_0 g) = - sum_{l>=1} D_l(c_l g) is in I_d.

(b) Let R' be the polynomials without z_k. The map R'_{d-k+1} -> F_k/F_{k+1}, g -> z_{T_k} g is onto, since R = R' + z_k R.
For g in R' and j>=1,
D_j(z_{T_k} g) = z_{T_k} D'_j g + (alpha j + nu_k) z_k^j z_{T_k} g, where D'_j is the operator in the n-1 other variables for
nu'_i = nu_i + alpha (i<k), nu'_i = nu_i (i>k). As j>=1 the last term is in z_{T_{k+1}}R, so the map kills I'(nu').
(G) holds for nu': alpha s + sum_J nu'_i = alpha(s+m) + sum_J nu_i with m = #{i in J, i<k}, so s <= s+m < |J|.
By induction dim F_k/F_{k+1} <= c_{n-1}(d-k+1). Sum over k=1..n. QED

(The resonant degree d = -sum nu/alpha, in which D_0 = 0, is harmless exactly because d < n there.)

## Lemma 2 (lower bound, any alpha and nu). In power series, coefficientwise, sum_d h(nu,d) q^d / prod_{i=1}^n (1-q^i) >= 1/(1-q)^n.

For 0<=m<=n let L_m be the R-module of a in R^n with a_i = 0 for i<=m, z_i | a_i, and (z_i - z_j) | (a_i - a_j).
Let W_m = {sum t_i a_i : a in L_m}, graded by the degree of a. W_n = 0 and W_0 contains I(nu) (take a_i = z_i^k g).
For 0<=m<n let x_i = z_i prod_{l<=m} (z_i - z_l); x is in L_m, of degree m+1, and x_{m+1} depends only on z_1..z_{m+1}.

(a) L_m = R x + L_{m+1}: for a in L_m, a_{m+1} is divisible by z_{m+1} and by z_{m+1}-z_l (l<=m, as a_l=0), so
a_{m+1} = c x_{m+1}, and a - c x is in L_{m+1}. So W_m = X R + W_{m+1} with X g = sum t_i (x_i g).

(b) X W_{m+1} is contained in W_{m+1}. Let u_i = alpha z_i d/dz_i. For a in L_{m+1}, using x_i t_j(a_j) = t_j(x_i a_j) - (u_j x_i) a_j,
X(sum_j t_j a_j) = sum_j t_j b_j, b_j = sum_i t_i(x_i a_j) - sum_i a_i u_i(x_j).
b is in L_{m+1}: for j<=m+1, a_j=0; and a_i u_i(x_j)=0 since x_j = 0 (j<=m), or x_{m+1} involves only z_i with i<=m+1, where a_i=0.
z_j | b_j is clear. Finally write a_j-a_k=(z_j-z_k)u, x_j-x_k=(z_j-z_k)v. Modulo z_j-z_k,
b_j - b_k = alpha u (x_j z_j - x_k z_k) - alpha v (a_j z_j - a_k z_k) = 0.

So X induces R/W_{m+1} -> R/W_{m+1} with cokernel R/W_m, and with H_m the Hilbert series of R/W_m: H_m >= (1-q^{m+1}) H_{m+1}, hence
H_m/(1-q^{m+1}) >= H_{m+1}. Iterating, H_0/prod(1-q^i) >= H_n = 1/(1-q)^n, and h(nu,.) >= H_0. QED

## Corollary 3. Under (G), h(nu,d) = c_n(d) for all d.
sum_d (c_n(d)-h(nu,d)) q^d has coefficients >= 0 by Lemma 1, and by Lemma 2 its product with prod 1/(1-q^i) has coefficients <= 0.
That product has coefficients at least those of the series, so all are 0. QED

This holds for unequal nu_i too, so it also sharpens Theorem 25 of the source: with alpha=1, nu_i=mu_i it is enough that no sum of r >= 1
of the mu_i is an integer <= -r (there for the operators sum_i t_i z_i^k; if also no mu_i = 0, Theta below carries it to
sum_i z_i^k t_i).

## End of the proof

Take nu=(1,..,1). (G) holds for every admissible alpha: alpha s + |J| = 0 with |J| = r forces s != 0, alpha = -r/s, so r > s.
The operator Theta = prod_i t_i multiplies z^a by prod_i (alpha a_i + 1), nonzero because alpha is not -1/a, a>=1. It commutes with S_n, and
Theta D_{alpha,k} = D_k Theta. So V(alpha)_d := sum_k D_{alpha,k}R_{d-k} has codimension c_n(d) in R_d for every admissible alpha, in particular
for alpha=0 and for alpha>0.

*S_n-structure.* Let beta be admissible. Choose an S_n-invariant complement C of V(beta)_d in R_d (Maschke). The spaces V(gamma)_d are images
of T_gamma = A + gamma B, linear in gamma. C + im T_gamma = R_d holds at gamma=beta, hence for all but finitely many gamma (a determinant that is
polynomial in gamma is not 0 at beta); for such admissible gamma the sum is direct by dimensions, so R_d/V(gamma)_d = C = R_d/V(beta)_d as
S_n-modules. Apply it to beta and to 0 and take gamma>0 outside both finite sets: R_d/V(beta)_d = R_d/V(0)_d as S_n-modules.
For alpha=0, sum V(0)_d is the ideal generated by the power sums p_k, k>=1, i.e. (characteristic 0) by the symmetric polynomials without
constant term, and R/V(0) is the coinvariant ring. QED

## What is not settled
The stronger conjecture of D'Adderio and Moci (alpha = -a/b is singular only for b >= n >= a >= 1), e.g. mu=-4/3, n=5, is not covered: in the
induction the smaller system can violate (G).

## Checks
`check.py` compares ranks modulo a large prime with Corollary 3 for random rational nu, n<=4 (dimension formula, not the S_n-structure),
and with the conjecture for all mu=-s/r, s<r<=n<=4, up to degree 9. No discrepancy.

## References
- V. Dotsenko, arXiv:2610.26028. - F. Hivert, N. Thiery, arXiv:0812.3056 (quoted from the former). - M. D'Adderio, L. Moci, arXiv:1010.4985.
