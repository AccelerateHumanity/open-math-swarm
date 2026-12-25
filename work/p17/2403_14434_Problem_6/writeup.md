# Problem 6 of arXiv:2403.14434 has a negative answer

**Source.** J. Schleischitz, *Maillet's property and Mahler's Conjecture on Liouville numbers fail for matrices*, arXiv:2403.14434v1, Section 4 (Definition 5, Theorem 4.1, Problem 6); J. Aust. Math. Soc. 119 (2025), 106-127.

## Statement

Let n >= 2 and let A be a real n x n matrix. Polynomials have integer coefficients and non-commuting variables.

- (I) A is transcendental: P(A) != 0 for every nonzero P in Z[X].
- (II) A is not weakly algebraic. *Weakly algebraic*: there are l >= 0 and P in Z<X_0,...,X_l> with P(A,B_1,...,B_l) = 0 for all real B_i, but P(C_0,...,C_l) != 0 for some real C_i.
- (III) A = B + C with B, C weakly algebraically independent: P(B,C) = 0 implies that P vanishes on all pairs of real n x n matrices.

Theorem 4.1 of the paper gives (II) => (III) => (I). Problem 6: "When n >= 2, is it actually true that (I) <=> (III), or even (I) <=> (II) <=> (III)?"

**Verdict: no to both, for every n >= 2.** Theorem 1 is short and is checked in Lean. Theorem 2 (not formalized) describes all three classes and shows that (II) <=> (III) does hold.

## Theorem 1 (counterexamples; Lean-checked)

Let n >= 2 and let t be a transcendental real number. The matrices tI and diag(t,0,...,0) satisfy (I) but neither (II) nor (III).

*Proof.* A diagonal matrix A with t on the diagonal satisfies (I), because P(A) has the diagonal entry P(t) != 0.

Let Q(X,Y) = XYX^2 - X^2YX.

- *Q(A,B) = 0 for every B.* For A = tI this is clear. For A = t e_11 we have ABA = t^2 b_11 e_11, so both terms equal t^3 b_11 e_11.
- *Q is not an identity.* For X = diag(1,2,...,2) and Y the all-ones matrix, the (1,2) entry of Q(X,Y) is 4 - 2 = 2.

So A is weakly algebraic and (II) fails. Suppose A = B + C. Put R(U,V) = Q(U+V,U). Then R(B,C) = Q(A,B) = 0, while R(Y,X-Y) = Q(X,Y) != 0 for the X, Y above. So B, C are not weakly algebraically independent, and (III) fails. QED

For A = tI the simpler polynomial XY - YX also works. The second family shows that excluding scalar matrices does not repair the equivalence.

## Theorem 2 (what is true; not formalized)

Let n >= 2, let A be a real n x n matrix and let a_1,...,a_n be its complex eigenvalues with multiplicity.

- (a) (I) holds iff at least one a_i is transcendental.
- (b) (II) <=> (III) <=> a_1,...,a_n are algebraically independent over Q.

*Proof of (a).* If all a_i are algebraic, a suitable power of a nonzero integer polynomial vanishing at all of them is divisible by the characteristic polynomial, so it kills A by Cayley-Hamilton. If P(A) = 0 with P != 0, then P(a_i) = 0 for all i.

*Proof of (b).*

**Step 1: independent eigenvalues imply (II).** Suppose P(A,B_1,...,B_l) = 0 for all real B_i. This is a polynomial condition on the entries of the B_i, so it holds for complex B_i too. The a_i are distinct, so A is conjugate over C to diag(a). Conjugating, P(diag(a),Y_1,...,Y_l) = 0 for all complex Y_i. The entries of P(diag(x),Y) are polynomials in the entries of Y with coefficients in Z[x_1,...,x_n]. These coefficients vanish at x = a, hence are zero by independence. So P vanishes whenever X_0 is diagonal, hence, by conjugation, whenever X_0 is diagonalizable, hence identically by density. So A is not weakly algebraic.

**Step 2: dependent eigenvalues imply that A is weakly algebraic.** Let p_k(X) = tr X^k. Each a_i is algebraic over Q(p_1(A),...,p_n(A)), so if the a_i are dependent then so are p_1(A),...,p_n(A). Hence there is a nonzero H in Z[T_1,...,T_n] with H(n p_1(A),...,n p_n(A)) = 0.

Put N = n^2 and let f(y_1,...,y_N; z_0,...,z_N) = sum over s in S_N of sgn(s) z_0 y_s(1) z_1 y_s(2) ... y_s(N) z_N, the Capelli polynomial.

- *f is not an identity of n x n matrices.* List the matrix units as y_k = e_{b_k c_k} and take z_0 = e_{1 b_1}, z_k = e_{c_k b_{k+1}}, z_N = e_{c_N 1}. Only s = id contributes, and the value is e_11.
- *Trace identity.* If T is a linear map of an N-dimensional space and g is multilinear and alternating in N arguments, then sum_j g(..., T y_j, ...) = tr(T) g(y). Left multiplication by X^k on M_n has trace n p_k(X).

For noncommutative polynomials g in X, y, z that are multilinear in the y's, let D_k g = sum_j g with y_j replaced by X^k y_j. By the trace identity, if g equals c(X) f as a function on matrices, then D_k g equals n p_k(X) c(X) f. So the integer noncommutative polynomial R = H(D_1,...,D_n) f, with each monomial applied in a fixed order, satisfies, as a function,

R(X,y,z) = H(n p_1(X),...,n p_n(X)) f(y,z).

Thus R(A,y,z) = 0 for all y, z. The functions p_1,...,p_n are algebraically independent on real diagonal matrices, so H(n p_1(X),...) != 0 for some real X. Combined with f != 0 at matrix units, R is not an identity. So A is weakly algebraic.

**Step 3: a weakly algebraic matrix is weakly algebraic with l = 1.** Let P be as in the definition for A (add a dummy variable if l = 0). The set of real C_0 for which P(C_0, . ) is not identically zero is nonempty and Zariski open. So is the set of C_0 for which some Y makes the words in C_0, Y span M_n(R): it contains the diagonal matrices with distinct entries, with Y the all-ones matrix. Choose C_0 in both, a corresponding Y, and words w_1,...,w_N in two variables whose values at (C_0,Y) form a basis of M_n(R). Then P(C_0, sum_j t_1j w_j(C_0,Y), ..., sum_j t_lj w_j(C_0,Y)) is a nonzero polynomial function of the real numbers t_ij, so it is nonzero for some integers t_ij. With these integers, P'(X_0,X_1) = P(X_0, sum_j t_1j w_j(X_0,X_1), ..., sum_j t_lj w_j(X_0,X_1)) has integer coefficients, vanishes at (A,B) for all B, and is not an identity.

**Step 4: (III) => (II).** If A is weakly algebraic, take P' from Step 3. If A = B + C, then P'(U+V,U) vanishes at (B,C) but not identically, exactly as in Theorem 1. So (III) fails.

**Step 5: (II) => (III).** This is Theorem 4.1(ii) of the paper. Directly: for each of the countably many P that are not identities, P(X_1, X_0-X_1) is not an identity either, so by (II) the set of B with P(B,A-B) = 0 is a proper algebraic subset, hence null. Any B outside the union of these null sets gives A = B + (A-B) as required. QED

So for n >= 2: (II) <=> (III), and (I) is strictly weaker.

## Verification

- **Lean.** `solution.lean` was accepted by the checker (id `own_arXiv_2403_14434_Problem_6_d1ea3c36`; axioms propext, Classical.choice, Quot.sound). `Statement` is the literal question "for all n >= 2 and all A, (I) <=> (III)", and `solution : ¬ Statement`. The same file proves `fails_for_every_n` and `strong_form_fails` (failure for each single n >= 2) and both families of Theorem 1.
- **Numerics.** `check.py` tests, in exact arithmetic for n = 2 and 3, the trace identity, one composition of two operators D_k, the value of f at matrix units, and the properties of Q. Run: `python3 check.py`.

## What remains uncertain

- The journal version could not be opened here, only the arXiv text (v1). Definition 5 or Problem 6 may read differently there.
- The prior-art search was limited: no solution was found, but the arXiv-number search of GitHub was rate-limited and Zenodo, the Palomar registry and Semantic Scholar were unreachable.
- Theorem 1 is elementary; the author may have overlooked it or may already know it. Theorem 2 rests on the written proof above and uses standard tools (Capelli polynomials, Razmyslov's trace identity); it may be known to specialists in polynomial identities.

## References

1. J. Schleischitz, arXiv:2403.14434; J. Aust. Math. Soc. 119 (2025), 106-127, doi:10.1017/S1446788725000011.
2. Mathlib, `transcendental_liouvilleNumber` (existence of a transcendental number, used in Lean).
