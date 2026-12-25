# The Pythagorean theorem for partitioned matrices holds for every partition into blocks

**Source.** J.-C. Bourin, E.-Y. Lee, *A Pythagorean theorem for partitioned matrices*, arXiv:2011.13261, Section 4;
J.-C. Bourin, *A Journey into Matrix Analysis*, arXiv:2307.03064, Question 8.4.2 and the text just before it.

**Question.** "For which partitionings does Theorem 8.2.1 hold? For which partitionings does Corollary 8.2.2 hold?"
The paper proves both for row or column compatible partitionings (hence for at most 4 blocks) and calls five blocks open.

**Answer.** For all of them.

**Theorem.** Let A be a complex d x d' matrix whose index rectangle is partitioned into cells R_k x C_k (k = 1..r), with A_k
the corresponding block, of size n_k x m_k. Then there are isometries U_k in M_{d',m_k} with |A|^2 = sum_k U_k |A_k|^2 U_k^*.

**Corollary.** For all j_1,...,j_r >= 0: mu_{j_1+...+j_r+1}(A)^2 <= sum_k mu_{j_k+1}(A_k)^2.

The proof does not use that R_k and C_k consist of consecutive indices.

## Idea

Compare two approximate decompositions of the N-th tensor power of A. Schur-Weyl type subspaces for S_N see the spectrum
of A*A; the same for the Young subgroups S_{N_1} x ... x S_{N_r} see the spectra of the A_k*A_k. As the cells are products
R_k x C_k, permuting column tensor factors *inside one block* keeps the support cell, so the second decomposition is
orthogonal. Both parts carry almost all the norm, so they overlap, and an overlap forces an exact
relation sum_k U_k D_k U_k^* = U_0 D_0 U_0^* by a maximum argument. Then N -> infinity.
(The product structure is essential: for merely Hilbert-Schmidt-orthogonal summands, diag(1,1)+diag(1,-1), the claim is false.)

## Notation

m = d', K a finite set of labels, N >= 1, V = functions [m]^N -> C with the usual inner product. For w: [N] -> K and a tuple
g = (g_k) of m x m matrices, T_w(g) is the operator on V with entries prod_a g_{w(a)}(i_a, j_a). It is multiplicative in g and
T_w(g)^* = T_w(g^*). For lambda: K x [m] -> N let chi_lambda(g) = prod_{k,i} g_k(i,i)^{lambda(k,i)}, and

    HW_w(lambda) = { b in V : T_w(R) b = chi_lambda(R) b for all tuples R of upper triangular matrices },
    I_w(lambda)  = span { T_w(g) b : b in HW_w(lambda), g arbitrary tuple }.

A vector of HW_w(lambda) is supported on the words j with content lambda (#{a : w(a)=k, j_a=i} = lambda(k,i)): use diagonal R.
D_{lambda,k} is the diagonal matrix with entries lambda(k,i).

## Lemma 1 (overlap forces a spectral identity)

Let pi: K -> K_0, w_0 = pi o w. If I_{w_0}(lambda_0) and I_w(lambda) are not orthogonal, there are unitaries with
U_{0,k0} D_{lambda_0,k0} U_{0,k0}^* = sum_{pi(k)=k0} U_k D_{lambda,k} U_k^* for every k0.

*Proof.* Using g = UR, some < T_{w_0}(U_0) b_0, T_w(U) b > is non-zero, with unitary tuples U_0, U and unit vectors
b_0, b of the two HW-spaces. Take the maximum M > 0 of its modulus over this compact set, and fix a maximiser. For
Hermitian X_{k0} and real t put h = exp(tX). Since T_{w_0}(h^{-1})^* T_w(h o pi) = 1, the inner product of
T_{w_0}(h^{-1}U_0) b_0 and T_w((h o pi)U) b is unchanged. Write h^{-1}U_0 = U_0'R_0, (h o pi)U = U'R. Then
M <= |chi(R_0)| |chi(R)| M. As |R(i,i)|^2 <= (R*R)(i,i), we get

    1 <= prod (U_0^* h^{-2} U_0)(i,i)^{lambda_0(k0,i)} * prod (U_k^* h^2 U_k)(i,i)^{lambda(k,i)},

and x <= exp(x-1) gives 0 <= sum tr((h^{-2}-1) P_{k0}) + sum tr((h_{pi(k)}^2 - 1) Q_k), with P = U_0 D U_0^*, Q = U D U^*.
There is equality at t = 0, so the derivative vanishes: sum_{k0} tr X_{k0}(P_{k0} - sum_{pi(k)=k0} Q_k) = 0. Take X_{k0} equal to the bracket. QED

## Lemma 2 (spanning)

The sum of all I_w(lambda) is V.

*Proof.* Let W be the sum. It is invariant under all T_w(g), hence so is its complement W'. If x is in W', all its content
components x_lambda are in W': for a functional l vanishing on W', sum_lambda l(x_lambda) prod t^lambda = l(T_w(diag t) x) = 0 for all
t, so every coefficient l(x_lambda) is 0. Suppose W' is not 0 and take in it a non-zero x of pure content lambda with sum_a j_a minimal.
For upper triangular R, T_w(R) e_j is chi_lambda(R) e_j plus words i <= j, i != j, which have smaller sum. So T_w(R)x - chi_lambda(R)x lies in W'
and has only components of smaller sum; by minimality it is 0. So x is in HW_w(lambda), inside W: contradiction. QED

## Lemma 3 (dimension)

dim I_w(lambda) <= (N+1)^{|K| m^2} * #{j : j has content lambda}.
Indeed (T_w(g)b)(i) = sum_{j0} b(j0) sum_mu g^mu 1[count(w,i,j0) = mu], mu running over exponents K x m x m -> {0..N};
so I_w(lambda) is in the span of the vectors i -> 1[count(w,i,j0) = mu], with j0 of content lambda.

## Lemma 4 (large deviations)

Let B_k (k in K) be positive m x m matrices with sum tr B_k = 1. Call lambda (total N) eps-near if for some unitaries ||U_k D_{lambda,k} U_k^*/N - B_k|| < eps for
all k. For every eps there is c < 1 with the following property. Let Far_w be the span of the I_w(lambda), lambda not eps-near, and M_k = B_k^{1/2}. Then

    sum_w || T_w(M) P_{Far_w} ||_HS^2 <= poly(N) c^N.

*Proof.* Add the subspaces I_w(lambda), lambda far, one at a time. The step at lambda adds an orthogonal piece J with dim J <= dim I_w(lambda), invariant
under all T_w(g), and no non-zero vector of J is orthogonal to I_w(lambda). Let y in J be a unit eigenvector of T_w(M), with eigenvalue theta. Let
|<y, T_w(U) b>| be maximal over unitary U and unit b in HW_w(lambda); the maximum is > 0. With MU = U'R,
theta |<y,T_w(U)b>| = |<y,T_w(MU)b>| <= |chi_lambda(R)| |<y,T_w(U)b>|, so theta <= |chi_lambda(R)|, where R_k^*R_k = U_k^*B_kU_k.
Put p(k,i) = |R_k(i,i)|^2, so sum p <= sum tr B_k = 1, and q = lambda/N. So the step adds at most dim I_w(lambda) * prod p^lambda.
With S = sum sqrt(pq): the multinomial expansion of S^N gives #{words z in (K x m)^N of content lambda} * prod (pq)^{lambda/2} <= S^N, and AM-GM gives
prod (p/q)^{q/2} <= S, so #{z} * prod p^lambda <= S^{2N}. Summing the counts of Lemma 3 over w gives exactly #{z}.
Finally S <= 1 - delta(eps) for far lambda: otherwise, by compactness, there are U, R, q with S >= 1, sum p <= 1, sum q = 1, so p = q and sum |R_k(i,i)|^2 = sum tr R_k^*R_k,
so R_k is diagonal and U_k^*B_kU_k = R_k^*R_k = diag(q_k), contradicting "far". There are at most (N+1)^{|K|m} contents. QED

## Proof of the theorem

We may assume ||A||_HS = 1. Let Â_k be the d x d' matrix equal to A on the k-th cell and 0 elsewhere, B_k = Â_k^*Â_k (this is
|A_k|^2 bordered by zeros), and B_0 = A^*A. Then sum tr B_k = tr B_0 = 1.
For a row word I in [d]^N let a_I in V be the conjugate I-th row of the N-th tensor power of A. Expanding A = sum Â_k, a_I = sum_w a_I^w. Let
P_w be the projection on Far_w (for B_k) and P_0 the one on Far (for the one-label family B_0).

1. sum_I ||P_0 a_I||^2 -> 0 by Lemma 4, as sum_I ||P_J a_I||^2 = ||T(Â)P_J||_HS^2 depends only on Â^*Â.
2. P_w commutes with all T_w(g), in particular with the coordinate projection T_w(1_{C_k}). So P_w a_I^w is, like a_I^w, supported on the
   words j with (I_a, j_a) in cell w(a) for all a. For fixed I these supports are disjoint for different w. Hence
   sum_I || sum_w P_w a_I^w ||^2 = sum_I sum_w ||P_w a_I^w||^2 -> 0 by Lemma 4.
3. By Lemma 1 (K_0 = K, pi = id) near and far subspaces are orthogonal, so by Lemma 2 (1-P_w)V is in Near_w; the same for P_0.
4. If Near_0 were orthogonal to all Near_w, then (1-P_0)a_I and sum_w (1-P_w)a_I^w would be orthogonal; both differ from a_I by the
   vectors in 1 and 2, so sum_I ||a_I||^2 -> 0, but this sum is ||A||^{2N} = 1. So for large N some near lambda_0 and near (w,lambda) overlap.
5. By Lemma 1 (K_0 a point), U_0 D_{lambda_0}U_0^* = sum_k U_k D_{lambda,k}U_k^*. Dividing by N and using nearness,
   ||A^*A - sum_k W_k B_k W_k^*|| < (r+1) eps for unitaries W_k. The set of matrices sum_k W_k B_k W_k^* is compact, so A^*A is in it.
6. B_k = E_k |A_k|^2 E_k^* with E_k the coordinate isometry C^{m_k} -> C^{d'}. Put U_k = W_k E_k. QED

## Proof of the corollary

Let S_k be the space of x such that U_k^*x is orthogonal to the top j_k eigenvectors of |A_k|^2. It has codimension <= j_k and
<x, U_k|A_k|^2U_k^*x> <= mu_{j_k+1}(A_k)^2 ||x||^2 there. If j = sum j_k < d', the intersection of the S_k contains a unit vector x in the span
of the top j+1 eigenvectors of |A|^2, and mu_{j+1}(A)^2 <= <x,|A|^2x> <= sum mu_{j_k+1}(A_k)^2. If j >= d' the left side is 0. QED

## Prior art and what remains uncertain

Web searches and the project's lookup found no later treatment. Zenodo, Palomar, Semantic Scholar and part of the GitHub search were not
available, so this is not a proof of novelty. The tools are close to the quantum-information approach to the Horn problem (Keyl-Werner spectrum
estimation, Christandl-Mitchison); those papers were not opened here and the proof above does not rely on them.

## Lean verification

`solution.lean` (Lean 4.36, Mathlib) states both halves for every `BlockPartition` (every partition of [d] x [d'] into
rectangles of consecutive rows and columns) and proves them along the lines above. It was accepted by the project's checker with id
`own_arXiv_2307_03064_Question_8_4_2_3d77b5c5`; the only axioms used are propext, Classical.choice and Quot.sound.
Singular values are Mathlib's `LinearMap.singularValues`, renumbered from 1; |X| is `CFC.sqrt (X* X)`.

**Verdict.** Both open questions are settled: Theorem 8.2.1 and Corollary 8.2.2 hold for all partitionings into rectangular blocks,
in particular for the five-block pinwheel.
