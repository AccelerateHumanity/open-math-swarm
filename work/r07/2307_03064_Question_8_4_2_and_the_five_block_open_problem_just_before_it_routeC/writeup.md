# The Pythagorean theorem for partitioned matrices holds for every partitioning into rectangular blocks

**Source.** J.-C. Bourin, E.-Y. Lee, *A Journey into Matrix Analysis*, arXiv:2307.03064, Question 8.4.2 and the five-block open problem
just before it (originally: *A Pythagorean theorem for partitioned matrices*, arXiv:2011.13261, Section 4; Proc. AMS 152 (2024)).

**Question 8.4.2.** "For which partitionings does Theorem 8.2.1 hold? For which partitionings does Corollary 8.2.2 hold?"
Known: row or column compatible partitionings, hence at most four blocks. "That Theorem 8.2.1 holds or not for any partitioning
into five blocks is an open problem."

**Answer: both hold for all partitionings.**

**Theorem.** Let A be a complex d x d' matrix whose index rectangle is the disjoint union of rectangles R_k x C_k, k = 1..r, and let
A_k = A[R_k, C_k], with m_k = |C_k| columns. There are isometries U_k in M_{d',m_k} with |A|^2 = sum_k U_k |A_k|^2 U_k^*.
Consequently mu_{j_1+...+j_r+1}(A)^2 <= sum_k mu_{j_k+1}(A_k)^2 for all integers j_k >= 0.

(The proof does not use that R_k, C_k are intervals.)

**Status.** Complete proof below; statement and proof are checked in Lean 4 / Mathlib: `solution.lean`, checker id
`own_arXiv_2307_03064_Question_8_4_2_2159983a`, axioms propext, Classical.choice, Quot.sound only.

## Proof

Put n = d'. Let B_k be the d x n matrix equal to A on R_k x C_k and 0 elsewhere, and E_k the diagonal projection of C^n onto C_k.
Then A = sum B_k, B_k E_k = B_k, and **(T)** for k != k' either B_k^* B_k' = 0 (disjoint row sets) or E_k E_k' = 0 (disjoint column sets):
if R_k, R_k' and C_k, C_k' both met, a position would lie in two blocks. It is enough to find unitary W_k in M_n with

  (1)  A^*A = sum_k W_k (B_k^* B_k) W_k^*,

since B_k^*B_k = J_k |A_k|^2 J_k^* with J_k the coordinate isometry of C_k, and then U_k = W_k J_k.
By (T), tr A^*A = sum_k tr B_k^*B_k. If this is 0 all is trivial; otherwise scale so that it is 1.

### 1. Highest weight vectors
Fix N, a finite set K of colours and tau: [N] -> K. On (C^n)^{⊗N}, with basis the words w in [n]^N, put T(g) = ⊗_i g_{tau(i)} for a family
g = (g_k)_{k in K} of n x n matrices. For l: K x [n] -> N_0 let
HW(tau,l) = { t : T(b) t = prod_{k,j} b_k(j,j)^{l(k,j)} t for all upper triangular families b }, and Iso(tau,l) = span{ T(g) t : t in HW(tau,l), g any family }.
Write cnt(tau,w)(k,j) = #{i : tau(i)=k, w(i)=j}.

(a) *Support.* If t in HW(tau,l) and t_w != 0 then cnt(tau,w) = l (use diagonal b).

(b) *Domination.* If x in Iso(tau,l) and x_w != 0, there is w' <= w (pointwise) with cnt(tau,w') = l. Proof: let x = T(g)t and suppose t_{w'} = 0
for all w' <= w. If all g_k are positive definite, then g_k = L_k b_k with L_k lower and b_k upper triangular, so T(g)t is a multiple of T(L)t,
whose w-entry only involves t_{w'} with w' <= w: it is 0. The entry is a polynomial in g. It vanishes for H + c with H Hermitian and c large, hence for all
Hermitian H; it vanishes for H + yK with y real, hence for y = i, that is for all g.

(c) *Orthogonality.* Iso(tau,l) is orthogonal to Iso(tau,m) if l != m. Otherwise <T(g)t,t'> != 0 for some t in HW(l), t' in HW(m), g. By (b) and (a) there are
w' <= w with contents l and m, so h(l) <= h(m) where h(l) = sum j l(k,j) = sum_i w'(i). By symmetry h(m) <= h(l), so w = w' and l = m.

(d) *Spanning.* The Iso(tau,l) span the whole space. The orthogonal complement M of their sum is invariant under all T(g) (as T(g)^* = T(g^*)). If M != 0, let h_0
be the least value of sum_i w(i) over words w in supports of vectors of M, and among the x in M having a word w_0 of that height in the support take one of least support size.
If T(D), D diagonal, had different eigenvalues on w_0 and another word v of the support, then T(D)x - D_v x would be in M with smaller support containing w_0. So all words of the support have the same content l.
For b upper triangular (T(b)x)_v involves only x_u with u >= v; by minimality of h_0 only u = v contributes, so x is in HW(tau,l), contradicting x in M.

(e) *Dimension.* dim Iso(tau,l) <= (N+1)^{|K| n^2} #{w : cnt(tau,w) = l}, because T(g) = sum over exponent patterns m of (monomial g^m) C_m with at most (N+1)^{|K|n^2} patterns.

Let P_{tau,l} be the orthogonal projection onto Iso(tau,l). It commutes with every T(g); for fixed tau the P_{tau,l} are mutually orthogonal with sum 1.

### 2. A nonzero product of projections gives an exact relation
**Lemma.** Let tau_0: [N] -> K_0, tau: [N] -> K and P_{tau_0,l_0} P_{tau,l} != 0. Then there are unitaries with
sum_{K_0} V_{0,k} diag(l_0(k,.)) V_{0,k}^* = sum_K V_k diag(l(k,.)) V_k^*.

*Proof.* Some <T(g_0)t_0, T(g)t> with t_0, t in the HW spaces is not 0. By g = (unitary)(upper triangular) we may take g_0, g unitary. Let (V_0,V) maximise
F = |<T(V_0)t_0, T(V)t>| over the compact set of unitary families; F > 0. For matrices g,h with h^*g = 1, <T(hV_0)t_0, T(gV)t> = <T(V_0)t_0, T(V)t>.
Write hV_{0,k} = V'_{0,k} b_{0,k}, gV_k = V'_k b_k (QR). Then F <= prod|b_{0,k}(j,j)|^{l_0} prod|b_k(j,j)|^{l} F. With |b(j,j)|^2 <= (b^*b)(j,j) and x <= exp(x-1),

  0 <= sum_{k,j} l_0(k,j) [ (V_{0,k}^* h^*h V_{0,k})(j,j) - 1 ] + sum_{k,j} l(k,j) [ (V_k^* g^*g V_k)(j,j) - 1 ].

Let L_0, L be the two matrices in the claim. For a unitary Z take g = Z D Z^*, h = Z D^{-1} Z^*, D = diag(1,..,a,..,1) with a > 0 in place i. With p = (Z^*LZ)(i,i), q = (Z^*L_0Z)(i,i)
this reads 0 <= (a^{-2}-1) q + (a^2-1) p for all a > 0, i.e. (a^2-1)(a^2 p - q) >= 0; a -> 1 from both sides gives p = q. Taking Z that diagonalises L - L_0 gives L = L_0. QED

### 3. Masses
For positive semidefinite S_k = Z_k diag(s_k) Z_k^*, s_k nonincreasing, let mass(l) = sum_tau tr( P_{tau,l} ⊗_i S_{tau(i)} ). For all b(k,j) > 0

  (2)  mass(l) prod b(k,j)^{l(k,j)} <= (N+1)^{|K|n^2} ( sum_{k,j} s_k(j) b(k,j) )^N.

Indeed P commutes with T(Z), so S_k may be replaced by diag(s_k); the trace is sum_w P(w,w) prod_i s_{tau(i)}(w_i), and P(w,w) != 0 implies by (b) that the
product is <= prod_{k,j} s_k(j)^{l(k,j)}. So tr <= dim Iso(tau,l) prod s^l; use (e) and sum over tau, comparing with the expansion of the right side.

### 4. The overlap (the only place where the tiling is used)
Expand A^{⊗N} = sum_{tau:[N]->[r]} B_tau, B_tau = ⊗_i B_{tau(i)}. Let X_{l_0} = A^{⊗N} P_{l_0} (one colour) and Y_l = sum_tau B_tau P_{tau,l}. Then
sum X_{l_0} = A^{⊗N} = sum Y_l, tr X^*X = mass(l_0) for A^*A, and tr Y_l^*Y_l = mass(l) for (B_k^*B_k)_k. For the last claim the cross terms
tr(P_{tau,l} B_tau^* B_sigma P_{sigma,l}), tau(i) != sigma(i), must vanish: by (T) either B_tau^*B_sigma = 0, or E_{tau(i)} E_{sigma(i)} = 0, and then
B_tau P_{tau,l} = B_tau P_{tau,l} E_tau (P commutes with E_tau = ⊗E_{tau(i)}), and E_sigma E_tau = 0.

Now 1 = tr (A^{⊗N})^*A^{⊗N} = sum_{l_0,l} tr X_{l_0}^* Y_l has at most (N+1)^{n+rn} terms, so for some (l_0,l), by Cauchy-Schwarz,
1 <= (N+1)^{2(n+rn)} mass(l_0) mass(l). This term is nonzero, so P_{l_0}P_{tau,l} != 0 for some tau, and Lemma 2 applies.
Both masses are at most polynomial by (2) with b = 1, so both are at least 1/poly(N). With b = e^t at one place (k,j) and 1 elsewhere, (2) gives

  t l(k,j) <= c log(N+1) + N s_k(j)(e^t - 1) for all real t, and the same for l_0 with the eigenvalues s_0 of A^*A.

### 5. Limit
Divide by N. A limit point x of l(k,j)/N satisfies t x <= s_k(j)(e^t-1) for all t, so x = s_k(j) (t -> 0 from both sides). Hence l/N -> s and l_0/N -> s_0.
Along a subsequence the unitaries of Lemma 2 converge, and V_0 diag(s_0) V_0^* = sum_k V_k diag(s_k) V_k^*. As A^*A and B_k^*B_k are unitarily equivalent to diag(s_0), diag(s_k), this is (1). QED

### 6. The corollary
Let x be a nonzero vector in the span of the first J+1 right singular vectors of A, J = sum j_k < d', such that U_k^*x is orthogonal to the first j_k right singular vectors of A_k
for each k (J linear conditions on J+1 dimensions). Then mu_{J+1}(A)^2 |x|^2 <= |Ax|^2 = sum_k |A_k U_k^* x|^2 <= sum_k mu_{j_k+1}(A_k)^2 |x|^2. If J >= d' the left side is 0.

## Remarks
- The product structure of the blocks matters: for A = 1 + diag(1,-1) = diag(2,0), a Hilbert-Schmidt orthogonal sum, |A|^2 = diag(4,0) is not a sum of two unitary conjugates of 1.
- Lean statement: `BlockPartition` records blocks by start and length of consecutive rows and columns, every position lying in exactly one block. Blocks with no rows or no columns are not excluded, which
  only makes the statement more general. `absM X` is the positive square root of X^*X. `mu j` is the j-th singular value counted from 1, 0 beyond the size.

## What remains uncertain
Mathematically nothing known. Priority: web searches and our tracker lookup found no earlier solution, but Zenodo, Palomar and Semantic Scholar could not be opened, and GitHub searches were
largely refused by rate limits. The same conjecture was worked on in parallel in the folders routeA and routeB. Route A's write-up, seen when this Lean proof was nearly complete, uses the same tensor power idea; nothing was copied from it.

## References
- J.-C. Bourin, E.-Y. Lee, arXiv:2307.03064, Chapter 8; arXiv:2011.13261.
- Background for the method: Schur-Weyl duality and spectrum estimation, and the Kempf-Ness argument, as used for the Horn problem (A. Klyachko 1998; M. Christandl, G. Mitchison 2006). Cited from memory; not used as input.
