# The Pythagorean theorem for partitioned matrices holds for every partitioning into rectangular blocks

**Source.** J.-C. Bourin, E.-Y. Lee, *A Journey into Matrix Analysis*, arXiv:2307.03064, Question 8.4.2 and the
five-block open problem just before it (originally: *A Pythagorean theorem for partitioned matrices*, arXiv:2011.13261, Section 4).

**Question.** For which partitionings do Theorem 8.2.1 and Corollary 8.2.2 hold? (Known: row or column compatible
partitionings and all partitionings into at most four blocks; five blocks was open.)

**Answer proved here.** For all of them.

**Theorem.** Let A be a complex d x N matrix whose index rectangle [d] x [N] is the disjoint union of R_k x C_k
(k = 1..r), and let A_k = A[R_k, C_k], m_k = |C_k|. Then there are isometries U_k in M_{N,m_k} with
|A|^2 = sum_k U_k |A_k|^2 U_k^*. Hence for all j_k >= 0: mu_{j_1+...+j_r+1}(A)^2 <= sum_k mu_{j_k+1}(A_k)^2.
(The sets R_k, C_k need not be intervals.)

## Proof of the first statement

If A = 0 the claim is trivial; scale so that the Frobenius norm is 1. Put H = A^*A, let E_k : C^{m_k} -> C^N be the
coordinate isometry onto C_k and H_k = E_k |A_k|^2 E_k^* (N x N). Fix L > 2N.

**Reduction.** It suffices to find Hermitian N x N matrices M_1..M_r with
tr M_k^j = tr H_k^j and tr (sum_k M_k)^j = tr H^j for 0 <= j < L.
Equal power sums give equal spectra, so M_k = V_k H_k V_k^* and H = W^*(sum M_k)W with V_k, W unitary; U_k = W^* V_k E_k.

**Spaces.** V = (C^d (x) C^N)^{(x)n}, S = (C^d (x) C^N (x) C^r)^{(x)n}. For a one-site operator M let Gamma(M) = (1/n) sum_s M_s.
Then ||Gamma(M)|| <= ||M||, Gamma(M)^* = Gamma(M^*), [Gamma(M),Gamma(M')] = (1/n) Gamma([M,M']).
On S: T^k_{ij} = Gamma(1 (x) E_ij (x) |k><k|). On V: T_{ij} = Gamma(1 (x) E_ij). Write T^k, T for the N x N matrices of these operators.
Let k(a,i) be the index of the block containing (a,i). Define J : V -> S as the n-th tensor power of
e_a (x) e_i -> e_a (x) e_i (x) e_{k(a,i)} (an isometry), and m : S -> V as the n-th tensor power of the map forgetting the C^r factor
(e_a (x) e_i (x) e_k -> e_a (x) e_i). Then mJ = 1 and m (sum_k T^k_{ij}) = T_{ij} m. (The norm of m is exponentially large; it is never used.)

Put (operator-valued; (T^k)^j is the matrix power)
Phi_V = sum_{j<L} (tr T^j - tr H^j)^2 on V,  Phi_S = sum_{j<L} (tr (sum_k T^k)^j - tr H^j)^2 on S,
D = sum_k sum_{j<L} (tr (T^k)^j - tr H_k^j)^2 on S.
As (T^k_{ij})^* = T^k_{ji}, all traces are self-adjoint, so Phi_V, Phi_S, D are positive semidefinite. Moreover:

1. m Phi_S = Phi_V m.
2. D commutes with every T^k_{ij}, hence with Phi_S. (gl_N relation [T_ab,T_cd] = (1/n)(delta_bc T_ad - delta_ad T_cb) extends by
   induction to [T_ab,(T^j)_cd] = (1/n)(delta_bc (T^j)_ad - delta_ad (T^j)_cb); take the trace. For k != l the operators T^k, T^l commute.)
3. D maps im J into im J. Indeed im J is the kernel of the diagonal operator
   Z = sum_k sum_{i not in C_k} T^k_{ii} + Gamma(sum_k 1_{a not in R_k} (x) 1 (x) |k><k|):
   Z counts (over n) violations of i_s in C_k, a_s in R_k, and by the tiling property (a,i) in R_k x C_k iff k = k(a,i).
   D commutes with the first summand by 2, and with the second because that one commutes with all T^k_{ij}. **This is the only place the tiling is used.**
   So D J = J D' with D' = J^* D J.
4. Let x = A as a unit vector of C^d (x) C^N and v = x^{(x)n}. Law of large numbers: ||Gamma(M) y^{(x)n} - <y,My> y^{(x)n}|| <= ||M - <y,My>|| / sqrt n for a unit vector y.
   Here <x, (1 (x) E_ij) x> = H_ij and <J_1 x, (1 (x) E_ij (x) |k><k|) J_1 x> = (H_k)_ij. As the operators are uniformly bounded,
   Phi_V v -> 0 and D J v -> 0 as n -> infinity.

**Lemma 1.** If Phi_S + D >= delta > 0 on S then <v, Phi_V v> + <Jv, D Jv> >= (delta/2) ||v||^2.
*Proof.* Let z be an eigenvector of Phi_V (value b) and y one of D' (value a) with <z,y> != 0. Then a + b >= delta: put w = m^*z. By 1,
Phi_S w = b w. The space K = ker(Phi_S - b) is D-invariant and D >= delta - b on K. If a < delta - b then D - a is
injective, hence onto on K, w = (D - a) w', and <z,y> = <z, mJy> = <w,Jy> = <w',(D-a)Jy> = 0, a contradiction.
Split v = v_< + v_>= along eigenspaces of D' with a < delta/2 or a >= delta/2, and let P project onto the eigenspaces of Phi_V with b < delta/2.
Then P v_< = 0, so ||Pv||^2 <= ||v_>=||^2 <= (2/delta) <v,D'v>, and ||(1-P)v||^2 <= (2/delta) <v,Phi_V v>. Add. QED

By 4 and Lemma 1, the least eigenvalue of Phi_S + D on S tends to 0; so there are unit vectors u_n in S with (Phi_S + D) u_n -> 0.

**Lemma 2 (classical limit).** Let t_{n,i} (i in a finite set) be operators on Hilbert spaces, uniformly bounded, with commutators
tending to 0 in norm, closed under * (t_{n,i}^* = t_{n,i'}), let a be a noncommutative polynomial and u_n unit vectors with a(t_n) u_n -> 0.
Then there are complex numbers c_i with c_{i'} = conj(c_i) and a(c) = 0.
*Proof.* On the free algebra F take the seminorm ||w|| = lim_U ||w(t_n)|| along a free ultrafilter U. The completion of F (mod null vectors) is a unital
Banach algebra, commutative since the generators commute there. a is not invertible in it: otherwise some w in F has ||wa - 1|| < 1/2, whereas
(w a)(t_n) u_n -> 0 gives ||wa - 1|| >= 1. So some character chi kills a. c_i = chi(t_i). For self-adjoint combinations
h of the generators and real s, |chi(h) + is|^2 <= ||h + is||^2 <= ||h||^2 + s^2 for all s, so chi(h) is real. QED

Apply Lemma 2 to the T^k_{ij} on S and a = Phi_S + D: M_k = (c^k_{ij}) are Hermitian and
sum_j (tr(sum M_k)^j - tr H^j)^2 + sum_k sum_j (tr M_k^j - tr H_k^j)^2 = 0, a sum of squares of real numbers. So each term is 0, which is what the reduction needs. QED

## Corollary 8.2.2 for every partitioning

||Ax||^2 = sum_k ||A_k U_k^* x||^2. On the space of x with U_k^* x orthogonal to the top j_k right singular vectors of A_k for each k (codimension at
most j_1+...+j_r) this is <= sum_k mu_{j_k+1}(A_k)^2 ||x||^2; that space meets the span of the top j_1+...+j_r+1 right singular vectors of A. QED

## Remark (origin)
The argument is a form of: a product of polynomials f_k in the entries of block k, of GL-type lambda_k, has only components of types lambda with nonzero
Littlewood-Richardson coefficient c^lambda_{lambda_1..lambda_r}; combined with concentration of A^{(x)n} on types near n*spec(A^*A).
