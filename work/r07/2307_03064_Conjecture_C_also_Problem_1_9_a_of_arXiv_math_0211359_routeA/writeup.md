# Equal compressions to S and S^perp in infinite dimension: partial results

**Source.** J.-C. Bourin, A Journey into Matrix Analysis, arXiv:2307.03064, Conjecture C; also Problem 1.9(a) of arXiv:math/0211359.

**Statement.** Every bounded operator A on an infinite dimensional separable Hilbert space H has a closed subspace S with
A_S unitarily equivalent to A_{S^perp}.

**Verdict: partial.** The conjecture is neither proved nor refuted here. Proved below:
a sufficient criterion (Theorem 2); the conjecture holds after a suitable Hilbert-Schmidt perturbation of arbitrarily small norm (Theorem 3), so in particular for
a norm-dense set of operators; a case with a one-dimensional reducing part (Proposition 4); and an example where the classical
construction applied to Re A fails for every choice (Proposition 5). H is complex below.

Notation: A = B + iC, B = Re A, C = Im A. If S works for A it works for aA + b (a, b scalars), so B may be replaced by
Re(e^{it}A) in everything that follows.

## Lemma 1 (reduction)
Let F be a closed subspace reducing B, dim F = dim F^perp = infinity, X = P_F C|_{F^perp} : F^perp -> F.
If dim ker X = dim ker X^*, the conjecture holds for A.

*Proof.* The polar decomposition X = |X^*|W has W a partial isometry from (ker X)^perp onto (ker X^*)^perp. By the kernel condition
W extends to a unitary V : F^perp -> F, and X = RV with R = |X^*| self-adjoint. In F + F^perp,
A = [[A_1, iX],[iX^*, A_2]], since B has no corner. Define J, J' : F -> H by Jk = (k, iV^*k)/sqrt2, J'k = (k, -iV^*k)/sqrt2.
They are isometries, <Jk, J'l> = (<k,l> - <V^*k,V^*l>)/2 = 0, and their ranges S, S' span H (k and V^*k are arbitrary), so S' = S^perp.
Next J^*AJ = (A_1 + V A_2 V^*)/2 + (-XV^* + VX^*)/2 = (A_1 + V A_2 V^*)/2, because XV^* = R = VX^*; replacing V by -V gives the same
for J'^*AJ'. So A_S and A_{S^perp} are both unitarily equivalent to (A_1 + V A_2 V^*)/2. QED

(check.py tests this identity numerically.) In terms of F: ker X^* = {x in F : Cx in F}, ker X = {x in F^perp : Cx in F^perp}.

## Theorem 2 (criterion)
Let B have an orthonormal eigenbasis (e_n), n in N (multiplicities allowed). For I in N let l2(I) be the closed span of e_n, n in I, and
a(I) = dim{x in l2(I) : Cx in l2(I)}. For finite G let L_G = {x in l2(G) : Cx in l2(G)}, and let L be the union of all L_G, i.e. the
space of finitely supported x with Cx finitely supported. The conjecture holds for A in each of these cases:

(a) L = 0;  (b) dim L = infinity;
(c) dim L < infinity, and for some finite G with L = L_G there is a partition G = G' u G'' with dim L_{G'} = dim L_{G''}.

*Proof.* Identify subsets of N with points of the compact space 2^N.

Step 1: for I in a comeager set, a(I) = sup{dim L_G : G finite, G in I}. The inequality >= is clear for all I. For k, m >= 1 let K(k,m) be the set
of I for which there are x_1..x_k in the unit ball of l2(I) with Cx_i in l2(I) and Gram matrix (<P_m x_i, P_m x_j>) >= 1/m, P_m the
projection to the first m coordinates. K(k,m) is closed: if I_r -> I, pass to weakly convergent subsequences of the x_i; for j not
in I, eventually j is not in I_r, so the j-th coordinates of the limits x_i and Cx_i vanish; the Gram condition passes to the limit as P_m has finite rank.
Also a(I) >= k iff I is in some K(k,m) (take an orthonormal k-tuple; its truncated Gram matrices tend to the identity). The boundaries of the countably many closed
sets K(k,m) are nowhere dense. If I avoids all of them and a(I) >= k, then I is interior to some K(k,m), so there is r such that every I'
agreeing with I on {1..r} is in K(k,m). Take I' = G := I n {1..r}: dim L_G = a(G) >= k. This proves Step 1.

Step 2: complementation is a homeomorphism of 2^N, and the infinite co-infinite sets are comeager. So for comeagerly many I both I and I^c are infinite
and satisfy Step 1. For such I put F = l2(I), which reduces B. By Lemma 1 it is enough that a(I) = a(I^c) for one of them.

(a) Both are 0.
(b) For any finite G_0 there is x != 0 in L such that x and Cx vanish on G_0 (finitely many linear conditions on an infinite dimensional space). Hence there are pairwise disjoint finite sets
G_1, G_2, ... with L_{G_k} != 0. For comeagerly many I, infinitely many G_k lie in I and infinitely many in I^c. Then a(I) = a(I^c) = infinity.
(c) The I with I n G = G' form a nonempty open set, so it contains an I as in Step 2. For finite M in I, L_M is contained in L = L_G, so its elements x satisfy
x, Cx in l2(M n G), which lies in l2(G'). Hence a(I) = dim L_{G'}, likewise a(I^c) = dim L_{G''}. QED

## Theorem 3 (small perturbations)
For every bounded A and eps > 0 there is a Hilbert-Schmidt K with ||K||_2 < eps such that the conjecture holds for A + K.

*Proof.* By the Weyl-von Neumann theorem there is a self-adjoint K_1 with ||K_1||_2 < eps/2 such that B + K_1 has an orthonormal eigenbasis
(e_n), n >= 1. Let K_0 be the self-adjoint Hilbert-Schmidt operator with matrix (2^{-ij}) in this basis, and C_t = C + tK_0, t real. Suppose
x != 0 is supported in {1..n} and (C_t x)_j = 0 for all j > m. Then the n x n matrix of C_t with rows m+1..m+n and columns 1..n is singular. Its
determinant is a polynomial in t whose coefficient of t^n is det(2^{-ij}), rows j = m+1..m+n, columns i = 1..n; this is
a nonzero multiple of a Vandermonde determinant with distinct nodes 2^{-j}. So for each (n,m) only finitely many t are bad, and
all but countably many t are good for all (n,m). Take such t with |t| ||K_0||_2 < eps/2. For A + K_1 + itK_0 we have L = 0; use Theorem 2(a). QED

## Proposition 4 (one-dimensional reducing part)
Let A = lambda + A' on C e_0 + H'. Assume that for some real t, Re(e^{it}A') has an orthonormal eigenbasis (v_n), n >= 1, for which the space L' of Theorem 2 (for e^{it}A') is 0,
and that Re(e^{it}lambda) is the eigenvalue at v_1. Then the conjecture holds for A.

*Proof.* We may take t = 0. The vectors u = (e_0+v_1)/sqrt2, u' = (e_0-v_1)/sqrt2, v_2, v_3, ... form an eigenbasis of B. Finite support has the same meaning for it as for
e_0, v_1, v_2, .... If x = a e_0 + x' and Cx are finitely supported, so are x' and (Im A')x', so x' = 0. Thus L = C e_0, and L = L_G
for G = {u,u'}. For the partition {u}, {u'} both spaces L_{u}, L_{u'} are 0, as e_0 is a multiple of neither. Use Theorem 2(c). QED

## Proposition 5 (where the F-method fails)
Let A = 0 + (D + iC') on C e_0 + l2(N), D = diag(1/j), C' = (2^{-(i+j)^2}), i,j >= 1. For every F reducing Re A with F, F^perp infinite dimensional, the kernels of
X and X^* have dimensions 0 and 1 in some order. So Lemma 1 with B = Re A never applies.

*Proof.* The eigenvalues of Re A are distinct, so F is a coordinate subspace; let e_0 be in F (the other case is symmetric). Let I, J be infinite and disjoint
in {1,2,..}, x != 0 in l2(I), and i the first index with x_i != 0. For j in J,
(C'x)_j = 2^{-(i+j)^2}(x_i + r_j) with |r_j| <= sum_{i'>i} |x_{i'}| 2^{(i+j)^2-(i'+j)^2} -> 0 as j -> infinity. So (C'x)_j != 0 for large j in J.
Hence {x in F : Cx in F} = C e_0 and {x in F^perp : Cx in F^perp} = 0. QED

This is **not** a counterexample to the conjecture: it concerns only this construction, only for Re A and not for Re(e^{it}A), and S need not arise from a reducing F.

## What remains
- Operators for which Theorem 2 fails for all t, e.g. those with an odd dimensional reducing part and
  rapidly decaying off-diagonal part. Case (c) can also fail without any reducing part: if C e_1 = c_11 e_1 + c_13 e_3, C e_2 = c_22 e_2 + c_23 e_3
  with c_13, c_23 != 0 and C e_3 has infinite support, B with distinct eigenvalues, and L = span(e_1,e_2), then every partition of {1,2,3} is unbalanced.
- Operators for which no Re(e^{it}A) has an eigenbasis (only the perturbation Theorem 3 is available).
- Bourin's pinching theorem (Theorem 5.1.1 of the source: if the essential numerical range contains the unit disc, A has any prescribed sequence of uniformly strict contractions as operator
  diagonal) does not give the conjecture: blocks cannot be grouped, because compressions to sums of blocks also contain uncontrolled corners. With exactly two blocks
  prescription is impossible in general: if A_S = 0 and A_{S^perp} = 0 then A is unitarily equivalent to -A.
- No counterexample was found, and no large numerical search was run: truncations have even-dimensional solutions by the known theorem, so they give no direct evidence.

## Prior art
The project's lookup and two web searches found no later treatment. Zenodo, the Palomar registry and Semantic Scholar were not reachable, and two GitHub queries were rate limited. The ingredients
(Weyl-von Neumann, Baire category) are standard; novelty of the statements above is not certain.

## Files
check.py (numerical test of Lemma 1), draft.lean (the formal statement only; its proof is `sorry`).

## References
J.-C. Bourin, arXiv:2307.03064; J.-C. Bourin, Total dilations, arXiv:math/0211359.
