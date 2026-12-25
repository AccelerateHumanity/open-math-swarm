# The Euclidean ball is not an optimal centre of the symmetric Banach-Mazur compactum

**Source.** *Banach-Mazur distance and related methods of comparing convex bodies*, arXiv:2611.21947, Problem 7 (i).

**Statement.** M^n is the class of centrally symmetric convex bodies (compact, convex, non-empty interior) in R^n.
d(C,D) = inf{λ : D ⊂ a(C) ⊂ h_λ(D)}, a an affine bijection, h_λ a homothety of ratio λ > 0 (this forces λ ≥ 1).
The radius of M^n is min_K max_L d(K,L), K, L in M^n. Problem 7: for n ≥ 3, is the radius (i) strictly smaller than √n,
(ii) smaller than θ√n with a universal θ < 1?

**Verdict.** (i) is true: **for every n ≥ 2 there are K in M^n and ρ < √n with d(K,L) ≤ ρ for all L in M^n.**
The proof is complete below and formalized in `solution.lean` (accepted by the checker, id
`own_arXiv_2611_21947_Problem_7_i_68bfd7fc`; axioms propext, Classical.choice, Quot.sound).
For n = 2 the exact radius √(3/2) was already known (Asplund, Stromquist).
Not settled: (ii), any explicit gap √n − radius (the argument is by compactness), and Lassak's conjecture that his body W_n
has this property (the centre here is a different one).

## Proof

Let n ≥ 2, B the unit ball, S the unit sphere, h_M the support function, x⊗x the matrix xxᵀ.
A pair (X,Θ) of subsets of S is called *good* if ⟨x,θ⟩² ≤ 1/n for x in X, θ in Θ, and
conv{x⊗x : x∈X} meets conv{θ⊗θ : θ∈Θ}.

**Step 1 (rigidity).** Let G be a common point, G = Σ c_i x_i⊗x_i = Σ d_j θ_j⊗θ_j, all weights positive with sum 1.
Then tr G = 1 and tr G² = Σ c_i d_j ⟨x_i,θ_j⟩² ≤ 1/n, so |G − I/n|² = tr G² − 2/n + 1/n ≤ 0 and G = I/n.
For x in X: 1/n = ⟨Gx,x⟩ = Σ d_j⟨x,θ_j⟩², where all terms are ≤ 1/n, so ⟨x,θ_j⟩² = 1/n for all j.
Likewise ⟨x_i,θ⟩² = 1/n for all θ in Θ and all i. As Σ c_i x_i⊗x_i = I/n, the x_i span R^n, and so do the θ_j.
Choose bases p_1..p_n among the x_i and q_1..q_n among the θ_j. Points x in X are determined by the vector
(⟨x,q_j⟩)_j in {±1/√n}^n, points θ by (⟨p_i,θ⟩)_i; so X and Θ are finite.

**Step 2 (finitely many classes).** The *code* of (X,Θ,p,q) is the set of vectors (⟨x,q_j⟩)_j, the set of vectors
(⟨p_i,θ⟩)_i, and the matrix (⟨p_i,q_j⟩). There are finitely many codes. If (X,Θ,p,q) and (X',Θ',p',q') have the same code,
let P, Q be the linear maps with P p_i = p'_i, Q q_j = q'_j. Then ⟨Px,Qy⟩ = ⟨x,y⟩ for all x, y, whence P X ⊂ X',
Q Θ ⊂ Θ'. So |Px| = 1 on X, and Σ c_i x_i⊗x_i = I/n gives tr PᵀP = n; likewise tr QᵀQ = n. Also tr PᵀQ = n since PᵀQ = I.
So |P−Q|² = n − 2n + n = 0, P = Q is orthogonal, and it maps X into X' and Θ into Θ'.
Hence there is a finite list (X_a,Θ_a) of good pairs such that every good pair is moved by a rotation or reflection into
some member of the list.

**Step 3 (caps).** For n ≥ 2, x in X_a and θ in Θ_a satisfy |⟨x,θ⟩| ≤ 1/√n < 1. Given finitely many pairs (f,f') of unit
vectors there is an orthogonal map R with Rf ≠ ±f' for all of them: take the reflection fixing the line of a vector v outside
the finitely many proper subspaces span(f+f'), span(f−f'), f^⊥. Applying this inductively to the list we may replace
its members by orthogonal images so that W = ∪X_a, Z = ∪Θ_a satisfy |⟨w,z⟩| < 1 on W×Z. As W, Z are finite, some m < 1
has |⟨w,z⟩| < m on W×Z. Put C = {y∈B : |⟨w,y⟩| ≥ m for some w∈W} and O = {y : |⟨w,y⟩| > m for some w∈W}.
C is compact and symmetric, O is open, O∩B ⊂ C, W ⊂ O, Z∩C = ∅.
So for every good (X,Θ) there is an orthogonal R with RX ⊂ O and RΘ∩C = ∅.
Define **K_ε = conv(B ∪ (1+ε)C)**. It is a body in M^n and B ⊂ K_ε ⊂ (1+ε)B.

**Step 4 (Loewner position; known).** Every L in M^n has an affine image M, symmetric about 0, with B/√n ⊂ M ⊂ B: among
linear images of L−c inside B take one of maximal determinant. If v∉M, |v| ≤ 1/√n, separation gives u with |⟨m,u⟩| ≤ 1 on M
and ⟨v,u⟩ > 1, so κ = |u|² > n. The map T that multiplies u by α and is β on u^⊥, with β² = 1−δ, α² = 1+δ(κ−1), satisfies
|Tm|² ≤ β² + (α²−β²)/κ = 1 on M, and (det T)² = α²β^{2(n−1)} ≥ (1+δ(κ−1))(1−(n−1)δ) > 1 for small δ > 0, a contradiction.

**Step 5 (compactness).** Suppose the theorem fails. Let ε_j ↓ 0, ε_j ≤ 1/3. For each j there is L_j with
d(K_{ε_j},L_j) > √n/(1+ε_j) (a number ≥ 1). Let M_j be as in Step 4 for L_j and
N_j = {u : |⟨m,u⟩| ≤ 1/√n for m∈M_j}. Then N_j ⊂ B, and by the bipolar theorem v∉M_j implies ⟨v,u⟩ > 1/√n for some
u∈N_j. Pass to a subsequence with M_j → M, N_j → N in the Hausdorff metric (in Lean: limits along an ultrafilter).
Let X = M∩S, Θ = N∩S. Then |⟨x,θ⟩| ≤ 1/√n on X×Θ.

*Case A: (X,Θ) is good.* Take R from Step 3. For large j:
 (a) (1+ε_j)R M_j ⊂ K_{ε_j}. Otherwise there are y_j∈M_j (infinitely many j) with (1+ε_j)Ry_j ∉ K_{ε_j}; then
 Ry_j∉C and |(1+ε_j)y_j| > 1. A limit y lies in X, so Ry∈O, hence Ry_j∈O∩B ⊂ C for large j, a contradiction.
 (b) K_{ε_j} ⊂ √n R M_j. For B this is Step 4. Otherwise there are c_j∈C with (1+ε_j)R⁻¹c_j/√n ∉ M_j, and u_j∈N_j with
 (1+ε_j)⟨R⁻¹c_j,u_j⟩ > 1. For limits c∈C, u∈N: ⟨R⁻¹c,u⟩ ≥ 1 with both norms ≤ 1, so R⁻¹c = u∈Θ and Ru = c∈C, a contradiction.
 By (a), (b) d(K_{ε_j},L_j) ≤ √n/(1+ε_j), a contradiction.

*Case B: the two convex hulls are disjoint.* They are compact, so there are a matrix A and α < β with ⟨Ax,x⟩ < α on X and
⟨Aθ,θ⟩ > β on Θ. Let T = I+tA with t > 0 small, a = |A|. By compactness of M, N, for small t and then all large j
 |y|²+2t⟨Ay,y⟩ < 1+2tα on M_j and |u|²−2t⟨Au,u⟩ < 1−2tβ on N_j.
 So |Ty|² ≤ R_1 := 1+2tα+t²a² on M_j. If u∈N_j and w = T^{-ᵀ}u, then |w| ≤ 2, |w−u| ≤ 2ta, and
 |w|² = |u|² − 2t⟨Au,u⟩ − t(2⟨Au,w−u⟩+⟨A(w−u),w⟩) ≤ R_2 := 1−2tβ+8t²a². Since α < β, R_1R_2 < 1 for small t; fix such t.
 With T' = T/√R_1: T'M_j ⊂ B ⊂ K_{ε_j}. If k∈K_{ε_j} and v = ((1+ε_j)/√n) T'⁻¹k ∉ M_j, some u∈N_j gives
 1 < (1+ε_j)√R_1⟨k,w⟩ ≤ (1+ε_j)²√(R_1R_2), false for large j. So again d(K_{ε_j},L_j) ≤ √n/(1+ε_j), a contradiction. ∎

## Notes

* The outline (rigidity, finiteness, perturbation of the ball, compactness) was supplied with the task. Checked and changed here:
  the bodies must be normalised in Loewner position before taking limits; the smooth perturbation is replaced by a convex hull with
  caps; the extremality of the limit body is replaced by the direct Case B.
* Step 1 is the equality case of the proof of d(M,B) ≤ √n from Ader's decomposition (Grundbacher-Kobos, Theorem 1.2 and Corollary 2.2).
* In Lean the radius is an infimum of suprema with values in [0,∞]; the bound is uniform in L, so min/max versus inf/sup does not matter.

## Prior art

`cloud/prior.py` (GitHub, trackers, local arXiv list) and several web searches gave no solution. The one GitHub hit naming the
paper concerns another problem (judged from its title; not opened). Not searched (blocked): Zenodo, Palomar registry, Semantic Scholar.
Not seen: Lassak 1991 (known only through the survey).

## References

* The survey arXiv:2611.21947 (Problem 7; Theorem 4; the remark on W_n before Theorem 24).
* F. Grundbacher, T. Kobos, arXiv:2407.08829.
* W. Stromquist, Math. Scand. 48 (1981) 205-225; E. Asplund, Math. Scand. 8 (1960) 171-180 (cited from the survey).
* M. Lassak, Bull. Pol. Ac. Math. 39 (1991) 219-223 (cited from the survey).
