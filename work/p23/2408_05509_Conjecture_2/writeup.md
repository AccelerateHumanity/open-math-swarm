# arXiv:2408.05509, Conjecture 2: proof in every characteristic

**Source.** A. Nikseresht, S. Namazi, M. Beygi Khormaei, *Linear Complementary Equi-Dual Codes*, arXiv:2408.05509, Conjecture 2 (Section 3, after Example 3.23). Condition Π_k is defined in Definition 3.8.

**Statement.** Every field F satisfies Π_k for every positive integer k. That is, if M is a symmetric k×k matrix over F and PM has −1 as an eigenvalue for every permutation matrix P, then the sum of all entries of M is −k. More generally, the same holds for every k×k matrix M, symmetric or not.

**Verdict.** True, over every field and for every k. We prove the stronger dichotomy the authors observed: **Me = −e or Mᵀe = −e**, where e = (1,…,1). Each alternative gives Σ M_ij = −k. The proof never divides by an integer. Lean 4 / Mathlib formalization: `solution.lean`, accepted by the checker (id `own_arXiv_2408_05509_Conjecture_2_f647b1c2`, axioms propext, Classical.choice, Quot.sound only).

## Reformulation
The scalar −1 is an eigenvalue of PM iff det(I + PM) = 0, iff det(M + P⁻¹) = 0. As P ranges over all permutation matrices, so does P⁻¹. Index permutation matrices as follows: B_τ z := Mz + z∘τ, which is the matrix M + permMatrix(τ). The hypothesis then reads:

(H) for every permutation τ of the index set ι there is z ≠ 0 with B_τ z = 0.

Call (τ, x) *one-dimensional* (OD) if x ≠ 0, B_τ x = 0, and every z with B_τ z = 0 is a scalar multiple of x. Equivalently, rank B_τ = k − 1.

## Lemma 1 (swap lemma)
Assume (H). Let (τ, x) be OD and let y be any left kernel vector, yᵀB_τ = 0. Then for all i, j:
(x_i − x_j)(y_{τ⁻¹ i} − y_{τ⁻¹ j}) = 0.

*Proof.* Take i ≠ j and τ' = (i j)∘τ. By (H) there is z ≠ 0 with B_{τ'} z = 0. Then B_τ z = z∘τ − z∘τ', and this vector is supported on the rows τ⁻¹i and τ⁻¹j. Pair it with y, using yᵀB_τ = 0:
0 = Σ_r y_r (z_{τ r} − z_{(ij)τ r}) = (z_i − z_j)(y_{τ⁻¹ i} − y_{τ⁻¹ j}).
If the second factor is 0 we are done. Otherwise z_i = z_j, so z∘τ' = z∘τ and B_τ z = 0. Then z = t x with t ≠ 0, so x_i = x_j. ∎

## Lemma 2 (combinatorics)
Suppose f, g : ι → F satisfy, for all i and j, f_i = f_j or g_i = g_j. Then f is constant or g is constant.

*Proof.* Suppose f_a ≠ f_b. Then g_a = g_b. Take any l. If f_l ≠ f_a, then g_l = g_a. If f_l = f_a, then f_l ≠ f_b, so g_l = g_b = g_a. ∎

## Lemma 3 (degeneracy)
Assume (H) and that no (τ, x) is OD. Then for every τ and every coordinate c there is z ≠ 0 with B_τ z = 0 and z_c = 0.

*Proof.* Take x ≠ 0 in ker B_τ. If x_c = 0, take z = x. Otherwise ker B_τ contains some w that is not a multiple of x. Then z = w − (w_c/x_c)x is nonzero and satisfies z_c = 0. ∎

## Proposition 4
If (H) holds for a k×k matrix M, then some (τ, x) is OD.

*Proof.* Induction on k. For k = 0, (H) is impossible: there is no nonzero vector. For the step, suppose no OD pair exists. Fix an index i₀, put ι' = ι∖{i₀}, and let M' be M with row i₀ and column i₀ deleted.

(a) *M' satisfies (H).* Take a permutation τ' of ι' and extend it by τ(i₀) = i₀. Lemma 3 gives z ≠ 0 with B_τ z = 0 and z_{i₀} = 0. Its restriction z' is nonzero and satisfies M'z' + z'∘τ' = 0.

(b) By induction, some (τ', x') is OD for M'. Since det(M' + permMatrix τ') = 0, there is a left kernel vector y' ≠ 0. By Lemmas 1 and 2, x' is constant or y' is constant. Because x' ≠ 0 and y' ≠ 0, the constant one has all coordinates nonzero.

(c) *Partial condition.* Fix a ∈ ι' and put b = τ'(a). Let τ'' = (i₀ b)∘τ, where τ extends τ'. Then τ''(a) = i₀, τ''(i₀) = b, and τ'' agrees with τ' elsewhere. Lemma 3 gives z ≠ 0 with B_{τ''} z = 0 and z_{i₀} = 0. Let z' be its restriction to ι'; z' is nonzero. A direct computation gives M'z' + z'∘τ' = z'_b·e_a. Pairing with y' gives y'_a z'_b = 0. Moreover, if z'_b = 0 then z' lies in the kernel, so z' = t x' with t ≠ 0.

- If x' is constant and nonzero: z'_b = 0 would force t x'_b = 0, which is impossible. So y'_a = 0. This holds for every a, so y' = 0, a contradiction.
- If y' is constant and nonzero: z'_b = 0, so x'_b = 0. Every b arises as τ'(a), so x' = 0, a contradiction. ∎

## Theorem
If det(I + PM) = 0 for all permutation matrices P, then Me = −e or Mᵀe = −e. Hence Σ_{i,j} M_ij = −k.

*Proof.* By Proposition 4, pick an OD pair (τ, x), and pick a left kernel vector y ≠ 0. By Lemmas 1 and 2, x is constant or y is constant.

- If x = c·e with c ≠ 0, then B_τ x = 0 gives c(Me) + c·e = 0, so Me = −e.
- If y = d·e with d ≠ 0, then yᵀB_τ = 0 gives eᵀM = −eᵀ.

In either case the total sum of the entries is −k. ∎

The argument uses only field arithmetic: no factorials, no characteristic assumption, and no symmetry of M. This settles both parts of Conjecture 2. It also extends Theorem 5 of Zhang–Wang–Qiu (arXiv:2410.11246), which covers only characteristic 0, to all fields.

## Checks
- `check.py`: an exhaustive check over F_2 (k ≤ 4), F_3 and F_5 (k ≤ 3). Every matrix satisfying the hypothesis has some τ with rank(M + P_τ) = k − 1, satisfies the dichotomy, and has entry sum −k. Counts: (2,4): 7680 matrices; (3,3): 1377; (5,3): 30625.
- `solution.lean`: the full formal proof. `Statement` is the conjunction of the symmetric case (Π_k) and the general case. It is stated with `Module.End.HasEigenvalue (Matrix.toLin' (P.permMatrix F * M)) (-1)` for all `P : Equiv.Perm (Fin k)`, over every field `F : Type u` and every k : ℕ (k = 0 is trivially true). Checker: PASS.

## Uncertainty / sources
- The proof is formally verified. The only modelling choice is how "PM has −1 as an eigenvalue" is formalized: we use Mathlib's eigenvalue of the linear map v ↦ PMv. That is the standard meaning, and it is equivalent to det(I + PM) = 0.
- Prior-art search: cloud/prior.py found no hits. GitHub search hit its rate limit, and Zenodo, Palomar and Semantic Scholar were blocked, so they were not searched. Web searches found no resolution of the conjecture in small characteristic. Only arXiv:2410.11246 turned up, and it covers characteristic 0 only.

## References
- arXiv:2408.05509 (the source; Definition 3.8, Corollaries 3.20–3.21, Conjecture 2).
- arXiv:2410.11246, Theorem 5 (characteristic 0).
