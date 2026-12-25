import Mathlib
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace Swarm
open Matrix

/-- The matrix of the Minkowski product. -/
def minkJ (F : Type) [Field F] (n : ℕ) : Matrix (Fin (n+2)) (Fin (n+2)) F :=
  Matrix.diagonal (fun i => if i = 0 then 1 else -1)

/-- `m` is a similarity factor of `J`. -/
def SimFactor {F : Type} [Field F] {n : ℕ} (J : Matrix (Fin (n+2)) (Fin (n+2)) F) (m : F) : Prop :=
  m ≠ 0 ∧ ∃ A : Matrix (Fin (n+2)) (Fin (n+2)) F, Aᵀ * J * A = m • J

section gen
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ}

/-- plane embedding of 2x2 matrices -/
def emb (i j : Fin (n+2)) (a b c d : F) : Matrix (Fin (n+2)) (Fin (n+2)) F :=
  1 + Matrix.single i i (a-1) + Matrix.single i j b + Matrix.single j i c + Matrix.single j j (d-1)

lemma emb_mul {i j : Fin (n+2)} (h : i ≠ j) (a b c d a' b' c' d' : F) :
    emb i j a b c d * emb i j a' b' c' d' =
      emb i j (a*a'+b*c') (a*b'+b*d') (c*a'+d*c') (c*b'+d*d') := by
  have h' := h.symm
  simp only [emb, add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ h, Matrix.single_mul_single_of_ne _ _ _ _ h', add_zero, zero_add]
  ext k l
  simp only [Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> ring

lemma emb_one (i j : Fin (n+2)) : emb i j (1:F) 0 0 1 = 1 := by simp [emb]

lemma emb_transpose (i j : Fin (n+2)) (a b c d : F) : (emb i j a b c d)ᵀ = emb i j a c b d := by
  simp only [emb, transpose_add, transpose_one, transpose_single]; abel

lemma emb_transvection (i j : Fin (n+2)) (c : F) : Matrix.transvection i j c = emb i j 1 c 0 1 := by
  simp [emb, Matrix.transvection]

lemma J_emb (j : Fin (n+2)) (h : j ≠ 0) (a b c d : F) :
    minkJ F n * emb 0 j a b c d = emb 0 j a (-b) (-c) d * minkJ F n := by
  ext k l
  simp only [minkJ, diagonal_mul, mul_diagonal, emb, Matrix.add_apply, Matrix.single_apply, Matrix.one_apply]
  by_cases h1 : k = 0 <;> by_cases h2 : l = 0 <;> by_cases h3 : k = j <;> by_cases h4 : l = j <;>
   by_cases h5 : k = l <;> simp_all [eq_comm]

variable (P : Matrix (Fin (n+2)) (Fin (n+2)) F → Prop)
  (hmul : ∀ A B, P A → P B → P (A * B))
  (hinv : ∀ A B, A * B = 1 → P A → P B)
  (hE : ∀ (A : Matrix (Fin (n+2)) (Fin (n+2)) F) (m : F), m ≠ 0 → Aᵀ * A = m • 1 → P A)
  (hM : ∀ (A : Matrix (Fin (n+2)) (Fin (n+2)) F) (m : F), m ≠ 0 → Aᵀ * minkJ F n * A = m • minkJ F n → P A)

include hE in
lemma P_rot {i j : Fin (n+2)} (h : i ≠ j) (a b c d : F) (h1 : a*a+c*c = 1) (h2 : a*b+c*d=0)
    (h3 : b*b+d*d=1) : P (emb i j a b c d) := by
  refine hE _ 1 one_ne_zero ?_
  rw [emb_transpose, emb_mul h, h1, h2, h3, show b*a+d*c = 0 by linarith, emb_one, one_smul]

include hM in
lemma P_boost {j : Fin (n+2)} (h : j ≠ 0) (a b : F) (h1 : a*a-b*b = 1) : P (emb 0 j a b b a) := by
  refine hM _ 1 one_ne_zero ?_
  rw [emb_transpose, Matrix.mul_assoc, J_emb j h, ← Matrix.mul_assoc, emb_mul h.symm,
    show a*a+b*(-b) = 1 by linarith, show a*(-b)+b*a = 0 by ring, show b*a+a*(-b) = 0 by ring,
    show b*(-b)+a*a = 1 by linarith, emb_one, one_smul, one_mul]

/-- the unipotent matrix along the null direction -/
def N (j : Fin (n+2)) (x : F) := emb 0 j (1+x/2) (-(x/2)) (x/2) (1-x/2)

include hmul hE hM in
lemma P_N0 {j : Fin (n+2)} (h : j ≠ 0) : P (N j (-7/12 : F)) := by
  have e : N j (-7/12 : F) = emb 0 j (4/5) (-3/5) (3/5) (4/5) * emb 0 j (25/24) (7/24) (7/24) (25/24) *
      emb 0 j (3/5) (4/5) (-4/5) (3/5) := by
    rw [emb_mul h.symm, emb_mul h.symm, N]; congr 1 <;> norm_num
  rw [e]
  refine hmul _ _ (hmul _ _ (P_rot P hE h.symm _ _ _ _ ?_ ?_ ?_) (P_boost P hM h _ _ ?_)) (P_rot P hE h.symm _ _ _ _ ?_ ?_ ?_) <;> norm_num

include hmul hE hM in
lemma P_Nsq {j : Fin (n+2)} (h : j ≠ 0) (x s : F) (hx : P (N j x)) : P (N j (x*s^2)) := by
  by_cases hs : s = 0
  · subst hs
    have : N j (x*0^2) = (1 : Matrix (Fin (n+2)) (Fin (n+2)) F) := by simp [N, emb]
    rw [this]; exact hE 1 1 one_ne_zero (by simp)
  have e : N j (x*s^2) = emb 0 j ((s+1/s)/2) ((s-1/s)/2) ((s-1/s)/2) ((s+1/s)/2) * N j x *
      emb 0 j ((s+1/s)/2) (-((s-1/s)/2)) (-((s-1/s)/2)) ((s+1/s)/2) := by
    rw [N, N, emb_mul h.symm, emb_mul h.symm]; congr 1 <;> field_simp <;> ring
  rw [e]
  refine hmul _ _ (hmul _ _ (P_boost P hM h _ _ ?_) hx) (P_boost P hM h _ _ ?_) <;> field_simp <;> ring

lemma N_add {j : Fin (n+2)} (h : j ≠ 0) (x y : F) : N j x * N j y = N j (x+y) := by
  rw [N, N, N, emb_mul h.symm]; congr 1 <;> ring

include hmul hinv hE hM in
lemma P_N {j : Fin (n+2)} (h : j ≠ 0) (x : F) : P (N j x) := by
  have h0 := P_N0 P hmul hE hM h
  have h0' : P (N j (7/12 : F)) := by
    refine hinv _ _ ?_ h0
    rw [N_add h]; simp [N, emb]; norm_num
  have a := P_Nsq P hmul hE hM h _ ((x*(-12/7)+1)/2) h0
  have b := P_Nsq P hmul hE hM h _ ((x*(-12/7)-1)/2) h0'
  have := hmul _ _ a b
  rw [N_add h] at this
  convert this using 2; ring

include hmul hinv hE hM in
lemma P_tr0 {j : Fin (n+2)} (h : j ≠ 0) (z : F) : P (emb 0 j 1 z 0 1) := by
  have a := P_N P hmul hinv hE hM h
  have hD : P (emb 0 j (1:F) 0 0 (-1)) := P_rot P hE h.symm _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have e : emb 0 j 1 z 0 1 = N j 1 * (emb 0 j (1:F) 0 0 (-1) * N j (z/2) * emb 0 j (1:F) 0 0 (-1)) * N j (-1) := by
    rw [N, N, N]; simp only [emb_mul h.symm]; congr 1 <;> ring
  rw [e]
  exact hmul _ _ (hmul _ _ (a _) (hmul _ _ (hmul _ _ hD (a _)) hD)) (a _)

include hmul hinv hE hM in
lemma P_tr (i j : Fin (n+2)) (h : i ≠ j) (z : F) : P (Matrix.transvection i j z) := by
  obtain ⟨σ, h0, h1⟩ : ∃ σ : Equiv.Perm (Fin (n+2)), σ i = 0 ∧ σ j ≠ 0 := by
    refine ⟨Equiv.swap i 0, by simp, ?_⟩
    intro hh
    have : Equiv.swap i 0 j = Equiv.swap i 0 i := by rw [hh]; simp
    exact h ((Equiv.swap i 0).injective this).symm
  have hs : ∀ τ : Equiv.Perm (Fin (n+2)), P ((1 : Matrix (Fin (n+2)) (Fin (n+2)) F).submatrix τ id) := by
    intro τ
    refine hE _ 1 one_ne_zero ?_
    rw [transpose_submatrix, transpose_one, Matrix.submatrix_mul_equiv (e₂ := τ)]
    simp
  have key := P_tr0 P hmul hinv hE hM h1 z
  have e : Matrix.transvection i j z = (1 : Matrix (Fin (n+2)) (Fin (n+2)) F).submatrix σ id *
      emb 0 (σ j) 1 z 0 1 * (1 : Matrix (Fin (n+2)) (Fin (n+2)) F).submatrix σ.symm id := by
    rw [← emb_transvection]
    ext k l
    have : (1 : Matrix (Fin (n+2)) (Fin (n+2)) F).submatrix σ.symm id = (1 : Matrix (Fin (n+2)) (Fin (n+2)) F).submatrix id σ := by
      ext a b; simp [Matrix.one_apply, Equiv.symm_apply_eq]
    rw [this]
    have e2 : (1 : Matrix (Fin (n+2)) (Fin (n+2)) F).submatrix σ id * transvection 0 (σ j) z * (1 : Matrix (Fin (n+2)) (Fin (n+2)) F).submatrix id σ
       = (transvection 0 (σ j) z).submatrix σ σ := by
      ext a b
      simp [Matrix.mul_apply, Matrix.one_apply]
    rw [e2]
    simp only [Matrix.transvection, submatrix_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, ← h0, σ.injective.eq_iff]
  rw [e]
  exact hmul _ _ (hmul _ _ (hs _) key) (hs _)

include hmul hinv hE hM in
lemma P_swapdiag (i : Fin (n+2)) (a : F) (ha : a ≠ 0) :
    P (diagonal (Pi.mulSingle i a * Pi.mulSingle 0 a⁻¹)) := by
  by_cases hi : i = 0
  · subst hi
    rw [← Pi.mulSingle_mul, mul_inv_cancel₀ ha]
    simp only [Pi.mulSingle_one]
    exact hE _ 1 one_ne_zero (by simp)
  have t := P_tr P hmul hinv hE hM
  have e : diagonal (Pi.mulSingle i a * Pi.mulSingle 0 a⁻¹) = emb i 0 a 0 0 a⁻¹ := by
    ext k l
    simp only [emb, diagonal_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Pi.mul_apply, Pi.mulSingle_apply]
    by_cases h1 : k = 0 <;> by_cases h2 : l = 0 <;> by_cases h3 : k = i <;> by_cases h4 : l = i <;>
      by_cases h5 : k = l <;> simp_all [eq_comm]
  have t1 : ∀ z, P (emb i 0 1 z 0 1) := fun z => by rw [← emb_transvection]; exact t _ _ hi z
  have t2 : ∀ z, P (emb i 0 1 0 z 1) := fun z => by
    have := t 0 i (Ne.symm hi) z
    convert this using 1
    simp [emb, transvection]
  have e2 : emb i 0 a 0 0 a⁻¹ = emb i 0 1 a 0 1 * emb i 0 1 0 (-a⁻¹) 1 * emb i 0 1 a 0 1 *
      (emb i 0 1 (-1) 0 1 * emb i 0 1 0 1 1 * emb i 0 1 (-1) 0 1) := by
    simp only [emb_mul hi]; congr 1 <;> field_simp <;> ring
  rw [e, e2]
  exact hmul _ _ (hmul _ _ (hmul _ _ (t1 _) (t2 _)) (t1 _)) (hmul _ _ (hmul _ _ (t1 _) (t2 _)) (t1 _))

include hmul hinv hE hM in
lemma P_diag0 (D : Fin (n+2) → F) (hD : ∀ i, D i ≠ 0) :
    P (diagonal (D * Pi.mulSingle 0 (∏ i, D i)⁻¹)) := by
  have e : D * Pi.mulSingle 0 (∏ i, D i)⁻¹ = ∏ i, (Pi.mulSingle i (D i) * Pi.mulSingle 0 (D i)⁻¹) := by
    rw [Finset.prod_mul_distrib, Finset.univ_prod_mulSingle]
    congr 1
    ext k
    simp only [Finset.prod_apply, Pi.mulSingle_apply]
    by_cases h : k = 0 <;> simp [h]
  rw [e]
  refine Finset.prod_induction _ (fun D => P (diagonal D)) ?_ ?_ ?_
  · intro a b ha hb
    have := hmul _ _ ha hb
    rwa [diagonal_mul_diagonal] at this
  · exact hE _ 1 one_ne_zero (by simp)
  · intro i _
    exact P_swapdiag P hmul hinv hE hM i _ (hD i)

include hmul hinv hE hM in
theorem P_all
   (hc : ∀ c : F, 0 < c → ∃ m₁ m₂, SimFactor (1 : Matrix (Fin (n+2)) (Fin (n+2)) F) m₁ ∧ SimFactor (minkJ F n) m₂ ∧
     c^2 = (m₁*m₂)^(n+2)) (M : Matrix (Fin (n+2)) (Fin (n+2)) F) (hMd : M.det ≠ 0) : P M := by
  have t := P_tr P hmul hinv hE hM
  -- a matrix of every determinant
  have hC : ∀ c : F, c ≠ 0 → ∃ C, P C ∧ C.det = c := by
    intro c hc0
    obtain ⟨m₁, m₂, ⟨h1, A, hA⟩, ⟨h2, B, hB⟩, h3⟩ := hc |c| (abs_pos.2 hc0)
    rw [Matrix.mul_one] at hA
    have dA : A.det^2 = m₁^(n+2) := by
      have := congrArg det hA
      simpa [det_smul, sq] using this
    have hJ : (minkJ F n).det ≠ 0 := by
      rw [minkJ, det_diagonal]; exact Finset.prod_ne_zero_iff.2 (fun i _ => by split_ifs <;> simp)
    have dB : B.det^2 = m₂^(n+2) := by
      have := congrArg det hB
      rw [det_smul, det_mul, det_mul, det_transpose, Fintype.card_fin] at this
      apply mul_right_cancel₀ hJ; rw [← this]; ring
    have h4 : (A*B).det^2 = c^2 := by
      rw [det_mul, mul_pow, dA, dB, ← mul_pow, ← h3, sq_abs]
    have pAB := hmul _ _ (hE A m₁ h1 hA) (hM B m₂ h2 hB)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h | h
    · exact ⟨_, pAB, h⟩
    · refine ⟨diagonal (Pi.mulSingle 0 (-1)) * (A*B), hmul _ _ (hE _ 1 one_ne_zero ?_) pAB, ?_⟩
      · rw [diagonal_transpose, diagonal_mul_diagonal, one_smul, ← diagonal_one]
        congr 1; ext i; by_cases hi : i = 0 <;> simp [Pi.mulSingle_apply, hi]
      · rw [det_mul, h, det_diagonal]; simp
  refine diagonal_transvection_induction_of_det_ne_zero P M hMd ?_ (fun t' => t _ _ t'.hij _) (fun A B _ _ => hmul A B)
  intro D hD
  rw [det_diagonal] at hD
  have hD' := fun i => Finset.prod_ne_zero_iff.1 hD i (Finset.mem_univ i)
  obtain ⟨C, pC, dC⟩ := hC _ hD
  obtain ⟨L, L', D', hL⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec C
  have one : P 1 := hE 1 1 one_ne_zero (by simp)
  have lst : ∀ L : List (TransvectionStruct (Fin (n+2)) F), P (L.map TransvectionStruct.toMatrix).prod := by
    intro L
    induction L with
    | nil => simpa using one
    | cons a L ih => rw [List.map_cons, List.prod_cons]; exact hmul _ _ (t _ _ a.hij a.c) ih
  have detD' : ∏ i, D' i = ∏ i, D i := by
    rw [← dC, hL, det_mul, det_mul, TransvectionStruct.det_toMatrix_prod, TransvectionStruct.det_toMatrix_prod]
    simp
  have hD'' : ∀ i, D' i ≠ 0 := fun i => Finset.prod_ne_zero_iff.1 (detD' ▸ hD) i (Finset.mem_univ i)
  have pinv : ∀ A, A.det ≠ 0 → P A → P A⁻¹ := fun A hA h =>
    hinv A _ (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA)) h
  have pD' : P (diagonal D') := by
    have dl : ∀ L : List (TransvectionStruct (Fin (n+2)) F), (L.map TransvectionStruct.toMatrix).prod.det ≠ 0 := by
      intro L; simp
    have : diagonal D' = (L.map TransvectionStruct.toMatrix).prod⁻¹ * C * (L'.map TransvectionStruct.toMatrix).prod⁻¹ := by
      rw [hL]
      rw [Matrix.mul_assoc _ _ ((L'.map TransvectionStruct.toMatrix).prod⁻¹), Matrix.mul_assoc _ _ ((L'.map TransvectionStruct.toMatrix).prod⁻¹),
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (dl L')), Matrix.mul_one, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (dl L)), Matrix.one_mul]
    rw [this]
    exact hmul _ _ (hmul _ _ (pinv _ (dl _) (lst _)) pC) (pinv _ (dl _) (lst _))
  have a1 := P_diag0 P hmul hinv hE hM D hD'
  have a2 := P_diag0 P hmul hinv hE hM D' hD''
  rw [detD'] at a2
  have a3 := pinv _ (by
    rw [det_diagonal]; refine Finset.prod_ne_zero_iff.2 (fun i _ => mul_ne_zero (hD'' i) ?_)
    by_cases hi : i = 0 <;> simp [Pi.mulSingle_apply, hi, hD]) a2
  have a4 := hmul _ _ (hmul _ _ a1 a3) pD'
  convert a4 using 1
  have e : diagonal (D' * Pi.mulSingle 0 (∏ i, D i)⁻¹) * (diagonal ((D' * Pi.mulSingle 0 (∏ i, D i)⁻¹)⁻¹) : Matrix (Fin (n+2)) (Fin (n+2)) F) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i
    have : (D' * (Pi.mulSingle 0 (∏ i, D i)⁻¹ : Fin (n+2) → F)) i ≠ 0 := by
      refine mul_ne_zero (hD'' i) ?_
      by_cases hi : i = 0 <;> simp [Pi.mulSingle_apply, hi, hD]
    exact mul_inv_cancel₀ this
  rw [Matrix.inv_eq_right_inv e, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; ext i
  have h1 := hD'' i
  by_cases hi : i = 0
  · subst hi; simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same]; field_simp
  · simp [Pi.mulSingle_apply, hi, h1]
end gen
end Swarm
