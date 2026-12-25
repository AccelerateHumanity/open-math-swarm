
/-! ### Conclusion -/

section Final

open scoped Matrix.Norms.L2Operator MatrixOrder

lemma absM_sq {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℂ) : absM X ^ 2 = Xᴴ * X := by
  rw [absM]
  exact CFC.sq_sqrt _ (Matrix.nonneg_iff_posSemidef.2 (Matrix.posSemidef_conjTranspose_mul_self X))

lemma inj_isom {a b : ℕ} (f : Fin a → Fin b) (hf : Function.Injective f) :
    ((1 : Matrix (Fin b) (Fin b) ℂ).submatrix id f)ᴴ * (1 : Matrix (Fin b) (Fin b) ℂ).submatrix id f = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id, Matrix.one_apply]
  rw [Finset.sum_eq_single (f i)]
  · simp [hf.eq_iff]
  · intro l _ hl; simp [hl]
  · simp

lemma part_one {d d' r : ℕ} (B : BlockPartition d d' r) (A : Matrix (Fin d) (Fin d') ℂ) :
    ∃ U : (k : Fin r) → Matrix (Fin d') (Fin (B.m k)) ℂ, (∀ k, (U k)ᴴ * U k = 1) ∧
      Aᴴ * A = ∑ k, U k * ((B.block A k)ᴴ * B.block A k) * (U k)ᴴ := by
  classical
  choose lab hlab huniq using B.tile
  let Ah : Fin r → Matrix (Fin d) (Fin d') ℂ := fun k => Matrix.of fun i j => if lab i j = k then A i j else 0
  let c : Cells A Ah :=
    { lab := lab
      Rs := fun k i => B.row k ≤ i ∧ (i : ℕ) < B.row k + B.n k
      Cs := fun k j => B.col k ≤ j ∧ (j : ℕ) < B.col k + B.m k
      lab_iff := fun i j k => ⟨fun h => h ▸ hlab i j, fun h => (huniq i j k h).symm⟩
      val := fun k i j h => by simp [Ah, h]
      zero := fun k i j h => by simp [Ah, h] }
  obtain ⟨W, hW, h⟩ := main_all c
  let f : (k : Fin r) → Fin (B.n k) → Fin d := fun k i =>
    ⟨B.row k + i, by have := B.row_le k; have := i.2; omega⟩
  let e : (k : Fin r) → Fin (B.m k) → Fin d' := fun k j =>
    ⟨B.col k + j, by have := B.col_le k; have := j.2; omega⟩
  have hf : ∀ k, Function.Injective (f k) := fun k i j hij => by
    have := congrArg Fin.val hij; simp only [f] at this; exact Fin.ext (by omega)
  have he : ∀ k, Function.Injective (e k) := fun k i j hij => by
    have := congrArg Fin.val hij; simp only [e] at this; exact Fin.ext (by omega)
  let F := fun k => (1 : Matrix (Fin d) (Fin d) ℂ).submatrix id (f k)
  let G := fun k => (1 : Matrix (Fin d') (Fin d') ℂ).submatrix id (e k)
  have hF : ∀ k, (F k)ᴴ * F k = 1 := fun k => inj_isom _ (hf k)
  have hG : ∀ k, (G k)ᴴ * G k = 1 := fun k => inj_isom _ (he k)
  have hAh : ∀ k, Ah k = F k * B.block A k * (G k)ᴴ := by
    intro k
    ext i j
    have hR : (F k * B.block A k * (G k)ᴴ) i j = ∑ b, ∑ a, (if i = f k a then (1 : ℂ) else 0) * A (f k a) (e k b) *
        (if j = e k b then 1 else 0) := by
      simp only [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      simp only [F, G, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id, Matrix.one_apply,
        BlockPartition.block, Matrix.of_apply, f, e]
      split_ifs <;> simp
    rw [hR]
    by_cases hk : lab i j = k
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (c.lab_iff i j k).1 hk
      have hi : i = f k ⟨i - B.row k, by omega⟩ := Fin.ext (by simp only [f]; omega)
      have hj : j = e k ⟨j - B.col k, by omega⟩ := Fin.ext (by simp only [e]; omega)
      rw [Finset.sum_eq_single ⟨j - B.col k, by omega⟩, Finset.sum_eq_single ⟨i - B.row k, by omega⟩]
      · rw [← hi, ← hj]; simp [Ah, hk]
      · intro a _ ha
        rw [ite_eq_right (fun h => ha (hf k (h.symm.trans hi)))]; simp
      · simp
      · intro b _ hb
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [ite_eq_right (c := j = e k b) (fun h => hb (he k (h.symm.trans hj)))]; simp
      · simp
    · have h0 : Ah k i j = 0 := by simp [Ah, hk]
      rw [h0]
      symm
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a _ => ?_
      by_cases hi : i = f k a
      · by_cases hj : j = e k b
        · exfalso; apply hk
          refine (c.lab_iff i j k).2 ⟨?_, ?_⟩
          · have := congrArg Fin.val hi; simp only [f] at this; have := a.2; constructor <;> omega
          · have := congrArg Fin.val hj; simp only [e] at this; have := b.2; constructor <;> omega
        · simp [hj]
      · simp [hi]
  refine ⟨fun k => W k * G k, fun k => ?_, ?_⟩
  · calc (W k * G k)ᴴ * (W k * G k) = (G k)ᴴ * ((W k)ᴴ * W k) * G k := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hW, Matrix.mul_one, hG]
  · rw [h]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (Ah k)ᴴ * Ah k = G k * ((B.block A k)ᴴ * B.block A k) * (G k)ᴴ := by
      rw [hAh]
      calc _ = G k * ((B.block A k)ᴴ * ((F k)ᴴ * F k) * B.block A k) * (G k)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = _ := by rw [hF, Matrix.mul_one]
    rw [this]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The quadratic form of `X* X`. -/
lemma quad {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℂ) (x : EuclideanSpace ℂ (Fin m)) :
    ((‖Matrix.toEuclideanLin X x‖ ^ 2 : ℝ) : ℂ) = ⟪x, Matrix.toEuclideanLin (Xᴴ * X) x⟫_ℂ := by
  have h1 : Matrix.toEuclideanLin (Xᴴ * X) x =
      LinearMap.adjoint (Matrix.toEuclideanLin X) (Matrix.toEuclideanLin X x) := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    ext i
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [h1, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  simp

lemma sv_basis {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℂ) :
    ∃ b : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m)), ∀ x,
      ‖Matrix.toEuclideanLin X x‖ ^ 2 =
        ∑ i : Fin m, (Matrix.toEuclideanLin X).singularValues i ^ 2 * ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
  set S := Matrix.toEuclideanLin X with hS
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin m)) = m := by simp
  let b := S.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  refine ⟨b, fun x => ?_⟩
  have h1 : ((‖S x‖ ^ 2 : ℝ) : ℂ) = ⟪x, (LinearMap.adjoint S ∘ₗ S) x⟫_ℂ := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]; simp
  have h2 : ⟪x, (LinearMap.adjoint S ∘ₗ S) x⟫_ℂ = ∑ i, ⟪x, b i⟫_ℂ * ⟪b i, (LinearMap.adjoint S ∘ₗ S) x⟫_ℂ :=
    (b.sum_inner_mul_inner _ _).symm
  have h3 : ∀ i, ⟪b i, (LinearMap.adjoint S ∘ₗ S) x⟫_ℂ = ((S.singularValues i ^ 2 : ℝ) : ℂ) * ⟪b i, x⟫_ℂ := by
    intro i
    rw [← S.isSymmetric_adjoint_comp_self (b i) x,
      S.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hn i, inner_smul_left, S.sq_singularValues_fin hn]
    simp [b]
  have h4 : ((‖S x‖ ^ 2 : ℝ) : ℂ) = ((∑ i : Fin m, S.singularValues i ^ 2 * ‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [h1, h2, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h3, ← inner_conj_symm x (b i), Complex.ofReal_mul, Complex.ofReal_pow ‖_‖,
      ← Complex.conj_mul']
    ring
  exact_mod_cast h4

lemma part_two {d d' r : ℕ} {m n : Fin r → ℕ} (A : Matrix (Fin d) (Fin d') ℂ)
    (Y : (k : Fin r) → Matrix (Fin (n k)) (Fin (m k)) ℂ) (U : (k : Fin r) → Matrix (Fin d') (Fin (m k)) ℂ)
    (hU : ∀ k, (U k)ᴴ * U k = 1) (h : Aᴴ * A = ∑ k, U k * ((Y k)ᴴ * Y k) * (U k)ᴴ) (j : Fin r → ℕ) :
    mu ((∑ k, j k) + 1) A ^ 2 ≤ ∑ k, mu (j k + 1) (Y k) ^ 2 := by
  classical
  simp only [mu, Nat.add_sub_cancel]
  by_cases hJ : d' ≤ ∑ k, j k
  · rw [LinearMap.singularValues_of_finrank_le _ (by simpa using hJ)]
    have : 0 ≤ ∑ k, (Matrix.toEuclideanLin (Y k)).singularValues (j k) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    simpa using this
  push Not at hJ
  set J := ∑ k, j k with hJdef
  obtain ⟨b, hb⟩ := sv_basis A
  choose b' hb' using fun k => sv_basis (Y k)
  let ι : Fin (J + 1) → Fin d' := fun i => ⟨i, by have := i.2; omega⟩
  let Ψ : (Fin (J + 1) → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin d') :=
    { toFun := fun c => ∑ i, c i • b (ι i)
      map_add' := fun c c' => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by simp [Finset.smul_sum, smul_smul] }
  let Φ : EuclideanSpace ℂ (Fin d') →ₗ[ℂ] ((p : Σ k, Fin (j k)) → ℂ) :=
    { toFun := fun x p => if hp : (p.2 : ℕ) < m p.1 then
        ⟪b' p.1 ⟨p.2, hp⟩, Matrix.toEuclideanLin (U p.1)ᴴ x⟫_ℂ else 0
      map_add' := fun x y => by
        funext p; simp only [Pi.add_apply]; split_ifs
        · rw [map_add, inner_add_right]
        · simp
      map_smul' := fun a x => by
        funext p; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs
        · rw [map_smul, inner_smul_right]; rfl
        · simp }
  have hker : LinearMap.ker (Φ ∘ₗ Ψ) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp [hJdef]
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hc' : Φ (Ψ c) = 0 := hc
  set x := Ψ c with hx
  have hin : ∀ i : Fin d', ⟪b i, x⟫_ℂ = ∑ l, c l * (if i = ι l then 1 else 0) := fun i => by
    change ⟪b i, ∑ l, c l • b (ι l)⟫_ℂ = _
    rw [inner_sum]
    exact Finset.sum_congr rfl fun l _ => by
      rw [inner_smul_right, orthonormal_iff_ite.1 b.orthonormal]
  have hx0 : x ≠ 0 := by
    intro h0
    apply hc0
    funext l
    have := hin (ι l)
    rw [h0, inner_zero_right, Finset.sum_eq_single l] at this
    · simpa using this.symm
    · intro l' _ hl'
      rw [ite_eq_right, mul_zero]
      intro h; apply hl'; have := congrArg Fin.val h; simp only [ι] at this; exact Fin.ext this.symm
    · simp
  have hhigh : ∀ i : Fin d', J < i → ⟪b i, x⟫_ℂ = 0 := fun i hi => by
    rw [hin]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [ite_eq_right, mul_zero]
    intro h; have := congrArg Fin.val h; simp only [ι] at this; have := l.2; omega
  have hlow : (Matrix.toEuclideanLin A).singularValues J ^ 2 * ‖x‖ ^ 2 ≤ ‖Matrix.toEuclideanLin A x‖ ^ 2 := by
    rw [hb, ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : J < i
    · rw [hhigh i hi]; simp
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact pow_le_pow_left₀ (LinearMap.singularValues_nonneg _ _)
        (LinearMap.singularValues_antitone _ (by omega)) 2
  have hup : ∀ k, ‖Matrix.toEuclideanLin (Y k) (Matrix.toEuclideanLin (U k)ᴴ x)‖ ^ 2 ≤
      (Matrix.toEuclideanLin (Y k)).singularValues (j k) ^ 2 * ‖x‖ ^ 2 := by
    intro k
    set y := Matrix.toEuclideanLin (U k)ᴴ x with hy
    have h1 : ‖y‖ ≤ ‖x‖ := by
      have h2 := l2_opNorm_mulVec (U k)ᴴ x
      have h3 : ‖(U k)ᴴ‖ ≤ 1 := by
        rw [l2_opNorm_conjTranspose]
        have h4 := l2_opNorm_conjTranspose_mul_self (U k)
        have h5 : ‖(1 : Matrix (Fin (m k)) (Fin (m k)) ℂ)‖ ≤ 1 := by
          rw [← Matrix.diagonal_one, l2_opNorm_diagonal]
          exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp
        rw [hU] at h4
        nlinarith [norm_nonneg (U k)]
      have h4 : ‖y‖ ≤ ‖(U k)ᴴ‖ * ‖x‖ := h2
      exact h4.trans (mul_le_of_le_one_left (norm_nonneg _) h3)
    rw [hb' k y]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) (sq_nonneg _))
    rw [← (b' k).sum_sq_norm_inner_right y, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : (i : ℕ) < j k
    · have h2 := congrFun hc' ⟨k, ⟨i, hi⟩⟩
      have h3 : ⟪b' k i, y⟫_ℂ = 0 := by
        simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h2
        rw [dite_eq_left i.2] at h2
        exact h2
      rw [h3]; simp
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact pow_le_pow_left₀ (LinearMap.singularValues_nonneg _ _)
        (LinearMap.singularValues_antitone _ (by omega)) 2
  have hsum : ‖Matrix.toEuclideanLin A x‖ ^ 2 =
      ∑ k, ‖Matrix.toEuclideanLin (Y k) (Matrix.toEuclideanLin (U k)ᴴ x)‖ ^ 2 := by
    have h1 : ((‖Matrix.toEuclideanLin A x‖ ^ 2 : ℝ) : ℂ) =
        ((∑ k, ‖Matrix.toEuclideanLin (Y k) (Matrix.toEuclideanLin (U k)ᴴ x)‖ ^ 2 : ℝ) : ℂ) := by
      rw [quad, h, map_sum, LinearMap.sum_apply, inner_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h2 : Matrix.toEuclideanLin (Y k) (Matrix.toEuclideanLin (U k)ᴴ x) =
          Matrix.toEuclideanLin (Y k * (U k)ᴴ) x := by
        ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      rw [h2, quad]
      congr 3
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    exact_mod_cast h1
  have hpos : 0 < ‖x‖ ^ 2 := by have := norm_pos_iff.2 hx0; positivity
  refine le_of_mul_le_mul_right ?_ hpos
  rw [Finset.sum_mul]
  exact hlow.trans (hsum ▸ Finset.sum_le_sum fun k _ => hup k)

theorem solution : Statement := by
  intro d d' r B A
  obtain ⟨U, hU, h⟩ := part_one B A
  refine ⟨⟨U, hU, ?_⟩, fun j => part_two A (B.block A) U hU h j⟩
  rw [absM_sq, h]
  exact Finset.sum_congr rfl fun k _ => by rw [absM_sq]

end Final
