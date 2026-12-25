
/-! ### Overlap of highest weight subspaces -/

section Overlap

open scoped Matrix.Norms.L2Operator

variable {K K0 : Type} [Fintype K] [DecidableEq K] [Fintype K0] [DecidableEq K0] {N m : ℕ}

lemma unit_entry {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ} (hU : Uᴴ * U = 1) (i j) : ‖U i j‖ ≤ 1 :=
  entry_norm_bound_of_unitary (Matrix.mem_unitaryGroup_iff'.2 hU) i j

lemma compact_unit (m : ℕ) : IsCompact {U : Matrix (Fin m) (Fin m) ℂ | Uᴴ * U = 1} := by
  have h1 : IsCompact (Set.pi Set.univ fun _ : Fin m => Set.pi Set.univ fun _ : Fin m =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine IsCompact.of_isClosed_subset h1 ?_ ?_
  · exact isClosed_eq (Continuous.matrix_mul (Continuous.matrix_conjTranspose continuous_id)
      continuous_id) continuous_const
  · intro U hU i _ j _
    simpa using unit_entry hU i j

lemma compact_units (K : Type) (m : ℕ) :
    IsCompact {U : K → Matrix (Fin m) (Fin m) ℂ | ∀ k, (U k)ᴴ * U k = 1} := by
  have := isCompact_univ_pi fun _ : K => compact_unit m
  convert this using 1
  ext U; simp [Set.mem_pi]

lemma compact_sph (S : Submodule ℂ (E N m)) : IsCompact {b : E N m | b ∈ S ∧ ‖b‖ = 1} := by
  have h1 : IsCompact (Metric.sphere (0 : E N m) 1) := isCompact_sphere _ _
  refine IsCompact.of_isClosed_subset h1 ?_ ?_
  · exact (Submodule.isClosed_of_finiteDimensional S).inter (isClosed_eq continuous_norm continuous_const)
  · intro b hb; simpa using hb.2

lemma qrT (w : Fin N → K) (L : K × Fin m → ℕ) (g : K → Matrix (Fin m) (Fin m) ℂ) {b}
    (hb : b ∈ HW w L) : ∃ U R : K → Matrix (Fin m) (Fin m) ℂ, (∀ k, (U k)ᴴ * U k = 1) ∧ UT R ∧
      (∀ k, g k = U k * R k) ∧ T w g b = chi L R • T w U b := by
  choose U R h1 h2 h3 using fun k => qr (g k)
  refine ⟨U, R, h1, h2, h3, ?_⟩
  rw [show g = fun k => U k * R k from funext h3, T_mul, hb R h2, map_smul]

/-- Squared column norm. -/
noncomputable def cs (G : Matrix (Fin m) (Fin m) ℂ) (i : Fin m) : ℝ := ∑ l, ‖G l i‖ ^ 2

lemma cs_eq (G : Matrix (Fin m) (Fin m) ℂ) (i : Fin m) : cs G i = ((Gᴴ * G) i i).re := by
  simp only [cs, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma cs_unit (U R : Matrix (Fin m) (Fin m) ℂ) (hU : Uᴴ * U = 1) (i) : cs (U * R) i = cs R i := by
  rw [cs_eq, cs_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU,
    Matrix.one_mul]

lemma diag_le_cs (R : Matrix (Fin m) (Fin m) ℂ) (i) : ‖R i i‖ ^ 2 ≤ cs R i :=
  Finset.single_le_sum (f := fun l => ‖R l i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)

lemma cs_nonneg (R : Matrix (Fin m) (Fin m) ℂ) (i) : 0 ≤ cs R i :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma chi_le (L : K × Fin m → ℕ) (g U R : K → Matrix (Fin m) (Fin m) ℂ)
    (hU : ∀ k, (U k)ᴴ * U k = 1) (hg : ∀ k, g k = U k * R k) :
    ‖chi L R‖ ^ 2 ≤ Real.exp (∑ c, L c * (cs (g c.1) c.2 - 1)) := by
  rw [Real.exp_sum, chi, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun c _ => ?_
  rw [norm_pow, ← pow_mul, mul_comm, pow_mul, Real.exp_nat_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  refine (diag_le_cs _ _).trans ?_
  rw [hg, cs_unit _ _ (hU _)]
  linarith [Real.add_one_le_exp (cs (R c.1) c.2 - 1)]

lemma overlap_max (w : Fin N → K) (π : K → K0) (L0 : K0 × Fin m → ℕ) (L : K × Fin m → ℕ)
    (h : ¬ (II (π ∘ w) L0 ⟂ II w L)) :
    ∃ (U0 : K0 → Matrix (Fin m) (Fin m) ℂ) (U : K → Matrix (Fin m) (Fin m) ℂ),
      (∀ k, (U0 k)ᴴ * U0 k = 1) ∧ (∀ k, (U k)ᴴ * U k = 1) ∧
      ∀ h' g : K0 → Matrix (Fin m) (Fin m) ℂ, (∀ k, (h' k)ᴴ * g k = 1) →
        0 ≤ ∑ c, L0 c * (cs (h' c.1 * U0 c.1) c.2 - 1) + ∑ c, L c * (cs (g (π c.1) * U c.1) c.2 - 1) := by
  rw [II, II, Submodule.isOrtho_span] at h
  push Not at h
  obtain ⟨_, ⟨g0, b0, hb0, rfl⟩, _, ⟨g, b, hb, rfl⟩, hne⟩ := h
  obtain ⟨V0, R0, hV0, -, -, e0⟩ := qrT (π ∘ w) L0 g0 hb0
  obtain ⟨V, R, hV, -, -, e⟩ := qrT w L g hb
  rw [e0, e, inner_smul_left, inner_smul_right] at hne
  have hne' : ⟪T (π ∘ w) V0 b0, T w V b⟫_ℂ ≠ 0 := fun h => hne (by rw [h]; simp)
  have hb0' : b0 ≠ 0 := by rintro rfl; simp at hne'
  have hb' : b ≠ 0 := by rintro rfl; simp at hne'
  let f : ((K0 → Matrix (Fin m) (Fin m) ℂ) × E N m) × ((K → Matrix (Fin m) (Fin m) ℂ) × E N m) → ℝ :=
    fun p => ‖⟪T (π ∘ w) p.1.1 p.1.2, T w p.2.1 p.2.2⟫_ℂ‖
  have hf : Continuous f := by
    refine Continuous.norm (Continuous.inner ?_ ?_)
    · exact (T_cont (π ∘ w)).comp continuous_fst
    · exact (T_cont w).comp continuous_snd
  have hC := ((compact_units K0 m).prod (compact_sph (HW (π ∘ w) L0))).prod
    ((compact_units K m).prod (compact_sph (HW w L)))
  have hu : ∀ {x : E N m}, x ≠ 0 → ‖((‖x‖ : ℂ)⁻¹) • x‖ = 1 := fun {x} hx => by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  have hmem : ((V0, (‖b0‖ : ℂ)⁻¹ • b0), (V, (‖b‖ : ℂ)⁻¹ • b)) ∈
      ({U : K0 → Matrix (Fin m) (Fin m) ℂ | ∀ k, (U k)ᴴ * U k = 1} ×ˢ
        {b : E N m | b ∈ HW (π ∘ w) L0 ∧ ‖b‖ = 1}) ×ˢ
      ({U : K → Matrix (Fin m) (Fin m) ℂ | ∀ k, (U k)ᴴ * U k = 1} ×ˢ
        {b : E N m | b ∈ HW w L ∧ ‖b‖ = 1}) :=
    ⟨⟨hV0, Submodule.smul_mem _ _ hb0, hu hb0'⟩, ⟨hV, Submodule.smul_mem _ _ hb, hu hb'⟩⟩
  obtain ⟨⟨⟨U0, x0⟩, ⟨U, x⟩⟩, ⟨⟨hU0, hx0, nx0⟩, ⟨hU, hx, nx⟩⟩, hmax⟩ :=
    hC.exists_isMaxOn ⟨_, hmem⟩ hf.continuousOn
  have hpos : 0 < ‖⟪T (π ∘ w) U0 x0, T w U x⟫_ℂ‖ := by
    refine lt_of_lt_of_le ?_ (hmax hmem)
    simp only [f, map_smul, inner_smul_left, inner_smul_right, norm_mul]
    have := norm_pos_iff.2 hne'
    have := norm_pos_iff.2 hb0'
    have := norm_pos_iff.2 hb'
    simp only [RCLike.norm_conj, norm_inv, Complex.norm_real, norm_norm]
    positivity
  refine ⟨U0, U, hU0, hU, fun h' g hg => ?_⟩
  obtain ⟨W0, S0, hW0, -, eS0, e0⟩ := qrT (π ∘ w) L0 (fun k => h' k * U0 k) hx0
  obtain ⟨W, S, hW, -, eS, e⟩ := qrT w L (fun k => g (π k) * U k) hx
  have key : ⟪T (π ∘ w) (fun k => h' k * U0 k) x0, T w (fun k => g (π k) * U k) x⟫_ℂ
      = ⟪T (π ∘ w) U0 x0, T w U x⟫_ℂ := by
    rw [T_mul, T_mul w (fun k => g (π k)) U, T_inner]
    congr 1
    change T (π ∘ w) (fun k => (h' k)ᴴ) (T (π ∘ w) g _) = _
    rw [← T_mul]; simp only [hg, T_one]
  have hle := hmax (show ((W0, x0), (W, x)) ∈ _ from ⟨⟨hW0, hx0, nx0⟩, ⟨hW, hx, nx⟩⟩)
  simp only [f, Set.mem_ofPred_eq] at hle
  rw [e0, e, inner_smul_left, inner_smul_right] at key
  have k2 := congrArg norm key
  rw [norm_mul, norm_mul, RCLike.norm_conj] at k2
  have h1 : 1 ≤ ‖chi L0 S0‖ * ‖chi L S‖ := by
    by_contra hlt
    push Not at hlt
    have : ‖chi L0 S0‖ * (‖chi L S‖ * ‖⟪T (π ∘ w) W0 x0, T w W x⟫_ℂ‖) ≤
        (‖chi L0 S0‖ * ‖chi L S‖) * ‖⟪T (π ∘ w) U0 x0, T w U x⟫_ℂ‖ := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hle (by positivity)
    nlinarith
  have h2 : 1 ≤ ‖chi L0 S0‖ ^ 2 * ‖chi L S‖ ^ 2 := by
    rw [← mul_pow]; exact one_le_pow₀ h1
  have h3 := h2.trans (mul_le_mul (chi_le L0 _ _ _ hW0 eS0) (chi_le L _ _ _ hW eS)
    (by positivity) (by positivity))
  rw [← Real.exp_add] at h3
  exact Real.one_le_exp_iff.1 h3

lemma entry_deriv (A B X : Matrix (Fin m) (Fin m) ℂ) (f : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (hf : HasDerivAt f X 0) (i : Fin m) :
    HasDerivAt (fun s : ℂ => (A * f s * B) i i) ((A * X * B) i i) 0 := by
  let ℓ : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun Y => (A * Y * B) i i
      map_add' := fun Y Z => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c Y => by simp }
  exact (LinearMap.toContinuousLinearMap ℓ).hasFDerivAt.comp_hasDerivAt (0 : ℂ) hf

lemma cs_exp (X U : Matrix (Fin m) (Fin m) ℂ) (hX : Xᴴ = X) (hU : Uᴴ * U = 1) (i) :
    HasDerivAt (fun t : ℝ => cs (NormedSpace.exp ((t : ℂ) • X) * U) i)
      (2 * ((Uᴴ * X * U) i i).re) 0 := by
  have h1 : ∀ t : ℝ, cs (NormedSpace.exp ((t : ℂ) • X) * U) i =
      ((Uᴴ * NormedSpace.exp (((2 * t : ℝ) : ℂ) • X) * U) i i).re := by
    intro t
    rw [cs_eq, Matrix.conjTranspose_mul, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hX]
    have : star (t : ℂ) = t := by simp
    have e : (t : ℂ) + t = ((2 * t : ℝ) : ℂ) := by push_cast; ring
    rw [this, Matrix.mul_assoc, ← Matrix.mul_assoc (NormedSpace.exp _), ← Matrix.exp_add_of_commute _ _
      (Commute.refl _), ← add_smul, ← Matrix.mul_assoc, e]
  have h2 : HasDerivAt (fun s : ℂ => NormedSpace.exp (s • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℂ) X (0 : ℂ)
  have h3 : HasDerivAt (fun s : ℂ => (Uᴴ * NormedSpace.exp (s • X) * U) i i) ((Uᴴ * X * U) i i) 0 := by
    exact entry_deriv Uᴴ U X _ h2 i
  have h4 : HasDerivAt (fun s : ℝ => ((Uᴴ * NormedSpace.exp ((s : ℂ) • X) * U) i i).re)
      ((Uᴴ * X * U) i i).re 0 := by
    have := HasDerivAt.real_of_complex (z := 0) (e := fun s : ℂ => (Uᴴ * NormedSpace.exp (s • X) * U) i i)
      (by simpa using h3)
    exact this
  have h5 : HasDerivAt (fun t : ℝ => 2 * t) 2 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
  rw [funext h1]
  have h6 := HasDerivAt.comp (0 : ℝ) (h₂ := fun s : ℝ => ((Uᴴ * NormedSpace.exp ((s : ℂ) • X) * U) i i).re)
    (h := fun t : ℝ => 2 * t) (by simpa using h4) h5
  rw [mul_comm]
  exact h6

/-- `U diag(L) U*`. -/
noncomputable def P (U : Matrix (Fin m) (Fin m) ℂ) (q : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  U * Matrix.diagonal (fun i => (q i : ℂ)) * Uᴴ

lemma P_herm (U : Matrix (Fin m) (Fin m) ℂ) (q) : (P U q)ᴴ = P U q := by
  simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 3

lemma P_trace (U X : Matrix (Fin m) (Fin m) ℂ) (q) :
    ∑ i, q i * ((Uᴴ * X * U) i i).re = (X * P U q).trace.re := by
  have : (X * P U q).trace = (Uᴴ * X * U * Matrix.diagonal (fun i => (q i : ℂ))).trace := by
    rw [P, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [this, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_mul_ofReal, mul_comm]

lemma overlap (w : Fin N → K) (π : K → K0) (L0 : K0 × Fin m → ℕ) (L : K × Fin m → ℕ)
    (h : ¬ (II (π ∘ w) L0 ⟂ II w L)) :
    ∃ (U0 : K0 → Matrix (Fin m) (Fin m) ℂ) (U : K → Matrix (Fin m) (Fin m) ℂ),
      (∀ k, (U0 k)ᴴ * U0 k = 1) ∧ (∀ k, (U k)ᴴ * U k = 1) ∧
      ∀ k0, P (U0 k0) (fun i => L0 (k0, i)) =
        ∑ k ∈ univ.filter (fun k => π k = k0), P (U k) (fun i => L (k, i)) := by
  obtain ⟨U0, U, hU0, hU, H⟩ := overlap_max w π L0 L h
  refine ⟨U0, U, hU0, hU, ?_⟩
  set X : K0 → Matrix (Fin m) (Fin m) ℂ := fun k0 => P (U0 k0) (fun i => L0 (k0, i)) -
    ∑ k ∈ univ.filter (fun k => π k = k0), P (U k) (fun i => L (k, i)) with hXdef
  have hX : ∀ k, (X k)ᴴ = X k := fun k => by
    simp only [hXdef, Matrix.conjTranspose_sub, Matrix.conjTranspose_sum, P_herm]
  have hX' : ∀ k, (-X k)ᴴ = -X k := fun k => by rw [Matrix.conjTranspose_neg, hX]
  let φ : ℝ → ℝ := fun t =>
    ∑ c : K0 × Fin m, L0 c * (cs (NormedSpace.exp ((t : ℂ) • (-X c.1)) * U0 c.1) c.2 - 1) +
    ∑ c : K × Fin m, L c * (cs (NormedSpace.exp ((t : ℂ) • X (π c.1)) * U c.1) c.2 - 1)
  have cs1 : ∀ V : Matrix (Fin m) (Fin m) ℂ, Vᴴ * V = 1 → ∀ i, cs V i = 1 := fun V hV i => by
    rw [cs_eq, hV]; simp
  have φ0 : φ 0 = 0 := by
    simp [φ, cs1 _ (hU0 _), cs1 _ (hU _)]
  have φpos : ∀ t, 0 ≤ φ t := fun t => by
    refine H (fun k => NormedSpace.exp ((t : ℂ) • (-X k))) (fun k => NormedSpace.exp ((t : ℂ) • X k))
      fun k => ?_
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hX',
      ← Matrix.exp_add_of_commute]
    · simp
    · simp only [smul_neg]
      have : star (t : ℂ) = t := by simp
      rw [this]
      exact (Commute.refl _).neg_left
  have hd : HasDerivAt φ (∑ c : K0 × Fin m, L0 c * (2 * (((U0 c.1)ᴴ * (-X c.1) * U0 c.1) c.2 c.2).re) +
      ∑ c : K × Fin m, L c * (2 * (((U c.1)ᴴ * X (π c.1) * U c.1) c.2 c.2).re)) 0 := by
    refine HasDerivAt.add ?_ ?_
    · refine HasDerivAt.fun_sum fun c _ => ?_
      exact ((cs_exp _ _ (hX' _) (hU0 _) _).sub_const 1).const_mul _
    · refine HasDerivAt.fun_sum fun c _ => ?_
      exact ((cs_exp _ _ (hX _) (hU _) _).sub_const 1).const_mul _
  have hmin : IsLocalMin φ 0 := Filter.Eventually.of_forall fun t => by rw [φ0]; exact φpos t
  have h0 := hmin.hasDerivAt_eq_zero hd
  have e1 : ∑ c : K0 × Fin m, (L0 c : ℝ) * (2 * (((U0 c.1)ᴴ * (-X c.1) * U0 c.1) c.2 c.2).re) =
      -2 * ∑ k0, (X k0 * P (U0 k0) (fun i => L0 (k0, i))).trace.re := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k0 _ => ?_
    rw [← P_trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply, Complex.neg_re]; ring
  have e2 : ∑ c : K × Fin m, (L c : ℝ) * (2 * (((U c.1)ᴴ * X (π c.1) * U c.1) c.2 c.2).re) =
      2 * ∑ k0, (X k0 * ∑ k ∈ univ.filter (fun k => π k = k0), P (U k) (fun i => L (k, i))).trace.re := by
    rw [Fintype.sum_prod_type, ← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := π)
      (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k0 _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : π k = k0 := (Finset.mem_filter.1 hk).2
    subst hk'
    rw [← P_trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have e3 : ∑ k0, (X k0 * X k0).trace.re = 0 := by
    have : ∀ k0, (X k0 * X k0).trace.re = (X k0 * P (U0 k0) (fun i => L0 (k0, i))).trace.re -
        (X k0 * ∑ k ∈ univ.filter (fun k => π k = k0), P (U k) (fun i => L (k, i))).trace.re := by
      intro k0
      rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub]
    simp only [this, Finset.sum_sub_distrib]
    rw [e1, e2] at h0
    linarith
  have e4 : ∀ k0, 0 ≤ (X k0 * X k0).trace.re := fun k0 => by
    have := (Matrix.posSemidef_conjTranspose_mul_self (X k0)).trace_nonneg
    rw [hX] at this
    exact (Complex.le_def.1 this).1
  intro k0
  have e5 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => e4 k).1 e3 k0 (Finset.mem_univ _)
  have e6 : ((X k0)ᴴ * X k0).trace = 0 := by
    have := (Matrix.posSemidef_conjTranspose_mul_self (X k0)).trace_nonneg
    apply Complex.ext
    · rw [hX]; exact e5
    · exact (Complex.le_def.1 this).2.symm
  exact sub_eq_zero.1 (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 e6)

end Overlap
