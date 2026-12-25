
/-! ### Large deviations -/

section LD

open scoped Matrix.Norms.L2Operator

variable {K : Type} [Fintype K] [DecidableEq K] {N d m : ℕ}

/-- Rows of the tensor power. -/
noncomputable def row (w : Fin N → K) (A : K → Matrix (Fin d) (Fin m) ℂ) (I : Fin N → Fin d) : E N m :=
  T w (fun k => (A k)ᴴ) (EuclideanSpace.single I 1)

/-- Hilbert-Schmidt mass of the tensor power on the subspace `S`. -/
noncomputable def HS (w : Fin N → K) (A : K → Matrix (Fin d) (Fin m) ℂ) (S : Submodule ℂ (E N m)) : ℝ :=
  ∑ I, ‖S.starProjection (row w A I)‖ ^ 2

lemma row_apply (w : Fin N → K) (A : K → Matrix (Fin d) (Fin m) ℂ) (I) (j) :
    row w A I j = ∏ a, star (A (w a) (I a) (j a)) := by
  rw [row, T_apply, Finset.sum_eq_single I]
  · simp [Matrix.conjTranspose_apply]
  · intro i _ hi; simp [hi]
  · simp

lemma inner_row (w : Fin N → K) (A : K → Matrix (Fin d) (Fin m) ℂ) (I) (y : E N m) :
    ⟪row w A I, y⟫_ℂ = T w A y I := by
  rw [row, T_inner]
  simp only [Matrix.conjTranspose_conjTranspose]
  rw [EuclideanSpace.inner_single_left]; simp

lemma HS_basis (w : Fin N → K) (A : K → Matrix (Fin d) (Fin m) ℂ) (S : Submodule ℂ (E N m))
    {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℂ S) :
    HS w A S = ∑ i, ‖T w A (b i : E N m)‖ ^ 2 := by
  have h1 : ∀ x : E N m, ‖S.starProjection x‖ ^ 2 = ∑ i, ‖⟪x, (b i : E N m)⟫_ℂ‖ ^ 2 := fun x => by
    rw [Submodule.starProjection_apply, Submodule.norm_coe, ← b.sum_sq_norm_inner_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_inner, ← Submodule.starProjection_apply,
      Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 (b i).2]
  simp only [HS, h1, inner_row]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.norm_sq_eq]

lemma T_gram (w : Fin N → K) (A : K → Matrix (Fin d) (Fin m) ℂ) (M : K → Matrix (Fin m) (Fin m) ℂ)
    (hM : ∀ k, (M k)ᴴ = M k) (hAM : ∀ k, M k * M k = (A k)ᴴ * A k) (y : E N m) :
    ‖T w A y‖ ^ 2 = ‖T w M y‖ ^ 2 := by
  have h1 : ⟪T w A y, T w A y⟫_ℂ = ⟪T w M y, T w M y⟫_ℂ := by
    rw [T_inner, T_inner, ← T_mul, ← T_mul]
    simp only [hM, hAM]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  exact_mod_cast h1

lemma eig_bound (w : Fin N → K) (L : K × Fin m → ℕ) (M : K → Matrix (Fin m) (Fin m) ℂ)
    (hM : ∀ k, (M k)ᴴ = M k) (y : E N m) (θ : ℝ) (hy : T w M y = (θ : ℂ) • y)
    (hne : ∃ x ∈ II w L, ⟪y, x⟫_ℂ ≠ 0) :
    ∃ U V R : K → Matrix (Fin m) (Fin m) ℂ, (∀ k, (U k)ᴴ * U k = 1) ∧ (∀ k, (V k)ᴴ * V k = 1) ∧
      UT R ∧ (∀ k, M k * U k = V k * R k) ∧ |θ| ≤ ‖chi L R‖ := by
  have h1 : ∃ g, ∃ b ∈ HW w L, ⟪y, T w g b⟫_ℂ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx, hxy⟩ := hne
    have : (ℂ ∙ y) ⟂ II w L := by
      rw [II, Submodule.isOrtho_span]
      rintro u hu _ ⟨g, b, hb, rfl⟩
      rw [Set.mem_singleton_iff.1 hu]; exact hcon g b hb
    exact hxy (Submodule.IsOrtho.inner_eq this (Submodule.mem_span_singleton_self y) hx)
  obtain ⟨g, b, hb, hgb⟩ := h1
  obtain ⟨V, R, hV, -, -, e⟩ := qrT w L g hb
  rw [e, inner_smul_right] at hgb
  have hne' := right_ne_zero_of_mul hgb
  have hb' : b ≠ 0 := by rintro rfl; simp at hne'
  let f : (K → Matrix (Fin m) (Fin m) ℂ) × E N m → ℝ := fun p => ‖⟪y, T w p.1 p.2⟫_ℂ‖
  have hf : Continuous f := Continuous.norm (Continuous.inner continuous_const (T_cont w))
  have hC := (compact_units K m).prod (compact_sph (HW w L))
  have hmem : (V, (‖b‖ : ℂ)⁻¹ • b) ∈ {U : K → Matrix (Fin m) (Fin m) ℂ | ∀ k, (U k)ᴴ * U k = 1} ×ˢ
        {b : E N m | b ∈ HW w L ∧ ‖b‖ = 1} :=
    ⟨hV, Submodule.smul_mem _ _ hb, by
      rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hb')]⟩
  obtain ⟨⟨U, x⟩, ⟨hU, hx, nx⟩, hmax⟩ := hC.exists_isMaxOn ⟨_, hmem⟩ hf.continuousOn
  have hpos : 0 < ‖⟪y, T w U x⟫_ℂ‖ := by
    refine lt_of_lt_of_le ?_ (hmax hmem)
    simp only [f, map_smul, inner_smul_right, norm_mul]
    have := norm_pos_iff.2 hne'
    have := norm_pos_iff.2 hb'
    simp only [norm_inv, Complex.norm_real, norm_norm]
    positivity
  obtain ⟨W, S, hW, hS, eS, e2⟩ := qrT w L (fun k => M k * U k) hx
  refine ⟨U, W, S, hU, hW, hS, eS, ?_⟩
  have hle := hmax (show (W, x) ∈ _ from ⟨hW, hx, nx⟩)
  simp only [f, Set.mem_ofPred_eq] at hle
  have key : ⟪T w M y, T w U x⟫_ℂ = chi L S * ⟪y, T w W x⟫_ℂ := by
    rw [T_inner, ← inner_smul_right, ← e2, T_mul]; simp only [hM]
  rw [hy, inner_smul_left] at key
  have k2 := congrArg norm key
  rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs] at k2
  have : |θ| * ‖⟪y, T w U x⟫_ℂ‖ ≤ ‖chi L S‖ * ‖⟪y, T w U x⟫_ℂ‖ := by
    rw [k2]; exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  exact le_of_mul_le_mul_right this hpos

lemma HS_step (w : Fin N → K) (L : K × Fin m → ℕ) (A : K → Matrix (Fin d) (Fin m) ℂ)
    (M : K → Matrix (Fin m) (Fin m) ℂ)
    (hM : ∀ k, (M k)ᴴ = M k) (hAM : ∀ k, M k * M k = (A k)ᴴ * A k) (J : Submodule ℂ (E N m))
    (hJ : ∀ g, ∀ x ∈ J, T w g x ∈ J) (hne : ∀ y ∈ J, y ≠ 0 → ∃ x ∈ II w L, ⟪y, x⟫_ℂ ≠ 0)
    (β : ℝ) (hβ : ∀ U V R : K → Matrix (Fin m) (Fin m) ℂ, (∀ k, (U k)ᴴ * U k = 1) →
      (∀ k, (V k)ᴴ * V k = 1) → UT R → (∀ k, M k * U k = V k * R k) → ‖chi L R‖ ^ 2 ≤ β) :
    HS w A J ≤ Module.finrank ℂ J * β := by
  have hS0 : (T w M).IsSymmetric := by
    intro x y
    have := T_inner w M x y
    simp only [hM] at this
    exact this
  have hS := hS0.restrict_invariant (hJ M)
  rw [HS_basis w A J (hS.eigenvectorBasis rfl)]
  refine (Finset.sum_le_card_nsmul univ _ β fun i _ => ?_).trans (by simp)
  set y := hS.eigenvectorBasis rfl i with hy
  have h1 : T w M (y : E N m) = ((hS.eigenvalues rfl i : ℝ) : ℂ) • (y : E N m) := by
    have := congrArg (Subtype.val) (hS.apply_eigenvectorBasis rfl i)
    simpa using this
  have hn : ‖(y : E N m)‖ = 1 := by
    have := (hS.eigenvectorBasis rfl).orthonormal.1 i
    rw [Submodule.norm_coe]; exact this
  have hy0 : (y : E N m) ≠ 0 := by intro h; rw [h] at hn; simp at hn
  obtain ⟨U, V, R, hU, hV, hR, e, hθ⟩ := eig_bound w L M hM y _ h1 (hne _ y.2 hy0)
  rw [T_gram w A M hM hAM, h1, norm_smul, hn, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hθ 2).trans (hβ U V R hU hV hR e)

lemma HS_split (w : Fin N → K) (A : K → Matrix (Fin d) (Fin m) ℂ) (S S' : Submodule ℂ (E N m))
    (h : S ≤ S') : HS w A S' = HS w A S + HS w A (Sᗮ ⊓ S') := by
  rw [HS, HS, HS, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  set x := row w A I
  have e : (Sᗮ ⊓ S').starProjection x = S'.starProjection x - S.starProjection x := by
    symm
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (𝕜 := ℂ) (K := Sᗮ ⊓ S') (Submodule.mem_inf.2 ⟨?_, ?_⟩) ?_
    · rw [Submodule.mem_orthogonal]
      intro u hu
      have h1 := Submodule.starProjection_inner_eq_zero (K := S) x u hu
      have h2 := Submodule.starProjection_inner_eq_zero (K := S') x u (h hu)
      have h3 : ⟪S'.starProjection x - S.starProjection x, u⟫_ℂ = 0 := by
        have : S'.starProjection x - S.starProjection x =
          (x - S.starProjection x) - (x - S'.starProjection x) := by abel
        rw [this, inner_sub_left, h1, h2, sub_zero]
      rw [← inner_conj_symm, h3, map_zero]
    · exact Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _)
        (h (Submodule.starProjection_apply_mem _ _))
    · intro u hu
      have h2 := Submodule.starProjection_inner_eq_zero (K := S') x u (Submodule.mem_inf.1 hu).2
      have h1 := (Submodule.mem_orthogonal _ _).1 (Submodule.mem_inf.1 hu).1 _
        (Submodule.starProjection_apply_mem S x)
      have : x - (S'.starProjection x - S.starProjection x) =
          (x - S'.starProjection x) + S.starProjection x := by abel
      rw [this, inner_add_left, h1, h2, add_zero]
  have e2 : S'.starProjection x = S.starProjection x + (Sᗮ ⊓ S').starProjection x := by rw [e]; abel
  have h3 : ⟪S.starProjection x, (Sᗮ ⊓ S').starProjection x⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).1 (Submodule.mem_inf.1 (Submodule.starProjection_apply_mem (Sᗮ ⊓ S') x)).1 _
      (Submodule.starProjection_apply_mem S x)
  rw [e2, @norm_add_sq ℂ, h3]; simp

/-- Sum of the subspaces with contents in `F`. -/
noncomputable def WF (w : Fin N → K) (F : Finset (K × Fin m → ℕ)) : Submodule ℂ (E N m) :=
  ⨆ L ∈ F, II w L

lemma WF_inv (w : Fin N → K) (F : Finset (K × Fin m → ℕ)) (g) {x} (hx : x ∈ WF w F) :
    T w g x ∈ WF w F := by
  have : WF w F ≤ (WF w F).comap (T w g) := by
    refine iSup₂_le fun L hL y hy => ?_
    exact (le_iSup₂_of_le (f := fun L (_ : L ∈ F) => II w L) L hL le_rfl) (II_inv w L g hy)
  exact this hx

lemma HS_WF (w : Fin N → K) (A : K → Matrix (Fin d) (Fin m) ℂ)
    (M : K → Matrix (Fin m) (Fin m) ℂ)
    (hM : ∀ k, (M k)ᴴ = M k) (hAM : ∀ k, M k * M k = (A k)ᴴ * A k) (F : Finset (K × Fin m → ℕ))
    (β : (K × Fin m → ℕ) → ℝ) (hβ0 : ∀ L, 0 ≤ β L)
    (hβ : ∀ L ∈ F, ∀ U V R : K → Matrix (Fin m) (Fin m) ℂ, (∀ k, (U k)ᴴ * U k = 1) →
      (∀ k, (V k)ᴴ * V k = 1) → UT R → (∀ k, M k * U k = V k * R k) → ‖chi L R‖ ^ 2 ≤ β L) :
    HS w A (WF w F) ≤ ∑ L ∈ F, Module.finrank ℂ (II w L) * β L := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [WF, HS]
  | insert L F hL ih =>
    have hle : WF w F ≤ WF w (insert L F) := by
      refine iSup₂_le fun L' hL' => ?_
      exact le_iSup₂_of_le (f := fun L' (_ : L' ∈ insert L F) => II w L') L' (Finset.mem_insert_of_mem hL') le_rfl
    have heq : WF w (insert L F) = II w L ⊔ WF w F := by
      rw [WF, Finset.iSup_insert]; rfl
    rw [HS_split w A _ _ hle, Finset.sum_insert hL, add_comm]
    refine add_le_add ?_ (ih fun L' hL' => hβ L' (Finset.mem_insert_of_mem hL'))
    refine (HS_step w L A M hM hAM _ ?_ ?_ (β L) (hβ L (Finset.mem_insert_self _ _))).trans ?_
    · intro g x hx
      obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hx
      exact Submodule.mem_inf.2 ⟨perp_inv w _ (fun g x hx => WF_inv w F g hx) g h1, WF_inv w _ g h2⟩
    · intro y hy hy0
      obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hy
      by_contra hcon
      push Not at hcon
      apply hy0
      rw [heq, Submodule.mem_sup] at h2
      obtain ⟨u, hu, v, hv, huv⟩ := h2
      have : ⟪y, y⟫_ℂ = 0 := by
        nth_rewrite 2 [← huv]
        rw [inner_add_right, hcon u hu, (Submodule.mem_orthogonal' _ _).1 h1 v hv, add_zero]
      exact inner_self_eq_zero.1 this
    · refine mul_le_mul_of_nonneg_right ?_ (hβ0 L)
      have h1 := Submodule.finrank_add_inf_finrank_orthogonal hle
      have h2 := Submodule.finrank_add_le_finrank_add_finrank (II w L) (WF w F)
      rw [← heq] at h2
      exact_mod_cast (by omega : Module.finrank ℂ ↥((WF w F)ᗮ ⊓ WF w (insert L F)) ≤ Module.finrank ℂ (II w L))

end LD
