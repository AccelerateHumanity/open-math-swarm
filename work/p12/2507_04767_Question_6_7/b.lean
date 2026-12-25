
/-! ### The support-type data `S`, `p` of a table and the linear homotopy -/

/-- `S` is the arc length as a function of the tangent angle, `p` the boundary point as a function
of the tangent angle. -/
structure Datum (S : ℝ → ℝ) (p : ℝ → ℂ) : Prop where
  Ss : ContDiff ℝ ∞ S
  ps : ContDiff ℝ ∞ p
  Sd : ∀ x, 0 < deriv S x
  Sp : ∀ x, S (x + 2 * Real.pi) = S x + 1
  pd : ∀ x, HasDerivAt p ((deriv S x : ℝ) * e x) x
  pp : ∀ x, p (x + 2 * Real.pi) = p x

/-- The curve with data `S`, `p`, starting at the point `c`. -/
noncomputable def table (S : ℝ → ℝ) (p : ℝ → ℂ) (c : ℂ) (q : ℝ) : ℂ :=
  p (Function.invFun S q) - p (Function.invFun S 0) + c

lemma surj_of_quasi {S : ℝ → ℝ} (hc : Continuous S) (hp : ∀ x, S (x + 2 * Real.pi) = S x + 1) :
    Function.Surjective S := by
  have hn : ∀ n : ℕ, S (n * (2 * Real.pi)) = S 0 + n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have := hp (k * (2 * Real.pi))
      rw [ih] at this
      push_cast
      rw [add_mul, one_mul, this]; ring
  have hn' : ∀ n : ℕ, S (-(n * (2 * Real.pi))) = S 0 - n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have := hp (-((k + 1 : ℕ) * (2 * Real.pi)))
      have h2 : -(((k + 1 : ℕ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi = -(k * (2 * Real.pi)) := by
        push_cast; ring
      rw [h2, ih] at this
      push_cast at this ⊢
      linarith
  intro q
  obtain ⟨n, hn1⟩ := exists_nat_ge |q - S 0|
  have h := abs_le.1 hn1
  have hle : -((n:ℝ) * (2 * Real.pi)) ≤ n * (2 * Real.pi) := by
    have : 0 ≤ (n:ℝ) * (2 * Real.pi) := by positivity
    linarith
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hle hc.continuousOn
    (show q ∈ Icc _ _ by rw [hn, hn']; constructor <;> linarith)
  exact ⟨x, hx⟩

lemma joint_inverse {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hd : ∀ s x, 0 < deriv (fun y => F (s, y)) x)
    (hp : ∀ s x, F (s, x + 2 * Real.pi) = F (s, x) + 1) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => Function.invFun (fun y => F (z.1, y)) z.2) := by
  have hFc := hF.continuous
  have hsm : ∀ s, StrictMono fun y => F (s, y) := fun s => strictMono_of_deriv_pos (hd s)
  have hsu : ∀ s, Function.Surjective fun y => F (s, y) := fun s =>
    surj_of_quasi (hFc.comp (by fun_prop : Continuous fun y : ℝ => (s, y))) (hp s)
  set θ : ℝ × ℝ → ℝ := fun z => Function.invFun (fun y => F (z.1, y)) z.2 with hθ
  have r1 : ∀ z : ℝ × ℝ, F (z.1, θ z) = z.2 := fun z =>
    Function.rightInverse_invFun (hsu z.1) z.2
  have r2 : ∀ z : ℝ × ℝ, θ (z.1, F z) = z.2 := fun z =>
    Function.leftInverse_invFun (hsm z.1).injective z.2
  have hθc : Continuous θ := by
    rw [OrderTopology.continuous_iff]
    intro a
    have c1 : Continuous fun z : ℝ × ℝ => F (z.1, a) :=
      hFc.comp (by fun_prop : Continuous fun z : ℝ × ℝ => (z.1, a))
    constructor
    · have : θ ⁻¹' Ioi a = {z | F (z.1, a) < z.2} := by
        ext z
        simp only [mem_preimage, mem_Ioi, mem_setOf_eq]
        conv_rhs => rw [← r1 z]
        exact (hsm z.1).lt_iff_lt.symm
      rw [this]; exact isOpen_lt c1 continuous_snd
    · have : θ ⁻¹' Iio a = {z | z.2 < F (z.1, a)} := by
        ext z
        simp only [mem_preimage, mem_Iio, mem_setOf_eq]
        conv_rhs => rw [← r1 z]
        exact (hsm z.1).lt_iff_lt.symm
      rw [this]; exact isOpen_lt continuous_snd c1
  let H : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun z => (z.1, F z)
      invFun := fun z => (z.1, θ z)
      left_inv := fun z => Prod.ext rfl (r2 z)
      right_inv := fun z => Prod.ext rfl (r1 z)
      continuous_toFun := continuous_fst.prodMk hFc
      continuous_invFun := continuous_fst.prodMk hθc }
  have hFd : ∀ z, HasFDerivAt F (fderiv ℝ F z) z := fun z =>
    (hF.differentiable (by simp) z).hasFDerivAt
  have hL : ∀ z : ℝ × ℝ, 0 < fderiv ℝ F z (0, 1) := by
    intro z
    have h1 : HasDerivAt (fun y : ℝ => (z.1, y)) ((0 : ℝ), (1 : ℝ)) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    have h2 := (hFd z).comp_hasDerivAt z.2 h1
    have h3 := hd z.1 z.2
    have h4 : deriv (fun y => F (z.1, y)) z.2 = fderiv ℝ F z (0, 1) := h2.deriv
    rwa [h4] at h3
  have hsplit : ∀ (z : ℝ × ℝ) (w : ℝ × ℝ),
      fderiv ℝ F z w = fderiv ℝ F z (w.1, 0) + w.2 * fderiv ℝ F z (0, 1) := by
    intro z w
    have : w = (w.1, 0) + w.2 • ((0:ℝ), (1:ℝ)) := by ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, smul_eq_mul]
  let L : ℝ × ℝ → (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := fun z =>
    ContinuousLinearEquiv.equivOfInverse
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ F z))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((fderiv ℝ F z (0, 1))⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ -
          (fderiv ℝ F z).comp ((ContinuousLinearMap.inl ℝ ℝ ℝ).comp
            (ContinuousLinearMap.fst ℝ ℝ ℝ)))))
      (by
        intro w
        have h0 := (hL z).ne'
        refine Prod.ext (by simp) ?_
        have := hsplit z w
        simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inl_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          smul_eq_mul]
        rw [this]; field_simp; ring)
      (by
        intro w
        have h0 := (hL z).ne'
        refine Prod.ext (by simp) ?_
        simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inl_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          smul_eq_mul]
        rw [hsplit]; field_simp; ring)
  have hH : ContDiff ℝ ∞ H.symm := by
    apply H.contDiff_symm (f₀' := L)
    · intro z
      exact hasFDerivAt_fst.prodMk (hFd z)
    · exact contDiff_fst.prodMk hF
  exact contDiff_snd.comp hH

lemma Datum.bij {S p} (h : Datum S p) : Function.Bijective S :=
  ⟨(strictMono_of_deriv_pos h.Sd).injective, surj_of_quasi h.Ss.continuous h.Sp⟩

lemma Datum.right {S p} (h : Datum S p) (q : ℝ) : S (Function.invFun S q) = q :=
  Function.rightInverse_invFun h.bij.2 q

lemma Datum.inv_add {S p} (h : Datum S p) (q : ℝ) :
    Function.invFun S (q + 1) = Function.invFun S q + 2 * Real.pi := by
  apply h.bij.1
  rw [h.right, h.Sp, h.right]

lemma Datum.inv_smooth {S p} (h : Datum S p) : ContDiff ℝ ∞ (Function.invFun S) := by
  have := joint_inverse (F := fun z => S z.2) (h.Ss.comp contDiff_snd) (fun _ => h.Sd)
    (fun _ => h.Sp)
  exact this.comp (contDiff_prodMk_right (0:ℝ))

lemma Datum.inv_deriv {S p} (h : Datum S p) (q : ℝ) :
    HasDerivAt (Function.invFun S) (deriv S (Function.invFun S q))⁻¹ q := by
  apply HasDerivAt.of_local_left_inverse h.inv_smooth.continuous.continuousAt
    ((h.Ss.differentiable (by simp)) _).hasDerivAt (h.Sd _).ne'
  exact Eventually.of_forall h.right

lemma Datum.table_deriv {S p} (h : Datum S p) (c : ℂ) (q : ℝ) :
    HasDerivAt (table S p c) (e (Function.invFun S q)) q := by
  have h1 := (h.pd (Function.invFun S q)).scomp q (h.inv_deriv q)
  have h2 := (h1.sub_const (p (Function.invFun S 0))).add_const c
  have h0 : ((deriv S (Function.invFun S q) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (h.Sd _).ne'
  have h3 : (deriv S (Function.invFun S q))⁻¹ •
      (((deriv S (Function.invFun S q) : ℝ) : ℂ) * e (Function.invFun S q))
      = e (Function.invFun S q) := by
    rw [Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  rw [h3] at h2
  exact h2

lemma Datum.isTable {S p} (h : Datum S p) (c : ℂ) : IsBilliardTable (table S p c) := by
  apply table_of_angle (θ := Function.invFun S) _ h.inv_smooth _ h.inv_add _ (h.table_deriv c)
  · exact ((h.ps.comp h.inv_smooth).sub contDiff_const).add contDiff_const
  · intro q; rw [(h.inv_deriv q).deriv]; exact inv_pos.2 (h.Sd _)
  · intro q; simp only [table, h.inv_add, h.pp]

lemma Datum.combo {S₀ S₁ p₀ p₁} (h₀ : Datum S₀ p₀) (h₁ : Datum S₁ p₁) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : Datum (fun x => (1 - t) * S₀ x + t * S₁ x)
      (fun x => ((1 - t : ℝ) : ℂ) * p₀ x + (t : ℂ) * p₁ x) := by
  have hD : ∀ x, HasDerivAt (fun x => (1 - t) * S₀ x + t * S₁ x)
      ((1 - t) * deriv S₀ x + t * deriv S₁ x) x := fun x =>
    (((h₀.Ss.differentiable (by simp) x).hasDerivAt).const_mul _).add
      (((h₁.Ss.differentiable (by simp) x).hasDerivAt).const_mul _)
  refine ⟨(contDiff_const.mul h₀.Ss).add (contDiff_const.mul h₁.Ss),
    (contDiff_const.mul h₀.ps).add (contDiff_const.mul h₁.ps), ?_, ?_, ?_, ?_⟩
  · intro x
    rw [(hD x).deriv]
    rcases ht0.eq_or_lt with rfl | h
    · simpa using h₀.Sd x
    · have a := mul_pos h (h₁.Sd x)
      have b := mul_nonneg (sub_nonneg.2 ht1) (h₀.Sd x).le
      linarith
  · intro x; simp only [h₀.Sp, h₁.Sp]; ring
  · intro x
    have := ((h₀.pd x).const_mul (((1 - t : ℝ) : ℂ))).add ((h₁.pd x).const_mul (t : ℂ))
    rw [(hD x).deriv]
    convert this using 1
    push_cast; ring
  · intro x; simp only [h₀.pp, h₁.pp]

set_option maxHeartbeats 1000000 in
lemma dB_le {S₀ S₁ p₀ p₁} (h₀ : Datum S₀ p₀) (h₁ : Datum S₁ p₁) (c : ℂ) (M : ℝ)
    (hM : ∀ x y, x ≤ y → y ≤ x + 2 * Real.pi →
      ‖((p₁ y - p₀ y) - ((S₁ y - S₀ y : ℝ) : ℂ) * e y)
        - ((p₁ x - p₀ x) - ((S₁ x - S₀ x : ℝ) : ℂ) * e x)‖ ≤ M) :
    dB (table S₀ p₀ c) (table S₁ p₁ c) ≤ ENNReal.ofReal M := by
  set χ : ℝ → ℝ := Real.smoothTransition with hχ
  have χs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff
  have χ0 : ∀ s, 0 ≤ χ s := Real.smoothTransition.nonneg
  have χ1 : ∀ s, χ s ≤ 1 := Real.smoothTransition.le_one
  have χm : Monotone χ := Real.smoothTransition.monotone
  have χd : ∀ s, HasDerivAt χ (deriv χ s) s := fun s => (χs.differentiable (by simp) s).hasDerivAt
  have χd0 : ∀ s, 0 ≤ deriv χ s := fun s => χm.deriv_nonneg
  set SS : ℝ → ℝ → ℝ := fun s x => (1 - χ s) * S₀ x + χ s * S₁ x with hSS
  set PP : ℝ → ℝ → ℂ := fun s x => ((1 - χ s : ℝ) : ℂ) * p₀ x + (χ s : ℂ) * p₁ x with hPP
  have hdat : ∀ s, Datum (SS s) (PP s) := fun s => h₀.combo h₁ (χ0 s) (χ1 s)
  set θ : ℝ → ℝ → ℝ := fun s q => Function.invFun (SS s) q with hθ
  have hSSs : ContDiff ℝ ∞ (fun z : ℝ × ℝ => SS z.1 z.2) :=
    ((contDiff_const.sub (χs.comp contDiff_fst)).mul (h₀.Ss.comp contDiff_snd)).add
      ((χs.comp contDiff_fst).mul (h₁.Ss.comp contDiff_snd))
  have hPPs : ContDiff ℝ ∞ (fun z : ℝ × ℝ => PP z.1 z.2) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (χs.comp contDiff_fst))).mul
      (h₀.ps.comp contDiff_snd)).add
      ((Complex.ofRealCLM.contDiff.comp (χs.comp contDiff_fst)).mul (h₁.ps.comp contDiff_snd))
  have hθs : ContDiff ℝ ∞ (fun z : ℝ × ℝ => θ z.1 z.2) :=
    joint_inverse hSSs (fun s => (hdat s).Sd) (fun s => (hdat s).Sp)
  have hcs : ContDiff ℝ ∞ (fun z : ℝ × ℝ => PP z.1 (θ z.1 z.2)) :=
    hPPs.comp (contDiff_fst.prodMk hθs)
  set Γ : ℝ → ℝ → ℂ := fun s => table (SS s) (PP s) c with hΓ
  have hΓs : ContDiff ℝ ∞ (Function.uncurry Γ) := by
    have h2 : ContDiff ℝ ∞ (fun z : ℝ × ℝ => PP z.1 (θ z.1 0)) :=
      hcs.comp (contDiff_fst.prodMk contDiff_const)
    exact (hcs.sub h2).add contDiff_const
  have hhom : IsTableHomotopy Γ (table S₀ p₀ c) (table S₁ p₁ c) := by
    refine ⟨hΓs.contDiffOn, fun s _ => (hdat s).isTable c, ?_, ?_⟩
    · simp only [hΓ, hSS, hPP, hχ, Real.smoothTransition.zero]; simp
    · simp only [hΓ, hSS, hPP, hχ, Real.smoothTransition.one]; simp
  set W : ℝ → ℂ := fun x => (p₁ x - p₀ x) - ((S₁ x - S₀ x : ℝ) : ℂ) * e x with hW
  have hWp : ∀ x, W (x + 2 * Real.pi) = W x := by
    intro x; simp only [hW, h₀.pp, h₁.pp, h₀.Sp, h₁.Sp, e_two_pi]; push_cast; ring
  have key : ∀ s q, HasDerivAt (fun t => PP t (θ t q)) ((deriv χ s : ℂ) * W (θ s q)) s := by
    intro s q
    have hω : HasDerivAt (fun t => θ t q) (deriv (fun t => θ t q) s) s :=
      ((hθs.comp (contDiff_prodMk_left q)).differentiable (by simp) s).hasDerivAt
    set ω' := deriv (fun t => θ t q) s
    have a0 := ((h₀.Ss.differentiable (by simp) (θ s q)).hasDerivAt).comp s hω
    have a1 := ((h₁.Ss.differentiable (by simp) (θ s q)).hasDerivAt).comp s hω
    have a2 := (((χd s).const_sub 1).mul a0).add ((χd s).mul a1)
    have a3 : HasDerivAt (fun _ : ℝ => q) _ s :=
      a2.congr_of_eventuallyEq (Eventually.of_forall fun t => ((hdat t).right q).symm)
    have a4 := a3.unique (hasDerivAt_const s q)
    have b0 := (h₀.pd (θ s q)).scomp s hω
    have b1 := (h₁.pd (θ s q)).scomp s hω
    have b2 := ((((χd s).const_sub 1).ofReal_comp).mul b0).add (((χd s).ofReal_comp).mul b1)
    have a5 := congrArg (fun r : ℝ => (r : ℂ)) a4
    simp only [Function.comp] at a5
    push_cast at a5
    refine b2.congr_deriv ?_
    simp only [Function.comp, Complex.real_smul, hW]
    push_cast
    linear_combination (e (θ s q)) * a5
  have hder : ∀ s q, HasDerivAt (fun t => Γ t q)
      ((deriv χ s : ℂ) * (W (θ s q) - W (θ s 0))) s := by
    intro s q
    refine (((key s q).sub (key s 0)).add_const c).congr_deriv ?_
    ring
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0 le_rfl (by positivity))
  have hbound : ∀ s q, ‖W (θ s q) - W (θ s 0)‖ ≤ M := by
    intro s q
    have hper : Function.Periodic (fun q => W (θ s q)) 1 := by
      intro q; simp only [hθ, (hdat s).inv_add, hWp]
    obtain ⟨r, hr, hr'⟩ := hper.exists_mem_Ico one_pos q 0
    simp only at hr'
    rw [hr']
    have hmono : Monotone (θ s) := by
      intro a b hab
      by_contra hcon
      have := strictMono_of_deriv_pos (hdat s).Sd (not_le.1 hcon)
      rw [(hdat s).right, (hdat s).right] at this
      linarith
    apply hM _ _ (hmono hr.1)
    have h1 := (hdat s).inv_add 0
    rw [zero_add] at h1
    calc θ s r ≤ θ s 1 := hmono (by linarith [hr.2])
      _ = _ := h1
  refine (iInf₂_le Γ hhom).trans ?_
  have hint : ∫⁻ s in Icc (0:ℝ) 1, ENNReal.ofReal (deriv χ s * M) = ENNReal.ofReal M := by
    have hc : Continuous fun s => deriv χ s * M :=
      (χs.continuous_deriv (by simp)).mul continuous_const
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_mul_const,
        intervalIntegral.integral_deriv_eq_sub (fun x _ => (χd x).differentiableAt)
          ((χs.continuous_deriv (by simp)).intervalIntegrable _ _)]
      simp [hχ, Real.smoothTransition.one, Real.smoothTransition.zero]
    · exact hc.continuousOn.integrableOn_Icc
    · exact Eventually.of_forall fun s => mul_nonneg (χd0 s) hM0
  rw [← hint]
  apply setLIntegral_mono' measurableSet_Icc
  intro s hs
  apply iSup_le
  intro q
  rw [(hder s q).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos s hs), ← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (χd0 s)]
  exact mul_le_mul_of_nonneg_left (hbound s q) (χd0 s)
