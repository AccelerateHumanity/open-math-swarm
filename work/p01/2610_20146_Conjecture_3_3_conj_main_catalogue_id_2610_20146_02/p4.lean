/-! ### The standard module and injectivity of `ρ` -/

section Std

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (W : Subgroup (V ≃ₗ[ℂ] V)) [Fintype W] (α : W → Module.Dual ℂ V)

theorem dualAct_mul (w w' : V ≃ₗ[ℂ] V) (β : Module.Dual ℂ V) :
    dualAct (w * w') β = dualAct w (dualAct w' β) := rfl

theorem dualAct_inv_cancel (w : V ≃ₗ[ℂ] V) (β : Module.Dual ℂ V) :
    dualAct w⁻¹ (dualAct w β) = β := by
  rw [← dualAct_mul, inv_mul_cancel]; rfl

/-- `α_{w s w⁻¹}` is proportional to `w α_s`. -/
theorem alpha_conj (hα : HypA W α) (w s : W) (hs : s ∈ refl W) :
    ∃ d : ℂ, d ≠ 0 ∧ α (w * s * w⁻¹) = d • dualAct (w : V ≃ₗ[ℂ] V) (α s) := by
  have hs' := refl_conj W (w := w) hs
  obtain ⟨n1, a, ha, h1⟩ := form_of W α hα s hs
  obtain ⟨n2, b, hb, h2⟩ := form_of W α hα _ hs'
  have key : ∀ x, α (w * s * w⁻¹) x • b =
      dualAct (w : V ≃ₗ[ℂ] V) (α s) x • (w : V ≃ₗ[ℂ] V) a := by
    intro x
    have h3 := h2 x
    have h4 : ((w * s * w⁻¹ : W) : V ≃ₗ[ℂ] V) x = x +
        dualAct (w : V ≃ₗ[ℂ] V) (α s) x • (w : V ≃ₗ[ℂ] V) a := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, LinearEquiv.mul_apply, h1, map_add, map_smul]
      congr 1
      rw [← LinearEquiv.mul_apply, mul_inv_cancel]; rfl
    rw [h4] at h3
    exact (add_left_cancel h3).symm
  have hwa : (w : V ≃ₗ[ℂ] V) a ≠ 0 := fun h => ha ((LinearEquiv.map_eq_zero_iff _).mp h)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ V, φ b ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hb ((Module.forall_dual_apply_eq_zero_iff ℂ _).mp hcon)
  have e : α (w * s * w⁻¹) = (φ ((w : V ≃ₗ[ℂ] V) a) / φ b) • dualAct (w : V ≃ₗ[ℂ] V) (α s) := by
    ext x
    have := congrArg φ (key x)
    simp only [map_smul, smul_eq_mul] at this
    simp only [LinearMap.smul_apply, smul_eq_mul]
    field_simp
    linear_combination this
  refine ⟨_, ?_, e⟩
  intro h
  rw [h, zero_smul] at e
  exact n2 e

theorem dlogCoeff_conj (hα : HypA W α) (w s : W) (hs : s ∈ refl W) (v : VF V) :
    dlogCoeff W α (conj (w : V ≃ₗ[ℂ] V) v) (w * s * w⁻¹) =
      funAct (w : V ≃ₗ[ℂ] V) (dlogCoeff W α v s) := by
  obtain ⟨d, hd, e⟩ := alpha_conj W α hα w s hs
  unfold dlogCoeff
  have hdet : LinearMap.det ((w * s * w⁻¹ : W) : V ≃ₗ[ℂ] V).toLinearMap =
      LinearMap.det (s : V ≃ₗ[ℂ] V).toLinearMap := by
    have : ((w * s * w⁻¹ : W) : V ≃ₗ[ℂ] V).toLinearMap = (w : V ≃ₗ[ℂ] V).toLinearMap ∘ₗ
        (s : V ≃ₗ[ℂ] V).toLinearMap ∘ₗ (w : V ≃ₗ[ℂ] V).symm.toLinearMap := rfl
    rw [this, LinearMap.det_conj]
  have hd' : algebraMap ℂ (RatFun V) d ≠ 0 := by simpa using hd
  rw [hdet, e, map_smul, conj_apply, funAct_smul, funAct_lin, dualAct_inv_cancel,
    Derivation.map_smul, funAct_smul, funAct_smul, map_div₀, funAct_lin,
    Algebra.smul_def d (lin _), Algebra.smul_def d (funAct _ _), mul_div_mul_left _ _ hd']

/-- `M = ℂ(V)[c] W`, the module `D^0 ⋊ W / (Dunkl operators)`. -/
abbrev Mod : Type := MonoidAlgebra (RatFun V)[X] W

/-- Left multiplication. -/
def Lm : Mod W →+* AddMonoid.End (Mod W) := Module.toAddMonoidEnd (Mod W) (Mod W)

theorem Lm_apply (a x : Mod W) : Lm W a x = a * x := rfl

/-- The coefficientwise action of `w` on `M`. -/
def coefAct (w : V ≃ₗ[ℂ] V) : Mod W →+* Mod W :=
  MonoidAlgebra.mapRingHom W (mapRingHom (funAct w : RatFun V →+* RatFun V))

theorem coefAct_single (w : V ≃ₗ[ℂ] V) (u : W) (r : (RatFun V)[X]) :
    coefAct W w (MonoidAlgebra.single u r) =
      MonoidAlgebra.single u (r.map (funAct w : RatFun V →+* RatFun V)) := by
  unfold coefAct
  simp

theorem mod_ind {P : Mod W → Prop} (h1 : ∀ u r, P (MonoidAlgebra.single u r))
    (h2 : ∀ a b, P a → P b → P (a + b)) (x : Mod W) : P x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simpa using h1 1 0
  | add a b ha hb => exact h2 a b ha hb
  | single u r => exact h1 u r

theorem coefAct_mul (w w' : V ≃ₗ[ℂ] V) (x : Mod W) :
    coefAct W (w * w') x = coefAct W w (coefAct W w' x) := by
  induction x using mod_ind with
  | h1 u r =>
    rw [coefAct_single, coefAct_single, coefAct_single, Polynomial.map_map]
    congr 2
    exact RingHom.ext fun f => funAct_mul w w' f
  | h2 a b ha hb => rw [map_add, map_add, map_add, ha, hb]

theorem coefAct_one (x : Mod W) : coefAct W (1 : V ≃ₗ[ℂ] V) x = x := by
  induction x using mod_ind with
  | h1 u r =>
    rw [coefAct_single]
    congr 1
    have : (funAct (1 : V ≃ₗ[ℂ] V) : RatFun V →+* RatFun V) = RingHom.id _ :=
      RingHom.ext fun f => funAct_one f
    rw [this, Polynomial.map_id]
  | h2 a b ha hb => rw [map_add, ha, hb]

/-- The action of `w` on `M`. -/
def sig (w : W) : AddMonoid.End (Mod W) :=
  (AddMonoidHom.mulLeft (MonoidAlgebra.single w 1 : Mod W)).comp
    (coefAct W (w : V ≃ₗ[ℂ] V)).toAddMonoidHom

theorem sig_apply (w : W) (x : Mod W) :
    sig W w x = MonoidAlgebra.single w 1 * coefAct W (w : V ≃ₗ[ℂ] V) x := rfl

theorem sig_mul (w w' : W) : sig W (w * w') = sig W w * sig W w' := by
  refine AddMonoidHom.ext fun x => ?_
  change sig W (w * w') x = sig W w (sig W w' x)
  rw [sig_apply, sig_apply, sig_apply, map_mul, coefAct_single, ← mul_assoc,
    MonoidAlgebra.single_mul_single, Subgroup.coe_mul, coefAct_mul]
  simp

theorem sig_one : sig W 1 = 1 := by
  refine AddMonoidHom.ext fun x => ?_
  change sig W 1 x = x
  rw [sig_apply, Subgroup.coe_one, coefAct_one, ← MonoidAlgebra.one_def, one_mul]

theorem sig_Lm (w : W) (a : Mod W) : sig W w * Lm W a =
    Lm W (MonoidAlgebra.single w 1 * coefAct W (w : V ≃ₗ[ℂ] V) a * MonoidAlgebra.single w⁻¹ 1) *
      sig W w := by
  refine AddMonoidHom.ext fun x => ?_
  change sig W w (a * x) = _ * sig W w x
  rw [sig_apply, sig_apply, map_mul, mul_assoc, mul_assoc, ← mul_assoc (MonoidAlgebra.single w⁻¹ 1),
    MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one, ← MonoidAlgebra.one_def, one_mul]

/-- Multiplication by scalars. -/
def Sc : (RatFun V)[X] →+* AddMonoid.End (Mod W) := (Lm W).comp MonoidAlgebra.singleOneRingHom

theorem Sc_eq (r : (RatFun V)[X]) : Sc W r = Lm W (MonoidAlgebra.single 1 r) := rfl

theorem Sc_comm (r : (RatFun V)[X]) (a : Mod W) : Lm W a * Sc W r = Sc W r * Lm W a := by
  rw [Sc_eq, ← map_mul, ← map_mul]
  congr 1
  induction a using mod_ind with
  | h1 u s =>
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one, one_mul, mul_comm]
  | h2 a b ha hb => rw [add_mul, mul_add, ha, hb]

theorem sig_Sc (w : W) (r : (RatFun V)[X]) : sig W w * Sc W r =
    Sc W (r.map (funAct (w : V ≃ₗ[ℂ] V) : RatFun V →+* RatFun V)) * sig W w := by
  rw [Sc_eq, sig_Lm, Sc_eq, coefAct_single]
  congr 2
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
  simp

/-- The Gaudin Hamiltonian `c ∑_s ε(s) (v(α_s)/α_s) s`. -/
def Ham (v : VF V) : Mod W :=
  ∑ s ∈ refl W, MonoidAlgebra.single s (X * C (dlogCoeff W α v s))

theorem dlogCoeff_add (u v : VF V) (s : W) :
    dlogCoeff W α (u + v) s = dlogCoeff W α u s + dlogCoeff W α v s := by
  unfold dlogCoeff
  rw [Derivation.add_apply, add_div, smul_add]

theorem dlogCoeff_smul (f : RatFun V) (v : VF V) (s : W) :
    dlogCoeff W α (f • v) s = f * dlogCoeff W α v s := by
  unfold dlogCoeff
  rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc, mul_smul_comm]

theorem Ham_add (u v : VF V) : Ham W α (u + v) = Ham W α u + Ham W α v := by
  unfold Ham
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dlogCoeff_add, map_add, mul_add, MonoidAlgebra.single_add]

theorem Ham_smul (f : RatFun V) (v : VF V) :
    Ham W α (f • v) = MonoidAlgebra.single 1 (C f) * Ham W α v := by
  unfold Ham
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dlogCoeff_smul, MonoidAlgebra.single_mul_single, one_mul, map_mul]
  congr 1
  ring

theorem Ham_conj (hα : HypA W α) (w : W) (v : VF V) :
    MonoidAlgebra.single w 1 * coefAct W (w : V ≃ₗ[ℂ] V) (Ham W α v) * MonoidAlgebra.single w⁻¹ 1 =
      Ham W α (conj (w : V ≃ₗ[ℂ] V) v) := by
  unfold Ham
  rw [map_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_nbij' (fun s => w * s * w⁻¹) (fun s => w⁻¹ * s * w)
  · intro s hs; exact refl_conj W hs
  · intro s hs; simpa using refl_conj W (w := w⁻¹) hs
  · intro s _; group
  · intro s _; group
  · intro s hs
    rw [coefAct_single, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      dlogCoeff_conj W α hα w s hs]
    simp

theorem exists_dir (i : Idx V) : ∃ ξ : V, ∀ β : Module.Dual ℂ V, β ξ = bas.repr β i := by
  obtain ⟨ξ, hξ⟩ := (Module.evalEquiv ℂ V).surjective ((bas (V := V)).coord i)
  refine ⟨ξ, fun β => ?_⟩
  have := DFunLike.congr_fun hξ β
  simpa using this

open Classical in
theorem Ham_comm (hα : HypA W α) (i j : Idx V) :
    Ham W α (par i) * Ham W α (par j) = Ham W α (par j) * Ham W α (par i) := by
  obtain ⟨ξ, hξ⟩ := exists_dir i
  obtain ⟨η, hη⟩ := exists_dir j
  have di : ∀ s, dlogCoeff W α (par i) s =
      LinearMap.det (s : V ≃ₗ[ℂ] V).toLinearMap • om ξ (α s) := fun s => by
    unfold dlogCoeff om; rw [par_lin, hξ]
  have dj : ∀ s, dlogCoeff W α (par j) s =
      LinearMap.det (s : V ≃ₗ[ℂ] V).toLinearMap • om η (α s) := fun s => by
    unfold dlogCoeff om; rw [par_lin, hη]
  rw [← sub_eq_zero]
  unfold Ham
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.sum_product',
    ← Finset.sum_sub_distrib]
  have e : ∀ p ∈ refl W ×ˢ refl W,
      MonoidAlgebra.single p.1 (X * C (dlogCoeff W α (par i) p.1)) *
          MonoidAlgebra.single p.2 (X * C (dlogCoeff W α (par j) p.2)) -
        MonoidAlgebra.single p.1 (X * C (dlogCoeff W α (par j) p.1)) *
          MonoidAlgebra.single p.2 (X * C (dlogCoeff W α (par i) p.2)) =
      MonoidAlgebra.single (p.1 * p.2) (X * X *
        C (LinearMap.det ((p.1 * p.2 : W) : V ≃ₗ[ℂ] V).toLinearMap •
          wedge ξ η (α p.1) (α p.2))) := by
    intro p _
    have hdet : LinearMap.det ((p.1 * p.2 : W) : V ≃ₗ[ℂ] V).toLinearMap =
        LinearMap.det (p.1 : V ≃ₗ[ℂ] V).toLinearMap * LinearMap.det (p.2 : V ≃ₗ[ℂ] V).toLinearMap :=
      LinearMap.det_comp _ _
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      ← MonoidAlgebra.single_sub, di, dj, di, dj, hdet]
    congr 1
    unfold wedge
    simp only [Algebra.smul_def, map_mul, map_sub]
    ring
  rw [Finset.sum_congr rfl e, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
    (g := fun p : W × W => p.1 * p.2) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_eq_zero fun w _ => ?_
  have e2 : ∀ p ∈ (refl W ×ˢ refl W).filter (fun p => p.1 * p.2 = w),
      MonoidAlgebra.single (p.1 * p.2) (X * X *
        C (LinearMap.det ((p.1 * p.2 : W) : V ≃ₗ[ℂ] V).toLinearMap •
          wedge ξ η (α p.1) (α p.2))) =
      MonoidAlgebra.single w (X * X * C (LinearMap.det (w : V ≃ₗ[ℂ] V).toLinearMap • (1 : RatFun V))) *
        MonoidAlgebra.single 1 (C (wedge ξ η (α p.1) (α p.2))) := by
    intro p hp
    rw [(Finset.mem_filter.mp hp).2, MonoidAlgebra.single_mul_single, mul_one, mul_assoc (X * X),
      ← map_mul, smul_mul_assoc, one_mul]
  rw [Finset.sum_congr rfl e2, ← Finset.mul_sum]
  have e3 : ∑ p ∈ (refl W ×ˢ refl W).filter (fun p => p.1 * p.2 = w),
      (MonoidAlgebra.single (1 : W) (C (wedge ξ η (α p.1) (α p.2))) : Mod W) =
      MonoidAlgebra.singleOneRingHom (C (∑ p ∈ (refl W ×ˢ refl W).filter (fun p => p.1 * p.2 = w),
        wedge ξ η (α p.1) (α p.2))) := by
    rw [map_sum, map_sum]; rfl
  rw [e3, wedge_sum W α ξ η hα w, map_zero, map_zero, mul_zero]

/-- The algebra in which operators and their action on `M` (at `ℏ = 0`) are recorded together. -/
def Big : Type := Amb V × AddMonoid.End (Mod W)

instance : Ring (Big W) := inferInstanceAs (Ring (Amb V × AddMonoid.End (Mod W)))

/-- First component. -/
def pr1 : Big W →+* Amb V := RingHom.fst (Amb V) (AddMonoid.End (Mod W))

/-- Second component. -/
def pr2 : Big W →+* AddMonoid.End (Mod W) := RingHom.snd (Amb V) (AddMonoid.End (Mod W))

theorem big_ext {x y : Big W} (h1 : pr1 W x = pr1 W y) (h2 : pr2 W x = pr2 W y) : x = y :=
  Prod.ext h1 h2

/-- Coefficients. -/
def kap : Coef V →+* Big W :=
  (coef.prod ((Sc W).comp (Polynomial.constantCoeff)) : Coef V →+* Amb V × AddMonoid.End (Mod W))

/-- `ℏ v`. -/
def yy (v : VF V) : Big W := (hv v, Lm W (Ham W α v))

/-- Group elements. -/
def gg (w : W) : Big W := (gr (w : V ≃ₗ[ℂ] V), sig W w)

theorem gg_mul (w w' : W) : gg W (w * w') = gg W w * gg W w' :=
  big_ext W (gr_mul _ _) (sig_mul W w w')

theorem gg_one : gg W 1 = 1 := big_ext W gr_one (sig_one W)

theorem coef_ind {P : Coef V → Prop} (h0 : ∀ f, P (C (C f))) (h1 : P (C X)) (h2 : P X)
    (ha : ∀ r s, P r → P s → P (r + s)) (hm : ∀ r s, P r → P s → P (r * s)) (r : Coef V) : P r := by
  induction r using Polynomial.induction_on with
  | C a =>
    induction a using Polynomial.induction_on with
    | C f => exact h0 f
    | add p q hp hq => rw [map_add]; exact ha _ _ hp hq
    | monomial n f h =>
      rw [pow_succ, ← mul_assoc, map_mul]; exact hm _ _ h h1
  | add p q hp hq => exact ha _ _ hp hq
  | monomial n f h => rw [pow_succ, ← mul_assoc]; exact hm _ _ h h2

theorem yy_kap (v : VF V) (r : Coef V) :
    ∃ r', yy W α v * kap W r = kap W r * yy W α v + kap W r' := by
  have key : ∃ r', hv v * coef r = coef r * hv v + coef (X * r') := by
    induction r using coef_ind with
    | h0 f => exact ⟨C (C (v f)), by rw [map_mul, coef_CC, coef_CC, coef_X, hv_fn]⟩
    | h1 => exact ⟨0, by rw [mul_zero, map_zero, add_zero, coef_CX, cc_comm]⟩
    | h2 => exact ⟨0, by rw [mul_zero, map_zero, add_zero, coef_X, hbar_comm]⟩
    | ha r s hr hs =>
      obtain ⟨r', hr⟩ := hr
      obtain ⟨s', hs⟩ := hs
      exact ⟨r' + s', by rw [map_add, mul_add, hr, hs, mul_add, map_add]; noncomm_ring⟩
    | hm r s hr hs =>
      obtain ⟨r', hr⟩ := hr
      obtain ⟨s', hs⟩ := hs
      refine ⟨r' * s + r * s', ?_⟩
      have e : coef (X * (r' * s + r * s')) = coef (X * r') * coef s + coef r * coef (X * s') := by
        rw [← map_mul, ← map_mul, ← map_add]; congr 1; ring
      rw [e, map_mul, ← mul_assoc, hr, add_mul, mul_assoc, hs, mul_add]
      noncomm_ring
  obtain ⟨r', h⟩ := key
  refine ⟨X * r', big_ext W h ?_⟩
  change Lm W (Ham W α v) * Sc W (constantCoeff r) =
    Sc W (constantCoeff r) * Lm W (Ham W α v) + Sc W (constantCoeff (X * r'))
  rw [map_mul, constantCoeff_apply X, coeff_X_zero, zero_mul, map_zero, add_zero, Sc_comm]

theorem gg_kap (w : W) (r : Coef V) : ∃ r', gg W w * kap W r = kap W r' * gg W w := by
  induction r using coef_ind with
  | h0 f =>
    refine ⟨C (C (funAct (w : V ≃ₗ[ℂ] V) f)), big_ext W ?_ ?_⟩
    · change gr _ * coef (C (C f)) = coef (C (C _)) * gr _
      rw [coef_CC, coef_CC, gr_fn]
    · change sig W w * Sc W (constantCoeff (C (C f))) = Sc W (constantCoeff (C (C _))) * sig W w
      rw [constantCoeff_apply, constantCoeff_apply, coeff_C_zero, coeff_C_zero, sig_Sc,
        Polynomial.map_C]
      rfl
  | h1 =>
    refine ⟨C X, big_ext W ?_ ?_⟩
    · change gr _ * coef (C X) = coef (C X) * gr _
      rw [coef_CX, cc_comm]
    · change sig W w * Sc W (constantCoeff (C X)) = Sc W (constantCoeff (C X)) * sig W w
      rw [constantCoeff_apply, coeff_C_zero, sig_Sc, Polynomial.map_X]
  | h2 =>
    refine ⟨X, big_ext W ?_ ?_⟩
    · change gr _ * coef X = coef X * gr _
      rw [coef_X, hbar_comm]
    · change sig W w * Sc W (constantCoeff X) = Sc W (constantCoeff X) * sig W w
      rw [constantCoeff_apply, coeff_X_zero, map_zero, mul_zero, zero_mul]
  | ha r s hr hs =>
    obtain ⟨r', hr⟩ := hr
    obtain ⟨s', hs⟩ := hs
    exact ⟨r' + s', by rw [map_add, mul_add, hr, hs, map_add, add_mul]⟩
  | hm r s hr hs =>
    obtain ⟨r', hr⟩ := hr
    obtain ⟨s', hs⟩ := hs
    exact ⟨r' * s', by rw [map_mul, ← mul_assoc, hr, mul_assoc, hs, map_mul, mul_assoc]⟩

theorem gg_yy (hα : HypA W α) (w : W) (v : VF V) :
    gg W w * yy W α v = yy W α (conj (w : V ≃ₗ[ℂ] V) v) * gg W w := by
  refine big_ext W (gr_hv _ _) ?_
  change sig W w * Lm W (Ham W α v) = Lm W (Ham W α (conj _ v)) * sig W w
  rw [sig_Lm, Ham_conj W α hα]

theorem yy_add (u v : VF V) : yy W α (u + v) = yy W α u + yy W α v := by
  refine big_ext W (hv_add _ _) ?_
  change Lm W _ = Lm W _ + Lm W _
  rw [Ham_add, map_add]

theorem yy_smul (f : RatFun V) (v : VF V) : yy W α (f • v) = kap W (C (C f)) * yy W α v := by
  refine big_ext W ?_ ?_
  · change hv _ = coef _ * hv _
    rw [coef_CC, hv_smul]
  · change Lm W _ = Sc W (constantCoeff (C (C f))) * Lm W _
    rw [Ham_smul, map_mul, constantCoeff_apply, coeff_C_zero]; rfl

theorem yy_comm (hα : HypA W α) (i j : Idx V) :
    yy W α (par i) * yy W α (par j) = yy W α (par j) * yy W α (par i) := by
  refine big_ext W (hv_par_comm i j) ?_
  change Lm W _ * Lm W _ = Lm W _ * Lm W _
  rw [← map_mul, ← map_mul, Ham_comm W α hα]

variable (hα : HypA W α)

/-- Normal forms. -/
def nf : MvPolynomial (Idx V) (Coef V) →+ Big W :=
  gam (kap W) (fun i => yy W α (par i)) (yy_comm W α hα)

theorem nf_C_mul (r : Coef V) (q : MvPolynomial (Idx V) (Coef V)) :
    nf W α hα (MvPolynomial.C r * q) = kap W r * nf W α hα q :=
  gam_C_mul (kap W) (fun i => yy W α (par i)) (yy_comm W α hα) r q

/-- All sums `∑_w (∑_m r_m y^m) w`. -/
def NF : AddSubgroup (Big W) where
  carrier := {x | ∃ q : W → MvPolynomial (Idx V) (Coef V), x = ∑ w, nf W α hα (q w) * gg W w}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨p + q, by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]⟩
  neg_mem' := by
    rintro _ ⟨p, rfl⟩
    exact ⟨-p, by simp only [Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]⟩

theorem mem_NF (x : Big W) : x ∈ NF W α hα ↔
    ∃ q : W → MvPolynomial (Idx V) (Coef V), x = ∑ w, nf W α hα (q w) * gg W w := Iff.rfl

theorem NF_single (q : MvPolynomial (Idx V) (Coef V)) (w : W) :
    nf W α hα q * gg W w ∈ NF W α hα := by
  classical
  refine ⟨Pi.single w q, ?_⟩
  rw [Finset.sum_eq_single w]
  · rw [Pi.single_eq_same]
  · intro u _ hu
    rw [Pi.single_eq_of_ne hu, map_zero, zero_mul]
  · simp

/-- If a relation holds in the ambient algebra, it holds on `M`. -/
theorem NF_eq_zero (x : Big W) (hx : x ∈ NF W α hα) (h : pr1 W x = 0) : x = 0 := by
  obtain ⟨q, rfl⟩ := hx
  have h1 : ∀ p, pr1 W (nf W α hα p) = al p := fun p =>
    gam_map (kap W) (fun i => yy W α (par i)) (yy_comm W α hα) (pr1 W) hv_par_comm p
  have h2 : ∑ w ∈ (Finset.univ : Finset W), al (q w) * gr (w : V ≃ₗ[ℂ] V) = 0 := by
    rw [← h, map_sum]
    exact Finset.sum_congr rfl fun w _ => by rw [map_mul, h1]; rfl
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [free W Finset.univ q h2 w (Finset.mem_univ _), map_zero, zero_mul]

theorem NF_kap (r : Coef V) (x : Big W) (hx : x ∈ NF W α hα) : kap W r * x ∈ NF W α hα := by
  obtain ⟨q, rfl⟩ := hx
  refine ⟨fun w => MvPolynomial.C r * q w, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← mul_assoc]
  congr 1
  exact (gam_C_mul _ _ _ _ _).symm

theorem nf_par (i : Idx V) (q : MvPolynomial (Idx V) (Coef V)) :
    ∃ q', yy W α (par i) * nf W α hα q = nf W α hα q' :=
  y_mul_gam (kap W) (fun i => yy W α (par i)) (yy_comm W α hα) (fun i r => yy_kap W α (par i) r) i q

theorem nf_yy (v : VF V) (q : MvPolynomial (Idx V) (Coef V)) :
    ∃ q', yy W α v * nf W α hα q = nf W α hα q' := by
  have hs : ∀ s : Finset (Idx V), ∃ q',
      yy W α (∑ i ∈ s, v (lin (bas i)) • par i) * nf W α hα q = nf W α hα q' := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, ?_⟩
      have h0 : yy W α (0 : VF V) = 0 := by
        have := yy_add W α (0 : VF V) 0
        rw [add_zero] at this
        exact left_eq_add.mp this
      rw [Finset.sum_empty, h0, zero_mul, map_zero]
    | insert a s ha ih =>
      obtain ⟨q1, h1⟩ := ih
      obtain ⟨q2, h2⟩ := nf_par W α hα a q
      refine ⟨MvPolynomial.C (C (C (v (lin (bas a))))) * q2 + q1, ?_⟩
      rw [Finset.sum_insert ha, yy_add, add_mul, h1, yy_smul, mul_assoc, h2, map_add,
        nf_C_mul]
  obtain ⟨q', h⟩ := hs Finset.univ
  rw [← vf_eq_sum v] at h
  exact ⟨q', h⟩

theorem NF_yy (v : VF V) (x : Big W) (hx : x ∈ NF W α hα) : yy W α v * x ∈ NF W α hα := by
  obtain ⟨q, rfl⟩ := hx
  choose q' h using fun w => nf_yy W α hα v (q w)
  refine ⟨q', ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by rw [← mul_assoc, h]

theorem gg_nf (w : W) (q : MvPolynomial (Idx V) (Coef V)) :
    ∃ q', gg W w * nf W α hα q = nf W α hα q' * gg W w := by
  have hC : ∀ r, nf W α hα (MvPolynomial.C r) = kap W r := fun r => gam_C _ _ _ _
  have hX : ∀ p i, nf W α hα (p * MvPolynomial.X i) = nf W α hα p * yy W α (par i) :=
    fun p i => gam_mul_X _ _ _ _ _
  -- products of normal forms without group elements
  have hmul : ∀ p v, ∃ p', nf W α hα p * yy W α v = nf W α hα p' := by
    intro p v
    induction p using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨q', h⟩ := nf_yy W α hα v (MvPolynomial.C 1)
      rw [hC, map_one, mul_one] at h
      refine ⟨MvPolynomial.C a * q', ?_⟩
      rw [hC, h]
      exact (gam_C_mul _ _ _ _ _).symm
    | add p q hp hq =>
      obtain ⟨p', hp⟩ := hp
      obtain ⟨q', hq⟩ := hq
      exact ⟨p' + q', by rw [map_add, add_mul, hp, hq, map_add]⟩
    | mul_X p i _ =>
      have gen : ∀ a b, ∃ d, nf W α hα a * nf W α hα b = nf W α hα d := by
        intro a b
        induction a using MvPolynomial.induction_on generalizing b with
        | C a => exact ⟨MvPolynomial.C a * b, by rw [hC]; exact (gam_C_mul (kap W) _ _ a b).symm⟩
        | add p q hp hq =>
          obtain ⟨p', hp⟩ := hp b
          obtain ⟨q', hq⟩ := hq b
          exact ⟨p' + q', by rw [map_add, add_mul, hp, hq, map_add]⟩
        | mul_X p i hp =>
          obtain ⟨b', hb⟩ := nf_par W α hα i b
          obtain ⟨d, hd⟩ := hp b'
          exact ⟨d, by rw [hX, mul_assoc, hb, hd]⟩
      obtain ⟨q', h⟩ := nf_yy W α hα v (MvPolynomial.C 1)
      rw [hC, map_one, mul_one] at h
      rw [h]
      exact gen _ _
  induction q using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨r', h⟩ := gg_kap W w a
    exact ⟨MvPolynomial.C r', by rw [hC, hC, h]⟩
  | add p q hp hq =>
    obtain ⟨p', hp⟩ := hp
    obtain ⟨q', hq⟩ := hq
    exact ⟨p' + q', by rw [map_add, mul_add, hp, hq, map_add, add_mul]⟩
  | mul_X p i hp =>
    obtain ⟨p', hp⟩ := hp
    obtain ⟨d, hd⟩ := hmul p' (conj (w : V ≃ₗ[ℂ] V) (par i))
    exact ⟨d, by rw [hX, ← mul_assoc, hp, mul_assoc, gg_yy W α hα, ← mul_assoc, hd]⟩

theorem NF_gg (w : W) (x : Big W) (hx : x ∈ NF W α hα) : gg W w * x ∈ NF W α hα := by
  obtain ⟨q, rfl⟩ := hx
  rw [Finset.mul_sum]
  refine AddSubgroup.sum_mem (NF W α hα) fun u _ => ?_
  obtain ⟨q', h⟩ := gg_nf W α hα w (q u)
  rw [← mul_assoc, h, mul_assoc, ← gg_mul]
  exact NF_single W α hα _ _

/-- The subring generated by functions, vector fields and group elements. -/
def GG : Subring (Big W) :=
  Subring.closure (Set.range (kap W) ∪ Set.range (yy W α) ∪ Set.range (gg W))

theorem GG_le_NF (x : Big W) (hx : x ∈ GG W α) : x ∈ NF W α hα := by
  have key : ∀ x ∈ GG W α, ∀ t ∈ NF W α hα, x * t ∈ NF W α hα := by
    intro x hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with (⟨r, rfl⟩ | ⟨v, rfl⟩) | ⟨w, rfl⟩
      · exact NF_kap W α hα r
      · exact NF_yy W α hα v
      · exact NF_gg W α hα w
    | zero => intro t _; rw [zero_mul]; exact zero_mem _
    | one => intro t ht; rwa [one_mul]
    | add a b _ _ ha hb => intro t ht; rw [add_mul]; exact add_mem (ha t ht) (hb t ht)
    | neg a _ ha => 
      intro t ht
      rw [neg_mul]; exact neg_mem (ha t ht)
    | mul a b _ _ ha hb => intro t ht; rw [mul_assoc]; exact ha _ (hb t ht)
  have h1 : (1 : Big W) ∈ NF W α hα := by
    have := NF_single W α hα (MvPolynomial.C 1) 1
    rw [gg_one, mul_one] at this
    have h2 : nf W α hα (MvPolynomial.C 1) = 1 := (gam_C _ _ _ _).trans (map_one _)
    rwa [h2] at this
  simpa using key x hx 1 h1

/-- The subring of the ambient algebra generated by functions, vector fields, group elements. -/
def RR : Subring (Amb V) :=
  Subring.closure (Set.range coef ∪ Set.range hv ∪ Set.range fun w : W => gr (w : V ≃ₗ[ℂ] V))

theorem RR_lift (x : Amb V) (hx : x ∈ RR W) : ∃ y ∈ GG W α, pr1 W y = x := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with (⟨r, rfl⟩ | ⟨v, rfl⟩) | ⟨w, rfl⟩
    · exact ⟨kap W r, Subring.subset_closure (Or.inl (Or.inl ⟨r, rfl⟩)), rfl⟩
    · exact ⟨yy W α v, Subring.subset_closure (Or.inl (Or.inr ⟨v, rfl⟩)), rfl⟩
    · exact ⟨gg W w, Subring.subset_closure (Or.inr ⟨w, rfl⟩), rfl⟩
  | zero => exact ⟨0, zero_mem _, rfl⟩
  | one => exact ⟨1, one_mem _, rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨a', h1, rfl⟩ := ha
    obtain ⟨b', h2, rfl⟩ := hb
    exact ⟨a' + b', add_mem h1 h2, rfl⟩
  | neg a _ ha =>
    obtain ⟨a', h1, rfl⟩ := ha
    exact ⟨-a', neg_mem h1, rfl⟩
  | mul a b _ _ ha hb =>
    obtain ⟨a', h1, rfl⟩ := ha
    obtain ⟨b', h2, rfl⟩ := hb
    exact ⟨a' * b', mul_mem h1 h2, rfl⟩

theorem kap_mem (r : Coef V) : kap W r ∈ GG W α := Subring.subset_closure (Or.inl (Or.inl ⟨r, rfl⟩))
theorem yy_mem (v : VF V) : yy W α v ∈ GG W α := Subring.subset_closure (Or.inl (Or.inr ⟨v, rfl⟩))
theorem gg_mem (w : W) : gg W w ∈ GG W α := Subring.subset_closure (Or.inr ⟨w, rfl⟩)

theorem gg_snd_one (w : W) : pr2 W (gg W w) 1 = MonoidAlgebra.single w 1 := by
  change sig W w 1 = _
  rw [sig_apply, map_one, mul_one]

theorem dunkl_lift (v : VF V) : ∃ y ∈ GG W α, pr1 W y = dunkl W α v ∧ pr2 W y 1 = 0 := by
  refine ⟨yy W α v - kap W (C X) * ∑ s ∈ refl W, kap W (C (C (dlogCoeff W α v s))) * gg W s,
    sub_mem (yy_mem W α v) (mul_mem (kap_mem W α _) (sum_mem fun s _ =>
      mul_mem (kap_mem W α _) (gg_mem W α s))), ?_, ?_⟩
  · unfold dunkl
    rw [map_sub, map_mul, map_sum]
    change hv v - coef (C X) * ∑ s ∈ refl W, coef (C (C _)) * gr (s : V ≃ₗ[ℂ] V) = _
    rw [coef_CX]
    simp only [coef_CC]
  · rw [Finset.mul_sum, map_sub, map_sum]
    change Ham W α v * 1 - (∑ s ∈ refl W, pr2 W (kap W (C X) * (kap W (C (C (dlogCoeff W α v s))) *
      gg W s)) : AddMonoid.End (Mod W)) 1 = 0
    rw [mul_one, sub_eq_zero]
    have : ∀ T : Finset W, (∑ s ∈ T, pr2 W (kap W (C X) * (kap W (C (C (dlogCoeff W α v s))) *
      gg W s)) : AddMonoid.End (Mod W)) 1 =
        ∑ s ∈ T, MonoidAlgebra.single s (X * C (dlogCoeff W α v s)) := by
      classical
      intro T
      induction T using Finset.induction_on with
      | empty => rfl
      | insert a T ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        change pr2 W (kap W (C X) * (kap W (C (C (dlogCoeff W α v a))) * gg W a)) 1 + _ = _
        congr 1
        change (MonoidAlgebra.single 1 (constantCoeff (C X)) : Mod W) *
          (MonoidAlgebra.single 1 (constantCoeff (C (C (dlogCoeff W α v a)))) * pr2 W (gg W a) 1) = _
        rw [gg_snd_one, constantCoeff_apply, constantCoeff_apply, coeff_C_zero, coeff_C_zero,
          MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
        simp
    rw [this]; rfl

/-- **Injectivity of `ρ`**: a combination of group elements in the left ideal generated by the Dunkl
operators and `ℏ` vanishes. -/
theorem rho_inj (hα : HypA W α) (b : W → (RatFun V)[X])
    (h : ∑ w : W, scal (b w) * gr (w : V ≃ₗ[ℂ] V) ∈
      AddSubgroup.closure {x | ∃ r ∈ RR W, ∃ d, ((∃ v, d = dunkl W α v) ∨ d = hbar) ∧ x = r * d}) :
    b = 0 := by
  have lift : ∀ x ∈ AddSubgroup.closure {x | ∃ r ∈ RR W, ∃ d,
      ((∃ v, d = dunkl W α v) ∨ d = hbar) ∧ x = r * d}, ∃ y ∈ GG W α, pr1 W y = x ∧ pr2 W y 1 = 0 := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨r, hr, d, hd, rfl⟩ := hx
      obtain ⟨r', hr', rfl⟩ := RR_lift W α r hr
      obtain ⟨d', hd', rfl, h0⟩ : ∃ y ∈ GG W α, pr1 W y = d ∧ pr2 W y 1 = 0 := by
        rcases hd with ⟨v, rfl⟩ | rfl
        · exact dunkl_lift W α v
        · refine ⟨kap W X, kap_mem W α X, coef_X, ?_⟩
          change (MonoidAlgebra.single 1 (constantCoeff X) : Mod W) * 1 = 0
          rw [constantCoeff_apply, coeff_X_zero, MonoidAlgebra.single_zero, zero_mul]
      refine ⟨r' * d', mul_mem hr' hd', rfl, ?_⟩
      change pr2 W r' (pr2 W d' 1) = 0
      rw [h0, map_zero]
    | zero => exact ⟨0, zero_mem _, rfl, rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨a', h1, rfl, h2⟩ := ha
      obtain ⟨b', h3, rfl, h4⟩ := hb
      refine ⟨a' + b', add_mem h1 h3, rfl, ?_⟩
      change pr2 W a' 1 + pr2 W b' 1 = 0
      rw [h2, h4, add_zero]
    | neg a _ ha =>
      obtain ⟨a', h1, rfl, h2⟩ := ha
      refine ⟨-a', neg_mem h1, rfl, ?_⟩
      change -(pr2 W a' 1) = 0
      rw [h2, neg_zero]
  obtain ⟨y, hy, hy1, hy2⟩ := lift _ h
  let z : Big W := ∑ w : W, kap W (C (b w)) * gg W w
  have hz : z ∈ GG W α := sum_mem fun w _ => mul_mem (kap_mem W α _) (gg_mem W α w)
  have hz1 : pr1 W z = ∑ w : W, scal (b w) * gr (w : V ≃ₗ[ℂ] V) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    change coef (C (b w)) * _ = _
    rw [coef_C]; rfl
  have hz2 : pr2 W z 1 = ∑ w : W, MonoidAlgebra.single w (b w) := by
    have : ∀ T : Finset W, pr2 W (∑ w ∈ T, (kap W (C (b w)) * gg W w)) 1 =
        ∑ w ∈ T, MonoidAlgebra.single w (b w) := by
      classical
      intro T
      induction T using Finset.induction_on with
      | empty => rfl
      | insert a T ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, map_add]
        change (MonoidAlgebra.single 1 (constantCoeff (C (b a))) : Mod W) * pr2 W (gg W a) 1 + _ = _
        congr 1
        rw [gg_snd_one, constantCoeff_apply, coeff_C_zero, MonoidAlgebra.single_mul_single]
        simp
    exact this Finset.univ
  have h0 := NF_eq_zero W α hα (z - y) (GG_le_NF W α hα _ (sub_mem hz hy))
    (by rw [map_sub, hz1, hy1, sub_self])
  have h1 : pr2 W z 1 = 0 := by
    have : z.2 1 - pr2 W y 1 = 0 := congrArg (fun t : Big W => t.2 1) h0
    rwa [hy2, sub_zero] at this
  rw [hz2] at h1
  funext w
  have h2 := congrArg (fun x : Mod W => x.coeff w) h1
  classical
  simpa [MonoidAlgebra.coeff_sum, Finsupp.single_apply] using h2

end Std
