/-! ### Basic facts on `ℂ(V)` -/

section Basic

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem lin_eq (β : Module.Dual ℂ V) :
    lin β = algebraMap (Coord V) (RatFun V) (SymmetricAlgebra.ι ℂ _ β) := rfl

theorem funAct_algebraMap (w : V ≃ₗ[ℂ] V) (f : Coord V) :
    funAct w (algebraMap _ (RatFun V) f) = algebraMap _ _ (coordAct w f) := by
  unfold funAct
  erw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  rfl

theorem funAct_smul (w : V ≃ₗ[ℂ] V) (r : ℂ) (f : RatFun V) : funAct w (r • f) = r • funAct w f := by
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, ← Algebra.smul_def]

theorem funAct_lin (w : V ≃ₗ[ℂ] V) (β : Module.Dual ℂ V) :
    funAct w (lin β) = lin (dualAct w β) := by
  rw [lin_eq, funAct_algebraMap, coordAct_ι, lin_eq]

theorem ratFun_ind {P : RatFun V → Prop} (hc : ∀ r : ℂ, P (algebraMap ℂ _ r))
    (hl : ∀ β, P (lin β)) (hadd : ∀ a b, P a → P b → P (a + b))
    (hmul : ∀ a b, P a → P b → P (a * b)) (hinv : ∀ a, P a → P a⁻¹) (f : RatFun V) : P f := by
  have h1 : ∀ p : Coord V, P (algebraMap _ _ p) := by
    intro p
    induction p using SymmetricAlgebra.induction with
    | algebraMap r => rw [← IsScalarTower.algebraMap_apply]; exact hc r
    | ι β => exact hl β
    | mul a b ha hb => rw [map_mul]; exact hmul _ _ ha hb
    | add a b ha hb => rw [map_add]; exact hadd _ _ ha hb
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := Coord V) f
  rw [div_eq_mul_inv]
  exact hmul _ _ (h1 p) (hinv _ (h1 q))

theorem algHom_ext_lin {f g : RatFun V →ₐ[ℂ] RatFun V} (h : ∀ β, f (lin β) = g (lin β)) :
    f = g := by
  ext x
  induction x using ratFun_ind with
  | hc r => simp
  | hl β => exact h β
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hmul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | hinv a ha => rw [map_inv₀, map_inv₀, ha]

theorem vf_ext_lin {f g : VF V} (h : ∀ β, f (lin β) = g (lin β)) : f = g := by
  ext x
  induction x using ratFun_ind with
  | hc r => simp
  | hl β => exact h β
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hmul a b ha hb => rw [Derivation.leibniz, Derivation.leibniz, ha, hb]
  | hinv a ha => rw [Derivation.leibniz_inv, Derivation.leibniz_inv, ha]

theorem funAct_mul (w w' : V ≃ₗ[ℂ] V) (f : RatFun V) :
    funAct (w * w') f = funAct w (funAct w' f) := by
  have : funAct (w * w') = (funAct w).comp (funAct w') := by
    apply algHom_ext_lin
    intro β
    rw [AlgHom.comp_apply, funAct_lin, funAct_lin, funAct_lin]
    rfl
  rw [this]; rfl

theorem funAct_one (f : RatFun V) : funAct (1 : V ≃ₗ[ℂ] V) f = f := by
  have : funAct (1 : V ≃ₗ[ℂ] V) = AlgHom.id ℂ _ := by
    apply algHom_ext_lin
    intro β
    rw [funAct_lin]
    rfl
  rw [this]; rfl

theorem funAct_inv_cancel (w : V ≃ₗ[ℂ] V) (f : RatFun V) : funAct w⁻¹ (funAct w f) = f := by
  rw [← funAct_mul, inv_mul_cancel, funAct_one]

theorem funAct_cancel_inv (w : V ≃ₗ[ℂ] V) (f : RatFun V) : funAct w (funAct w⁻¹ f) = f := by
  rw [← funAct_mul, mul_inv_cancel, funAct_one]

theorem ι_injective : Function.Injective (SymmetricAlgebra.ι ℂ (Module.Dual ℂ V)) := by
  intro a b h
  ext x
  have := congrArg (SymmetricAlgebra.lift (Module.Dual.eval ℂ V x)) h
  simpa [SymmetricAlgebra.lift_ι_apply] using this

theorem lin_injective : Function.Injective (lin : Module.Dual ℂ V → RatFun V) := by
  intro a b h
  rw [lin_eq, lin_eq] at h
  exact ι_injective (IsFractionRing.injective (Coord V) (RatFun V) h)

theorem lin_ne_zero {β : Module.Dual ℂ V} (h : β ≠ 0) : lin β ≠ (0 : RatFun V) := by
  intro h'
  exact h (lin_injective (by rw [h', map_zero]))

/-- Rational vector fields with prescribed values on linear forms. -/
theorem exists_vf (φ : Module.Dual ℂ V →ₗ[ℂ] RatFun V) : ∃ v : VF V, ∀ β, v (lin β) = φ β := by
  let T := TrivSqZeroExt (RatFun V) (RatFun V)
  let g0 : Coord V →ₐ[ℂ] T := SymmetricAlgebra.lift
    (((TrivSqZeroExt.inlAlgHom ℂ (RatFun V) (RatFun V)).toLinearMap ∘ₗ lin) +
      ((TrivSqZeroExt.inrHom (RatFun V) (RatFun V)).restrictScalars ℂ ∘ₗ φ))
  have hfst : ∀ p, TrivSqZeroExt.fst (g0 p) = algebraMap _ (RatFun V) p := by
    intro p
    induction p using SymmetricAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]; rfl
    | ι β => simp [g0, SymmetricAlgebra.lift_ι_apply, lin_eq]
    | mul a b ha hb => rw [map_mul, map_mul, TrivSqZeroExt.fst_mul, ha, hb]
    | add a b ha hb => rw [map_add, map_add, TrivSqZeroExt.fst_add, ha, hb]
  have hu : ∀ y : nonZeroDivisors (Coord V), IsUnit (g0 y) := by
    intro y
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, hfst, isUnit_iff_ne_zero]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors y.2
  let g : RatFun V →ₐ[ℂ] T := IsLocalization.liftAlgHom (M := nonZeroDivisors (Coord V)) (f := g0) hu
  have hg : ∀ p, g (algebraMap _ _ p) = g0 p := fun p => IsLocalization.lift_eq _ _
  have hg1 : ∀ f, TrivSqZeroExt.fst (g f) = f := by
    intro f
    have : (TrivSqZeroExt.fstHom ℂ (RatFun V) (RatFun V)).comp g = AlgHom.id ℂ _ := by
      apply algHom_ext_lin
      intro β
      rw [AlgHom.comp_apply, lin_eq, hg]
      exact hfst _
    exact DFunLike.congr_fun this f
  refine ⟨Derivation.mk' ((TrivSqZeroExt.sndHom (RatFun V) (RatFun V)).restrictScalars ℂ ∘ₗ
    g.toLinearMap) ?_, ?_⟩
  · intro a b
    change TrivSqZeroExt.snd (g (a * b)) = a • TrivSqZeroExt.snd (g b) + b • TrivSqZeroExt.snd (g a)
    rw [map_mul, TrivSqZeroExt.snd_mul, hg1, hg1, op_smul_eq_smul]
  · intro β
    simp only [Derivation.coe_mk', LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [lin_eq, hg]
    simp [g0, SymmetricAlgebra.lift_ι_apply]

/-- The vector field `w v w⁻¹`. -/
def conj (w : V ≃ₗ[ℂ] V) (v : VF V) : VF V :=
  Derivation.mk' ((funAct w).toLinearMap ∘ₗ (v : RatFun V →ₗ[ℂ] RatFun V) ∘ₗ
    (funAct w⁻¹).toLinearMap) (by
      intro a b
      simp [Derivation.leibniz, funAct_cancel_inv])

theorem conj_apply (w : V ≃ₗ[ℂ] V) (v : VF V) (f : RatFun V) :
    conj w v f = funAct w (v (funAct w⁻¹ f)) := rfl

/-! ### Relations in the ambient algebra -/

theorem fn_mul (f g : RatFun V) : fn (f * g) = fn f * fn g := by simp [fn]
theorem fn_add (f g : RatFun V) : fn (f + g) = fn f + fn g := by simp [fn]
theorem fn_sub (f g : RatFun V) : fn (f - g) = fn f - fn g := by simp [fn]
theorem fn_one : fn (1 : RatFun V) = 1 := by simp [fn]
theorem fn_zero : fn (0 : RatFun V) = 0 := by simp [fn]

theorem opOf_mul_apply (S T : Op V) (f : RatFun V) :
    (show RatFun V →ₗ[ℂ] RatFun V from S * T) f =
      (show RatFun V →ₗ[ℂ] RatFun V from S) ((show RatFun V →ₗ[ℂ] RatFun V from T) f) := rfl

theorem op_ext {S T : Op V} (h : ∀ f, (show RatFun V →ₗ[ℂ] RatFun V from S) f =
    (show RatFun V →ₗ[ℂ] RatFun V from T) f) : S = T := LinearMap.ext h

theorem gr_mul (w w' : V ≃ₗ[ℂ] V) : gr (w * w') = gr w * gr w' := by
  unfold gr
  rw [← map_mul]
  exact congrArg emb (op_ext fun f => funAct_mul w w' f)

theorem gr_one : gr (1 : V ≃ₗ[ℂ] V) = 1 := by
  unfold gr
  rw [← map_one emb]
  exact congrArg emb (op_ext fun f => funAct_one f)

theorem gr_fn (w : V ≃ₗ[ℂ] V) (f : RatFun V) : gr w * fn f = fn (funAct w f) * gr w := by
  unfold gr fn
  rw [← map_mul, ← map_mul]
  exact congrArg emb (op_ext fun g => map_mul (funAct w) f g)

theorem cc_comm (x : Amb V) : cc * x = x * cc := by
  have h : ∀ y : (Op V)[X], (X : (Op V)[X]) * y = y * X := fun y => (commute_X y).eq
  have key : ∀ x : (Op V)[X][X], (C X : (Op V)[X][X]) * x = x * C X := by
    intro x
    refine Polynomial.ext fun n => ?_
    rw [coeff_C_mul, coeff_mul_C, h]
  exact key x

theorem hbar_comm (x : Amb V) : hbar * x = x * hbar := (commute_X (x : (Op V)[X][X])).eq

theorem hv_fn (v : VF V) (f : RatFun V) : hv v * fn f = fn f * hv v + hbar * fn (v f) := by
  unfold hv fn
  rw [mul_assoc, ← mul_assoc (emb (mulOp f)), ← hbar_comm, mul_assoc, ← map_mul, ← map_mul,
    ← mul_add, ← map_add]
  refine congrArg (fun z => hbar * emb z) (op_ext fun g => ?_)
  change v (f * g) = f * v g + v f * g
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g]

theorem gr_hv (w : V ≃ₗ[ℂ] V) (v : VF V) : gr w * hv v = hv (conj w v) * gr w := by
  unfold hv gr
  rw [← mul_assoc, ← hbar_comm, mul_assoc, mul_assoc, ← map_mul, ← map_mul]
  refine congrArg (fun z => hbar * emb z) (op_ext fun g => ?_)
  change funAct w (v g) = conj w v (funAct w g)
  rw [conj_apply, funAct_inv_cancel]

theorem hv_smul (f : RatFun V) (v : VF V) : hv (f • v) = fn f * hv v := by
  unfold hv fn
  rw [← mul_assoc, ← hbar_comm, mul_assoc, ← map_mul]
  rfl

theorem hv_add (u v : VF V) : hv (u + v) = hv u + hv v := by
  unfold hv
  rw [← mul_add, ← map_add]
  rfl

theorem hv_zero : hv (0 : VF V) = 0 := by
  have := hv_add (0 : VF V) 0
  simpa using this

end Basic
