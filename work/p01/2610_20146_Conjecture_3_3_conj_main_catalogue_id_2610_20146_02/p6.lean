/-! ### Conjecture 3.3 from Conjecture 3.2 and Proposition 3.1 -/

section Reduction

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (W : Subgroup (V ≃ₗ[ℂ] V)) [Fintype W] (α : W → Module.Dual ℂ V)

theorem scal_C (f : RatFun V) : scal (C f) = fn f := by
  change (C (mapRingHom mulOp (C f)) : (Op V)[X][X]) = C (C (mulOp f))
  rw [coe_mapRingHom, Polynomial.map_C]

theorem scal_X : scal (X : (RatFun V)[X]) = cc := by
  change (C (mapRingHom mulOp X) : (Op V)[X][X]) = C X
  rw [coe_mapRingHom, Polynomial.map_X]

theorem fn_mem_small (κ : W → ℂ) (A : Subalgebra ℂ (RatFun V)) (a : RatFun V) (ha : a ∈ A) :
    fn a ∈ smallCherednik W α κ A :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨a, ha, rfl⟩)))

theorem cc_mem_small (κ : W → ℂ) (A : Subalgebra ℂ (RatFun V)) : cc ∈ smallCherednik W α κ A :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl (Or.inl rfl))))

theorem gr_mem_small (κ : W → ℂ) (A : Subalgebra ℂ (RatFun V)) (w : W) :
    gr (w : V ≃ₗ[ℂ] V) ∈ smallCherednik W α κ A :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨w, w.2, rfl⟩))

theorem scal_mem_small (κ : W → ℂ) (A : Subalgebra ℂ (RatFun V)) (p : A[X]) :
    scal (p.map (algebraMap A (RatFun V))) ∈ smallCherednik W α κ A := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.map_C, scal_C]
    exact fn_mem_small W α κ A _ a.2
  | add p q hp hq => rw [Polynomial.map_add, map_add]; exact add_mem hp hq
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, Polynomial.map_mul, map_mul, Polynomial.map_X, scal_X]
    exact mul_mem h (cc_mem_small W α κ A)

theorem groupElt_mem (κ : W → ℂ) (A : Subalgebra ℂ (RatFun V)) (b : W → A[X]) :
    groupElt W A b ∈ smallCherednik W α κ A :=
  sum_mem fun w _ => mul_mem (scal_mem_small W α κ A _) (gr_mem_small W α κ A w)

/-- The Gaudin element of a vector field whose coefficients `ε(s) v(α_s)/α_s` lie in `A`. -/
noncomputable def gElt (A : Subalgebra ℂ (RatFun V)) (v : VF V)
    (hd : ∀ s ∈ refl W, dlogCoeff W α v s ∈ A) : W → A[X] := by
  classical
  exact fun w => if h : w ∈ refl W then X * C ⟨dlogCoeff W α v w, hd w h⟩ else 0

theorem groupElt_gElt (A : Subalgebra ℂ (RatFun V)) (v : VF V)
    (hd : ∀ s ∈ refl W, dlogCoeff W α v s ∈ A) :
    groupElt W A (gElt W α A v hd) = cc * ∑ s ∈ refl W, fn (dlogCoeff W α v s) * gr s := by
  classical
  unfold groupElt
  rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (refl W))]
  · refine Finset.sum_congr rfl fun w hw => ?_
    simp only [gElt, dif_pos hw, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, map_mul,
      scal_X, scal_C]
    rw [mul_assoc]; rfl
  · intro w _ hw
    simp only [gElt, dif_neg hw, Polynomial.map_zero, map_zero, zero_mul]

theorem dlogCoeff_inj (hα : HypA W α) (u v : VF V) (s : W) (hs : s ∈ refl W)
    (h : dlogCoeff W α u s = dlogCoeff W α v s) : u (lin (α s)) = v (lin (α s)) := by
  unfold dlogCoeff at h
  have hdet : LinearMap.det (s : V ≃ₗ[ℂ] V).toLinearMap ≠ 0 :=
    (LinearEquiv.isUnit_det' (s : V ≃ₗ[ℂ] V)).ne_zero
  have h1 := smul_right_injective (RatFun V) hdet h
  have h2 := lin_ne_zero (form_of W α hα s hs).1
  rwa [div_left_inj' h2] at h1

/-- Conjecture 3.3 follows from Conjecture 3.2 (surjectivity of `ρ`; injectivity is
`rho_injective`) and from the fact that for a logarithmic vector field `v` the operator `D_v` is a
good Dunkl operator and the coefficients `ε(s) v(α_s)/α_s` are regular on `U`. -/
theorem reduction (hα : HypA W α)
    (hW : Subgroup.closure {s : V ≃ₗ[ℂ] V | s ∈ W ∧ IsReflection s} = W)
    (hess : ∀ x : V, (∀ w ∈ W, w x = x) → x = 0) (κ : W → ℂ) (A : Subalgebra ℂ (RatFun V))
    (hG : ∀ v, IsLogVF W α A v → dunkl W α v ∈ goodDunkl W α κ A ∧
      ∀ s ∈ refl W, dlogCoeff W α v s ∈ A)
    (hS : ∀ hi, Function.Surjective (rho W α κ A hi)) :
    ∃ (hi : ∀ b, groupElt W A b ∈ smallCherednik W α κ A)
      (hψ : ∀ v, IsLogVF W α A v → hv v ∈ smallCherednik W α κ A)
      (hρ : Function.Bijective (rho W α κ A hi)),
      Function.Injective ((Equiv.ofBijective _ hρ).symm ∘ piPsi W α κ A hψ) ∧
      Set.range ((Equiv.ofBijective _ hρ).symm ∘ piPsi W α κ A hψ) = gaudin W α A := by
  have hi : ∀ b, groupElt W A b ∈ smallCherednik W α κ A := groupElt_mem W α κ A
  have hdm : ∀ v (hl : IsLogVF W α A v), dunkl W α v ∈ smallCherednik W α κ A := fun v hl =>
    Algebra.subset_adjoin (Or.inr (hG v hl).1)
  have hsplit : ∀ v (hl : IsLogVF W α A v), hv v = dunkl W α v + groupElt W A
      (gElt W α A v (hG v hl).2) := by
    intro v hl
    rw [groupElt_gElt]
    unfold dunkl
    abel
  have hψ : ∀ v, IsLogVF W α A v → hv v ∈ smallCherednik W α κ A := by
    intro v hl
    rw [hsplit v hl]
    exact add_mem (hdm v hl) (hi _)
  have hρ : Function.Bijective (rho W α κ A hi) := ⟨rho_injective W α hα κ A hi, hS hi⟩
  have key : ∀ v : {v : VF V // IsLogVF W α A v},
      (Equiv.ofBijective _ hρ).symm (piPsi W α κ A hψ v) = gElt W α A v.1 (hG v.1 v.2).2 := by
    intro v
    rw [Equiv.symm_apply_eq]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    have : (⟨hv v.1, hψ v.1 v.2⟩ : smallCherednik W α κ A) - ⟨groupElt W A (gElt W α A v.1
        (hG v.1 v.2).2), hi _⟩ = ⟨dunkl W α v.1, hdm v.1 v.2⟩ := by
      apply Subtype.ext
      change hv v.1 - _ = _
      rw [hsplit v.1 v.2, add_sub_cancel_right]
    rw [this]
    exact Submodule.subset_span (Or.inl (hG v.1 v.2).1)
  refine ⟨hi, hψ, hρ, ?_, ?_⟩
  · intro u v h
    simp only [Function.comp_apply, key] at h
    apply Subtype.ext
    apply vf_eq_of_roots W α hα hW hess
    intro s hs
    have h1 := congrFun h s
    classical
    simp only [gElt, dif_pos hs] at h1
    have h2 := congrArg (fun p : A[X] => p.coeff 1) h1
    simp only [Polynomial.coeff_X_mul, Polynomial.coeff_C_zero] at h2
    exact dlogCoeff_inj W α hα _ _ s hs (congrArg Subtype.val h2)
  · ext b
    constructor
    · rintro ⟨v, rfl⟩
      rw [Function.comp_apply, key]
      classical
      refine ⟨v.1, v.2, fun s hs => ⟨⟨_, (hG v.1 v.2).2 s hs⟩, rfl, ?_⟩, fun w hw => ?_⟩
      · simp only [gElt, dif_pos hs]
      · simp only [gElt, dif_neg hw]
    · rintro ⟨v, hv, h1, h2⟩
      refine ⟨⟨v, hv⟩, ?_⟩
      rw [Function.comp_apply, key]
      classical
      funext w
      by_cases hw : w ∈ refl W
      · obtain ⟨a, ha, hb⟩ := h1 w hw
        simp only [gElt, dif_pos hw, hb]
        congr 2
        exact Subtype.ext ha.symm
      · simp only [gElt, dif_neg hw, h2 w hw]

end Reduction
