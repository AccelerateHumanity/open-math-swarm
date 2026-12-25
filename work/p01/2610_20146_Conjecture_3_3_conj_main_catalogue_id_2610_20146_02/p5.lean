/-! ### Conjecture 3.2, injectivity of `ρ`, in the terms of the statement -/

section RhoInj

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (W : Subgroup (V ≃ₗ[ℂ] V)) [Fintype W] (α : W → Module.Dual ℂ V)

theorem fn_mem_RR (f : RatFun V) : fn f ∈ RR W := by
  rw [← coef_CC]; exact Subring.subset_closure (Or.inl (Or.inl ⟨_, rfl⟩))

theorem hv_mem_RR (v : VF V) : hv v ∈ RR W := Subring.subset_closure (Or.inl (Or.inr ⟨v, rfl⟩))

theorem gr_mem_RR (w : W) : gr (w : V ≃ₗ[ℂ] V) ∈ RR W := Subring.subset_closure (Or.inr ⟨w, rfl⟩)

theorem dunkl_mem_RR (v : VF V) : dunkl W α v ∈ RR W := by
  unfold dunkl
  refine sub_mem (hv_mem_RR W v) (mul_mem ?_ (sum_mem fun s _ => mul_mem (fn_mem_RR W _)
    (gr_mem_RR W s)))
  rw [← coef_CX]; exact Subring.subset_closure (Or.inl (Or.inl ⟨_, rfl⟩))

theorem standardDunkl_le (A : Subalgebra ℂ (RatFun V)) (x : Amb V) (hx : x ∈ standardDunkl W α A) :
    ∀ r ∈ RR W, r * x ∈ AddSubgroup.closure
      {x | ∃ r ∈ RR W, ∃ d, ((∃ v, d = dunkl W α v) ∨ d = hbar) ∧ x = r * d} := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g, -, ξ, v, -, rfl⟩ := hx
    intro r hr
    exact AddSubgroup.subset_closure ⟨r * fn g, mul_mem hr (fn_mem_RR W g), _, Or.inl ⟨v, rfl⟩,
      (mul_assoc _ _ _).symm⟩
  | zero => intro r _; rw [mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => intro r hr; rw [mul_add]; exact add_mem (ha r hr) (hb r hr)
  | neg a _ ha => intro r hr; rw [mul_neg]; exact neg_mem (ha r hr)

theorem smallCherednik_le (κ : W → ℂ) (A : Subalgebra ℂ (RatFun V)) (x : Amb V)
    (hx : x ∈ smallCherednik W α κ A) : x ∈ RR W := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((h | ⟨a, -, rfl⟩) | ⟨w, hw, rfl⟩) | h
    · rcases h with rfl | rfl
      · rw [← coef_CX]; exact Subring.subset_closure (Or.inl (Or.inl ⟨_, rfl⟩))
      · rw [← coef_X]; exact Subring.subset_closure (Or.inl (Or.inl ⟨_, rfl⟩))
    · exact fn_mem_RR W a
    · exact gr_mem_RR W ⟨w, hw⟩
    · have h2 := standardDunkl_le W α A x (AddSubgroup.mem_inf.mp h).2 1 (one_mem _)
      rw [one_mul] at h2
      refine AddSubgroup.closure_induction (p := fun x _ => x ∈ RR W) ?_ (zero_mem _)
        (fun a b _ _ ha hb => add_mem ha hb) (fun a _ ha => neg_mem ha) h2
      rintro _ ⟨r, hr, d, hd, rfl⟩
      refine mul_mem hr ?_
      rcases hd with ⟨v, rfl⟩ | rfl
      · exact dunkl_mem_RR W α v
      · rw [← coef_X]; exact Subring.subset_closure (Or.inl (Or.inl ⟨_, rfl⟩))
  | algebraMap r =>
    rw [← fn_algebraMap]; exact fn_mem_RR W _
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb => exact mul_mem ha hb

theorem leftIdeal_le (κ : W → ℂ) (A : Subalgebra ℂ (RatFun V)) (x : smallCherednik W α κ A)
    (hx : x ∈ leftIdeal W α κ A) : (x : Amb V) ∈ AddSubgroup.closure
      {x | ∃ r ∈ RR W, ∃ d, ((∃ v, d = dunkl W α v) ∨ d = hbar) ∧ x = r * d} := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with h | h
    · have := standardDunkl_le W α A x (AddSubgroup.mem_inf.mp h).2 1 (one_mem _)
      rwa [one_mul] at this
    · exact AddSubgroup.subset_closure ⟨1, one_mem _, hbar, Or.inr rfl, by rw [h, one_mul]⟩
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul r x _ hx =>
    change (r : Amb V) * x ∈ _
    have hr := smallCherednik_le W α κ A r r.2
    refine AddSubgroup.closure_induction (p := fun y _ => (r : Amb V) * y ∈ AddSubgroup.closure
      {x | ∃ r ∈ RR W, ∃ d, ((∃ v, d = dunkl W α v) ∨ d = hbar) ∧ x = r * d}) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨r', hr', d, hd, rfl⟩
      exact AddSubgroup.subset_closure ⟨r * r', mul_mem hr hr', d, hd, (mul_assoc _ _ _).symm⟩
    · rw [mul_zero]; exact zero_mem _
    · intro a b _ _ ha hb; rw [mul_add]; exact add_mem ha hb
    · intro a _ ha; rw [mul_neg]; exact neg_mem ha

theorem groupElt_sub (A : Subalgebra ℂ (RatFun V)) (b b' : W → A[X]) :
    groupElt W A b - groupElt W A b' = ∑ w : W, scal ((b w - b' w).map (algebraMap A (RatFun V))) *
      gr (w : V ≃ₗ[ℂ] V) := by
  unfold groupElt
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Polynomial.map_sub, map_sub, sub_mul]

/-- Injectivity of `ρ` (half of Conjecture 3.2), for every `W`-stable subalgebra `A`. -/
theorem rho_injective (hα : HypA W α) (κ : W → ℂ) (A : Subalgebra ℂ (RatFun V))
    (hi : ∀ b, groupElt W A b ∈ smallCherednik W α κ A) :
    Function.Injective (rho W α κ A hi) := by
  intro b b' h
  have h1 : (⟨groupElt W A b, hi b⟩ : smallCherednik W α κ A) - ⟨groupElt W A b', hi b'⟩ ∈
      leftIdeal W α κ A := (Submodule.Quotient.eq _).mp h
  have h2 := leftIdeal_le W α κ A _ h1
  change groupElt W A b - groupElt W A b' ∈ _ at h2
  rw [groupElt_sub] at h2
  have h3 := rho_inj W α hα _ h2
  funext w
  have h4 := congrFun h3 w
  rw [Pi.zero_apply] at h4
  have h5 : (b w - b' w).map (algebraMap A (RatFun V)) = (0 : A[X]).map (algebraMap A (RatFun V)) := by
    rw [h4, Polynomial.map_zero]
  exact sub_eq_zero.mp (Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective A (RatFun V)) h5)

theorem refl_fix (hα : HypA W α) (x : V) (hx : ∀ s ∈ refl W, α s x = 0) (w : V ≃ₗ[ℂ] V)
    (hw : w ∈ W) (hr : IsReflection w) : w x = x := by
  have hs : (⟨w, hw⟩ : W) ∈ refl W := (mem_refl W _).mpr hr
  obtain ⟨-, a, -, h1⟩ := form_of W α hα ⟨w, hw⟩ hs
  have e := h1 x
  rw [hx _ hs, zero_smul, add_zero] at e
  exact e

theorem closure_fix (S : Set (V ≃ₗ[ℂ] V)) (x : V) (h : ∀ w ∈ S, w x = x) :
    ∀ w ∈ Subgroup.closure S, w x = x := by
  intro w hw
  induction hw using Subgroup.closure_induction with
  | mem w hw => exact h w hw
  | one => rfl
  | mul a b _ _ ha hb => rw [LinearEquiv.mul_apply, hb, ha]
  | inv a _ ha =>
    have : a⁻¹ (a x) = x := by rw [← LinearEquiv.mul_apply, inv_mul_cancel]; rfl
    rw [ha] at this
    exact this

/-- For an essential reflection group the forms `α_s` determine a vector field. -/
theorem vf_eq_of_roots (hα : HypA W α)
    (hW : Subgroup.closure {s : V ≃ₗ[ℂ] V | s ∈ W ∧ IsReflection s} = W)
    (hess : ∀ x : V, (∀ w ∈ W, w x = x) → x = 0) (u v : VF V)
    (h : ∀ s ∈ refl W, u (lin (α s)) = v (lin (α s))) : u = v := by
  have hspan : Submodule.span ℂ {β | ∃ s ∈ refl W, β = α s} = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ0, hφ⟩ : ∃ φ : Module.Dual ℂ (Module.Dual ℂ V), φ ≠ 0 ∧
        ∀ β ∈ Submodule.span ℂ {β | ∃ s ∈ refl W, β = α s}, φ β = 0 := by
      obtain ⟨φ, hφ1, hφ2⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
      exact ⟨φ, hφ1, fun β hβ => hφ2 hβ⟩
    obtain ⟨x, hx⟩ := (Module.evalEquiv ℂ V).surjective φ
    have hx' : ∀ β : Module.Dual ℂ V, φ β = β x := fun β => by
      rw [← hx]; rfl
    have hfix : ∀ w ∈ W, w x = x := by
      intro w hw
      rw [← hW] at hw
      refine closure_fix {s : V ≃ₗ[ℂ] V | s ∈ W ∧ IsReflection s} x (fun w hw => refl_fix W α hα x (fun s hs => ?_) w hw.1 hw.2) w hw
      rw [← hx']
      exact hφ _ (Submodule.subset_span ⟨s, hs, rfl⟩)
    have := hess x hfix
    apply hφ0
    ext β
    rw [hx', this, map_zero]; rfl
  apply vf_ext_lin
  intro β
  have hβ : β ∈ Submodule.span ℂ {β | ∃ s ∈ refl W, β = α s} := by rw [hspan]; trivial
  induction hβ using Submodule.span_induction with
  | mem x hx => obtain ⟨s, hs, rfl⟩ := hx; exact h s hs
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]
  | smul r a _ ha => rw [map_smul, Derivation.map_smul, Derivation.map_smul, ha]

end RhoInj
