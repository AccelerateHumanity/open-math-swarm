/-! ### Commutativity of the Gaudin Hamiltonians -/

section Commute

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem unipotent_trivial (y : V ≃ₗ[ℂ] V) (hy : IsOfFinOrder y) (φ : Module.Dual ℂ V) (a : V)
    (h : ∀ x, y x = x + φ x • a) (h0 : φ a = 0) (ha : a ≠ 0) : φ = 0 := by
  have hn : ∀ n : ℕ, ∀ x, (y ^ n) x = x + ((n : ℂ) * φ x) • a := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ, LinearEquiv.mul_apply, ih, h, map_add, map_smul, h0]
      push_cast
      simp only [smul_eq_mul, mul_zero, add_zero]
      module
  obtain ⟨n, hpos, h1⟩ := isOfFinOrder_iff_pow_eq_one.mp hy
  ext x
  have := hn n x
  rw [h1] at this
  have h2 : ((n : ℂ) * φ x) • a = 0 := by simpa using this
  rcases smul_eq_zero.mp h2 with h3 | h3
  · rcases mul_eq_zero.mp h3 with h4 | h4
    · exact absurd (Nat.cast_eq_zero.mp h4) hpos.ne'
    · simpa using h4
  · exact absurd h3 ha

theorem refl_form (s : V ≃ₗ[ℂ] V) (hs : IsReflection s) (β : Module.Dual ℂ V)
    (hβ : LinearMap.ker β = LinearMap.ker (s.toLinearMap - LinearMap.id)) :
    β ≠ 0 ∧ ∃ a : V, a ≠ 0 ∧ ∀ x, s x = x + β x • a := by
  have hT : (s.toLinearMap - LinearMap.id) ≠ 0 := by
    intro h
    unfold IsReflection at hs
    rw [h, LinearMap.range_zero, finrank_bot] at hs
    exact zero_ne_one hs
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [LinearMap.ker_zero] at hβ
    exact hT (LinearMap.ker_eq_top.mp hβ.symm)
  refine ⟨hβ0, ?_⟩
  obtain ⟨x1, hx1⟩ : ∃ x, β x ≠ 0 := by
    by_contra h
    push Not at h
    exact hβ0 (LinearMap.ext h)
  have key : ∀ x, s x - x = β x • ((β x1)⁻¹ • (s x1 - x1)) := by
    intro x
    have : x - (β x * (β x1)⁻¹) • x1 ∈ LinearMap.ker β := by
      simp [hx1]
    rw [hβ] at this
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe, map_sub, map_smul] at this
    have h2 : s x - x - (β x * (β x1)⁻¹) • (s x1 - x1) = 0 := by
      rw [← this]
    rw [sub_eq_zero.mp h2, smul_smul]
  refine ⟨(β x1)⁻¹ • (s x1 - x1), ?_, ?_⟩
  · intro h
    apply hT
    ext x
    have := key x
    rw [h, smul_zero] at this
    simpa using this
  · intro x
    rw [← key]; abel

/-- If two reflections of a finite group have the same root line, they have the same hyperplane. -/
theorem same_root (s t : V ≃ₗ[ℂ] V) (W : Subgroup (V ≃ₗ[ℂ] V)) [Finite W] (hs : s ∈ W) (ht : t ∈ W)
    (β γ : Module.Dual ℂ V) (hβ : β ≠ 0) (a : V) (ha : a ≠ 0) (k : ℂ) (hk : k ≠ 0)
    (h1 : ∀ x, s x = x + β x • a) (h2 : ∀ x, t x = x + γ x • (k • a)) :
    ∃ d : ℂ, γ = d • β := by
  have fin : ∀ y ∈ W, IsOfFinOrder y := fun y hy => by
    have := isOfFinOrder_of_finite (⟨y, hy⟩ : W)
    exact (Submonoid.isOfFinOrder_coe (x := (⟨y, hy⟩ : W))).mpr this
  have hβa : β a ≠ 0 := fun h => hβ (unipotent_trivial s (fin s hs) β a h1 h ha)
  obtain ⟨m, hm⟩ : ∃ m : ℂ, (t * s) a = m • a :=
    ⟨(1 + k * γ a) * (1 + β a), by
      rw [LinearEquiv.mul_apply, h1, map_add, map_smul, h2]; module⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hm
    exact ha ((LinearEquiv.map_eq_zero_iff _).mp hm)
  have hinv : (t * s)⁻¹ a = m⁻¹ • a := by
    have : (t * s)⁻¹ ((t * s) a) = a := by
      rw [← LinearEquiv.mul_apply, inv_mul_cancel, LinearEquiv.coe_one, id]
    rw [hm, map_smul] at this
    rw [← this, smul_smul, inv_mul_cancel₀ hm0, one_smul, this]
  let ψ : Module.Dual ℂ V := (m⁻¹ * k) • (β a • γ - γ a • β)
  have hy : ∀ x, ((t * s)⁻¹ * (s * t)) x = x + ψ x • a := by
    intro x
    have e : (s * t) x = (t * s) x + (k * (β a * γ x - γ a * β x)) • a := by
      simp only [LinearEquiv.mul_apply, h1, h2, map_add, map_smul, smul_eq_mul]
      module
    rw [LinearEquiv.mul_apply, e, map_add, map_smul, hinv, ← LinearEquiv.mul_apply, inv_mul_cancel]
    simp only [LinearEquiv.coe_one, id, ψ, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
      smul_smul]
    congr 2
    ring
  have h0 := unipotent_trivial _ (fin _ (W.mul_mem (W.inv_mem (W.mul_mem ht hs)) (W.mul_mem hs ht)))
    ψ a hy (by simp [ψ]; right; ring) ha
  refine ⟨γ a / β a, ?_⟩
  ext x
  have := DFunLike.congr_fun h0 x
  simp only [ψ, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, LinearMap.zero_apply] at this
  have h3 : β a * γ x - γ a * β x = 0 := by
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (mul_ne_zero (inv_ne_zero hm0) hk)
    · exact h
  simp only [LinearMap.smul_apply, smul_eq_mul]
  field_simp
  linear_combination h3

/-- The coefficient `⟨ξ, β⟩ / β`. -/
def om (ξ : V) (β : Module.Dual ℂ V) : RatFun V := algebraMap ℂ _ (β ξ) / lin β

/-- The 2-form `dlog β ∧ dlog γ` on `ξ, η`. -/
def wedge (ξ η : V) (β γ : Module.Dual ℂ V) : RatFun V :=
  om ξ β * om η γ - om η β * om ξ γ

theorem wedge_smul (ξ η : V) (β : Module.Dual ℂ V) (d : ℂ) : wedge ξ η β (d • β) = 0 := by
  by_cases hd : d = 0
  · simp [wedge, om, hd]
  have hd' : algebraMap ℂ (RatFun V) d ≠ 0 := by simpa using hd
  by_cases hb : lin β = (0 : RatFun V)
  · simp [wedge, om, hb]
  simp only [wedge, om, LinearMap.smul_apply, smul_eq_mul, map_mul, map_smul, Algebra.smul_def]
  field_simp
  ring

theorem arnold_field {K : Type} [Field K] (a1 a2 b1 b2 c1 c2 e f d1 d2 d3 ex ey fx fy x1 y1 x2 y2 : K)
    {x3 y3 : K} (h1 : d1 ≠ 0) (h2 : d2 ≠ 0) (h3 : d3 ≠ 0) (e1 : d1 = a1 * e + a2 * f)
    (e2 : d2 = b1 * e + b2 * f) (e3 : d3 = c1 * e + c2 * f)
    (r1 : x1 = a1 * ex + a2 * fx) (r2 : y2 = b1 * ey + b2 * fy)
    (r3 : y1 = a1 * ey + a2 * fy) (r4 : x2 = b1 * ex + b2 * fx)
    (r5 : y3 = c1 * ey + c2 * fy) (r6 : x3 = c1 * ex + c2 * fx) :
    x1 / d1 * (y2 / d2) - y1 / d1 * (x2 / d2) =
      x1 / d1 * (y3 / d3) - y1 / d1 * (x3 / d3) - (x2 / d2 * (y3 / d3) - y2 / d2 * (x3 / d3)) := by
  field_simp
  subst e1 e2 e3 r1 r2 r3 r4 r5 r6
  ring

/-- Arnold's relation. -/
theorem arnold (ξ η : V) (β γ δ e f : Module.Dual ℂ V) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (h1 : β ∈ Submodule.span ℂ {e, f}) (h2 : γ ∈ Submodule.span ℂ {e, f})
    (h3 : δ ∈ Submodule.span ℂ {e, f}) :
    wedge ξ η β γ = wedge ξ η β δ - wedge ξ η γ δ := by
  obtain ⟨a1, a2, rfl⟩ := Submodule.mem_span_pair.mp h1
  obtain ⟨b1, b2, rfl⟩ := Submodule.mem_span_pair.mp h2
  obtain ⟨c1, c2, rfl⟩ := Submodule.mem_span_pair.mp h3
  have n1 := lin_ne_zero hβ
  have n2 := lin_ne_zero hγ
  have n3 := lin_ne_zero hδ
  have L : ∀ a b : ℂ, lin (a • e + b • f) =
      algebraMap ℂ (RatFun V) a * lin e + algebraMap ℂ (RatFun V) b * lin f := by
    intro a b
    rw [map_add, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def]
  have E : ∀ (a b : ℂ) (x : V), algebraMap ℂ (RatFun V) ((a • e + b • f) x) =
      algebraMap ℂ (RatFun V) a * algebraMap ℂ (RatFun V) (e x) +
        algebraMap ℂ (RatFun V) b * algebraMap ℂ (RatFun V) (f x) := by
    intro a b x
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul]
  simp only [wedge, om]
  exact arnold_field _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n1 n2 n3 (L _ _) (L _ _) (L _ _)
    (E _ _ _) (E _ _ _) (E _ _ _) (E _ _ _) (E _ _ _) (E _ _ _)

theorem mem_refl (W : Subgroup (V ≃ₗ[ℂ] V)) [Fintype W] (s : W) :
    s ∈ refl W ↔ IsReflection (s : V ≃ₗ[ℂ] V) := by
  classical
  unfold refl
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem dual_pair (a b : V) (hli : LinearIndependent ℂ ![a, b]) (r1 r2 : ℂ) :
    ∃ φ : Module.Dual ℂ V, φ a = r1 ∧ φ b = r2 := by
  obtain ⟨g, hg⟩ := (LinearMap.exists_extend (p := Submodule.span ℂ (Set.range ![a, b]))
    ((Module.Basis.span hli).constr ℂ ![r1, r2]))
  refine ⟨g, ?_, ?_⟩
  · have := DFunLike.congr_fun hg (Module.Basis.span hli 0)
    rw [Module.Basis.constr_basis] at this
    simpa [Module.Basis.span_apply] using this
  · have := DFunLike.congr_fun hg (Module.Basis.span hli 1)
    rw [Module.Basis.constr_basis] at this
    simpa [Module.Basis.span_apply] using this

theorem finrank_pair (β γ : Module.Dual ℂ V) (n1 : β ≠ 0) (hind : ¬ ∃ d : ℂ, γ = d • β) :
    Module.finrank ℂ (Submodule.span ℂ {β, γ}) = 2 := by
  have hli2 : LinearIndependent ℂ ![β, γ] := by
    rw [LinearIndependent.pair_iff' n1]
    intro k hk
    exact hind ⟨k, hk.symm⟩
  have := finrank_span_eq_card hli2
  have e : Set.range ![β, γ] = {β, γ} := by simp [Set.pair_comm]
  rw [e] at this
  simpa using this

theorem finrank_pair_le (β γ : Module.Dual ℂ V) :
    Module.finrank ℂ (Submodule.span ℂ {β, γ}) ≤ 2 := by
  classical
  have := finrank_span_finset_le_card (R := ℂ) ({β, γ} : Finset (Module.Dual ℂ V))
  rw [Finset.coe_pair] at this
  exact this.trans Finset.card_le_two

variable (W : Subgroup (V ≃ₗ[ℂ] V)) [Fintype W] (α : W → Module.Dual ℂ V)

/-- The vectors `β ∘ w - β` are combinations of `α_s, α_t` if `w = s t`. -/
theorem pair_calc (s t : V ≃ₗ[ℂ] V) (β γ : Module.Dual ℂ V) (a b : V)
    (h1 : ∀ x, s x = x + β x • a) (h2 : ∀ x, t x = x + γ x • b) (φ : Module.Dual ℂ V) :
    φ ∘ₗ (s * t).toLinearMap - φ = φ a • β + (φ b + φ a * β b) • γ := by
  ext x
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.mul_apply,
    h1, h2, map_add, map_smul, smul_eq_mul, LinearMap.add_apply, LinearMap.smul_apply]
  ring

/-- The hypothesis on the forms `α_s`. -/
def HypA : Prop := ∀ s ∈ refl W, LinearMap.ker (α s) =
      LinearMap.ker ((s : V ≃ₗ[ℂ] V).toLinearMap - LinearMap.id)

theorem form_of (hα : HypA W α) (s : W) (hs : s ∈ refl W) :
    α s ≠ 0 ∧ ∃ a : V, a ≠ 0 ∧ ∀ x, (s : V ≃ₗ[ℂ] V) x = x + α s x • a :=
  refl_form (s : V ≃ₗ[ℂ] V) ((mem_refl W s).mp hs) (α s) (hα s hs)

theorem span_pair_eq (s t s' t' : W) (hs : s ∈ refl W) (ht : t ∈ refl W) (hs' : s' ∈ refl W)
    (ht' : t' ∈ refl W) (hα : HypA W α)
    (h : s * t = s' * t') (hind : ¬ ∃ d : ℂ, α t = d • α s) :
    α s' ∈ Submodule.span ℂ {α s, α t} ∧ α t' ∈ Submodule.span ℂ {α s, α t} := by
  obtain ⟨n1, a, ha, h1⟩ := form_of W α hα s hs
  obtain ⟨n2, b, hb, h2⟩ := form_of W α hα t ht
  obtain ⟨-, a', -, h1'⟩ := form_of W α hα s' hs'
  obtain ⟨-, b', -, h2'⟩ := form_of W α hα t' ht'
  have hli : LinearIndependent ℂ ![a, b] := by
    rw [LinearIndependent.pair_iff' ha]
    intro k hk
    apply hind
    have hk0 : k ≠ 0 := by rintro rfl; exact hb (by simpa using hk.symm)
    exact same_root s t W s.2 t.2 _ _ n1 a ha k hk0 h1 (by simpa [hk] using h2)
  have hsub : Submodule.span ℂ {α s, α t} ≤ Submodule.span ℂ {α s', α t'} := by
    have key : ∀ φ : Module.Dual ℂ V, φ a • α s + (φ b + φ a * α s b) • α t ∈
        Submodule.span ℂ {α s', α t'} := by
      intro φ
      rw [← pair_calc _ _ _ _ a b h1 h2 φ]
      have e : (s : V ≃ₗ[ℂ] V) * t = s' * t' := congrArg Subtype.val h
      rw [e, pair_calc _ _ _ _ a' b' h1' h2' φ]
      exact Submodule.mem_span_pair.mpr ⟨_, _, rfl⟩
    obtain ⟨φ1, hφ1⟩ := dual_pair a b hli 1 0
    obtain ⟨φ2, hφ2⟩ := dual_pair a b hli 0 1
    have m2 : α t ∈ Submodule.span ℂ {α s', α t'} := by
      have := key φ2
      rw [hφ2.1, hφ2.2] at this
      simpa using this
    have m1 : α s ∈ Submodule.span ℂ {α s', α t'} := by
      have := key φ1
      rw [hφ1.1, hφ1.2] at this
      have h3 := Submodule.sub_mem _ this (Submodule.smul_mem _ (0 + 1 * α s b) m2)
      simpa using h3
    rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · exact m1
    · exact m2
  have heq : Submodule.span ℂ {α s, α t} = Submodule.span ℂ {α s', α t'} := by
    apply Submodule.eq_of_le_of_finrank_le hsub
    rw [finrank_pair _ _ n1 hind]
    exact finrank_pair_le _ _
  rw [heq]
  exact ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩

theorem refl_conj {s w : W} (hs : s ∈ refl W) : w * s * w⁻¹ ∈ refl W := by
  have hs' : IsReflection (s : V ≃ₗ[ℂ] V) := (mem_refl W s).mp hs
  have : IsReflection ((w * s * w⁻¹ : W) : V ≃ₗ[ℂ] V) := by
    unfold IsReflection at hs' ⊢
    rw [← hs']
    have e : ((w * s * w⁻¹ : W) : V ≃ₗ[ℂ] V).toLinearMap - LinearMap.id =
        (w : V ≃ₗ[ℂ] V).toLinearMap ∘ₗ ((s : V ≃ₗ[ℂ] V).toLinearMap - LinearMap.id) ∘ₗ
          ((w : V ≃ₗ[ℂ] V)⁻¹).toLinearMap := by
      ext x
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply,
        Subgroup.coe_mul, Subgroup.coe_inv, LinearEquiv.mul_apply, map_sub]
      congr 1
      rw [← LinearEquiv.mul_apply, mul_inv_cancel]; rfl
    rw [e, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top]
    · exact LinearEquiv.finrank_map_eq (w : V ≃ₗ[ℂ] V) _
    · exact LinearEquiv.range _
  exact (mem_refl W _).mpr this

open Classical in
theorem wedge_sum (ξ η : V) (hα : HypA W α) (w : W) :
    ∑ p ∈ (refl W ×ˢ refl W).filter (fun p => p.1 * p.2 = w), wedge ξ η (α p.1) (α p.2) = 0 := by
  have n0 : ∀ s ∈ refl W, α s ≠ 0 := fun s hs => (form_of W α hα s hs).1
  by_cases hA : ∀ p ∈ (refl W ×ˢ refl W).filter (fun p => p.1 * p.2 = w),
      ∃ d : ℂ, α p.2 = d • α p.1
  · apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨d, hd⟩ := hA p hp
    rw [hd, wedge_smul]
  push Not at hA
  obtain ⟨⟨s, t⟩, hst, hind⟩ := hA
  simp only [Finset.mem_filter, Finset.mem_product] at hst
  have hpl : ∀ p ∈ (refl W ×ˢ refl W).filter (fun p => p.1 * p.2 = w),
      wedge ξ η (α p.1) (α p.2) = wedge ξ η (α p.1) (α s) - wedge ξ η (α p.2) (α s) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    have := span_pair_eq W α s t p.1 p.2 hst.1.1 hst.1.2 hp.1.1 hp.1.2 hα (hst.2.trans hp.2.symm)
      (by push Not; exact hind)
    exact arnold ξ η _ _ _ (α s) (α t) (n0 _ hp.1.1) (n0 _ hp.1.2) (n0 _ hst.1.1) this.1 this.2
      (Submodule.subset_span (by simp))
  rw [Finset.sum_congr rfl hpl, Finset.sum_sub_distrib, sub_eq_zero]
  symm
  apply Finset.sum_nbij' (fun p => (p.2, p.2⁻¹ * p.1 * p.2)) (fun p => (p.1 * p.2 * p.1⁻¹, p.1))
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    refine ⟨⟨hp.1.2, ?_⟩, ?_⟩
    · simpa using refl_conj W (w := p.2⁻¹) hp.1.1
    · rw [← hp.2]; group
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    refine ⟨⟨refl_conj W hp.1.2, hp.1.1⟩, ?_⟩
    rw [← hp.2]; group
  · intro p _
    ext1
    · simp only; group
    · rfl
  · intro p _
    ext1
    · rfl
    · simp only; group
  · intro p _
    rfl

end Commute
