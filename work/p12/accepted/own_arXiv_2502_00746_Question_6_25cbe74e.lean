import Mathlib

/-!
Question 6 (B. Ricceri) of N. N. Thieu and N. D. Yen, "The Hartman-Stampacchia Theorem and the
Maximum Displacements of Nonvanishing Continuous Vector-Valued Functions", arXiv:2502.00746.

The answer is negative in general: for `E = F = c₀(Γ)` with `Γ` uncountable, no continuous linear
`φ : E → E*` satisfies condition (b3), whatever `ψ` is.
-/

namespace Swarm

open scoped ZeroAtInfty

/-- Conditions (a3), (b3) and inequality (27) of Question 6, for a real normed space `E`, a linear
subspace `F`, a mapping `ψ : E → E*` and a continuous linear operator `φ : E → E*`, where `E*` is
the space of continuous linear functionals with the operator norm. The inequality
`sup_y ‖φ y - ψ y‖ < +∞` is expressed as boundedness above of the set of these norms. -/
def Admissible (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Submodule ℝ E)
    (ψ : E → (E →L[ℝ] ℝ)) (φ : E →L[ℝ] (E →L[ℝ] ℝ)) : Prop :=
  Continuous ψ ∧
  (∀ y : E, ∃ x ∈ F, ψ y x ≠ 0) ∧
  (∀ x ∈ F, x ≠ 0 → ∃ y : E, φ y x ≠ 0) ∧
  BddAbove (Set.range fun y : E => ‖φ y - ψ y‖)

/-- The affirmative answer to Question 6 (B. Ricceri) in arXiv:2502.00746: for every real normed
space `E` and every infinite-dimensional linear subspace `F` of `E` there exist a continuous
mapping `ψ : E → E*` and a continuous linear operator `φ : E → E*` such that
(a3) for every `y ∈ E` there is `x ∈ F` with `ψ(y)(x) ≠ 0`,
(b3) for every `x ∈ F \ {0}` there is `y ∈ E` with `φ(y)(x) ≠ 0`, and
`sup_{y ∈ E} ‖φ(y) - ψ(y)‖ < +∞`. -/
def Statement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Submodule ℝ E),
    ¬ FiniteDimensional ℝ F →
    ∃ (ψ : E → (E →L[ℝ] ℝ)) (φ : E →L[ℝ] (E →L[ℝ] ℝ)), Admissible E F ψ φ

/-- Signs can be chosen so that a signed sum is at least as long as in the orthogonal case. -/
lemma exists_signs {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v : ι → V) (s : Finset ι) :
    ∃ ε : ι → ℝ, (∀ i, |ε i| ≤ 1) ∧ ∑ i ∈ s, ‖v i‖ ^ 2 ≤ ‖∑ i ∈ s, ε i • v i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ε, h1, h2⟩ := ih
    have key : ∃ c : ℝ, |c| ≤ 1 ∧
        ‖v a‖ ^ 2 + ‖∑ i ∈ s, ε i • v i‖ ^ 2 ≤ ‖c • v a + ∑ i ∈ s, ε i • v i‖ ^ 2 := by
      rcases le_total 0 (inner ℝ (v a) (∑ i ∈ s, ε i • v i)) with h | h
      · refine ⟨1, by simp, ?_⟩
        rw [one_smul, norm_add_sq_real]
        linarith
      · refine ⟨-1, by simp, ?_⟩
        rw [neg_one_smul, norm_add_sq_real, inner_neg_left, norm_neg]
        linarith
    obtain ⟨c, hc, hc2⟩ := key
    refine ⟨Function.update ε a c, ?_, ?_⟩
    · intro i
      by_cases hi : i = a
      · subst hi; simpa using hc
      · simpa [Function.update_of_ne hi] using h1 i
    · rw [Finset.sum_insert ha, Finset.sum_insert ha, Function.update_self]
      have : ∑ i ∈ s, Function.update ε a c i • v i = ∑ i ∈ s, ε i • v i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne]
        rintro rfl
        exact ha hi
      rw [this]
      linarith

section Abstract

variable {E Γ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If all combinations of the vectors `u γ` with coefficients in `[-1, 1]` lie in the unit ball
(as for the unit vectors of `c₀(Γ)`), the square sums of a bounded bilinear form are bounded. -/
lemma sq_sum_le (u : Γ → E)
    (hu : ∀ (s : Finset Γ) (c : Γ → ℝ), (∀ i, |c i| ≤ 1) → ‖∑ i ∈ s, c i • u i‖ ≤ 1)
    (B : E →L[ℝ] (E →L[ℝ] ℝ)) (s t : Finset Γ) :
    ∑ i ∈ s, ∑ j ∈ t, (B (u i) (u j)) ^ 2 ≤ ‖B‖ ^ 2 := by
  classical
  let v : Γ → EuclideanSpace ℝ t := fun i => WithLp.toLp 2 fun j => B (u i) (u j)
  obtain ⟨ε, hε, h1⟩ := exists_signs v s
  set x : E := ∑ i ∈ s, ε i • u i with hx
  have hxn : ‖x‖ ≤ 1 := hu s ε hε
  obtain ⟨δ, hδ, h2⟩ := exists_signs (fun j => B x (u j)) t
  set y : E := ∑ j ∈ t, δ j • u j with hy
  have hyn : ‖y‖ ≤ 1 := hu t δ hδ
  have e1 : ∑ i ∈ s, ∑ j ∈ t, (B (u i) (u j)) ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    exact (Finset.sum_coe_sort t fun j => (B (u i) (u j)) ^ 2).symm
  have e2 : ‖∑ i ∈ s, ε i • v i‖ ^ 2 = ∑ j ∈ t, ‖B x (u j)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_coe_sort t fun j => ‖B x (u j)‖ ^ 2]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hx, v]
  have e3 : ∑ j ∈ t, δ j • B x (u j) = B x y := by simp [hy]
  have e4 : ‖B x y‖ ≤ ‖B‖ := by
    calc ‖B x y‖ ≤ ‖B‖ * ‖x‖ * ‖y‖ := B.le_opNorm₂ x y
      _ ≤ ‖B‖ * 1 * 1 := by gcongr
      _ = ‖B‖ := by ring
  rw [e3] at h2
  calc _ = _ := e1
    _ ≤ _ := h1
    _ = _ := e2
    _ ≤ _ := h2
    _ ≤ _ := by gcongr

/-- A continuous functional that kills vectors with dense span is zero. -/
lemma eq_zero_of_dense (u : Γ → E)
    (hd : ∀ (x : E) (r : ℝ), 0 < r → ∃ (s : Finset Γ) (c : Γ → ℝ), ‖x - ∑ i ∈ s, c i • u i‖ ≤ r)
    (f : E →L[ℝ] ℝ) (h : ∀ γ, f (u γ) = 0) (x : E) : f x = 0 := by
  by_contra hne
  have hpos : 0 < |f x| := abs_pos.2 hne
  obtain ⟨s, c, hsc⟩ := hd x (|f x| / (2 * (‖f‖ + 1))) (by positivity)
  have h2 : f x = f (x - ∑ i ∈ s, c i • u i) := by simp [h]
  have h4 : |f x| ≤ ‖f‖ * (|f x| / (2 * (‖f‖ + 1))) := by
    calc |f x| = ‖f (x - ∑ i ∈ s, c i • u i)‖ := by rw [← h2, Real.norm_eq_abs]
      _ ≤ ‖f‖ * ‖x - ∑ i ∈ s, c i • u i‖ := f.le_opNorm _
      _ ≤ _ := by gcongr
  have h3 : ‖f‖ * (|f x| / (2 * (‖f‖ + 1))) ≤ |f x| / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [norm_nonneg f]
  linarith

/-- With uncountably many such vectors, every continuous linear `B : E → E*` misses one of them. -/
lemma exists_degenerate [Uncountable Γ] (u : Γ → E)
    (hu : ∀ (s : Finset Γ) (c : Γ → ℝ), (∀ i, |c i| ≤ 1) → ‖∑ i ∈ s, c i • u i‖ ≤ 1)
    (hd : ∀ (x : E) (r : ℝ), 0 < r → ∃ (s : Finset Γ) (c : Γ → ℝ), ‖x - ∑ i ∈ s, c i • u i‖ ≤ r)
    (B : E →L[ℝ] (E →L[ℝ] ℝ)) :
    ∃ γ : Γ, ∀ y, B y (u γ) = 0 := by
  classical
  have hs : Summable fun p : Γ × Γ => (B (u p.1) (u p.2)) ^ 2 := by
    refine summable_of_sum_le (c := ‖B‖ ^ 2) (fun p => sq_nonneg _) fun w => ?_
    refine le_trans ?_ (sq_sum_le u hu B (w.image Prod.fst) (w.image Prod.snd))
    rw [← Finset.sum_product']
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => sq_nonneg _
    intro p hp
    exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  have hc := hs.countable_support.image Prod.snd
  obtain ⟨γ, hγ⟩ : ∃ γ, γ ∉ Prod.snd ''
      (Function.support fun p : Γ × Γ => (B (u p.1) (u p.2)) ^ 2) := by
    by_contra hcon
    push Not at hcon
    exact Set.not_countable_univ (hc.mono fun γ _ => hcon γ)
  refine ⟨γ, fun y => ?_⟩
  have := eq_zero_of_dense u hd (B.flip (u γ)) (fun β => ?_) y
  · simpa using this
  · by_contra hne
    exact hγ ⟨(β, γ), by simpa using hne, rfl⟩

end Abstract

section CZero

variable {Γ : Type} [TopologicalSpace Γ] [DiscreteTopology Γ]

open Classical in
/-- The unit vector `e_γ` of `c₀(Γ)`. -/
noncomputable def e (γ : Γ) : C₀(Γ, ℝ) where
  toFun := fun x => if x = γ then 1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [Filter.cocompact_eq_cofinite]
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [(Set.finite_singleton γ).compl_mem_cofinite] with x hx
    have : x ≠ γ := by simpa using hx
    simp [this]

open Classical in
lemma e_apply (γ x : Γ) : e γ x = if x = γ then 1 else 0 := rfl

/-- Coordinates of a finite combination of unit vectors. -/
lemma sum_apply (s : Finset Γ) (c : Γ → ℝ) (x : Γ) [Decidable (x ∈ s)] :
    (∑ i ∈ s, c i • e i : C₀(Γ, ℝ)) x = if x ∈ s then c x else 0 := by
  classical
  have h : (∑ i ∈ s, c i • e i : C₀(Γ, ℝ)) x = ∑ i ∈ s, (c i • e i : C₀(Γ, ℝ)) x := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply]
      congr 1
  rw [h]
  simp [e_apply]

omit [DiscreteTopology Γ] in
/-- Pointwise bounds give norm bounds. -/
lemma norm_le_of (f : C₀(Γ, ℝ)) (C : ℝ) (hC : 0 ≤ C) (h : ∀ x, |f x| ≤ C) : ‖f‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hC).2 h

lemma norm_sum_le_one (s : Finset Γ) (c : Γ → ℝ) (hc : ∀ i, |c i| ≤ 1) :
    ‖(∑ i ∈ s, c i • e i : C₀(Γ, ℝ))‖ ≤ 1 := by
  classical
  refine norm_le_of _ _ zero_le_one fun x => ?_
  rw [sum_apply]
  split_ifs
  · exact hc x
  · simp

/-- Finite combinations of unit vectors are dense in `c₀(Γ)`. -/
lemma dense_e (x : C₀(Γ, ℝ)) (r : ℝ) (hr : 0 < r) :
    ∃ (s : Finset Γ) (c : Γ → ℝ), ‖x - ∑ i ∈ s, c i • e i‖ ≤ r := by
  classical
  have hz := zero_at_infty x
  rw [Filter.cocompact_eq_cofinite] at hz
  have hfin : {a | ¬ |x a| < r}.Finite := by
    have := hz.eventually (Metric.ball_mem_nhds (0 : ℝ) hr)
    simpa [Filter.eventually_cofinite] using this
  refine ⟨hfin.toFinset, x, norm_le_of _ _ hr.le fun a => ?_⟩
  rw [sub_apply, sum_apply]
  split_ifs with ha
  · simpa using hr.le
  · have : |x a| < r := by simpa using ha
    simpa using this.le

lemma e_ne_zero (γ : Γ) : (e γ : C₀(Γ, ℝ)) ≠ 0 := by
  intro h
  have := congrArg (fun f : C₀(Γ, ℝ) => f γ) h
  simp [e_apply] at this

lemma linearIndependent_e : LinearIndependent ℝ (e : Γ → C₀(Γ, ℝ)) := by
  classical
  rw [linearIndependent_iff']
  intro s c h i hi
  have := congrArg (fun f : C₀(Γ, ℝ) => f i) h
  simp only [sum_apply, hi, ite_true] at this
  simpa using this

end CZero

/-- An uncountable index set, carrying the discrete topology. -/
def Idx : Type := ℝ

instance : TopologicalSpace Idx := ⊥
instance : DiscreteTopology Idx := ⟨rfl⟩
instance : Uncountable Idx := inferInstanceAs (Uncountable ℝ)

/-- The answer to Question 6 is negative in general: `E = F = c₀(Γ)`, `Γ` uncountable. -/
theorem solution : ¬ Statement := by
  intro H
  obtain ⟨ψ, φ, -, -, hb, -⟩ := H C₀(Idx, ℝ) ⊤ (by
    intro hfin
    have : FiniteDimensional ℝ C₀(Idx, ℝ) := Module.Finite.equiv Submodule.topEquiv
    have h := (linearIndependent_e (Γ := Idx)).finite
    exact not_finite Idx)
  obtain ⟨γ, hγ⟩ := exists_degenerate e norm_sum_le_one dense_e φ
  obtain ⟨y, hy⟩ := hb (e γ) Submodule.mem_top (e_ne_zero γ)
  exact hy (hγ y)

end Swarm
