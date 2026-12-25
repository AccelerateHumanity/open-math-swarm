
/-- `ac x y z` is true when the triangle is not obtuse. -/
noncomputable def ac (x y z : Plane) : Bool := by classical exact decide (¬ Obtuse x y z)

lemma ac_true (x y z : Plane) : ac x y z = true ↔ ¬ Obtuse x y z := by simp [ac]
lemma ac_swap (x y z : Plane) : ac x y z = ac y x z := by
  rw [Bool.eq_iff_iff, ac_true, ac_true, obtuse_swap]
lemma ac_rot (x y z : Plane) : ac x y z = ac y z x := by
  rw [Bool.eq_iff_iff, ac_true, ac_true, obtuse_rot]

lemma measurableSet_obtuse : MeasurableSet {p : Plane × Plane × Plane | Obtuse p.1 p.2.1 p.2.2} := by
  simp only [obtuse_iff, ip]
  have m (i : Fin 2) : Measurable fun y : Plane => y i := by fun_prop
  have m1 (i : Fin 2) : Measurable fun p : Plane × Plane × Plane => p.1 i := (m i).comp measurable_fst
  have m2 (i : Fin 2) : Measurable fun p : Plane × Plane × Plane => p.2.1 i :=
    (m i).comp (measurable_fst.comp measurable_snd)
  have m3 (i : Fin 2) : Measurable fun p : Plane × Plane × Plane => p.2.2 i :=
    (m i).comp (measurable_snd.comp measurable_snd)
  simp only [Set.ofPred_or]
  refine MeasurableSet.union ?_ (MeasurableSet.union ?_ ?_) <;>
  · refine measurableSet_lt ?_ measurable_const
    fun_prop

lemma measurable_ac : Measurable fun p : Plane × Plane × Plane => ac p.1 p.2.1 p.2.2 := by
  refine measurable_to_bool ?_
  have : (fun p : Plane × Plane × Plane => ac p.1 p.2.1 p.2.2) ⁻¹' {true} =
      {p : Plane × Plane × Plane | Obtuse p.1 p.2.1 p.2.2}ᶜ := by
    ext p; simp [ac_true]
  rw [this]; exact measurableSet_obtuse.compl

attribute [irreducible] ac

lemma measurable_ac' {α : Type*} [MeasurableSpace α] {f g h : α → Plane} (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h) : Measurable fun a => ac (f a) (g a) (h a) :=
  measurable_ac.comp (hf.prodMk (hg.prodMk hh))

section
variable (μ : Measure Plane) [IsProbabilityMeasure μ]

/-- the law of three independent points -/
noncomputable abbrev M3 : Measure (Plane × Plane × Plane) := μ.prod (μ.prod μ)
/-- the law of five independent points -/
noncomputable abbrev M5 : Measure (Fin 5 → Plane) := Measure.pi fun _ => μ

lemma mp_split : MeasurePreserving
    (fun x : Fin 5 → Plane => (((x 0, x 1, x 2), (x 3, x 4)) : (Plane × Plane × Plane) × Plane × Plane))
    (M5 μ) ((M3 μ).prod (μ.prod μ)) := by
  have hG : Measurable (fun p : (Plane × Plane × Plane) × Plane × Plane =>
      (![p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2] : Fin 5 → Plane)) := by
    refine measurable_pi_iff.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  have hH : Measurable (fun x : Fin 5 → Plane =>
      (((x 0, x 1, x 2), (x 3, x 4)) : (Plane × Plane × Plane) × Plane × Plane)) := by fun_prop
  refine ⟨hH, ?_⟩
  have h : M5 μ = ((M3 μ).prod (μ.prod μ)).map (fun p : (Plane × Plane × Plane) × Plane × Plane =>
      (![p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2] : Fin 5 → Plane)) := by
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hG (MeasurableSet.univ_pi hs)]
    have : (fun p : (Plane × Plane × Plane) × Plane × Plane =>
      (![p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2] : Fin 5 → Plane)) ⁻¹' (Set.univ.pi s) =
      (s 0 ×ˢ (s 1 ×ˢ s 2)) ×ˢ (s 3 ×ˢ s 4) := by
      ext p
      simp [Set.mem_pi, Fin.forall_fin_succ]
      tauto
    rw [this, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
    simp [Fin.prod_univ_succ]
    ring
  rw [h, Measure.map_map hH hG]
  convert Measure.map_id using 2
  funext p
  simp

lemma mp_perm (τ : Fin 5 → Fin 5) (hτ : Function.Injective τ) :
    MeasurePreserving (fun (x : Fin 5 → Plane) i => x (τ i)) (M5 μ) (M5 μ) := by
  have hm : Measurable (fun (x : Fin 5 → Plane) i => x (τ i)) := by fun_prop
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  let e : Fin 5 ≃ Fin 5 := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτ)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun (x : Fin 5 → Plane) i => x (τ i)) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i => s (e.symm i)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff]
    refine ⟨fun h i => ?_, fun h i => ?_⟩
    · have := h (e.symm i)
      rwa [show τ (e.symm i) = i from e.apply_symm_apply i] at this
    · have := h (τ i)
      rwa [show e.symm (τ i) = i from e.symm_apply_apply i] at this
  rw [this, Measure.pi_pi]
  exact e.symm.prod_comp (fun i => μ (s i))

lemma mp_three (τ : Fin 5 → Fin 5) (hτ : Function.Injective τ) :
    MeasurePreserving (fun x : Fin 5 → Plane => (x (τ 0), x (τ 1), x (τ 2))) (M5 μ) (M3 μ) :=
  measurePreserving_fst.comp ((mp_split μ).comp (mp_perm μ τ hτ))

lemma square_nonneg (τ : Fin 5 → Fin 5) (hτ : Function.Injective τ)
    (g : Bool → Bool → Bool → Bool → ℤ) :
    0 ≤ ∫ x : Fin 5 → Plane,
      ((g (ac (x (τ 0)) (x (τ 1)) (x (τ 2))) (ac (x (τ 0)) (x (τ 1)) (x (τ 3)))
          (ac (x (τ 0)) (x (τ 2)) (x (τ 3))) (ac (x (τ 1)) (x (τ 2)) (x (τ 3))) *
        g (ac (x (τ 0)) (x (τ 1)) (x (τ 2))) (ac (x (τ 0)) (x (τ 1)) (x (τ 4)))
          (ac (x (τ 0)) (x (τ 2)) (x (τ 4))) (ac (x (τ 1)) (x (τ 2)) (x (τ 4))) : ℤ) : ℝ) ∂(M5 μ) := by
  let G : Plane × Plane × Plane → Plane → ℝ := fun y t =>
    (g (ac y.1 y.2.1 y.2.2) (ac y.1 y.2.1 t) (ac y.1 y.2.2 t) (ac y.2.1 y.2.2 t) : ℝ)
  have hmp := (mp_split μ).comp (mp_perm μ τ hτ)
  have hGm : Measurable (fun p : (Plane × Plane × Plane) × Plane => G p.1 p.2) := by
    have hc : Measurable (fun p : (Plane × Plane × Plane) × Plane =>
        ((ac p.1.1 p.1.2.1 p.1.2.2, ac p.1.1 p.1.2.1 p.2, ac p.1.1 p.1.2.2 p.2,
          ac p.1.2.1 p.1.2.2 p.2) : Bool × Bool × Bool × Bool)) := by
      refine (measurable_ac' ?_ ?_ ?_).prodMk ((measurable_ac' ?_ ?_ ?_).prodMk
        ((measurable_ac' ?_ ?_ ?_).prodMk (measurable_ac' ?_ ?_ ?_))) <;> fun_prop
    exact (measurable_of_countable (f := fun b : Bool × Bool × Bool × Bool =>
      (g b.1 b.2.1 b.2.2.1 b.2.2.2 : ℝ))).comp hc
  have hFm : Measurable (fun p : (Plane × Plane × Plane) × Plane × Plane =>
      G p.1 p.2.1 * G p.1 p.2.2) := by
    clear_value G
    refine Measurable.mul ?_ ?_
    · exact hGm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    · exact hGm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ b : Bool × Bool × Bool × Bool,
      |(g b.1 b.2.1 b.2.2.1 b.2.2.2 : ℝ)| ≤ C := by
    obtain ⟨C, hC⟩ := (Set.finite_range fun b : Bool × Bool × Bool × Bool =>
      |(g b.1 b.2.1 b.2.2.1 b.2.2.2 : ℝ)|).bddAbove
    exact ⟨C, fun b => hC ⟨b, rfl⟩⟩
  have hGb (y t) : |G y t| ≤ C := hC (_, _, _, _)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC default)
  have hint : Integrable (fun p : (Plane × Plane × Plane) × Plane × Plane =>
      G p.1 p.2.1 * G p.1 p.2.2) ((M3 μ).prod (μ.prod μ)) := by
    refine Integrable.of_bound hFm.aestronglyMeasurable (C * C) (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hGb _ _) (hGb _ _) (abs_nonneg _) hC0
  have e1 : ∫ p, G p.1 p.2.1 * G p.1 p.2.2 ∂((M3 μ).prod (μ.prod μ)) =
      ∫ x : Fin 5 → Plane, G (x (τ 0), x (τ 1), x (τ 2)) (x (τ 3)) *
        G (x (τ 0), x (τ 1), x (τ 2)) (x (τ 4)) ∂(M5 μ) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hFm.aestronglyMeasurable]
    rfl
  have e2 : 0 ≤ ∫ p, G p.1 p.2.1 * G p.1 p.2.2 ∂((M3 μ).prod (μ.prod μ)) := by
    rw [integral_prod _ hint]
    refine integral_nonneg fun y => ?_
    simp only [Pi.zero_apply]
    rw [integral_prod_mul (fun t => G y t) (fun t => G y t)]
    exact mul_self_nonneg _
  rw [e1] at e2
  refine e2.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
  simp only [G]; push_cast; rfl

variable (hμ : ∀ᵐ p ∂(μ.prod (μ.prod μ)), ¬ Collinear ℝ {p.1, p.2.1, p.2.2})
include hμ

lemma no_atom (a : Plane) : μ {a} = 0 := by
  by_contra h
  have h1 : (μ.prod (μ.prod μ)) ({a} ×ˢ ({a} ×ˢ {a})) = 0 := by
    refine measure_mono_null ?_ hμ
    rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
    simp only [Set.mem_singleton_iff] at hx hy hz
    subst hx hy hz
    simp [collinear_singleton]
  rw [Measure.prod_prod, Measure.prod_prod] at h1
  simp [h] at h1

lemma ae_good (τ : Fin 5 → Fin 5) (hτ : Function.Injective τ) : ∀ᵐ x ∂(M5 μ),
    dt (x (τ 0)) (x (τ 1)) (x (τ 2)) ≠ 0 ∧ x (τ 3) ≠ x (τ 0) + x (τ 1) - x (τ 2) := by
  have h1 := (mp_three μ τ hτ).quasiMeasurePreserving.ae hμ
  have hmp : MeasurePreserving (fun x : Fin 5 → Plane => ((x (τ 0), x (τ 1), x (τ 2)), x (τ 3)))
      (M5 μ) ((M3 μ).prod μ) :=
    ((MeasurePreserving.id (M3 μ)).prod (measurePreserving_fst (μ := μ) (ν := μ))).comp
      ((mp_split μ).comp (mp_perm μ τ hτ))
  have h2 : ∀ᵐ p ∂((M3 μ).prod μ), p.2 ≠ p.1.1 + p.1.2.1 - p.1.2.2 := by
    have hs : MeasurableSet {p : (Plane × Plane × Plane) × Plane | p.2 = p.1.1 + p.1.2.1 - p.1.2.2} :=
      measurableSet_eq_fun (by fun_prop) (by fun_prop)
    have : ((M3 μ).prod μ) {p | p.2 = p.1.1 + p.1.2.1 - p.1.2.2} = 0 := by
      rw [Measure.measure_prod_null hs]
      refine Filter.Eventually.of_forall fun y => ?_
      exact no_atom μ hμ (y.1 + y.2.1 - y.2.2)
    rw [ae_iff]; simpa using this
  filter_upwards [h1, hmp.quasiMeasurePreserving.ae h2] with x hx hx'
  exact ⟨fun h => hx (collinear_of_dt _ _ _ h), hx'⟩

lemma ae_k4 : ∀ᵐ x ∂(M5 μ), ∀ i j k l : Fin 5, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    (ac (x i) (x j) (x k) && ac (x i) (x j) (x l) && ac (x i) (x k) (x l) && ac (x j) (x k) (x l))
      = false := by
  have h : ∀ᵐ x ∂(M5 μ), ∀ τ : Fin 5 → Fin 5, Function.Injective τ →
      dt (x (τ 0)) (x (τ 1)) (x (τ 2)) ≠ 0 ∧ x (τ 3) ≠ x (τ 0) + x (τ 1) - x (τ 2) := by
    rw [ae_all_iff]; intro τ
    by_cases hτ : Function.Injective τ
    · filter_upwards [ae_good μ hμ τ hτ] with x hx _ using hx
    · exact Filter.Eventually.of_forall fun x h => absurd h hτ
  have ex : ∀ i j k l : Fin 5, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ∃ m : Fin 5, Function.Injective ![i, j, k, l, m] := by decide +kernel
  filter_upwards [h] with x hx
  have good : ∀ i j k l : Fin 5, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      dt (x i) (x j) (x k) ≠ 0 ∧ x l ≠ x i + x j - x k := by
    intro i j k l h1 h2 h3 h4 h5 h6
    obtain ⟨m, hm⟩ := ex i j k l h1 h2 h3 h4 h5 h6
    exact hx _ hm
  intro i j k l h1 h2 h3 h4 h5 h6
  rw [Bool.eq_false_iff]
  intro hh
  simp only [Bool.and_eq_true, ac_true] at hh
  obtain ⟨⟨⟨o1, o2⟩, o3⟩, o4⟩ := hh
  rcases four_points (x i) (x j) (x k) (x l) (good i j k l h1 h2 h3 h4 h5 h6).1
    (good i k l j h2 h3 h1 h6 h4.symm h5.symm).1 (good i j l k h1 h3 h2 h5 h4 h6.symm).1
    (good j k l i h4 h5 h1.symm h6 h2.symm h3.symm).1 o1 o2 o3 o4 with h | h | h
  · exact (good i j k l h1 h2 h3 h4 h5 h6).2 h
  · exact (good i k j l h2 h1 h3 h4.symm h6 h5).2 h
  · exact (good j k i l h4 h1.symm h5 h2.symm h6 h3).2 h

omit hμ in
/-- the probability of an obtuse triangle as an integral over five points -/
lemma integral_obtuse (τ : Fin 5 → Fin 5) (hτ : Function.Injective τ) :
    ∫ x : Fin 5 → Plane, ((bi (!ac (x (τ 0)) (x (τ 1)) (x (τ 2))) : ℤ) : ℝ) ∂(M5 μ) =
      (M3 μ).real {p | Obtuse p.1 p.2.1 p.2.2} := by
  have hmp := mp_three μ τ hτ
  rw [← integral_indicator_one measurableSet_obtuse, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable
      ((measurable_one.indicator measurableSet_obtuse).aestronglyMeasurable)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases h : Obtuse (x (τ 0)) (x (τ 1)) (x (τ 2)) 
  · have : ac (x (τ 0)) (x (τ 1)) (x (τ 2)) = false := by
      rw [Bool.eq_false_iff, Ne, ac_true]; exact fun k => k h
    simp [this, bi, h, Set.indicator]
  · have : ac (x (τ 0)) (x (τ 1)) (x (τ 2)) = true := (ac_true _ _ _).2 h
    simp [this, bi, h, Set.indicator]

/-- the ten ways to split five points into a sorted triple and a pair -/
def ta : Fin 10 → Fin 5 → Fin 5 := ![![0, 1, 2, 3, 4], ![0, 1, 3, 2, 4], ![0, 1, 4, 2, 3], ![0, 2, 3, 1, 4], ![0, 2, 4, 1, 3], ![0, 3, 4, 1, 2], ![1, 2, 3, 0, 4], ![1, 2, 4, 0, 3], ![1, 3, 4, 0, 2], ![2, 3, 4, 0, 1]]

omit hμ in
lemma ta_inj : ∀ i, Function.Injective (ta i) := by decide +kernel

omit hμ in
lemma ac_sorted (x : Fin 5 → Plane) (i j k : Fin 5) :
    ac (x i) (x j) (x k) = ac (x i) (x k) (x j) ∧ ac (x i) (x j) (x k) = ac (x j) (x k) (x i) :=
  ⟨by rw [ac_swap, ac_rot], ac_rot _ _ _⟩

lemma pointwise : ∀ᵐ x ∂(M5 μ),
    ∑ i : Fin 10, ∑ k, (ws k : ℤ) *
      (gs k (ac (x (ta i 0)) (x (ta i 1)) (x (ta i 2))) (ac (x (ta i 0)) (x (ta i 1)) (x (ta i 3)))
          (ac (x (ta i 0)) (x (ta i 2)) (x (ta i 3))) (ac (x (ta i 1)) (x (ta i 2)) (x (ta i 3))) *
        gs k (ac (x (ta i 0)) (x (ta i 1)) (x (ta i 2))) (ac (x (ta i 0)) (x (ta i 1)) (x (ta i 4)))
          (ac (x (ta i 0)) (x (ta i 2)) (x (ta i 4))) (ac (x (ta i 1)) (x (ta i 2)) (x (ta i 4))))
      ≤ 398370965032775847720000 * ∑ i : Fin 10, bi (!ac (x (ta i 0)) (x (ta i 1)) (x (ta i 2))) - 1697060311039625111287200 := by
  filter_upwards [ae_k4 μ hμ] with x hx
  have c := cert (ac (x 0) (x 1) (x 2)) (ac (x 0) (x 1) (x 3)) (ac (x 0) (x 1) (x 4)) (ac (x 0) (x 2) (x 3)) (ac (x 0) (x 2) (x 4)) (ac (x 0) (x 3) (x 4)) (ac (x 1) (x 2) (x 3)) (ac (x 1) (x 2) (x 4)) (ac (x 1) (x 3) (x 4)) (ac (x 2) (x 3) (x 4))
    (hx 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (hx 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (hx 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (hx 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (hx 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  simp only [← th_eq]
  have h032 : ac (x 0) (x 3) (x 2) = ac (x 0) (x 2) (x 3) := (ac_sorted x 0 3 2).1
  have h132 : ac (x 1) (x 3) (x 2) = ac (x 1) (x 2) (x 3) := (ac_sorted x 1 3 2).1
  have h042 : ac (x 0) (x 4) (x 2) = ac (x 0) (x 2) (x 4) := (ac_sorted x 0 4 2).1
  have h142 : ac (x 1) (x 4) (x 2) = ac (x 1) (x 2) (x 4) := (ac_sorted x 1 4 2).1
  have h043 : ac (x 0) (x 4) (x 3) = ac (x 0) (x 3) (x 4) := (ac_sorted x 0 4 3).1
  have h143 : ac (x 1) (x 4) (x 3) = ac (x 1) (x 3) (x 4) := (ac_sorted x 1 4 3).1
  have h021 : ac (x 0) (x 2) (x 1) = ac (x 0) (x 1) (x 2) := (ac_sorted x 0 2 1).1
  have h031 : ac (x 0) (x 3) (x 1) = ac (x 0) (x 1) (x 3) := (ac_sorted x 0 3 1).1
  have h231 : ac (x 2) (x 3) (x 1) = ac (x 1) (x 2) (x 3) := (ac_rot (x 1) (x 2) (x 3)).symm
  have h041 : ac (x 0) (x 4) (x 1) = ac (x 0) (x 1) (x 4) := (ac_sorted x 0 4 1).1
  have h241 : ac (x 2) (x 4) (x 1) = ac (x 1) (x 2) (x 4) := (ac_rot (x 1) (x 2) (x 4)).symm
  have h243 : ac (x 2) (x 4) (x 3) = ac (x 2) (x 3) (x 4) := (ac_sorted x 2 4 3).1
  have h341 : ac (x 3) (x 4) (x 1) = ac (x 1) (x 3) (x 4) := (ac_rot (x 1) (x 3) (x 4)).symm
  have h342 : ac (x 3) (x 4) (x 2) = ac (x 2) (x 3) (x 4) := (ac_rot (x 2) (x 3) (x 4)).symm
  have h120 : ac (x 1) (x 2) (x 0) = ac (x 0) (x 1) (x 2) := (ac_rot (x 0) (x 1) (x 2)).symm
  have h130 : ac (x 1) (x 3) (x 0) = ac (x 0) (x 1) (x 3) := (ac_rot (x 0) (x 1) (x 3)).symm
  have h230 : ac (x 2) (x 3) (x 0) = ac (x 0) (x 2) (x 3) := (ac_rot (x 0) (x 2) (x 3)).symm
  have h140 : ac (x 1) (x 4) (x 0) = ac (x 0) (x 1) (x 4) := (ac_rot (x 0) (x 1) (x 4)).symm
  have h240 : ac (x 2) (x 4) (x 0) = ac (x 0) (x 2) (x 4) := (ac_rot (x 0) (x 2) (x 4)).symm
  have h340 : ac (x 3) (x 4) (x 0) = ac (x 0) (x 3) (x 4) := (ac_rot (x 0) (x 3) (x 4)).symm
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  change th (ac (x 0) (x 1) (x 2)) (ac (x 0) (x 1) (x 3)) (ac (x 0) (x 2) (x 3)) (ac (x 1) (x 2) (x 3)) (ac (x 0) (x 1) (x 4)) (ac (x 0) (x 2) (x 4)) (ac (x 1) (x 2) (x 4)) +
    th (ac (x 0) (x 1) (x 3)) (ac (x 0) (x 1) (x 2)) (ac (x 0) (x 3) (x 2)) (ac (x 1) (x 3) (x 2)) (ac (x 0) (x 1) (x 4)) (ac (x 0) (x 3) (x 4)) (ac (x 1) (x 3) (x 4)) +
    th (ac (x 0) (x 1) (x 4)) (ac (x 0) (x 1) (x 2)) (ac (x 0) (x 4) (x 2)) (ac (x 1) (x 4) (x 2)) (ac (x 0) (x 1) (x 3)) (ac (x 0) (x 4) (x 3)) (ac (x 1) (x 4) (x 3)) +
    th (ac (x 0) (x 2) (x 3)) (ac (x 0) (x 2) (x 1)) (ac (x 0) (x 3) (x 1)) (ac (x 2) (x 3) (x 1)) (ac (x 0) (x 2) (x 4)) (ac (x 0) (x 3) (x 4)) (ac (x 2) (x 3) (x 4)) +
    th (ac (x 0) (x 2) (x 4)) (ac (x 0) (x 2) (x 1)) (ac (x 0) (x 4) (x 1)) (ac (x 2) (x 4) (x 1)) (ac (x 0) (x 2) (x 3)) (ac (x 0) (x 4) (x 3)) (ac (x 2) (x 4) (x 3)) +
    th (ac (x 0) (x 3) (x 4)) (ac (x 0) (x 3) (x 1)) (ac (x 0) (x 4) (x 1)) (ac (x 3) (x 4) (x 1)) (ac (x 0) (x 3) (x 2)) (ac (x 0) (x 4) (x 2)) (ac (x 3) (x 4) (x 2)) +
    th (ac (x 1) (x 2) (x 3)) (ac (x 1) (x 2) (x 0)) (ac (x 1) (x 3) (x 0)) (ac (x 2) (x 3) (x 0)) (ac (x 1) (x 2) (x 4)) (ac (x 1) (x 3) (x 4)) (ac (x 2) (x 3) (x 4)) +
    th (ac (x 1) (x 2) (x 4)) (ac (x 1) (x 2) (x 0)) (ac (x 1) (x 4) (x 0)) (ac (x 2) (x 4) (x 0)) (ac (x 1) (x 2) (x 3)) (ac (x 1) (x 4) (x 3)) (ac (x 2) (x 4) (x 3)) +
    th (ac (x 1) (x 3) (x 4)) (ac (x 1) (x 3) (x 0)) (ac (x 1) (x 4) (x 0)) (ac (x 3) (x 4) (x 0)) (ac (x 1) (x 3) (x 2)) (ac (x 1) (x 4) (x 2)) (ac (x 3) (x 4) (x 2)) +
    th (ac (x 2) (x 3) (x 4)) (ac (x 2) (x 3) (x 0)) (ac (x 2) (x 4) (x 0)) (ac (x 3) (x 4) (x 0)) (ac (x 2) (x 3) (x 1)) (ac (x 2) (x 4) (x 1)) (ac (x 3) (x 4) (x 1))
    ≤ 398370965032775847720000 * (bi (!ac (x 0) (x 1) (x 2)) + bi (!ac (x 0) (x 1) (x 3)) + bi (!ac (x 0) (x 1) (x 4)) + bi (!ac (x 0) (x 2) (x 3)) + bi (!ac (x 0) (x 2) (x 4)) + bi (!ac (x 0) (x 3) (x 4)) + bi (!ac (x 1) (x 2) (x 3)) + bi (!ac (x 1) (x 2) (x 4)) + bi (!ac (x 1) (x 3) (x 4)) + bi (!ac (x 2) (x 3) (x 4))) - 1697060311039625111287200
  simp only [h032, h132, h042, h142, h043, h143, h021, h031, h231, h041, h241, h243, h341, h342, h120, h130, h230, h140, h240, h340]
  linarith [c]

/-- The quantitative bound. -/
lemma main_bound : (213 / 500 : ℝ) ≤ (M3 μ).real {p | Obtuse p.1 p.2.1 p.2.2} := by
  set P := (M3 μ).real {p | Obtuse p.1 p.2.1 p.2.2} with hP
  let F : Fin 10 → Fin 16 → (Fin 5 → Plane) → ℤ := fun i k x =>
      (gs k (ac (x (ta i 0)) (x (ta i 1)) (x (ta i 2))) (ac (x (ta i 0)) (x (ta i 1)) (x (ta i 3)))
          (ac (x (ta i 0)) (x (ta i 2)) (x (ta i 3))) (ac (x (ta i 1)) (x (ta i 2)) (x (ta i 3))) *
        gs k (ac (x (ta i 0)) (x (ta i 1)) (x (ta i 2))) (ac (x (ta i 0)) (x (ta i 1)) (x (ta i 4)))
          (ac (x (ta i 0)) (x (ta i 2)) (x (ta i 4))) (ac (x (ta i 1)) (x (ta i 2)) (x (ta i 4))))
  have hint (h : (Fin 5 → Fin 5 → Fin 5 → Bool) → ℝ) :
      Integrable (fun x : Fin 5 → Plane => h fun i j k => ac (x i) (x j) (x k)) (M5 μ) := by
    have hm : Measurable (fun (x : Fin 5 → Plane) i j k => ac (x i) (x j) (x k)) := by
      refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun k => ?_
      exact measurable_ac' (by fun_prop) (by fun_prop) (by fun_prop)
    obtain ⟨C, hC⟩ := (Set.finite_range fun b : Fin 5 → Fin 5 → Fin 5 → Bool => ‖h b‖).bddAbove
    exact Integrable.of_bound ((measurable_of_countable h).comp hm).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => hC ⟨_, rfl⟩)
  have iF (i k) : Integrable (fun x => (F i k x : ℝ)) (M5 μ) :=
    hint fun b => ((gs k (b (ta i 0) (ta i 1) (ta i 2)) (b (ta i 0) (ta i 1) (ta i 3))
          (b (ta i 0) (ta i 2) (ta i 3)) (b (ta i 1) (ta i 2) (ta i 3)) *
        gs k (b (ta i 0) (ta i 1) (ta i 2)) (b (ta i 0) (ta i 1) (ta i 4))
          (b (ta i 0) (ta i 2) (ta i 4)) (b (ta i 1) (ta i 2) (ta i 4)) : ℤ) : ℝ)
  have iO (i) : Integrable (fun x : Fin 5 → Plane =>
      ((bi (!ac (x (ta i 0)) (x (ta i 1)) (x (ta i 2))) : ℤ) : ℝ)) (M5 μ) :=
    hint fun b => ((bi (!b (ta i 0) (ta i 1) (ta i 2)) : ℤ) : ℝ)
  have h0 : 0 ≤ ∫ x, ∑ i, ∑ k, (ws k : ℝ) * (F i k x : ℝ) ∂(M5 μ) := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (iF i k).const_mul _]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [integral_finsetSum _ fun k _ => (iF i k).const_mul _]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [integral_const_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (square_nonneg μ (ta i) (ta_inj i) (gs k))
  have h1 : ∫ x, ∑ i, ∑ k, (ws k : ℝ) * (F i k x : ℝ) ∂(M5 μ) ≤
      ∫ x : Fin 5 → Plane, ((398370965032775847720000 : ℝ) * ∑ i : Fin 10,
        ((bi (!ac (x (ta i 0)) (x (ta i 1)) (x (ta i 2))) : ℤ) : ℝ) - 1697060311039625111287200) ∂(M5 μ) := by
    refine integral_mono_ae
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (iF i k).const_mul _)
      (((integrable_finsetSum _ fun i _ => iO i).const_mul _).sub (integrable_const _)) ?_
    filter_upwards [pointwise μ hμ] with x hx
    have := (Int.cast_le (R := ℝ)).2 hx
    push_cast at this
    simp only [F]
    push_cast
    exact this
  have h2 : ∫ x : Fin 5 → Plane, ((398370965032775847720000 : ℝ) * ∑ i : Fin 10,
        ((bi (!ac (x (ta i 0)) (x (ta i 1)) (x (ta i 2))) : ℤ) : ℝ) - 1697060311039625111287200) ∂(M5 μ)
      = 398370965032775847720000 * (10 * P) - 1697060311039625111287200 := by
    rw [integral_sub ((integrable_finsetSum _ fun i _ => iO i).const_mul _) (integrable_const _),
      integral_const_mul, integral_finsetSum _ fun i _ => iO i]
    simp only [integral_obtuse μ (ta _) (ta_inj _)]
    simp [hP]
  rw [h2] at h1
  have := h0.trans h1
  linarith

end
