import Mathlib

namespace Swarm

open scoped Pointwise

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- `d S`, the Hausdorff distance between a set `S` in the plane and its convex hull,
for the Euclidean norm. -/
noncomputable def d (S : Set Plane) : ℝ := Metric.hausdorffDist S (convexHull ℝ S)

/-- Conjecture 1.1 of M. Meyer, "Norm rigidity and equality cases for the Dyn-Farkhi inequality",
arXiv:2608.13738: if `A` is a nonconvex compact set in the plane, then
`d ((A + A) / 2) ≤ d A / 2`, where `(A + A) / 2 = {(a + b) / 2 : a, b ∈ A}`. -/
def Statement : Prop :=
  ∀ A : Set Plane, IsCompact A → ¬ Convex ℝ A → d ((1 / 2 : ℝ) • (A + A)) ≤ 1 / 2 * d A

/-- Four points of the plane have a nontrivial affine dependency; its last coefficient may be
taken nonnegative. -/
lemma exists_dependency (v : Fin 4 → Plane) :
    ∃ l : Fin 4 → ℝ, l ≠ 0 ∧ 0 ≤ l 3 ∧ ∑ i, l i = 0 ∧ ∑ i, l i • v i = 0 := by
  let g : (Fin 4 → ℝ) →ₗ[ℝ] ℝ × Plane :=
    (∑ i, LinearMap.proj i).prod (∑ i, (LinearMap.proj i).smulRight (v i))
  have hker : LinearMap.ker g ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp
  obtain ⟨l, hl, hl0⟩ := (Submodule.ne_bot_iff _).1 hker
  have hg : g l = 0 := hl
  have h1 : ∑ i, l i = 0 := by
    have := congrArg Prod.fst hg
    simpa [g] using this
  have h2 : ∑ i, l i • v i = 0 := by
    have := congrArg Prod.snd hg
    simpa [g] using this
  rcases le_total 0 (l 3) with h | h
  · exact ⟨l, hl0, h, h1, h2⟩
  · refine ⟨-l, neg_ne_zero.2 hl0, by simpa using h, by simp [h1], by simp [h2]⟩

/-- Moving the weights along the dependency until one of them reaches `1`, or one of the first
three reaches `0`. -/
lemma exists_exchange (v : Fin 4 → Plane) (c : Fin 4 → ℝ) (h0 : ∀ i, 0 ≤ c i)
    (h1 : ∀ i, c i ≤ 1) :
    ∃ c' : Fin 4 → ℝ, (∀ i, 0 ≤ c' i) ∧ (∀ i, c' i ≤ 1) ∧ ∑ i, c' i = ∑ i, c i ∧
      ∑ i, c' i • v i = ∑ i, c i • v i ∧ ((∃ i, c' i = 1) ∨ ∃ i, i ≠ 3 ∧ c' i = 0) := by
  obtain ⟨l, hl0, hl3, hs, hv⟩ := exists_dependency v
  let r : Fin 4 → ℝ := fun i => ((if 0 < l i then 1 else 0) - c i) / l i
  have hne : (Finset.univ.filter fun i => l i ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hl0
    exact ⟨i, by simpa using hi⟩
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image _ r hne
  have hm0 : l m ≠ 0 := by simpa using hm
  have hr0 : 0 ≤ r m := by
    rcases lt_or_gt_of_ne hm0 with h | h
    · have : r m = (0 - c m) / l m := by simp [r, not_lt.2 h.le]
      rw [this]
      exact div_nonneg_of_nonpos (by linarith [h0 m]) h.le
    · have : r m = (1 - c m) / l m := by simp [r, h]
      rw [this]
      exact div_nonneg (by linarith [h1 m]) h.le
  have key : ∀ i, 0 ≤ c i + r m * l i ∧ c i + r m * l i ≤ 1 := by
    intro i
    rcases lt_trichotomy (l i) 0 with h | h | h
    · have hle := hmin i (by simpa using h.ne)
      have : r i = (0 - c i) / l i := by simp [r, not_lt.2 h.le]
      rw [this, le_div_iff_of_neg h] at hle
      exact ⟨by linarith, by nlinarith [h1 i]⟩
    · simp [h, h0 i, h1 i]
    · have hle := hmin i (by simpa using h.ne')
      have : r i = (1 - c i) / l i := by simp [r, h]
      rw [this, le_div_iff₀ h] at hle
      exact ⟨by nlinarith [h0 i], by linarith⟩
  refine ⟨fun i => c i + r m * l i, fun i => (key i).1, fun i => (key i).2, ?_, ?_, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs]; simp
  · simp only [add_smul, mul_smul]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, hv]; simp
  · rcases lt_or_gt_of_ne hm0 with h | h
    · right
      refine ⟨m, fun e => by subst e; linarith, ?_⟩
      have : r m = (0 - c m) / l m := by simp [r, not_lt.2 h.le]
      simp only [this]
      field_simp
      ring
    · left
      refine ⟨m, ?_⟩
      have : r m = (1 - c m) / l m := by simp [r, h]
      simp only [this]
      field_simp
      ring

/-- Three-point convex combinations are in the convex hull. -/
lemma mem_hull3 {A : Set Plane} {p q s : Plane} (hp : p ∈ A) (hq : q ∈ A) (hs : s ∈ A)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) :
    a • p + b • q + c • s ∈ convexHull ℝ A := by
  have := (convex_convexHull ℝ A).sum_mem (t := Finset.univ) (w := ![a, b, c]) (z := ![p, q, s])
    (by intro i _; fin_cases i <;> simpa) (by simpa [Fin.sum_univ_three] using h)
    (by intro i _; fin_cases i <;> simp <;> exact subset_convexHull ℝ A ‹_›)
  simpa [Fin.sum_univ_three] using this

/-- Admissible triples: three points of `A` with weights in `[0,1]` of sum `2` representing `w`. -/
def Adm (A : Set Plane) (w : Plane) : Set ((Fin 3 → Plane) × (Fin 3 → ℝ)) :=
  {T | (∀ i, T.1 i ∈ A) ∧ (∀ i, T.2 i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, T.2 i = 2 ∧
    ∑ i, T.2 i • T.1 i = w}

lemma isCompact_adm {A : Set Plane} (hA : IsCompact A) (w : Plane) : IsCompact (Adm A w) := by
  have h1 : IsCompact ((Set.univ.pi fun _ : Fin 3 => A) ×ˢ
      (Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1)) :=
    (isCompact_univ_pi fun _ => hA).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have h2 : IsClosed {T : (Fin 3 → Plane) × (Fin 3 → ℝ) | ∑ i, T.2 i = 2} :=
    isClosed_eq (by fun_prop) continuous_const
  have h3 : IsClosed {T : (Fin 3 → Plane) × (Fin 3 → ℝ) | ∑ i, T.2 i • T.1 i = w} :=
    isClosed_eq (by fun_prop) continuous_const
  convert (h1.inter_right h2).inter_right h3 using 1
  ext T
  simp only [Adm, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_pi, Set.mem_univ,
    true_imp_iff]
  tauto

/-- The potential: sum of the squared norms minus the squared norm of `v₀ + v₁ + v₂ - w`. -/
noncomputable def pot (w : Plane) (v : Fin 3 → Plane) : ℝ :=
  ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 - ‖v 0 + v 1 + v 2 - w‖ ^ 2

lemma continuous_pot (w : Plane) :
    Continuous fun T : (Fin 3 → Plane) × (Fin 3 → ℝ) => pot w T.1 := by
  have h : ∀ i, Continuous fun T : (Fin 3 → Plane) × (Fin 3 → ℝ) => T.1 i :=
    fun i => (continuous_apply i).comp continuous_fst
  unfold pot
  exact ((((h 0).norm.pow 2).add ((h 1).norm.pow 2)).add ((h 2).norm.pow 2)).sub
    (((((h 0).add (h 1)).add (h 2)).sub continuous_const).norm.pow 2)

/-- The potential attains its minimum over the admissible triples. -/
lemma exists_min {A : Set Plane} (hA : IsCompact A) (w : Plane) (hne : (Adm A w).Nonempty) :
    ∃ (v : Fin 3 → Plane) (c : Fin 3 → ℝ), (v, c) ∈ Adm A w ∧
      ∀ v' c', (v', c') ∈ Adm A w → pot w v ≤ pot w v' := by
  have h := (isCompact_adm hA w).exists_isMinOn hne (continuous_pot w).continuousOn
  obtain ⟨T, hT, hmin⟩ := h
  rw [isMinOn_iff] at hmin
  refine ⟨T.1, T.2, hT, ?_⟩
  intro v' c' h
  have h' := hmin (v', c') h
  dsimp only at h'
  exact h'

/-- Replacing `u` by `t` changes the potential by `|t-z|² - |u-z|² - |t-u|²`. -/
lemma pot_identity (z t u : Plane) :
    ‖t‖ ^ 2 - ‖z + (t - u)‖ ^ 2 - (‖u‖ ^ 2 - ‖z‖ ^ 2) =
      ‖t - z‖ ^ 2 - ‖u - z‖ ^ 2 - ‖t - u‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real t z, norm_sub_sq_real u z, inner_sub_right,
    real_inner_comm z t, real_inner_comm z u]
  ring

/-- A point of the hull is a combination of three points of `A`. -/
lemma caratheodory3 {A : Set Plane} {x : Plane} (hx : x ∈ convexHull ℝ A) :
    ∃ (v : Fin 3 → Plane) (c : Fin 3 → ℝ), (∀ i, v i ∈ A) ∧ (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧
      ∑ i, c i • v i = x := by
  obtain ⟨ι, _, z, c, hz, hind, hc, hs, hx'⟩ := eq_pos_convex_span_of_mem_convexHull hx
  have hcard : Fintype.card ι ≤ Fintype.card (Fin 3) := by
    have h1 := hind.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    simp at h2 ⊢
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨a, ha⟩ : A.Nonempty := (convexHull_nonempty_iff (𝕜 := ℝ)).1 ⟨x, hx⟩
  refine ⟨Function.extend e z (fun _ => a), Function.extend e c 0, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases h : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := h
      rw [e.injective.extend_apply]; exact hz ⟨j, rfl⟩
    · rw [Function.extend_apply' _ _ _ h]; exact ha
  · intro i
    by_cases h : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := h
      rw [e.injective.extend_apply]; exact (hc j).le
    · rw [Function.extend_apply' _ _ _ h]; simp
  · rw [← hs]
    symm
    apply Fintype.sum_of_injective e e.injective
    · intro i hi
      rw [Function.extend_apply' _ _ _ (by simpa using hi)]; rfl
    · intro i; rw [e.injective.extend_apply]
  · rw [← hx']
    symm
    apply Fintype.sum_of_injective e e.injective
    · intro i hi
      rw [Function.extend_apply' c _ _ (by simpa using hi)]; simp
    · intro i; rw [e.injective.extend_apply, e.injective.extend_apply]

/-- The heart of the matter: if every point of the hull of `A` is within `D` of `A`, then twice
every point of the hull is within `D` of `A + A`. -/
lemma core {A : Set Plane} (hA : IsCompact A) {D : ℝ}
    (hD : ∀ y ∈ convexHull ℝ A, ∃ a ∈ A, ‖a - y‖ ≤ D) {x : Plane} (hx : x ∈ convexHull ℝ A) :
    ∃ a ∈ A, ∃ b ∈ A, ‖a + b - (2 : ℝ) • x‖ ≤ D := by
  by_contra hcon
  push Not at hcon
  set w := (2 : ℝ) • x with hw
  -- `w - v` is never in the hull
  have good : ∀ v ∈ A, w - v ∉ convexHull ℝ A := by
    intro v hv hmem
    obtain ⟨a, ha, h⟩ := hD _ hmem
    have := hcon v hv a ha
    rw [show v + a - w = a - (w - v) by abel] at this
    linarith
  have hne : (Adm A w).Nonempty := by
    obtain ⟨v, c, hv, hc, hs, hx'⟩ := caratheodory3 hx
    refine ⟨(v, fun i => 2 * c i), hv, ?_, ?_, ?_⟩
    · intro i
      refine ⟨by have := hc i; positivity, ?_⟩
      by_contra hlt
      push Not at hlt
      apply good (v i) (hv i)
      have h := (convex_convexHull ℝ A).sum_mem (t := Finset.univ)
        (w := fun j => 2 * c j - if j = i then 1 else 0) (z := v) ?_ ?_
        (fun j _ => subset_convexHull ℝ A (hv j))
      · convert h using 1
        simp [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hx', hw]
      · intro j _
        have := hc j
        by_cases hj : j = i
        · subst hj; simp at hlt ⊢; linarith
        · simp [hj, this]
      · simp [Finset.sum_sub_distrib, ← Finset.mul_sum, hs]; norm_num
    · rw [← Finset.mul_sum, hs]; norm_num
    · simp only [mul_smul]; rw [← Finset.smul_sum, hx']
  obtain ⟨v, c, hT, hmin⟩ := exists_min hA w hne
  obtain ⟨hv, hc, hs, hvc⟩ := hT
  simp only [Fin.sum_univ_three] at hv hc hs hvc
  set z := v 0 + v 1 + v 2 - w with hz
  have hzmem : z ∈ convexHull ℝ A := by
    have := mem_hull3 (hv 0) (hv 1) (hv 2) (sub_nonneg.2 (hc 0).2) (sub_nonneg.2 (hc 1).2)
      (sub_nonneg.2 (hc 2).2) (by linarith)
    convert this using 1
    rw [hz, ← hvc]; module
  obtain ⟨t, ht, htz⟩ := hD z hzmem
  -- the exchange never improves the potential, which is absurd
  have step : ∀ (v' : Fin 3 → Plane) (c' : Fin 3 → ℝ) (u : Plane), (v', c') ∈ Adm A w →
      D < ‖u - z‖ → pot w v' - pot w v = ‖t - z‖ ^ 2 - ‖u - z‖ ^ 2 - ‖t - u‖ ^ 2 → False := by
    intro v' c' u hadm hu he
    have h1 : pot w v ≤ pot w v' := hmin _ _ hadm
    have h2 : ‖t - z‖ ^ 2 < ‖u - z‖ ^ 2 :=
      pow_lt_pow_left₀ (lt_of_le_of_lt htz hu) (norm_nonneg _) two_ne_zero
    nlinarith [sq_nonneg ‖t - u‖]
  have far0 : D < ‖v 0 - z‖ := by
    have := hcon _ (hv 1) _ (hv 2)
    rwa [show v 0 - z = -(v 1 + v 2 - w) by rw [hz]; abel, norm_neg]
  have far1 : D < ‖v 1 - z‖ := by
    have := hcon _ (hv 0) _ (hv 2)
    rwa [show v 1 - z = -(v 0 + v 2 - w) by rw [hz]; abel, norm_neg]
  have far2 : D < ‖v 2 - z‖ := by
    have := hcon _ (hv 0) _ (hv 1)
    rwa [show v 2 - z = -(v 0 + v 1 - w) by rw [hz]; abel, norm_neg]
  obtain ⟨e, he0, he1, hes, hev, hcase⟩ := exists_exchange ![v 0, v 1, v 2, t]
    ![c 0, c 1, c 2, 0]
    (by intro i; fin_cases i <;> simp [(hc 0).1, (hc 1).1, (hc 2).1])
    (by intro i; fin_cases i <;> simp [(hc 0).2, (hc 1).2, (hc 2).2])
  simp [Fin.sum_univ_four] at hes hev
  rw [hs] at hes
  rw [hvc] at hev
  rcases hcase with ⟨i, hi⟩ | ⟨i, hi3, hi⟩
  · fin_cases i <;> simp at hi
    · refine good _ (hv 0) ?_
      convert mem_hull3 (hv 1) (hv 2) ht (he0 1) (he0 2) (he0 3) (by linarith) using 1
      rw [← hev, hi]; module
    · refine good _ (hv 1) ?_
      convert mem_hull3 (hv 0) (hv 2) ht (he0 0) (he0 2) (he0 3) (by linarith) using 1
      rw [← hev, hi]; module
    · refine good _ (hv 2) ?_
      convert mem_hull3 (hv 0) (hv 1) ht (he0 0) (he0 1) (he0 3) (by linarith) using 1
      rw [← hev, hi]; module
    · refine good _ ht ?_
      convert mem_hull3 (hv 0) (hv 1) (hv 2) (he0 0) (he0 1) (he0 2) (by linarith) using 1
      rw [← hev, hi]; module
  · fin_cases i <;> simp at hi hi3
    · refine step ![t, v 1, v 2] ![e 3, e 1, e 2] (v 0) ⟨?_, ?_, ?_, ?_⟩ far0 ?_
      · intro i; fin_cases i <;> simp [ht, hv]
      · intro i; fin_cases i <;> simp [he0, he1]
      · simp [Fin.sum_univ_three]; linarith
      · simp [Fin.sum_univ_three]; rw [← hev, hi]; module
      · rw [← pot_identity z t (v 0)]
        have : t + v 1 + v 2 - w = z + (t - v 0) := by rw [hz]; abel
        simp [pot, this, ← hz]; ring
    · refine step ![v 0, t, v 2] ![e 0, e 3, e 2] (v 1) ⟨?_, ?_, ?_, ?_⟩ far1 ?_
      · intro i; fin_cases i <;> simp [ht, hv]
      · intro i; fin_cases i <;> simp [he0, he1]
      · simp [Fin.sum_univ_three]; linarith
      · simp [Fin.sum_univ_three]; rw [← hev, hi]; module
      · rw [← pot_identity z t (v 1)]
        have : v 0 + t + v 2 - w = z + (t - v 1) := by rw [hz]; abel
        simp [pot, this, ← hz]; ring
    · refine step ![v 0, v 1, t] ![e 0, e 1, e 3] (v 2) ⟨?_, ?_, ?_, ?_⟩ far2 ?_
      · intro i; fin_cases i <;> simp [ht, hv]
      · intro i; fin_cases i <;> simp [he0, he1]
      · simp [Fin.sum_univ_three]; linarith
      · simp [Fin.sum_univ_three]; rw [← hev, hi]; module
      · rw [← pot_identity z t (v 2)]
        have : v 0 + v 1 + t - w = z + (t - v 2) := by rw [hz]; abel
        simp [pot, this, ← hz]; ring

/-- In a compact set the distance `d A` is attained: every point of the hull is within `d A`. -/
lemma near {A : Set Plane} (hA : IsCompact A) (hne : A.Nonempty) :
    ∀ y ∈ convexHull ℝ A, ∃ a ∈ A, ‖a - y‖ ≤ d A := by
  intro y hy
  obtain ⟨a, ha, h⟩ := hA.exists_infDist_eq_dist hne y
  refine ⟨a, ha, ?_⟩
  rw [← dist_eq_norm, dist_comm, ← h, d, Metric.hausdorffDist_comm]
  exact Metric.infDist_le_hausdorffDist_of_mem hy
    (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨y, hy⟩ hne
      (isBounded_convexHull.2 hA.isBounded) hA.isBounded)

/-- Meyer's conjecture is true. -/
theorem solution : Statement := by
  intro A hA hconv
  have hne : A.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    exact hconv convex_empty
  have hd : 0 ≤ d A := Metric.hausdorffDist_nonneg
  refine Metric.hausdorffDist_le_of_mem_dist (by positivity)
    (fun y hy => ⟨y, subset_convexHull ℝ _ hy, by simpa using hd⟩) ?_
  intro x hx
  have hx' : x ∈ convexHull ℝ A := by
    refine convexHull_min ?_ (convex_convexHull ℝ A) hx
    rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    have := (convex_convexHull ℝ A) (subset_convexHull ℝ A ha) (subset_convexHull ℝ A hb)
      (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    simpa [smul_add] using this
  obtain ⟨a, ha, b, hb, h⟩ := core hA (near hA hne) hx'
  refine ⟨(1 / 2 : ℝ) • (a + b), Set.smul_mem_smul_set (Set.add_mem_add ha hb), ?_⟩
  rw [dist_comm, dist_eq_norm,
    show (1 / 2 : ℝ) • (a + b) - x = (1 / 2 : ℝ) • (a + b - (2 : ℝ) • x) by module, norm_smul]
  norm_num
  linarith

end Swarm
