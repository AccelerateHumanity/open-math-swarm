import Mathlib

namespace Swarm

open scoped RealInnerProductSpace

/-- Euclidean three-space. -/
abbrev E := EuclideanSpace ℝ (Fin 3)


/-! ### Norms on `E` and the optimal position -/

/-- `g` is a norm on `E` (as a bare function). -/
structure Nrm (g : E → ℝ) : Prop where
  cont : Continuous g
  add : ∀ x y, g (x + y) ≤ g x + g y
  smul : ∀ (t : ℝ) x, g (t • x) = |t| * g x
  pos : ∀ x, x ≠ 0 → 0 < g x

lemma Nrm.zero {g : E → ℝ} (h : Nrm g) : g 0 = 0 := by
  have := h.smul 0 0; simpa using this

lemma Nrm.nonneg {g : E → ℝ} (h : Nrm g) (x : E) : 0 ≤ g x := by
  by_cases hx : x = 0
  · rw [hx, h.zero]
  · exact (h.pos x hx).le

lemma Nrm.neg {g : E → ℝ} (h : Nrm g) (x : E) : g (-x) = g x := by
  have := h.smul (-1) x; simpa using this

lemma sphere_ne : (Metric.sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one

/-- Ader's condition. -/
lemma ader {g : E → ℝ} (hg : Nrm g) {d : ℝ} (hd : 0 < d) (h : ∀ x, g x ≤ ‖x‖ ∧ ‖x‖ ≤ d * g x)
    (hopt : ∀ (T' : E →L[ℝ] E) (r : ℝ), (∀ x, g x ≤ ‖T' x‖ ∧ ‖T' x‖ ≤ r * g x) → d ≤ r)
    (A : E →L[ℝ] E) : ∃ y z : E, ‖y‖ = 1 ∧ d * g y = 1 ∧ ‖z‖ = 1 ∧ g z = 1 ∧ ⟪z, A z⟫ ≤ ⟪y, A y⟫ := by
  have hS := isCompact_sphere (0 : E) 1
  have hne : ∀ x ∈ Metric.sphere (0 : E) 1, x ≠ 0 := by rintro x hx rfl; simp at hx
  have step : ∀ t : ℝ, ∃ p ∈ Metric.sphere (0 : E) 1 ×ˢ Metric.sphere (0 : E) 1,
      d * ‖p.2 + t • A p.2‖ * g p.1 ≤ ‖p.1 + t • A p.1‖ * g p.2 := by
    intro t
    have cq : ContinuousOn (fun x : E => ‖x + t • A x‖ / g x) (Metric.sphere (0 : E) 1) := by
      have c1 : Continuous fun x : E => ‖x + t • A x‖ :=
        (continuous_id.add (A.continuous.const_smul t)).norm
      refine ContinuousOn.div c1.continuousOn hg.cont.continuousOn fun x hx => (hg.pos x (hne x hx)).ne'
    obtain ⟨y, hy, hymax⟩ := hS.exists_isMaxOn sphere_ne cq
    obtain ⟨z, hz, hzmin⟩ := hS.exists_isMinOn sphere_ne cq
    have gy := hg.pos y (hne y hy)
    have gz := hg.pos z (hne z hz)
    refine ⟨(y, z), ⟨hy, hz⟩, ?_⟩
    by_contra hcon
    push Not at hcon
    simp only at hcon
    set M := ‖y + t • A y‖ / g y with hM
    set m := ‖z + t • A z‖ / g z with hm
    have hMm : M < d * m := by
      rw [hM, hm, mul_div_assoc', div_lt_div_iff₀ gy gz]; exact hcon
    have hM0 : 0 ≤ M := by positivity
    have hm0 : 0 < m := by
      by_contra h0
      have : m = 0 := le_antisymm (not_lt.1 h0) (by positivity)
      rw [this] at hMm; linarith
    have bd : ∀ x : E, m * g x ≤ ‖x + t • A x‖ ∧ ‖x + t • A x‖ ≤ M * g x := by
      intro x
      by_cases hx : x = 0
      · simp [hx, hg.zero]
      have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx'.ne']
      have a1 : m ≤ _ := hzmin hu
      have a2 : _ ≤ M := hymax hu
      have e : ‖‖x‖⁻¹ • x + t • A (‖x‖⁻¹ • x)‖ / g (‖x‖⁻¹ • x) = ‖x + t • A x‖ / g x := by
        have : ‖x‖⁻¹ • x + t • A (‖x‖⁻¹ • x) = ‖x‖⁻¹ • (x + t • A x) := by
          rw [map_smul, smul_add, smul_comm t]
        rw [this, norm_smul, hg.smul, norm_inv, norm_norm, abs_of_pos (inv_pos.2 hx'),
          mul_div_mul_left _ _ (inv_pos.2 hx').ne']
      simp only [e] at a1 a2
      exact ⟨(le_div_iff₀ (hg.pos x hx)).1 a1, (div_le_iff₀ (hg.pos x hx)).1 a2⟩
    have := hopt (m⁻¹ • (ContinuousLinearMap.id ℝ E + t • A)) (M / m) fun x => by
      have e : ‖(m⁻¹ • (ContinuousLinearMap.id ℝ E + t • A)) x‖ = m⁻¹ * ‖x + t • A x‖ := by
        have : (m⁻¹ • (ContinuousLinearMap.id ℝ E + t • A)) x = m⁻¹ • (x + t • A x) := rfl
        rw [this, norm_smul, Real.norm_of_nonneg (inv_pos.2 hm0).le]
      rw [e]
      constructor
      · rw [← div_eq_inv_mul, le_div_iff₀ hm0]; linarith [(bd x).1]
      · rw [← div_eq_inv_mul, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (bd x).2 hm0.le
    rw [le_div_iff₀ hm0] at this
    linarith
  choose p hp hpt using fun n : ℕ => step (1 / ((n : ℝ) + 1))
  obtain ⟨q, hq, φ, hφ, hlim⟩ := (hS.prod hS).tendsto_subseq hp
  have ht : Filter.Tendsto (fun n => 1 / (((φ n : ℕ) : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hall : Filter.Tendsto (fun n => (1 / (((φ n : ℕ) : ℝ) + 1), p (φ n))) Filter.atTop
      (nhds ((0 : ℝ), q)) := ht.prodMk_nhds hlim
  have hy1 : ‖q.1‖ = 1 := mem_sphere_zero_iff_norm.1 hq.1
  have hz1 : ‖q.2‖ = 1 := mem_sphere_zero_iff_norm.1 hq.2
  have lim1 : d * ‖q.2 + (0:ℝ) • A q.2‖ * g q.1 ≤ ‖q.1 + (0:ℝ) • A q.1‖ * g q.2 := by
    have c1 : Continuous fun w : ℝ × (E × E) => d * ‖w.2.2 + w.1 • A w.2.2‖ * g w.2.1 :=
      (continuous_const.mul ((continuous_snd.snd).add
        (continuous_fst.smul (A.continuous.comp continuous_snd.snd))).norm).mul
        (hg.cont.comp continuous_snd.fst)
    have c2 : Continuous fun w : ℝ × (E × E) => ‖w.2.1 + w.1 • A w.2.1‖ * g w.2.2 :=
      (((continuous_snd.fst).add
        (continuous_fst.smul (A.continuous.comp continuous_snd.fst))).norm).mul
        (hg.cont.comp continuous_snd.snd)
    have l1 := (c1.tendsto ((0 : ℝ), q)).comp hall
    have l2 := (c2.tendsto ((0 : ℝ), q)).comp hall
    refine le_of_tendsto_of_tendsto l1 l2 (Filter.Eventually.of_forall fun n => ?_)
    have := hpt (φ n)
    simpa only [Function.comp_apply] using this
  simp only [zero_smul, add_zero, hy1, hz1, one_mul, mul_one] at lim1
  have u1 := (h q.1).2
  have u2 := (h q.2).1
  rw [hy1] at u1
  rw [hz1] at u2
  refine ⟨q.1, q.2, hy1, by linarith, hz1, by linarith, ?_⟩
  have fin : ∀ n, 2 * ⟪(p (φ n)).2, A (p (φ n)).2⟫ + (1 / (((φ n : ℕ) : ℝ) + 1)) * ‖A (p (φ n)).2‖ ^ 2
      ≤ 2 * ⟪(p (φ n)).1, A (p (φ n)).1⟫ + (1 / (((φ n : ℕ) : ℝ) + 1)) * ‖A (p (φ n)).1‖ ^ 2 := by
    intro n
    have hh := hpt (φ n)
    have t0 : 0 < 1 / (((φ n : ℕ) : ℝ) + 1) := by positivity
    generalize 1 / (((φ n : ℕ) : ℝ) + 1) = t at *
    have n1 : ‖(p (φ n)).1‖ = 1 := mem_sphere_zero_iff_norm.1 (hp (φ n)).1
    have n2 : ‖(p (φ n)).2‖ = 1 := mem_sphere_zero_iff_norm.1 (hp (φ n)).2
    generalize (p (φ n)).1 = y at *
    generalize (p (φ n)).2 = z at *
    have v1 := (h y).2
    have v2 := (h z).1
    rw [n1] at v1
    rw [n2] at v2
    have le : ‖z + t • A z‖ ≤ ‖y + t • A y‖ := by
      calc ‖z + t • A z‖ = ‖z + t • A z‖ * 1 := by ring
        _ ≤ ‖z + t • A z‖ * (d * g y) := mul_le_mul_of_nonneg_left v1 (norm_nonneg _)
        _ = d * ‖z + t • A z‖ * g y := by ring
        _ ≤ ‖y + t • A y‖ * g z := hh
        _ ≤ ‖y + t • A y‖ * 1 := mul_le_mul_of_nonneg_left v2 (norm_nonneg _)
        _ = _ := by ring
    have sq := pow_le_pow_left₀ (norm_nonneg _) le 2
    rw [norm_add_sq_real, norm_add_sq_real, n1, n2, norm_smul, norm_smul, inner_smul_right,
      inner_smul_right, Real.norm_of_nonneg t0.le] at sq
    refine le_of_mul_le_mul_left ?_ t0
    nlinarith
  have cc : ∀ f : ℝ × (E × E) → E, Continuous f → Continuous fun w : ℝ × (E × E) =>
      2 * ⟪f w, A (f w)⟫ + w.1 * ‖A (f w)‖ ^ 2 := fun f hf =>
    (continuous_const.mul (hf.inner (A.continuous.comp hf))).add
      (continuous_fst.mul ((A.continuous.comp hf).norm.pow 2))
  have l3 := ((cc (fun w => w.2.2) continuous_snd.snd).tendsto ((0 : ℝ), q)).comp hall
  have l4 := ((cc (fun w => w.2.1) continuous_snd.fst).tendsto ((0 : ℝ), q)).comp hall
  have F := le_of_tendsto_of_tendsto l3 l4 (Filter.Eventually.of_forall fun n => by
    have := fin n
    simpa only [Function.comp_apply] using this)
  simp only [zero_mul, add_zero] at F
  linarith


end Swarm
