import Mathlib

namespace Swarm

open scoped RealInnerProductSpace

/-- Euclidean three-space. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A convex body in `E`: a compact convex set with nonempty interior. -/
def IsConvexBody (K : Set E) : Prop := IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

/-- `K` is centrally symmetric: it is mapped to itself by the reflection in some point `c`. -/
def IsCentrallySymmetric (K : Set E) : Prop := ∃ c : E, ∀ x ∈ K, (2 : ℝ) • c - x ∈ K

/-- The Banach–Mazur distance (Definition 1 of the source): the infimum of all `r > 0` such that
`D ⊆ a(C) ⊆ h(D)` for some invertible affine map `a` and some homothety `h` with ratio `r`
(and arbitrary centre `p`). -/
noncomputable def dBM (C D : Set E) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∃ (a : E ≃ᵃ[ℝ] E) (p : E),
    D ⊆ a '' C ∧ a '' C ⊆ AffineMap.homothety p r '' D}

/-- The Euclidean unit ball `B`. -/
def ball3 : Set E := {x | ‖x‖ ≤ 1}

/-- The octahedron `B_1^3`. -/
def octahedron : Set E := {x | ∑ i, |x i| ≤ 1}

/-- The cube `B_∞^3`. -/
def cube : Set E := {x | ∀ i, |x i| ≤ 1}

/-- Problem 50 of S. Szarek et al., "Banach-Mazur distance and related methods of comparing convex
bodies", arXiv:2611.21947, answered with the linear rate: there is an absolute constant `C` such that for every
centrally symmetric convex body `K` in `ℝ³` and every `ε > 0`, if `d_BM(K, B) ≥ √3 - ε` then
`min {d_BM(K, B_1^3), d_BM(K, B_∞^3)} - 1` is at most `C ε` in absolute value, i.e. is `O(ε)`. -/
def Statement : Prop :=
  ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∀ K : Set E, IsConvexBody K → IsCentrallySymmetric K →
    Real.sqrt 3 - ε ≤ dBM K ball3 →
      |min (dBM K octahedron) (dBM K cube) - 1| ≤ C * ε

set_option maxHeartbeats 2000000 in
lemma core {J : Type*} (s : Finset J) (a : Fin 3 → E) (μ : Fin 3 → ℝ) (b : J → E) (l : J → ℝ)
    (ha : ∀ i, ‖a i‖ = 1) (hμ : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1)
    (hl : ∀ j ∈ s, 0 ≤ l j) (hl1 : ∑ j ∈ s, l j = 1)
    (Q : ∀ u v : E, ∑ i, μ i * (⟪u, a i⟫ * ⟪v, a i⟫) = ∑ j ∈ s, l j * (⟪u, b j⟫ * ⟪v, b j⟫))
    (d : ℝ) (hd : 0 < d) (hab : ∀ i, ∀ j ∈ s, |d * ⟪a i, b j⟫| ≤ 1) :
    d ^ 2 ≤ 3 ∧ ∀ κ, 0 < κ → κ ≤ 1/10000 → 3 ≤ d ^ 2 * (1 + 3 * κ) →
      ∀ t : Fin 3 → ℝ, ∃ j ∈ s, (1 - 100 * κ) * ∑ i, |t i| ≤ |∑ i, t i * (d * ⟪a i, b j⟫)| := by
  sorry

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

lemma exists_opt {g : E → ℝ} (hg : Nrm g) : ∃ (T : E →L[ℝ] E) (d : ℝ),
    (∀ x, g x ≤ ‖T x‖ ∧ ‖T x‖ ≤ d * g x) ∧
    ∀ (T' : E →L[ℝ] E) (r : ℝ), (∀ x, g x ≤ ‖T' x‖ ∧ ‖T' x‖ ≤ r * g x) → d ≤ r := by
  obtain ⟨m, hm, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn sphere_ne hg.cont.continuousOn
  obtain ⟨M, hM, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn sphere_ne hg.cont.continuousOn
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hM0 : M ≠ 0 := by rintro rfl; simp at hM
  have gm := hg.pos m hm0
  have gM := hg.pos M hM0
  have scale : ∀ x : E, x ≠ 0 → ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := fun x hx => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  have geq : ∀ x : E, x ≠ 0 → g x = ‖x‖ * g (‖x‖⁻¹ • x) := fun x hx => by
    rw [hg.smul, abs_of_nonneg (by positivity), ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_mul]
  have lo : ∀ x, g m * ‖x‖ ≤ g x := fun x => by
    by_cases hx : x = 0
    · simp [hx, hg.zero]
    · rw [geq x hx, mul_comm]
      exact mul_le_mul_of_nonneg_left (hmin (scale x hx)) (norm_nonneg x)
  have hi : ∀ x, g x ≤ g M * ‖x‖ := fun x => by
    by_cases hx : x = 0
    · simp [hx, hg.zero]
    · rw [geq x hx, mul_comm]
      exact mul_le_mul_of_nonneg_right (hmax (scale x hx)) (norm_nonneg x)
  set r0 := g M / g m with hr0
  have hr0' : 0 ≤ r0 := by positivity
  set P : Set ((E →L[ℝ] E) × ℝ) :=
    {p | (∀ x, g x ≤ ‖p.1 x‖ ∧ ‖p.1 x‖ ≤ p.2 * g x) ∧ 0 ≤ p.2 ∧ p.2 ≤ r0} with hP
  have hPc : IsClosed P := by
    have c1 : ∀ x : E, Continuous fun p : (E →L[ℝ] E) × ℝ => ‖p.1 x‖ := fun x => by fun_prop
    have c2 : ∀ x : E, Continuous fun p : (E →L[ℝ] E) × ℝ => p.2 * g x := fun x => by fun_prop
    have : P = (⋂ x, ({p | g x ≤ ‖p.1 x‖} ∩ {p | ‖p.1 x‖ ≤ p.2 * g x})) ∩
        ({p | 0 ≤ p.2} ∩ {p | p.2 ≤ r0}) := by
      ext p; simp [hP]
    rw [this]
    refine (isClosed_iInter fun x => (isClosed_le continuous_const (c1 x)).inter
      (isClosed_le (c1 x) (c2 x))).inter ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  have : ProperSpace (E →L[ℝ] E) := FiniteDimensional.proper ℝ _
  have hPk : IsCompact P := by
    refine ((isCompact_closedBall (0 : E →L[ℝ] E) (r0 * g M)).prod (isCompact_Icc (a := (0:ℝ)) (b := r0))).of_isClosed_subset hPc ?_
    rintro ⟨T, r⟩ ⟨h1, h2, h3⟩
    refine ⟨?_, h2, h3⟩
    rw [mem_closedBall_zero_iff]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    calc ‖T x‖ ≤ r * g x := (h1 x).2
      _ ≤ r0 * (g M * ‖x‖) := mul_le_mul h3 (hi x) (hg.nonneg x) hr0'
      _ = _ := by ring
  have hPn : P.Nonempty := by
    refine ⟨((g M) • ContinuousLinearMap.id ℝ E, r0), fun x => ?_, hr0', le_rfl⟩
    have : ‖((g M) • ContinuousLinearMap.id ℝ E) x‖ = g M * ‖x‖ := by
      simp [norm_smul, abs_of_pos gM]
    simp only [this]
    refine ⟨hi x, ?_⟩
    rw [hr0, div_mul_eq_mul_div, le_div_iff₀ gm]
    nlinarith [lo x]
  obtain ⟨⟨T, d⟩, ⟨hT1, hT2, hT3⟩, hT⟩ := hPk.exists_isMinOn hPn continuous_snd.continuousOn
  refine ⟨T, d, hT1, fun T' r h => ?_⟩
  by_cases hr : r ≤ r0
  · have : 0 ≤ r := by
      have := (h m).1.trans (h m).2
      nlinarith
    exact hT (show (T', r) ∈ P from ⟨h, this, hr⟩)
  · exact hT3.trans (not_le.1 hr).le

set_option maxHeartbeats 2000000 in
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
    exact le_of_tendsto_of_tendsto' ((c1.tendsto _).comp hall) ((c2.tendsto _).comp hall)
      fun n => hpt (φ n)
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
  have F := le_of_tendsto_of_tendsto'
    (((cc (fun w => w.2.2) continuous_snd.snd).tendsto _).comp hall)
    (((cc (fun w => w.2.1) continuous_snd.fst).tendsto _).comp hall) fin
  simp only [zero_mul, add_zero] at F
  linarith

lemma contact {g : E → ℝ} (hg : Nrm g) (h : ∀ x, g x ≤ ‖x‖) {z : E} (hz : ‖z‖ = 1) (hz1 : g z = 1)
    (x : E) : |⟪z, x⟫| ≤ g x := by
  have key : ∀ x : E, ⟪z, x⟫ ≤ g x := by
    intro x
    by_contra hcon
    push Not at hcon
    have gx := hg.nonneg x
    set δ := ⟪z, x⟫ - g x with hδ
    have hδ0 : 0 < δ := by linarith
    set s := min (1 / (g x + 1)) (δ / (‖x‖ ^ 2 + 1)) with hs
    have hs0 : 0 < s := lt_min (by positivity) (by positivity)
    have s1 : s * (g x + 1) ≤ 1 := by
      have := min_le_left (1 / (g x + 1)) (δ / (‖x‖ ^ 2 + 1))
      rwa [← hs, le_div_iff₀ (by positivity)] at this
    have s2 : s * (‖x‖ ^ 2 + 1) ≤ δ := by
      have := min_le_right (1 / (g x + 1)) (δ / (‖x‖ ^ 2 + 1))
      rwa [← hs, le_div_iff₀ (by positivity)] at this
    have a : 1 ≤ ‖z - s • x‖ + s * g x := by
      calc 1 = g ((z - s • x) + s • x) := by rw [sub_add_cancel, hz1]
        _ ≤ g (z - s • x) + g (s • x) := hg.add _ _
        _ ≤ _ := by rw [hg.smul, abs_of_pos hs0]; linarith [h (z - s • x)]
    have b := pow_le_pow_left₀ (show 0 ≤ 1 - s * g x by linarith) (show 1 - s * g x ≤ ‖z - s • x‖ by linarith) 2
    rw [norm_sub_sq_real, hz, inner_smul_right, norm_smul, Real.norm_of_nonneg hs0.le] at b
    have c : s * (2 * δ) ≤ s * (s * ‖x‖ ^ 2) := by nlinarith [sq_nonneg (s * g x)]
    have := le_of_mul_le_mul_left c hs0
    linarith
  rw [abs_le]
  constructor
  · have := key (-x)
    rw [hg.neg, inner_neg_right] at this
    linarith
  · exact key x

/-! ### The decomposition on few contact points -/

/-- the quadratic coordinates of a point -/
def quad (x : E) : Fin 6 → ℝ := ![x 0 * x 0, x 1 * x 1, x 2 * x 2, x 0 * x 1, x 0 * x 2, x 1 * x 2]

lemma quad_cont : Continuous quad := by
  unfold quad
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

/-- linear functional computing `⟪u,x⟫⟪v,x⟫` from `quad x` -/
def lf (u v : E) : (Fin 6 → ℝ) →ₗ[ℝ] ℝ :=
  (u 0 * v 0) • LinearMap.proj 0 + (u 1 * v 1) • LinearMap.proj 1 + (u 2 * v 2) • LinearMap.proj 2
  + (u 0 * v 1 + u 1 * v 0) • LinearMap.proj 3 + (u 0 * v 2 + u 2 * v 0) • LinearMap.proj 4
  + (u 1 * v 2 + u 2 * v 1) • LinearMap.proj 5

lemma inner3 (u v : E) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

lemma lf_quad (u v x : E) : lf u v (quad x) = ⟪u, x⟫ * ⟪v, x⟫ := by
  rw [inner3, inner3]
  simp [lf, quad]
  ring

/-- the trace functional -/
def tr6 : (Fin 6 → ℝ) →ₗ[ℝ] ℝ :=
  (1 : ℝ) • LinearMap.proj 0 + (1 : ℝ) • LinearMap.proj 1 + (1 : ℝ) • LinearMap.proj 2

lemma tr6_quad (x : E) : tr6 (quad x) = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner3]
  simp [tr6, quad]

/-- every linear functional of `quad` is a quadratic form -/
lemma exists_form (f : (Fin 6 → ℝ) →ₗ[ℝ] ℝ) : ∃ A : E →L[ℝ] E, ∀ x, ⟪x, A x⟫ = f (quad x) := by
  set c : Fin 6 → ℝ := fun i => f (Pi.single i 1) with hc
  let L : E →ₗ[ℝ] E :=
    { toFun := fun x => !₂[c 0 * x 0 + c 3 * x 1 + c 4 * x 2, c 1 * x 1 + c 5 * x 2, c 2 * x 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp <;> ring }
  refine ⟨LinearMap.toContinuousLinearMap L, fun x => ?_⟩
  have : f (quad x) = ∑ i, quad x i * c i := by
    conv_lhs => rw [pi_eq_sum_univ' (quad x)]
    simp [map_sum, hc]
  rw [this, inner3]
  simp [Fin.sum_univ_succ, quad, L]
  ring

lemma pad {ι : Type} (s : Finset ι) (hs : s.card ≤ 3) (p : ι → E) (w : ι → ℝ) (Y : Set E)
    (hp : ∀ i ∈ s, p i ∈ Y) (hw : ∀ i ∈ s, 0 ≤ w i) (y0 : E) (hy0 : y0 ∈ Y) :
    ∃ (a : Fin 3 → E) (μ : Fin 3 → ℝ), (∀ i, a i ∈ Y) ∧ (∀ i, 0 ≤ μ i) ∧
      ∀ F : E → ℝ, ∑ i, μ i * F (a i) = ∑ j ∈ s, w j * F (p j) := by
  classical
  have : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  rcases this with h | h | h | h
  · rw [Finset.card_eq_zero] at h
    subst h
    exact ⟨fun _ => y0, fun _ => 0, fun _ => hy0, fun _ => le_rfl, fun F => by simp⟩
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h
    refine ⟨![p x, y0, y0], ![w x, 0, 0], ?_, ?_, fun F => by simp [Fin.sum_univ_three]⟩
    · intro i; fin_cases i <;> simp [hy0, hp x]
    · intro i; fin_cases i <;> simp [hw x]
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 h
    refine ⟨![p x, p y, y0], ![w x, w y, 0], ?_, ?_, fun F => by simp [Fin.sum_univ_three, hxy]⟩
    · intro i; fin_cases i <;> simp [hy0, hp x, hp y]
    · intro i; fin_cases i <;> simp [hw x, hw y]
  · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 h
    refine ⟨![p x, p y, p z], ![w x, w y, w z], ?_, ?_, fun F => by
      simp [Fin.sum_univ_three, hxy, hxz, hyz]; ring⟩
    · intro i; fin_cases i <;> simp [hp x, hp y, hp z]
    · intro i; fin_cases i <;> simp [hw x, hw y, hw z]

lemma hull_compact {C : Set (Fin 6 → ℝ)} (hC : IsCompact C) : IsCompact (convexHull ℝ C) := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | ⟨c0, hc0⟩
  · simp
  have himg : convexHull ℝ C = (fun p : (Fin 7 → ℝ) × (Fin 7 → (Fin 6 → ℝ)) => ∑ k, p.1 k • p.2 k) ''
      (stdSimplex ℝ (Fin 7) ×ˢ Set.univ.pi fun _ => C) := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨ι, _, q, w, hq, haff, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hcard : Fintype.card ι ≤ Fintype.card (Fin 7) := by
        have := haff.card_le_finrank_succ
        have h6 : Module.finrank ℝ (vectorSpan ℝ (Set.range q)) ≤ 6 := by
          have := Submodule.finrank_le (vectorSpan ℝ (Set.range q))
          simpa using this
        rw [Fintype.card_fin]
        omega
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
      have ne : ∀ k, k ∉ Set.range e → Function.extend e w 0 k = 0 := fun k hk =>
        Function.extend_apply' _ _ _ (by simpa using hk)
      refine ⟨(Function.extend e w 0, Function.extend e q fun _ => c0), ⟨⟨fun k => ?_, ?_⟩, fun k _ => ?_⟩, ?_⟩
      · by_cases hk : k ∈ Set.range e
        · obtain ⟨i, rfl⟩ := hk
          simp only [e.injective.extend_apply]; exact (hw i).le
        · simp only [ne k hk]; exact le_rfl
      · rw [← hw1]
        exact (Fintype.sum_of_injective e e.injective _ _ ne fun i => (e.injective.extend_apply _ _ _).symm).symm
      · by_cases hk : k ∈ Set.range e
        · obtain ⟨i, rfl⟩ := hk
          simp only [e.injective.extend_apply]; exact hq ⟨i, rfl⟩
        · have : Function.extend e q (fun _ => c0) k = c0 := Function.extend_apply' _ _ _ (by simpa using hk)
          change Function.extend e q (fun _ => c0) k ∈ C
          rw [this]; exact hc0
      · rw [← hsum]
        refine (Fintype.sum_of_injective e e.injective _ _ (fun k hk => ?_) fun i => ?_).symm
        · simp only [ne k hk, zero_smul]
        · simp only [e.injective.extend_apply]
    · rintro _ ⟨⟨w, q⟩, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      exact (convex_convexHull ℝ C).sum_mem (fun k _ => h1 k) h2
        fun k _ => subset_convexHull ℝ C (h3 k (Set.mem_univ k))
  rw [himg]
  exact ((isCompact_stdSimplex ℝ (Fin 7)).prod (isCompact_univ_pi fun _ => hC)).image (by fun_prop)

lemma decomp (Y Z : Set E) (hY : IsCompact Y) (hZ : IsCompact Z) (hY1 : ∀ y ∈ Y, ‖y‖ = 1)
    (hZ1 : ∀ z ∈ Z, ‖z‖ = 1)
    (H : ∀ A : E →L[ℝ] E, ∃ y ∈ Y, ∃ z ∈ Z, ⟪z, A z⟫ ≤ ⟪y, A y⟫) :
    ∃ (ι : Type) (S T : Finset ι) (p : ι → E) (w : ι → ℝ), (S.card ≤ 3 ∨ T.card ≤ 3) ∧
      (∀ i ∈ S, p i ∈ Y) ∧ (∀ i ∈ T, p i ∈ Z) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i ∈ S, w i = 1 ∧ ∑ i ∈ T, w i = 1 ∧
      ∀ u v : E, ∑ i ∈ S, w i * (⟪u, p i⟫ * ⟪v, p i⟫) = ∑ i ∈ T, w i * (⟪u, p i⟫ * ⟪v, p i⟫) := by
  classical
  have hcomp : IsCompact (convexHull ℝ (quad '' Y ∪ (fun x => -quad x) '' Z)) :=
    hull_compact ((hY.image quad_cont).union (hZ.image quad_cont.neg))
  have h0 : (0 : Fin 6 → ℝ) ∈ convexHull ℝ (quad '' Y ∪ (fun x => -quad x) '' Z) := by
    by_contra hn
    obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hcomp.isClosed hn
    rw [map_zero] at hu
    obtain ⟨A, hA⟩ := exists_form (-(f : (Fin 6 → ℝ) →ₗ[ℝ] ℝ))
    obtain ⟨y, hy, z, hz, hyz⟩ := H A
    rw [hA, hA] at hyz
    have h1 := hf (quad y) (subset_convexHull ℝ _ (Or.inl ⟨y, hy, rfl⟩))
    have h2 := hf (-quad z) (subset_convexHull ℝ _ (Or.inr ⟨z, hz, rfl⟩))
    rw [map_neg] at h2
    simp at hyz
    linarith
  obtain ⟨ι, _, q, w, hq, haff, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull h0
  have hcard : Fintype.card ι ≤ 7 := by
    have := haff.card_le_finrank_succ
    have h6 : Module.finrank ℝ (vectorSpan ℝ (Set.range q)) ≤ 6 := by
      have := Submodule.finrank_le (vectorSpan ℝ (Set.range q))
      simpa using this
    omega
  have hch : ∀ i, ∃ x : E, (q i ∈ quad '' Y → x ∈ Y ∧ quad x = q i) ∧
      (q i ∉ quad '' Y → x ∈ Z ∧ quad x = - q i) := by
    intro i
    by_cases hi : q i ∈ quad '' Y
    · obtain ⟨x, hx, hx2⟩ := hi
      exact ⟨x, fun _ => ⟨hx, hx2⟩, fun h => absurd ⟨x, hx, hx2⟩ h⟩
    · rcases hq ⟨i, rfl⟩ with h | ⟨x, hx, hx2⟩
      · exact absurd h hi
      · exact ⟨x, fun h => absurd h hi, fun _ => ⟨hx, by rw [← hx2]; simp⟩⟩
  choose p hp1 hp2 using hch
  set S := Finset.univ.filter fun i => q i ∈ quad '' Y with hS
  set T := Finset.univ.filter fun i => q i ∉ quad '' Y with hT
  have split : ∀ f : (Fin 6 → ℝ) →ₗ[ℝ] ℝ, ∑ i ∈ S, w i * f (quad (p i)) = ∑ i ∈ T, w i * f (quad (p i)) := by
    intro f
    have e := congrArg f hsum
    rw [map_sum, map_zero, ← Finset.sum_filter_add_sum_filter_not Finset.univ fun i => q i ∈ quad '' Y] at e
    have e1 : ∑ i ∈ S, f (w i • q i) = ∑ i ∈ S, w i * f (quad (p i)) :=
      Finset.sum_congr rfl fun i hi => by
        rw [(hp1 i (Finset.mem_filter.1 hi).2).2, map_smul, smul_eq_mul]
    have e2 : ∑ i ∈ T, f (w i • q i) = - ∑ i ∈ T, w i * f (quad (p i)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi => by
        rw [(hp2 i (Finset.mem_filter.1 hi).2).2, map_smul, smul_eq_mul, map_neg]; ring
    rw [e1, e2] at e
    linarith
  have hpS : ∀ i ∈ S, p i ∈ Y := fun i hi => (hp1 i (Finset.mem_filter.1 hi).2).1
  have hpT : ∀ i ∈ T, p i ∈ Z := fun i hi => (hp2 i (Finset.mem_filter.1 hi).2).1
  have trS : ∑ i ∈ S, w i * tr6 (quad (p i)) = ∑ i ∈ S, w i :=
    Finset.sum_congr rfl fun i hi => by rw [tr6_quad, hY1 _ (hpS i hi)]; ring
  have trT : ∑ i ∈ T, w i * tr6 (quad (p i)) = ∑ i ∈ T, w i :=
    Finset.sum_congr rfl fun i hi => by rw [tr6_quad, hZ1 _ (hpT i hi)]; ring
  have wST : ∑ i ∈ S, w i = ∑ i ∈ T, w i := by rw [← trS, ← trT, split]
  have wsum : ∑ i ∈ S, w i + ∑ i ∈ T, w i = 1 := by
    rw [← hw1]; exact Finset.sum_filter_add_sum_filter_not _ _ _
  have cardST : S.card + T.card ≤ 7 := by
    have : S.card + T.card = (Finset.univ : Finset ι).card :=
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι)) (fun i => q i ∈ quad '' Y)
    rw [Finset.card_univ] at this
    omega
  refine ⟨ι, S, T, p, fun i => 2 * w i, by omega, hpS, hpT, fun i => by linarith [hw i], ?_, ?_, ?_⟩
  · rw [← Finset.mul_sum]; linarith
  · rw [← Finset.mul_sum]; linarith
  · intro u v
    have := split (lf u v)
    simp only [lf_quad] at this
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [this]

lemma main_norm {g : E → ℝ} (hg : Nrm g) {d : ℝ} (hd : 0 < d) (h : ∀ x, g x ≤ ‖x‖ ∧ ‖x‖ ≤ d * g x)
    (hopt : ∀ (T' : E →L[ℝ] E) (r : ℝ), (∀ x, g x ≤ ‖T' x‖ ∧ ‖T' x‖ ≤ r * g x) → d ≤ r) :
    d ^ 2 ≤ 3 ∧ ∀ κ, 0 < κ → κ ≤ 1/10000 → 3 ≤ d ^ 2 * (1 + 3 * κ) →
      (∃ z : Fin 3 → E, (∀ i x, |⟪z i, x⟫| ≤ g x) ∧ ∀ t : Fin 3 → ℝ, ∃ q, g q ≤ 1 ∧
        (1 - 100 * κ) * ∑ i, |t i| ≤ |∑ i, t i * ⟪z i, q⟫|) ∨
      (∃ y : Fin 3 → E, (∀ i, g (y i) ≤ 1) ∧ ∀ t : Fin 3 → ℝ,
        (1 - 100 * κ) * ∑ i, |t i| ≤ g (∑ i, t i • y i)) := by
  set Y : Set E := {y | ‖y‖ = 1 ∧ d * g y = 1} with hYdef
  set Z : Set E := {z | ‖z‖ = 1 ∧ g z = 1} with hZdef
  have hY : IsCompact Y := by
    refine (isCompact_sphere (0 : E) 1).of_isClosed_subset ?_ fun y hy => mem_sphere_zero_iff_norm.2 hy.1
    exact (isClosed_eq continuous_norm continuous_const).inter
      (isClosed_eq (continuous_const.mul hg.cont) continuous_const)
  have hZ : IsCompact Z := by
    refine (isCompact_sphere (0 : E) 1).of_isClosed_subset ?_ fun y hy => mem_sphere_zero_iff_norm.2 hy.1
    exact (isClosed_eq continuous_norm continuous_const).inter (isClosed_eq hg.cont continuous_const)
  have cz : ∀ z ∈ Z, ∀ x, |⟪z, x⟫| ≤ g x := fun z hz x => contact hg (fun x => (h x).1) hz.1 hz.2 x
  have cyz : ∀ y ∈ Y, ∀ z ∈ Z, |d * ⟪z, y⟫| ≤ 1 := fun y hy z hz => by
    rw [abs_mul, abs_of_pos hd, ← hy.2]
    exact mul_le_mul_of_nonneg_left (cz z hz y) hd.le
  have A0 := ader hg hd h hopt
  obtain ⟨y0, z0, hy0, hy0', hz0, hz0', -⟩ := A0 0
  obtain ⟨ι, S, T, p, w, hcard, hpS, hpT, hw, hwS, hwT, hQ⟩ := decomp Y Z hY hZ (fun y hy => hy.1)
    (fun z hz => hz.1) fun A => by
      obtain ⟨y, z, h1, h2, h3, h4, h5⟩ := A0 A
      exact ⟨y, ⟨h1, h2⟩, z, ⟨h3, h4⟩, h5⟩
  rcases hcard with hc | hc
  · obtain ⟨a, μ, haY, hμ, hF⟩ := pad S hc p w Y hpS (fun i _ => hw i) y0 ⟨hy0, hy0'⟩
    obtain ⟨c1, c2⟩ := core T a μ p w (fun i => (haY i).1) hμ
      (by have := hF fun _ => 1; simpa [hwS] using this) (fun i _ => hw i) hwT
      (fun u v => by rw [← hQ, hF fun x => ⟪u, x⟫ * ⟪v, x⟫]) d hd
      (fun i j hj => by rw [real_inner_comm]; exact cyz _ (haY i) _ (hpT j hj))
    refine ⟨c1, fun κ h1 h2 h3 => Or.inr ⟨fun i => d • a i, fun i => ?_, fun t => ?_⟩⟩
    · rw [hg.smul, abs_of_pos hd, (haY i).2]
    · obtain ⟨j, hj, hj2⟩ := c2 κ h1 h2 h3 t
      refine hj2.trans ?_
      have := cz (p j) (hpT j hj) (∑ i, t i • d • a i)
      convert this using 2
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_right, inner_smul_right, real_inner_comm]
  · obtain ⟨a, μ, haY, hμ, hF⟩ := pad T hc p w Z hpT (fun i _ => hw i) z0 ⟨hz0, hz0'⟩
    obtain ⟨c1, c2⟩ := core S a μ p w (fun i => (haY i).1) hμ
      (by have := hF fun _ => 1; simpa [hwT] using this) (fun i _ => hw i) hwS
      (fun u v => by rw [hQ, hF fun x => ⟪u, x⟫ * ⟪v, x⟫]) d hd
      (fun i j hj => cyz _ (hpS j hj) _ (haY i))
    refine ⟨c1, fun κ h1 h2 h3 => Or.inl ⟨a, fun i => cz _ (haY i), fun t => ?_⟩⟩
    obtain ⟨j, hj, hj2⟩ := c2 κ h1 h2 h3 t
    refine ⟨d • p j, ?_, ?_⟩
    · rw [hg.smul, abs_of_pos hd, (hpS j hj).2]
    · simpa only [inner_smul_right] using hj2

end Swarm
