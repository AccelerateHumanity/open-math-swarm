import Mathlib

namespace Swarm

open Set
open scoped RealInnerProductSpace ENNReal

/-- `n`-dimensional Euclidean space `R^n`. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- A convex body in `R^n`: a compact convex set with non-empty interior. -/
structure IsBody {n : ℕ} (K : Set (Euc n)) : Prop where
  convex : Convex ℝ K
  compact : IsCompact K
  interior_nonempty : (interior K).Nonempty

/-- The Banach-Mazur distance of the paper (Definition 1): the infimum of the positive `r` such that
`D ⊆ a(C) ⊆ h(D)` for an affine bijection `a` of `R^n` and a homothety `h` of ratio `r`
(with an arbitrary centre `p`). It is valued in `[0, ∞]`. -/
noncomputable def dBM {n : ℕ} (C D : Set (Euc n)) : ℝ≥0∞ :=
  sInf {t : ℝ≥0∞ | ∃ r : ℝ, t = ENNReal.ofReal r ∧ 0 < r ∧
    ∃ (a : Euc n ≃ᵃ[ℝ] Euc n) (p : Euc n),
      D ⊆ a '' C ∧ a '' C ⊆ AffineMap.homothety p r '' D}

/-- arXiv:2611.21947, Problem 8 (i), in the affirmative form: for every `n ≥ 3` there are convex
bodies `K`, `L` in `R^n` whose Banach-Mazur distance is strictly larger than `n`. -/
def Statement : Prop := ∀ n : ℕ, 3 ≤ n →
  ∃ K L : Set (Euc n), IsBody K ∧ IsBody L ∧ (n : ℝ≥0∞) < dBM K L

/-- Barycentric coordinates of the standard simplex, indexed by `Option (Fin n)`. -/
noncomputable def bary {n : ℕ} : Option (Fin n) → Euc n → ℝ
  | none, x => 1 - ∑ i, x i
  | some i, x => x i

/-- The vertices of the standard simplex. -/
noncomputable def vert {n : ℕ} : Option (Fin n) → Euc n
  | none => 0
  | some i => EuclideanSpace.single i 1

/-- The standard simplex. -/
def simplex (n : ℕ) : Set (Euc n) := {x | ∀ i, 0 ≤ bary i x}

theorem sum_bary {n : ℕ} (x : Euc n) : ∑ i, bary i x = 1 := by
  simp [Fintype.sum_option, bary]

theorem bary_vert {n : ℕ} (i j : Option (Fin n)) : bary i (vert j) = if i = j then 1 else 0 := by
  rcases i with _ | i <;> rcases j with _ | j <;> simp [bary, vert]

theorem bary_comb {n : ℕ} (i : Option (Fin n)) (x y : Euc n) (r : ℝ) :
    bary i (AffineMap.homothety x r y) = (1 - r) * bary i x + r * bary i y := by
  rcases i with _ | i
  · have e : ∑ j, (AffineMap.homothety x r y) j = r * (∑ j, y j - ∑ j, x j) + ∑ j, x j := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp [AffineMap.homothety_apply]
    simp only [bary]
    rw [e]
    ring
  · simp [bary, AffineMap.homothety_apply]; ring

/-- Linear part of the barycentric coordinates. -/
noncomputable def baryL {n : ℕ} : Option (Fin n) → (Euc n →ₗ[ℝ] ℝ)
  | none => -∑ i, (EuclideanSpace.proj i : Euc n →L[ℝ] ℝ).toLinearMap
  | some i => (EuclideanSpace.proj i : Euc n →L[ℝ] ℝ).toLinearMap

theorem bary_sub {n : ℕ} (i : Option (Fin n)) (x y : Euc n) :
    bary i x - bary i y = baryL i (x - y) := by
  rcases i with _ | i
  · simp [bary, baryL, Finset.sum_sub_distrib]
  · simp [bary, baryL]

theorem simplex_body (n : ℕ) : IsBody (simplex n) := by
  have hc : ∀ i : Option (Fin n), Continuous (bary i : Euc n → ℝ) := by
    intro i; rcases i with _ | i <;> simp only [bary] <;> fun_prop
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab i
    have h := bary_comb i x y b
    have e : AffineMap.homothety x b y = a • x + b • y := by
      obtain rfl : a = 1 - b := by linarith
      rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
      module
    rw [e] at h
    rw [h]
    have := hx i; have := hy i
    have : 0 ≤ 1 - b := by linarith
    positivity
  · refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have : simplex n = ⋂ i, {x | 0 ≤ bary i x} := by ext; simp [simplex]
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const (hc i)
    · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨Real.sqrt n, fun x hx => ?_⟩
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
      apply Real.sqrt_le_sqrt
      have h1 : ∀ i : Fin n, ‖x i‖ ^ 2 ≤ 1 := by
        intro i
        have h0 : 0 ≤ x i := hx (some i)
        have hs : x i ≤ ∑ j, x j :=
          Finset.single_le_sum (f := fun j => x j) (fun j _ => hx (some j)) (Finset.mem_univ i)
        have hn : 0 ≤ 1 - ∑ j, x j := hx none
        rw [Real.norm_eq_abs, sq_abs]; nlinarith
      calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => h1 i
        _ = n := by simp
  · refine ⟨WithLp.toLp 2 fun _ => 1 / ((n : ℝ) + 1), ?_⟩
    have ho : IsOpen {x : Euc n | ∀ i, 0 < bary i x} := by
      have : {x : Euc n | ∀ i, 0 < bary i x} = ⋂ i, {x | 0 < bary i x} := by ext; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hc i)
    have hsub : {x : Euc n | ∀ i, 0 < bary i x} ⊆ simplex n := fun x hx i => (hx i).le
    refine interior_maximal hsub ho ?_
    intro i
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rcases i with _ | i
    · simp only [bary, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_one_div, sub_pos, div_lt_one hn]; linarith
    · simp only [bary]; positivity

/-- Reduction (Lemma 1 of the write-up): if every simplex `s` in `C` with gradients `l` satisfies
`∑ h_C(-l_i) ≥ c`, then the distance of `C` to the simplex is at least `c`. -/
theorem dBM_ge {n : ℕ} (C : Set (Euc n)) (c : ℝ)
    (h : ∀ s l : Option (Fin n) → Euc n, (∀ i, s i ∈ C) → ∑ i, l i = 0 →
      (∀ i j k, ⟪l i, s j - s k⟫ = (if i = j then 1 else 0) - (if i = k then 1 else 0)) →
      ∃ v : Option (Fin n) → Euc n, (∀ i, v i ∈ C) ∧ c ≤ ∑ i, ⟪-l i, v i⟫) :
    ENNReal.ofReal c ≤ dBM C (simplex n) := by
  refine le_sInf ?_
  rintro t ⟨r, rfl, hr, a, p, h1, h2⟩
  apply ENNReal.ofReal_le_ofReal
  have hv : ∀ j, (vert j : Euc n) ∈ simplex n := fun j i => by
    rw [bary_vert]; split_ifs <;> norm_num
  choose s hs hsa using fun j => h1 (hv j)
  let F : Option (Fin n) → (Euc n →L[ℝ] ℝ) := fun i =>
    LinearMap.toContinuousLinearMap (baryL i ∘ₗ (a.linear : Euc n →ₗ[ℝ] Euc n))
  let l : Option (Fin n) → Euc n := fun i => (InnerProductSpace.toDual ℝ (Euc n)).symm (F i)
  have hl : ∀ i x y, ⟪l i, x - y⟫ = bary i (a x) - bary i (a y) := by
    intro i x y
    have e : a.linear (x - y) = a x - a y := by
      simpa using a.toAffineMap.linear_apply_vsub x y
    rw [InnerProductSpace.toDual_symm_apply, bary_sub, ← e]; rfl
  have hl0 : ∑ i, l i = 0 := by
    refine ext_inner_right ℝ fun x => ?_
    have := fun i => hl i x 0
    simp only [sub_zero] at this
    rw [sum_inner, inner_zero_left, Finset.sum_congr rfl fun i _ => this i,
      Finset.sum_sub_distrib, sum_bary, sum_bary, sub_self]
  obtain ⟨v, hv, hc⟩ := h s l hs hl0 (by
    intro i j k; rw [hl, hsa, hsa, bary_vert, bary_vert])
  refine hc.trans ?_
  have key : ∀ i, ⟪-l i, v i⟫ ≤ bary i (a 0) - (1 - r) * bary i p := by
    intro i
    obtain ⟨y, hy, hye⟩ := h2 ⟨v i, hv i, rfl⟩
    have e := hl i (v i) 0
    rw [sub_zero, ← hye, bary_comb] at e
    rw [inner_neg_left, e]
    have := mul_nonneg hr.le (hy i)
    linarith
  calc ∑ i, ⟪-l i, v i⟫ ≤ ∑ i, (bary i (a 0) - (1 - r) * bary i p) :=
        Finset.sum_le_sum fun i _ => key i
    _ = r := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_bary, sum_bary]; ring

/-- The closing inequality of the second-order argument (Step 2 of the write-up). -/
theorem second_order {m : ℝ} (hm : 0 < m) (α : ℝ) : ∃ t : ℝ,
    2 * m / (1 + m) ^ 2 ≤ -(1 + m) * t * α - t ^ 2 / 2 - 2 * α - t := by
  refine ⟨-((1 + m) * α + 1), ?_⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ((1 + m) ^ 2 * α + (m - 1))]

/-- The remaining step, proved in the write-up for all `n ≥ 2` but not yet formally. -/
theorem exists_body (n : ℕ) (hn : 2 ≤ n) : ∃ (C : Set (Euc n)) (c : ℝ), IsBody C ∧ (n : ℝ) < c ∧
    ∀ s l : Option (Fin n) → Euc n, (∀ i, s i ∈ C) → ∑ i, l i = 0 →
      (∀ i j k, ⟪l i, s j - s k⟫ = (if i = j then 1 else 0) - (if i = k then 1 else 0)) →
      ∃ v : Option (Fin n) → Euc n, (∀ i, v i ∈ C) ∧ c ≤ ∑ i, ⟪-l i, v i⟫ := by
  sorry

theorem solution : Statement := by
  intro n hn
  obtain ⟨C, c, hC, hc, h⟩ := exists_body n (by omega)
  refine ⟨C, simplex n, hC, simplex_body n, lt_of_lt_of_le ?_ (dBM_ge C c h)⟩
  rw [← ENNReal.ofReal_natCast]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (Nat.cast_nonneg n) hc)).2 hc

end Swarm
