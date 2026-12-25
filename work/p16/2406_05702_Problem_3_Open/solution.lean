import Mathlib

namespace Swarm

open Real Filter Topology AffineSubspace

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The quantity `(x^p + y^p)^(1/p)` of the paper, for `x, y > 0`; for `p = 0` the paper
replaces it by the product `x * y`. -/
noncomputable def pNorm (p x y : ℝ) : ℝ :=
  if p = 0 then x * y else (x ^ p + y ^ p) ^ (1 / p)

/-- `Q` lies on the ray which starts at `X` and passes through `P ≠ X`. -/
def OnRay (X P Q : Plane) : Prop :=
  P ≠ X ∧ ∃ t : ℝ, 0 ≤ t ∧ Q = X + t • (P - X)

/-- `F` is the foot of the perpendicular dropped from `K` to the line `PQ`. -/
def IsFoot (K P Q F : Plane) : Prop :=
  F ∈ line[ℝ, P, Q] ∧ inner ℝ (K - F) (Q - P) = 0

/-- The construction of Problem 3: `CDE` is a triangle, `CK` is a cevian (`K` strictly between
`D` and `E`) with `|DK| / |KE| = (|DC| / |CE|)^p`, `L` and `M` are the feet of the perpendiculars
from `K` to the lines `CD` and `CE`, and `A`, `B` are the points with `AC = DL`, `BC = EM`
as vectors. -/
structure Config (p : ℝ) (C D E K L M A B : Plane) : Prop where
  triangle : AffineIndependent ℝ ![C, D, E]
  cevian : Sbtw ℝ D K E
  ratio : dist D K / dist K E = (dist D C / dist C E) ^ p
  footL : IsFoot K C D L
  footM : IsFoot K C E M
  vecA : C - A = L - D
  vecB : C - B = M - E

/-- `C₁` is an admissible competitor: it is different from `C`, it lies on the same open side of
the line `DE` as `C`, and the rays `C₁A` and `C₁B` meet the line `DE` at `D₁` and `E₁`. -/
structure Competitor (C D E A B C₁ D₁ E₁ : Plane) : Prop where
  ne : C₁ ≠ C
  side : line[ℝ, D, E].SSameSide C C₁
  memD : D₁ ∈ line[ℝ, D, E]
  memE : E₁ ∈ line[ℝ, D, E]
  rayD : OnRay C₁ A D₁
  rayE : OnRay C₁ B E₁

/-- The inequality of Problem 3 for the exponent `p`, for all triangles and all points `C₁`. -/
def Inequality (p : ℝ) : Prop :=
  ∀ C D E K L M A B C₁ D₁ E₁ : Plane,
    Config p C D E K L M A B → Competitor C D E A B C₁ D₁ E₁ →
      pNorm p (dist C D) (dist C E) < pNorm p (dist C₁ D₁) (dist C₁ E₁)

/-- Problem 3 of Y. N. Aliyev, "The dual of Philo's shortest line segment problem"
(arXiv:2406.05702v7), with the answer the author expects ("It seems that `p = 1` is a unique case
when the inequality is always true"): for every real `p ≠ 1` the inequality
`(|C₁D₁|^p + |C₁E₁|^p)^(1/p) > (|CD|^p + |CE|^p)^(1/p)` does not hold for all triangles `CDE` and
all points `C₁`.  As in the dual problem of the paper, `C₁` is on the same side of the line `DE`
as `C`; without this requirement the inequality would fail for a trivial reason. -/
def Statement : Prop := ∀ p : ℝ, p ≠ 1 → ¬ Inequality p

lemma pNorm_comm (p x y : ℝ) : pNorm p x y = pNorm p y x := by
  unfold pNorm; rw [mul_comm x y, add_comm (x ^ p)]

lemma pNorm_lt {p x y x' y' : ℝ} (hx : 0 < x) (hy : 0 < y) (h1 : x < x') (h2 : y < y') :
    pNorm p x y < pNorm p x' y' := by
  unfold pNorm
  split_ifs with h
  · exact mul_lt_mul'' h1 h2 hx.le hy.le
  · have hx' := hx.trans h1
    have hy' := hy.trans h2
    rcases lt_or_gt_of_ne h with h | h
    · apply Real.rpow_lt_rpow_of_neg (by positivity)
      · exact add_lt_add (Real.rpow_lt_rpow_of_neg hx h1 h) (Real.rpow_lt_rpow_of_neg hy h2 h)
      · exact one_div_neg.mpr h
    · apply Real.rpow_lt_rpow (by positivity)
      · exact add_lt_add (Real.rpow_lt_rpow hx.le h1 h) (Real.rpow_lt_rpow hy.le h2 h)
      · positivity

lemma pNorm_cont (p : ℝ) {X Y : ℝ → ℝ} {t : ℝ} (hX : ContinuousAt X t) (hY : ContinuousAt Y t)
    (hx : 0 < X t) (hy : 0 < Y t) : ContinuousAt (fun t => pNorm p (X t) (Y t)) t := by
  unfold pNorm
  split_ifs with h
  · exact hX.mul hY
  · refine ContinuousAt.rpow_const ((hX.rpow_const (Or.inl hx.ne')).add
      (hY.rpow_const (Or.inl hy.ne'))) (Or.inl ?_)
    positivity

/-- Second vector of the triangle. -/
noncomputable def vv (s k : ℝ) : Plane := !₂[-(s * k), s * √(1 - k ^ 2)]
/-- First vector of the triangle. -/
noncomputable def uu (r : ℝ) : Plane := !₂[r, 0]

lemma norm_comb {r s k : ℝ} (hk : k ^ 2 < 1) (x y : ℝ) :
    ‖x • uu r + y • vv s k‖ = √(x ^ 2 * r ^ 2 + y ^ 2 * s ^ 2 - 2 * x * y * r * s * k) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 1 - k ^ 2 by linarith)
  simp only [Fin.sum_univ_two, uu, vv, Real.norm_eq_abs, sq_abs, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  simp
  linear_combination (y ^ 2 * s ^ 2) * h

lemma inner_comb {r s k : ℝ} (hk : k ^ 2 < 1) (x y x' y' : ℝ) :
    inner ℝ (x • uu r + y • vv s k) (x' • uu r + y' • vv s k)
      = x * x' * r ^ 2 + y * y' * s ^ 2 - (x * y' + x' * y) * r * s * k := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 1 - k ^ 2 by linarith)
  simp only [PiLp.inner_apply, Fin.sum_univ_two, uu, vv, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  simp
  linear_combination (y * y' * s ^ 2) * h

lemma comb_eq_zero {r s k : ℝ} (hr : 0 < r) (hs : 0 < s) (hk : k ^ 2 < 1) {x y : ℝ}
    (h : x • uu r + y • vv s k = 0) : x = 0 ∧ y = 0 := by
  have h0 := congrFun (congrArg (fun z : Plane => (z : Fin 2 → ℝ)) h) 0
  have h1 := congrFun (congrArg (fun z : Plane => (z : Fin 2 → ℝ)) h) 1
  simp [uu, vv] at h0 h1
  have hq : √(1 - k ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hy : y = 0 := by
    rcases h1 with h1 | h1 | h1
    · exact h1
    · exact absurd h1 hs.ne'
    · exact absurd h1 hq
  subst hy
  simp at h0
  exact ⟨h0.resolve_right hr.ne', rfl⟩

lemma mem_line_iff {r s k : ℝ} (hr : 0 < r) (hs : 0 < s) (hk : k ^ 2 < 1) (x y : ℝ) :
    x • uu r + y • vv s k ∈ line[ℝ, uu r, vv s k] ↔ x + y = 1 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨c, hc⟩
    have h : (x - (1 - c)) • uu r + (y - c) • vv s k = 0 := by
      rw [AffineMap.lineMap_apply] at hc
      simp only [vsub_eq_sub, vadd_eq_add] at hc
      have : (x - (1 - c)) • uu r + (y - c) • vv s k
        = (x • uu r + y • vv s k) - (c • (vv s k - uu r) + uu r) := by module
      rw [this, hc, sub_self]
    obtain ⟨h1, h2⟩ := comb_eq_zero hr hs hk h
    linarith
  · intro h
    refine ⟨y, ?_⟩
    rw [AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add]
    obtain rfl : x = 1 - y := by linarith
    module

/-- The explicit configuration, and the lengths in it.  All angles are controlled by `k`,
which is minus the cosine of the angle at `C`. -/
lemma config {p r s k t ψ a b m l τ : ℝ} (hr : 0 < r) (hs : 0 < s) (hk0 : 0 < k) (hk1 : k < 1)
    (hm : 0 < m) (hl : 0 < l) (hml : m + l = 1) (hrat : l / m = (r / s) ^ p)
    (ha : a = l * (1 + k * s / r)) (hb : b = m * (1 + k * r / s)) (ha1 : a < 1) (hb1 : b < 1)
    (ht : 0 < t) (hf : 0 < b - t * (1 - b)) (hfa : b - t * (1 - b) < a)
    (hτ : τ = (1 - (b - t * (1 - b))) / (a - (b - t * (1 - b)))) :
    ∃ C D E K L M A B C₁ D₁ E₁ : Plane, Config p C D E K L M A B ∧
      Competitor C D E A B C₁ D₁ E₁ ∧ Sbtw ℝ C A D ∧ Sbtw ℝ C B E ∧
      0 < inner ℝ (C - D) (E - D) ∧ 0 < inner ℝ (C - E) (D - E) ∧
      dist C D = r ∧ dist C E = s ∧
      dist C₁ D₁ = τ * √((a + t * (1 - b) * ψ) ^ 2 * r ^ 2
        + (b - t * (1 - b) * (1 - ψ)) ^ 2 * s ^ 2
        + 2 * (a + t * (1 - b) * ψ) * (b - t * (1 - b) * (1 - ψ)) * r * s * k) ∧
      dist C₁ E₁ = (1 + t) * ((1 - b) *
        √(ψ ^ 2 * r ^ 2 + (1 - ψ) ^ 2 * s ^ 2 - 2 * ψ * (1 - ψ) * r * s * k)) := by
  have hk : k ^ 2 < 1 := by nlinarith
  have ha0 : 0 < a := by rw [ha]; positivity
  have hb0 : 0 < b := by rw [hb]; positivity
  have hd : 0 < a - (b - t * (1 - b)) := by linarith
  have hτ0 : 0 < τ := by
    rw [hτ]; apply div_pos _ hd; nlinarith
  have hτe : τ * (a - (b - t * (1 - b))) = 1 - (b - t * (1 - b)) := by
    rw [hτ]; field_simp
  have key : ∀ x y : ℝ, (∃ x' y' : ℝ, x' • uu r + y' • vv s k = x • uu r + y • vv s k ∧
      (x' ≠ x ∨ y' ≠ y)) → False := by
    rintro x y ⟨x', y', h, h'⟩
    have : (x' - x) • uu r + (y' - y) • vv s k = 0 := by
      have e : (x' - x) • uu r + (y' - y) • vv s k
        = (x' • uu r + y' • vv s k) - (x • uu r + y • vv s k) := by module
      rw [e, h, sub_self]
    obtain ⟨h1, h2⟩ := comb_eq_zero hr hs hk this
    rcases h' with h' | h'
    · exact h' (by linarith)
    · exact h' (by linarith)
  have hu : uu r = (1:ℝ) • uu r + (0:ℝ) • vv s k := by module
  have hv : vv s k = (0:ℝ) • uu r + (1:ℝ) • vv s k := by module
  have hz : (0 : Plane) = (0:ℝ) • uu r + (0:ℝ) • vv s k := by module
  have hu0 : uu r ≠ 0 := fun h => key 0 0 ⟨1, 0, by rw [← hu, ← hz, h], by norm_num⟩
  have hv0 : vv s k ≠ 0 := fun h => key 0 0 ⟨0, 1, by rw [← hv, ← hz, h], by norm_num⟩
  have huv : uu r ≠ vv s k := fun h => key 0 1 ⟨1, 0, by rw [← hu, ← hv, h], by norm_num⟩
  have nu : ‖uu r‖ = r := by
    have := norm_comb (r := r) (s := s) hk 1 0
    rw [← hu] at this; rw [this]
    rw [show (1:ℝ) ^ 2 * r ^ 2 + 0 ^ 2 * s ^ 2 - 2 * 1 * 0 * r * s * k = r ^ 2 by ring]
    exact Real.sqrt_sq hr.le
  have nv : ‖vv s k‖ = s := by
    have := norm_comb (r := r) (s := s) hk 0 1
    rw [← hv] at this; rw [this]
    rw [show (0:ℝ) ^ 2 * r ^ 2 + 1 ^ 2 * s ^ 2 - 2 * 0 * 1 * r * s * k = s ^ 2 by ring]
    exact Real.sqrt_sq hs.le
  have hsb : ∀ c : ℝ, 0 < c → c < 1 → ∀ w : Plane, w ≠ 0 → Sbtw ℝ 0 (c • w) w := by
    intro c h0 h1 w hw
    refine ⟨⟨c, ⟨h0.le, h1.le⟩, by simp [AffineMap.lineMap_apply]⟩, ?_, ?_⟩
    · exact smul_ne_zero h0.ne' hw
    · intro h
      have : (c - 1) • w = 0 := by rw [sub_smul, h, one_smul, sub_self]
      rcases smul_eq_zero.mp this with h | h
      · linarith
      · exact hw h
  refine ⟨0, uu r, vv s k, m • uu r + l • vv s k, (1 - a) • uu r, (1 - b) • vv s k,
    a • uu r, b • vv s k,
    (-(t * (1 - b) * ψ)) • uu r + (b - t * (1 - b) * (1 - ψ)) • vv s k,
    (-(t * (1 - b) * ψ) + τ * (a + t * (1 - b) * ψ)) • uu r
      + ((1 - τ) * (b - t * (1 - b) * (1 - ψ))) • vv s k,
    ((1 - b) * ψ) • uu r + (1 - (1 - b) * ψ) • vv s k,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    hsb a ha0 ha1 _ hu0, hsb b hb0 hb1 _ hv0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- affine independence
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)]
    have : LinearIndependent ℝ ![uu r, vv s k] := by
      rw [LinearIndependent.pair_iff]
      exact fun x y h => comb_eq_zero hr hs hk h
    rw [← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))]
    convert this using 1
    ext i : 1
    fin_cases i <;> simp [finSuccAboveEquiv]
  · refine ⟨⟨l, ⟨hl.le, by linarith⟩, ?_⟩, ?_, ?_⟩
    · rw [AffineMap.lineMap_apply]
      simp only [vsub_eq_sub, vadd_eq_add]
      obtain rfl : m = 1 - l := by linarith
      module
    · intro h
      exact key 1 0 ⟨m, l, by rw [h, ← hu], Or.inr hl.ne'⟩
    · intro h
      exact key 0 1 ⟨m, l, by rw [h, ← hv], Or.inl hm.ne'⟩
  · have e1 : uu r - (m • uu r + l • vv s k) = l • (uu r - vv s k) := by
      obtain rfl : m = 1 - l := by linarith
      module
    have e2 : (m • uu r + l • vv s k) - vv s k = m • (uu r - vv s k) := by
      obtain rfl : l = 1 - m := by linarith
      module
    have hn : ‖uu r - vv s k‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr huv)
    rw [dist_eq_norm, dist_eq_norm, e1, e2, norm_smul, norm_smul, dist_zero_right,
      dist_zero_left, nu, nv, Real.norm_of_nonneg hl.le, Real.norm_of_nonneg hm.le, ← hrat]
    field_simp
  · refine ⟨?_, ?_⟩
    · have := AffineMap.lineMap_mem_affineSpan_pair (1 - a) (0 : Plane) (uu r)
      simpa [AffineMap.lineMap_apply] using this
    · have e1 : m • uu r + l • vv s k - (1 - a) • uu r
        = (m - (1 - a)) • uu r + l • vv s k := by module
      have e2 : uu r - 0 = (1:ℝ) • uu r + (0:ℝ) • vv s k := by module
      rw [e1, e2, inner_comb hk, ha]
      field_simp
      linear_combination (r * r) * hml
  · refine ⟨?_, ?_⟩
    · have := AffineMap.lineMap_mem_affineSpan_pair (1 - b) (0 : Plane) (vv s k)
      simpa [AffineMap.lineMap_apply] using this
    · have e1 : m • uu r + l • vv s k - (1 - b) • vv s k
        = m • uu r + (l - (1 - b)) • vv s k := by module
      have e2 : vv s k - 0 = (0:ℝ) • uu r + (1:ℝ) • vv s k := by module
      rw [e1, e2, inner_comb hk, hb]
      field_simp
      linear_combination (s * s) * hml
  · module
  · module
  · intro h
    have := comb_eq_zero hr hs hk h
    linarith [this.1, this.2]
  · have h0 : (0 : Plane) ∉ line[ℝ, uu r, vv s k] := by
      rw [hz, mem_line_iff hr hs hk]; norm_num
    have hp : (1 - (b - t * (1 - b) * (1 - ψ))) • uu r
        + (b - t * (1 - b) * (1 - ψ)) • vv s k ∈ line[ℝ, uu r, vv s k] := by
      rw [mem_line_iff hr hs hk]; ring
    have hD : uu r ∈ line[ℝ, uu r, vv s k] := left_mem_affineSpan_pair ℝ _ _
    have hf1 : 0 < 1 - (b - t * (1 - b)) := by nlinarith
    have := AffineSubspace.sSameSide_smul_vsub_vadd_right h0 hD hp hf1
    convert this using 1
    simp only [vsub_eq_sub, vadd_eq_add]
    module
  · rw [mem_line_iff hr hs hk]
    linear_combination hτe
  · rw [mem_line_iff hr hs hk]; ring
  · refine ⟨?_, τ, hτ0.le, by module⟩
    intro h
    have : (a + t * (1 - b) * ψ) • uu r + (-(b - t * (1 - b) * (1 - ψ))) • vv s k = 0 := by
      rw [← sub_eq_zero] at h
      rw [← h]; module
    have := comb_eq_zero hr hs hk this
    linarith [this.1, this.2]
  · refine ⟨?_, (1 + t) / t, by positivity, ?_⟩
    · intro h
      have : (t * (1 - b) * ψ) • uu r + (t * (1 - b) * (1 - ψ)) • vv s k = 0 := by
        rw [← sub_eq_zero] at h
        rw [← h]; module
      have := comb_eq_zero hr hs hk this
      have h3 : 0 < t * (1 - b) := mul_pos ht (by linarith)
      linarith [this.1, this.2]
    · match_scalars <;> field_simp <;> ring
  · have e1 : (0 : Plane) - uu r = (-1:ℝ) • uu r + (0:ℝ) • vv s k := by module
    have e2 : vv s k - uu r = (-1:ℝ) • uu r + (1:ℝ) • vv s k := by module
    rw [e1, e2, inner_comb hk]
    have : 0 < r ^ 2 + r * s * k := by positivity
    linarith
  · have e1 : (0 : Plane) - vv s k = (0:ℝ) • uu r + (-1:ℝ) • vv s k := by module
    have e2 : uu r - vv s k = (1:ℝ) • uu r + (-1:ℝ) • vv s k := by module
    rw [e1, e2, inner_comb hk]
    have : 0 < s ^ 2 + r * s * k := by positivity
    linarith
  · rw [dist_zero_left, nu]
  · rw [dist_zero_left, nv]
  · have e : (-(t * (1 - b) * ψ)) • uu r + (b - t * (1 - b) * (1 - ψ)) • vv s k
        - ((-(t * (1 - b) * ψ) + τ * (a + t * (1 - b) * ψ)) • uu r
          + ((1 - τ) * (b - t * (1 - b) * (1 - ψ))) • vv s k)
        = τ • ((-(a + t * (1 - b) * ψ)) • uu r + (b - t * (1 - b) * (1 - ψ)) • vv s k) := by
      module
    rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg hτ0.le, norm_comb hk]
    congr 2
    ring
  · have e : (-(t * (1 - b) * ψ)) • uu r + (b - t * (1 - b) * (1 - ψ)) • vv s k
        - (((1 - b) * ψ) • uu r + (1 - (1 - b) * ψ) • vv s k)
        = ((1 + t) * (1 - b)) • ((-ψ) • uu r + (-(1 - ψ)) • vv s k) := by
      module
    have h3 : 0 ≤ (1 + t) * (1 - b) := mul_nonneg (by linarith) (by linarith)
    rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg h3, norm_comb hk, mul_assoc]
    congr 3
    ring

/-- The strong form of the counterexample: moreover the angles at `D` and `E` are acute and
`A`, `B` are strictly inside the sides `CD`, `CE`. -/
def StrongCounterexample (p : ℝ) : Prop :=
  ∃ C D E K L M A B C₁ D₁ E₁ : Plane, Config p C D E K L M A B ∧
      Competitor C D E A B C₁ D₁ E₁ ∧ Sbtw ℝ C A D ∧ Sbtw ℝ C B E ∧
      0 < inner ℝ (C - D) (E - D) ∧ 0 < inner ℝ (C - E) (D - E) ∧
      pNorm p (dist C₁ D₁) (dist C₁ E₁) < pNorm p (dist C D) (dist C E)

/-- Passage to the limit `t → 0+` with `k = κ - t`. -/
lemma limit {p r s κ ψ β : ℝ} (hr : 0 < r) (hs : 0 < s) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hκ : (r / s) ^ p * κ * s = r) (hβ : β = κ * (s + κ * r) / (κ * s + r))
    (hψ : 0 < ψ ^ 2 * r ^ 2 + (1 - ψ) ^ 2 * s ^ 2 - 2 * ψ * (1 - ψ) * r * s * κ)
    (h : pNorm p (√(r ^ 2 + β ^ 2 * s ^ 2 + 2 * β * r * s * κ))
      ((1 - β) * √(ψ ^ 2 * r ^ 2 + (1 - ψ) ^ 2 * s ^ 2 - 2 * ψ * (1 - ψ) * r * s * κ))
        < pNorm p r s) : StrongCounterexample p := by
  set ρ := (r / s) ^ p with hρ
  have hρ0 : 0 < ρ := by positivity
  set m := 1 / (1 + ρ) with hm
  set l := ρ / (1 + ρ) with hl
  have hm0 : 0 < m := by positivity
  have hl0 : 0 < l := by positivity
  have hml : m + l = 1 := by rw [hm, hl]; field_simp
  have hrat : l / m = (r / s) ^ p := by rw [← hρ, hm, hl]; field_simp
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hβ1 : β < 1 := by
    rw [hβ, div_lt_one (by positivity)]
    nlinarith [mul_pos hr (show 0 < 1 - κ ^ 2 by nlinarith)]
  have ha1 : l * (1 + κ * s / r) = 1 := by
    rw [hl]; field_simp; linear_combination hκ
  have hb1 : m * (1 + κ * r / s) = β := by
    have e : ρ = r / (κ * s) := by field_simp; linear_combination hκ
    rw [hm, hβ, e]; field_simp
  let a : ℝ → ℝ := fun t => l * (1 + (κ - t) * s / r)
  let b : ℝ → ℝ := fun t => m * (1 + (κ - t) * r / s)
  let f : ℝ → ℝ := fun t => b t - t * (1 - b t)
  let τ : ℝ → ℝ := fun t => (1 - f t) / (a t - f t)
  let X : ℝ → ℝ := fun t => τ t * √((a t + t * (1 - b t) * ψ) ^ 2 * r ^ 2
        + (b t - t * (1 - b t) * (1 - ψ)) ^ 2 * s ^ 2
        + 2 * (a t + t * (1 - b t) * ψ) * (b t - t * (1 - b t) * (1 - ψ)) * r * s * (κ - t))
  let Y : ℝ → ℝ := fun t => (1 + t) * ((1 - b t) *
        √(ψ ^ 2 * r ^ 2 + (1 - ψ) ^ 2 * s ^ 2 - 2 * ψ * (1 - ψ) * r * s * (κ - t)))
  have a0 : a 0 = 1 := by simp only [a, sub_zero]; exact ha1
  have b0 : b 0 = β := by simp only [b, sub_zero]; exact hb1
  have f0 : f 0 = β := by simp only [f, b0]; ring
  have τ0 : τ 0 = 1 := by
    simp only [τ, a0, f0]; exact div_self (by linarith)
  have X0 : X 0 = √(r ^ 2 + β ^ 2 * s ^ 2 + 2 * β * r * s * κ) := by
    simp only [X, τ0, a0, b0]; rw [one_mul]; congr 1; ring
  have Y0 : Y 0 = (1 - β) *
      √(ψ ^ 2 * r ^ 2 + (1 - ψ) ^ 2 * s ^ 2 - 2 * ψ * (1 - ψ) * r * s * κ) := by
    simp only [Y, b0, sub_zero, add_zero, one_mul]
  have ca : Continuous a := by fun_prop
  have cb : Continuous b := by fun_prop
  have cf : Continuous f := by fun_prop
  have cτ : ContinuousAt τ 0 := by
    have h1 : ContinuousAt (fun t => 1 - f t) 0 := (continuous_const.sub cf).continuousAt
    have h2 : ContinuousAt (fun t => a t - f t) 0 := (ca.sub cf).continuousAt
    exact h1.div h2 (by rw [a0, f0]; linarith)
  have cX : ContinuousAt X 0 := cτ.mul (Continuous.continuousAt (by fun_prop))
  have cY : ContinuousAt Y 0 := Continuous.continuousAt (by fun_prop)
  have pX : 0 < X 0 := by rw [X0]; positivity
  have pY : 0 < Y 0 := by
    rw [Y0]; exact mul_pos (by linarith) (Real.sqrt_pos.mpr hψ)
  have cJ := pNorm_cont p cX cY pX pY
  have e1 : ∀ᶠ t in 𝓝 (0:ℝ), pNorm p (X t) (Y t) < pNorm p r s :=
    cJ.eventually_lt continuousAt_const (by simpa only [X0, Y0] using h)
  have e2 : ∀ᶠ t in 𝓝 (0:ℝ), 0 < f t :=
    continuousAt_const.eventually_lt cf.continuousAt (by rw [f0]; exact hβ0)
  have e3 : ∀ᶠ t in 𝓝 (0:ℝ), f t < a t :=
    cf.continuousAt.eventually_lt ca.continuousAt (by rw [f0, a0]; exact hβ1)
  have e4 : ∀ᶠ t in 𝓝 (0:ℝ), t < κ := eventually_lt_nhds hκ0
  have e5 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := eventually_mem_nhdsWithin
  obtain ⟨t, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ :=
    ((((e1.and e2).and e3).and e4).filter_mono nhdsWithin_le_nhds |>.and e5).exists
  have hat : a t < 1 := by
    rw [← ha1]
    have : (κ - t) * s / r < κ * s / r := by gcongr; linarith
    exact mul_lt_mul_of_pos_left (by linarith) hl0
  have hbt : b t < 1 := by
    refine lt_trans ?_ hβ1
    rw [← hb1]
    have : (κ - t) * r / s < κ * r / s := by gcongr; linarith
    exact mul_lt_mul_of_pos_left (by linarith) hm0
  obtain ⟨C, D, E, K, L, M, A, B, C₁, D₁, E₁, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ :=
    config (p := p) (k := κ - t) (ψ := ψ) (a := a t) (b := b t) (τ := τ t) hr hs
      (by linarith) (by linarith) hm0 hl0 hml hrat rfl rfl hat hbt h5 h2 h3 rfl
  refine ⟨C, D, E, K, L, M, A, B, C₁, D₁, E₁, c1, c2, c3, c4, c5, c6, ?_⟩
  rw [c7, c8, c9, c10]
  exact h1

lemma exists_small {e c : ℝ} (he : 0 < e) (hc : 0 < c) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ 2 * s ^ e + s < c := by
  have h : ContinuousAt (fun s : ℝ => 2 * s ^ e + s) 0 :=
    (continuousAt_const.mul (Real.continuousAt_rpow_const 0 e (Or.inr he.le))).add continuousAt_id
  have h1 : ∀ᶠ s in 𝓝 (0:ℝ), 2 * s ^ e + s < c :=
    h.eventually_lt continuousAt_const (by simpa [Real.zero_rpow he.ne'] using hc)
  have h2 : ∀ᶠ s in 𝓝 (0:ℝ), s < 1 := eventually_lt_nhds one_pos
  have h3 : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := eventually_mem_nhdsWithin
  obtain ⟨s, ⟨a, b⟩, c⟩ := ((h1.and h2).filter_mono nhdsWithin_le_nhds |>.and h3).exists
  exact ⟨s, c, b, a⟩

/-- The case `p < 1`: `|CE| = 1`, `|CD| = r` small, and both new lengths are smaller. -/
lemma case_lt {p : ℝ} (hp : p < 1) : StrongCounterexample p := by
  obtain ⟨r, hr, hr1, h⟩ := exists_small (e := 1 - p) (c := 1) (by linarith) one_pos
  set κ := r ^ (1 - p) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ < 1 := by linarith
  set β := κ * (1 + κ * r) / (κ * 1 + r) with hβ
  have hβ0 : 0 < β := by positivity
  have hrβ : r + β < 1 := by
    have : β < 1 - r := by
      rw [hβ, div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hr hκ0, mul_pos hr (show 0 < 1 - κ ^ 2 - κ - r by nlinarith)]
    linarith
  refine limit (r := r) (s := 1) (κ := κ) (ψ := 1) (β := β) hr one_pos hκ0 hκ1 ?_ hβ ?_ ?_
  · rw [div_one, mul_one, hκ, ← Real.rpow_add hr]; simp
  · simp; positivity
  · rw [pNorm_comm p r 1]
    have e : (1:ℝ) ^ 2 * r ^ 2 + (1 - 1) ^ 2 * 1 ^ 2 - 2 * 1 * (1 - 1) * r * 1 * κ = r ^ 2 := by
      ring
    rw [e, Real.sqrt_sq hr.le]
    apply pNorm_lt
    · positivity
    · exact mul_pos (by linarith) hr
    · rw [Real.sqrt_lt' one_pos]
      nlinarith [mul_pos (mul_pos hβ0 hr) (show 0 < 1 - κ by linarith)]
    · nlinarith

lemma arith {p s σ g β z y : ℝ} (hp : 1 < p) (hs : 0 < s) (hσ : 0 < σ)
    (hg : g = s + σ) (hgp : p * g ≤ 1 / 40) (hβ0 : 0 < β) (hβ : β ≤ σ * g)
    (hz : z = p * (β * (s * σ) + β ^ 2 * s ^ 2 / 2)) (hy : y = p * (β + g ^ 2 / 8)) :
    0 < z ∧ z < 1 ∧ 0 < y ∧ z * (1 + y) < s * σ * y * (1 - z) := by
  have hg0 : 0 < g := by linarith
  have hg1 : g ≤ 1 / 40 := by nlinarith
  have hS : 0 < s * σ := mul_pos hs hσ
  have hS1 : s * σ ≤ 1 := by nlinarith
  have hβg : β ≤ g ^ 2 := by nlinarith
  have hy0 : 0 < y := by rw [hy]; positivity
  have hz0 : 0 < z := by rw [hz]; positivity
  have hpg2 : p * g ^ 2 ≤ g / 40 := by nlinarith
  have hy1 : y ≤ g / 20 := by
    rw [hy]
    have : p * β ≤ p * g ^ 2 := by gcongr
    nlinarith
  -- compare `z` with `p S β (1 + g/2)`
  have hz1 : z ≤ p * (s * σ) * (β * (1 + g / 2)) := by
    have h1 : β * s ^ 2 ≤ (s * σ) * g := by
      calc β * s ^ 2 ≤ (σ * g) * s ^ 2 := by gcongr
        _ = (s * σ) * g * s := by ring
        _ ≤ (s * σ) * g * 1 := by gcongr; linarith
        _ = _ := by ring
    have h2 : β ^ 2 * s ^ 2 ≤ β * ((s * σ) * g) := by
      calc β ^ 2 * s ^ 2 = β * (β * s ^ 2) := by ring
        _ ≤ _ := by gcongr
    rw [hz]
    calc p * (β * (s * σ) + β ^ 2 * s ^ 2 / 2)
        ≤ p * (β * (s * σ) + β * ((s * σ) * g) / 2) := by gcongr
      _ = _ := by ring
  have hz2 : z ≤ g / 20 := by
    calc z ≤ p * (s * σ) * (β * (1 + g / 2)) := hz1
      _ ≤ p * 1 * (g ^ 2 * (1 + g / 2)) := by gcongr
      _ = (p * g ^ 2) * (1 + g / 2) := by ring
      _ ≤ (g / 40) * (1 + g / 2) := by gcongr
      _ ≤ g / 20 := by nlinarith
  refine ⟨hz0, by linarith, hy0, ?_⟩
  have main : β * (1 + g / 2) * (1 + y) < (β + g ^ 2 / 8) * (1 - z) := by
    have h1 : (1 + g / 2) * (1 + y) ≤ 1 + g := by nlinarith
    have h2 : β * (1 + g / 2) * (1 + y) ≤ β * (1 + g) := by
      rw [mul_assoc]; gcongr
    have h3 : β * g ≤ g ^ 2 * (1 / 40) := by gcongr
    have h4 : (β + g ^ 2 / 8) * z ≤ (g ^ 2 + g ^ 2 / 8) * (1 / 40) := by
      gcongr; linarith
    nlinarith [pow_pos hg0 2]
  calc z * (1 + y) ≤ p * (s * σ) * (β * (1 + g / 2)) * (1 + y) := by gcongr
    _ = p * (s * σ) * (β * (1 + g / 2) * (1 + y)) := by ring
    _ < p * (s * σ) * ((β + g ^ 2 / 8) * (1 - z)) := by gcongr
    _ = _ := by rw [hy]; ring

/-- The case `p > 1`: `|CD| = 1`, `|CE| = s` small. -/
lemma case_gt {p : ℝ} (hp : 1 < p) : StrongCounterexample p := by
  obtain ⟨s, hs, hs1, h⟩ := exists_small (e := p - 1) (c := 1 / (40 * p)) (by linarith)
    (by positivity)
  set σ := s ^ (p - 1) with hσ
  have hσ0 : 0 < σ := by positivity
  have hS : s ^ p = s * σ := by
    rw [hσ, mul_comm, ← Real.rpow_add_one hs.ne']; congr 1; ring
  obtain ⟨g, hg⟩ : ∃ g, g = s + σ := ⟨_, rfl⟩
  have hg0 : 0 < g := by linarith
  have hgp : p * g ≤ 1 / 40 := by
    have h1 : g ≤ 1 / (40 * p) := by linarith
    calc p * g ≤ p * (1 / (40 * p)) := by gcongr
      _ = 1 / 40 := by field_simp
  have hg1 : g ≤ 1 / 40 := by nlinarith
  have hσ1 : σ < 1 := by linarith
  obtain ⟨β, hβ⟩ : ∃ β, β = σ * (s + σ * 1) / (σ * s + 1) := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hβ1 : β ≤ σ * g := by
    rw [hβ, hg, mul_one]
    exact div_le_self (by positivity) (by nlinarith [mul_pos hσ0 hs])
  have hβ2 : β < 1 := by nlinarith
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = s * g / 4 := ⟨_, rfl⟩
  have hψ0 : 0 < ψ := by rw [hψ]; positivity
  have hψ1 : ψ < 1 := by rw [hψ]; nlinarith
  have hQ0 : 0 < ψ ^ 2 * 1 ^ 2 + (1 - ψ) ^ 2 * s ^ 2 - 2 * ψ * (1 - ψ) * 1 * s * σ := by
    have h1 : 0 < ψ * (1 - ψ) * s * (1 - σ) :=
      mul_pos (mul_pos (mul_pos hψ0 (by linarith)) hs) (by linarith)
    nlinarith [sq_nonneg (ψ - (1 - ψ) * s)]
  refine limit (r := 1) (s := s) (κ := σ) (ψ := ψ) (β := β) one_pos hs hσ0 hσ1 ?_ hβ hQ0 ?_
  · rw [one_div, Real.inv_rpow hs.le, hS]; field_simp
  obtain ⟨z, hz⟩ : ∃ z, z = p * (β * (s * σ) + β ^ 2 * s ^ 2 / 2) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = p * (β + g ^ 2 / 8) := ⟨_, rfl⟩
  obtain ⟨z0, z1, y0, hzy⟩ := arith hp hs hσ0 hg hgp hβ0 hβ1 hz hy
  have hp0 : 0 < p := by linarith
  have hX : (√(1 ^ 2 + β ^ 2 * s ^ 2 + 2 * β * 1 * s * σ)) ^ p ≤ 1 / (1 - z) := by
    have h1 : √(1 ^ 2 + β ^ 2 * s ^ 2 + 2 * β * 1 * s * σ) ≤ Real.exp (z / p) := by
      rw [Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_nat_mul]
      refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
      rw [hz]; push_cast; field_simp; ring
    calc _ ≤ (Real.exp (z / p)) ^ p := by gcongr
      _ = Real.exp z := by rw [← Real.exp_mul]; congr 1; field_simp
      _ ≤ 1 / (1 - z) := by
        rw [le_div_iff₀ (by linarith)]
        have h2 := Real.add_one_le_exp (-z)
        calc Real.exp z * (1 - z) ≤ Real.exp z * Real.exp (-z) := by gcongr; linarith
          _ = 1 := by rw [← Real.exp_add]; simp
  have hY : ((1 - β) * √(ψ ^ 2 * 1 ^ 2 + (1 - ψ) ^ 2 * s ^ 2 - 2 * ψ * (1 - ψ) * 1 * s * σ)) ^ p
      ≤ s * σ / (1 + y) := by
    have h1 : √(ψ ^ 2 * 1 ^ 2 + (1 - ψ) ^ 2 * s ^ 2 - 2 * ψ * (1 - ψ) * 1 * s * σ)
        ≤ s * Real.exp (-(g ^ 2 / 8)) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, ← Real.exp_nat_mul]
      have h2 := Real.add_one_le_exp ((2 : ℕ) * -(g ^ 2 / 8))
      have h3 : ψ ^ 2 * 1 ^ 2 + (1 - ψ) ^ 2 * s ^ 2 - 2 * ψ * (1 - ψ) * 1 * s * σ
          ≤ s ^ 2 * ((2 : ℕ) * -(g ^ 2 / 8) + 1) := by
        have e : ψ ^ 2 * 1 ^ 2 + (1 - ψ) ^ 2 * s ^ 2 - 2 * ψ * (1 - ψ) * 1 * s * σ
          = s ^ 2 * (1 - g ^ 2 / 2) + (s ^ 2 * g ^ 2 / 16) * (1 + s ^ 2 + 2 * s * σ) := by
          rw [hψ, hg]; ring
        have h4 : 1 + s ^ 2 + 2 * s * σ ≤ 4 := by nlinarith
        have h5 : (s ^ 2 * g ^ 2 / 16) * (1 + s ^ 2 + 2 * s * σ) ≤ (s ^ 2 * g ^ 2 / 16) * 4 := by
          gcongr
        rw [e]; push_cast; linarith
      exact h3.trans (by gcongr)
    have h2 : 1 - β ≤ Real.exp (-β) := by linarith [Real.add_one_le_exp (-β)]
    have h6 : (0:ℝ) ≤ 1 - β := by linarith
    calc _ ≤ (Real.exp (-β) * (s * Real.exp (-(g ^ 2 / 8)))) ^ p := by gcongr
      _ = (s * Real.exp (-(y / p))) ^ p := by
        congr 1
        rw [mul_left_comm, ← Real.exp_add]; congr 2; rw [hy]; field_simp; ring
      _ = s * σ * Real.exp (-y) := by
        rw [Real.mul_rpow hs.le (Real.exp_pos _).le, hS, ← Real.exp_mul]
        congr 2; field_simp
      _ ≤ s * σ / (1 + y) := by
        rw [Real.exp_neg, div_eq_mul_inv]
        gcongr
        linarith [Real.add_one_le_exp y]
  unfold pNorm
  rw [ite_eq_right hp0.ne', ite_eq_right hp0.ne']
  apply Real.rpow_lt_rpow (by positivity) _ (by positivity)
  rw [Real.one_rpow, hS]
  refine lt_of_le_of_lt (add_le_add hX hY) ?_
  have h1z : 0 < 1 - z := by linarith
  have h1y : 0 < 1 + y := by linarith
  rw [div_add_div _ _ h1z.ne' h1y.ne', div_lt_iff₀ (by positivity)]
  nlinarith

/-- For every `p ≠ 1` there is a strong counterexample. -/
theorem strong (p : ℝ) (hp : p ≠ 1) : StrongCounterexample p := by
  rcases lt_or_gt_of_ne hp with h | h
  · exact case_lt h
  · exact case_gt h

/-- For every `p ≠ 1` the inequality of Problem 3 fails for some triangle and some `C₁`. -/
theorem solution : Statement := by
  intro p hp h
  obtain ⟨C, D, E, K, L, M, A, B, C₁, D₁, E₁, c1, c2, -, -, -, -, c3⟩ := strong p hp
  exact lt_asymm c3 (h C D E K L M A B C₁ D₁ E₁ c1 c2)

end Swarm
