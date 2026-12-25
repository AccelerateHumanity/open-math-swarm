import Mathlib
namespace Swarm
open Real

lemma abs_rpow_lip {r : ℝ} (h1 : 1 < r) (h2 : r ≤ 2) {u v : ℝ} (hu : |u| ≤ 4) (hv : |v| ≤ 4) :
    |(|u| ^ r - |v| ^ r)| ≤ 8 * |u - v| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := fun x : ℝ => |x| ^ r)
    (f' := fun x => r * |x| ^ (r - 2) * x) (s := Set.Icc (-4) 4) (C := 8) (x := v) (y := u)
    (fun x _ => (hasDerivAt_abs_rpow x h1).hasDerivWithinAt) ?_ (convex_Icc _ _)
    (abs_le.mp hv) (abs_le.mp hu)
  · simpa [Real.norm_eq_abs] using this
  · intro x hx
    have hx4 : |x| ≤ 4 := abs_le.mpr hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by linarith : (0:ℝ) < r),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
    rcases eq_or_ne x 0 with rfl | h0
    · simp
    · have hp : 0 < |x| := abs_pos.mpr h0
      have e : |x| ^ (r - 2) * |x| = |x| ^ (r - 1) := by
        rw [← Real.rpow_add_one hp.ne']; congr 1; ring
      have : |x| ^ (r - 1) ≤ 4 := by
        rcases le_total |x| 1 with h | h
        · exact (Real.rpow_le_one hp.le h (by linarith)).trans (by norm_num)
        · calc |x| ^ (r-1) ≤ |x| ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le h (by linarith)
            _ ≤ 4 := by simpa using hx4
      rw [mul_assoc, e]
      have := Real.rpow_nonneg (abs_nonneg x) (r-1)
      nlinarith

lemma pers_eq {r K p : ℝ} (hK : 0 < K) : |p / K| ^ r = |p| ^ r * K ^ (-r) := by
  rw [abs_div, abs_of_pos hK, Real.div_rpow (abs_nonneg _) hK.le, Real.rpow_neg hK.le]; rfl

lemma dV {r K p : ℝ} (hK : 0 < K) :
    HasDerivAt (fun K => |p / K| ^ r) (-r * |p / K| ^ r / K) K := by
  have h := (Real.hasDerivAt_rpow_const (x := K) (p := -r) (Or.inl hK.ne')).const_mul (|p| ^ r)
  have h2 : HasDerivAt (fun K => |p / K| ^ r) (|p| ^ r * (-r * K ^ (-r - 1))) K := by
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hK] with y hy
    exact pers_eq hy
  convert h2 using 1
  rw [pers_eq hK, Real.rpow_sub_one hK.ne']; ring

lemma dG1 {r K p : ℝ} (hK : 0 < K) :
    HasDerivAt (fun K => K * |p / K| ^ r) (-(r - 1) * |p / K| ^ r) K := by
  convert (hasDerivAt_id' K).mul (dV (r := r) (p := p) hK) using 1
  field_simp; ring

lemma dG2 {r K p : ℝ} (hK : 0 < K) :
    HasDerivAt (fun K => K ^ 2 * |p / K| ^ r) ((2 - r) * (K * |p / K| ^ r)) K := by
  convert (hasDerivAt_pow 2 K).mul (dV (r := r) (p := p) hK) using 1
  field_simp; ring

lemma quot_diff {X Y w p δ1 δ2 : ℝ} (hX : 1/4 ≤ X) (hY : 0 < Y) (hp : |p| ≤ 4 * Y)
    (h1 : |w - p| ≤ δ1) (h2 : |X - Y| ≤ δ2) : |w / X - p / Y| ≤ 4 * δ1 + 16 * δ2 := by
  have hX0 : 0 < X := by linarith
  have e : w / X - p / Y = (w - p) / X + (p / Y) * ((Y - X) / X) := by field_simp; ring
  have a1 : |(w - p) / X| ≤ 4 * δ1 := by
    rw [abs_div, abs_of_pos hX0, div_le_iff₀ hX0]; nlinarith [abs_nonneg (w-p)]
  have a2 : |p / Y| ≤ 4 := by rw [abs_div, abs_of_pos hY, div_le_iff₀ hY]; exact hp
  have a3 : |(Y - X) / X| ≤ 4 * δ2 := by
    rw [abs_div, abs_of_pos hX0, div_le_iff₀ hX0, abs_sub_comm]; nlinarith [abs_nonneg (X-Y)]
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  nlinarith [abs_nonneg (p/Y), abs_nonneg ((Y-X)/X)]

/-- first order double difference -/
lemma dd1 {r X Y d w p δ1 δ2 : ℝ} (h1 : 1 < r) (h2 : r ≤ 2) (hd : 0 ≤ d) (hX : 1/4 ≤ X - d)
    (hY : 0 < Y - d) (hw : |w| ≤ 3/4) (hp : |p| ≤ 4 * (Y - d))
    (e1 : |w - p| ≤ δ1) (e2 : |X - Y| ≤ δ2) :
    ((Y - d) * |p / (Y - d)| ^ r - Y * |p / Y| ^ r) - 8 * (4 * δ1 + 16 * δ2) * d ≤
    (X - d) * |w / (X - d)| ^ r - X * |w / X| ^ r := by
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun s : ℝ => (X - s) * |w / (X - s)| ^ r - (Y - s) * |p / (Y - s)| ^ r)
    (f' := fun s => (r - 1) * |w / (X - s)| ^ r - (r - 1) * |p / (Y - s)| ^ r)
    (s := Set.Icc 0 d) (C := 8 * (4 * δ1 + 16 * δ2)) (x := 0) (y := d) ?_ ?_ (convex_Icc _ _)
    ⟨le_refl _, hd⟩ ⟨hd, le_refl _⟩
  · simp only [sub_zero, Real.norm_eq_abs, abs_of_nonneg hd] at key
    have := (abs_le.mp key).1
    linarith
  · intro s hs
    have a := (dG1 (r := r) (p := w) (K := X - s) (by linarith [hs.2])).comp s
      ((hasDerivAt_id' s).const_sub X)
    have b := (dG1 (r := r) (p := p) (K := Y - s) (by linarith [hs.2])).comp s
      ((hasDerivAt_id' s).const_sub Y)
    refine HasDerivAt.hasDerivWithinAt ?_
    exact (a.sub b).congr_deriv (by ring)
  · intro s hs
    have hXs : 1/4 ≤ X - s := by linarith [hs.2]
    have hYs : 0 < Y - s := by linarith [hs.2]
    have hps : |p| ≤ 4 * (Y - s) := by linarith [hs.2]
    have q := quot_diff hXs hYs hps e1 (by simpa using e2)
    have b1 : |w / (X - s)| ≤ 4 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < X - s), div_le_iff₀ (by linarith)]; linarith
    have b2 : |p / (Y - s)| ≤ 4 := by
      rw [abs_div, abs_of_pos hYs, div_le_iff₀ hYs]; exact hps
    have l := abs_rpow_lip h1 h2 b1 b2
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ r - 1)]
    nlinarith [abs_nonneg (|w / (X - s)| ^ r - |p / (Y - s)| ^ r)]

lemma rpow_le_sixteen {r u : ℝ} (h1 : 1 < r) (h2 : r ≤ 2) (hu : |u| ≤ 4) : |u| ^ r ≤ 16 := by
  calc |u| ^ r ≤ 4 ^ r := Real.rpow_le_rpow (abs_nonneg _) hu (by linarith)
    _ ≤ 4 ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
    _ = 16 := by norm_num

/-- second order double difference -/
lemma dd2 {r X Y d w p δ1 δ2 : ℝ} (h1 : 1 < r) (h2 : r ≤ 2) (hd : 0 ≤ d) (hX : 1/4 ≤ X - d)
    (hY : 0 < Y - d) (hY1 : Y ≤ 1) (hw : |w| ≤ 3/4) (hp : |p| ≤ 4 * (Y - d))
    (e1 : |w - p| ≤ δ1) (e2 : |X - Y| ≤ δ2) :
    ((Y - d) ^ 2 * |p / (Y - d)| ^ r - Y ^ 2 * |p / Y| ^ r)
      - (2 - r) * (16 * δ2 + 8 * (4 * δ1 + 16 * δ2)) * d ≤
    (X - d) ^ 2 * |w / (X - d)| ^ r - X ^ 2 * |w / X| ^ r := by
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun s : ℝ => (X - s) ^ 2 * |w / (X - s)| ^ r - (Y - s) ^ 2 * |p / (Y - s)| ^ r)
    (f' := fun s => - ((2 - r) * ((X - s) * |w / (X - s)| ^ r - (Y - s) * |p / (Y - s)| ^ r)))
    (s := Set.Icc 0 d) (C := (2 - r) * (16 * δ2 + 8 * (4 * δ1 + 16 * δ2))) (x := 0) (y := d)
    ?_ ?_ (convex_Icc _ _) ⟨le_refl _, hd⟩ ⟨hd, le_refl _⟩
  · simp only [sub_zero, Real.norm_eq_abs, abs_of_nonneg hd] at key
    have := (abs_le.mp key).1
    linarith
  · intro s hs
    have a := (dG2 (r := r) (p := w) (K := X - s) (by linarith [hs.2])).comp s
      ((hasDerivAt_id' s).const_sub X)
    have b := (dG2 (r := r) (p := p) (K := Y - s) (by linarith [hs.2])).comp s
      ((hasDerivAt_id' s).const_sub Y)
    refine HasDerivAt.hasDerivWithinAt ?_
    exact (a.sub b).congr_deriv (by ring)
  · intro s hs
    have hXs : 1/4 ≤ X - s := by linarith [hs.2]
    have hYs : 0 < Y - s := by linarith [hs.2]
    have hps : |p| ≤ 4 * (Y - s) := by linarith [hs.2]
    have q := quot_diff hXs hYs hps e1 (by simpa using e2)
    have b1 : |w / (X - s)| ≤ 4 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < X - s), div_le_iff₀ (by linarith)]; linarith
    have b2 : |p / (Y - s)| ≤ 4 := by
      rw [abs_div, abs_of_pos hYs, div_le_iff₀ hYs]; exact hps
    have l := abs_rpow_lip h1 h2 b1 b2
    have b3 := rpow_le_sixteen h1 h2 b1
    have b4 : 0 ≤ |w / (X - s)| ^ r := Real.rpow_nonneg (abs_nonneg _) _
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 - r)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have e : (X - s) * |w / (X - s)| ^ r - (Y - s) * |p / (Y - s)| ^ r =
      (X - Y) * |w / (X - s)| ^ r + (Y - s) * (|w / (X - s)| ^ r - |p / (Y - s)| ^ r) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg b4, abs_of_pos hYs]
    have hY1s : Y - s ≤ 1 := by linarith [hs.1]
    have t1 : |X - Y| * |w / (X - s)| ^ r ≤ δ2 * 16 :=
      mul_le_mul e2 b3 b4 ((abs_nonneg _).trans e2)
    have t2 : (Y - s) * |(|w / (X - s)| ^ r - |p / (Y - s)| ^ r)| ≤
        1 * |(|w / (X - s)| ^ r - |p / (Y - s)| ^ r)| :=
      mul_le_mul_of_nonneg_right hY1s (abs_nonneg _)
    linarith

/-- K |p/K|^r is antitone in K -/
lemma G1_anti {r K K' p : ℝ} (h1 : 1 < r) (hK : 0 < K) (h : K ≤ K') :
    K' * |p / K'| ^ r ≤ K * |p / K| ^ r := by
  have hK' : 0 < K' := by linarith
  have e : ∀ K : ℝ, 0 < K → K * |p / K| ^ r = |p| ^ r * K ^ (-(r - 1)) := by
    intro K hK
    rw [pers_eq hK, show -(r-1) = -r + 1 by ring, Real.rpow_add_one hK.ne']; ring
  rw [e K hK, e K' hK']
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hK h (by linarith)) (Real.rpow_nonneg (abs_nonneg _) _)

/-- K^2 |p/K|^r is monotone in K -/
lemma G2_mono {r K K' p : ℝ} (h2 : r ≤ 2) (hK : 0 ≤ K) (h : K ≤ K') :
    K ^ 2 * |p / K| ^ r ≤ K' ^ 2 * |p / K'| ^ r := by
  rcases hK.eq_or_lt with rfl | hK
  · have : 0 ≤ K' ^ 2 * |p / K'| ^ r := by positivity
    simpa using this
  have hK' : 0 < K' := by linarith
  have e : ∀ K : ℝ, 0 < K → K ^ 2 * |p / K| ^ r = |p| ^ r * K ^ (2 - r) := by
    intro K hK
    rw [pers_eq hK, show 2 - r = -r + 2 by ring, Real.rpow_add hK, Real.rpow_two]; ring
  rw [e K hK, e K' hK']
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hK.le h (by linarith)) (Real.rpow_nonneg (abs_nonneg _) _)

/-- crude step, first order -/
lemma crude1 {r Y d p : ℝ} (h1 : 1 < r) (h2 : r ≤ 2) (hd : 0 ≤ d) (hY : 0 < Y - d)
    (hp : |p| ≤ 4 * (Y - d)) :
    (Y - d) * |p / (Y - d)| ^ r - Y * |p / Y| ^ r ≤ 16 * d := by
  have hY0 : 0 < Y := by linarith
  have b2 : |p / (Y - d)| ≤ 4 := by
    rw [abs_div, abs_of_pos hY, div_le_iff₀ hY]; exact hp
  have b3 := rpow_le_sixteen h1 h2 b2
  have m := G2_mono (r := r) (p := p) h2 hY.le (by linarith : Y - d ≤ Y)
  have n : 0 ≤ |p / (Y - d)| ^ r := Real.rpow_nonneg (abs_nonneg _) _
  -- Y * f(p/Y) ≥ (Y-d)^2/Y f(p/(Y-d))
  have m2 : (Y - d) ^ 2 / Y * |p / (Y - d)| ^ r ≤ Y * |p / Y| ^ r := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hY0]; nlinarith
  have m3 : (Y - d) - (Y - d) ^ 2 / Y ≤ d := by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hY0]; nlinarith
  have m4 : 0 ≤ (Y - d) - (Y - d) ^ 2 / Y := by
    rw [sub_nonneg, div_le_iff₀ hY0]; nlinarith
  nlinarith

/-- crude step, second order -/
lemma crude2 {r X d w : ℝ} (h1 : 1 < r) (h2 : r ≤ 2) (hd : 0 ≤ d) (hX : 1/4 ≤ X - d) (hX1 : X ≤ 1)
    (hw : |w| ≤ 3/4) :
    - (2 - r) * 16 * d ≤ (X - d) ^ 2 * |w / (X - d)| ^ r - X ^ 2 * |w / X| ^ r := by
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun s : ℝ => (X - s) ^ 2 * |w / (X - s)| ^ r)
    (f' := fun s => - ((2 - r) * ((X - s) * |w / (X - s)| ^ r)))
    (s := Set.Icc 0 d) (C := (2 - r) * 16) (x := 0) (y := d)
    ?_ ?_ (convex_Icc _ _) ⟨le_refl _, hd⟩ ⟨hd, le_refl _⟩
  · simp only [sub_zero, Real.norm_eq_abs, abs_of_nonneg hd] at key
    have := (abs_le.mp key).1
    linarith
  · intro s hs
    have a := (dG2 (r := r) (p := w) (K := X - s) (by linarith [hs.2])).comp s
      ((hasDerivAt_id' s).const_sub X)
    refine HasDerivAt.hasDerivWithinAt ?_
    exact a.congr_deriv (by ring)
  · intro s hs
    have hXs : 1/4 ≤ X - s := by linarith [hs.2]
    have b1 : |w / (X - s)| ≤ 4 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < X - s), div_le_iff₀ (by linarith)]; linarith
    have b3 := rpow_le_sixteen h1 h2 b1
    have b4 : 0 ≤ |w / (X - s)| ^ r := Real.rpow_nonneg (abs_nonneg _) _
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 - r)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [abs_mul, abs_of_nonneg b4, abs_of_pos (by linarith : 0 < X - s)]
    nlinarith [hs.1]

end Swarm
