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


/-! ### the perturbation function -/

lemma rpow_bern {s x : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hx : 0 ≤ x) : x ^ s ≤ 1 + s * (x - 1) := by
  have := _root_.rpow_one_add_le_one_add_mul_self (s := x - 1) (by linarith) h0 h1
  simpa using this

/-- tangent line inequality for the concave power -/
lemma rpow_tangent {s u v : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hu : 0 ≤ u) (hv : 0 < v) :
    u ^ s ≤ v ^ s + s * v ^ (s - 1) * (u - v) := by
  have h := rpow_bern h0 h1 (div_nonneg hu hv.le)
  rw [Real.div_rpow hu hv.le, div_le_iff₀ (Real.rpow_pos_of_pos hv s)] at h
  refine h.trans (le_of_eq ?_)
  rw [Real.rpow_sub_one hv.ne']; field_simp

/-- the derivative of the perturbation function on the positive axis -/
noncomputable def kk (e v : ℝ) : ℝ := (2 - e) * v ^ (1 - e) - (2 - 3 * e) * v

lemma kk_nonneg {e v : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1/10) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ kk e v := by
  unfold kk
  have : v ≤ v ^ (1 - e) := by
    rcases hv.eq_or_lt with rfl | h
    · exact Real.rpow_nonneg le_rfl _
    · calc v = v ^ (1:ℝ) := (Real.rpow_one v).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge h hv1 (by linarith)
  nlinarith

lemma kk_le {e v : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1/10) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    kk e v ≤ 2 * e := by
  unfold kk
  have := rpow_bern (s := 1 - e) (by linarith) (by linarith) hv
  nlinarith [mul_nonneg he he]

lemma kk_mono {e u v : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1/10) (hu : 0 ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    kk e u ≤ kk e v := by
  unfold kk
  rcases (hu.trans huv).eq_or_lt with h | hv
  · have : u = v := by linarith
    rw [this]
  have t := rpow_tangent (s := 1 - e) (by linarith) (by linarith) hu hv
  have : 1 ≤ v ^ (1 - e - 1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hv hv1 (by linarith)
  have h2 : (1 - e) * (v - u) ≤ v ^ (1 - e) - u ^ (1 - e) := by
    have : (1 - e) * (v - u) * 1 ≤ (1 - e) * (v - u) * v ^ (1 - e - 1) :=
      mul_le_mul_of_nonneg_left this (mul_nonneg (by linarith) (by linarith))
    linarith
  nlinarith [mul_nonneg he he, mul_nonneg (mul_nonneg he he) (sub_nonneg.mpr huv)]

lemma kk_lip {e u v : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1/10) (hu : 1/4 ≤ u) (huv : u ≤ v) :
    kk e v - kk e u ≤ 16 * e * (v - u) := by
  unfold kk
  have hu0 : 0 < u := by linarith
  have t := rpow_tangent (s := 1 - e) (u := v) (v := u) (by linarith) (by linarith) (by linarith) hu0
  have q : u ^ (1 - e - 1) ≤ 1 + 3 * e := by
    calc u ^ (1 - e - 1) ≤ (1/4 : ℝ) ^ (1 - e - 1) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hu (by linarith)
      _ = 4 ^ e := by
          rw [show (1 - e - 1) = -e by ring, Real.rpow_neg (by norm_num), one_div,
            Real.inv_rpow (by norm_num), inv_inv]
      _ ≤ 1 + e * (4 - 1) := rpow_bern he (by linarith) (by norm_num)
      _ = _ := by ring
  have h2 : v ^ (1 - e) - u ^ (1 - e) ≤ (1 - e) * (v - u) * (1 + 3 * e) := by
    have : (1 - e) * (v - u) * u ^ (1 - e - 1) ≤ (1 - e) * (v - u) * (1 + 3 * e) :=
      mul_le_mul_of_nonneg_left q (mul_nonneg (by linarith) (by linarith))
    linarith
  have h3 : (2 - e) * (v ^ (1 - e) - u ^ (1 - e)) ≤ (2 - e) * ((1 - e) * (v - u) * (1 + 3 * e)) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have h4 : (2 - e) * ((1 - e) * (1 + 3 * e)) - (2 - 3 * e) ≤ 16 * e := by
    nlinarith [mul_nonneg he he, mul_nonneg (mul_nonneg he he) he]
  nlinarith [mul_le_mul_of_nonneg_right h4 (sub_nonneg.mpr huv)]

noncomputable def hh (e v : ℝ) : ℝ := |v| ^ (2 - e) - (1 - 3 / 2 * e) * v ^ 2

/-- its derivative -/
noncomputable def kd (e v : ℝ) : ℝ := (2 - e) * |v| ^ (2 - e - 2) * v - (2 - 3 * e) * v

lemma hh_deriv {e : ℝ} (he1 : e ≤ 1/10) (v : ℝ) : HasDerivAt (hh e) (kd e v) v := by
  have a := hasDerivAt_abs_rpow v (p := 2 - e) (by linarith)
  have b := (hasDerivAt_pow 2 v).const_mul (1 - 3 / 2 * e)
  exact (a.sub b).congr_deriv (by unfold kd; push_cast; ring)

lemma kd_pos {e v : ℝ} (hv : 0 ≤ v) (he1 : e ≤ 1/10) : kd e v = kk e v := by
  unfold kd kk
  rcases hv.eq_or_lt with rfl | h
  · rw [Real.zero_rpow (by linarith : 1 - e ≠ 0)]; ring
  · rw [abs_of_pos h, mul_assoc, ← Real.rpow_add_one h.ne']; congr 3; ring

lemma kd_neg (e v : ℝ) : kd e (-v) = - kd e v := by
  unfold kd; rw [abs_neg]; ring

lemma kd_abs {e v : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1/10) (hv : |v| ≤ 1) : |kd e v| ≤ 2 * e := by
  rcases le_total 0 v with h | h
  · rw [abs_of_nonneg h] at hv
    rw [kd_pos h he1, abs_of_nonneg (kk_nonneg he he1 h hv)]; exact kk_le he he1 h hv
  · rw [abs_of_nonpos h] at hv
    rw [← neg_neg v, kd_neg, abs_neg, kd_pos (by linarith) he1,
      abs_of_nonneg (kk_nonneg he he1 (by linarith) hv)]
    exact kk_le he he1 (by linarith) hv

lemma kd_mono {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1/10) : MonotoneOn (kd e) (Set.Icc (-1) 1) := by
  intro u hu v hv huv
  rcases le_total 0 u with h | h
  · rw [kd_pos h he1, kd_pos (h.trans huv) he1]; exact kk_mono he he1 h huv hv.2
  · have hu' : kd e u = - kk e (-u) := by rw [← kd_pos (by linarith) he1, kd_neg]; ring
    rcases le_total 0 v with h' | h'
    · have a := kk_nonneg he he1 (by linarith : 0 ≤ -u) (by linarith [hu.1])
      have b := kk_nonneg he he1 h' hv.2
      rw [hu', kd_pos h' he1]; linarith
    · have hv' : kd e v = - kk e (-v) := by rw [← kd_pos (by linarith) he1, kd_neg]; ring
      have := kk_mono he he1 (by linarith : 0 ≤ -v) (by linarith : -v ≤ -u) (by linarith [hu.1])
      rw [hu', hv']; linarith

lemma hh_convex {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1/10) : ConvexOn ℝ (Set.Icc (-1) 1) (hh e) := by
  have hd : deriv (hh e) = kd e := funext fun v => (hh_deriv he1 v).deriv
  refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
    (fun v _ => (hh_deriv he1 v).continuousAt.continuousWithinAt)
    (fun v _ => (hh_deriv he1 v).differentiableAt.differentiableWithinAt) ?_
  rw [hd]; exact (kd_mono he he1).mono interior_subset

/-- away from the origin the derivative is Lipschitz with small constant -/
lemma kd_lip {e a v : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1/10) (ha : 1/2 ≤ |a|) (ha1 : |a| ≤ 1)
    (hv : |v| ≤ 1) : |kd e v - kd e a| ≤ 16 * e * |v - a| := by
  wlog h : 0 ≤ a generalizing a v
  · have := this (a := -a) (v := -v) (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [abs_neg])
      (by linarith)
    rw [kd_neg, kd_neg] at this
    rwa [show -kd e v - -kd e a = -(kd e v - kd e a) by ring, abs_neg,
      show -v - -a = -(v - a) by ring, abs_neg] at this
  rw [abs_of_nonneg h] at ha ha1
  rcases le_total (1/4) v with h4 | h4
  · rw [kd_pos (by linarith) he1, kd_pos h he1]
    rcases le_total a v with hh | hh
    · have := kk_mono he he1 h hh ((le_abs_self v).trans hv)
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      exact kk_lip he he1 (by linarith) hh
    · have := kk_mono he he1 (by linarith : 0 ≤ v) hh ha1
      rw [abs_sub_comm, abs_sub_comm v a, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      exact kk_lip he he1 h4 hh
  · have a1 := kd_abs he he1 hv
    have a2 := kd_abs he he1 (by rwa [abs_of_nonneg h] : |a| ≤ 1)
    have a3 : 1/4 ≤ |v - a| := by rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
    calc _ ≤ |kd e v| + |kd e a| := abs_sub _ _
      _ ≤ _ := by nlinarith

/-! ### weighted Popoviciu inequality -/

lemma avg_mem {l u A B x y : ℝ} (hA : 0 < A) (hB : 0 < B) (hx : x ∈ Set.Icc l u)
    (hy : y ∈ Set.Icc l u) : (A * x + B * y) / (A + B) ∈ Set.Icc l u := by
  constructor
  · rw [le_div_iff₀ (by linarith)]; nlinarith [hx.1, hy.1]
  · rw [div_le_iff₀ (by linarith)]; nlinarith [hx.2, hy.2]

lemma conv2 {l u : ℝ} {h : ℝ → ℝ} (hc : ConvexOn ℝ (Set.Icc l u) h) {A B x y : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hx : x ∈ Set.Icc l u) (hy : y ∈ Set.Icc l u) :
    (A + B) * h ((A * x + B * y) / (A + B)) ≤ A * h x + B * h y := by
  have hs : 0 < A + B := by linarith
  have := hc.2 hx hy (show 0 ≤ A / (A+B) by positivity) (show 0 ≤ B / (A+B) by positivity)
    (by field_simp)
  simp only [smul_eq_mul] at this
  rw [show (A * x + B * y) / (A + B) = A / (A+B) * x + B / (A+B) * y by field_simp]
  calc _ ≤ (A+B) * (A / (A+B) * h x + B / (A+B) * h y) := mul_le_mul_of_nonneg_left this hs.le
    _ = _ := by field_simp

/-- chord inequality used twice -/
lemma chord2 {l u : ℝ} {h : ℝ → ℝ} (hc : ConvexOn ℝ (Set.Icc l u) h) {M z U V P Q W Z : ℝ}
    (hM : M ∈ Set.Icc l u) (hz : z ∈ Set.Icc l u) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hU : U ∈ Set.Icc M z) (hV : V ∈ Set.Icc M z) (h1 : P + Q = W + Z)
    (h2 : P * U + Q * V = W * M + Z * z) :
    P * h U + Q * h V ≤ W * h M + Z * h z := by
  rcases (hU.1.trans hU.2).eq_or_lt with e | hlt
  · have hU' : U = z := le_antisymm hU.2 (e ▸ hU.1)
    have hV' : V = z := le_antisymm hV.2 (e ▸ hV.1)
    rw [hU', hV', e]; exact le_of_eq (by rw [← add_mul, h1, add_mul])
  have hd : 0 < z - M := by linarith
  have ch : ∀ U ∈ Set.Icc M z, (z - M) * h U ≤ (z - U) * h M + (U - M) * h z := by
    intro U hU
    have := hc.2 hM hz (show 0 ≤ (z - U)/(z-M) from div_nonneg (by linarith [hU.2]) hd.le)
      (show 0 ≤ (U-M)/(z-M) from div_nonneg (by linarith [hU.1]) hd.le)
      (by field_simp; ring)
    simp only [smul_eq_mul] at this
    rw [show (z - U)/(z-M) * M + (U-M)/(z-M) * z = U by field_simp; ring] at this
    calc _ ≤ (z-M) * ((z - U)/(z-M) * h M + (U-M)/(z-M) * h z) := mul_le_mul_of_nonneg_left this hd.le
      _ = _ := by field_simp
  have a := mul_le_mul_of_nonneg_left (ch U hU) hP
  have b := mul_le_mul_of_nonneg_left (ch V hV) hQ
  have : (z - M) * (P * h U + Q * h V) ≤ (z - M) * (W * h M + Z * h z) := by
    have e1 : P * (z - U) + Q * (z - V) = W * (z - M) := by linear_combination z * h1 - h2
    have e2 : P * (U - M) + Q * (V - M) = Z * (z - M) := by linear_combination h2 - M * h1
    calc _ = P * ((z-M) * h U) + Q * ((z-M) * h V) := by ring
      _ ≤ _ := add_le_add a b
      _ = (P * (z - U) + Q * (z - V)) * h M + (P * (U - M) + Q * (V - M)) * h z := by ring
      _ = _ := by rw [e1, e2]; ring
  exact le_of_mul_le_mul_left this hd

/-- the Popoviciu functional -/
noncomputable def pop (h : ℝ → ℝ) (A B C a b c : ℝ) : ℝ :=
  A * h a + B * h b + C * h c + (A + B + C) * h ((A * a + B * b + C * c) / (A + B + C))
   - (B + C) * h ((B * b + C * c) / (B + C)) - (A + C) * h ((A * a + C * c) / (A + C))
   - (A + B) * h ((A * a + B * b) / (A + B))

lemma pop_swap1 (h : ℝ → ℝ) (A B C a b c : ℝ) : pop h A B C a b c = pop h B A C b a c := by
  unfold pop
  rw [show B * b + A * a = A * a + B * b by ring, show B + A = A + B by ring]; ring

lemma pop_swap2 (h : ℝ → ℝ) (A B C a b c : ℝ) : pop h A B C a b c = pop h A C B a c b := by
  unfold pop
  rw [show A * a + C * c + B * b = A * a + B * b + C * c by ring,
    show A + C + B = A + B + C by ring, show C * c + B * b = B * b + C * c by ring,
    show C + B = B + C by ring]; ring

lemma pop_sorted_hi {l u : ℝ} {h : ℝ → ℝ} (hc : ConvexOn ℝ (Set.Icc l u) h) {A B C a b c : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (ha : a ∈ Set.Icc l u) (hb : b ∈ Set.Icc l u)
    (hcc : c ∈ Set.Icc l u) (hab : a ≤ b) (hbc : b ≤ c)
    (hM : b ≤ (A * a + B * b + C * c) / (A + B + C)) : 0 ≤ pop h A B C a b c := by
  have hs : 0 < A + B + C := by linarith
  have hM' := hM
  rw [le_div_iff₀ hs] at hM'
  have c1 := conv2 hc hA hB ha hb
  have mem : (A * a + B * b + C * c) / (A + B + C) ∈ Set.Icc l u :=
    ⟨hb.1.trans hM, by rw [div_le_iff₀ hs]; nlinarith [ha.2, hb.2, hcc.2]⟩
  have c2 := chord2 hc (M := (A * a + B * b + C * c) / (A + B + C)) (z := c)
    (U := (B * b + C * c) / (B + C)) (V := (A * a + C * c) / (A + C)) (P := B + C) (Q := A + C)
    (W := A + B + C) (Z := C) mem hcc (by linarith) (by linarith) ?_ ?_ (by ring) (by field_simp; ring)
  · unfold pop; linarith
  · constructor
    · rw [div_le_div_iff₀ hs (by linarith)]
      nlinarith [mul_nonneg (mul_pos hA hB).le (sub_nonneg.mpr hab),
        mul_nonneg (mul_pos hA hC).le (sub_nonneg.mpr (hab.trans hbc))]
    · rw [div_le_iff₀ (by linarith)]; nlinarith
  · constructor
    · rw [div_le_div_iff₀ hs (by linarith)]
      nlinarith
    · rw [div_le_iff₀ (by linarith)]; nlinarith

lemma pop_neg (h : ℝ → ℝ) (A B C a b c : ℝ) :
    pop (fun x => h (-x)) A B C (-a) (-b) (-c) = pop h A B C a b c := by
  unfold pop
  simp only [neg_neg]
  congr 5 <;> congr 1 <;> ring

lemma pop_sorted {l u : ℝ} {h : ℝ → ℝ} (hc : ConvexOn ℝ (Set.Icc l u) h) {A B C a b c : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (ha : a ∈ Set.Icc l u) (hb : b ∈ Set.Icc l u)
    (hcc : c ∈ Set.Icc l u) (hab : a ≤ b) (hbc : b ≤ c) : 0 ≤ pop h A B C a b c := by
  rcases le_total b ((A * a + B * b + C * c) / (A + B + C)) with hM | hM
  · exact pop_sorted_hi hc hA hB hC ha hb hcc hab hbc hM
  · have hc' : ConvexOn ℝ (Set.Icc (-u) (-l)) (fun x => h (-x)) := by
      refine ⟨convex_Icc _ _, fun x hx y hy p q hp hq hpq => ?_⟩
      have := hc.2 (x := -x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (y := -y)
        ⟨by linarith [hy.2], by linarith [hy.1]⟩ hp hq hpq
      simp only [smul_eq_mul] at this ⊢
      rwa [show -(p * x + q * y) = p * -x + q * -y by ring]
    rw [← pop_neg, pop_swap1, pop_swap2, pop_swap1]
    refine pop_sorted_hi hc' hC hB hA ⟨by linarith [hcc.2], by linarith [hcc.1]⟩
      ⟨by linarith [hb.2], by linarith [hb.1]⟩ ⟨by linarith [ha.2], by linarith [ha.1]⟩
      (by linarith) (by linarith) ?_
    rw [show (C * -c + B * -b + A * -a) / (C + B + A) = -((A * a + B * b + C * c) / (A + B + C)) by
      rw [← neg_div]; congr 1 <;> ring]
    linarith

/-- weighted Popoviciu inequality -/
lemma popoviciu {l u : ℝ} {h : ℝ → ℝ} (hc : ConvexOn ℝ (Set.Icc l u) h) {A B C a b c : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (ha : a ∈ Set.Icc l u) (hb : b ∈ Set.Icc l u)
    (hcc : c ∈ Set.Icc l u) : 0 ≤ pop h A B C a b c := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3
  · exact pop_sorted hc hA hB hC ha hb hcc h1 h2
  · exact pop_sorted hc hA hB hC ha hb hcc h1 h2
  · rw [pop_swap2]; exact pop_sorted hc hA hC hB ha hcc hb h3 h2
  · rw [pop_swap2, pop_swap1]; exact pop_sorted hc hC hA hB hcc ha hb h3 h1
  · rw [pop_swap1]; exact pop_sorted hc hB hA hC hb ha hcc h1 h3
  · rw [pop_swap1, pop_swap2]; exact pop_sorted hc hB hC hA hb hcc ha h2 h3
  · rw [pop_swap1, pop_swap2, pop_swap1]; exact pop_sorted hc hC hB hA hcc hb ha h2 h1
  · rw [pop_swap1, pop_swap2, pop_swap1]; exact pop_sorted hc hC hB hA hcc hb ha h2 h1

lemma pop_sq {A B C a b c : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    pop (fun x => x ^ 2) A B C a b c = A * B * C / (A + B + C) *
      ((a - b) ^ 2 / (A + B) + (a - c) ^ 2 / (A + C) + (b - c) ^ 2 / (B + C)) := by
  unfold pop; field_simp; ring

/-- the degenerate quadratic form -/
def Th (B C a b c : ℝ) : ℝ := C * (b - c) ^ 2 + B * C * ((a - b) ^ 2 + (a - c) ^ 2)

lemma term_aux {k P S T x : ℝ} (hS : 0 < S) (hT : 0 < T) (h : k * (S * T) ≤ P) :
    k * x ^ 2 ≤ P / S * (x ^ 2 / T) := by
  rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg x)]

lemma pop_lower {e A B C a b c : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1/10) (hA : 1/6 ≤ A) (hAB : B ≤ A)
    (hBC : C ≤ B) (hC : 0 < C) (hs : A + B + C ≤ 1)
    (ha : a ∈ Set.Icc (-1) 1) (hb : b ∈ Set.Icc (-1) 1) (hc : c ∈ Set.Icc (-1) 1) :
    Th B C a b c / 24 ≤ pop (fun x => |x| ^ (2 - e)) A B C a b c := by
  have hB : 0 < B := by linarith
  have hA0 : 0 < A := by linarith
  have h1 := popoviciu (hh_convex he he1) hA0 hB hC ha hb hc
  have h2 : pop (fun x => |x| ^ (2 - e)) A B C a b c =
      pop (hh e) A B C a b c + (1 - 3/2 * e) * pop (fun x => x ^ 2) A B C a b c := by
    unfold pop hh; ring
  have h3 : Th B C a b c / 12 ≤ pop (fun x => x ^ 2) A B C a b c := by
    rw [pop_sq hA0 hB hC]
    have t1 : B * C / 12 * (a - b) ^ 2 ≤ A * B * C / (A + B + C) * ((a - b) ^ 2 / (A + B)) := by
      refine term_aux (by positivity) (by positivity) ?_
      have : (A + B + C) * (A + B) ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (mul_pos hB hC).le, mul_pos hB hC]
    have t2 : B * C / 12 * (a - c) ^ 2 ≤ A * B * C / (A + B + C) * ((a - c) ^ 2 / (A + C)) := by
      refine term_aux (by positivity) (by positivity) ?_
      have : (A + B + C) * (A + C) ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (mul_pos hB hC).le, mul_pos hB hC]
    have t3 : C / 12 * (b - c) ^ 2 ≤ A * B * C / (A + B + C) * ((b - c) ^ 2 / (B + C)) := by
      refine term_aux (by positivity) (by positivity) ?_
      have : (A + B + C) * (B + C) ≤ 2 * B := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this hC.le, mul_pos hB hC]
    unfold Th
    rw [mul_add, mul_add]; linarith
  have h4 : 0 ≤ pop (fun x => x ^ 2) A B C a b c := by
    rw [pop_sq hA0 hB hC]; positivity
  rw [h2]; nlinarith

/-! ### the second order functional -/

noncomputable def J0 (h : ℝ → ℝ) (A B C a b c : ℝ) : ℝ :=
  A ^ 2 * h a + B ^ 2 * h b + C ^ 2 * h c
   + (A + B + C) ^ 2 * h ((A * a + B * b + C * c) / (A + B + C))
   - (B + C) ^ 2 * h ((B * b + C * c) / (B + C)) - (A + C) ^ 2 * h ((A * a + C * c) / (A + C))
   - (A + B) ^ 2 * h ((A * a + B * b) / (A + B))

lemma J0_affine {A B C : ℝ} (h : ℝ → ℝ) (a b c k t : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    J0 h A B C a b c = J0 (fun x => h x - t - k * (x - a)) A B C a b c := by
  unfold J0; field_simp; ring

lemma J0_sq {A B C : ℝ} (a b c : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    J0 (fun x => x ^ 2) A B C a b c = 0 := by
  unfold J0; field_simp; ring

lemma abs_sub_tri (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  rw [sub_eq_add_neg, ← abs_neg y]; exact abs_add_le _ _

lemma mean3_mem {l u A B C x y z : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hx : x ∈ Set.Icc l u) (hy : y ∈ Set.Icc l u) (hz : z ∈ Set.Icc l u) :
    (A * x + B * y + C * z) / (A + B + C) ∈ Set.Icc l u := by
  constructor
  · rw [le_div_iff₀ (by linarith)]; nlinarith [hx.1, hy.1, hz.1]
  · rw [div_le_iff₀ (by linarith)]; nlinarith [hx.2, hy.2, hz.2]

set_option maxHeartbeats 1000000 in
lemma J0_case1 {χ : ℝ → ℝ} {κ A B C a b c : ℝ} (hκ : 0 ≤ κ) (hBA : B ≤ A) (hCB : C ≤ B)
    (hC : 0 < C) (hs : A + B + C ≤ 1)
    (ha : a ∈ Set.Icc (-1) 1) (hb : b ∈ Set.Icc (-1) 1) (hc : c ∈ Set.Icc (-1) 1)
    (h0 : χ a = 0) (hp : ∀ u ∈ Set.Icc (-1:ℝ) 1, 0 ≤ χ u)
    (hl : ∀ u ∈ Set.Icc (-1:ℝ) 1, ∀ v ∈ Set.Icc (-1:ℝ) 1, ∀ N, |u - a| ≤ N → |v - a| ≤ N →
      |χ u - χ v| ≤ κ * |u - v| * N) :
    -(11 * κ * (B * C * ((a - b) ^ 2 + (a - c) ^ 2))) ≤ J0 χ A B C a b c := by
  have hB : 0 < B := by linarith
  have hA : 0 < A := by linarith
  obtain ⟨N, hN⟩ : ∃ N, N = max |b - a| |c - a| := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := hN ▸ (abs_nonneg _).trans (le_max_left _ _)
  have nb : |b - a| ≤ N := hN ▸ le_max_left _ _
  have nc : |c - a| ≤ N := hN ▸ le_max_right _ _
  have hN2 : N ^ 2 ≤ (a - b) ^ 2 + (a - c) ^ 2 := by
    rcases max_choice |b - a| |c - a| with h | h <;> rw [hN, h, sq_abs] <;>
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c)]
  have hbc : |b - c| ≤ 2 * N := by
    rw [show b - c = (b - a) - (c - a) by ring]; exact (abs_sub_tri _ _).trans (by linarith)
  obtain ⟨nb1, nb2⟩ := abs_le.mp nb
  obtain ⟨nc1, nc2⟩ := abs_le.mp nc
  have mbc := avg_mem hB hC hb hc
  have mac := avg_mem hA hC ha hc
  have mab := avg_mem hA hB ha hb
  have mM := mean3_mem hA hB hC ha hb hc
  have haa : |a - a| ≤ 0 := by simp
  obtain ⟨U1, hU1⟩ : ∃ x, x = (B * b + C * c) / (B + C) := ⟨_, rfl⟩
  rw [← hU1] at mbc
  obtain ⟨U2, hU2⟩ : ∃ x, x = (A * a + C * c) / (A + C) := ⟨_, rfl⟩
  rw [← hU2] at mac
  obtain ⟨U3, hU3⟩ : ∃ x, x = (A * a + B * b) / (A + B) := ⟨_, rfl⟩
  rw [← hU3] at mab
  obtain ⟨M, hM⟩ : ∃ x, x = (A * a + B * b + C * c) / (A + B + C) := ⟨_, rfl⟩
  rw [← hM] at mM
  have d1 : |U1 - a| ≤ N := by
    rw [show U1 - a = (B * (b - a) + C * (c - a)) / (B + C) by rw [hU1]; field_simp; ring,
      abs_div, abs_of_pos (by linarith : 0 < B + C), div_le_iff₀ (by linarith), abs_le]
    constructor <;> nlinarith
  have x1 : |b - U1| * B ≤ C * (2 * N) := by
    rw [show b - U1 = C * (b - c) / (B + C) by rw [hU1]; field_simp; ring,
      abs_div, abs_of_pos (by linarith : 0 < B + C), div_mul_eq_mul_div,
      div_le_iff₀ (by linarith), abs_mul, abs_of_pos hC]
    nlinarith [mul_nonneg hC.le (abs_nonneg (b - c)), mul_nonneg (mul_pos hC hC).le hN0,
      mul_le_mul_of_nonneg_left hbc (mul_pos hB hC).le]
  have x2 : |c - U1| ≤ 2 * N := by
    rw [show c - U1 = -(B * (b - c) / (B + C)) by rw [hU1]; field_simp; ring, abs_neg,
      abs_div, abs_of_pos (by linarith : 0 < B + C),
      div_le_iff₀ (by linarith), abs_mul, abs_of_pos hB]
    nlinarith [mul_nonneg hC.le hN0, mul_le_mul_of_nonneg_left hbc hB.le]
  have y1 := (abs_le.mp (hl b hb U1 mbc N nb d1)).1
  have y2 := (abs_le.mp (hl c hc U1 mbc N nc d1)).1
  have y3 := (abs_le.mp (hl U1 mbc a ha N d1 (by linarith))).2
  have d2 : |U2 - a| * (A + C) ≤ C * N := by
    rw [show U2 - a = C * (c - a) / (A + C) by rw [hU2]; field_simp; ring,
      abs_div, abs_of_pos (by linarith : 0 < A + C), div_mul_cancel₀ _ (by linarith : A + C ≠ 0),
      abs_mul, abs_of_pos hC]
    exact mul_le_mul_of_nonneg_left nc hC.le
  have y4 := (abs_le.mp (hl U2 mac a ha _ le_rfl (by linarith [abs_nonneg (U2 - a)]))).2
  have d3 : |U3 - a| * (A + B) ≤ B * N := by
    rw [show U3 - a = B * (b - a) / (A + B) by rw [hU3]; field_simp; ring,
      abs_div, abs_of_pos (by linarith : 0 < A + B), div_mul_cancel₀ _ (by linarith : A + B ≠ 0),
      abs_mul, abs_of_pos hB]
    exact mul_le_mul_of_nonneg_left nb hB.le
  have d4 : |M - a| * (A + B) ≤ 2 * B * N := by
    rw [show M - a = (B * (b - a) + C * (c - a)) / (A + B + C) by rw [hM]; field_simp; ring,
      abs_div, abs_of_pos (by linarith : 0 < A + B + C), div_mul_eq_mul_div,
      div_le_iff₀ (by linarith)]
    have : |B * (b - a) + C * (c - a)| ≤ 2 * B * N := by
      rw [abs_le]; constructor <;> nlinarith
    have q : 0 ≤ 2 * B * N := by positivity
    nlinarith [abs_nonneg (B * (b - a) + C * (c - a))]
  have hAB : 0 < A + B := by linarith
  have d5 : |M - U3| * (A + B) ≤ 2 * C * N := by
    rw [show M - U3 = C * (A * (c - a) + B * (c - b)) / ((A + B + C) * (A + B)) by
        rw [hM, hU3]; field_simp; ring,
      abs_div, abs_of_pos (by positivity : 0 < (A + B + C) * (A + B)), div_mul_eq_mul_div,
      div_le_iff₀ (by positivity), abs_mul, abs_of_pos hC]
    have cb : |c - b| ≤ 2 * N := by rw [abs_sub_comm]; exact hbc
    obtain ⟨cb1, cb2⟩ := abs_le.mp cb
    have : |A * (c - a) + B * (c - b)| ≤ (A + B) * (2 * N) := by
      rw [abs_le]; constructor <;> nlinarith [mul_nonneg hA.le hN0]
    calc C * |A * (c - a) + B * (c - b)| * (A + B) ≤ C * ((A + B) * (2 * N)) * (A + B) := by gcongr
      _ ≤ 2 * C * N * ((A + B + C) * (A + B)) := by
        have : 0 ≤ C * N * (A + B) * C := by positivity
        linarith
  have y5 := (abs_le.mp (hl M mM U3 mab (2 * B * N / (A + B)) (by rwa [le_div_iff₀ hAB])
    (by rw [le_div_iff₀ hAB]; nlinarith [mul_nonneg hB.le hN0]))).1
  have y6 : 0 ≤ χ M := hp M mM
  -- collect
  have z1 : -(κ * (2 * B * C * N ^ 2)) ≤ B ^ 2 * (χ b - χ U1) := by
    have : κ * |b - U1| * N * B ^ 2 ≤ κ * (2 * B * C * N ^ 2) := by
      have := mul_le_mul_of_nonneg_left x1 (by positivity : 0 ≤ κ * N * B)
      linarith
    linarith [mul_le_mul_of_nonneg_left y1 (sq_nonneg B)]
  have z2 : -(κ * (2 * B * C * N ^ 2)) ≤ C ^ 2 * (χ c - χ U1) := by
    have : κ * |c - U1| * N * C ^ 2 ≤ κ * (2 * B * C * N ^ 2) := by
      calc κ * |c - U1| * N * C ^ 2 ≤ κ * (2 * N) * N * C ^ 2 := by gcongr
        _ = κ * (2 * C * C * N ^ 2) := by ring
        _ ≤ _ := by gcongr
    linarith [mul_le_mul_of_nonneg_left y2 (sq_nonneg C)]
  have z3 : 2 * B * C * χ U1 ≤ κ * (2 * B * C * N ^ 2) := by
    have : χ U1 ≤ κ * N * N := by
      rw [h0, sub_zero] at y3
      exact y3.trans (by gcongr)
    calc _ ≤ 2 * B * C * (κ * N * N) := by gcongr
      _ = _ := by ring
  have z4 : (A + C) ^ 2 * χ U2 ≤ κ * (B * C * N ^ 2) := by
    rw [h0, sub_zero] at y4
    calc _ ≤ (A + C) ^ 2 * (κ * |U2 - a| * |U2 - a|) := by gcongr
      _ = κ * ((|U2 - a| * (A + C)) * (|U2 - a| * (A + C))) := by ring
      _ ≤ κ * ((C * N) * (C * N)) := by gcongr
      _ = κ * (C * C * N ^ 2) := by ring
      _ ≤ _ := by gcongr
  have z5 : -(κ * (4 * B * C * N ^ 2)) ≤ (A + B) ^ 2 * (χ M - χ U3) := by
    have : κ * |M - U3| * (2 * B * N / (A + B)) * (A + B) ^ 2 ≤ κ * (4 * B * C * N ^ 2) := by
      calc _ = κ * (|M - U3| * (A + B)) * (2 * B * N) := by field_simp
        _ ≤ κ * (2 * C * N) * (2 * B * N) := by gcongr
        _ = _ := by ring
    linarith [mul_le_mul_of_nonneg_left y5 (sq_nonneg (A+B))]
  have z6 : 0 ≤ ((A + B + C) ^ 2 - (A + B) ^ 2) * χ M :=
    mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by linarith) 2)) y6
  have e : J0 χ A B C a b c = B ^ 2 * (χ b - χ U1) + C ^ 2 * (χ c - χ U1) - 2 * B * C * χ U1
      - (A + C) ^ 2 * χ U2 + (A + B) ^ 2 * (χ M - χ U3)
      + ((A + B + C) ^ 2 - (A + B) ^ 2) * χ M := by
    unfold J0; rw [← hU1, ← hU2, ← hU3, ← hM, h0]; ring
  have z7 : κ * (B * C * N ^ 2) ≤ κ * (B * C * ((a - b) ^ 2 + (a - c) ^ 2)) := by gcongr
  rw [e]; linarith

set_option maxHeartbeats 1000000 in
lemma J0_case2 {χ : ℝ → ℝ} {l A B C a b c : ℝ} (hl0 : 0 ≤ l) (hBA : B ≤ A) (hCB : C ≤ B)
    (hC : 0 < C) (hs : A + B + C ≤ 1)
    (ha : a ∈ Set.Icc (-1) 1) (hb : b ∈ Set.Icc (-1) 1) (hc : c ∈ Set.Icc (-1) 1)
    (h0 : χ a = 0) (hp : ∀ u ∈ Set.Icc (-1:ℝ) 1, 0 ≤ χ u)
    (hcv : ConvexOn ℝ (Set.Icc (-1) 1) χ)
    (hl : ∀ u ∈ Set.Icc (-1:ℝ) 1, ∀ v ∈ Set.Icc (-1:ℝ) 1, |χ u - χ v| ≤ l * |u - v|)
    (hfar : 1/2 ≤ |b - a| ∨ 1/2 ≤ |c - a|) :
    -(48 * l * Th B C a b c) ≤ J0 χ A B C a b c := by
  have hB : 0 < B := by linarith
  have hA : 0 < A := by linarith
  have hAB : 0 < A + B := by linarith
  have hAC : 0 < A + C := by linarith
  have hBC : 0 < B + C := by linarith
  have hS : 0 < A + B + C := by linarith
  have mbc := avg_mem hB hC hb hc
  have mac := avg_mem hA hC ha hc
  have mab := avg_mem hA hB ha hb
  have mM := mean3_mem hA hB hC ha hb hc
  have two : ∀ x ∈ Set.Icc (-1:ℝ) 1, ∀ y ∈ Set.Icc (-1:ℝ) 1, |x - y| ≤ 2 := by
    intro x hx y hy; rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  obtain ⟨U1, hU1⟩ : ∃ x, x = (B * b + C * c) / (B + C) := ⟨_, rfl⟩
  rw [← hU1] at mbc
  obtain ⟨U2, hU2⟩ : ∃ x, x = (A * a + C * c) / (A + C) := ⟨_, rfl⟩
  rw [← hU2] at mac
  obtain ⟨U3, hU3⟩ : ∃ x, x = (A * a + B * b) / (A + B) := ⟨_, rfl⟩
  rw [← hU3] at mab
  obtain ⟨M, hM⟩ : ∃ x, x = (A * a + B * b + C * c) / (A + B + C) := ⟨_, rfl⟩
  rw [← hM] at mM
  have hBCp : 0 < B * C := mul_pos hB hC
  have T1 : B * C / 4 ≤ Th B C a b c := by
    unfold Th
    have : 1/4 ≤ (a - b) ^ 2 + (a - c) ^ 2 := by
      rcases hfar with h | h
      · have := mul_self_le_mul_self (by norm_num) h
        rw [abs_mul_abs_self] at this; nlinarith [sq_nonneg (a - c)]
      · have := mul_self_le_mul_self (by norm_num) h
        rw [abs_mul_abs_self] at this; nlinarith [sq_nonneg (a - b)]
    nlinarith [mul_nonneg hC.le (sq_nonneg (b - c)), mul_le_mul_of_nonneg_left this hBCp.le]
  have y1 := (abs_le.mp (hl b hb U1 mbc)).1
  have y2 := (abs_le.mp (hl c hc U1 mbc)).1
  have y3 := (abs_le.mp (hl U1 mbc a ha)).2
  have x1 : |b - U1| * B ≤ 2 * C := by
    rw [show b - U1 = C * (b - c) / (B + C) by rw [hU1]; field_simp; ring,
      abs_div, abs_of_pos hBC, div_mul_eq_mul_div, div_le_iff₀ hBC, abs_mul, abs_of_pos hC]
    nlinarith [mul_le_mul_of_nonneg_left (two b hb c hc) hBCp.le, mul_pos hC hC]
  have z1 : -(l * (2 * (B * C))) ≤ B ^ 2 * (χ b - χ U1) := by
    have : l * |b - U1| * B ^ 2 ≤ l * (2 * (B * C)) := by
      calc _ = l * B * (|b - U1| * B) := by ring
        _ ≤ l * B * (2 * C) := by gcongr
        _ = _ := by ring
    linarith [mul_le_mul_of_nonneg_left y1 (sq_nonneg B)]
  have z2 : -(l * (2 * (B * C))) ≤ C ^ 2 * (χ c - χ U1) := by
    have : l * |c - U1| * C ^ 2 ≤ l * (2 * (B * C)) := by
      calc _ ≤ l * 2 * C ^ 2 := by gcongr; exact two c hc U1 mbc
        _ = l * (2 * (C * C)) := by ring
        _ ≤ _ := by gcongr
    linarith [mul_le_mul_of_nonneg_left y2 (sq_nonneg C)]
  have z3 : 2 * B * C * χ U1 ≤ l * (4 * (B * C)) := by
    rw [h0, sub_zero] at y3
    have : χ U1 ≤ l * 2 := y3.trans (by gcongr; exact two U1 mbc a ha)
    calc _ ≤ 2 * B * C * (l * 2) := by gcongr
      _ = _ := by ring
  have y6 : 0 ≤ χ M := hp M mM
  have e : J0 χ A B C a b c = B ^ 2 * (χ b - χ U1) + C ^ 2 * (χ c - χ U1) - 2 * B * C * χ U1
      + ((A + B + C) ^ 2 * χ M - (A + C) ^ 2 * χ U2 - (A + B) ^ 2 * χ U3) := by
    unfold J0; rw [← hU1, ← hU2, ← hU3, ← hM, h0]; ring
  have dab := two b hb a ha
  have dac := two c hc a ha
  rcases le_or_gt 0 ((b - a) * (c - a)) with hsg | hsg
  · -- same side: superadditivity
    obtain ⟨P, hP⟩ : ∃ x, x = a + B * (b - a) / (A + B + C) := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ x, x = a + C * (c - a) / (A + B + C) := ⟨_, rfl⟩
    have hPm : P = ((A + C) * a + B * b) / ((A + C) + B) := by rw [hP]; field_simp; ring
    have hQm : Q = ((A + B) * a + C * c) / ((A + B) + C) := by rw [hQ]; field_simp; ring
    have mP : P ∈ Set.Icc (-1:ℝ) 1 := by rw [hPm]; exact avg_mem hAC hB ha hb
    have mQ : Q ∈ Set.Icc (-1:ℝ) 1 := by rw [hQm]; exact avg_mem hAB hC ha hc
    have hsum : P + Q = a + M := by rw [hP, hQ, hM]; field_simp; ring
    have sup : χ P + χ Q ≤ χ M := by
      have hb' : 0 ≤ B / (A + B + C) := by positivity
      have hc' : 0 ≤ C / (A + B + C) := by positivity
      have eP : P - a = B / (A + B + C) * (b - a) := by rw [hP]; ring
      have eQ : Q - a = C / (A + B + C) * (c - a) := by rw [hQ]; ring
      rcases le_total 0 (b - a) with h1 | h1 <;> rcases le_total 0 (c - a) with h2 | h2
      · have p1 := mul_nonneg hb' h1
        have p2 := mul_nonneg hc' h2
        have := chord2 hcv (M := a) (z := M) (U := P) (V := Q) (P := 1) (Q := 1) (W := 1) (Z := 1)
          ha mM (by norm_num) (by norm_num) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          rfl (by linarith)
        rw [h0] at this; linarith
      · have hz : (b - a) * (c - a) = 0 := le_antisymm (mul_nonpos_of_nonneg_of_nonpos h1 h2) hsg
        rcases mul_eq_zero.mp hz with h | h
        · have : P = a := by have := eP; rw [h, mul_zero] at this; linarith
          rw [this, h0, show Q = M by linarith]; linarith
        · have : Q = a := by have := eQ; rw [h, mul_zero] at this; linarith
          rw [this, h0, show P = M by linarith]; linarith
      · have hz : (b - a) * (c - a) = 0 := le_antisymm (mul_nonpos_of_nonpos_of_nonneg h1 h2) hsg
        rcases mul_eq_zero.mp hz with h | h
        · have : P = a := by have := eP; rw [h, mul_zero] at this; linarith
          rw [this, h0, show Q = M by linarith]; linarith
        · have : Q = a := by have := eQ; rw [h, mul_zero] at this; linarith
          rw [this, h0, show P = M by linarith]; linarith
      · have p1 := mul_nonneg hb' (neg_nonneg.mpr h1)
        have p2 := mul_nonneg hc' (neg_nonneg.mpr h2)
        have := chord2 hcv (M := M) (z := a) (U := P) (V := Q) (P := 1) (Q := 1) (W := 1) (Z := 1)
          mM ha (by norm_num) (by norm_num) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          rfl (by linarith)
        rw [h0] at this; linarith
    have dP : |P - U3| * (A + B) ≤ 2 * (B * C) / (A + B + C) := by
      rw [show P - U3 = -(B * C * (b - a) / ((A + B + C) * (A + B))) by
          rw [hP, hU3]; field_simp; ring, abs_neg, abs_div,
        abs_of_pos (by positivity : 0 < (A + B + C) * (A + B)), abs_mul, abs_of_pos hBCp,
        div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hS]
      have := mul_le_mul_of_nonneg_left dab (by positivity : 0 ≤ B * C * ((A + B) * (A + B + C)))
      linarith
    have dQ : |Q - U2| * (A + C) ≤ 2 * (B * C) / (A + B + C) := by
      rw [show Q - U2 = -(B * C * (c - a) / ((A + B + C) * (A + C))) by
          rw [hQ, hU2]; field_simp; ring, abs_neg, abs_div,
        abs_of_pos (by positivity : 0 < (A + B + C) * (A + C)), abs_mul, abs_of_pos hBCp,
        div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hS]
      have := mul_le_mul_of_nonneg_left dac (by positivity : 0 ≤ B * C * ((A + C) * (A + B + C)))
      linarith
    have w1 := (abs_le.mp (hl P mP U3 mab)).1
    have w2 := (abs_le.mp (hl Q mQ U2 mac)).1
    have v1 : -(l * (2 * (B * C))) ≤ (A + B) ^ 2 * (χ P - χ U3) := by
      have : l * |P - U3| * (A + B) ^ 2 ≤ l * (2 * (B * C)) := by
        calc _ = l * (A + B) * (|P - U3| * (A + B)) := by ring
          _ ≤ l * (A + B) * (2 * (B * C) / (A + B + C)) := by gcongr
          _ = l * (2 * (B * C)) * ((A + B) / (A + B + C)) := by ring
          _ ≤ l * (2 * (B * C)) * 1 := by
            gcongr; rw [div_le_one hS]; linarith
          _ = _ := mul_one _
      linarith [mul_le_mul_of_nonneg_left w1 (sq_nonneg (A + B))]
    have v2 : -(l * (2 * (B * C))) ≤ (A + C) ^ 2 * (χ Q - χ U2) := by
      have : l * |Q - U2| * (A + C) ^ 2 ≤ l * (2 * (B * C)) := by
        calc _ = l * (A + C) * (|Q - U2| * (A + C)) := by ring
          _ ≤ l * (A + C) * (2 * (B * C) / (A + B + C)) := by gcongr
          _ = l * (2 * (B * C)) * ((A + C) / (A + B + C)) := by ring
          _ ≤ l * (2 * (B * C)) * 1 := by
            gcongr; rw [div_le_one hS]; linarith
          _ = _ := mul_one _
      linarith [mul_le_mul_of_nonneg_left w2 (sq_nonneg (A + C))]
    have q1 : (A + B) ^ 2 * χ P ≤ (A + B + C) ^ 2 * χ P := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2) (hp P mP)
    have q2 : (A + C) ^ 2 * χ Q ≤ (A + B + C) ^ 2 * χ Q := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2) (hp Q mQ)
    have q3 := mul_le_mul_of_nonneg_left sup (sq_nonneg (A + B + C))
    have T2 := mul_le_mul_of_nonneg_left T1 hl0
    rw [e]; linarith
  · -- opposite sides
    have hbcf : 1/2 ≤ |b - c| := by
      have e1 : |b - c| = |b - a| + |c - a| := by
        rcases le_total 0 (b - a) with h1 | h1
        · have h2 : c - a < 0 := by by_contra h; rw [not_lt] at h; nlinarith
          rw [abs_of_nonneg h1, abs_of_neg h2, abs_of_nonneg (by linarith)]; ring
        · have h2 : 0 < c - a := by by_contra h; rw [not_lt] at h; nlinarith
          rw [abs_of_nonpos h1, abs_of_pos h2, abs_of_nonpos (by linarith)]; ring
      have := abs_nonneg (b - a); have := abs_nonneg (c - a)
      rcases hfar with h | h <;> linarith
    have T3 : C / 4 ≤ Th B C a b c := by
      have := mul_self_le_mul_self (by norm_num) hbcf
      rw [abs_mul_abs_self] at this
      have s1 : 0 ≤ B * C * ((a - b) ^ 2 + (a - c) ^ 2) := by positivity
      unfold Th; nlinarith [mul_le_mul_of_nonneg_left this hC.le]
    have w1 := (abs_le.mp (hl M mM U3 mab)).1
    have w2 := (abs_le.mp (hl U2 mac a ha)).2
    rw [h0, sub_zero] at w2
    have dM : |M - U3| * (A + B + C) ≤ 2 * C := by
      rw [show M - U3 = C * (c - U3) / (A + B + C) by rw [hM, hU3]; field_simp; ring,
        abs_div, abs_of_pos hS, div_mul_cancel₀ _ hS.ne', abs_mul, abs_of_pos hC]
      linarith [mul_le_mul_of_nonneg_left (two c hc U3 mab) hC.le]
    have dU : |U2 - a| * (A + C) ≤ 2 * C := by
      rw [show U2 - a = C * (c - a) / (A + C) by rw [hU2]; field_simp; ring,
        abs_div, abs_of_pos hAC, div_mul_cancel₀ _ hAC.ne', abs_mul, abs_of_pos hC]
      linarith [mul_le_mul_of_nonneg_left dac hC.le]
    have v1 : -(l * (2 * C)) ≤ (A + B) ^ 2 * (χ M - χ U3) := by
      have : l * |M - U3| * (A + B) ^ 2 ≤ l * (2 * C) := by
        calc _ ≤ l * |M - U3| * ((A + B + C) * 1) := by
              gcongr; rw [sq]; exact mul_le_mul (by linarith) (by linarith) hAB.le hS.le
          _ = l * (|M - U3| * (A + B + C)) := by ring
          _ ≤ _ := by gcongr
      linarith [mul_le_mul_of_nonneg_left w1 (sq_nonneg (A + B))]
    have v2 : (A + C) ^ 2 * χ U2 ≤ l * (2 * C) := by
      calc _ ≤ (A + C) ^ 2 * (l * |U2 - a|) := by gcongr
        _ = l * (A + C) * (|U2 - a| * (A + C)) := by ring
        _ ≤ l * 1 * (2 * C) := by gcongr; linarith
        _ = _ := by ring
    have q1 : (A + B) ^ 2 * χ M ≤ (A + B + C) ^ 2 * χ M := by
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) 2) y6
    have T2 := mul_le_mul_of_nonneg_left T1 hl0
    have T4 := mul_le_mul_of_nonneg_left T3 hl0
    have T5 : 0 ≤ l * Th B C a b c := mul_nonneg hl0 (by linarith)
    rw [e]; linarith

/-- the second order functional is bounded below by a small multiple of the degenerate form -/
lemma J0_lower {e A B C a b c : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1/10) (hBA : B ≤ A) (hCB : C ≤ B)
    (hC : 0 < C) (hs : A + B + C ≤ 1)
    (ha : a ∈ Set.Icc (-1) 1) (hb : b ∈ Set.Icc (-1) 1) (hc : c ∈ Set.Icc (-1) 1)
    (hmax : 1/2 ≤ |a| ∨ |b| = 1 ∨ |c| = 1) :
    -(192 * e * Th B C a b c) ≤ J0 (fun x => |x| ^ (2 - e)) A B C a b c := by
  have hB : 0 < B := by linarith
  have hA : 0 < A := by linarith
  have h1 : J0 (fun x => |x| ^ (2 - e)) A B C a b c =
      J0 (hh e) A B C a b c + (1 - 3/2 * e) * J0 (fun x => x ^ 2) A B C a b c := by
    unfold J0 hh; ring
  rw [h1, J0_sq a b c hA hB hC, mul_zero, add_zero,
    J0_affine (hh e) a b c (kd e a) (hh e a) hA hB hC]
  set χ : ℝ → ℝ := fun x => hh e x - hh e a - kd e a * (x - a) with hχ
  have hder : ∀ x, HasDerivAt χ (kd e x - kd e a) x := fun x => by
    have := ((hh_deriv he1 x).sub_const (hh e a)).sub
      (((hasDerivAt_id' x).sub_const a).const_mul (kd e a))
    exact this.congr_deriv (by ring)
  have habs : ∀ {x : ℝ}, x ∈ Set.Icc (-1:ℝ) 1 → |x| ≤ 1 := fun hx => abs_le.mpr hx
  have h0 : χ a = 0 := by simp [hχ]
  have hcv : ConvexOn ℝ (Set.Icc (-1) 1) χ := by
    have hd : deriv χ = fun x => kd e x - kd e a := funext fun v => (hder v).deriv
    refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
      (fun v _ => (hder v).continuousAt.continuousWithinAt)
      (fun v _ => (hder v).differentiableAt.differentiableWithinAt) ?_
    rw [hd]
    intro x hx y hy hxy
    have := kd_mono he he1 (interior_subset hx) (interior_subset hy) hxy
    simp only; linarith
  have hp : ∀ u ∈ Set.Icc (-1:ℝ) 1, 0 ≤ χ u := by
    intro u hu
    have hc0 : ContinuousOn χ (Set.uIcc a u) := fun v _ => (hder v).continuousAt.continuousWithinAt
    rcases lt_trichotomy a u with h | h | h
    · obtain ⟨x, hx, hxe⟩ := exists_hasDerivAt_eq_slope χ (fun x => kd e x - kd e a) h
        (fun v _ => (hder v).continuousAt.continuousWithinAt) (fun x _ => hder x)
      have m := kd_mono he he1 ha ⟨by linarith [hx.1, ha.1], by linarith [hx.2, hu.2]⟩ hx.1.le
      have : 0 ≤ (χ u - χ a) / (u - a) := by rw [← hxe]; linarith
      rw [h0, sub_zero] at this
      by_contra hn; rw [not_le] at hn
      exact absurd this (not_le.mpr (div_neg_of_neg_of_pos hn (by linarith)))
    · rw [← h, h0]
    · obtain ⟨x, hx, hxe⟩ := exists_hasDerivAt_eq_slope χ (fun x => kd e x - kd e a) h
        (fun v _ => (hder v).continuousAt.continuousWithinAt) (fun x _ => hder x)
      have m := kd_mono he he1 (a := x) (b := a) ⟨by linarith [hx.1, hu.1], by linarith [hx.2, ha.2]⟩
        ha hx.2.le
      have : (χ a - χ u) / (a - u) ≤ 0 := by rw [← hxe]; linarith
      rw [h0, zero_sub] at this
      by_contra hn; rw [not_le] at hn
      exact absurd this (not_le.mpr (div_pos (by linarith) (by linarith)))
  rcases le_or_gt (1/2) |a| with haa | haa
  · have := J0_case1 (χ := χ) (κ := 16 * e) (by linarith) hBA hCB hC hs ha hb hc h0 hp ?_
    · refine le_trans ?_ this
      have s1 : 0 ≤ C * (b - c) ^ 2 := by positivity
      have s2 : 0 ≤ B * C * ((a - b) ^ 2 + (a - c) ^ 2) := by positivity
      unfold Th
      nlinarith [mul_nonneg he s1, mul_nonneg he s2]
    · intro u hu v hv N hun hvn
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := χ)
        (f' := fun x => kd e x - kd e a) (s := Set.Icc (-1) 1 ∩ Set.Icc (a - N) (a + N))
        (C := 16 * e * N) (x := v) (y := u)
        (fun x _ => (hder x).hasDerivWithinAt) ?_ ((convex_Icc _ _).inter (convex_Icc _ _))
        ⟨hv, by obtain ⟨q1, q2⟩ := abs_le.mp hvn; constructor <;> linarith⟩
        ⟨hu, by obtain ⟨q1, q2⟩ := abs_le.mp hun; constructor <;> linarith⟩
      · rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
        linarith
      · intro x hx
        rw [Real.norm_eq_abs]
        refine (kd_lip he he1 haa (habs ha) (habs hx.1)).trans ?_
        have : |x - a| ≤ N := abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
        gcongr
  · have := J0_case2 (χ := χ) (l := 4 * e) (by linarith) hBA hCB hC hs ha hb hc h0 hp hcv ?_ ?_
    · refine le_trans (le_of_eq (by ring)) this
    · intro u hu v hv
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := χ)
        (f' := fun x => kd e x - kd e a) (s := Set.Icc (-1) 1)
        (C := 4 * e) (x := v) (y := u)
        (fun x _ => (hder x).hasDerivWithinAt) ?_ (convex_Icc _ _) hv hu
      · simpa [Real.norm_eq_abs] using this
      · intro x hx
        rw [Real.norm_eq_abs]
        refine (abs_sub_tri _ _).trans ?_
        linarith [kd_abs he he1 (habs hx), kd_abs he he1 (habs ha)]
    · rcases hmax with h | h | h
      · linarith
      · left; have := abs_sub_abs_le_abs_sub b a; linarith
      · right; have := abs_sub_abs_le_abs_sub c a; linarith

/-! ### the pointwise inequality -/

/-- the Hlawka slack -/
def PP (A B C d1 d2 d3 : ℝ) : ℝ :=
  d1 * (2 * A - d2 - d3) + d2 * (2 * B - d1 - d3) + d3 * (2 * C - d1 - d2)

lemma P_bounds {A B C d1 d2 d3 : ℝ} (hA : 1/6 ≤ A) (hBA : B ≤ A) (hCB : C ≤ B) (hC : 0 < C)
    (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (h3 : 0 ≤ d3) (h12 : d1 + d2 ≤ 2 * C) (h13 : d1 + d3 ≤ 2 * B)
    (h23 : d2 + d3 ≤ 2 * A) (hg : d1 + d2 + d3 ≤ B + C) :
    0 ≤ PP A B C d1 d2 d3 ∧ d1 ≤ 18 * PP A B C d1 d2 d3 ∧ d2 * B ≤ 3 * PP A B C d1 d2 d3 ∧
    d2 * (d1 + d2 + d3) ≤ 3 * PP A B C d1 d2 d3 ∧ d3 * C ≤ 3 * PP A B C d1 d2 d3 := by
  have p1 : 0 ≤ d1 * (2 * A - d2 - d3) := mul_nonneg h1 (by linarith)
  have p2 : 0 ≤ d2 * (2 * B - d1 - d3) := mul_nonneg h2 (by linarith)
  have p3 : 0 ≤ d3 * (2 * C - d1 - d2) := mul_nonneg h3 (by linarith)
  obtain ⟨g, hgd⟩ : ∃ g, g = d1 + d2 + d3 := ⟨_, rfl⟩
  have hB : 0 < B := by linarith
  have g0 : 0 ≤ g := by linarith
  have cases : (g ≤ 2 * C ∧ g ^ 2 ≤ 3 * PP A B C d1 d2 d3) ∨
      (2 * C ≤ g ∧ 2 * (g * C) ≤ 3 * PP A B C d1 d2 d3) := by
    rcases le_total g (2 * C) with h | h
    · left; refine ⟨h, ?_⟩
      have q1 : d1 * d1 ≤ d1 * (2 * A - d2 - d3) := mul_le_mul_of_nonneg_left (by linarith) h1
      have q2 : d2 * d2 ≤ d2 * (2 * B - d1 - d3) := mul_le_mul_of_nonneg_left (by linarith) h2
      have q3 : d3 * d3 ≤ d3 * (2 * C - d1 - d2) := mul_le_mul_of_nonneg_left (by linarith) h3
      unfold PP; rw [hgd]
      nlinarith [sq_nonneg (d1 - d2), sq_nonneg (d1 - d3), sq_nonneg (d2 - d3)]
    · right; refine ⟨h, ?_⟩
      have q1 : d1 * (g - 2 * C + d1) ≤ d1 * (2 * A - d2 - d3) :=
        mul_le_mul_of_nonneg_left (by linarith) h1
      have q2 : d2 * (g - 2 * C + d2) ≤ d2 * (2 * B - d1 - d3) :=
        mul_le_mul_of_nonneg_left (by linarith) h2
      obtain ⟨t, ht⟩ : ∃ t, t = d1 + d2 := ⟨_, rfl⟩
      have e3 : d3 * (2 * C - d1 - d2) = (g - t) * (2 * C - t) := by rw [hgd, ht]; ring
      have q4 : t ^ 2 / 2 ≤ d1 ^ 2 + d2 ^ 2 := by rw [ht]; nlinarith [sq_nonneg (d1 - d2)]
      have q5 : t * (g - 2 * C) + t ^ 2 / 2 + (g - t) * (2 * C - t) ≤ PP A B C d1 d2 d3 := by
        unfold PP; rw [e3]
        have : t * (g - 2 * C) = d1 * (g - 2 * C) + d2 * (g - 2 * C) := by rw [ht]; ring
        nlinarith
      nlinarith [sq_nonneg (3 * t - 4 * C), mul_nonneg hC.le (sub_nonneg.mpr h)]
  have hP : 0 ≤ PP A B C d1 d2 d3 := by unfold PP; linarith
  refine ⟨hP, ?_, ?_, ?_, ?_⟩
  · rcases le_total g (1/6) with h | h
    · have : d1 * (1/6) ≤ d1 * (2 * A - d2 - d3) := mul_le_mul_of_nonneg_left (by linarith) h1
      unfold PP; linarith
    · rcases cases with ⟨_, c⟩ | ⟨_, c⟩
      · nlinarith
      · nlinarith
  · rcases le_total g B with h | h
    · have : d2 * B ≤ d2 * (2 * B - d1 - d3) := mul_le_mul_of_nonneg_left (by linarith) h2
      unfold PP; linarith
    · rcases cases with ⟨_, c⟩ | ⟨_, c⟩
      · have : d2 * B ≤ g * g := mul_le_mul (by linarith) h hB.le g0
        linarith
      · have : d2 * B ≤ (2 * C) * g := mul_le_mul (by linarith) h hB.le (by linarith)
        linarith
  · rw [← hgd]
    rcases cases with ⟨_, c⟩ | ⟨_, c⟩
    · have : d2 * g ≤ g * g := mul_le_mul_of_nonneg_right (by linarith) g0
      linarith
    · have : d2 * g ≤ (2 * C) * g := mul_le_mul_of_nonneg_right (by linarith) g0
      linarith
  · rcases cases with ⟨_, c⟩ | ⟨_, c⟩
    · rcases le_total g C with h | h
      · have : d3 * C ≤ d3 * (2 * C - d1 - d2) := mul_le_mul_of_nonneg_left (by linarith) h3
        unfold PP; linarith
      · have : d3 * C ≤ g * g := mul_le_mul (by linarith) h hC.le g0
        linarith
    · have : d3 * C ≤ g * C := mul_le_mul_of_nonneg_right (by linarith) hC.le
      have : 0 ≤ g * C := by positivity
      linarith

/-- one step of the comparison -/
lemma step {r X Y d w p δ1 δ2 T ι : ℝ} (h1 : 1 < r) (h2 : r ≤ 2) (hd : 0 ≤ d) (hX : 1/4 ≤ X - d)
    (hX1 : X ≤ 1) (hY : 0 < Y) (hYd : 0 ≤ Y - d) (hY1 : Y ≤ 1) (hw : |w| ≤ 3/4) (hp : |p| ≤ Y)
    (e1 : |w - p| ≤ δ1) (e2 : |X - Y| ≤ δ2)
    (hι : (ι = 1 ∧ Y / 4 ≤ Y - d) ∨ (ι = 0 ∧ d ≤ T))
    (hT0 : 0 ≤ T) (hT : (4 * δ1 + 18 * δ2) * d ≤ T) :
    (ι * (Y - d) * |p / (Y - d)| ^ r - Y * |p / Y| ^ r - 8 * T ≤
      (X - d) * |w / (X - d)| ^ r - X * |w / X| ^ r) ∧
    ((Y - d) ^ 2 * |p / (Y - d)| ^ r - Y ^ 2 * |p / Y| ^ r - (2 - r) * (16 * T) ≤
      (X - d) ^ 2 * |w / (X - d)| ^ r - X ^ 2 * |w / X| ^ r) := by
  have hδ2 : 0 ≤ δ2 := (abs_nonneg _).trans e2
  have hδ1 : 0 ≤ δ1 := (abs_nonneg _).trans e1
  have hr : 0 ≤ 2 - r := by linarith
  rcases hι with ⟨rfl, hg⟩ | ⟨rfl, hb⟩
  · have hYd' : 0 < Y - d := by linarith
    have hp' : |p| ≤ 4 * (Y - d) := by linarith
    have a := dd1 h1 h2 hd hX hYd' hw hp' e1 e2
    have b := dd2 h1 h2 hd hX hYd' hY1 hw hp' e1 e2
    have hdd : 0 ≤ δ2 * d := mul_nonneg hδ2 hd
    have hdd1 : 0 ≤ δ1 * d := mul_nonneg hδ1 hd
    constructor
    · rw [one_mul]; linarith
    · have : (2 - r) * (16 * δ2 + 8 * (4 * δ1 + 16 * δ2)) * d ≤ (2 - r) * (16 * T) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hr
      linarith
  · have a := G1_anti (r := r) (p := w) h1 (by linarith : 0 < X - d) (by linarith : X - d ≤ X)
    have b := G2_mono (r := r) (p := p) h2 hYd (by linarith : Y - d ≤ Y)
    have c := crude2 h1 h2 hd hX hX1 hw
    have n : 0 ≤ Y * |p / Y| ^ r := by positivity
    constructor
    · rw [zero_mul, zero_mul]; linarith
    · have : (2 - r) * (16 * d) ≤ (2 - r) * (16 * T) :=
        mul_le_mul_of_nonneg_left (by linarith) hr
      linarith

set_option maxHeartbeats 4000000 in
/-- normalised pointwise inequality -/
lemma key_norm {e A B C d1 d2 d3 a b c ι1 ι2 ι3 : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1/1000000000)
    (hA : 1/6 ≤ A) (hBA : B ≤ A) (hCB : C ≤ B) (hC : 0 < C)
    (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (h3 : 0 ≤ d3) (h12 : d1 + d2 ≤ 2 * C) (h13 : d1 + d3 ≤ 2 * B)
    (h23 : d2 + d3 ≤ 2 * A) (hDA : A ≤ A + B + C - d3 - d2 - d1)
    (hS : (A + B + C - d3 - d2 - d1) + A + B + C = 1)
    (hK1 : 0 ≤ B + C - d1) (hK2 : 0 ≤ A + C - d2) (hK3 : 0 ≤ A + B - d3)
    (hι1 : (ι1 = 1 ∧ (B + C) / 4 ≤ B + C - d1) ∨ (ι1 = 0 ∧ B + C - d1 < (B + C) / 4))
    (hι2 : (ι2 = 1 ∧ (A + C) / 4 ≤ A + C - d2) ∨ (ι2 = 0 ∧ A + C - d2 < (A + C) / 4))
    (hι3 : (ι3 = 1 ∧ (A + B) / 4 ≤ A + B - d3) ∨ (ι3 = 0 ∧ A + B - d3 < (A + B) / 4))
    (ha : a ∈ Set.Icc (-1) 1) (hb : b ∈ Set.Icc (-1) 1) (hc : c ∈ Set.Icc (-1) 1)
    (hmax : |a| = 1 ∨ |b| = 1 ∨ |c| = 1) :
    ((B + C - d1) ^ 2 + 1/30000 * (ι1 * (B + C - d1))) *
        |(B * b + C * c) / (B + C - d1)| ^ (2 - e) +
    ((A + C - d2) ^ 2 + 1/30000 * (ι2 * (A + C - d2))) *
        |(A * a + C * c) / (A + C - d2)| ^ (2 - e) +
    ((A + B - d3) ^ 2 + 1/30000 * (ι3 * (A + B - d3))) *
        |(A * a + B * b) / (A + B - d3)| ^ (2 - e) ≤
    ((A + B + C - d3 - d2 - d1) ^ 2 + 1/30000 * (A + B + C - d3 - d2 - d1)
        + PP A B C d1 d2 d3 / 8) *
        |(A * a + B * b + C * c) / (A + B + C - d3 - d2 - d1)| ^ (2 - e) +
    (A ^ 2 + 1/30000 * A + PP A B C d1 d2 d3 / 8) * |a| ^ (2 - e) +
    (B ^ 2 + 1/30000 * B + PP A B C d1 d2 d3 / 8) * |b| ^ (2 - e) +
    (C ^ 2 + 1/30000 * C + PP A B C d1 d2 d3 / 8) * |c| ^ (2 - e) := by
  have hB : 0 < B := by linarith
  have hA0 : 0 < A := by linarith
  have hAB : 0 < A + B := by linarith
  have hAC : 0 < A + C := by linarith
  have hBC : 0 < B + C := by linarith
  have hr1 : 1 < 2 - e := by linarith
  have hr2 : 2 - e ≤ 2 := by linarith
  obtain ⟨P0, P1, P2, P3, P4⟩ := P_bounds hA hBA hCB hC h1 h2 h3 h12 h13 h23 (by linarith)
  obtain ⟨P, hP⟩ : ∃ P, P = PP A B C d1 d2 d3 := ⟨_, rfl⟩
  rw [← hP] at P0 P1 P2 P3 P4 ⊢
  have aa : |a| ≤ 1 := abs_le.mpr ha
  have ab : |b| ≤ 1 := abs_le.mpr hb
  have ac : |c| ≤ 1 := abs_le.mpr hc
  have wA : |A * a| ≤ A := by rw [abs_mul, abs_of_pos hA0]; nlinarith
  have wB : |B * b| ≤ B := by rw [abs_mul, abs_of_pos hB]; nlinarith
  have wC : |C * c| ≤ C := by rw [abs_mul, abs_of_pos hC]; nlinarith
  have p1 : |B * b + C * c| ≤ B + C := (abs_add_le _ _).trans (by linarith)
  have p2 : |A * a + C * c| ≤ A + C := (abs_add_le _ _).trans (by linarith)
  have p3 : |A * a + B * b| ≤ A + B := (abs_add_le _ _).trans (by linarith)
  have pw : |A * a + B * b + C * c| ≤ 3/4 := (abs_add_le _ _).trans (by linarith)
  -- step 3
  have s3 := step (X := A + B + C) (Y := A + B) (d := d3) (w := A * a + B * b + C * c)
    (p := A * a + B * b) (δ1 := C) (δ2 := C) (T := 66 * P) (ι := ι3) hr1 hr2 h3 (by linarith)
    (by linarith) hAB hK3 (by linarith) pw p3
    (by rw [show A * a + B * b + C * c - (A * a + B * b) = C * c by ring]; exact wC)
    (by rw [show A + B + C - (A + B) = C by ring, abs_of_pos hC])
    (by
      rcases hι3 with h | ⟨h, h'⟩
      · exact Or.inl h
      · refine Or.inr ⟨h, ?_⟩
        have : 1/8 ≤ C := by linarith
        nlinarith)
    (by linarith) (by linarith)
  have s2 := step (X := A + B + C - d3) (Y := A + C) (d := d2) (w := A * a + B * b + C * c)
    (p := A * a + C * c) (δ1 := B) (δ2 := B + (d1 + d2 + d3)) (T := 120 * P) (ι := ι2)
    hr1 hr2 h2 (by linarith)
    (by linarith) hAC hK2 (by linarith) pw p2
    (by rw [show A * a + B * b + C * c - (A * a + C * c) = B * b by ring]; exact wB)
    (by rw [show A + B + C - d3 - (A + C) = B - d3 by ring, abs_le]; constructor <;> linarith)
    (by
      rcases hι2 with h | ⟨h, h'⟩
      · exact Or.inl h
      · refine Or.inr ⟨h, ?_⟩
        have : 1/8 ≤ d2 := by linarith
        have : 1/8 * d2 ≤ (d1 + d2 + d3) * d2 := mul_le_mul_of_nonneg_right (by linarith) h2
        linarith)
    (by linarith) (by linarith)
  -- step 1, crude
  have c1 : ι1 * (B + C - d1) * |(B * b + C * c) / (B + C - d1)| ^ (2 - e)
      - (B + C) * |(B * b + C * c) / (B + C)| ^ (2 - e) ≤ 16 * d1 := by
    rcases hι1 with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rw [one_mul]; exact crude1 hr1 hr2 h1 (by linarith) (by linarith)
    · have : 0 ≤ (B + C) * |(B * b + C * c) / (B + C)| ^ (2 - e) := by positivity
      rw [zero_mul, zero_mul]; linarith
  have c2 := G1_anti (r := 2 - e) (p := A * a + B * b + C * c) hr1
    (by linarith : 0 < A + B + C - d3 - d2 - d1) (by linarith :
      A + B + C - d3 - d2 - d1 ≤ A + B + C - d3 - d2)
  have c3 := G2_mono (r := 2 - e) (p := B * b + C * c) hr2 hK1 (by linarith : B + C - d1 ≤ B + C)
  have c4 := crude2 (X := A + B + C - d3 - d2) (w := A * a + B * b + C * c) hr1 hr2 h1
    (by linarith) (by linarith) pw
  have c4' : (2 - (2 - e)) * 16 * d1 ≤ e * (288 * P) := by
    have := mul_le_mul_of_nonneg_left P1 he
    linarith
  have j := J0_lower (a := a) (b := b) (c := c) he (by linarith) hBA hCB hC (by linarith) ha hb hc
    (by rcases hmax with h | h | h
        · left; rw [h]; norm_num
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h))
  have q := pop_lower (a := a) (b := b) (c := c) he (by linarith) hA hBA hCB hC (by linarith)
    ha hb hc
  have T0 : 0 ≤ Th B C a b c := by unfold Th; positivity
  have na : 0 ≤ |a| ^ (2 - e) := Real.rpow_nonneg (abs_nonneg _) _
  have nb : 0 ≤ |b| ^ (2 - e) := Real.rpow_nonneg (abs_nonneg _) _
  have nc : 0 ≤ |c| ^ (2 - e) := Real.rpow_nonneg (abs_nonneg _) _
  have nw : 0 ≤ |(A * a + B * b + C * c) / (A + B + C - d3 - d2 - d1)| ^ (2 - e) :=
    Real.rpow_nonneg (abs_nonneg _) _
  have sum1 : 1 ≤ |(A * a + B * b + C * c) / (A + B + C - d3 - d2 - d1)| ^ (2 - e)
      + |a| ^ (2 - e) + |b| ^ (2 - e) + |c| ^ (2 - e) := by
    rcases hmax with h | h | h <;> rw [h, Real.one_rpow] <;> linarith
  have final1 := mul_le_mul_of_nonneg_left sum1 P0
  have eT : e * Th B C a b c ≤ 1/1000000000 * Th B C a b c := mul_le_mul_of_nonneg_right he1 T0
  have eP : e * P ≤ 1/1000000000 * P := mul_le_mul_of_nonneg_right he1 P0
  have eP0 : 0 ≤ e * P := mul_nonneg he P0
  have s31 := s3.1
  have s32 := s3.2
  have s21 := s2.1
  have s22 := s2.2
  clear s3 s2
  unfold J0 at j
  unfold pop at q
  simp only at j q
  generalize |(A * a + B * b + C * c) / (A + B + C - d3 - d2 - d1)| ^ (2 - e) = z0 at *
  generalize |(A * a + B * b + C * c) / (A + B + C - d3 - d2)| ^ (2 - e) = z1 at *
  generalize |(A * a + B * b + C * c) / (A + B + C - d3)| ^ (2 - e) = z2 at *
  generalize |(A * a + B * b + C * c) / (A + B + C)| ^ (2 - e) = z3 at *
  generalize |(B * b + C * c) / (B + C - d1)| ^ (2 - e) = y1 at *
  generalize |(A * a + C * c) / (A + C - d2)| ^ (2 - e) = y2 at *
  generalize |(A * a + B * b) / (A + B - d3)| ^ (2 - e) = y3 at *
  generalize |(B * b + C * c) / (B + C)| ^ (2 - e) = x1 at *
  generalize |(A * a + C * c) / (A + C)| ^ (2 - e) = x2 at *
  generalize |(A * a + B * b) / (A + B)| ^ (2 - e) = x3 at *
  generalize |a| ^ (2 - e) = fa at *
  generalize |b| ^ (2 - e) = fb at *
  generalize |c| ^ (2 - e) = fc at *
  generalize Th B C a b c = θ at *
  have R1 : ι1 * (B + C - d1) * y1 + ι2 * (A + C - d2) * y2 + ι3 * (A + B - d3) * y3 + θ / 24 ≤
      (A + B + C - d3 - d2 - d1) * z0 + A * fa + B * fb + C * fc + 1776 * P := by linarith
  have R2 : (B + C - d1) ^ 2 * y1 + (A + C - d2) ^ 2 * y2 + (A + B - d3) ^ 2 * y3 ≤
      (A + B + C - d3 - d2 - d1) ^ 2 * z0 + A ^ 2 * fa + B ^ 2 * fb + C ^ 2 * fc
        + 192 * (e * θ) + 4000 * (e * P) := by linarith
  clear j q s31 s32 s21 s22 c1 c2 c3 c4 c4' na nb nc nw sum1
  linarith

end Swarm
