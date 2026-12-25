import Mathlib

/-!
# Conjecture 6.6 of arXiv:2610.23785 is false

The conjecture: if the Nakano space `L^{p(·)}(0,1)`, `p(·) : (0,1) → [1,2]`, is Hornich-Hlawka, then
`p(·)` is constant almost everywhere.  We prove (`hornichHlawka_of_near_two`) that the space is
Hornich-Hlawka for EVERY measurable exponent with values in `[2 - 10⁻⁹, 2]`.

Idea: with norms `L₁ ≥ L₂ ≥ L₃ ≥ L₄` of `x, y, z, x+y+z` (sorted) and `K₁, K₂, K₃` of the pair sums,
normalised to `∑ L = ∑ K = 1`, there are multipliers, independent of the exponent `r ∈ [2-10⁻⁹, 2]`,
with `∑ b_j |pair_j / K_j|^r ≤ ∑ a_i |w_i / L_i|^r` pointwise and `∑ a_i ≤ ∑ b_j`.
Integrating this gives the inequality.
-/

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

/-- existence of multipliers, uniform in the exponent -/
lemma multipliers {L1 L2 L3 L4 K1 K2 K3 : ℝ} (h12 : L2 ≤ L1) (h23 : L3 ≤ L2) (h34 : L4 ≤ L3)
    (h4 : 0 < L4) (hL : L1 + L2 + L3 + L4 = 1) (hK : K1 + K2 + K3 = 1)
    (k1 : 0 ≤ K1) (k2 : 0 ≤ K2) (k3 : 0 ≤ K3) (t0 : L1 ≤ L2 + L3 + L4)
    (t1 : K1 ≤ L3 + L4) (t1' : K1 ≤ L1 + L2) (t2 : K2 ≤ L2 + L4) (t2' : K2 ≤ L1 + L3)
    (t3 : K3 ≤ L2 + L3) (t3' : K3 ≤ L1 + L4) :
    ∃ a1 a2 a3 a4 b1 b2 b3 : ℝ, 0 ≤ a1 ∧ 0 ≤ a2 ∧ 0 ≤ a3 ∧ 0 ≤ a4 ∧ 0 ≤ b1 ∧ 0 ≤ b2 ∧ 0 ≤ b3 ∧
      a1 + a2 + a3 + a4 ≤ b1 + b2 + b3 ∧ 0 < b1 + b2 + b3 ∧
      (K1 = 0 → b1 = 0) ∧ (K2 = 0 → b2 = 0) ∧ (K3 = 0 → b3 = 0) ∧
      ∀ r : ℝ, 2 - 1/1000000000 ≤ r → r ≤ 2 → ∀ u v w : ℝ,
        b1 * |(v + w) / K1| ^ r + b2 * |(u + w) / K2| ^ r + b3 * |(u + v) / K3| ^ r ≤
        a1 * |(u + v + w) / L1| ^ r + a2 * |u / L2| ^ r + a3 * |v / L3| ^ r + a4 * |w / L4| ^ r := by
  have ex : ∀ Y K : ℝ, ∃ ι : ℝ, (ι = 1 ∧ Y / 4 ≤ K) ∨ (ι = 0 ∧ K < Y / 4) := by
    intro Y K
    rcases le_or_gt (Y / 4) K with h | h
    · exact ⟨1, Or.inl ⟨rfl, h⟩⟩
    · exact ⟨0, Or.inr ⟨rfl, h⟩⟩
  obtain ⟨ι1, hι1⟩ := ex (L3 + L4) K1
  obtain ⟨ι2, hι2⟩ := ex (L2 + L4) K2
  obtain ⟨ι3, hι3⟩ := ex (L2 + L3) K3
  have i1 : 0 ≤ ι1 := by rcases hι1 with h | h <;> rw [h.1] <;> norm_num
  have i2 : 0 ≤ ι2 := by rcases hι2 with h | h <;> rw [h.1] <;> norm_num
  have i3 : 0 ≤ ι3 := by rcases hι3 with h | h <;> rw [h.1] <;> norm_num
  obtain ⟨d1, hd1⟩ : ∃ d, d = L3 + L4 - K1 := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ d, d = L2 + L4 - K2 := ⟨_, rfl⟩
  obtain ⟨d3, hd3⟩ : ∃ d, d = L2 + L3 - K3 := ⟨_, rfl⟩
  have eK1 : L3 + L4 - d1 = K1 := by rw [hd1]; ring
  have eK2 : L2 + L4 - d2 = K2 := by rw [hd2]; ring
  have eK3 : L2 + L3 - d3 = K3 := by rw [hd3]; ring
  have eD : L2 + L3 + L4 - d3 - d2 - d1 = L1 := by rw [hd1, hd2, hd3]; linarith
  have pL2 : 0 < L2 := by linarith
  have pL3 : 0 < L3 := by linarith
  have pL1 : 0 < L1 := by linarith
  have hA : 1/6 ≤ L2 := by linarith
  obtain ⟨P0, P1, P2, P3, P4⟩ := P_bounds (A := L2) (B := L3) (C := L4) (d1 := d1) (d2 := d2)
    (d3 := d3) hA h23 h34 h4 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have eP : PP L2 L3 L4 d1 d2 d3 = K1 ^ 2 + K2 ^ 2 + K3 ^ 2 - (L1 ^ 2 + L2 ^ 2 + L3 ^ 2 + L4 ^ 2) := by
    rw [← eD, ← eK1, ← eK2, ← eK3]; unfold PP; ring
  obtain ⟨P, hP⟩ : ∃ P, P = PP L2 L3 L4 d1 d2 d3 := ⟨_, rfl⟩
  have key := fun e he he1 a b c => key_norm (e := e) (a := a) (b := b) (c := c) (ι1 := ι1)
    (ι2 := ι2) (ι3 := ι3) he he1 hA h23 h34 h4 (d1 := d1) (d2 := d2) (d3 := d3) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by rw [eK1]; exact hι1)
    (by rw [eK2]; exact hι2) (by rw [eK3]; exact hι3)
  rw [eK1, eK2, eK3, eD] at key
  rw [← hP] at P0 P1 P2 P3 P4 eP key
  have B1 : K1 - ι1 * K1 ≤ 24 * P := by
    rcases hι1 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> linarith
  have B2 : K2 - ι2 * K2 ≤ 24 * P := by
    rcases hι2 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · linarith
    · have : 1/8 ≤ d2 := by linarith
      have : 1/8 * d2 ≤ (d1 + d2 + d3) * d2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
  have B3 : K3 - ι3 * K3 ≤ 24 * P := by
    rcases hι3 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · linarith
    · have : 1/8 ≤ L4 := by linarith
      have : d3 * (1/8) ≤ d3 * L4 := mul_le_mul_of_nonneg_left this (by linarith)
      linarith
  have sqpos : 0 < K1 ^ 2 + K2 ^ 2 + K3 ^ 2 := by
    nlinarith [sq_nonneg (K1 - K2), sq_nonneg (K1 - K3), sq_nonneg (K2 - K3)]
  have n1 : 0 ≤ ι1 * K1 := mul_nonneg i1 k1
  have n2 : 0 ≤ ι2 * K2 := mul_nonneg i2 k2
  have n3 : 0 ≤ ι3 * K3 := mul_nonneg i3 k3
  refine ⟨L1 ^ 2 + 1/30000 * L1 + P / 8, L2 ^ 2 + 1/30000 * L2 + P / 8,
    L3 ^ 2 + 1/30000 * L3 + P / 8, L4 ^ 2 + 1/30000 * L4 + P / 8,
    K1 ^ 2 + 1/30000 * (ι1 * K1), K2 ^ 2 + 1/30000 * (ι2 * K2), K3 ^ 2 + 1/30000 * (ι3 * K3),
    by positivity, by positivity, by positivity, by positivity, by positivity, by positivity,
    by positivity, by linarith, by linarith, fun h => by rw [h]; ring, fun h => by rw [h]; ring,
    fun h => by rw [h]; ring, ?_⟩
  intro r hr1 hr2 u v w
  obtain ⟨e, he⟩ : ∃ e, e = 2 - r := ⟨_, rfl⟩
  have hre : r = 2 - e := by rw [he]; ring
  rw [hre]
  have he0 : 0 ≤ e := by linarith
  have hr0 : 2 - e ≠ 0 := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = max |u / L2| (max |v / L3| |w / L4|) := ⟨_, rfl⟩
  have tu : |u / L2| ≤ t := ht ▸ le_max_left _ _
  have tv : |v / L3| ≤ t := ht ▸ (le_max_left _ _).trans (le_max_right _ _)
  have tw : |w / L4| ≤ t := ht ▸ (le_max_right _ _).trans (le_max_right _ _)
  have t0 : 0 ≤ t := (abs_nonneg _).trans tu
  rcases t0.eq_or_lt with h0 | tpos
  · rw [← h0] at tu tv tw
    have zu : u = 0 := by
      have := abs_eq_zero.mp (le_antisymm tu (abs_nonneg _))
      rcases div_eq_zero_iff.mp this with h | h
      · exact h
      · linarith
    have zv : v = 0 := by
      have := abs_eq_zero.mp (le_antisymm tv (abs_nonneg _))
      rcases div_eq_zero_iff.mp this with h | h
      · exact h
      · linarith
    have zw : w = 0 := by
      have := abs_eq_zero.mp (le_antisymm tw (abs_nonneg _))
      rcases div_eq_zero_iff.mp this with h | h
      · exact h
      · linarith
    simp [zu, zv, zw, Real.zero_rpow hr0]
  · have mem : ∀ x : ℝ, |x| ≤ t → x / t ∈ Set.Icc (-1:ℝ) 1 := by
      intro x hx
      refine abs_le.mp ?_
      rw [abs_div, abs_of_pos tpos, div_le_one tpos]; exact hx
    have one : ∀ x : ℝ, t = |x| → |x / t| = 1 := by
      intro x hx
      rw [abs_div, abs_of_pos tpos, ← hx, div_self tpos.ne']
    have k := key e he0 (by linarith) (u / L2 / t) (v / L3 / t) (w / L4 / t) (mem _ tu) (mem _ tv)
      (mem _ tw) (by
        rcases max_choice |u / L2| (max |v / L3| |w / L4|) with h | h
        · exact Or.inl (one _ (ht.trans h))
        · rcases max_choice |v / L3| |w / L4| with h' | h'
          · exact Or.inr (Or.inl (one _ (ht.trans (h.trans h'))))
          · exact Or.inr (Or.inr (one _ (ht.trans (h.trans h')))))
    have sc : ∀ x y : ℝ, y = x / t → |x| ^ (2 - e) = t ^ (2 - e) * |y| ^ (2 - e) := by
      intro x y hy
      rw [← Real.mul_rpow t0 (abs_nonneg _), hy, abs_div, abs_of_pos tpos, mul_div_cancel₀ _ tpos.ne']
    rw [sc ((v + w) / K1) ((L3 * (v / L3 / t) + L4 * (w / L4 / t)) / K1) (by field_simp),
      sc ((u + w) / K2) ((L2 * (u / L2 / t) + L4 * (w / L4 / t)) / K2) (by field_simp),
      sc ((u + v) / K3) ((L2 * (u / L2 / t) + L3 * (v / L3 / t)) / K3) (by field_simp),
      sc ((u + v + w) / L1) ((L2 * (u / L2 / t) + L3 * (v / L3 / t) + L4 * (w / L4 / t)) / L1)
        (by field_simp),
      sc (u / L2) (u / L2 / t) rfl, sc (v / L3) (v / L3 / t) rfl, sc (w / L4) (w / L4 / t) rfl]
    have := mul_le_mul_of_nonneg_left k (Real.rpow_nonneg t0 (2 - e))
    linarith

/-! ### Nakano spaces -/

open MeasureTheory ENNReal

/-- Lebesgue measure on the interval `(0,1)`. -/
noncomputable def unitMeasure : Measure ℝ := volume.restrict (Set.Ioo 0 1)

/-- The modular `∫₀¹ |f(t)|^{p(t)} dt`, with values in `[0,∞]`. -/
noncomputable def modular (p f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal (|f t| ^ p t) ∂unitMeasure

/-- `f` belongs to the Nakano space `L^{p(·)}(0,1)`: it is measurable and
`∫₀¹ |f(t)/l|^{p(t)} dt` is finite for some `l > 0`. -/
def MemNakano (p f : ℝ → ℝ) : Prop :=
  AEMeasurable f unitMeasure ∧ ∃ l : ℝ, 0 < l ∧ modular p (fun t => f t / l) < ⊤

/-- The Luxemburg norm `inf {l > 0 : ∫₀¹ |f(t)/l|^{p(t)} dt ≤ 1}`. -/
noncomputable def nakanoNorm (p f : ℝ → ℝ) : ℝ :=
  sInf {l : ℝ | 0 < l ∧ modular p (fun t => f t / l) ≤ 1}

/-- The Nakano space `L^{p(·)}(0,1)` is Hornich-Hlawka:
`‖x+y‖+‖y+z‖+‖z+x‖ ≤ ‖x‖+‖y‖+‖z‖+‖x+y+z‖` for all its elements. -/
def IsHornichHlawka (p : ℝ → ℝ) : Prop :=
  ∀ x y z : ℝ → ℝ, MemNakano p x → MemNakano p y → MemNakano p z →
    nakanoNorm p (fun t => x t + y t) + nakanoNorm p (fun t => y t + z t)
        + nakanoNorm p (fun t => z t + x t) ≤
      nakanoNorm p x + nakanoNorm p y + nakanoNorm p z + nakanoNorm p (fun t => x t + y t + z t)

/-- **Conjecture 6.6 of arXiv:2610.23785.** If the Nakano space `L^{p(·)}(0,1)` with a (measurable)
variable exponent `p(·) : (0,1) → [1,2]` is Hornich-Hlawka, then `p(·)` is constant almost
everywhere. -/
def Statement : Prop :=
  ∀ p : ℝ → ℝ, Measurable p → (∀ t ∈ Set.Ioo (0:ℝ) 1, p t ∈ Set.Icc (1:ℝ) 2) →
    IsHornichHlawka p → ∃ c : ℝ, ∀ᵐ t ∂unitMeasure, p t = c

section
variable {p : ℝ → ℝ}

lemma ae_unit {q : ℝ → Prop} (h : ∀ t ∈ Set.Ioo (0:ℝ) 1, q t) : ∀ᵐ t ∂unitMeasure, q t :=
  (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall h)

lemma modular_mono (hp : ∀ t ∈ Set.Ioo (0:ℝ) 1, p t ∈ Set.Icc (1:ℝ) 2) {f g : ℝ → ℝ}
    (h : ∀ t, |f t| ≤ |g t|) : modular p f ≤ modular p g := by
  refine lintegral_mono_ae (ae_unit fun t ht => ?_)
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (h t) (by linarith [(hp t ht).1]))

lemma modular_scale_le (hp : ∀ t ∈ Set.Ioo (0:ℝ) 1, p t ∈ Set.Icc (1:ℝ) 2) (f : ℝ → ℝ) {s : ℝ}
    (hs : 1 ≤ s) : modular p (fun t => s * f t) ≤ ENNReal.ofReal (s ^ 2) * modular p f := by
  unfold modular
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (ae_unit fun t ht => ?_)
  simp only
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ s), Real.mul_rpow (by linarith) (abs_nonneg _),
    ← Real.rpow_two s]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hs (hp t ht).2)
    (Real.rpow_nonneg (abs_nonneg _) _)

lemma modular_scale_ge (hp : ∀ t ∈ Set.Ioo (0:ℝ) 1, p t ∈ Set.Icc (1:ℝ) 2) (f : ℝ → ℝ) {s : ℝ}
    (hs : 1 ≤ s) : ENNReal.ofReal s * modular p f ≤ modular p (fun t => s * f t) := by
  unfold modular
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (ae_unit fun t ht => ?_)
  simp only
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ s), Real.mul_rpow (by linarith) (abs_nonneg _)]
  have : s ≤ s ^ p t := by
    calc s = s ^ (1:ℝ) := (Real.rpow_one s).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hs (hp t ht).1
  exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg (abs_nonneg _) _)

lemma norm_set_bdd (f : ℝ → ℝ) : BddBelow {l : ℝ | 0 < l ∧ modular p (fun t => f t / l) ≤ 1} :=
  ⟨0, fun _ h => h.1.le⟩

lemma norm_nonneg' (f : ℝ → ℝ) : 0 ≤ nakanoNorm p f := Real.sInf_nonneg fun _ h => h.1.le

lemma norm_set_nonempty (hp : ∀ t ∈ Set.Ioo (0:ℝ) 1, p t ∈ Set.Icc (1:ℝ) 2) {f : ℝ → ℝ}
    (hf : MemNakano p f) : {l : ℝ | 0 < l ∧ modular p (fun t => f t / l) ≤ 1}.Nonempty := by
  obtain ⟨_, l, hl, hfin⟩ := hf
  obtain ⟨R, hR⟩ : ∃ R, R = (modular p (fun t => f t / l)).toReal := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := hR ▸ ENNReal.toReal_nonneg
  have hm : modular p (fun t => f t / l) = ENNReal.ofReal R := by
    rw [hR, ENNReal.ofReal_toReal hfin.ne]
  refine ⟨(1 + R) * l, by positivity, ?_⟩
  have h := modular_scale_ge hp (fun t => f t / ((1 + R) * l)) (s := 1 + R) (by linarith)
  have e : (fun t => (1 + R) * (f t / ((1 + R) * l))) = fun t => f t / l := by
    funext t; field_simp
  rw [e, hm] at h
  by_contra hn
  rw [not_le] at hn
  have h1 : ENNReal.ofReal (1 + R) * 1 ≤ ENNReal.ofReal R := (mul_le_mul_right hn.le _).trans h
  rw [mul_one, ENNReal.ofReal_le_ofReal_iff hR0] at h1
  linarith

lemma modular_le_of_gt (hp : ∀ t ∈ Set.Ioo (0:ℝ) 1, p t ∈ Set.Icc (1:ℝ) 2) {f : ℝ → ℝ}
    (hf : MemNakano p f) {l : ℝ} (hl : nakanoNorm p f < l) :
    modular p (fun t => f t / l) ≤ 1 := by
  obtain ⟨l', ⟨h0, h1⟩, h2⟩ := exists_lt_of_csInf_lt (norm_set_nonempty hp hf) hl
  refine (modular_mono hp fun t => ?_).trans h1
  rw [abs_div, abs_div, abs_of_pos h0, abs_of_pos (h0.trans h2)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) h0 h2.le

lemma norm_le {f : ℝ → ℝ} {l : ℝ} (hl : 0 < l) (h : modular p (fun t => f t / l) ≤ 1) :
    nakanoNorm p f ≤ l := csInf_le (norm_set_bdd f) ⟨hl, h⟩

lemma modular_norm_le (hp : ∀ t ∈ Set.Ioo (0:ℝ) 1, p t ∈ Set.Icc (1:ℝ) 2) {f : ℝ → ℝ}
    (hf : MemNakano p f) (hN : 0 < nakanoNorm p f) :
    modular p (fun t => f t / nakanoNorm p f) ≤ 1 := by
  obtain ⟨N, hNe⟩ : ∃ N, N = nakanoNorm p f := ⟨_, rfl⟩
  rw [← hNe] at hN ⊢
  have h : ∀ s : ℝ, 1 < s → modular p (fun t => f t / N) ≤ ENNReal.ofReal (s ^ 2) := by
    intro s hs
    have h1 := modular_le_of_gt hp hf (l := s * N) (by rw [← hNe]; nlinarith)
    have h2 := modular_scale_le hp (fun t => f t / (s * N)) hs.le
    have e : (fun t => s * (f t / (s * N))) = fun t => f t / N := by
      funext t; have : s ≠ 0 := by linarith
      field_simp
    rw [e] at h2
    calc _ ≤ _ := h2
      _ ≤ ENNReal.ofReal (s ^ 2) * 1 := mul_le_mul_right h1 _
      _ = _ := mul_one _
  have hlim : Filter.Tendsto (fun s : ℝ => ENNReal.ofReal (s ^ 2)) (nhdsWithin 1 (Set.Ioi 1))
      (nhds (ENNReal.ofReal (1 ^ 2))) :=
    ((ENNReal.continuous_ofReal.comp (continuous_pow 2)).tendsto 1).mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => h s hs)
  simpa using this

lemma one_le_modular (hp : ∀ t ∈ Set.Ioo (0:ℝ) 1, p t ∈ Set.Icc (1:ℝ) 2) {f : ℝ → ℝ}
    {K : ℝ} (hK : 0 < K) (h : K ≤ nakanoNorm p f) : 1 ≤ modular p (fun t => f t / K) := by
  by_contra hn
  rw [not_le] at hn
  obtain ⟨R, hR⟩ : ∃ R, R = (modular p (fun t => f t / K)).toReal := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := hR ▸ ENNReal.toReal_nonneg
  have hm : modular p (fun t => f t / K) = ENNReal.ofReal R := by
    rw [hR, ENNReal.ofReal_toReal (hn.trans ENNReal.one_lt_top).ne]
  have hR1 : R < 1 := by
    rw [hm] at hn; exact ENNReal.ofReal_lt_one.mp hn
  -- s = 1 + (1-R)/4
  obtain ⟨s, hs⟩ : ∃ s, s = 1 + (1 - R) / 4 := ⟨_, rfl⟩
  have hs1 : 1 < s := by linarith
  have hsR : s ^ 2 * R ≤ 1 := by rw [hs]; nlinarith [mul_nonneg hR0 (sub_nonneg.mpr hR1.le), mul_nonneg (mul_nonneg hR0 hR0) (sub_nonneg.mpr hR1.le)]
  have h2 := modular_scale_le hp (fun t => f t / K) hs1.le
  rw [hm, ← ENNReal.ofReal_mul (by positivity)] at h2
  have e : (fun t => s * (f t / K)) = fun t => f t / (K / s) := by
    funext t; have : s ≠ 0 := by linarith
    field_simp
  rw [e] at h2
  have h3 : nakanoNorm p f ≤ K / s := norm_le (by positivity)
    (h2.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hsR))
  have h4 : K / s < K := div_lt_self hK hs1
  linarith

lemma theta_le_modular (hp : ∀ t ∈ Set.Ioo (0:ℝ) 1, p t ∈ Set.Icc (1:ℝ) 2) {f : ℝ → ℝ}
    {K θ : ℝ} (hK : 0 < K) (hθ : 1 ≤ θ) (h : θ * K = nakanoNorm p f) :
    ENNReal.ofReal θ ≤ modular p (fun t => f t / K) := by
  have h1 := one_le_modular hp (f := f) (K := θ * K) (by positivity) h.le
  have h2 := modular_scale_ge hp (fun t => f t / (θ * K)) hθ
  have e : (fun t => θ * (f t / (θ * K))) = fun t => f t / K := by
    funext t; have : θ ≠ 0 := by linarith
    field_simp
  rw [e] at h2
  calc ENNReal.ofReal θ = ENNReal.ofReal θ * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_right h1 _
    _ ≤ _ := h2

lemma norm_neg' (f : ℝ → ℝ) : nakanoNorm p (fun t => - f t) = nakanoNorm p f := by
  unfold nakanoNorm modular
  simp only [neg_div, abs_neg]

lemma aemeas_term (hpm : Measurable p) {f : ℝ → ℝ} (hf : AEMeasurable f unitMeasure) (l : ℝ) :
    AEMeasurable (fun t => ENNReal.ofReal (|f t / l| ^ p t)) unitMeasure := by
  have h1 : AEMeasurable (fun t => |f t / l|) unitMeasure :=
    (continuous_abs.measurable.comp_aemeasurable (hf.div_const l))
  exact (h1.pow hpm.aemeasurable).ennreal_ofReal

lemma modular_add_le (hpm : Measurable p) (hp : ∀ t ∈ Set.Ioo (0:ℝ) 1, p t ∈ Set.Icc (1:ℝ) 2)
    {f g : ℝ → ℝ} (hf : AEMeasurable f unitMeasure) {k l : ℝ} (hk : 0 < k) (hl : 0 < l) :
    modular p (fun t => (f t + g t) / (k + l)) ≤
      ENNReal.ofReal (k / (k + l)) * modular p (fun t => f t / k) +
      ENNReal.ofReal (l / (k + l)) * modular p (fun t => g t / l) := by
  unfold modular
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left' ((aemeas_term hpm hf k).const_mul _)]
  refine lintegral_mono_ae (ae_unit fun t ht => ?_)
  simp only
  have hkl : 0 < k + l := by linarith
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc := (convexOn_rpow (hp t ht).1).2 (x := |f t / k|) (Set.mem_Ici.mpr (abs_nonneg _))
    (y := |g t / l|) (Set.mem_Ici.mpr (abs_nonneg _)) (show 0 ≤ k / (k + l) by positivity) (show 0 ≤ l / (k + l) by positivity)
    (by field_simp)
  simp only [smul_eq_mul] at hc
  refine le_trans (Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith [(hp t ht).1])) hc
  rw [show (f t + g t) / (k + l) = k / (k + l) * (f t / k) + l / (k + l) * (g t / l) by field_simp]
  refine (abs_add_le _ _).trans (le_of_eq ?_)
  rw [abs_mul, abs_mul, abs_of_pos (show 0 < k / (k + l) by positivity),
    abs_of_pos (show 0 < l / (k + l) by positivity)]

lemma mem_add (hpm : Measurable p) (hp : ∀ t ∈ Set.Ioo (0:ℝ) 1, p t ∈ Set.Icc (1:ℝ) 2)
    {f g : ℝ → ℝ} (hf : MemNakano p f) (hg : MemNakano p g) :
    MemNakano p (fun t => f t + g t) := by
  obtain ⟨mf, k, hk, fk⟩ := hf
  obtain ⟨mg, l, hl, gl⟩ := hg
  refine ⟨mf.add mg, k + l, by linarith, (modular_add_le hpm hp mf hk hl).trans_lt ?_⟩
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top fk,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top gl⟩

lemma mem_neg {f : ℝ → ℝ} (hf : MemNakano p f) : MemNakano p (fun t => - f t) := by
  obtain ⟨mf, k, hk, fk⟩ := hf
  refine ⟨mf.neg, k, hk, ?_⟩
  unfold modular at fk ⊢
  simpa only [neg_div, abs_neg] using fk

lemma norm_add (hpm : Measurable p) (hp : ∀ t ∈ Set.Ioo (0:ℝ) 1, p t ∈ Set.Icc (1:ℝ) 2)
    {f g : ℝ → ℝ} (hf : MemNakano p f) (hg : MemNakano p g) :
    nakanoNorm p (fun t => f t + g t) ≤ nakanoNorm p f + nakanoNorm p g := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hk : 0 < nakanoNorm p f + ε / 2 := by linarith [norm_nonneg' (p := p) f]
  have hl : 0 < nakanoNorm p g + ε / 2 := by linarith [norm_nonneg' (p := p) g]
  have h1 := modular_le_of_gt hp hf (l := nakanoNorm p f + ε / 2) (by linarith)
  have h2 := modular_le_of_gt hp hg (l := nakanoNorm p g + ε / 2) (by linarith)
  have h := modular_add_le hpm hp (g := g) hf.1 hk hl
  have h3 := norm_le (p := p) (f := fun t => f t + g t) (add_pos hk hl) (h.trans ?_)
  · linarith
  · calc _ ≤ ENNReal.ofReal _ * 1 + ENNReal.ofReal _ * 1 :=
          add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h2 _)
      _ = 1 := by
          rw [mul_one, mul_one, ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div,
            div_self (add_pos hk hl).ne', ENNReal.ofReal_one]

lemma lint3 {F G H : ℝ → ℝ≥0∞} (hF : AEMeasurable F unitMeasure) (hG : AEMeasurable G unitMeasure) :
    ∫⁻ t, F t ∂unitMeasure + ∫⁻ t, G t ∂unitMeasure + ∫⁻ t, H t ∂unitMeasure =
      ∫⁻ t, (F t + G t + H t) ∂unitMeasure := by
  have h : AEMeasurable (fun t => F t + G t) unitMeasure := hF.add hG
  rw [lintegral_add_left' h, lintegral_add_left' hF]

lemma lint4 {F G H I : ℝ → ℝ≥0∞} (hF : AEMeasurable F unitMeasure)
    (hG : AEMeasurable G unitMeasure) (hH : AEMeasurable H unitMeasure) :
    ∫⁻ t, F t ∂unitMeasure + ∫⁻ t, G t ∂unitMeasure + ∫⁻ t, H t ∂unitMeasure
      + ∫⁻ t, I t ∂unitMeasure = ∫⁻ t, (F t + G t + H t + I t) ∂unitMeasure := by
  have h : AEMeasurable (fun t => F t + G t + H t) unitMeasure := (hF.add hG).add hH
  rw [lintegral_add_left' h, lint3 hF hG]

/-- The sorted case. -/
lemma sorted_case (hpm : Measurable p)
    (hp' : ∀ t ∈ Set.Ioo (0:ℝ) 1, p t ∈ Set.Icc (2 - 1/1000000000 : ℝ) 2)
    {u v w : ℝ → ℝ} (hu : MemNakano p u) (hv : MemNakano p v) (hw : MemNakano p w)
    (h12 : nakanoNorm p u ≤ nakanoNorm p (fun t => u t + v t + w t))
    (h23 : nakanoNorm p v ≤ nakanoNorm p u) (h34 : nakanoNorm p w ≤ nakanoNorm p v) :
    nakanoNorm p (fun t => v t + w t) + nakanoNorm p (fun t => u t + w t)
      + nakanoNorm p (fun t => u t + v t) ≤
    nakanoNorm p (fun t => u t + v t + w t) + nakanoNorm p u + nakanoNorm p v + nakanoNorm p w := by
  have hp : ∀ t ∈ Set.Ioo (0:ℝ) 1, p t ∈ Set.Icc (1:ℝ) 2 := fun t ht =>
    ⟨by linarith [(hp' t ht).1], (hp' t ht).2⟩
  have huv := mem_add hpm hp hu hv
  have huw := mem_add hpm hp hu hw
  have hvw := mem_add hpm hp hv hw
  have hs := mem_add hpm hp huv hw
  have t0 := norm_add hpm hp huv hw
  have t1 := norm_add hpm hp hv hw
  have t2 := norm_add hpm hp hu hw
  have t3 := norm_add hpm hp hu hv
  have t1' := norm_add hpm hp hs (mem_neg hu)
  have t2' := norm_add hpm hp hs (mem_neg hv)
  have t3' := norm_add hpm hp hs (mem_neg hw)
  rw [norm_neg', show (fun t => u t + v t + w t + -u t) = fun t => v t + w t by funext t; ring]
    at t1'
  rw [norm_neg', show (fun t => u t + v t + w t + -v t) = fun t => u t + w t by funext t; ring]
    at t2'
  rw [norm_neg', show (fun t => u t + v t + w t + -w t) = fun t => u t + v t by funext t; ring]
    at t3'
  have n4 := norm_nonneg' (p := p) w
  have m1 := norm_nonneg' (p := p) (fun t => v t + w t)
  have m2 := norm_nonneg' (p := p) (fun t => u t + w t)
  have m3 := norm_nonneg' (p := p) (fun t => u t + v t)
  obtain ⟨L1, hL1⟩ : ∃ L, L = nakanoNorm p (fun t => u t + v t + w t) := ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L, L = nakanoNorm p u := ⟨_, rfl⟩
  obtain ⟨L3, hL3⟩ : ∃ L, L = nakanoNorm p v := ⟨_, rfl⟩
  obtain ⟨L4, hL4⟩ : ∃ L, L = nakanoNorm p w := ⟨_, rfl⟩
  obtain ⟨K1, hK1⟩ : ∃ L, L = nakanoNorm p (fun t => v t + w t) := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ L, L = nakanoNorm p (fun t => u t + w t) := ⟨_, rfl⟩
  obtain ⟨K3, hK3⟩ : ∃ L, L = nakanoNorm p (fun t => u t + v t) := ⟨_, rfl⟩
  rw [← hL1, ← hL2, ← hL3, ← hL4, ← hK1, ← hK2, ← hK3]
  rw [← hL1, ← hL2] at h12
  rw [← hL2, ← hL3] at h23
  rw [← hL3, ← hL4] at h34
  rw [← hL1, ← hK3, ← hL4] at t0
  rw [← hK1, ← hL3, ← hL4] at t1
  rw [← hK2, ← hL2, ← hL4] at t2
  rw [← hK3, ← hL2, ← hL3] at t3
  rw [← hK1, ← hL1, ← hL2] at t1'
  rw [← hK2, ← hL1, ← hL3] at t2'
  rw [← hK3, ← hL1, ← hL4] at t3'
  rw [← hL4] at n4
  rw [← hK1] at m1
  rw [← hK2] at m2
  rw [← hK3] at m3
  by_contra hcon
  rw [not_le] at hcon
  rcases n4.eq_or_lt with h0 | pL4
  · linarith
  have pL3 : 0 < L3 := by linarith
  have pL2 : 0 < L2 := by linarith
  have pL1 : 0 < L1 := by linarith
  obtain ⟨S, hS⟩ : ∃ S, S = L1 + L2 + L3 + L4 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = K1 + K2 + K3 := ⟨_, rfl⟩
  have hST : S < T := by linarith
  have hS0 : 0 < S := by linarith
  have hT0 : 0 < T := by linarith
  have kk : ∀ K X : ℝ, 0 ≤ K → K ≤ X → K / T ≤ X / S := fun K X hK hX =>
    div_le_div₀ (hK.trans hX) hX hS0 hST.le
  obtain ⟨a1, a2, a3, a4, b1, b2, b3, pa1, pa2, pa3, pa4, pb1, pb2, pb3, hab, hb0, z1, z2, z3, hpt⟩ :=
    multipliers (L1 := L1 / S) (L2 := L2 / S) (L3 := L3 / S) (L4 := L4 / S) (K1 := K1 / T)
      (K2 := K2 / T) (K3 := K3 / T) (by gcongr) (by gcongr) (by gcongr) (by positivity)
      (by rw [← add_div, ← add_div, ← add_div, ← hS, div_self hS0.ne'])
      (by rw [← add_div, ← add_div, ← hT, div_self hT0.ne'])
      (by positivity) (by positivity) (by positivity)
      (by rw [← add_div, ← add_div]; gcongr; linarith)
      (by rw [← add_div]; exact kk _ _ m1 t1) (by rw [← add_div]; exact kk _ _ m1 t1')
      (by rw [← add_div]; exact kk _ _ m2 t2) (by rw [← add_div]; exact kk _ _ m2 t2')
      (by rw [← add_div]; exact kk _ _ m3 t3) (by rw [← add_div]; exact kk _ _ m3 t3')
  -- integrate
  have hint : ENNReal.ofReal b1 * modular p (fun t => (v t + w t) / (S * (K1 / T))) +
      ENNReal.ofReal b2 * modular p (fun t => (u t + w t) / (S * (K2 / T))) +
      ENNReal.ofReal b3 * modular p (fun t => (u t + v t) / (S * (K3 / T))) ≤
      ENNReal.ofReal a1 * modular p (fun t => (u t + v t + w t) / L1) +
      ENNReal.ofReal a2 * modular p (fun t => u t / L2) +
      ENNReal.ofReal a3 * modular p (fun t => v t / L3) +
      ENNReal.ofReal a4 * modular p (fun t => w t / L4) := by
    unfold modular
    simp only [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [lint3 ((aemeas_term hpm hvw.1 _).const_mul _) ((aemeas_term hpm huw.1 _).const_mul _),
      lint4 ((aemeas_term hpm hs.1 _).const_mul _) ((aemeas_term hpm hu.1 _).const_mul _)
        ((aemeas_term hpm hv.1 _).const_mul _)]
    refine lintegral_mono_ae (ae_unit fun t ht => ?_)
    have h := hpt (p t) (hp' t ht).1 (hp' t ht).2 (u t / S) (v t / S) (w t / S)
    have e1 : ∀ x y K : ℝ, (x / S + y / S) / K = (x + y) / (S * K) := by
      intro x y K; rw [← add_div, div_div]
    have e2 : ∀ x L : ℝ, x / S / (L / S) = x / L := by
      intro x L; rw [div_div_div_cancel_right₀ hS0.ne']
    rw [e1, e1, e1, ← add_div, ← add_div, e2, e2, e2, e2] at h
    rw [← ENNReal.ofReal_mul pb1, ← ENNReal.ofReal_mul pb2, ← ENNReal.ofReal_mul pb3,
      ← ENNReal.ofReal_mul pa1, ← ENNReal.ofReal_mul pa2, ← ENNReal.ofReal_mul pa3,
      ← ENNReal.ofReal_mul pa4, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal h
  have hθ : 1 < T / S := (one_lt_div hS0).mpr hST
  have low : ∀ (b K : ℝ) (f : ℝ → ℝ), 0 ≤ b → 0 ≤ K → K = nakanoNorm p f → (K / T = 0 → b = 0) →
      ENNReal.ofReal (b * (T / S)) ≤ ENNReal.ofReal b * modular p (fun t => f t / (S * (K / T))) := by
    intro b K f hb hK hKf hz
    rcases hK.eq_or_lt with h | h
    · rw [hz (by rw [← h, zero_div])]; simp
    · rw [ENNReal.ofReal_mul hb]
      refine mul_le_mul_right (theta_le_modular hp (by positivity) hθ.le ?_) _
      rw [← hKf]; field_simp
  have l1 := low b1 K1 _ pb1 m1 hK1 z1
  have l2 := low b2 K2 _ pb2 m2 hK2 z2
  have l3 := low b3 K3 _ pb3 m3 hK3 z3
  have u1 : modular p (fun t => (u t + v t + w t) / L1) ≤ 1 := by
    rw [hL1]; exact modular_norm_le hp hs (hL1 ▸ pL1)
  have u2 : modular p (fun t => u t / L2) ≤ 1 := by
    rw [hL2]; exact modular_norm_le hp hu (hL2 ▸ pL2)
  have u3 : modular p (fun t => v t / L3) ≤ 1 := by
    rw [hL3]; exact modular_norm_le hp hv (hL3 ▸ pL3)
  have u4 : modular p (fun t => w t / L4) ≤ 1 := by
    rw [hL4]; exact modular_norm_le hp hw (hL4 ▸ pL4)
  have hup : ENNReal.ofReal a1 * modular p (fun t => (u t + v t + w t) / L1) +
      ENNReal.ofReal a2 * modular p (fun t => u t / L2) +
      ENNReal.ofReal a3 * modular p (fun t => v t / L3) +
      ENNReal.ofReal a4 * modular p (fun t => w t / L4) ≤ ENNReal.ofReal (a1 + a2 + a3 + a4) := by
    rw [ENNReal.ofReal_add (by positivity) pa4, ENNReal.ofReal_add (by positivity) pa3,
      ENNReal.ofReal_add pa1 pa2]
    refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
    · exact (mul_le_mul_right u1 _).trans (mul_one _).le
    · exact (mul_le_mul_right u2 _).trans (mul_one _).le
    · exact (mul_le_mul_right u3 _).trans (mul_one _).le
    · exact (mul_le_mul_right u4 _).trans (mul_one _).le
  have hlow := add_le_add (add_le_add l1 l2) l3
  have hTS : 0 ≤ T / S := by positivity
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at hlow
  have hfin := (hlow.trans hint).trans hup
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfin
  nlinarith

set_option maxHeartbeats 1000000 in
/-- Every Nakano space with exponent in `[2 - 10⁻⁹, 2]` is Hornich-Hlawka. -/
theorem hornichHlawka_of_near_two (hpm : Measurable p)
    (hp' : ∀ t ∈ Set.Ioo (0:ℝ) 1, p t ∈ Set.Icc (2 - 1/1000000000 : ℝ) 2) :
    IsHornichHlawka p := by
  have hp : ∀ t ∈ Set.Ioo (0:ℝ) 1, p t ∈ Set.Icc (1:ℝ) 2 := fun t ht =>
    ⟨by linarith [(hp' t ht).1], (hp' t ht).2⟩
  intro x y z hx hy hz
  have S : ∀ f1 f2 f3 f4 : ℝ → ℝ, MemNakano p f2 → MemNakano p f3 → MemNakano p f4 →
      (∀ t, f1 t + f2 t + f3 t + f4 t = 0) → nakanoNorm p f2 ≤ nakanoNorm p f1 →
      nakanoNorm p f3 ≤ nakanoNorm p f2 → nakanoNorm p f4 ≤ nakanoNorm p f3 →
      nakanoNorm p (fun t => f3 t + f4 t) + nakanoNorm p (fun t => f2 t + f4 t)
        + nakanoNorm p (fun t => f2 t + f3 t) ≤
      nakanoNorm p f1 + nakanoNorm p f2 + nakanoNorm p f3 + nakanoNorm p f4 := by
    intro f1 f2 f3 f4 m2 m3 m4 h0 h12 h23 h34
    have e : nakanoNorm p (fun t => f2 t + f3 t + f4 t) = nakanoNorm p f1 := by
      rw [← norm_neg' f1]; congr 1; funext t; linarith [h0 t]
    have := sorted_case hpm hp' m2 m3 m4 (by rw [e]; exact h12) h23 h34
    rwa [e] at this
  obtain ⟨s, hs⟩ : ∃ s : ℝ → ℝ, s = fun t => -(x t + y t + z t) := ⟨_, rfl⟩
  have ms : MemNakano p s := by
    rw [hs]; exact mem_neg (mem_add hpm hp (mem_add hpm hp hx hy) hz)
  have hst : ∀ t, s t = -(x t + y t + z t) := fun t => by rw [hs]
  have ns : nakanoNorm p (fun t => x t + y t + z t) = nakanoNorm p s := by
    rw [hs, norm_neg' (p := p) (fun t => x t + y t + z t)]
  have com : ∀ f g : ℝ → ℝ, nakanoNorm p (fun t => f t + g t) = nakanoNorm p (fun t => g t + f t) :=
    fun f g => by congr 1; funext t; ring
  have xs : nakanoNorm p (fun t => x t + s t) = nakanoNorm p (fun t => y t + z t) := by
    rw [← norm_neg' (p := p) (fun t => y t + z t)]; congr 1; funext t; rw [hst]; ring
  have ys : nakanoNorm p (fun t => y t + s t) = nakanoNorm p (fun t => z t + x t) := by
    rw [← norm_neg' (p := p) (fun t => z t + x t)]; congr 1; funext t; rw [hst]; ring
  have zs : nakanoNorm p (fun t => z t + s t) = nakanoNorm p (fun t => x t + y t) := by
    rw [← norm_neg' (p := p) (fun t => x t + y t)]; congr 1; funext t; rw [hst]; ring
  have c1 := com x y
  have c2 := com y z
  have c3 := com z x
  have c4 := com x s
  have c5 := com y s
  have c6 := com z s
  rw [ns]
  rcases le_total (nakanoNorm p x) (nakanoNorm p y) with hxy | hxy
  · rcases le_total (nakanoNorm p y) (nakanoNorm p z) with hyz | hyz
    · rcases le_total (nakanoNorm p z) (nakanoNorm p s) with hzs | hzs
      · linarith only [S s z y x hz hy hx (fun t => by rw [hst]; ring) (by assumption)
          (by assumption) (by assumption), c1, c2, c3, c4, c5, c6, xs, ys, zs]
      · rcases le_total (nakanoNorm p y) (nakanoNorm p s) with hys | hys
        · linarith only [S z s y x ms hy hx (fun t => by rw [hst]; ring) (by assumption)
            (by assumption) (by assumption), c1, c2, c3, c4, c5, c6, xs, ys, zs]
        · rcases le_total (nakanoNorm p x) (nakanoNorm p s) with hxs | hxs
          · linarith only [S z y s x hy ms hx (fun t => by rw [hst]; ring) (by assumption)
              (by assumption) (by assumption), c1, c2, c3, c4, c5, c6, xs, ys, zs]
          · linarith only [S z y x s hy hx ms (fun t => by rw [hst]; ring) (by assumption)
              (by assumption) (by assumption), c1, c2, c3, c4, c5, c6, xs, ys, zs]
    · rcases le_total (nakanoNorm p x) (nakanoNorm p z) with hxz | hxz
      · rcases le_total (nakanoNorm p y) (nakanoNorm p s) with hys | hys
        · linarith only [S s y z x hy hz hx (fun t => by rw [hst]; ring) (by assumption)
            (by assumption) (by assumption), c1, c2, c3, c4, c5, c6, xs, ys, zs]
        · rcases le_total (nakanoNorm p z) (nakanoNorm p s) with hzs | hzs
          · linarith only [S y s z x ms hz hx (fun t => by rw [hst]; ring) (by assumption)
              (by assumption) (by assumption), c1, c2, c3, c4, c5, c6, xs, ys, zs]
          · rcases le_total (nakanoNorm p x) (nakanoNorm p s) with hxs | hxs
            · linarith only [S y z s x hz ms hx (fun t => by rw [hst]; ring) (by assumption)
                (by assumption) (by assumption), c1, c2, c3, c4, c5, c6, xs, ys, zs]
            · linarith only [S y z x s hz hx ms (fun t => by rw [hst]; ring) (by assumption)
                (by assumption) (by assumption), c1, c2, c3, c4, c5, c6, xs, ys, zs]
      · rcases le_total (nakanoNorm p y) (nakanoNorm p s) with hys | hys
        · linarith only [S s y x z hy hx hz (fun t => by rw [hst]; ring) (by assumption)
            (by assumption) (by assumption), c1, c2, c3, c4, c5, c6, xs, ys, zs]
        · rcases le_total (nakanoNorm p x) (nakanoNorm p s) with hxs | hxs
          · linarith only [S y s x z ms hx hz (fun t => by rw [hst]; ring) (by assumption)
              (by assumption) (by assumption), c1, c2, c3, c4, c5, c6, xs, ys, zs]
          · rcases le_total (nakanoNorm p z) (nakanoNorm p s) with hzs | hzs
            · linarith only [S y x s z hx ms hz (fun t => by rw [hst]; ring) (by assumption)
                (by assumption) (by assumption), c1, c2, c3, c4, c5, c6, xs, ys, zs]
            · linarith only [S y x z s hx hz ms (fun t => by rw [hst]; ring) (by assumption)
                (by assumption) (by assumption), c1, c2, c3, c4, c5, c6, xs, ys, zs]
  · rcases le_total (nakanoNorm p x) (nakanoNorm p z) with hxz | hxz
    · rcases le_total (nakanoNorm p z) (nakanoNorm p s) with hzs | hzs
      · linarith only [S s z x y hz hx hy (fun t => by rw [hst]; ring) (by assumption)
          (by assumption) (by assumption), c1, c2, c3, c4, c5, c6, xs, ys, zs]
      · rcases le_total (nakanoNorm p x) (nakanoNorm p s) with hxs | hxs
        · linarith only [S z s x y ms hx hy (fun t => by rw [hst]; ring) (by assumption)
            (by assumption) (by assumption), c1, c2, c3, c4, c5, c6, xs, ys, zs]
        · rcases le_total (nakanoNorm p y) (nakanoNorm p s) with hys | hys
          · linarith only [S z x s y hx ms hy (fun t => by rw [hst]; ring) (by assumption)
              (by assumption) (by assumption), c1, c2, c3, c4, c5, c6, xs, ys, zs]
          · linarith only [S z x y s hx hy ms (fun t => by rw [hst]; ring) (by assumption)
              (by assumption) (by assumption), c1, c2, c3, c4, c5, c6, xs, ys, zs]
    · rcases le_total (nakanoNorm p y) (nakanoNorm p z) with hyz | hyz
      · rcases le_total (nakanoNorm p x) (nakanoNorm p s) with hxs | hxs
        · linarith only [S s x z y hx hz hy (fun t => by rw [hst]; ring) (by assumption)
            (by assumption) (by assumption), c1, c2, c3, c4, c5, c6, xs, ys, zs]
        · rcases le_total (nakanoNorm p z) (nakanoNorm p s) with hzs | hzs
          · linarith only [S x s z y ms hz hy (fun t => by rw [hst]; ring) (by assumption)
              (by assumption) (by assumption), c1, c2, c3, c4, c5, c6, xs, ys, zs]
          · rcases le_total (nakanoNorm p y) (nakanoNorm p s) with hys | hys
            · linarith only [S x z s y hz ms hy (fun t => by rw [hst]; ring) (by assumption)
                (by assumption) (by assumption), c1, c2, c3, c4, c5, c6, xs, ys, zs]
            · linarith only [S x z y s hz hy ms (fun t => by rw [hst]; ring) (by assumption)
                (by assumption) (by assumption), c1, c2, c3, c4, c5, c6, xs, ys, zs]
      · rcases le_total (nakanoNorm p x) (nakanoNorm p s) with hxs | hxs
        · linarith only [S s x y z hx hy hz (fun t => by rw [hst]; ring) (by assumption)
            (by assumption) (by assumption), c1, c2, c3, c4, c5, c6, xs, ys, zs]
        · rcases le_total (nakanoNorm p y) (nakanoNorm p s) with hys | hys
          · linarith only [S x s y z ms hy hz (fun t => by rw [hst]; ring) (by assumption)
              (by assumption) (by assumption), c1, c2, c3, c4, c5, c6, xs, ys, zs]
          · rcases le_total (nakanoNorm p z) (nakanoNorm p s) with hzs | hzs
            · linarith only [S x y s z hy ms hz (fun t => by rw [hst]; ring) (by assumption)
                (by assumption) (by assumption), c1, c2, c3, c4, c5, c6, xs, ys, zs]
            · linarith only [S x y z s hy hz ms (fun t => by rw [hst]; ring) (by assumption)
                (by assumption) (by assumption), c1, c2, c3, c4, c5, c6, xs, ys, zs]

end

/-- the two-valued exponent -/
noncomputable def pex (t : ℝ) : ℝ := if t < 1/2 then 2 - 1/1000000000 else 2

lemma pex_measurable : Measurable pex :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

/-- Conjecture 6.6 is false. -/
theorem solution : ¬ Statement := by
  intro h
  have hr : ∀ t ∈ Set.Ioo (0:ℝ) 1, pex t ∈ Set.Icc (2 - 1/1000000000 : ℝ) 2 := by
    intro t _
    unfold pex
    split_ifs <;> constructor <;> norm_num
  obtain ⟨c, hc⟩ := h pex pex_measurable
    (fun t ht => ⟨by linarith [(hr t ht).1], (hr t ht).2⟩)
    (hornichHlawka_of_near_two pex_measurable hr)
  have get : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ t, a < t ∧ t < b ∧ pex t = c := by
    intro a b ha hab hb
    have h1 : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), pex t = c :=
      ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo ha hb) le_rfl) hc
    have h2 : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), t ∈ Set.Ioo a b :=
      ae_restrict_mem measurableSet_Ioo
    have hne : (volume.restrict (Set.Ioo a b)) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]; linarith
    have : (ae (volume.restrict (Set.Ioo a b))).NeBot := ae_neBot.mpr hne
    obtain ⟨t, ht1, ht2⟩ := (h1.and h2).exists
    exact ⟨t, ht2.1, ht2.2, ht1⟩
  obtain ⟨t, _, ht2, ht3⟩ := get 0 (1/2) le_rfl (by norm_num) (by norm_num)
  obtain ⟨s, hs1, _, hs3⟩ := get (1/2) 1 (by norm_num) (by norm_num) le_rfl
  have e1 : pex t = 2 - 1/1000000000 := by unfold pex; exact if_pos ht2
  have e2 : pex s = 2 := by unfold pex; exact if_neg (not_lt.mpr hs1.le)
  rw [e1] at ht3
  rw [e2, ← ht3] at hs3
  norm_num at hs3

end Swarm
