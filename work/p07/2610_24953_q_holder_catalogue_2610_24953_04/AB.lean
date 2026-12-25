import Mathlib
open Real Set intervalIntegral
namespace Swarm

/-- The centred average `A_r f(x) = (1/2r) ∫_{x-r}^{x+r} f` for `r ≠ 0`, and `A_0 f(x) = f(x)`. -/
noncomputable def avg (f : ℝ → ℝ) (x r : ℝ) : ℝ :=
  if r = 0 then f x else (1 / (2 * r)) * ∫ t in (x - r)..(x + r), f t

/-- The frequency function `r_f(x) = inf {r ≥ 0 : A_r f(x) = sup_{s ≥ 0} A_s f(x)}`. -/
noncomputable def freq (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ avg f x r = ⨆ s : Set.Ici (0 : ℝ), avg f x s}

/-- slope of the linear arc -/
noncomputable def s0 : ℝ := 100 * sin (9/100)

/-- Properties of the counterexample: odd, periodic with period `2π + 1/5`, linear near `0`,
a shifted sine on the rest of the period. -/
structure Good (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  odd : ∀ x, f (-x) = - f x
  per : ∀ x, f (x + (2 * π + 1/5)) = f x
  arc : ∀ x, |x| ≤ 1/100 → f x = - s0 * x
  sn : ∀ x, 1/100 ≤ x → x ≤ 2 * π + 1/5 - 1/100 → f x = sin (x - 1/10)

/-- primitive -/
noncomputable def G (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, f t

variable {f : ℝ → ℝ}

lemma pi_lo : (3.14:ℝ) < π := pi_gt_d2
lemma pi_hi : π < (3.15:ℝ) := pi_lt_d2

lemma s0_gt : 1 < s0 := by
  have h := Real.mul_le_sin (x := 9/100) (by norm_num) (by linarith [pi_lo])
  have h2 : (1/2:ℝ) ≤ 2 / π := by
    rw [div_le_div_iff₀ (by norm_num) pi_pos]; linarith [pi_hi]
  unfold s0; nlinarith

lemma s0_lt : s0 < 9 := by
  have := Real.sin_lt (x := 9/100) (by norm_num)
  unfold s0; linarith

lemma Good.hG (h : Good f) (x : ℝ) : HasDerivAt (G f) (f x) x :=
  integral_hasDerivAt_right (h.cont.intervalIntegrable _ _)
    h.cont.aestronglyMeasurable.stronglyMeasurableAtFilter h.cont.continuousAt

lemma Good.int (h : Good f) (a b : ℝ) : ∫ t in a..b, f t = G f b - G f a := by
  unfold G
  rw [integral_interval_sub_left (h.cont.intervalIntegrable _ _) (h.cont.intervalIntegrable _ _)]

lemma Good.even (h : Good f) (x : ℝ) : G f (-x) = G f x := by
  have : ∀ x, HasDerivAt (fun x => G f (-x) - G f x) 0 x := by
    intro x
    have h1 := (h.hG (-x)).scomp x (hasDerivAt_neg x)
    have h2 := h1.sub (h.hG x)
    convert h2 using 1
    rw [h.odd]; simp
  have h3 := is_const_of_deriv_eq_zero (fun x => (this x).differentiableAt)
    (fun x => (this x).deriv) x 0
  simp only [neg_zero, sub_self] at h3; linarith

lemma Good.Gper (h : Good f) (x : ℝ) : G f (x + (2 * π + 1/5)) = G f x := by
  have : ∀ x, HasDerivAt (fun x => G f (x + (2 * π + 1/5)) - G f x) 0 x := by
    intro x
    have h1 := (h.hG (x + (2 * π + 1/5))).comp_add_const x (2 * π + 1/5)
    have h2 := h1.sub (h.hG x)
    convert h2 using 1
    rw [h.per]; ring
  have h3 := is_const_of_deriv_eq_zero (fun x => (this x).differentiableAt)
    (fun x => (this x).deriv) x (-(π + 1/10))
  have h4 := h.even (π + 1/10)
  have h5 : -(π + 1/10) + (2 * π + 1/5) = π + 1/10 := by ring
  simp only [h5] at h3; linarith

lemma Good.S (h : Good f) (x : ℝ) {r : ℝ} (hr : r ≠ 0) :
    avg f x r = (G f (x + r) - G f (x - r)) / (2 * r) := by
  unfold avg; rw [ite_eq_right hr, h.int]; field_simp

/-- monotonicity on an interval from a derivative bound -/
lemma mono_of {E e : ℝ → ℝ} {a b : ℝ} (hE : ∀ x, HasDerivAt E (e x) x)
    (he : ∀ x, a ≤ x → x ≤ b → 0 ≤ e x) {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    E x ≤ E y := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun x _ => (hE x).continuousAt.continuousWithinAt)
    (fun x _ => (hE x).hasDerivWithinAt) (fun x hx => ?_) ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy
  have := interior_subset hx
  exact he x this.1 this.2

/-- explicit primitive on the sine part -/
lemma Good.Gsn (h : Good f) {x y : ℝ} (hx : 1/100 ≤ x) (hx' : x ≤ 2 * π + 1/5 - 1/100)
    (hy : 1/100 ≤ y) (hy' : y ≤ 2 * π + 1/5 - 1/100) :
    G f y - G f x = cos (x - 1/10) - cos (y - 1/10) := by
  rw [← h.int]
  have : ∫ t in x..y, f t = ∫ t in x..y, sin (t - 1/10) := by
    apply integral_congr
    intro t ht
    rcases le_total x y with hh | hh
    · rw [uIcc_of_le hh] at ht; exact h.sn t (by linarith [ht.1]) (by linarith [ht.2])
    · rw [uIcc_of_ge hh] at ht; exact h.sn t (by linarith [ht.1]) (by linarith [ht.2])
  rw [this, integral_comp_sub_right (fun t => sin t), integral_sin]

lemma Good.ge_sin (h : Good f) {x : ℝ} (hx : -(1/100) ≤ x) (hx' : x ≤ 2 * π + 1/5 - 1/100) :
    sin (x - 1/10) ≤ f x := by
  rcases le_total (1/100) x with h1 | h1
  · rw [h.sn x h1 hx']
  · rw [h.arc x (abs_le.2 ⟨hx, h1⟩)]
    have h2 : sin (9/100) ≤ sin (1/10 - x) :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_lo]) (by linarith [pi_lo]) (by linarith)
    have h3 : sin (x - 1/10) = - sin (1/10 - x) := by rw [← sin_neg]; congr 1; ring
    have h4 : 0 < sin (9/100) := sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_lo])
    rw [h3]; unfold s0; nlinarith

/-- `G` grows at least as fast as the primitive of the sine -/
lemma Good.Gge (h : Good f) {x y : ℝ} (hx : -(1/100) ≤ x) (hxy : x ≤ y)
    (hy' : y ≤ 2 * π + 1/5 - 1/100) :
    cos (x - 1/10) - cos (y - 1/10) ≤ G f y - G f x := by
  have := mono_of (E := fun z => G f z + cos (z - 1/10)) (e := fun z => f z + -sin (z - 1/10))
    (a := -(1/100)) (b := 2 * π + 1/5 - 1/100)
    (fun z => (h.hG z).add ((hasDerivAt_cos (z - 1/10)).comp_sub_const z (1/10)))
    (fun z h1 h2 => by linarith [h.ge_sin h1 h2]) hx hxy hy'
  simp only at this; linarith

/-- region formulas -/
lemma Good.regA (h : Good f) {y r : ℝ} (h1 : 1/100 ≤ y - r) (h2 : 1/100 ≤ y + r)
    (h1' : y - r ≤ 2 * π + 1/5 - 1/100) (h2' : y + r ≤ 2 * π + 1/5 - 1/100) :
    G f (y + r) - G f (y - r) = 2 * sin (y - 1/10) * sin r ∧
    f (y + r) + f (y - r) = 2 * sin (y - 1/10) * cos r := by
  rw [h.Gsn h1 h1' h2 h2', h.sn _ h1 h1', h.sn _ h2 h2',
    show y - r - 1/10 = (y - 1/10) - r by ring, show y + r - 1/10 = (y - 1/10) + r by ring,
    cos_sub (y - 1/10), cos_add (y - 1/10), sin_add (y - 1/10), sin_sub (y - 1/10)]
  constructor <;> ring

lemma Good.regB (h : Good f) {y r : ℝ} (h1 : 1/100 ≤ r - y) (h2 : 1/100 ≤ y + r)
    (h1' : r - y ≤ 2 * π + 1/5 - 1/100) (h2' : y + r ≤ 2 * π + 1/5 - 1/100) :
    G f (y + r) - G f (y - r) = 2 * sin y * sin (r - 1/10) ∧
    f (y + r) + f (y - r) = 2 * sin y * cos (r - 1/10) := by
  rw [show y - r = -(r - y) by ring, h.even, h.odd,
    h.Gsn h1 h1' h2 h2', h.sn _ h1 h1', h.sn _ h2 h2',
    show r - y - 1/10 = (r - 1/10) - y by ring, show y + r - 1/10 = (r - 1/10) + y by ring,
    cos_sub (r - 1/10), cos_add (r - 1/10), sin_add (r - 1/10), sin_sub (r - 1/10)]
  constructor <;> ring

lemma Good.regC (h : Good f) {y r : ℝ} (h1 : 1/100 ≤ r - y)
    (h2 : 1/100 ≤ y + r - (2 * π + 1/5))
    (h1' : r - y ≤ 2 * π + 1/5 - 1/100) (h2' : y + r - (2 * π + 1/5) ≤ 2 * π + 1/5 - 1/100) :
    G f (y + r) - G f (y - r) = 2 * sin (y - 1/10) * sin (r - 1/5) ∧
    f (y + r) + f (y - r) = 2 * sin (y - 1/10) * cos (r - 1/5) := by
  have e1 : G f (y + r) = G f (y + r - (2 * π + 1/5)) := by
    rw [← h.Gper (y + r - (2 * π + 1/5))]; congr 1; ring
  have e2 : f (y + r) = f (y + r - (2 * π + 1/5)) := by
    rw [← h.per (y + r - (2 * π + 1/5))]; congr 1; ring
  rw [e1, e2, show y - r = -(r - y) by ring, h.even, h.odd,
    h.Gsn h1 h1' h2 h2', h.sn _ h1 h1', h.sn _ h2 h2',
    show r - y - 1/10 = (r - 1/5) - (y - 1/10) by ring,
    show y + r - (2 * π + 1/5) - 1/10 = ((r - 1/5) + (y - 1/10)) - 2 * π by ring,
    cos_sub_two_pi, sin_sub_two_pi,
    cos_sub (r - 1/5), cos_add (r - 1/5), sin_add (r - 1/5), sin_sub (r - 1/5)]
  constructor <;> ring

/-- the finite set of critical radii -/
def Crit : Set ℝ := {r | 0 < r ∧ r < 2 * π + 1/5 ∧
  (r * cos r = sin r ∨ r * cos (r - 1/10) = sin (r - 1/10) ∨ r * cos (r - 1/5) = sin (r - 1/5))}

lemma crit_fin (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    {r : ℝ | 0 < r ∧ r < 2 * π + 1/5 ∧ r * cos (r - a) = sin (r - a)}.Finite := by
  have inj : ∀ r s : ℝ, 0 < r → r < s → r - arctan r < s - arctan s := by
    intro r s hr hrs
    have hm : StrictMonoOn (fun r : ℝ => r - arctan r) (Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      · exact (continuous_id.sub continuous_arctan).continuousOn
      · intro x hx
        rw [interior_Ici] at hx
        have hx : 0 < x := hx
        have hd := ((hasDerivAt_id x).sub (hasDerivAt_arctan x)).deriv
        have : deriv (fun r : ℝ => r - arctan r) x = 1 - 1 / (1 + x ^ 2) := hd
        rw [this, sub_pos, div_lt_one (by positivity)]
        nlinarith
    exact hm hr.le (hr.trans hrs).le hrs
  refine Set.Finite.subset (Set.Finite.biUnion (Set.finite_Icc (-5:ℤ) 5)
    (t := fun k => {r : ℝ | 0 < r ∧ r - arctan r = a + k * π}) ?_) ?_
  · intro k _
    apply Set.Subsingleton.finite
    intro r hr s hs
    rcases lt_trichotomy r s with h | h | h
    · have := inj r s hr.1 h; rw [hr.2, hs.2] at this; exact absurd this (lt_irrefl _)
    · exact h
    · have := inj s r hs.1 h; rw [hr.2, hs.2] at this; exact absurd this (lt_irrefl _)
  · rintro r ⟨h0, h1, h2⟩
    have hc : cos (r - a) ≠ 0 := by
      intro hc
      have := sin_sq_add_cos_sq (r - a)
      rw [← h2, hc] at this; norm_num at this
    -- shift into the principal branch
    obtain ⟨k, hk⟩ : ∃ k : ℤ, r - a - k * π ∈ Ioo (-(π/2)) (π/2) := by
      have hx := (le_div_iff₀ pi_pos).1 (Int.floor_le ((r - a + π/2) / π))
      have hx' := (div_lt_iff₀ pi_pos).1 (Int.lt_floor_add_one ((r - a + π/2) / π))
      refine ⟨⌊(r - a + π/2) / π⌋, lt_of_le_of_ne (by linarith) ?_, by linarith⟩
      intro he
      apply hc
      rw [show r - a = -(π/2) + (⌊(r - a + π/2) / π⌋ : ℤ) * π by linarith, cos_add_int_mul_pi]
      simp
    have ht : tan (r - a - k * π) = r := by
      rw [tan_sub_int_mul_pi, tan_eq_sin_div_cos, ← h2]; field_simp
    have hat : arctan r = r - a - k * π := by
      rw [← ht, arctan_tan hk.1 hk.2, ht]
    simp only [mem_iUnion, mem_Icc, mem_ofPred_eq, exists_prop]
    have p1 := pi_lo
    have p2 := pi_hi
    refine ⟨k, ⟨?_, ?_⟩, h0, by linarith⟩
    · by_contra hcon
      have : (k:ℝ) ≤ -6 := by exact_mod_cast (by omega : k ≤ -6)
      nlinarith [hk.2]
    · by_contra hcon
      have : (6:ℝ) ≤ k := by exact_mod_cast (by omega : 6 ≤ k)
      nlinarith [hk.1]

lemma crit_finite : Crit.Finite := by
  refine ((crit_fin 0 le_rfl (by norm_num)).union ((crit_fin (1/10) (by norm_num) (by norm_num)).union
    (crit_fin (1/5) (by norm_num) (by norm_num)))).subset ?_
  rintro r ⟨h0, h1, h2 | h2 | h2⟩
  · left; exact ⟨h0, h1, by simpa using h2⟩
  · right; left; exact ⟨h0, h1, h2⟩
  · right; right; exact ⟨h0, h1, h2⟩

/-- no maximum where the derivative is strictly increasing -/
lemma no_max {D e : ℝ → ℝ} {a b r : ℝ} (hab : a < b) (ha : a ≤ r) (hb : r ≤ b)
    (hD : ∀ s, HasDerivAt D (e s) s) (hm : StrictMonoOn e (Icc a b)) (h0 : e r = 0) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ D r < D t := by
  have hc : Continuous D := continuous_iff_continuousAt.2 fun s => (hD s).continuousAt
  rcases lt_or_eq_of_le hb with h | h
  · obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope D e h hc.continuousOn (fun x _ => hD x)
    have := hm ⟨ha, hb⟩ ⟨ha.trans hc1.1.le, hc1.2.le⟩ hc1.1
    rw [h0, hc2, div_pos_iff_of_pos_right (by linarith)] at this
    exact ⟨b, hab.le, le_rfl, by linarith⟩
  · subst h
    obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope D e hab hc.continuousOn (fun x _ => hD x)
    have := hm ⟨hc1.1.le, hc1.2.le⟩ ⟨ha, hb⟩ hc1.2
    rw [h0, hc2, div_neg_iff] at this
    rcases this with h | h
    · linarith [h.2]
    · exact ⟨a, le_rfl, hab.le, by linarith [h.1]⟩

lemma Good.hS (h : Good f) (y s : ℝ) :
    HasDerivAt (fun r => G f (y + r) - G f (y - r)) (f (y + s) + f (y - s)) s := by
  have h1 := (h.hG (y + s)).comp_const_add y s
  have h2 := (h.hG (y - s)).comp_const_sub y s
  convert h1.sub h2 using 1; ring

/-- bound of `f` near `0` -/
lemma Good.bd (h : Good f) {x : ℝ} (hx : |x| ≤ 23/100) : |f x| ≤ 13/100 := by
  have key : ∀ x, 0 ≤ x → x ≤ 23/100 → |f x| ≤ 13/100 := by
    intro x h0 h1
    rcases le_total x (1/100) with h2 | h2
    · rw [h.arc x (abs_le.2 ⟨by linarith, h2⟩), abs_le]
      constructor <;> nlinarith [s0_lt, s0_gt]
    · rw [h.sn x h2 (by linarith [pi_lo])]
      refine (abs_sin_le_abs).trans (abs_le.2 ⟨by linarith, by linarith⟩)
  rcases le_total 0 x with h0 | h0
  · exact key x h0 (by rwa [abs_of_nonneg h0] at hx)
  · have := key (-x) (by linarith) (by rwa [abs_of_nonpos h0] at hx)
    rwa [h.odd, abs_neg] at this

lemma Good.Gbd (h : Good f) {a b : ℝ} (ha : |a| ≤ 23/100) (hb : |b| ≤ 23/100) :
    |G f b - G f a| ≤ 13/100 * |b - a| := by
  rw [← h.int, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  intro x hx
  rw [Real.norm_eq_abs]
  apply h.bd
  have hx := uIoc_subset_uIcc hx
  rw [abs_le] at *
  rcases le_total a b with hh | hh
  · rw [uIcc_of_le hh] at hx; constructor <;> linarith [hx.1, hx.2, ha.1, hb.2]
  · rw [uIcc_of_ge hh] at hx; constructor <;> linarith [hx.1, hx.2, ha.2, hb.1]

/-- away from the arcs a critical radius is in `Crit` -/
lemma Good.crit (h : Good f) {y r : ℝ} (hy0 : 0 < y) (hy1 : y < π + 1/10) (hy2 : y ≠ 1/10)
    (hy3 : y ≠ π) (hr0 : 0 < r) (hr1 : r < 2 * π + 1/5)
    (h1 : 1/100 < |r - y|) (h2 : 1/100 < |r - (2 * π + 1/5 - y)|)
    (hc : G f (y + r) - G f (y - r) = r * (f (y + r) + f (y - r))) : r ∈ Crit := by
  have p1 := pi_lo
  have hs1 : sin (y - 1/10) ≠ 0 := by
    rcases lt_or_gt_of_ne hy2 with hh | hh
    · exact (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)).ne
    · exact (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hs2 : sin y ≠ 0 := by
    rcases lt_or_gt_of_ne hy3 with hh | hh
    · exact (sin_pos_of_pos_of_lt_pi hy0 hh).ne'
    · have : sin y = - sin (y - π) := by rw [sin_sub_pi]; ring
      rw [this]
      exact neg_ne_zero.2 (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  refine ⟨hr0, hr1, ?_⟩
  rcases lt_abs.1 h1 with ha | ha
  · rcases lt_abs.1 h2 with hb | hb
    · right; right
      obtain ⟨e1, e2⟩ := h.regC (y := y) (r := r) (by linarith) (by linarith) (by linarith) (by linarith)
      rw [e1, e2] at hc
      have : 2 * sin (y - 1/10) ≠ 0 := by simpa using hs1
      apply mul_left_cancel₀ this; linarith
    · right; left
      obtain ⟨e1, e2⟩ := h.regB (y := y) (r := r) (by linarith) (by linarith) (by linarith) (by linarith)
      rw [e1, e2] at hc
      have : 2 * sin y ≠ 0 := by simpa using hs2
      apply mul_left_cancel₀ this; linarith
  · left
    obtain ⟨e1, e2⟩ := h.regA (y := y) (r := r) (by linarith) (by linarith) (by linarith) (by linarith)
    rw [e1, e2] at hc
    have : 2 * sin (y - 1/10) ≠ 0 := by simpa using hs1
    apply mul_left_cancel₀ this; linarith

/-- near the half period all averages with an endpoint in an arc are tiny -/
lemma Good.nearL (h : Good f) {y r : ℝ} (hy : π - 1/100 ≤ y) (hy1 : y < π + 1/10)
    (hr : |r - y| ≤ 1/100 ∨ |r - (2 * π + 1/5 - y)| ≤ 1/100) :
    |avg f y r| ≤ (π + 1/10 - y) * (13/300) := by
  have p1 := pi_lo
  have hr3 : 3 ≤ r := by
    rcases hr with hr | hr <;> rw [abs_le] at hr <;> linarith [hr.1]
  have hw : |r - (π + 1/10)| ≤ (π + 1/10 - y) + 1/100 := by
    rcases hr with hr | hr <;> rw [abs_le] at * <;> constructor <;> linarith [hr.1, hr.2]
  rw [abs_le] at hw
  rw [h.S y (by linarith)]
  have e1 : G f (y + r) = G f (y + r - (2 * π + 1/5)) := by
    rw [← h.Gper (y + r - (2 * π + 1/5))]; congr 1; ring
  have e2 : G f (y - r) = G f (r - y) := by rw [← h.even (r - y)]; congr 1; ring
  have hb := h.Gbd (a := r - y) (b := y + r - (2 * π + 1/5))
    (abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩)
    (abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩)
  rw [e1, e2, abs_div, abs_of_pos (show 0 < 2 * r by linarith), div_le_iff₀ (by linarith)]
  rw [show y + r - (2 * π + 1/5) - (r - y) = -(2 * (π + 1/10 - y)) by ring, abs_neg,
    abs_of_pos (by linarith)] at hb
  nlinarith

/-- near `0` all averages with an endpoint near the period are tiny -/
lemma Good.near0 (h : Good f) {y r : ℝ} (hy : 0 < y) (hy1 : y ≤ 1/10)
    (hr : |r - (2 * π + 1/5 - y)| ≤ 1/100) : |avg f y r| ≤ y * (13/600) := by
  have p1 := pi_lo
  rw [abs_le] at hr
  have hr3 : 6 ≤ r := by linarith [hr.1]
  rw [h.S y (by linarith)]
  have e1 : G f (y + r) = G f (y + r - (2 * π + 1/5)) := by
    rw [← h.Gper (y + r - (2 * π + 1/5))]; congr 1; ring
  have e2 : G f (y - r) = G f (y - r + (2 * π + 1/5)) := by rw [h.Gper]
  have e3 : G f (y + r - (2 * π + 1/5)) = G f ((2 * π + 1/5) - y - r) := by
    rw [← h.even (y + r - (2 * π + 1/5))]; congr 1; ring
  have hb := h.Gbd (a := y - r + (2 * π + 1/5)) (b := (2 * π + 1/5) - y - r)
    (abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    (abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  rw [e1, e2, e3, abs_div, abs_of_pos (show 0 < 2 * r by linarith), div_le_iff₀ (by linarith)]
  rw [show (2 * π + 1/5) - y - r - (y - r + (2 * π + 1/5)) = -(2 * y) by ring, abs_neg,
    abs_of_pos (by linarith)] at hb
  nlinarith

lemma sin_ge_half {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 3/2) : x / 2 ≤ sin x := by
  have h := Real.mul_le_sin h0 (by linarith [pi_lo])
  have h2 : (1/2:ℝ) ≤ 2 / π := by
    rw [div_le_div_iff₀ (by norm_num) pi_pos]; linarith [pi_hi]
  nlinarith

/-- values of the competitors in the middle region -/
lemma Good.valB (h : Good f) {y r : ℝ} (h1 : 1/100 ≤ r - y) (h2 : 1/100 ≤ y + r)
    (h1' : r - y ≤ 2 * π + 1/5 - 1/100) (h2' : y + r ≤ 2 * π + 1/5 - 1/100) (hr : 0 < r) :
    avg f y r = sin y * sin (r - 1/10) / r := by
  rw [h.S y hr.ne', (h.regB h1 h2 h1' h2').1]; field_simp

lemma Good.valC (h : Good f) {y r : ℝ} (h1 : 1/100 ≤ r - y)
    (h2 : 1/100 ≤ y + r - (2 * π + 1/5))
    (h1' : r - y ≤ 2 * π + 1/5 - 1/100) (h2' : y + r - (2 * π + 1/5) ≤ 2 * π + 1/5 - 1/100)
    (hr : 0 < r) :
    avg f y r = sin (y - 1/10) * sin (r - 1/5) / r := by
  rw [h.S y hr.ne', (h.regC h1 h2 h1' h2').1]; field_simp

lemma Good.max_small (h : Good f) {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1/10) :
    y / 4 ≤ avg f y (π/2 + 1/10) := by
  have p1 := pi_lo
  have p2 := pi_hi
  rw [h.valB (by linarith) (by linarith) (by linarith) (by linarith) (by linarith),
    show π/2 + 1/10 - 1/10 = π/2 by ring, sin_pi_div_two, le_div_iff₀ (by linarith)]
  nlinarith [sin_ge_half hy.le (by linarith)]

lemma Good.min_small (h : Good f) {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1/10) :
    avg f y (3*π/2 + 1/10) ≤ -(y / 10) := by
  have p1 := pi_lo
  have p2 := pi_hi
  rw [h.valB (by linarith) (by linarith) (by linarith) (by linarith) (by linarith),
    show 3*π/2 + 1/10 - 1/10 = π/2 + π by ring, sin_add_pi, sin_pi_div_two,
    div_le_iff₀ (by linarith)]
  nlinarith [sin_ge_half hy.le (by linarith)]

lemma Good.max_L (h : Good f) {y : ℝ} (hy : π - 1/100 ≤ y) (hy1 : y < π + 1/10) :
    (π + 1/10 - y) / 2 ≤ avg f y 0 := by
  have p1 := pi_lo
  have : avg f y 0 = sin (π + 1/10 - y) := by
    unfold avg
    rw [ite_eq_left rfl, h.sn y (by linarith) (by linarith), ← sin_pi_sub]; congr 1; ring
  rw [this]; exact sin_ge_half (by linarith) (by linarith)

lemma Good.min_L (h : Good f) {y : ℝ} (hy : π - 1/100 ≤ y) (hy1 : y < π + 1/10) :
    avg f y (3*π/2 + 1/5) ≤ -((π + 1/10 - y) / 10) := by
  have p1 := pi_lo
  have p2 := pi_hi
  have := sin_ge_half (x := π + 1/10 - y) (by linarith) (by linarith)
  rw [h.valC (by linarith) (by linarith) (by linarith) (by linarith) (by linarith),
    show 3*π/2 + 1/5 - 1/5 = π/2 + π by ring, sin_add_pi, sin_pi_div_two,
    div_le_iff₀ (by linarith), show y - 1/10 = π - (π + 1/10 - y) by ring, sin_pi_sub]
  nlinarith

lemma Good.min_mid (h : Good f) {y : ℝ} (hy : 1/10 < y) (hy1 : y < π - 1/100) :
    ∃ r, 0 < r ∧ avg f y r < 0 := by
  have p1 := pi_lo
  refine ⟨π + 1/10 + (π + 1/10 - y)/2, by linarith, ?_⟩
  rw [h.valB (by linarith) (by linarith) (by linarith) (by linarith) (by linarith),
    show π + 1/10 + (π + 1/10 - y)/2 - 1/10 = (π + 1/10 - y)/2 + π by ring, sin_add_pi]
  have a1 : 0 < sin y := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have a2 : 0 < sin ((π + 1/10 - y)/2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  apply div_neg_of_neg_of_pos _ (by linarith)
  nlinarith [mul_pos a1 a2]

lemma Good.zero_mid (h : Good f) {y : ℝ} (hy : 1/100 ≤ y) (hy1 : y < π + 1/10) :
    avg f y 0 = sin (y - 1/10) := by
  unfold avg
  rw [ite_eq_left rfl, h.sn y hy (by linarith [pi_lo])]

/-- a radius `r ≥ P` never beats the averages when the extremal value is nonzero -/
lemma Good.lt_P (h : Good f) {y r σ : ℝ} (hr : 0 < r) (hM : 0 < σ * avg f y r)
    (hmax : ∀ s, 0 ≤ s → σ * avg f y s ≤ σ * avg f y r) : r < 2 * π + 1/5 := by
  have p1 := pi_lo
  by_contra hcon
  push Not at hcon
  have e : G f (y + r) - G f (y - r)
      = G f (y + (r - (2 * π + 1/5))) - G f (y - (r - (2 * π + 1/5))) := by
    rw [← h.Gper (y + (r - (2 * π + 1/5))), ← h.Gper (y - r)]
    congr 2 <;> ring
  rcases eq_or_lt_of_le hcon with h1 | h1
  · rw [h.S y hr.ne', e, ← h1] at hM; simp at hM
  · have h2 := hmax (r - (2 * π + 1/5)) (by linarith)
    rw [h.S y hr.ne', e] at h2 hM
    rw [h.S y (by linarith)] at h2
    set A := G f (y + (r - (2 * π + 1/5))) - G f (y - (r - (2 * π + 1/5)))
    rw [← mul_div_assoc] at h2 hM
    rw [← mul_div_assoc] at h2
    have hA : 0 < σ * A := by
      rcases div_pos_iff.1 hM with hh | hh
      · exact hh.1
      · linarith [hh.2]
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at h2
    nlinarith

/-- first order condition at an extremal radius (`σ = 1` max, `σ = -1` min) -/
lemma Good.foc (h : Good f) {y r σ : ℝ} (hσ : σ ≠ 0) (hr : 0 < r)
    (hmax : ∀ s, 0 ≤ s → σ * avg f y s ≤ σ * avg f y r) :
    f (y + r) + f (y - r) = 2 * avg f y r := by
  have hD : HasDerivAt (fun s => σ * ((G f (y + s) - G f (y - s)) - avg f y r * (2 * s)))
      (σ * ((f (y + r) + f (y - r)) - avg f y r * (2 * 1))) r :=
    ((h.hS y r).sub (((hasDerivAt_id r).const_mul 2).const_mul _)).const_mul σ
  have hl : IsLocalMax (fun s => σ * ((G f (y + s) - G f (y - s)) - avg f y r * (2 * s))) r := by
    filter_upwards [lt_mem_nhds hr] with s hs
    have h1 := hmax s hs.le
    have e1 : G f (y + s) - G f (y - s) = avg f y s * (2 * s) := by
      rw [h.S y hs.ne']; field_simp
    have e2 : G f (y + r) - G f (y - r) = avg f y r * (2 * r) := by
      rw [h.S y hr.ne']; field_simp
    rw [e1, e2]; nlinarith
  have := hl.hasDerivAt_eq_zero hD
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd h0 hσ
  · linarith

/-- second order exclusion -/
lemma Good.soc (h : Good f) {y r σ a b : ℝ} (hσ : σ ≠ 0) (hr : 0 < r)
    (hmax : ∀ s, 0 ≤ s → σ * avg f y s ≤ σ * avg f y r) (ha0 : 0 < a) (hab : a < b) (ha : a ≤ r)
    (hb : r ≤ b)
    (hm : StrictMonoOn (fun s => σ * (f (y + s) + f (y - s))) (Icc a b)) : False := by
  have hf := h.foc hσ hr hmax
  obtain ⟨t, h1, h2, h3⟩ := no_max
    (D := fun s => σ * ((G f (y + s) - G f (y - s)) - avg f y r * (2 * s)))
    (e := fun s => σ * ((f (y + s) + f (y - s)) - avg f y r * (2 * 1))) hab ha hb
    (fun s => ((h.hS y s).sub (((hasDerivAt_id s).const_mul 2).const_mul _)).const_mul σ)
    (fun s hs t ht hst => by have := hm hs ht hst; simp only at this ⊢; linarith)
    (by simp only; rw [hf]; ring)
  have ht : 0 < t := by linarith
  have e1 : G f (y + t) - G f (y - t) = avg f y t * (2 * t) := by
    rw [h.S y ht.ne']; field_simp
  have e2 : G f (y + r) - G f (y - r) = avg f y r * (2 * r) := by
    rw [h.S y hr.ne']; field_simp
  simp only at h3
  rw [e1, e2] at h3
  have := hmax t ht.le
  nlinarith

lemma sin_lip {a b : ℝ} (hab : a < b) : |sin b - sin a| ≤ b - a := by
  have := abs_sin_sub_sin_le b a
  rwa [abs_of_pos (sub_pos.2 hab)] at this

/-- Maximal radii. -/
lemma Good.max (h : Good f) {y r : ℝ} (hy0 : 0 < y) (hy1 : y < π + 1/10) (hy2 : y ≠ 1/10)
    (hy3 : y ≠ π) (hr : 0 < r) (hmax : ∀ s, 0 ≤ s → avg f y s ≤ avg f y r) : r ∈ Crit := by
  have p1 := pi_lo
  have p2 := pi_hi
  have hmax' : ∀ s, 0 ≤ s → 1 * avg f y s ≤ 1 * avg f y r := by simpa using hmax
  have hM : 0 < avg f y r := by
    rcases lt_or_gt_of_ne hy2 with hh | hh
    · have := h.max_small hy0 hh.le
      linarith [hmax (π/2 + 1/10) (by linarith)]
    · have := hmax 0 le_rfl
      rw [h.zero_mid (by linarith) hy1] at this
      linarith [sin_pos_of_pos_of_lt_pi (x := y - 1/10) (by linarith) (by linarith)]
  have hrP := h.lt_P hr (by simpa using hM) hmax'
  have hS := h.S y hr.ne'
  have hfoc := h.foc one_ne_zero hr hmax'
  have harc : ¬ (|r - y| ≤ 1/100 ∨ |r - (2 * π + 1/5 - y)| ≤ 1/100) := by
    intro hr2
    rcases le_or_gt (π - 1/100) y with hyL | hyL
    · have a1 := h.nearL hyL hy1 hr2
      have a2 := h.max_L hyL hy1
      have a3 := hmax 0 le_rfl
      have := (abs_le.1 a1).2
      linarith
    rcases hr2 with hr2 | hr2
    · rw [abs_le] at hr2
      rcases le_or_gt (y + r) (1/10) with hs | hs
      · -- the function is nonpositive on the relevant range
        have hneg : ∀ x, 0 ≤ x → x ≤ 1/10 → 0 ≤ - f x := by
          intro x hx hx'
          rcases le_total x (1/100) with h1 | h1
          · rw [h.arc x (abs_le.2 ⟨by linarith, h1⟩)]; nlinarith [s0_gt]
          · rw [h.sn x h1 (by linarith)]
            linarith [sin_nonpos_of_nonpos_of_neg_pi_le (x := x - 1/10) (by linarith) (by linarith)]
        have key : G f (y + r) ≤ G f (y - r) := by
          have m := fun a b (h1 : 0 ≤ a) (h2 : a ≤ b) (h3 : b ≤ 1/10) =>
            mono_of (E := fun z => - G f z) (e := fun z => - f z)
              (fun z => (h.hG z).neg) hneg h1 h2 h3
          rcases le_total r y with h1 | h1
          · linarith [m (y - r) (y + r) (by linarith) (by linarith) hs]
          · have := m (r - y) (y + r) (by linarith) (by linarith) hs
            rw [← h.even (r - y), show -(r - y) = y - r by ring] at this
            linarith
        rw [hS] at hM
        rcases div_pos_iff.1 hM with hh | hh <;> linarith [hh.1, hh.2]
      · -- strict convexity
        refine h.soc (a := Max.max (y - 1/100) (1/10 - y)) (b := y + 1/100) one_ne_zero hr hmax'
          ?_ (max_lt (by linarith) (by linarith [hr2.2])) (max_le (by linarith [hr2.1]) (by linarith))
          (by linarith [hr2.2]) ?_
        · rcases lt_or_gt_of_ne hy2 with hh | hh
          · exact lt_max_of_lt_right (by linarith)
          · exact lt_max_of_lt_left (by linarith)
        · intro s hs t ht hst
          have s1 := (max_le_iff.1 hs.1)
          have t1 := (max_le_iff.1 ht.1)
          have s2 := hs.2
          have t2 := ht.2
          simp only
          rw [h.arc (y - s) (abs_le.2 ⟨by linarith, by linarith [s1.1]⟩),
            h.arc (y - t) (abs_le.2 ⟨by linarith, by linarith [t1.1]⟩),
            h.sn (y + s) (by linarith [s1.2]) (by linarith),
            h.sn (y + t) (by linarith [t1.2]) (by linarith)]
          have := (abs_le.1 (sin_lip (a := y + s - 1/10) (b := y + t - 1/10) (by linarith))).1
          nlinarith [s0_gt]
    · rcases lt_or_gt_of_ne hy2 with hh | hh
      · have a1 := (abs_le.1 (h.near0 hy0 hh.le hr2)).2
        have a2 := h.max_small hy0 hh.le
        have a3 := hmax (π/2 + 1/10) (by linarith)
        linarith
      · rw [abs_le] at hr2
        have e1 : G f (y + r) = G f (y + r - (2 * π + 1/5)) := by
          rw [← h.Gper (y + r - (2 * π + 1/5))]; congr 1; ring
        have e2 : G f (y - r) = G f (y - r + (2 * π + 1/5)) := by rw [h.Gper]
        have a := h.Gge (x := y + r - (2 * π + 1/5)) (y := y - r + (2 * π + 1/5))
          (by linarith [hr2.1]) (by linarith [hr2.2]) (by linarith [hr2.1])
        have b : cos (y + r - (2 * π + 1/5) - 1/10) - cos (y - r + (2 * π + 1/5) - 1/10)
            = 2 * sin (y - 1/10) * sin (2 * π + 1/5 - r) := by
          rw [show y + r - (2 * π + 1/5) - 1/10 = (y - 1/10) - (2 * π + 1/5 - r) by ring,
            show y - r + (2 * π + 1/5) - 1/10 = (y - 1/10) + (2 * π + 1/5 - r) by ring,
            cos_sub (y - 1/10), cos_add (y - 1/10)]; ring
        have c1 : 0 < sin (y - 1/10) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        have c2 : 0 ≤ sin (2 * π + 1/5 - r) :=
          sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hr2.1])
        have c3 := mul_nonneg c1.le c2
        rw [hS, e1, e2] at hM
        rcases div_pos_iff.1 hM with hh | hh <;> linarith [hh.1, hh.2]
  push Not at harc
  refine h.crit hy0 hy1 hy2 hy3 hr hrP harc.1 harc.2 ?_
  rw [hfoc, hS]; field_simp

/-- Minimal radii. -/
lemma Good.min (h : Good f) {y r : ℝ} (hy0 : 0 < y) (hy1 : y < π + 1/10) (hy2 : y ≠ 1/10)
    (hy3 : y ≠ π) (hr : 0 < r) (hmin : ∀ s, 0 ≤ s → avg f y r ≤ avg f y s) :
    r ∈ Crit ∨ avg f y 0 ≤ avg f y r := by
  have p1 := pi_lo
  have p2 := pi_hi
  have hmax' : ∀ s, 0 ≤ s → (-1) * avg f y s ≤ (-1) * avg f y r := by
    intro s hs; linarith [hmin s hs]
  have hM : avg f y r < 0 := by
    rcases lt_or_gt_of_ne hy2 with hh | hh
    · have := h.min_small hy0 hh.le
      linarith [hmin (3*π/2 + 1/10) (by linarith)]
    · rcases lt_or_ge y (π - 1/100) with hyL | hyL
      · obtain ⟨s, hs, hs'⟩ := h.min_mid hh hyL
        linarith [hmin s hs.le]
      · have := h.min_L hyL hy1
        linarith [hmin (3*π/2 + 1/5) (by linarith)]
  have hrP := h.lt_P hr (by linarith) hmax'
  have hS := h.S y hr.ne'
  have hfoc := h.foc (by norm_num) hr hmax'
  by_cases h0 : avg f y 0 ≤ avg f y r
  · exact Or.inr h0
  left
  have harc : ¬ (|r - y| ≤ 1/100 ∨ |r - (2 * π + 1/5 - y)| ≤ 1/100) := by
    intro hr2
    rcases le_or_gt (π - 1/100) y with hyL | hyL
    · have a1 := h.nearL hyL hy1 hr2
      have a2 := h.min_L hyL hy1
      have a3 := hmin (3*π/2 + 1/5) (by linarith)
      have := (abs_le.1 a1).1
      linarith
    rcases hr2 with hr2 | hr2
    · rw [abs_le] at hr2
      rcases lt_or_ge y (1/100) with hs | hs
      · -- compare with the linear function
        apply h0
        have m := mono_of (E := fun z => G f z + s0 / 2 * z ^ 2) (e := fun z => f z + s0 / 2 * (2 * z))
          (a := -(1/100)) (b := 3/100)
          (fun z => (h.hG z).add (by simpa using (hasDerivAt_pow 2 z).const_mul (s0 / 2)))
          (fun z h1 h2 => by
            rcases le_total z (1/100) with h3 | h3
            · rw [h.arc z (abs_le.2 ⟨h1, h3⟩)]; linarith
            · rw [h.sn z h3 (by linarith)]
              have a1 : sin (1/10 - z) ≤ sin (9/100) :=
                sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
              have a2 : sin (z - 1/10) = - sin (1/10 - z) := by rw [← sin_neg]; congr 1; ring
              have a3 : sin (9/100) = s0 / 100 := by unfold s0; ring
              rw [a2]; nlinarith [s0_gt])
          (x := y - r) (y := y + r) (by linarith) (by linarith) (by linarith)
        have e0 : avg f y 0 = - s0 * y := by
          unfold avg; rw [ite_eq_left rfl, h.arc y (abs_le.2 ⟨by linarith, hs.le⟩)]
        rw [e0, hS, le_div_iff₀ (by linarith)]
        simp only at m
        nlinarith
      · have a := h.Gge (x := y - r) (y := y + r) (by linarith) (by linarith) (by linarith)
        have b : cos (y - r - 1/10) - cos (y + r - 1/10) = 2 * sin (y - 1/10) * sin r := by
          rw [show y - r - 1/10 = (y - 1/10) - r by ring, show y + r - 1/10 = (y - 1/10) + r by ring,
            cos_sub (y - 1/10), cos_add (y - 1/10)]; ring
        rcases lt_or_gt_of_ne hy2 with hh | hh
        · apply h0
          have c1 : sin (y - 1/10) < 0 := sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
          rw [h.zero_mid hs hy1, hS, le_div_iff₀ (by linarith)]
          nlinarith [sin_lt hr]
        · have c1 : 0 < sin (y - 1/10) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          have c2 : 0 ≤ sin r := sin_nonneg_of_nonneg_of_le_pi hr.le (by linarith)
          have c3 := mul_nonneg c1.le c2
          rw [hS] at hM
          rcases div_neg_iff.1 hM with hh | hh <;> linarith [hh.1, hh.2]
    · rcases lt_or_gt_of_ne hy2 with hh | hh
      · have a1 := (abs_le.1 (h.near0 hy0 hh.le hr2)).1
        have a2 := h.min_small hy0 hh.le
        have a3 := hmin (3*π/2 + 1/10) (by linarith)
        linarith
      · rw [abs_le] at hr2
        refine h.soc (a := 2 * π + 1/5 - y - 1/100) (b := 2 * π + 1/5 - y + 1/100)
          (by norm_num) hr hmax' (by linarith) (by linarith) (by linarith) (by linarith) ?_
        intro s hs t ht hst
        have s1 := hs.1
        have t1 := ht.1
        have s2 := hs.2
        have t2 := ht.2
        have E : ∀ s, 2 * π + 1/5 - y - 1/100 ≤ s → s ≤ 2 * π + 1/5 - y + 1/100 →
            f (y + s) + f (y - s) = - s0 * (y + s - (2 * π + 1/5)) - sin (s - y - 1/10) := by
          intro s s1 s2
          have e2 : f (y + s) = f (y + s - (2 * π + 1/5)) := by
            rw [← h.per (y + s - (2 * π + 1/5))]; congr 1; ring
          rw [e2, h.arc _ (abs_le.2 ⟨by linarith, by linarith⟩), show y - s = -(s - y) by ring, h.odd,
            h.sn (s - y) (by linarith) (by linarith)]; ring
        simp only
        rw [E s s1 s2, E t t1 t2]
        have := (abs_le.1 (sin_lip (a := s - y - 1/10) (b := t - y - 1/10) (by linarith))).1
        nlinarith [s0_gt]
  push Not at harc
  refine h.crit hy0 hy1 hy2 hy3 hr hrP harc.1 harc.2 ?_
  rw [hfoc, hS]; field_simp
end Swarm
