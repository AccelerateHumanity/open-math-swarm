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
    have h2 : HasDerivAt (fun x => G f (-x) - G f x) ((-1:ℝ) • f (-x) - f x) x := h1.sub (h.hG x)
    rw [h.odd] at h2; simpa using h2
  have h3 := is_const_of_deriv_eq_zero (fun x => (this x).differentiableAt)
    (fun x => (this x).deriv) x 0
  simp only [neg_zero, sub_self] at h3; linarith

lemma Good.Gper (h : Good f) (x : ℝ) : G f (x + (2 * π + 1/5)) = G f x := by
  have : ∀ x, HasDerivAt (fun x => G f (x + (2 * π + 1/5)) - G f x) 0 x := by
    intro x
    have h1 := (h.hG (x + (2 * π + 1/5))).comp_add_const x (2 * π + 1/5)
    have h2 : HasDerivAt (fun x => G f (x + (2 * π + 1/5)) - G f x)
        (f (x + (2 * π + 1/5)) - f x) x := h1.sub (h.hG x)
    rwa [h.per, sub_self] at h2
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
  linarith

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
