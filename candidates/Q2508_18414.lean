import Mathlib
namespace Swarm
open MeasureTheory
/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)
/-- The triangle `x y z` is obtuse: one of its angles is greater than `π / 2`. -/
def Obtuse (x y z : Plane) : Prop :=
  Real.pi / 2 < EuclideanGeometry.angle x y z ∨ Real.pi / 2 < EuclideanGeometry.angle y z x ∨
    Real.pi / 2 < EuclideanGeometry.angle z x y

/-- the inner product of `x - y` and `z - y` in coordinates -/
def ip (x y z : Plane) : ℝ := (x 0 - y 0) * (z 0 - y 0) + (x 1 - y 1) * (z 1 - y 1)

/-- twice the signed area of the triangle `x y z` -/
def dt (x y z : Plane) : ℝ := (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)

lemma angle_iff (x y z : Plane) : Real.pi / 2 < EuclideanGeometry.angle x y z ↔ ip x y z < 0 := by
  unfold EuclideanGeometry.angle
  rw [← InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle]
  simp [ip, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

lemma obtuse_iff (x y z : Plane) : Obtuse x y z ↔ ip x y z < 0 ∨ ip y z x < 0 ∨ ip z x y < 0 := by
  simp only [Obtuse, angle_iff]

lemma obtuse_swap (x y z : Plane) : Obtuse x y z ↔ Obtuse y x z := by
  have h (a b c : Plane) : ip a b c = ip c b a := by unfold ip; ring
  rw [obtuse_iff, obtuse_iff, h y x z, h x z y, h z y x]; tauto

lemma obtuse_rot (x y z : Plane) : Obtuse x y z ↔ Obtuse y z x := by
  rw [obtuse_iff, obtuse_iff]; tauto

lemma collinear_of_dt (a b c : Plane) (h : dt a b c = 0) : Collinear ℝ {a, b, c} := by
  rw [collinear_iff_of_mem (p₀ := a) (by simp)]
  unfold dt at h
  by_cases hb : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 = 0
  · have h0 : b 0 = a 0 := by nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)]
    have h1 : b 1 = a 1 := by nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)]
    refine ⟨c - a, ?_⟩
    rintro p (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨0, by ext i; fin_cases i <;> simp [h0, h1]⟩
    · exact ⟨1, by simp⟩
  · refine ⟨b - a, ?_⟩
    rintro p (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · refine ⟨((p 0 - a 0) * (b 0 - a 0) + (p 1 - a 1) * (b 1 - a 1)) /
        ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2), ?_⟩
      ext i
      fin_cases i
      · simp
        field_simp
        linear_combination (-(b 1 - a 1)) * h
      · simp
        field_simp
        linear_combination (b 0 - a 0) * h

lemma st_core (p q c s t : ℝ) (hp : 0 < p) (hq : 0 < q) (hc : 0 ≤ c) (hs : 0 < s) (ht : 0 < t)
    (hst : s + t ≠ 1) (h2 : 0 ≤ p - s * p - t * c) (h3 : 0 ≤ q - s * c - t * q)
    (h4 : 0 ≤ s * (s - 1) * p + t ^ 2 * q + t * (2 * s - 1) * c)
    (h5 : 0 ≤ t * (t - 1) * q + s ^ 2 * p + s * (2 * t - 1) * c)
    (h6 : 0 ≤ s * (s - 1) * p + t * (t - 1) * q + (1 - s - t + 2 * s * t) * c) :
    s = 1 ∧ t = 1 := by
  rcases lt_or_gt_of_ne hst with h | h
  · exfalso
    have hv : 0 < s ^ 2 * p + 2 * s * t * c + t ^ 2 * q := by positivity
    have := mul_pos (sub_pos.2 h) hv
    have a := mul_nonneg hs.le h4
    have b := mul_nonneg ht.le h5
    nlinarith
  · have a := mul_nonneg hs.le h2
    have b := mul_nonneg ht.le h3
    have hc0 : c = 0 := by
      by_contra hne
      have : 0 < c := lt_of_le_of_ne hc (Ne.symm hne)
      nlinarith [mul_pos this (sub_pos.2 h)]
    subst hc0
    have s1 : s ≤ 1 := by
      by_contra hh; push Not at hh; nlinarith [mul_pos (sub_pos.2 hh) hp]
    have t1 : t ≤ 1 := by
      by_contra hh; push Not at hh; nlinarith [mul_pos (sub_pos.2 hh) hq]
    have e1 : 0 ≤ s * (1 - s) * p := by have := sub_nonneg.2 s1; positivity
    have e2 : 0 ≤ t * (1 - t) * q := by have := sub_nonneg.2 t1; positivity
    have z1 : s * (1 - s) * p = 0 := by nlinarith
    have z2 : t * (1 - t) * q = 0 := by nlinarith
    constructor
    · have : 1 - s = 0 := by simpa [hs.ne', hp.ne'] using z1
      linarith
    · have : 1 - t = 0 := by simpa [ht.ne', hq.ne'] using z2
      linarith

/-- the case where the direction from `a` to `v` lies between those to `u` and `w` -/
lemma mid_case (a u v w : Plane) (h1 : 0 < dt a u v * dt a v w) (h2 : 0 < dt a u v * dt a u w)
    (hn : dt u v w ≠ 0)
    (H1 : 0 ≤ ip u a w) (H2 : 0 ≤ ip a u v) (H3 : 0 ≤ ip a w v)
    (H4 : 0 ≤ ip a v u) (H5 : 0 ≤ ip a v w) (H6 : 0 ≤ ip u v w) :
    v = u + w - a := by
  have hD : dt a u w ≠ 0 := by rintro h; simp [h] at h2
  have hs : 0 < dt a v w / dt a u w := by
    have : 0 < dt a v w * dt a u w := by
      by_contra hh; push Not at hh
      nlinarith [mul_pos h1 h2, mul_nonneg (sq_nonneg (dt a u v)) (neg_nonneg.2 hh)]
    rw [← mul_div_mul_right _ _ hD]; exact div_pos this (mul_self_pos.2 hD)
  have ht : 0 < dt a u v / dt a u w := by
    rw [← mul_div_mul_right _ _ hD]; exact div_pos h2 (mul_self_pos.2 hD)
  set s := dt a v w / dt a u w with hsd
  set t := dt a u v / dt a u w with htd
  have e0 : v 0 = a 0 + s * (u 0 - a 0) + t * (w 0 - a 0) := by
    rw [hsd, htd]; field_simp; unfold dt; ring
  have e1 : v 1 = a 1 + s * (u 1 - a 1) + t * (w 1 - a 1) := by
    rw [hsd, htd]; field_simp; unfold dt; ring
  have hst : s + t ≠ 1 := by
    intro h; apply hn
    have : s = 1 - t := by linarith
    unfold dt; rw [e0, e1, this]; ring
  have hp : 0 < (u 0 - a 0) ^ 2 + (u 1 - a 1) ^ 2 := by
    rcases eq_or_ne (u 0 - a 0) 0 with h | h
    · rcases eq_or_ne (u 1 - a 1) 0 with h' | h'
      · exact absurd (by unfold dt; rw [h, h']; ring) hD
      · have := pow_pos (abs_pos.2 h') 2; rw [sq_abs] at this; positivity
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity
  have hq : 0 < (w 0 - a 0) ^ 2 + (w 1 - a 1) ^ 2 := by
    rcases eq_or_ne (w 0 - a 0) 0 with h | h
    · rcases eq_or_ne (w 1 - a 1) 0 with h' | h'
      · exact absurd (by unfold dt; rw [h, h']; ring) hD
      · have := pow_pos (abs_pos.2 h') 2; rw [sq_abs] at this; positivity
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity
  unfold ip at H1 H2 H3 H4 H5 H6
  rw [e0, e1] at H2 H3 H4 H5 H6
  obtain ⟨r1, r2⟩ := st_core _ _ ((u 0 - a 0) * (w 0 - a 0) + (u 1 - a 1) * (w 1 - a 1)) s t
    hp hq H1 hs ht hst (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  ext i
  fin_cases i
  · simp [e0, r1, r2]; ring
  · simp [e1, r1, r2]; ring

/-- Four points, no three collinear, with no obtuse triangle form a parallelogram. -/
lemma four_points (a u v w : Plane) (n1 : dt a u v ≠ 0) (n2 : dt a v w ≠ 0) (n3 : dt a u w ≠ 0)
    (n4 : dt u v w ≠ 0) (o1 : ¬ Obtuse a u v) (o2 : ¬ Obtuse a u w) (o3 : ¬ Obtuse a v w)
    (o4 : ¬ Obtuse u v w) : w = a + u - v ∨ w = a + v - u ∨ w = u + v - a := by
  have hc (a b c : Plane) : ip a b c = ip c b a := by unfold ip; ring
  rw [obtuse_iff] at o1 o2 o3 o4
  push Not at o1 o2 o3 o4
  obtain ⟨a1, a2, a3⟩ := o1
  obtain ⟨b1, b2, b3⟩ := o2
  obtain ⟨c1, c2, c3⟩ := o3
  obtain ⟨d1, d2, d3⟩ := o4
  have s1 (a b c : Plane) : dt a b c = - dt a c b := by unfold dt; ring
  have s2 (a b c : Plane) : dt a b c = dt b c a := by unfold dt; ring
  have key : dt a u w * ip v a v = dt a u v * ip v a w + dt a v w * ip u a v := by
    unfold dt ip; ring
  have vv : 0 ≤ ip v a v := by unfold ip; nlinarith [sq_nonneg (v 0 - a 0), sq_nonneg (v 1 - a 1)]
  have a1' := a1; have a2' := a2; have a3' := a3; have b1' := b1; have b2' := b2; have b3' := b3
  have c1' := c1; have c2' := c2; have c3' := c3; have d1' := d1; have d2' := d2; have d3' := d3
  rw [hc] at a1' a2' a3' b1' b2' b3' c1' c2' c3' d1' d2' d3'
  have g13 := mul_ne_zero n1 n3
  rcases lt_or_gt_of_ne (mul_ne_zero n1 n2) with h | h
  · rcases lt_or_gt_of_ne g13 with h' | h'
    · have := mid_case a v u w (by rw [s1 a v u]; linarith) (by rw [s1 a v u]; linarith)
        (by rw [s2 v u w, s1 u w v]; simpa using n4)
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
        (by assumption)
      left; rw [this]; abel
    · have h3 : dt a u w * dt a v w < 0 := by
        by_contra hh; push Not at hh
        nlinarith [mul_neg_of_pos_of_neg h' h, mul_nonneg (sq_nonneg (dt a u v)) hh]
      have := mid_case a u w v (by rw [s1 a w v]; linarith) (by linarith)
        (by rw [s1 u w v]; simpa using n4)
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
        (by assumption)
      right; right; exact this
  · have h3 : 0 < dt a u v * dt a u w := by
      rcases lt_or_gt_of_ne g13 with h' | h'
      · exfalso
        have k : dt a u v * dt a u w * ip v a v =
            dt a u v ^ 2 * ip v a w + dt a u v * dt a v w * ip u a v := by
          linear_combination (dt a u v) * key
        have p1 : 0 ≤ dt a u v ^ 2 * ip v a w := mul_nonneg (sq_nonneg _) (by assumption)
        have p2 : 0 ≤ dt a u v * dt a v w * ip u a v := mul_nonneg h.le (by assumption)
        have vv0 : ip v a v = 0 := by
          by_contra hne
          have := mul_neg_of_neg_of_pos h' (lt_of_le_of_ne vv (Ne.symm hne))
          linarith
        apply n1
        obtain ⟨z0, z1⟩ := mul_self_add_mul_self_eq_zero.1 vv0
        unfold dt; rw [z0, z1]; ring
      · exact h'
    have := mid_case a u v w h h3 n4
        (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
        (by assumption)
    right; left; rw [this]; abel
/-- A Boolean as an integer. -/
def bi (b : Bool) : ℤ := cond b 1 0
/-- A function of the number of true values among three Booleans. -/
def tv (a b c d : ℤ) (p q r : Bool) : ℤ :=
  cond p (cond q (cond r d c) (cond r c b)) (cond q (cond r c b) (cond r b a))
/-- `(p - q) (a + b r)`. -/
def sd (a b : ℤ) (p q r : Bool) : ℤ := (bi p - bi q) * (a + b * bi r)
/-- The functions whose squares enter the certificate. -/
def gs : Fin 16 → Bool → Bool → Bool → Bool → ℤ := ![
  fun s p q r => cond s 0 (tv (1433) (796) (23) (-1396) p q r),
  fun s p q r => cond s 0 (tv (0) (1716504) (-1773733) (1617065) p q r),
  fun s p q r => cond s 0 (tv (0) (0) (6156847) (-4331795) p q r),
  fun s p q r => cond s 0 (tv (0) (0) (0) (1) p q r),
  fun s p q r => cond s (sd (5261) (-1668) p q r) 0,
  fun s p q r => cond s (sd (5261) (-1668) q r p) 0,
  fun s p q r => cond s (sd (5261) (-1668) p r q) 0,
  fun s p q r => cond s (sd (0) (1) p q r) 0,
  fun s p q r => cond s (sd (0) (1) q r p) 0,
  fun s p q r => cond s (sd (0) (1) p r q) 0,
  fun s p q r => cond s 0 (sd (184) (-91) p q r),
  fun s p q r => cond s 0 (sd (184) (-91) q r p),
  fun s p q r => cond s 0 (sd (184) (-91) p r q),
  fun s p q r => cond s 0 (sd (0) (1) p q r),
  fun s p q r => cond s 0 (sd (0) (1) q r p),
  fun s p q r => cond s 0 (sd (0) (1) p r q)]
/-- The weights of the squares. -/
def ws : Fin 16 → ℕ := ![111199152835387536, 64782344134, 15078026, 588635595495785089032, 5048101945546168, 5048101945546168, 5048101945546168, 83939839150541681504, 83939839150541681504, 83939839150541681504, 721686530856477985, 721686530856477985, 721686530856477985, 105510570811217081407, 105510570811217081407, 105510570811217081407]
/-- The weighted sum of products. -/
def th (s p q r p' q' r' : Bool) : ℤ := 111199152835387536 * ((fun s p q r => cond s 0 (tv (1433) (796) (23) (-1396) p q r)) s p q r * (fun s p q r => cond s 0 (tv (1433) (796) (23) (-1396) p q r)) s p' q' r') + 64782344134 * ((fun s p q r => cond s 0 (tv (0) (1716504) (-1773733) (1617065) p q r)) s p q r * (fun s p q r => cond s 0 (tv (0) (1716504) (-1773733) (1617065) p q r)) s p' q' r') + 15078026 * ((fun s p q r => cond s 0 (tv (0) (0) (6156847) (-4331795) p q r)) s p q r * (fun s p q r => cond s 0 (tv (0) (0) (6156847) (-4331795) p q r)) s p' q' r') + 588635595495785089032 * ((fun s p q r => cond s 0 (tv (0) (0) (0) (1) p q r)) s p q r * (fun s p q r => cond s 0 (tv (0) (0) (0) (1) p q r)) s p' q' r') + 5048101945546168 * ((fun s p q r => cond s (sd (5261) (-1668) p q r) 0) s p q r * (fun s p q r => cond s (sd (5261) (-1668) p q r) 0) s p' q' r') + 5048101945546168 * ((fun s p q r => cond s (sd (5261) (-1668) q r p) 0) s p q r * (fun s p q r => cond s (sd (5261) (-1668) q r p) 0) s p' q' r') + 5048101945546168 * ((fun s p q r => cond s (sd (5261) (-1668) p r q) 0) s p q r * (fun s p q r => cond s (sd (5261) (-1668) p r q) 0) s p' q' r') + 83939839150541681504 * ((fun s p q r => cond s (sd (0) (1) p q r) 0) s p q r * (fun s p q r => cond s (sd (0) (1) p q r) 0) s p' q' r') + 83939839150541681504 * ((fun s p q r => cond s (sd (0) (1) q r p) 0) s p q r * (fun s p q r => cond s (sd (0) (1) q r p) 0) s p' q' r') + 83939839150541681504 * ((fun s p q r => cond s (sd (0) (1) p r q) 0) s p q r * (fun s p q r => cond s (sd (0) (1) p r q) 0) s p' q' r') + 721686530856477985 * ((fun s p q r => cond s 0 (sd (184) (-91) p q r)) s p q r * (fun s p q r => cond s 0 (sd (184) (-91) p q r)) s p' q' r') + 721686530856477985 * ((fun s p q r => cond s 0 (sd (184) (-91) q r p)) s p q r * (fun s p q r => cond s 0 (sd (184) (-91) q r p)) s p' q' r') + 721686530856477985 * ((fun s p q r => cond s 0 (sd (184) (-91) p r q)) s p q r * (fun s p q r => cond s 0 (sd (184) (-91) p r q)) s p' q' r') + 105510570811217081407 * ((fun s p q r => cond s 0 (sd (0) (1) p q r)) s p q r * (fun s p q r => cond s 0 (sd (0) (1) p q r)) s p' q' r') + 105510570811217081407 * ((fun s p q r => cond s 0 (sd (0) (1) q r p)) s p q r * (fun s p q r => cond s 0 (sd (0) (1) q r p)) s p' q' r') + 105510570811217081407 * ((fun s p q r => cond s 0 (sd (0) (1) p r q)) s p q r * (fun s p q r => cond s 0 (sd (0) (1) p r q)) s p' q' r')
lemma th_eq (s p q r p' q' r' : Bool) :
    th s p q r p' q' r' = ∑ k, (ws k : ℤ) * (gs k s p q r * gs k s p' q' r') := by
  revert s p q r p' q' r'; decide +kernel

/-- The finite check: the certificate inequality for all 3-graphs on five vertices without `K₄`. -/
lemma cert : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool, (b0 && b1 && b3 && b6) = false → (b0 && b2 && b4 && b7) = false → (b1 && b2 && b5 && b8) = false → (b3 && b4 && b5 && b9) = false → (b6 && b7 && b8 && b9) = false →
    th b0 b1 b3 b6 b2 b4 b7 + th b1 b0 b3 b6 b2 b5 b8 + th b2 b0 b4 b7 b1 b5 b8 + th b3 b0 b1 b6 b4 b5 b9 + th b4 b0 b2 b7 b3 b5 b9 + th b5 b1 b2 b8 b3 b4 b9 + th b6 b0 b1 b3 b7 b8 b9 + th b7 b0 b2 b4 b6 b8 b9 + th b8 b1 b2 b5 b6 b7 b9 + th b9 b3 b4 b5 b6 b7 b8
      ≤ 398370965032775847720000 * (bi (!b0) + bi (!b1) + bi (!b2) + bi (!b3) + bi (!b4) + bi (!b5) + bi (!b6) + bi (!b7) + bi (!b8) + bi (!b9)) - 1697060311039625111287200 := by
  decide +kernel

/-- `ac x y z` is true when the triangle is not obtuse. -/
noncomputable def ac (x y z : Plane) : Bool := by classical exact decide (¬ Obtuse x y z)

lemma ac_true (x y z : Plane) : ac x y z = true ↔ ¬ Obtuse x y z := by simp [ac]
lemma ac_swap (x y z : Plane) : ac x y z = ac y x z := by
  rw [Bool.eq_iff_iff, ac_true, ac_true, obtuse_swap]
lemma ac_rot (x y z : Plane) : ac x y z = ac y z x := by
  rw [Bool.eq_iff_iff, ac_true, ac_true, obtuse_rot]

lemma measurableSet_obtuse : MeasurableSet {p : Plane × Plane × Plane | Obtuse p.1 p.2.1 p.2.2} := by
  simp only [obtuse_iff, ip]
  have m (i : Fin 2) : Measurable fun y : Plane => y i := by fun_prop
  have m1 (i : Fin 2) : Measurable fun p : Plane × Plane × Plane => p.1 i := (m i).comp measurable_fst
  have m2 (i : Fin 2) : Measurable fun p : Plane × Plane × Plane => p.2.1 i :=
    (m i).comp (measurable_fst.comp measurable_snd)
  have m3 (i : Fin 2) : Measurable fun p : Plane × Plane × Plane => p.2.2 i :=
    (m i).comp (measurable_snd.comp measurable_snd)
  simp only [Set.ofPred_or]
  refine MeasurableSet.union ?_ (MeasurableSet.union ?_ ?_) <;>
  · refine measurableSet_lt ?_ measurable_const
    fun_prop

lemma measurable_ac : Measurable fun p : Plane × Plane × Plane => ac p.1 p.2.1 p.2.2 := by
  refine measurable_to_bool ?_
  have : (fun p : Plane × Plane × Plane => ac p.1 p.2.1 p.2.2) ⁻¹' {true} =
      {p : Plane × Plane × Plane | Obtuse p.1 p.2.1 p.2.2}ᶜ := by
    ext p; simp [ac_true]
  rw [this]; exact measurableSet_obtuse.compl

attribute [irreducible] ac

lemma measurable_ac' {α : Type*} [MeasurableSpace α] {f g h : α → Plane} (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h) : Measurable fun a => ac (f a) (g a) (h a) :=
  measurable_ac.comp (hf.prodMk (hg.prodMk hh))

section
variable (μ : Measure Plane) [IsProbabilityMeasure μ]

/-- the law of three independent points -/
noncomputable abbrev M3 : Measure (Plane × Plane × Plane) := μ.prod (μ.prod μ)
/-- the law of five independent points -/
noncomputable abbrev M5 : Measure (Fin 5 → Plane) := Measure.pi fun _ => μ

lemma mp_split : MeasurePreserving
    (fun x : Fin 5 → Plane => (((x 0, x 1, x 2), (x 3, x 4)) : (Plane × Plane × Plane) × Plane × Plane))
    (M5 μ) ((M3 μ).prod (μ.prod μ)) := by
  have hG : Measurable (fun p : (Plane × Plane × Plane) × Plane × Plane =>
      (![p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2] : Fin 5 → Plane)) := by
    refine measurable_pi_iff.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  have hH : Measurable (fun x : Fin 5 → Plane =>
      (((x 0, x 1, x 2), (x 3, x 4)) : (Plane × Plane × Plane) × Plane × Plane)) := by fun_prop
  refine ⟨hH, ?_⟩
  have h : M5 μ = ((M3 μ).prod (μ.prod μ)).map (fun p : (Plane × Plane × Plane) × Plane × Plane =>
      (![p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2] : Fin 5 → Plane)) := by
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hG (MeasurableSet.univ_pi hs)]
    have : (fun p : (Plane × Plane × Plane) × Plane × Plane =>
      (![p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2] : Fin 5 → Plane)) ⁻¹' (Set.univ.pi s) =
      (s 0 ×ˢ (s 1 ×ˢ s 2)) ×ˢ (s 3 ×ˢ s 4) := by
      ext p
      simp [Set.mem_pi, Fin.forall_fin_succ]
      tauto
    rw [this, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
    simp [Fin.prod_univ_succ]
    ring
  rw [h, Measure.map_map hH hG]
  convert Measure.map_id using 2
  funext p
  simp

lemma mp_perm (τ : Fin 5 → Fin 5) (hτ : Function.Injective τ) :
    MeasurePreserving (fun (x : Fin 5 → Plane) i => x (τ i)) (M5 μ) (M5 μ) := by
  have hm : Measurable (fun (x : Fin 5 → Plane) i => x (τ i)) := by fun_prop
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  let e : Fin 5 ≃ Fin 5 := Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτ)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun (x : Fin 5 → Plane) i => x (τ i)) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i => s (e.symm i)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff]
    refine ⟨fun h i => ?_, fun h i => ?_⟩
    · have := h (e.symm i)
      rwa [show τ (e.symm i) = i from e.apply_symm_apply i] at this
    · have := h (τ i)
      rwa [show e.symm (τ i) = i from e.symm_apply_apply i] at this
  rw [this, Measure.pi_pi]
  exact e.symm.prod_comp (fun i => μ (s i))

lemma mp_three (τ : Fin 5 → Fin 5) (hτ : Function.Injective τ) :
    MeasurePreserving (fun x : Fin 5 → Plane => (x (τ 0), x (τ 1), x (τ 2))) (M5 μ) (M3 μ) :=
  measurePreserving_fst.comp ((mp_split μ).comp (mp_perm μ τ hτ))

lemma square_nonneg (τ : Fin 5 → Fin 5) (hτ : Function.Injective τ)
    (g : Bool → Bool → Bool → Bool → ℤ) :
    0 ≤ ∫ x : Fin 5 → Plane,
      ((g (ac (x (τ 0)) (x (τ 1)) (x (τ 2))) (ac (x (τ 0)) (x (τ 1)) (x (τ 3)))
          (ac (x (τ 0)) (x (τ 2)) (x (τ 3))) (ac (x (τ 1)) (x (τ 2)) (x (τ 3))) *
        g (ac (x (τ 0)) (x (τ 1)) (x (τ 2))) (ac (x (τ 0)) (x (τ 1)) (x (τ 4)))
          (ac (x (τ 0)) (x (τ 2)) (x (τ 4))) (ac (x (τ 1)) (x (τ 2)) (x (τ 4))) : ℤ) : ℝ) ∂(M5 μ) := by
  let G : Plane × Plane × Plane → Plane → ℝ := fun y t =>
    (g (ac y.1 y.2.1 y.2.2) (ac y.1 y.2.1 t) (ac y.1 y.2.2 t) (ac y.2.1 y.2.2 t) : ℝ)
  have hmp := (mp_split μ).comp (mp_perm μ τ hτ)
  have hGm : Measurable (fun p : (Plane × Plane × Plane) × Plane => G p.1 p.2) := by
    have hc : Measurable (fun p : (Plane × Plane × Plane) × Plane =>
        ((ac p.1.1 p.1.2.1 p.1.2.2, ac p.1.1 p.1.2.1 p.2, ac p.1.1 p.1.2.2 p.2,
          ac p.1.2.1 p.1.2.2 p.2) : Bool × Bool × Bool × Bool)) := by
      refine (measurable_ac' ?_ ?_ ?_).prodMk ((measurable_ac' ?_ ?_ ?_).prodMk
        ((measurable_ac' ?_ ?_ ?_).prodMk (measurable_ac' ?_ ?_ ?_))) <;> fun_prop
    exact (measurable_of_countable (f := fun b : Bool × Bool × Bool × Bool =>
      (g b.1 b.2.1 b.2.2.1 b.2.2.2 : ℝ))).comp hc
  have hFm : Measurable (fun p : (Plane × Plane × Plane) × Plane × Plane =>
      G p.1 p.2.1 * G p.1 p.2.2) := by
    clear_value G
    refine Measurable.mul ?_ ?_
    · exact hGm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    · exact hGm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ b : Bool × Bool × Bool × Bool,
      |(g b.1 b.2.1 b.2.2.1 b.2.2.2 : ℝ)| ≤ C := by
    obtain ⟨C, hC⟩ := (Set.finite_range fun b : Bool × Bool × Bool × Bool =>
      |(g b.1 b.2.1 b.2.2.1 b.2.2.2 : ℝ)|).bddAbove
    exact ⟨C, fun b => hC ⟨b, rfl⟩⟩
  have hGb (y t) : |G y t| ≤ C := hC (_, _, _, _)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC default)
  have hint : Integrable (fun p : (Plane × Plane × Plane) × Plane × Plane =>
      G p.1 p.2.1 * G p.1 p.2.2) ((M3 μ).prod (μ.prod μ)) := by
    refine Integrable.of_bound hFm.aestronglyMeasurable (C * C) (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hGb _ _) (hGb _ _) (abs_nonneg _) hC0
  have e1 : ∫ p, G p.1 p.2.1 * G p.1 p.2.2 ∂((M3 μ).prod (μ.prod μ)) =
      ∫ x : Fin 5 → Plane, G (x (τ 0), x (τ 1), x (τ 2)) (x (τ 3)) *
        G (x (τ 0), x (τ 1), x (τ 2)) (x (τ 4)) ∂(M5 μ) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hFm.aestronglyMeasurable]
    rfl
  have e2 : 0 ≤ ∫ p, G p.1 p.2.1 * G p.1 p.2.2 ∂((M3 μ).prod (μ.prod μ)) := by
    rw [integral_prod _ hint]
    refine integral_nonneg fun y => ?_
    simp only [Pi.zero_apply]
    rw [integral_prod_mul (fun t => G y t) (fun t => G y t)]
    exact mul_self_nonneg _
  rw [e1] at e2
  refine e2.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
  simp only [G]; push_cast; rfl

variable (hμ : ∀ᵐ p ∂(μ.prod (μ.prod μ)), ¬ Collinear ℝ {p.1, p.2.1, p.2.2})
include hμ

lemma no_atom (a : Plane) : μ {a} = 0 := by
  by_contra h
  have h1 : (μ.prod (μ.prod μ)) ({a} ×ˢ ({a} ×ˢ {a})) = 0 := by
    refine measure_mono_null ?_ hμ
    rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
    simp only [Set.mem_singleton_iff] at hx hy hz
    subst hx hy hz
    simp [collinear_singleton]
  rw [Measure.prod_prod, Measure.prod_prod] at h1
  simp [h] at h1

lemma ae_good (τ : Fin 5 → Fin 5) (hτ : Function.Injective τ) : ∀ᵐ x ∂(M5 μ),
    dt (x (τ 0)) (x (τ 1)) (x (τ 2)) ≠ 0 ∧ x (τ 3) ≠ x (τ 0) + x (τ 1) - x (τ 2) := by
  have h1 := (mp_three μ τ hτ).quasiMeasurePreserving.ae hμ
  have hmp : MeasurePreserving (fun x : Fin 5 → Plane => ((x (τ 0), x (τ 1), x (τ 2)), x (τ 3)))
      (M5 μ) ((M3 μ).prod μ) :=
    ((MeasurePreserving.id (M3 μ)).prod (measurePreserving_fst (μ := μ) (ν := μ))).comp
      ((mp_split μ).comp (mp_perm μ τ hτ))
  have h2 : ∀ᵐ p ∂((M3 μ).prod μ), p.2 ≠ p.1.1 + p.1.2.1 - p.1.2.2 := by
    have hs : MeasurableSet {p : (Plane × Plane × Plane) × Plane | p.2 = p.1.1 + p.1.2.1 - p.1.2.2} :=
      measurableSet_eq_fun (by fun_prop) (by fun_prop)
    have : ((M3 μ).prod μ) {p | p.2 = p.1.1 + p.1.2.1 - p.1.2.2} = 0 := by
      rw [Measure.measure_prod_null hs]
      refine Filter.Eventually.of_forall fun y => ?_
      exact no_atom μ hμ (y.1 + y.2.1 - y.2.2)
    rw [ae_iff]; simpa using this
  filter_upwards [h1, hmp.quasiMeasurePreserving.ae h2] with x hx hx'
  exact ⟨fun h => hx (collinear_of_dt _ _ _ h), hx'⟩

lemma ae_k4 : ∀ᵐ x ∂(M5 μ), ∀ i j k l : Fin 5, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    (ac (x i) (x j) (x k) && ac (x i) (x j) (x l) && ac (x i) (x k) (x l) && ac (x j) (x k) (x l))
      = false := by
  have h : ∀ᵐ x ∂(M5 μ), ∀ τ : Fin 5 → Fin 5, Function.Injective τ →
      dt (x (τ 0)) (x (τ 1)) (x (τ 2)) ≠ 0 ∧ x (τ 3) ≠ x (τ 0) + x (τ 1) - x (τ 2) := by
    rw [ae_all_iff]; intro τ
    by_cases hτ : Function.Injective τ
    · filter_upwards [ae_good μ hμ τ hτ] with x hx _ using hx
    · exact Filter.Eventually.of_forall fun x h => absurd h hτ
  have ex : ∀ i j k l : Fin 5, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ∃ m : Fin 5, Function.Injective ![i, j, k, l, m] := by decide +kernel
  filter_upwards [h] with x hx
  have good : ∀ i j k l : Fin 5, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      dt (x i) (x j) (x k) ≠ 0 ∧ x l ≠ x i + x j - x k := by
    intro i j k l h1 h2 h3 h4 h5 h6
    obtain ⟨m, hm⟩ := ex i j k l h1 h2 h3 h4 h5 h6
    exact hx _ hm
  intro i j k l h1 h2 h3 h4 h5 h6
  rw [Bool.eq_false_iff]
  intro hh
  simp only [Bool.and_eq_true, ac_true] at hh
  obtain ⟨⟨⟨o1, o2⟩, o3⟩, o4⟩ := hh
  rcases four_points (x i) (x j) (x k) (x l) (good i j k l h1 h2 h3 h4 h5 h6).1
    (good i k l j h2 h3 h1 h6 h4.symm h5.symm).1 (good i j l k h1 h3 h2 h5 h4 h6.symm).1
    (good j k l i h4 h5 h1.symm h6 h2.symm h3.symm).1 o1 o2 o3 o4 with h | h | h
  · exact (good i j k l h1 h2 h3 h4 h5 h6).2 h
  · exact (good i k j l h2 h1 h3 h4.symm h6 h5).2 h
  · exact (good j k i l h4 h1.symm h5 h2.symm h6 h3).2 h

omit hμ in
/-- the probability of an obtuse triangle as an integral over five points -/
lemma integral_obtuse (τ : Fin 5 → Fin 5) (hτ : Function.Injective τ) :
    ∫ x : Fin 5 → Plane, ((bi (!ac (x (τ 0)) (x (τ 1)) (x (τ 2))) : ℤ) : ℝ) ∂(M5 μ) =
      (M3 μ).real {p | Obtuse p.1 p.2.1 p.2.2} := by
  have hmp := mp_three μ τ hτ
  rw [← integral_indicator_one measurableSet_obtuse, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable
      ((measurable_one.indicator measurableSet_obtuse).aestronglyMeasurable)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases h : Obtuse (x (τ 0)) (x (τ 1)) (x (τ 2)) 
  · have : ac (x (τ 0)) (x (τ 1)) (x (τ 2)) = false := by
      rw [Bool.eq_false_iff, Ne, ac_true]; exact fun k => k h
    simp [this, bi, h, Set.indicator]
  · have : ac (x (τ 0)) (x (τ 1)) (x (τ 2)) = true := (ac_true _ _ _).2 h
    simp [this, bi, h, Set.indicator]

/-- the ten ways to split five points into a sorted triple and a pair -/
def ta : Fin 10 → Fin 5 → Fin 5 := ![![0, 1, 2, 3, 4], ![0, 1, 3, 2, 4], ![0, 1, 4, 2, 3], ![0, 2, 3, 1, 4], ![0, 2, 4, 1, 3], ![0, 3, 4, 1, 2], ![1, 2, 3, 0, 4], ![1, 2, 4, 0, 3], ![1, 3, 4, 0, 2], ![2, 3, 4, 0, 1]]

omit hμ in
lemma ta_inj : ∀ i, Function.Injective (ta i) := by decide +kernel

omit hμ in
lemma ac_sorted (x : Fin 5 → Plane) (i j k : Fin 5) :
    ac (x i) (x j) (x k) = ac (x i) (x k) (x j) ∧ ac (x i) (x j) (x k) = ac (x j) (x k) (x i) :=
  ⟨by rw [ac_swap, ac_rot], ac_rot _ _ _⟩

lemma pointwise : ∀ᵐ x ∂(M5 μ),
    ∑ i : Fin 10, ∑ k, (ws k : ℤ) *
      (gs k (ac (x (ta i 0)) (x (ta i 1)) (x (ta i 2))) (ac (x (ta i 0)) (x (ta i 1)) (x (ta i 3)))
          (ac (x (ta i 0)) (x (ta i 2)) (x (ta i 3))) (ac (x (ta i 1)) (x (ta i 2)) (x (ta i 3))) *
        gs k (ac (x (ta i 0)) (x (ta i 1)) (x (ta i 2))) (ac (x (ta i 0)) (x (ta i 1)) (x (ta i 4)))
          (ac (x (ta i 0)) (x (ta i 2)) (x (ta i 4))) (ac (x (ta i 1)) (x (ta i 2)) (x (ta i 4))))
      ≤ 398370965032775847720000 * ∑ i : Fin 10, bi (!ac (x (ta i 0)) (x (ta i 1)) (x (ta i 2))) - 1697060311039625111287200 := by
  filter_upwards [ae_k4 μ hμ] with x hx
  have c := cert (ac (x 0) (x 1) (x 2)) (ac (x 0) (x 1) (x 3)) (ac (x 0) (x 1) (x 4)) (ac (x 0) (x 2) (x 3)) (ac (x 0) (x 2) (x 4)) (ac (x 0) (x 3) (x 4)) (ac (x 1) (x 2) (x 3)) (ac (x 1) (x 2) (x 4)) (ac (x 1) (x 3) (x 4)) (ac (x 2) (x 3) (x 4))
    (hx 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (hx 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (hx 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (hx 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (hx 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  simp only [← th_eq]
  have h032 : ac (x 0) (x 3) (x 2) = ac (x 0) (x 2) (x 3) := (ac_sorted x 0 3 2).1
  have h132 : ac (x 1) (x 3) (x 2) = ac (x 1) (x 2) (x 3) := (ac_sorted x 1 3 2).1
  have h042 : ac (x 0) (x 4) (x 2) = ac (x 0) (x 2) (x 4) := (ac_sorted x 0 4 2).1
  have h142 : ac (x 1) (x 4) (x 2) = ac (x 1) (x 2) (x 4) := (ac_sorted x 1 4 2).1
  have h043 : ac (x 0) (x 4) (x 3) = ac (x 0) (x 3) (x 4) := (ac_sorted x 0 4 3).1
  have h143 : ac (x 1) (x 4) (x 3) = ac (x 1) (x 3) (x 4) := (ac_sorted x 1 4 3).1
  have h021 : ac (x 0) (x 2) (x 1) = ac (x 0) (x 1) (x 2) := (ac_sorted x 0 2 1).1
  have h031 : ac (x 0) (x 3) (x 1) = ac (x 0) (x 1) (x 3) := (ac_sorted x 0 3 1).1
  have h231 : ac (x 2) (x 3) (x 1) = ac (x 1) (x 2) (x 3) := (ac_rot (x 1) (x 2) (x 3)).symm
  have h041 : ac (x 0) (x 4) (x 1) = ac (x 0) (x 1) (x 4) := (ac_sorted x 0 4 1).1
  have h241 : ac (x 2) (x 4) (x 1) = ac (x 1) (x 2) (x 4) := (ac_rot (x 1) (x 2) (x 4)).symm
  have h243 : ac (x 2) (x 4) (x 3) = ac (x 2) (x 3) (x 4) := (ac_sorted x 2 4 3).1
  have h341 : ac (x 3) (x 4) (x 1) = ac (x 1) (x 3) (x 4) := (ac_rot (x 1) (x 3) (x 4)).symm
  have h342 : ac (x 3) (x 4) (x 2) = ac (x 2) (x 3) (x 4) := (ac_rot (x 2) (x 3) (x 4)).symm
  have h120 : ac (x 1) (x 2) (x 0) = ac (x 0) (x 1) (x 2) := (ac_rot (x 0) (x 1) (x 2)).symm
  have h130 : ac (x 1) (x 3) (x 0) = ac (x 0) (x 1) (x 3) := (ac_rot (x 0) (x 1) (x 3)).symm
  have h230 : ac (x 2) (x 3) (x 0) = ac (x 0) (x 2) (x 3) := (ac_rot (x 0) (x 2) (x 3)).symm
  have h140 : ac (x 1) (x 4) (x 0) = ac (x 0) (x 1) (x 4) := (ac_rot (x 0) (x 1) (x 4)).symm
  have h240 : ac (x 2) (x 4) (x 0) = ac (x 0) (x 2) (x 4) := (ac_rot (x 0) (x 2) (x 4)).symm
  have h340 : ac (x 3) (x 4) (x 0) = ac (x 0) (x 3) (x 4) := (ac_rot (x 0) (x 3) (x 4)).symm
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  change th (ac (x 0) (x 1) (x 2)) (ac (x 0) (x 1) (x 3)) (ac (x 0) (x 2) (x 3)) (ac (x 1) (x 2) (x 3)) (ac (x 0) (x 1) (x 4)) (ac (x 0) (x 2) (x 4)) (ac (x 1) (x 2) (x 4)) +
    th (ac (x 0) (x 1) (x 3)) (ac (x 0) (x 1) (x 2)) (ac (x 0) (x 3) (x 2)) (ac (x 1) (x 3) (x 2)) (ac (x 0) (x 1) (x 4)) (ac (x 0) (x 3) (x 4)) (ac (x 1) (x 3) (x 4)) +
    th (ac (x 0) (x 1) (x 4)) (ac (x 0) (x 1) (x 2)) (ac (x 0) (x 4) (x 2)) (ac (x 1) (x 4) (x 2)) (ac (x 0) (x 1) (x 3)) (ac (x 0) (x 4) (x 3)) (ac (x 1) (x 4) (x 3)) +
    th (ac (x 0) (x 2) (x 3)) (ac (x 0) (x 2) (x 1)) (ac (x 0) (x 3) (x 1)) (ac (x 2) (x 3) (x 1)) (ac (x 0) (x 2) (x 4)) (ac (x 0) (x 3) (x 4)) (ac (x 2) (x 3) (x 4)) +
    th (ac (x 0) (x 2) (x 4)) (ac (x 0) (x 2) (x 1)) (ac (x 0) (x 4) (x 1)) (ac (x 2) (x 4) (x 1)) (ac (x 0) (x 2) (x 3)) (ac (x 0) (x 4) (x 3)) (ac (x 2) (x 4) (x 3)) +
    th (ac (x 0) (x 3) (x 4)) (ac (x 0) (x 3) (x 1)) (ac (x 0) (x 4) (x 1)) (ac (x 3) (x 4) (x 1)) (ac (x 0) (x 3) (x 2)) (ac (x 0) (x 4) (x 2)) (ac (x 3) (x 4) (x 2)) +
    th (ac (x 1) (x 2) (x 3)) (ac (x 1) (x 2) (x 0)) (ac (x 1) (x 3) (x 0)) (ac (x 2) (x 3) (x 0)) (ac (x 1) (x 2) (x 4)) (ac (x 1) (x 3) (x 4)) (ac (x 2) (x 3) (x 4)) +
    th (ac (x 1) (x 2) (x 4)) (ac (x 1) (x 2) (x 0)) (ac (x 1) (x 4) (x 0)) (ac (x 2) (x 4) (x 0)) (ac (x 1) (x 2) (x 3)) (ac (x 1) (x 4) (x 3)) (ac (x 2) (x 4) (x 3)) +
    th (ac (x 1) (x 3) (x 4)) (ac (x 1) (x 3) (x 0)) (ac (x 1) (x 4) (x 0)) (ac (x 3) (x 4) (x 0)) (ac (x 1) (x 3) (x 2)) (ac (x 1) (x 4) (x 2)) (ac (x 3) (x 4) (x 2)) +
    th (ac (x 2) (x 3) (x 4)) (ac (x 2) (x 3) (x 0)) (ac (x 2) (x 4) (x 0)) (ac (x 3) (x 4) (x 0)) (ac (x 2) (x 3) (x 1)) (ac (x 2) (x 4) (x 1)) (ac (x 3) (x 4) (x 1))
    ≤ 398370965032775847720000 * (bi (!ac (x 0) (x 1) (x 2)) + bi (!ac (x 0) (x 1) (x 3)) + bi (!ac (x 0) (x 1) (x 4)) + bi (!ac (x 0) (x 2) (x 3)) + bi (!ac (x 0) (x 2) (x 4)) + bi (!ac (x 0) (x 3) (x 4)) + bi (!ac (x 1) (x 2) (x 3)) + bi (!ac (x 1) (x 2) (x 4)) + bi (!ac (x 1) (x 3) (x 4)) + bi (!ac (x 2) (x 3) (x 4))) - 1697060311039625111287200
  simp only [h032, h132, h042, h142, h043, h143, h021, h031, h231, h041, h241, h243, h341, h342, h120, h130, h230, h140, h240, h340]
  linarith [c]

/-- The quantitative bound. -/
lemma main_bound : (213 / 500 : ℝ) ≤ (M3 μ).real {p | Obtuse p.1 p.2.1 p.2.2} := by
  set P := (M3 μ).real {p | Obtuse p.1 p.2.1 p.2.2} with hP
  let F : Fin 10 → Fin 16 → (Fin 5 → Plane) → ℤ := fun i k x =>
      (gs k (ac (x (ta i 0)) (x (ta i 1)) (x (ta i 2))) (ac (x (ta i 0)) (x (ta i 1)) (x (ta i 3)))
          (ac (x (ta i 0)) (x (ta i 2)) (x (ta i 3))) (ac (x (ta i 1)) (x (ta i 2)) (x (ta i 3))) *
        gs k (ac (x (ta i 0)) (x (ta i 1)) (x (ta i 2))) (ac (x (ta i 0)) (x (ta i 1)) (x (ta i 4)))
          (ac (x (ta i 0)) (x (ta i 2)) (x (ta i 4))) (ac (x (ta i 1)) (x (ta i 2)) (x (ta i 4))))
  have hint (h : (Fin 5 → Fin 5 → Fin 5 → Bool) → ℝ) :
      Integrable (fun x : Fin 5 → Plane => h fun i j k => ac (x i) (x j) (x k)) (M5 μ) := by
    have hm : Measurable (fun (x : Fin 5 → Plane) i j k => ac (x i) (x j) (x k)) := by
      refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun k => ?_
      exact measurable_ac' (by fun_prop) (by fun_prop) (by fun_prop)
    obtain ⟨C, hC⟩ := (Set.finite_range fun b : Fin 5 → Fin 5 → Fin 5 → Bool => ‖h b‖).bddAbove
    exact Integrable.of_bound ((measurable_of_countable h).comp hm).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => hC ⟨_, rfl⟩)
  have iF (i k) : Integrable (fun x => (F i k x : ℝ)) (M5 μ) :=
    hint fun b => ((gs k (b (ta i 0) (ta i 1) (ta i 2)) (b (ta i 0) (ta i 1) (ta i 3))
          (b (ta i 0) (ta i 2) (ta i 3)) (b (ta i 1) (ta i 2) (ta i 3)) *
        gs k (b (ta i 0) (ta i 1) (ta i 2)) (b (ta i 0) (ta i 1) (ta i 4))
          (b (ta i 0) (ta i 2) (ta i 4)) (b (ta i 1) (ta i 2) (ta i 4)) : ℤ) : ℝ)
  have iO (i) : Integrable (fun x : Fin 5 → Plane =>
      ((bi (!ac (x (ta i 0)) (x (ta i 1)) (x (ta i 2))) : ℤ) : ℝ)) (M5 μ) :=
    hint fun b => ((bi (!b (ta i 0) (ta i 1) (ta i 2)) : ℤ) : ℝ)
  have h0 : 0 ≤ ∫ x, ∑ i, ∑ k, (ws k : ℝ) * (F i k x : ℝ) ∂(M5 μ) := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (iF i k).const_mul _]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [integral_finsetSum _ fun k _ => (iF i k).const_mul _]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [integral_const_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (square_nonneg μ (ta i) (ta_inj i) (gs k))
  have h1 : ∫ x, ∑ i, ∑ k, (ws k : ℝ) * (F i k x : ℝ) ∂(M5 μ) ≤
      ∫ x : Fin 5 → Plane, ((398370965032775847720000 : ℝ) * ∑ i : Fin 10,
        ((bi (!ac (x (ta i 0)) (x (ta i 1)) (x (ta i 2))) : ℤ) : ℝ) - 1697060311039625111287200) ∂(M5 μ) := by
    refine integral_mono_ae
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (iF i k).const_mul _)
      (((integrable_finsetSum _ fun i _ => iO i).const_mul _).sub (integrable_const _)) ?_
    filter_upwards [pointwise μ hμ] with x hx
    have := (Int.cast_le (R := ℝ)).2 hx
    push_cast at this
    simp only [F]
    push_cast
    exact this
  have h2 : ∫ x : Fin 5 → Plane, ((398370965032775847720000 : ℝ) * ∑ i : Fin 10,
        ((bi (!ac (x (ta i 0)) (x (ta i 1)) (x (ta i 2))) : ℤ) : ℝ) - 1697060311039625111287200) ∂(M5 μ)
      = 398370965032775847720000 * (10 * P) - 1697060311039625111287200 := by
    rw [integral_sub ((integrable_finsetSum _ fun i _ => iO i).const_mul _) (integrable_const _),
      integral_const_mul, integral_finsetSum _ fun i _ => iO i]
    simp only [integral_obtuse μ (ta _) (ta_inj _)]
    simp [hP]
  rw [h2] at h1
  have := h0.trans h1
  linarith

end

/-- The minimal probability `p*` of an obtuse triangle: the infimum, over all Borel probability
measures `μ` on the plane for which three independent `μ`-random points are almost surely not
collinear, of the probability that three independent `μ`-random points form a triangle with an
angle greater than `π / 2`. -/
noncomputable def pStar : ENNReal :=
  ⨅ (μ : Measure Plane) (_ : IsProbabilityMeasure μ)
    (_ : ∀ᵐ p ∂(μ.prod (μ.prod μ)), ¬ Collinear ℝ {p.1, p.2.1, p.2.2}),
    (μ.prod (μ.prod μ)) {p | Obtuse p.1 p.2.1 p.2.2}

/-- Drivas and Retakh, "How doth the random triangle" (arXiv:2508.18414), prove `1/3 ≤ p*` and
write "The sharpness of the bound 1/3 is open", asking whether obtuse triangles can occur with
likelihood `1/3`.  The statement: the bound is not sharp, `1/3 < p*`. -/
def Statement : Prop := 1 / 3 < pStar

/-- The explicit bound `p* ≥ 213/500 = 0.426`. -/
theorem pStar_ge : ENNReal.ofReal (213 / 500) ≤ pStar := by
  refine le_iInf fun μ => le_iInf fun _ => le_iInf fun hμ => ?_
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 (main_bound μ hμ)

theorem solution : Statement := by
  refine lt_of_lt_of_le ?_ pStar_ge
  rw [show (1 / 3 : ENNReal) = ENNReal.ofReal (1 / 3) by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

end Swarm
