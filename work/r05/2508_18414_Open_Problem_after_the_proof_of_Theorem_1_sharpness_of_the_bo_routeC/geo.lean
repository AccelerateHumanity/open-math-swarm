import Mathlib
namespace Swarm
open MeasureTheory
abbrev Plane := EuclideanSpace ℝ (Fin 2)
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
end Swarm
