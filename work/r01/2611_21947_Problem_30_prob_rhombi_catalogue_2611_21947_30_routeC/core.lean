import Mathlib
namespace Swarm

theorem mul_le_abs {z a c : ℝ} (h1 : a ≤ c) (h2 : -c ≤ a) : z * a ≤ |z| * c := by
  have h := abs_le.mpr ⟨h2, h1⟩
  calc z * a ≤ |z * a| := le_abs_self _
    _ = |z| * |a| := abs_mul _ _
    _ ≤ |z| * c := mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- equality in one row -/
theorem row_eq {z1 z2 z3 a1 a2 a3 c q : ℝ}
    (h1 : |a1| ≤ c) (h2 : |a2| ≤ c) (h3 : |a3| ≤ c)
    (hz : |z1| + |z2| + |z3| ≤ 3) (he : z1 * a1 + z2 * a2 + z3 * a3 = q) (hq : 3 * c ≤ q) (hc : 0 < c) :
    z1 * a1 = |z1| * c ∧ z2 * a2 = |z2| * c ∧ z3 * a3 = |z3| * c ∧ |z1| + |z2| + |z3| = 3 := by
  rw [abs_le] at h1 h2 h3
  have e1 := mul_le_abs (z := z1) h1.2 h1.1
  have e2 := mul_le_abs (z := z2) h2.2 h2.1
  have e3 := mul_le_abs (z := z3) h3.2 h3.1
  have e4 : (|z1| + |z2| + |z3|) * c ≤ 3 * c := mul_le_mul_of_nonneg_right hz hc.le
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have : 3 * c ≤ (|z1| + |z2| + |z3|) * c := by linarith
  have := le_of_mul_le_mul_right this hc
  linarith

theorem sgn_pos {z a c : ℝ} (h : z * a = |z| * c) (hz : 0 < z) : a = c := by
  rw [abs_of_pos hz] at h
  exact mul_left_cancel₀ hz.ne' h

theorem sgn_neg {z a c : ℝ} (h : z * a = |z| * c) (hz : z < 0) : a = -c := by
  rw [abs_of_neg hz] at h
  exact mul_left_cancel₀ hz.ne (by linarith)

theorem sgn_abs {z a c : ℝ} (h : z * a = |z| * c) (hz : z ≠ 0) : a = c ∨ a = -c := by
  rcases lt_or_gt_of_ne hz with h' | h'
  · exact Or.inr (sgn_neg h h')
  · exact Or.inl (sgn_pos h h')

/-- the last step: a vertex among the two tied ones forces a gap between `c₁` and `c₂`. -/
theorem tie_step {u v z s t c1 c2 : ℝ} 
    (hz : z * u = |z| * c1) (hz0 : z ≠ 0) (hs : u + v = t) (hv : |v| ≤ c2)
    (ht : z * t = - (|z| * s)) : c1 + s ≤ c2 := by
  rw [abs_le] at hv
  rcases lt_or_gt_of_ne hz0 with h | h
  · have h1 := sgn_neg hz h
    rw [abs_of_neg h] at ht
    have : t = s := mul_left_cancel₀ hz0 (by linarith)
    linarith [hv.2]
  · have h1 := sgn_pos hz h
    rw [abs_of_pos h] at ht
    have : t = -s := mul_left_cancel₀ hz0 (by linarith)
    linarith [hv.1]

/-- a tied vertex: the third-facet equation -/
theorem tie_vertex {u v u' v' z z' t t' c1 c2 : ℝ}
    (hz : z * u = |z| * c1) (hz' : z' * u' = |z'| * c1)
    (hs : u + v = t) (hs' : u' + v' = t') (hv : |v| ≤ c2) (hv' : |v'| ≤ c2)
    (ht : |t| ≤ 1/6) (ht' : |t'| ≤ 1/6) (hn : |z| + |z'| = 3/2)
    (he : z * t + z' * t' = -(1/4)) : c1 + 1/6 ≤ c2 := by
  have e1 := mul_le_abs (z := -z) (abs_le.mp ht).2 (abs_le.mp ht).1
  have e2 := mul_le_abs (z := -z') (abs_le.mp ht').2 (abs_le.mp ht').1
  rw [abs_neg] at e1 e2
  by_cases h : z = 0
  · have h' : z' ≠ 0 := by
      rintro rfl
      subst h
      norm_num at hn
    exact tie_step hz' h' hs' hv' (by linarith)
  · exact tie_step hz h hs hv (by linarith)

set_option maxHeartbeats 2000000 in
/-- Core: no extremal configuration. Axis `a` is arbitrary, axes `b`, `d` lie in the plane
direction `x = 0`, where the vertices have `x = 0,0,1,2`. -/
theorem core_pos (a1 a2 a3 a4 b1 b2 b3 b4 d1 d2 d3 d4 c1 c2 c3 c4 p1 p2 p3 p4 : ℝ)
    (x1 x2 x3 x4 y1 y2 y3 y4 z1 z2 z3 z4 : ℝ)
    (sa : a1 + a2 + a3 + a4 = 0) (sb : b1 + b2 + b3 + b4 = 0) (sd : d1 + d2 + d3 + d4 = 0)
    (sc : c1 + c2 + c3 + c4 = 1)
    (kb : b3 + 2 * b4 = 0) (kd : d3 + 2 * d4 = 0)
    (ha1 : |a1| ≤ c1) (ha2 : |a2| ≤ c2) (ha3 : |a3| ≤ c3) (ha4 : |a4| ≤ c4)
    (hb1 : |b1| ≤ c1) (hb2 : |b2| ≤ c2) (hb3 : |b3| ≤ c3) (hb4 : |b4| ≤ c4)
    (hd1 : |d1| ≤ c1) (hd2 : |d2| ≤ c2) (hd3 : |d3| ≤ c3) (hd4 : |d4| ≤ c4)
    (n1 : |x1| + |y1| + |z1| ≤ 3) (n2 : |x2| + |y2| + |z2| ≤ 3)
    (n3 : |x3| + |y3| + |z3| ≤ 3) (n4 : |x4| + |y4| + |z4| ≤ 3)
    (e11 : x1 * a1 + y1 * b1 + z1 * d1 = 1 - p1) (e12 : x1 * a2 + y1 * b2 + z1 * d2 = - p2)
    (e13 : x1 * a3 + y1 * b3 + z1 * d3 = - p3) (e14 : x1 * a4 + y1 * b4 + z1 * d4 = - p4)
    (e21 : x2 * a1 + y2 * b1 + z2 * d1 = - p1) (e22 : x2 * a2 + y2 * b2 + z2 * d2 = 1 - p2)
    (e23 : x2 * a3 + y2 * b3 + z2 * d3 = - p3) (e24 : x2 * a4 + y2 * b4 + z2 * d4 = - p4)
    (e31 : x3 * a1 + y3 * b1 + z3 * d1 = - p1) (e32 : x3 * a2 + y3 * b2 + z3 * d2 = - p2)
    (e33 : x3 * a3 + y3 * b3 + z3 * d3 = 1 - p3) (e34 : x3 * a4 + y3 * b4 + z3 * d4 = - p4)
    (e41 : x4 * a1 + y4 * b1 + z4 * d1 = - p1) (e42 : x4 * a2 + y4 * b2 + z4 * d2 = - p2)
    (e43 : x4 * a3 + y4 * b3 + z4 * d3 = - p3) (e44 : x4 * a4 + y4 * b4 + z4 * d4 = 1 - p4)
    (hr : 0 < a3 + 2 * a4) : False := by
  -- positivity of the c's
  have pos : ∀ {a b d c x y z x' y' z' p : ℝ}, |a| ≤ c → |b| ≤ c → |d| ≤ c →
      x * a + y * b + z * d = 1 - p → x' * a + y' * b + z' * d = - p → 0 < c := by
    intro a b d c x y z x' y' z' p h1 h2 h3 h4 h5
    by_contra hc
    have hc : c ≤ 0 := not_lt.mp hc
    have q1 : a = 0 := abs_nonpos_iff.mp (h1.trans hc)
    have q2 : b = 0 := abs_nonpos_iff.mp (h2.trans hc)
    have q3 : d = 0 := abs_nonpos_iff.mp (h3.trans hc)
    subst q1 q2 q3
    linarith
  have hc1 := pos ha1 hb1 hd1 e11 e21
  have hc2 := pos ha2 hb2 hd2 e22 e12
  have hc3 := pos ha3 hb3 hd3 e33 e13
  have hc4 := pos ha4 hb4 hd4 e44 e14
  have sp : p1 + p2 + p3 + p4 = 1 := by
    linear_combination e11 + e12 + e13 + e14 - x1 * sa - y1 * sb - z1 * sd
  have ub : ∀ {a b d c x y z p : ℝ}, 0 < c → |a| ≤ c → |b| ≤ c → |d| ≤ c →
      |x| + |y| + |z| ≤ 3 → x * a + y * b + z * d = 1 - p → 1 - p ≤ 3 * c := by
    intro a b d c x y z p h0 h1 h2 h3 h4 h5
    rw [abs_le] at h1 h2 h3
    have e1 := mul_le_abs (z := x) h1.2 h1.1
    have e2 := mul_le_abs (z := y) h2.2 h2.1
    have e3 := mul_le_abs (z := z) h3.2 h3.1
    have e4 : (|x| + |y| + |z|) * c ≤ 3 * c := mul_le_mul_of_nonneg_right h4 h0.le
    linarith
  have u1 := ub hc1 ha1 hb1 hd1 n1 e11
  have u2 := ub hc2 ha2 hb2 hd2 n2 e22
  have u3 := ub hc3 ha3 hb3 hd3 n3 e33
  have u4 := ub hc4 ha4 hb4 hd4 n4 e44
  have P1 : p1 = 1 - 3 * c1 := by linarith
  have P2 : p2 = 1 - 3 * c2 := by linarith
  have P3 : p3 = 1 - 3 * c3 := by linarith
  have P4 : p4 = 1 - 3 * c4 := by linarith
  obtain ⟨r1a, r1b, r1d, m1⟩ := row_eq ha1 hb1 hd1 n1 e11 (by linarith) hc1
  obtain ⟨r2a, r2b, r2d, m2⟩ := row_eq ha2 hb2 hd2 n2 e22 (by linarith) hc2
  obtain ⟨r3a, r3b, r3d, m3⟩ := row_eq ha3 hb3 hd3 n3 e33 (by linarith) hc3
  obtain ⟨r4a, r4b, r4d, m4⟩ := row_eq ha4 hb4 hd4 n4 e44 (by linarith) hc4
  -- x-coordinates
  obtain ⟨X, hX⟩ : ∃ X, X = p3 + 2 * p4 := ⟨_, rfl⟩
  have hX' : X = 3 - 3 * (c3 + 2 * c4) := by rw [hX, P3, P4]; ring
  obtain ⟨r, hrr⟩ : ∃ r, r = a3 + 2 * a4 := ⟨_, rfl⟩
  rw [← hrr] at hr
  have k1 : x1 * r = - X := by
    rw [hrr, hX]; linear_combination e13 + 2 * e14 - y1 * kb - z1 * kd
  have k2 : x2 * r = - X := by
    rw [hrr, hX]; linear_combination e23 + 2 * e24 - y2 * kb - z2 * kd
  have k3 : x3 * r = 1 - X := by
    rw [hrr, hX]; linear_combination e33 + 2 * e34 - y3 * kb - z3 * kd
  have k4 : x4 * r = 2 - X := by
    rw [hrr, hX]; linear_combination e43 + 2 * e44 - y4 * kb - z4 * kd
  have sP : ∀ {x t : ℝ}, x * r = t → 0 < t → 0 < x := fun h ht =>
    pos_of_mul_pos_left (h ▸ ht) hr.le
  have sN : ∀ {x t : ℝ}, x * r = t → t < 0 → x < 0 := fun h ht =>
    neg_of_mul_neg_left (h ▸ ht) hr.le
  have b1' := abs_le.mp ha1
  have b2' := abs_le.mp ha2
  have b3' := abs_le.mp ha3
  have b4' := abs_le.mp ha4
  -- touching of vertex 4 by an axis in the plane
  have touch4 : |x4| < 3 → 2 * c4 ≤ c3 := by
    intro h
    have g3 := abs_le.mp hb3
    have g4 := abs_le.mp hd3
    by_cases hy : y4 = 0
    · have hz : z4 ≠ 0 := by
        rintro rfl
        rw [hy] at m4
        simp at m4
        linarith
      rcases sgn_abs r4d hz with h' | h' <;> linarith [g4.1, g4.2]
    · rcases sgn_abs r4b hy with h' | h' <;> linarith [g3.1, g3.2]
  rcases lt_trichotomy X 0 with h0 | h0 | h0
  · have := sgn_pos r1a (sP k1 (by linarith))
    have := sgn_pos r2a (sP k2 (by linarith))
    have := sgn_pos r3a (sP k3 (by linarith))
    have := sgn_pos r4a (sP k4 (by linarith))
    linarith
  · have := sgn_pos r3a (sP k3 (by linarith))
    have := sgn_pos r4a (sP k4 (by linarith))
    linarith
  have A1 := sgn_neg r1a (sN k1 (by linarith))
  have A2 := sgn_neg r2a (sN k2 (by linarith))
  rcases lt_trichotomy X 1 with h1 | h1 | h1
  · have A3 := sgn_pos r3a (sP k3 (by linarith))
    have hx4 := sP k4 (by linarith)
    have A4 := sgn_pos r4a hx4
    have : |x4| < 3 := by
      rw [abs_of_pos hx4]
      by_contra hh
      have := mul_le_mul_of_nonneg_right (not_lt.mp hh) hr.le
      linarith
    have := touch4 this
    linarith
  · have hx4 := sP k4 (by linarith)
    have A4 := sgn_pos r4a hx4
    have hx3 : x3 = 0 := by
      have : x3 * r = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hr.ne'
    have : |x4| < 3 := by
      rw [abs_of_pos hx4]
      by_contra hh
      have := mul_le_mul_of_nonneg_right (not_lt.mp hh) hr.le
      linarith
    have t4 := touch4 this
    have t3 : c3 ≤ 2 * c4 := by
      have g3 := abs_le.mp hb4
      have g4 := abs_le.mp hd4
      by_cases hy : y3 = 0
      · have hz : z3 ≠ 0 := by
          rintro rfl
          rw [hy, hx3] at m3
          simp at m3
        rcases sgn_abs r3d hz with h' | h' <;> linarith [g4.1, g4.2]
      · rcases sgn_abs r3b hy with h' | h' <;> linarith [g3.1, g3.2]
    have C4 : c4 = 1/6 := by linarith
    have C3 : c3 = 1/3 := by linarith
    have A3 : a3 = 1/3 := by linarith
    have R : r = 2/3 := by linarith
    have X1 : x1 = -(3/2) := by rw [R] at k1; linarith
    have X2 : x2 = -(3/2) := by rw [R] at k2; linarith
    have w : |(-(3/2) : ℝ)| = 3/2 := by rw [abs_neg]; exact abs_of_pos (by norm_num)
    rw [X1, w] at m1
    rw [X2, w] at m2
    rw [C4] at hb4 hd4
    rw [X1, A3, show b3 = -2 * b4 by linarith, show d3 = -2 * d4 by linarith] at e13
    rw [X2, A3, show b3 = -2 * b4 by linarith, show d3 = -2 * d4 by linarith] at e23
    have F1 := tie_vertex (t := b4) (t' := d4) (v := b2) (v' := d2) (c2 := c2) r1b r1d
      (by linarith) (by linarith) hb2 hd2 hb4 hd4 (by linarith) (by linarith)
    have F2 := tie_vertex (t := b4) (t' := d4) (v := b1) (v' := d1) (c2 := c1) r2b r2d
      (by linarith) (by linarith) hb1 hd1 hb4 hd4 (by linarith) (by linarith)
    linarith
  have A3 := sgn_neg r3a (sN k3 (by linarith))
  rcases lt_trichotomy X 2 with h2 | h2 | h2
  · have A4 := sgn_pos r4a (sP k4 (by linarith))
    linarith
  · linarith
  · have A4 := sgn_neg r4a (sN k4 (by linarith))
    linarith

/-- Core, without the sign normalisation. -/
theorem core (a1 a2 a3 a4 b1 b2 b3 b4 d1 d2 d3 d4 c1 c2 c3 c4 p1 p2 p3 p4 : ℝ)
    (x1 x2 x3 x4 y1 y2 y3 y4 z1 z2 z3 z4 : ℝ)
    (sa : a1 + a2 + a3 + a4 = 0) (sb : b1 + b2 + b3 + b4 = 0) (sd : d1 + d2 + d3 + d4 = 0)
    (sc : c1 + c2 + c3 + c4 = 1)
    (kb : b3 + 2 * b4 = 0) (kd : d3 + 2 * d4 = 0)
    (ha1 : |a1| ≤ c1) (ha2 : |a2| ≤ c2) (ha3 : |a3| ≤ c3) (ha4 : |a4| ≤ c4)
    (hb1 : |b1| ≤ c1) (hb2 : |b2| ≤ c2) (hb3 : |b3| ≤ c3) (hb4 : |b4| ≤ c4)
    (hd1 : |d1| ≤ c1) (hd2 : |d2| ≤ c2) (hd3 : |d3| ≤ c3) (hd4 : |d4| ≤ c4)
    (n1 : |x1| + |y1| + |z1| ≤ 3) (n2 : |x2| + |y2| + |z2| ≤ 3)
    (n3 : |x3| + |y3| + |z3| ≤ 3) (n4 : |x4| + |y4| + |z4| ≤ 3)
    (e11 : x1 * a1 + y1 * b1 + z1 * d1 = 1 - p1) (e12 : x1 * a2 + y1 * b2 + z1 * d2 = - p2)
    (e13 : x1 * a3 + y1 * b3 + z1 * d3 = - p3) (e14 : x1 * a4 + y1 * b4 + z1 * d4 = - p4)
    (e21 : x2 * a1 + y2 * b1 + z2 * d1 = - p1) (e22 : x2 * a2 + y2 * b2 + z2 * d2 = 1 - p2)
    (e23 : x2 * a3 + y2 * b3 + z2 * d3 = - p3) (e24 : x2 * a4 + y2 * b4 + z2 * d4 = - p4)
    (e31 : x3 * a1 + y3 * b1 + z3 * d1 = - p1) (e32 : x3 * a2 + y3 * b2 + z3 * d2 = - p2)
    (e33 : x3 * a3 + y3 * b3 + z3 * d3 = 1 - p3) (e34 : x3 * a4 + y3 * b4 + z3 * d4 = - p4)
    (e41 : x4 * a1 + y4 * b1 + z4 * d1 = - p1) (e42 : x4 * a2 + y4 * b2 + z4 * d2 = - p2)
    (e43 : x4 * a3 + y4 * b3 + z4 * d3 = - p3) (e44 : x4 * a4 + y4 * b4 + z4 * d4 = 1 - p4) : False := by
  rcases lt_trichotomy (a3 + 2 * a4) 0 with hr | hr | hr
  · exact core_pos (-a1) (-a2) (-a3) (-a4) b1 b2 b3 b4 d1 d2 d3 d4 c1 c2 c3 c4 p1 p2 p3 p4 (-x1) (-x2) (-x3) (-x4) y1 y2 y3 y4 z1 z2 z3 z4
      (by linarith) sb sd sc kb kd (by rw [abs_neg]; exact ha1) (by rw [abs_neg]; exact ha2) (by rw [abs_neg]; exact ha3) (by rw [abs_neg]; exact ha4) hb1 hb2 hb3 hb4 hd1 hd2 hd3 hd4 (by rw [abs_neg]; exact n1) (by rw [abs_neg]; exact n2) (by rw [abs_neg]; exact n3) (by rw [abs_neg]; exact n4) (by linear_combination e11) (by linear_combination e12) (by linear_combination e13) (by linear_combination e14) (by linear_combination e21) (by linear_combination e22) (by linear_combination e23) (by linear_combination e24) (by linear_combination e31) (by linear_combination e32) (by linear_combination e33) (by linear_combination e34) (by linear_combination e41) (by linear_combination e42) (by linear_combination e43) (by linear_combination e44) (by linarith)
  · have h1 : p3 + 2 * p4 = 0 := by
      linear_combination -e13 - 2 * e14 + x1 * hr + y1 * kb + z1 * kd
    have h2 : p3 + 2 * p4 = 1 := by
      linear_combination -e33 - 2 * e34 + x3 * hr + y3 * kb + z3 * kd
    linarith
  · exact core_pos a1 a2 a3 a4 b1 b2 b3 b4 d1 d2 d3 d4 c1 c2 c3 c4 p1 p2 p3 p4 x1 x2 x3 x4 y1 y2 y3 y4 z1 z2 z3 z4
      sa sb sd sc kb kd ha1 ha2 ha3 ha4 hb1 hb2 hb3 hb4 hd1 hd2 hd3 hd4 n1 n2 n3 n4 e11 e12 e13 e14 e21 e22 e23 e24 e31 e32 e33 e34 e41 e42 e43 e44 hr

end Swarm
