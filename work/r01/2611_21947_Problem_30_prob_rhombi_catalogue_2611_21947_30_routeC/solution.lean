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
      linear_combination e13 + 2 * e14 - x1 * hr - y1 * kb - z1 * kd
    have h2 : p3 + 2 * p4 = 1 := by
      linear_combination e33 + 2 * e34 - x3 * hr - y3 * kb - z3 * kd
    linarith
  · exact core_pos a1 a2 a3 a4 b1 b2 b3 b4 d1 d2 d3 d4 c1 c2 c3 c4 p1 p2 p3 p4 x1 x2 x3 x4 y1 y2 y3 y4 z1 z2 z3 z4
      sa sb sd sc kb kd ha1 ha2 ha3 ha4 hb1 hb2 hb3 hb4 hd1 hd2 hd3 hd4 n1 n2 n3 n4 e11 e12 e13 e14 e21 e22 e23 e24 e31 e32 e33 e34 e41 e42 e43 e44 hr

/-! ### The notions of the paper -/

/-- Euclidean `n`-space. -/
abbrev E (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- `P` is a (nondegenerate) rectangular parallelotope with center at `0`: for some orthonormal
basis `e` and half side lengths `s i > 0` it is the set of `x` with `|⟨e i, x⟩| ≤ s i` for all `i`. -/
def IsCenteredRectParallelotope {n : ℕ} (P : Set (E n)) : Prop :=
  ∃ (e : OrthonormalBasis (Fin n) ℝ (E n)) (s : Fin n → ℝ),
    (∀ i, 0 < s i) ∧ P = {x | ∀ i, |inner ℝ (e i) x| ≤ s i}

/-- The polar `P° = {y | ⟨x, y⟩ ≤ 1 for all x ∈ P}`. -/
def polar {n : ℕ} (P : Set (E n)) : Set (E n) := {y | ∀ x ∈ P, inner ℝ x y ≤ 1}

/-- The class `Rⁿ` of rectangular orthoplexes: translates of polars of rectangular
parallelotopes with center at `0`. -/
def IsRectOrthoplex {n : ℕ} (D : Set (E n)) : Prop :=
  ∃ P : Set (E n), IsCenteredRectParallelotope P ∧ ∃ p : E n, D = (fun y => p + y) '' polar P

/-- The set of all ratios `l > 0` such that `D ⊆ C ⊆ h(D)` for some `D` in the class `𝒟` and some
homothety `h(x) = l x + t` of ratio `l`. (For `l = 1` these are the translations.) -/
def classRatios {n : ℕ} (C : Set (E n)) (𝒟 : Set (E n) → Prop) : Set ℝ :=
  {l | 0 < l ∧ ∃ D : Set (E n), 𝒟 D ∧ ∃ t : E n, D ⊆ C ∧ C ⊆ (fun x => l • x + t) '' D}

/-- `d_BM^class(C, 𝒟) = inf {l : D ⊆ C ⊆ h_l(D)}`, over `D ∈ 𝒟` and homotheties `h_l` of positive
ratio `l`. (The infimum is over a nonempty set for `𝒟 = Rⁿ`: see `classRatios_nonempty`.) -/
noncomputable def dClass {n : ℕ} (C : Set (E n)) (𝒟 : Set (E n) → Prop) : ℝ :=
  sInf (classRatios C 𝒟)

/-- Affirmative answer to Problem 30 of "Banach-Mazur distance and related methods of comparing
convex bodies" (arXiv:2611.21947): for every dimension `n ≥ 1` and every convex body `C` in `Eⁿ`
(compact, convex, with nonempty interior), `d_BM^class(C, Rⁿ) ≤ n`, where `Rⁿ` is the class of
rectangular orthoplexes. -/
def Statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ C : ConvexBody (E n), (interior (C : Set (E n))).Nonempty →
    dClass (C : Set (E n)) IsRectOrthoplex ≤ n

/-! ### Polars of boxes -/

theorem polar_box_vertex {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ (E n)) (s : Fin n → ℝ)
    (hs : ∀ i, 0 < s i) (i : Fin n) (σ : ℝ) (hσ : |σ| ≤ 1) :
    (σ * (s i)⁻¹) • e i ∈ polar {x | ∀ i, |inner ℝ (e i) x| ≤ s i} := by
  intro x hx
  have h := hx i
  rw [inner_smul_right, real_inner_comm]
  have h1 : (s i)⁻¹ * |inner ℝ (e i) x| ≤ 1 := by
    rw [inv_mul_le_iff₀ (hs i)]; simpa using h
  calc σ * (s i)⁻¹ * inner ℝ (e i) x ≤ |σ * (s i)⁻¹ * inner ℝ (e i) x| := le_abs_self _
    _ = |σ| * ((s i)⁻¹ * |inner ℝ (e i) x|) := by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (hs i)), mul_assoc]
    _ ≤ 1 * 1 := mul_le_mul hσ h1 (mul_nonneg (inv_pos.mpr (hs i)).le (abs_nonneg _)) zero_le_one
    _ = 1 := by norm_num

theorem polar_box_sum {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ (E n)) (s : Fin n → ℝ)
    (hs : ∀ i, 0 < s i) (y : E n) (hy : y ∈ polar {x | ∀ i, |inner ℝ (e i) x| ≤ s i}) :
    ∑ i, |s i * inner ℝ (e i) y| ≤ 1 := by
  let σ : Fin n → ℝ := fun i => if 0 ≤ inner ℝ (e i) y then 1 else -1
  have h1 : ∀ i, σ i * inner ℝ (e i) y = |inner ℝ (e i) y| := by
    intro i
    by_cases h : 0 ≤ inner ℝ (e i) y
    · simp only [σ, ite_eq_left h, one_mul, abs_of_nonneg h]
    · simp only [σ, ite_eq_right h, abs_of_neg (not_le.mp h)]; ring
  have h2 : ∀ i, |σ i| = 1 := by
    intro i
    by_cases h : 0 ≤ inner ℝ (e i) y
    · simp only [σ, ite_eq_left h, abs_one]
    · simp only [σ, ite_eq_right h, abs_neg, abs_one]
  have h3 := hy (∑ i, (σ i * s i) • e i) (by
    intro k
    rw [e.orthonormal.inner_right_fintype, abs_mul, h2, one_mul, abs_of_pos (hs k)])
  rw [sum_inner] at h3
  refine le_trans (le_of_eq ?_) h3
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, abs_mul, abs_of_pos (hs i), ← h1]
  ring

/-- The infimum defining `d_BM^class(C, Rⁿ)` is over a nonempty set. -/
theorem classRatios_nonempty {n : ℕ} (C : ConvexBody (E n))
    (hC : (interior (C : Set (E n))).Nonempty) :
    (classRatios (C : Set (E n)) IsRectOrthoplex).Nonempty := by
  obtain ⟨x0, hx0⟩ := hC
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x0 hx0
  obtain ⟨M, hM⟩ := C.isCompact.isBounded.subset_closedBall x0
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let s : ℝ := 2 / δ
  have hs : 0 < s := by positivity
  let P : Set (E n) := {x | ∀ i, |inner ℝ (e i) x| ≤ s}
  let K : ℝ := (n + 1) * s
  have hK : 0 < K := by positivity
  let l : ℝ := (|M| + 1) * K
  have hl : 0 < l := by positivity
  refine ⟨l, hl, (fun y => x0 + y) '' polar P, ⟨P, ⟨e, fun _ => s, fun _ => hs, rfl⟩, x0, rfl⟩,
    x0 - l • x0, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    by_cases h0 : y = 0
    · subst h0; simpa using hδ
    have hn : 0 < ‖y‖ := norm_pos_iff.mpr h0
    have h := hy ((s / ‖y‖) • y) (by
      intro i
      rw [inner_smul_right, abs_mul, abs_of_pos (div_pos hs hn)]
      have : |inner ℝ (e i) y| ≤ ‖y‖ := by
        have := abs_real_inner_le_norm (e i) y
        rwa [e.orthonormal.1 i, one_mul] at this
      calc s / ‖y‖ * |inner ℝ (e i) y| ≤ s / ‖y‖ * ‖y‖ :=
            mul_le_mul_of_nonneg_left this (div_pos hs hn).le
        _ = s := by field_simp)
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq] at h
    have h' : s * ‖y‖ ≤ 1 := by
      calc s * ‖y‖ = s / ‖y‖ * ‖y‖ ^ 2 := by field_simp
        _ ≤ 1 := h
    have h'' : 2 * ‖y‖ ≤ δ := by
      have := mul_le_mul_of_nonneg_left h' hδ.le
      have e1 : δ * (s * ‖y‖) = 2 * ‖y‖ := by simp only [s]; field_simp
      linarith
    linarith
  · intro x hx
    have hx := hM hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    refine ⟨x0 + l⁻¹ • (x - x0), ⟨l⁻¹ • (x - x0), ?_, rfl⟩, ?_⟩
    · intro v hv
      have hv' : ‖v‖ ≤ K := by
        have h1 : v = ∑ i, inner ℝ (e i) v • e i := (e.sum_repr' v).symm
        calc ‖v‖ = ‖∑ i, inner ℝ (e i) v • e i‖ := by rw [← h1]
          _ ≤ ∑ i, ‖inner ℝ (e i) v • e i‖ := norm_sum_le _ _
          _ ≤ ∑ _i : Fin n, s := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [norm_smul, e.orthonormal.1 i, mul_one]
              exact hv i
          _ = n * s := by simp
          _ ≤ K := by simp only [K]; nlinarith
      have hM' : ‖x - x0‖ ≤ |M| + 1 := by linarith [le_abs_self M]
      rw [inner_smul_right, inv_mul_le_iff₀ hl, mul_one]
      calc inner ℝ v (x - x0) ≤ ‖v‖ * ‖x - x0‖ := real_inner_le_norm _ _
        _ ≤ K * (|M| + 1) := mul_le_mul hv' hM' (norm_nonneg _) hK.le
        _ = l := by simp only [l]; ring
    · simp only [smul_add, smul_inv_smul₀ hl.ne']
      abel

/-! ### The flat tetrahedra -/

/-- Linear parts of the barycentric coordinates of the tetrahedron `T_ε` with vertices
`(0,0,0), (0,ε,0), (1,0,ε), (2,0,0)`. -/
noncomputable def gf (ε : ℝ) (j : Fin 4) (q : E 3) : ℝ :=
  ![-(q 1 / ε) - q 2 / ε - (q 0 - q 2 / ε) / 2, q 1 / ε, q 2 / ε, (q 0 - q 2 / ε) / 2] j

/-- `gf` as a linear map. -/
noncomputable def g (ε : ℝ) (j : Fin 4) : E 3 →ₗ[ℝ] ℝ where
  toFun := gf ε j
  map_add' x y := by fin_cases j <;> simp [gf] <;> ring
  map_smul' r x := by fin_cases j <;> simp [gf] <;> ring

/-- Constant terms of the barycentric coordinates. -/
def u : Fin 4 → ℝ := ![1, 0, 0, 0]

/-- The vertices of `T_ε`. -/
noncomputable def V (ε : ℝ) : Fin 4 → E 3 :=
  ![!₂[0, 0, 0], !₂[0, ε, 0], !₂[1, 0, ε], !₂[2, 0, 0]]

theorem g_V {ε : ℝ} (hε : 0 < ε) (j k : Fin 4) :
    g ε k (V ε j) + u k = if j = k then 1 else 0 := by
  have := hε.ne'
  fin_cases j <;> fin_cases k <;> simp [g, gf, V, u, this]

theorem g_sum (ε : ℝ) (q : E 3) : ∑ j, g ε j q = 0 := by
  simp [g, gf, Fin.sum_univ_four]
  ring

/-- `T_ε`. -/
noncomputable def T (ε : ℝ) : ConvexBody (E 3) where
  carrier := convexHull ℝ (Set.range (V ε))
  convex' := convex_convexHull _ _
  isCompact' := Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range (V ε))
  nonempty' := (Set.range_nonempty (V ε)).convexHull (𝕜 := ℝ)

theorem T_coe (ε : ℝ) : (T ε : Set (E 3)) = convexHull ℝ (Set.range (V ε)) := rfl

theorem T_nonneg {ε : ℝ} (hε : 0 < ε) {q : E 3} (hq : q ∈ (T ε : Set (E 3))) (j : Fin 4) :
    0 ≤ g ε j q + u j := by
  have h : convexHull ℝ (Set.range (V ε)) ⊆ {q | 0 ≤ g ε j q + u j} := by
    apply convexHull_min
    · rintro _ ⟨i, rfl⟩
      rw [Set.mem_ofPred_eq, g_V hε]
      split_ifs <;> norm_num
    · intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at *
      have : a * g ε j x + b * g ε j y + u j
          = a * (g ε j x + u j) + b * (g ε j y + u j) := by
        linear_combination (-(u j)) * hab
      rw [this]
      positivity
  exact h hq

theorem T_interior {ε : ℝ} (hε : 0 < ε) : (interior (T ε : Set (E 3))).Nonempty := by
  have hne := hε.ne'
  have hsub : {q : E 3 | ∀ j, 0 < gf ε j q + u j} ⊆ (T ε : Set (E 3)) := by
    intro q hq
    have h1 : q = ∑ j, (gf ε j q + u j) • V ε j := by
      ext i
      fin_cases i <;> simp [Fin.sum_univ_four, gf, u, V] <;> field_simp
    rw [h1, T_coe]
    refine (convex_convexHull ℝ _).sum_mem (fun j _ => (hq j).le) ?_
      (fun j _ => subset_convexHull ℝ _ ⟨j, rfl⟩)
    simp [Fin.sum_univ_four, gf, u]
    ring
  have hopen : IsOpen {q : E 3 | ∀ j, 0 < gf ε j q + u j} := by
    rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun j => ?_
    refine isOpen_lt continuous_const ?_
    fin_cases j <;> simp only [gf] <;> simp <;> fun_prop
  refine ⟨!₂[3/4, ε/4, ε/4], interior_maximal hsub hopen ?_⟩
  intro j
  fin_cases j <;> simp [gf, u] <;> field_simp <;> norm_num

/-! ### The algebraic system -/

/-- The system satisfied by an orthoplex with `D ⊆ T_ε ⊆ h(D)` of ratio `≤ l`. -/
def Good (ε l : ℝ) (a z : Fin 4 → Fin 3 → ℝ) (c : Fin 4 → ℝ) : Prop :=
  (∀ i, ∑ j, a j i = 0) ∧ (∑ j, c j = 1) ∧ (∀ j i, |a j i| ≤ c j) ∧ (∀ j, ∑ i, |z j i| ≤ l) ∧
  (∀ j k, ∑ i, z j i * a k i = (if j = k then 1 else 0) - (1 - ∑ i, z k i * a k i)) ∧
  (∀ i k, i ≠ k → (a 2 i + 2 * a 3 i) * (a 2 k + 2 * a 3 k)
    + ε ^ 2 * (a 1 i * a 1 k + a 2 i * a 2 k) = 0)

theorem extract {ε l : ℝ} (hε : 0 < ε) (hl : l ∈ classRatios (T ε : Set (E 3)) IsRectOrthoplex) :
    ∃ a z c, Good ε l a z c := by
  obtain ⟨hl0, D, ⟨P, ⟨e, s, hs, rfl⟩, q, rfl⟩, t, h1, h2⟩ := hl
  have hne := hε.ne'
  have hV : ∀ j, ∃ y ∈ polar {x | ∀ i, |inner ℝ (e i) x| ≤ s i}, V ε j = l • (q + y) + t := by
    intro j
    obtain ⟨_, ⟨y, hy, rfl⟩, h⟩ := h2 (subset_convexHull ℝ _ ⟨j, rfl⟩ : V ε j ∈ (T ε : Set (E 3)))
    exact ⟨y, hy, h.symm⟩
  choose y hy hVy using hV
  let w : Fin 3 → E 3 := fun i => (s i)⁻¹ • e i
  let a : Fin 4 → Fin 3 → ℝ := fun j i => g ε j (w i)
  let z : Fin 4 → Fin 3 → ℝ := fun j i => l * (s i * inner ℝ (e i) (y j))
  have hyw : ∀ j, l • y j = ∑ i, z j i • w i := by
    intro j
    conv_lhs => rw [← e.sum_repr' (y j)]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [z, w, smul_smul]
    congr 1
    have := (hs i).ne'
    field_simp
  have key : ∀ j k, ∑ i, z j i * a k i
      = (if j = k then 1 else 0) - (l * g ε k q + g ε k t + u k) := by
    intro j k
    rw [← g_V hε j k, hVy j, smul_add, hyw j]
    simp only [map_add, map_smul, map_sum, smul_eq_mul, a]
    ring
  refine ⟨a, z, fun j => g ε j q + u j, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact g_sum ε (w i)
  · rw [Finset.sum_add_distrib, g_sum]; simp [u, Fin.sum_univ_four]
  · intro j i
    have p1 := T_nonneg hε (h1 ⟨_, polar_box_vertex e s hs i 1 (by simp), rfl⟩) j
    have p2 := T_nonneg hε (h1 ⟨_, polar_box_vertex e s hs i (-1) (by simp), rfl⟩) j
    simp only [one_mul, neg_mul, neg_smul, map_add, map_neg] at p1 p2
    rw [abs_le]
    constructor <;> simp only [a, w] <;> linarith
  · intro j
    simp only [z, abs_mul l, abs_of_pos hl0]
    rw [← Finset.mul_sum]
    calc l * _ ≤ l * 1 := mul_le_mul_of_nonneg_left (polar_box_sum e s hs (y j) (hy j)) hl0.le
      _ = l := mul_one l
  · intro j k
    rw [key j k, key k k, ite_eq_left rfl]
    ring
  · intro i k hik
    have h0 : inner ℝ (w i) (w k) = 0 := by
      simp only [w, real_inner_smul_left, real_inner_smul_right, e.orthonormal.2 hik, mul_zero]
    rw [PiLp.inner_apply, Fin.sum_univ_three] at h0
    simp only [RCLike.inner_apply, conj_trivial] at h0
    have c0 : ∀ m, a 2 m + 2 * a 3 m = w m 0 := by
      intro m; simp [a, g, gf]; ring
    have c1 : ∀ m, ε * a 1 m = w m 1 := by
      intro m; simp [a, g, gf]; field_simp
    have c2 : ∀ m, ε * a 2 m = w m 2 := by
      intro m; simp [a, g, gf]; field_simp
    rw [c0, c0]
    rw [← c1, ← c1, ← c2, ← c2] at h0
    linear_combination h0

theorem good_core {a z : Fin 4 → Fin 3 → ℝ} {c : Fin 4 → ℝ} (h : Good 0 3 a z c)
    (i j k : Fin 3) (hs : ∀ f : Fin 3 → ℝ, ∑ m, f m = f i + f j + f k)
    (hj : a 2 j + 2 * a 3 j = 0) (hk : a 2 k + 2 * a 3 k = 0) : False := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  simp only [Fin.sum_univ_four] at h1 h2
  simp only [hs] at h4 h5
  have e := fun m n => h5 m n
  refine core (a 0 i) (a 1 i) (a 2 i) (a 3 i) (a 0 j) (a 1 j) (a 2 j) (a 3 j)
    (a 0 k) (a 1 k) (a 2 k) (a 3 k) (c 0) (c 1) (c 2) (c 3)
    (1 - (z 0 i * a 0 i + z 0 j * a 0 j + z 0 k * a 0 k))
    (1 - (z 1 i * a 1 i + z 1 j * a 1 j + z 1 k * a 1 k))
    (1 - (z 2 i * a 2 i + z 2 j * a 2 j + z 2 k * a 2 k))
    (1 - (z 3 i * a 3 i + z 3 j * a 3 j + z 3 k * a 3 k))
    (z 0 i) (z 1 i) (z 2 i) (z 3 i) (z 0 j) (z 1 j) (z 2 j) (z 3 j)
    (z 0 k) (z 1 k) (z 2 k) (z 3 k)
    (h1 i) (h1 j) (h1 k) h2 hj hk (h3 0 i) (h3 1 i) (h3 2 i) (h3 3 i)
    (h3 0 j) (h3 1 j) (h3 2 j) (h3 3 j) (h3 0 k) (h3 1 k) (h3 2 k) (h3 3 k)
    (h4 0) (h4 1) (h4 2) (h4 3) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ring
  · simpa using e 0 1
  · simpa using e 0 2
  · simpa using e 0 3
  · simpa using e 1 0
  · ring
  · simpa using e 1 2
  · simpa using e 1 3
  · simpa using e 2 0
  · simpa using e 2 1
  · ring
  · simpa using e 2 3
  · simpa using e 3 0
  · simpa using e 3 1
  · simpa using e 3 2
  · ring

theorem not_good {a z : Fin 4 → Fin 3 → ℝ} {c : Fin 4 → ℝ} : ¬ Good 0 3 a z c := by
  intro h
  have h6 := h.2.2.2.2.2
  have q : ∀ i k, i ≠ k → a 2 i + 2 * a 3 i = 0 ∨ a 2 k + 2 * a 3 k = 0 := by
    intro i k hik
    have := h6 i k hik
    exact mul_eq_zero.mp (by linarith)
  by_cases h0 : a 2 0 + 2 * a 3 0 = 0
  · rcases q 1 2 (by decide) with h1 | h1
    · exact good_core h 2 0 1 (fun f => by rw [Fin.sum_univ_three]; ring) h0 h1
    · exact good_core h 1 0 2 (fun f => by rw [Fin.sum_univ_three]; ring) h0 h1
  · exact good_core h 0 1 2 (fun f => by rw [Fin.sum_univ_three])
      ((q 0 1 (by decide)).resolve_left h0) ((q 0 2 (by decide)).resolve_left h0)

/-- The parameter space: `(ε, a, z, c)`. -/
abbrev Par : Type := ℝ × (Fin 4 → Fin 3 → ℝ) × (Fin 4 → Fin 3 → ℝ) × (Fin 4 → ℝ)

theorem good_closed : IsClosed {x : Par | Good x.1 (3 + x.1) x.2.1 x.2.2.1 x.2.2.2} := by
  simp only [Good, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
    (IsClosed.inter ?_ ?_))))
  · exact isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop)
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) (by fun_prop)

/-- By compactness some `T_ε`, `0 < ε ≤ 1`, has all ratios at least `3 + ε`. -/
theorem exists_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ l ∈ classRatios (T ε : Set (E 3)) IsRectOrthoplex,
    3 + ε ≤ l := by
  by_contra hcon
  push Not at hcon
  let B : Set Par := Set.Icc (0, fun _ _ => -1, fun _ _ => -4, fun _ => 0)
    (1, fun _ _ => 1, fun _ _ => 4, fun _ => 1)
  let S : Set Par := B ∩ {x : Par | Good x.1 (3 + x.1) x.2.1 x.2.2.1 x.2.2.2}
  have hS : IsCompact S := isCompact_Icc.inter_right good_closed
  have hS' : IsClosed (Prod.fst '' S) := (hS.image continuous_fst).isClosed
  have hmem : ∀ n : ℕ, (1 / ((n : ℝ) + 1)) ∈ Prod.fst '' S := by
    intro n
    have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hε1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    obtain ⟨l, hl, hlt⟩ := hcon _ hε
    generalize 1 / ((n : ℝ) + 1) = ε at *
    obtain ⟨a, z, c, h1, h2, h3, h4, h5, h6⟩ := extract hε hl
    have h4' : ∀ j, ∑ i, |z j i| ≤ 3 + ε := fun j => (h4 j).trans hlt.le
    have c0 : ∀ j, 0 ≤ c j := fun j => (abs_nonneg _).trans (h3 j 0)
    have c1 : ∀ j, c j ≤ 1 := fun j => by
      rw [← h2]; exact Finset.single_le_sum (fun i _ => c0 i) (Finset.mem_univ j)
    have hz : ∀ j i, |z j i| ≤ 4 := fun j i => by
      have := Finset.single_le_sum (f := fun i => |z j i|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i)
      have := h4' j
      linarith
    refine ⟨(ε, a, z, c), ⟨⟨⟨hε.le, ?_, ?_, ?_⟩, ⟨hε1, ?_, ?_, ?_⟩⟩, h1, h2, h3, h4', h5, h6⟩, rfl⟩
    · exact fun j i => (abs_le.mp ((h3 j i).trans (c1 j))).1
    · exact fun j i => (abs_le.mp (hz j i)).1
    · exact fun j => c0 j
    · exact fun j i => (abs_le.mp ((h3 j i).trans (c1 j))).2
    · exact fun j i => (abs_le.mp (hz j i)).2
    · exact fun j => c1 j
  have h0 : (0 : ℝ) ∈ Prod.fst '' S :=
    hS'.mem_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat (Filter.Eventually.of_forall hmem)
  obtain ⟨⟨x, a, z, c⟩, ⟨-, h⟩, hx⟩ := h0
  simp only at hx
  subst hx
  simp only [Set.mem_ofPred_eq, add_zero] at h
  exact not_good h

/-- The answer to Problem 30 is negative: the bound fails for a tetrahedron in `E³`. -/
theorem solution : ¬ Statement := by
  intro hS
  obtain ⟨ε, hε, h⟩ := exists_eps
  have h1 := hS 3 (by norm_num) (T ε) (T_interior hε)
  have h2 : 3 + ε ≤ dClass (T ε : Set (E 3)) IsRectOrthoplex :=
    le_csInf (classRatios_nonempty _ (T_interior hε)) h
  norm_num at h1
  linarith

end Swarm
