import Mathlib
namespace Swarm

/-- two rows survive -/
lemma two_rows {a b r x x' y y' z z' : ℝ} (hb : b ≠ 0) (_ha : a ≠ 0) (hab : a ^ 2 ≠ b ^ 2)
    (hx : x' ≠ 0) (hr : r ^ 2 = 1) (hxx : x = r * x')
    (h1 : a * (x * y ^ 3) + b * (x' * y' ^ 3) = 0) (h4 : a * (x * z ^ 3) + b * (x' * z' ^ 3) = 0)
    (h5 : a * (x ^ 3 * y) + b * (x' ^ 3 * y') = 0)
    (h6 : a * (x ^ 3 * z) + b * (x' ^ 3 * z') = 0) : y' = 0 ∧ z' = 0 := by
  have key : ∀ t t' : ℝ, a * (x * t ^ 3) + b * (x' * t' ^ 3) = 0 →
      a * (x ^ 3 * t) + b * (x' ^ 3 * t') = 0 → t' = 0 := by
    intro t t' e1 e2
    subst hxx
    have e2' : a * r * t + b * t' = 0 := by
      have : x' ^ 3 * (a * r * t + b * t') = 0 := by
        linear_combination e2 - a * x' ^ 3 * t * r * hr
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hx)
    have e1' : a * r * t ^ 3 + b * t' ^ 3 = 0 := by
      have : x' * (a * r * t ^ 3 + b * t' ^ 3) = 0 := by linear_combination e1
      exact (mul_eq_zero.1 this).resolve_left hx
    have e3 : a * r * t = - (b * t') := by linarith
    have e4 : (a * r * t) ^ 3 = a ^ 2 * (a * r * t ^ 3) := by
      linear_combination (a ^ 3 * r * t ^ 3) * hr
    have e5 : b * (a ^ 2 - b ^ 2) * t' ^ 3 = 0 := by
      rw [e3] at e4
      linear_combination e4 + a ^ 2 * e1'
    have : t' ^ 3 = 0 :=
      (mul_eq_zero.1 e5).resolve_left (mul_ne_zero hb (sub_ne_zero.2 hab))
    exact pow_eq_zero_iff (by norm_num) |>.1 this
  exact ⟨key _ _ h1 h5, key _ _ h4 h6⟩

set_option maxHeartbeats 2000000 in
/-- The algebraic core: a weighted sum of four fourth powers with distinct weights is not
even in a coordinate. -/
lemma core {x1 x2 x3 y1 y2 y3 z1 z2 z3 : ℝ}
    (hD : x1 * (y2 * z3 - z2 * y3) - x2 * (y1 * z3 - z1 * y3) + x3 * (y1 * z2 - z1 * y2) ≠ 0)
    (h1 : x1 * y1 ^ 3 + 2 * (x2 * y2 ^ 3) + 3 * (x3 * y3 ^ 3)
      + 4 * ((x1 + x2 + x3) * (y1 + y2 + y3) ^ 3) = 0)
    (h2 : x1 * y1 ^ 2 * z1 + 2 * (x2 * y2 ^ 2 * z2) + 3 * (x3 * y3 ^ 2 * z3)
      + 4 * ((x1 + x2 + x3) * (y1 + y2 + y3) ^ 2 * (z1 + z2 + z3)) = 0)
    (h3 : x1 * y1 * z1 ^ 2 + 2 * (x2 * y2 * z2 ^ 2) + 3 * (x3 * y3 * z3 ^ 2)
      + 4 * ((x1 + x2 + x3) * (y1 + y2 + y3) * (z1 + z2 + z3) ^ 2) = 0)
    (h4 : x1 * z1 ^ 3 + 2 * (x2 * z2 ^ 3) + 3 * (x3 * z3 ^ 3)
      + 4 * ((x1 + x2 + x3) * (z1 + z2 + z3) ^ 3) = 0)
    (h5 : x1 ^ 3 * y1 + 2 * (x2 ^ 3 * y2) + 3 * (x3 ^ 3 * y3)
      + 4 * ((x1 + x2 + x3) ^ 3 * (y1 + y2 + y3)) = 0)
    (h6 : x1 ^ 3 * z1 + 2 * (x2 ^ 3 * z2) + 3 * (x3 ^ 3 * z3)
      + 4 * ((x1 + x2 + x3) ^ 3 * (z1 + z2 + z3)) = 0) : False := by
  obtain ⟨p, hp⟩ : ∃ p, p = y1 * z2 - z1 * y2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = y1 * z3 - z1 * y3 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = y2 * z3 - z2 * y3 := ⟨_, rfl⟩
  have hD' : x1 * r - x2 * q + x3 * p ≠ 0 := by rw [hp, hq, hr]; exact hD
  -- contraction of the cubic tensor with three vectors
  have T : ∀ a b c d e f : ℝ,
      x1 * ((y1 * b - z1 * a) * (y1 * d - z1 * c) * (y1 * f - z1 * e))
      + 2 * (x2 * ((y2 * b - z2 * a) * (y2 * d - z2 * c) * (y2 * f - z2 * e)))
      + 3 * (x3 * ((y3 * b - z3 * a) * (y3 * d - z3 * c) * (y3 * f - z3 * e)))
      + 4 * ((x1 + x2 + x3) * (((y1 + y2 + y3) * b - (z1 + z2 + z3) * a)
        * ((y1 + y2 + y3) * d - (z1 + z2 + z3) * c)
        * ((y1 + y2 + y3) * f - (z1 + z2 + z3) * e))) = 0 := by
    intro a b c d e f
    linear_combination (b * d * f) * h1 - (a * d * f + b * c * f + b * d * e) * h2
      + (a * c * f + a * d * e + b * c * e) * h3 - (a * c * e) * h4
  have P1 : x1 * (p * q * (p + q)) = 0 := by
    rw [hp, hq]; linear_combination T y2 z2 y3 z3 (y1 + y2 + y3) (z1 + z2 + z3)
  have P2 : x2 * (p * r * (r - p)) = 0 := by
    rw [hp, hr]
    linear_combination (-1 / 2) * T y1 z1 y3 z3 (y1 + y2 + y3) (z1 + z2 + z3)
  have P3 : x3 * (q * r * (q + r)) = 0 := by
    rw [hq, hr]
    linear_combination (-1 / 3) * T y1 z1 y2 z2 (y1 + y2 + y3) (z1 + z2 + z3)
  have P4 : (x1 + x2 + x3) * ((p + q) * (r - p) * (q + r)) = 0 := by
    rw [hp, hq, hr]
    linear_combination (1 / 4) * T y1 z1 y2 z2 y3 z3
  have Iy : p * y3 - q * y2 + r * y1 = 0 := by rw [hp, hq, hr]; ring
  have Iz : p * z3 - q * z2 + r * z1 = 0 := by rw [hp, hq, hr]; ring
  -- two overlapping parallel pairs
  have V1 : ¬ (p = 0 ∧ q = 0) := by
    rintro ⟨p0, q0⟩
    have r0 : r ≠ 0 := by rintro rfl; exact hD' (by rw [p0, q0]; ring)
    have y0 : y1 = 0 := by
      rw [p0, q0] at Iy; exact (mul_eq_zero.1 (by linarith : r * y1 = 0)).resolve_left r0
    have z0 : z1 = 0 := by
      rw [p0, q0] at Iz; exact (mul_eq_zero.1 (by linarith : r * z1 = 0)).resolve_left r0
    subst y0 z0
    have a2 : x2 * r ^ 3 = 0 := by
      rw [hr]; linear_combination (1 / 2) * T y3 z3 (y2 + y3) (z2 + z3) y3 z3
    have a3 : x3 * r ^ 3 = 0 := by
      rw [hr]; linear_combination (-1 / 3) * T y2 z2 (y2 + y3) (z2 + z3) y2 z2
    have a4 : (x1 + x2 + x3) * r ^ 3 = 0 := by
      rw [hr]; linear_combination (1 / 4) * T y2 z2 y3 z3 y2 z2
    have r3 := pow_ne_zero 3 r0
    have b2 := (mul_eq_zero.1 a2).resolve_right r3
    have b3 := (mul_eq_zero.1 a3).resolve_right r3
    have b4 := (mul_eq_zero.1 a4).resolve_right r3
    have b1 : x1 = 0 := by linarith
    exact hD' (by rw [b1, b2, b3]; ring)
  have V2 : ¬ (p = 0 ∧ r = 0) := by
    rintro ⟨p0, q0⟩
    have r0 : q ≠ 0 := by rintro rfl; exact hD' (by rw [p0, q0]; ring)
    have y0 : y2 = 0 := by
      rw [p0, q0] at Iy; exact (mul_eq_zero.1 (by linarith : q * y2 = 0)).resolve_left r0
    have z0 : z2 = 0 := by
      rw [p0, q0] at Iz; exact (mul_eq_zero.1 (by linarith : q * z2 = 0)).resolve_left r0
    subst y0 z0
    have a2 : x1 * q ^ 3 = 0 := by
      rw [hq]; linear_combination T y3 z3 (y1 + y3) (z1 + z3) y3 z3
    have a3 : x3 * q ^ 3 = 0 := by
      rw [hq]; linear_combination (-1 / 3) * T y1 z1 (y1 + y3) (z1 + z3) y1 z1
    have a4 : (x1 + x2 + x3) * q ^ 3 = 0 := by
      rw [hq]; linear_combination (1 / 4) * T y1 z1 y3 z3 y1 z1
    have r3 := pow_ne_zero 3 r0
    have b2 := (mul_eq_zero.1 a2).resolve_right r3
    have b3 := (mul_eq_zero.1 a3).resolve_right r3
    have b4 := (mul_eq_zero.1 a4).resolve_right r3
    have b1 : x2 = 0 := by linarith
    exact hD' (by rw [b1, b2, b3]; ring)
  have V3 : ¬ (q = 0 ∧ r = 0) := by
    rintro ⟨p0, q0⟩
    have r0 : p ≠ 0 := by rintro rfl; exact hD' (by rw [p0, q0]; ring)
    have y0 : y3 = 0 := by
      rw [p0, q0] at Iy; exact (mul_eq_zero.1 (by linarith : p * y3 = 0)).resolve_left r0
    have z0 : z3 = 0 := by
      rw [p0, q0] at Iz; exact (mul_eq_zero.1 (by linarith : p * z3 = 0)).resolve_left r0
    subst y0 z0
    have a2 : x1 * p ^ 3 = 0 := by
      rw [hp]; linear_combination T y2 z2 (y1 + y2) (z1 + z2) y2 z2
    have a3 : x2 * p ^ 3 = 0 := by
      rw [hp]; linear_combination (-1 / 2) * T y1 z1 (y1 + y2) (z1 + z2) y1 z1
    have a4 : (x1 + x2 + x3) * p ^ 3 = 0 := by
      rw [hp]; linear_combination (1 / 4) * T y1 z1 y2 z2 y1 z1
    have r3 := pow_ne_zero 3 r0
    have b2 := (mul_eq_zero.1 a2).resolve_right r3
    have b3 := (mul_eq_zero.1 a3).resolve_right r3
    have b4 := (mul_eq_zero.1 a4).resolve_right r3
    have b1 : x3 = 0 := by linarith
    exact hD' (by rw [b1, b2, b3]; ring)
  have V4 : ¬ (p + q = 0 ∧ r - p = 0) := by
    rintro ⟨p0, q0⟩
    have hq' : q = -p := by linarith
    have hr' : r = p := by linarith
    have r0 : p ≠ 0 := by
      intro h; exact hD' (by rw [hq', hr', h]; ring)
    have y0 : y3 = -y1 - y2 := by
      rw [hq', hr'] at Iy
      have := (mul_eq_zero.1 (by linarith : p * (y1 + y2 + y3) = 0)).resolve_left r0
      linarith
    have z0 : z3 = -z1 - z2 := by
      rw [hq', hr'] at Iz
      have := (mul_eq_zero.1 (by linarith : p * (z1 + z2 + z3) = 0)).resolve_left r0
      linarith
    subst y0 z0
    have a1 : x1 * p ^ 3 = 0 := by
      rw [hp]; linear_combination T y2 z2 (y1 + y2) (z1 + z2) y2 z2
    have a2 : x2 * p ^ 3 = 0 := by
      rw [hp]; linear_combination (-1 / 2) * T y1 z1 (y1 + y2) (z1 + z2) y1 z1
    have a3 : x3 * p ^ 3 = 0 := by
      rw [hp]; linear_combination (-1 / 3) * T y1 z1 y2 z2 y1 z1
    have r3 := pow_ne_zero 3 r0
    have b1 := (mul_eq_zero.1 a1).resolve_right r3
    have b2 := (mul_eq_zero.1 a2).resolve_right r3
    have b3 := (mul_eq_zero.1 a3).resolve_right r3
    exact hD' (by rw [b1, b2, b3]; ring)
  -- two surviving rows
  have N12 : ¬ (x3 = 0 ∧ x1 + x2 + x3 = 0) := by
    rintro ⟨e3, e4⟩
    have e1 : x1 = -1 * x2 := by linarith
    have hx : x2 ≠ 0 := by rintro rfl; exact hD' (by rw [e1, e3]; ring)
    rw [e4] at h1 h4 h5 h6; rw [e3] at h1 h4 h5 h6
    obtain ⟨u, v⟩ := two_rows (a := 1) (b := 2) (r := -1) (x := x1) (x' := x2)
      (y := y1) (y' := y2) (z := z1) (z' := z2) (by norm_num) (by norm_num) (by norm_num) hx
      (by norm_num) e1 (by linear_combination h1) (by linear_combination h4) (by linear_combination h5) (by linear_combination h6)
    refine V2 ⟨?_, ?_⟩ <;> simp only [hp, hr, u, v] <;> ring
  have N13 : ¬ (x2 = 0 ∧ x1 + x2 + x3 = 0) := by
    rintro ⟨e3, e4⟩
    have e1 : x1 = -1 * x3 := by linarith
    have hx : x3 ≠ 0 := by rintro rfl; exact hD' (by rw [e1, e3]; ring)
    rw [e4] at h1 h4 h5 h6; rw [e3] at h1 h4 h5 h6
    obtain ⟨u, v⟩ := two_rows (a := 1) (b := 3) (r := -1) (x := x1) (x' := x3)
      (y := y1) (y' := y3) (z := z1) (z' := z3) (by norm_num) (by norm_num) (by norm_num) hx
      (by norm_num) e1 (by linear_combination h1) (by linear_combination h4) (by linear_combination h5) (by linear_combination h6)
    refine V3 ⟨?_, ?_⟩ <;> simp only [hq, hr, u, v] <;> ring
  have N23 : ¬ (x1 = 0 ∧ x1 + x2 + x3 = 0) := by
    rintro ⟨e3, e4⟩
    have e1 : x2 = -1 * x3 := by linarith
    have hx : x3 ≠ 0 := by rintro rfl; exact hD' (by rw [e1, e3]; ring)
    rw [e4] at h1 h4 h5 h6; rw [e3] at h1 h4 h5 h6
    obtain ⟨u, v⟩ := two_rows (a := 2) (b := 3) (r := -1) (x := x2) (x' := x3)
      (y := y2) (y' := y3) (z := z2) (z' := z3) (by norm_num) (by norm_num) (by norm_num) hx
      (by norm_num) e1 (by linear_combination h1) (by linear_combination h4) (by linear_combination h5) (by linear_combination h6)
    refine V3 ⟨?_, ?_⟩ <;> simp only [hq, hr, u, v] <;> ring
  have N14 : ¬ (x2 = 0 ∧ x3 = 0) := by
    rintro ⟨e2, e3⟩
    have hx : x1 ≠ 0 := by rintro rfl; exact hD' (by rw [e2, e3]; ring)
    subst e2 e3
    obtain ⟨u, v⟩ := two_rows (a := 4) (b := 1) (r := 1) (x := x1 + 0 + 0) (x' := x1)
      (y := y1 + y2 + y3) (z := z1 + z2 + z3) (y' := y1) (z' := z1)
      (by norm_num) (by norm_num) (by norm_num) hx
      (by norm_num) (by ring) (by linear_combination h1) (by linear_combination h4) (by linear_combination h5)
      (by linear_combination h6)
    refine V1 ⟨?_, ?_⟩ <;> simp only [hp, hq, u, v] <;> ring
  have N24 : ¬ (x1 = 0 ∧ x3 = 0) := by
    rintro ⟨e2, e3⟩
    have hx : x2 ≠ 0 := by rintro rfl; exact hD' (by rw [e2, e3]; ring)
    subst e2 e3
    obtain ⟨u, v⟩ := two_rows (a := 4) (b := 2) (r := 1) (x := 0 + x2 + 0) (x' := x2)
      (y := y1 + y2 + y3) (z := z1 + z2 + z3) (y' := y2) (z' := z2)
      (by norm_num) (by norm_num) (by norm_num) hx
      (by norm_num) (by ring) (by linear_combination h1) (by linear_combination h4) (by linear_combination h5)
      (by linear_combination h6)
    refine V2 ⟨?_, ?_⟩ <;> simp only [hp, hr, u, v] <;> ring
  have N34 : ¬ (x1 = 0 ∧ x2 = 0) := by
    rintro ⟨e2, e3⟩
    have hx : x3 ≠ 0 := by rintro rfl; exact hD' (by rw [e2, e3]; ring)
    subst e2 e3
    obtain ⟨u, v⟩ := two_rows (a := 4) (b := 3) (r := 1) (x := 0 + 0 + x3) (x' := x3)
      (y := y1 + y2 + y3) (z := z1 + z2 + z3) (y' := y3) (z' := z3)
      (by norm_num) (by norm_num) (by norm_num) hx
      (by norm_num) (by ring) (by linear_combination h1) (by linear_combination h4) (by linear_combination h5)
      (by linear_combination h6)
    refine V3 ⟨?_, ?_⟩ <;> simp only [hq, hr, u, v] <;> ring
  -- two disjoint parallel pairs
  have M12 : ¬ (p = 0 ∧ q + r = 0) := by
    rintro ⟨e, e'⟩
    have hr' : r = -q := by linarith
    have q0 : q ≠ 0 := by intro h; exact V1 ⟨e, h⟩
    have y0 : y2 = -y1 := by
      rw [e, hr'] at Iy
      have := (mul_eq_zero.1 (by linarith : q * (y1 + y2) = 0)).resolve_left q0
      linarith
    have z0 : z2 = -z1 := by
      rw [e, hr'] at Iz
      have := (mul_eq_zero.1 (by linarith : q * (z1 + z2) = 0)).resolve_left q0
      linarith
    subst y0 z0
    have a1 : (x1 - 2 * x2) * q ^ 3 = 0 := by
      rw [hq]; linear_combination T y3 z3 y3 z3 y3 z3
    have a2 : (x1 ^ 3 - 2 * x2 ^ 3) * q = 0 := by
      rw [hq]; linear_combination z3 * h5 - y3 * h6
    have b1 := (mul_eq_zero.1 a1).resolve_right (pow_ne_zero 3 q0)
    have b2 := (mul_eq_zero.1 a2).resolve_right q0
    have c1 : x1 = 2 * x2 := by linarith
    rw [c1] at b2
    have c2 : x2 = 0 := pow_eq_zero_iff (n := 3) (by norm_num) |>.1 (by linarith)
    exact N34 ⟨by rw [c1, c2]; ring, c2⟩
  have M13 : ¬ (q = 0 ∧ r - p = 0) := by
    rintro ⟨e, e'⟩
    have hr' : r = p := by linarith
    have q0 : p ≠ 0 := by intro h; exact V1 ⟨h, e⟩
    have y0 : y3 = -y1 := by
      rw [e, hr'] at Iy
      have := (mul_eq_zero.1 (by linarith : p * (y1 + y3) = 0)).resolve_left q0
      linarith
    have z0 : z3 = -z1 := by
      rw [e, hr'] at Iz
      have := (mul_eq_zero.1 (by linarith : p * (z1 + z3) = 0)).resolve_left q0
      linarith
    subst y0 z0
    have a1 : (x1 - 3 * x3) * p ^ 3 = 0 := by
      rw [hp]; linear_combination T y2 z2 y2 z2 y2 z2
    have a2 : (x1 ^ 3 - 3 * x3 ^ 3) * p = 0 := by
      rw [hp]; linear_combination z2 * h5 - y2 * h6
    have b1 := (mul_eq_zero.1 a1).resolve_right (pow_ne_zero 3 q0)
    have b2 := (mul_eq_zero.1 a2).resolve_right q0
    have c1 : x1 = 3 * x3 := by linarith
    rw [c1] at b2
    have c2 : x3 = 0 := pow_eq_zero_iff (n := 3) (by norm_num) |>.1 (by linarith)
    exact N24 ⟨by rw [c1, c2]; ring, c2⟩
  have M23 : ¬ (r = 0 ∧ p + q = 0) := by
    rintro ⟨e, e'⟩
    have hr' : q = -p := by linarith
    have q0 : p ≠ 0 := by intro h; exact V2 ⟨h, e⟩
    have y0 : y3 = -y2 := by
      rw [e, hr'] at Iy
      have := (mul_eq_zero.1 (by linarith : p * (y2 + y3) = 0)).resolve_left q0
      linarith
    have z0 : z3 = -z2 := by
      rw [e, hr'] at Iz
      have := (mul_eq_zero.1 (by linarith : p * (z2 + z3) = 0)).resolve_left q0
      linarith
    subst y0 z0
    have a1 : (2 * x2 - 3 * x3) * p ^ 3 = 0 := by
      rw [hp]; linear_combination (-1) * T y1 z1 y1 z1 y1 z1
    have a2 : (2 * x2 ^ 3 - 3 * x3 ^ 3) * p = 0 := by
      rw [hp]; linear_combination (-z1) * h5 + y1 * h6
    have b1 := (mul_eq_zero.1 a1).resolve_right (pow_ne_zero 3 q0)
    have b2 := (mul_eq_zero.1 a2).resolve_right q0
    have c1 : x2 = 3 / 2 * x3 := by linarith
    rw [c1] at b2
    have c2 : x3 = 0 := pow_eq_zero_iff (n := 3) (by norm_num) |>.1 (by linarith)
    exact N14 ⟨by rw [c1, c2]; ring, c2⟩
  simp only [mul_eq_zero, or_assoc] at P1 P2 P3 P4
  have K1 : p = 0 → r - p = 0 → False := fun a b => V2 ⟨a, by linarith⟩
  have K2 : p = 0 → p + q = 0 → False := fun a b => V1 ⟨a, by linarith⟩
  have K3 : q = 0 → p + q = 0 → False := fun a b => V1 ⟨by linarith, a⟩
  have K4 : q = 0 → q + r = 0 → False := fun a b => V3 ⟨a, by linarith⟩
  have K5 : r = 0 → r - p = 0 → False := fun a b => V2 ⟨by linarith, a⟩
  have K6 : r = 0 → q + r = 0 → False := fun a b => V3 ⟨by linarith, a⟩
  have K7 : p + q = 0 → q + r = 0 → False := fun a b => V4 ⟨a, by linarith⟩
  have K8 : r - p = 0 → q + r = 0 → False := fun a b => V4 ⟨by linarith, a⟩
  by_cases c1 : p = 0
  · have hq0 : q ≠ 0 := fun h => V1 ⟨c1, h⟩
    have hr0 : r ≠ 0 := fun h => V2 ⟨c1, h⟩
    have h34 : q + r ≠ 0 := fun h => M12 ⟨c1, h⟩
    have a3 : x3 = 0 := by simpa [hq0, hr0, h34] using P3
    have a4 : x1 + x2 + x3 = 0 := (P4.resolve_right fun h => h.elim (K2 c1) fun h =>
      h.elim (K1 c1) h34)
    exact N12 ⟨a3, a4⟩
  by_cases c2 : q = 0
  · have hr0 : r ≠ 0 := fun h => V3 ⟨c2, h⟩
    have h24 : r - p ≠ 0 := fun h => M13 ⟨c2, h⟩
    have a3 : x2 = 0 := by simpa [c1, hr0, h24] using P2
    have a4 : x1 + x2 + x3 = 0 := (P4.resolve_right fun h => h.elim (K3 c2) fun h =>
      h.elim h24 (K4 c2))
    exact N13 ⟨a3, a4⟩
  by_cases c3 : r = 0
  · have h14 : p + q ≠ 0 := fun h => M23 ⟨c3, h⟩
    have a3 : x1 = 0 := by simpa [c1, c2, h14] using P1
    have a4 : x1 + x2 + x3 = 0 := (P4.resolve_right fun h => h.elim h14 fun h =>
      h.elim (K5 c3) (K6 c3))
    exact N23 ⟨a3, a4⟩
  by_cases c4 : p + q = 0
  · have h24 : r - p ≠ 0 := fun h => V4 ⟨c4, h⟩
    have h34 : q + r ≠ 0 := K7 c4
    exact N14 ⟨by simpa [c1, c3, h24] using P2, by simpa [c2, c3, h34] using P3⟩
  have a1 : x1 = 0 := by simpa [c1, c2, c4] using P1
  by_cases c5 : r - p = 0
  · have h34 : q + r ≠ 0 := K8 c5
    exact N24 ⟨a1, by simpa [c2, c3, h34] using P3⟩
  exact N34 ⟨a1, by simpa [c1, c3, c5] using P2⟩

end Swarm
