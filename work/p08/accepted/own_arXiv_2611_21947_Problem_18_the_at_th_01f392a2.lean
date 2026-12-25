import Mathlib

namespace Swarm

/-- The Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A convex body in `ℝⁿ`: a compact convex set with nonempty interior. -/
structure IsConvexBody {n : ℕ} (K : Set (E n)) : Prop where
  convex : Convex ℝ K
  compact : IsCompact K
  interior_nonempty : (interior K).Nonempty

/-- An `n`-dimensional simplex in `ℝⁿ`: the convex hull of `n + 1` affinely independent points. -/
def IsSimplex {n : ℕ} (T : Set (E n)) : Prop :=
  ∃ v : Fin (n + 1) → E n, AffineIndependent ℝ v ∧ T = convexHull ℝ (Set.range v)

/-- The centroid (barycentre) `cen(K)`: the average of `x` over `K` for Lebesgue measure. -/
noncomputable def cen {n : ℕ} (K : Set (E n)) : E n := ⨍ x in K, x

/-- The centroid Banach-Mazur distance (Definition 6 of arXiv:2611.21947):
`d^cen(C, D) = inf {λ : C ⊆ a(D) ⊆ h(C), cen(C) = cen(a(D)) = cen(h(C))}`, over the invertible
affine maps `a` and the homotheties `h` of positive ratio `λ` (with arbitrary centre `c`). -/
noncomputable def dcen {n : ℕ} (C D : Set (E n)) : ℝ :=
  sInf {l : ℝ | 0 < l ∧ ∃ (a : E n ≃ᵃ[ℝ] E n) (c : E n),
    C ⊆ a '' D ∧ a '' D ⊆ AffineMap.homothety c l '' C ∧
    cen C = cen (a '' D) ∧ cen (a '' D) = cen (AffineMap.homothety c l '' C)}

/-- arXiv:2611.21947, Problem 18, the "at the very least" part, for `n = 3`: "For `n = 3` [...]
determine `max_C d^cen(C, T)` and `max_{C, D} d^cen(C, D)`. At the very least, find instances for
which these quantities are strictly larger than `n`." Here `T` is a simplex. The first clause
gives a convex body `C` in `ℝ³` with `d^cen(C, T) > 3` for every simplex `T`, the second one a
pair of convex bodies `C, D` in `ℝ³` with `d^cen(C, D) > 3`. -/
def Statement : Prop :=
  (∃ C : Set (E 3), IsConvexBody C ∧ ∀ T : Set (E 3), IsSimplex T → (3 : ℝ) < dcen C T) ∧
  (∃ C D : Set (E 3), IsConvexBody C ∧ IsConvexBody D ∧ (3 : ℝ) < dcen C D)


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

/-! ### The gradient equations and compactness -/

/-- the quartic form in the coordinates of a simplex -/
def G (A : Fin 3 → Fin 3 → ℝ) (u v w : ℝ) : ℝ :=
  (u * A 0 0 + v * A 1 0 + w * A 2 0) ^ 4 + 2 * (u * A 0 1 + v * A 1 1 + w * A 2 1) ^ 4
  + 3 * (u * A 0 2 + v * A 1 2 + w * A 2 2) ^ 4
  + 4 * (u * (A 0 0 + A 0 1 + A 0 2) + v * (A 1 0 + A 1 1 + A 1 2)
    + w * (A 2 0 + A 2 1 + A 2 2)) ^ 4

/-- the body lies in the simplex and in its negative -/
def Adm (A : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ u v w : ℝ, (u + v + w) ^ 4 ≤ G A u v w ∧ (u - v - w) ^ 4 ≤ G A u v w ∧
    (-u + v - w) ^ 4 ≤ G A u v w ∧ (-u - v + w) ^ 4 ≤ G A u v w

/-- the sum of the values at the vertices of the simplex -/
def H (A : Fin 3 → Fin 3 → ℝ) : ℝ :=
  G A 1 1 1 + G A 1 (-1) (-1) + G A (-1) 1 (-1) + G A (-1) (-1) 1

lemma quart {p1 q1 p2 q2 p3 q3 p4 q4 m : ℝ}
    (h : ∀ t : ℝ, (3 + t * m) ^ 4 ≤ (p1 + t * q1) ^ 4 + 2 * (p2 + t * q2) ^ 4
      + 3 * (p3 + t * q3) ^ 4 + 4 * (p4 + t * q4) ^ 4)
    (h0 : p1 ^ 4 + 2 * p2 ^ 4 + 3 * p3 ^ 4 + 4 * p4 ^ 4 = 81) :
    p1 ^ 3 * q1 + 2 * (p2 ^ 3 * q2) + 3 * (p3 ^ 3 * q3) + 4 * (p4 ^ 3 * q4) = 27 * m := by
  have hd : ∀ p q : ℝ, HasDerivAt (fun t : ℝ => (p + t * q) ^ 4) (4 * p ^ 3 * q) 0 := by
    intro p q
    have h1 : HasDerivAt (fun t : ℝ => p + t * q) (1 * q) 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const q).const_add p
    have h2 := h1.pow 4
    convert! h2 using 1
    norm_num
  have hf : HasDerivAt (fun t : ℝ => (p1 + t * q1) ^ 4 + 2 * (p2 + t * q2) ^ 4
      + 3 * (p3 + t * q3) ^ 4 + 4 * (p4 + t * q4) ^ 4 - (3 + t * m) ^ 4)
      (4 * p1 ^ 3 * q1 + 2 * (4 * p2 ^ 3 * q2) + 3 * (4 * p3 ^ 3 * q3) + 4 * (4 * p4 ^ 3 * q4)
        - 4 * 3 ^ 3 * m) 0 :=
    ((((hd p1 q1).add ((hd p2 q2).const_mul 2)).add ((hd p3 q3).const_mul 3)).add
      ((hd p4 q4).const_mul 4)).sub (hd 3 m)
  have hm : IsLocalMin (fun t : ℝ => (p1 + t * q1) ^ 4 + 2 * (p2 + t * q2) ^ 4
      + 3 * (p3 + t * q3) ^ 4 + 4 * (p4 + t * q4) ^ 4 - (3 + t * m) ^ 4) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    have := h t
    simp only [zero_mul, add_zero]
    linarith
  have := hm.hasDerivAt_eq_zero hf
  linarith

/-- the odd moments vanish -/
lemma moments (c x y z : Fin 4 → ℝ)
    (h : ∀ s1 s2 s3 : ℝ, (s1, s2, s3) ∈ ({(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)} :
        Set (ℝ × ℝ × ℝ)) → ∀ e1 e2 e3 : ℝ,
      ∑ k, c k * ((s1 * x k + s2 * y k + s3 * z k) ^ 3 * (e1 * x k + e2 * y k + e3 * z k))
        = 27 * (s1 * e1 + s2 * e2 + s3 * e3)) :
    ∑ k, c k * (x k * y k ^ 3) = 0 ∧ ∑ k, c k * (x k * y k ^ 2 * z k) = 0 ∧
    ∑ k, c k * (x k * y k * z k ^ 2) = 0 ∧ ∑ k, c k * (x k * z k ^ 3) = 0 ∧
    ∑ k, c k * (x k ^ 3 * y k) = 0 ∧ ∑ k, c k * (x k ^ 3 * z k) = 0 := by
  have g0 := h 1 1 1 (by simp)
  have g1 := h 1 (-1) (-1) (by simp)
  have g2 := h (-1) 1 (-1) (by simp)
  have g3 := h (-1) (-1) 1 (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e := congrArg₂ (· + ·) (congrArg₂ (· + ·) (g0 (-1 / 32) (3 / 32) (-1 / 32))
      (g1 (1 / 32) (3 / 32) (-1 / 32))) (congrArg₂ (· + ·) (g2 (-1 / 32) (-3 / 32) (-1 / 32))
      (g3 (1 / 32) (-3 / 32) (-1 / 32)))
    simp only [← Finset.sum_add_distrib] at e
    norm_num at e
    rw [← e]; exact Finset.sum_congr rfl fun k _ => by ring
  · have e := congrArg₂ (· + ·) (congrArg₂ (· + ·) (g0 0 (1 / 24) 0)
      (g1 0 (1 / 24) 0)) (congrArg₂ (· + ·) (g2 0 (1 / 24) 0) (g3 0 (1 / 24) 0))
    simp only [← Finset.sum_add_distrib] at e
    norm_num at e
    rw [← e]; exact Finset.sum_congr rfl fun k _ => by ring
  · have e := congrArg₂ (· + ·) (congrArg₂ (· + ·) (g0 0 0 (1 / 24))
      (g1 0 0 (1 / 24))) (congrArg₂ (· + ·) (g2 0 0 (1 / 24)) (g3 0 0 (1 / 24)))
    simp only [← Finset.sum_add_distrib] at e
    norm_num at e
    rw [← e]; exact Finset.sum_congr rfl fun k _ => by ring
  · have e := congrArg₂ (· + ·) (congrArg₂ (· + ·) (g0 (-1 / 32) (-1 / 32) (3 / 32))
      (g1 (1 / 32) (-1 / 32) (3 / 32))) (congrArg₂ (· + ·) (g2 (1 / 32) (-1 / 32) (-3 / 32))
      (g3 (-1 / 32) (-1 / 32) (-3 / 32)))
    simp only [← Finset.sum_add_distrib] at e
    norm_num at e
    rw [← e]; exact Finset.sum_congr rfl fun k _ => by ring
  · have e := congrArg₂ (· + ·) (congrArg₂ (· + ·) (g0 (3 / 32) (-1 / 32) (-1 / 32))
      (g1 (-3 / 32) (-1 / 32) (-1 / 32))) (congrArg₂ (· + ·) (g2 (3 / 32) (1 / 32) (-1 / 32))
      (g3 (-3 / 32) (1 / 32) (-1 / 32)))
    simp only [← Finset.sum_add_distrib] at e
    norm_num at e
    rw [← e]; exact Finset.sum_congr rfl fun k _ => by ring
  · have e := congrArg₂ (· + ·) (congrArg₂ (· + ·) (g0 (3 / 32) (-1 / 32) (-1 / 32))
      (g1 (-3 / 32) (-1 / 32) (-1 / 32))) (congrArg₂ (· + ·) (g2 (-3 / 32) (-1 / 32) (1 / 32))
      (g3 (3 / 32) (-1 / 32) (1 / 32)))
    simp only [← Finset.sum_add_distrib] at e
    norm_num at e
    rw [← e]; exact Finset.sum_congr rfl fun k _ => by ring

lemma strict {A : Fin 3 → Fin 3 → ℝ} (hA : Adm A) : 324 < H A := by
  have a0 := (hA 1 1 1).1
  have a1 := (hA 1 (-1) (-1)).2.1
  have a2 := (hA (-1) 1 (-1)).2.2.1
  have a3 := (hA (-1) (-1) 1).2.2.2
  norm_num at a0 a1 a2 a3
  by_contra hlt
  unfold H at hlt
  have b0 : G A 1 1 1 = 81 := by linarith
  have b1 : G A 1 (-1) (-1) = 81 := by linarith
  have b2 : G A (-1) 1 (-1) = 81 := by linarith
  have b3 : G A (-1) (-1) 1 = 81 := by linarith
  have hD : (Matrix.of A).det ≠ 0 := by
    intro hdet
    obtain ⟨v, hv, hv'⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
    have c : ∀ k, v 0 * A 0 k + v 1 * A 1 k + v 2 * A 2 k = 0 := by
      intro k
      have := congrFun hv' k
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using this
    have g0 : G A (v 0) (v 1) (v 2) = 0 := by
      have c3 : v 0 * (A 0 0 + A 0 1 + A 0 2) + v 1 * (A 1 0 + A 1 1 + A 1 2)
          + v 2 * (A 2 0 + A 2 1 + A 2 2) = 0 := by linear_combination c 0 + c 1 + c 2
      unfold G; rw [c 0, c 1, c 2, c3]; norm_num
    obtain ⟨d0, d1, d2, d3⟩ := hA (v 0) (v 1) (v 2)
    rw [g0] at d0 d1 d2 d3
    have z : ∀ x : ℝ, x ^ 4 ≤ 0 → x = 0 := fun x hx =>
      pow_eq_zero_iff (n := 4) (by norm_num) |>.1 (le_antisymm hx (by positivity))
    have d0 := z _ d0
    have d1 := z _ d1
    have d2 := z _ d2
    have d3 := z _ d3
    apply hv
    ext i
    fin_cases i <;> simp <;> linarith
  -- directional derivatives at the four vertices
  let x : Fin 4 → ℝ := ![A 0 0, A 0 1, A 0 2, A 0 0 + A 0 1 + A 0 2]
  let y : Fin 4 → ℝ := ![A 1 0, A 1 1, A 1 2, A 1 0 + A 1 1 + A 1 2]
  let z : Fin 4 → ℝ := ![A 2 0, A 2 1, A 2 2, A 2 0 + A 2 1 + A 2 2]
  have grad : ∀ s1 s2 s3 : ℝ, G A s1 s2 s3 = 81 →
      (∀ u v w : ℝ, (s1 * u + s2 * v + s3 * w) ^ 4 ≤ G A u v w) → s1 * s1 + s2 * s2 + s3 * s3 = 3 →
      ∀ e1 e2 e3 : ℝ,
      ∑ k, (![1, 2, 3, 4] : Fin 4 → ℝ) k * ((s1 * x k + s2 * y k + s3 * z k) ^ 3
        * (e1 * x k + e2 * y k + e3 * z k)) = 27 * (s1 * e1 + s2 * e2 + s3 * e3) := by
    intro s1 s2 s3 hs hle hss e1 e2 e3
    rw [Fin.sum_univ_four]
    change 1 * ((s1 * x 0 + s2 * y 0 + s3 * z 0) ^ 3 * (e1 * x 0 + e2 * y 0 + e3 * z 0))
      + 2 * ((s1 * x 1 + s2 * y 1 + s3 * z 1) ^ 3 * (e1 * x 1 + e2 * y 1 + e3 * z 1))
      + 3 * ((s1 * x 2 + s2 * y 2 + s3 * z 2) ^ 3 * (e1 * x 2 + e2 * y 2 + e3 * z 2))
      + 4 * ((s1 * x 3 + s2 * y 3 + s3 * z 3) ^ 3 * (e1 * x 3 + e2 * y 3 + e3 * z 3)) = _
    rw [one_mul]
    apply quart
    · intro t
      have := hle (s1 + t * e1) (s2 + t * e2) (s3 + t * e3)
      have e : s1 * (s1 + t * e1) + s2 * (s2 + t * e2) + s3 * (s3 + t * e3)
          = 3 + t * (s1 * e1 + s2 * e2 + s3 * e3) := by linear_combination hss
      rw [e] at this
      have r : ∀ a b c : ℝ, (s1 + t * e1) * a + (s2 + t * e2) * b + (s3 + t * e3) * c
          = (s1 * a + s2 * b + s3 * c) + t * (e1 * a + e2 * b + e3 * c) := by
        intro a b c; ring
      unfold G at this
      rw [r, r, r, r] at this
      exact this
    · exact hs
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := moments _ x y z (by
    intro s1 s2 s3 hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact grad 1 1 1 b0 (fun u v w => by
        have := (hA u v w).1
        rwa [show 1 * u + 1 * v + 1 * w = u + v + w by ring]) (by norm_num)
    · exact grad 1 (-1) (-1) b1 (fun u v w => by
        have := (hA u v w).2.1
        rwa [show 1 * u + -1 * v + -1 * w = u - v - w by ring]) (by norm_num)
    · exact grad (-1) 1 (-1) b2 (fun u v w => by
        have := (hA u v w).2.2.1
        rwa [show -1 * u + 1 * v + -1 * w = -u + v - w by ring]) (by norm_num)
    · exact grad (-1) (-1) 1 b3 (fun u v w => by
        have := (hA u v w).2.2.2
        rwa [show -1 * u + -1 * v + 1 * w = -u - v + w by ring]) (by norm_num))
  rw [Matrix.det_fin_three] at hD
  simp only [Matrix.of_apply] at hD
  rw [Fin.sum_univ_four] at m1 m2 m3 m4 m5 m6
  refine core (x1 := A 0 0) (x2 := A 0 1) (x3 := A 0 2) (y1 := A 1 0) (y2 := A 1 1) (y3 := A 1 2)
    (z1 := A 2 0) (z2 := A 2 1) (z3 := A 2 2) (by intro h; apply hD; linear_combination h)
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact (congrArg (· + _ + _ + _) (one_mul _)).symm.trans m1
  · exact (congrArg (· + _ + _ + _) (one_mul _)).symm.trans m2
  · exact (congrArg (· + _ + _ + _) (one_mul _)).symm.trans m3
  · exact (congrArg (· + _ + _ + _) (one_mul _)).symm.trans m4
  · exact (congrArg (· + _ + _ + _) (one_mul _)).symm.trans m5
  · exact (congrArg (· + _ + _ + _) (one_mul _)).symm.trans m6

lemma G_cont (u v w : ℝ) : Continuous fun A : Fin 3 → Fin 3 → ℝ => G A u v w := by
  unfold G; fun_prop

lemma H_cont : Continuous H := by
  unfold H
  exact (((G_cont _ _ _).add (G_cont _ _ _)).add (G_cont _ _ _)).add (G_cont _ _ _)

lemma G_nonneg (A : Fin 3 → Fin 3 → ℝ) (u v w : ℝ) : 0 ≤ G A u v w := by
  unfold G; positivity

lemma le_six {x : ℝ} (h : x ^ 4 ≤ 1024) : |x| ≤ 6 := by
  by_contra hc
  push Not at hc
  have h2 : (6 : ℝ) ^ 4 < |x| ^ 4 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
  have h3 : |x| ^ 4 = x ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
  rw [h3] at h2
  norm_num at h2
  linarith

set_option maxHeartbeats 2000000 in
/-- compactness gives a uniform gap -/
lemma gap : ∃ d : ℝ, 0 < d ∧ ∀ A, Adm A → 324 + d ≤ H A := by
  let K : Set (Fin 3 → Fin 3 → ℝ) := {A | Adm A ∧ H A ≤ 1024}
  have hclosed : IsClosed K := by
    have h1 : IsClosed {A | Adm A} := by
      unfold Adm
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun w => ?_
      exact (isClosed_le continuous_const (G_cont u v w)).inter
        ((isClosed_le continuous_const (G_cont u v w)).inter
        ((isClosed_le continuous_const (G_cont u v w)).inter
          (isClosed_le continuous_const (G_cont u v w))))
    exact h1.inter (isClosed_le H_cont continuous_const)
  have hbdd : K ⊆ Metric.closedBall 0 6 := by
    rintro A ⟨-, hH⟩
    have n0 := G_nonneg A 1 1 1
    have n1 := G_nonneg A 1 (-1) (-1)
    have n2 := G_nonneg A (-1) 1 (-1)
    have n3 := G_nonneg A (-1) (-1) 1
    have hG : ∀ u v w : ℝ, G A u v w ≤ 1024 → ∀ k,
        |u * A 0 k + v * A 1 k + w * A 2 k| ≤ 6 := by
      intro u v w h k
      apply le_six
      unfold G at h
      have q0 : 0 ≤ (u * A 0 0 + v * A 1 0 + w * A 2 0) ^ 4 := by positivity
      have q1 : 0 ≤ (u * A 0 1 + v * A 1 1 + w * A 2 1) ^ 4 := by positivity
      have q2 : 0 ≤ (u * A 0 2 + v * A 1 2 + w * A 2 2) ^ 4 := by positivity
      have q3 : 0 ≤ (u * (A 0 0 + A 0 1 + A 0 2) + v * (A 1 0 + A 1 1 + A 1 2)
        + w * (A 2 0 + A 2 1 + A 2 2)) ^ 4 := by positivity
      fin_cases k <;> simp <;> linarith
    unfold H at hH
    have e0 := hG 1 1 1 (by linarith)
    have e1 := hG 1 (-1) (-1) (by linarith)
    have e2 := hG (-1) 1 (-1) (by linarith)
    have e3 := hG (-1) (-1) 1 (by linarith)
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro k
    have e0 := abs_le.1 (e0 k)
    have e1 := abs_le.1 (e1 k)
    have e2 := abs_le.1 (e2 k)
    have e3 := abs_le.1 (e3 k)
    rw [Real.norm_eq_abs, abs_le]
    fin_cases i <;> simp <;> constructor <;> linarith
  have hK : IsCompact K := (isCompact_closedBall _ _).of_isClosed_subset hclosed hbdd
  rcases K.eq_empty_or_nonempty with hem | hne
  · refine ⟨700, by norm_num, fun A hA => ?_⟩
    by_contra h
    have : A ∈ K := ⟨hA, by linarith⟩
    rw [hem] at this
    exact this
  · obtain ⟨A0, h0, hmin⟩ := hK.exists_isMinOn hne H_cont.continuousOn
    have hs := strict h0.1
    refine ⟨min (H A0 - 324) 700, lt_min (by linarith) (by norm_num), fun A hA => ?_⟩
    by_cases h : H A ≤ 1024
    · have : H A0 ≤ H A := hmin ⟨hA, h⟩
      have := min_le_left (H A0 - 324) 700
      linarith
    · have := min_le_right (H A0 - 324) 700
      linarith

/-! ### Centroids -/

open MeasureTheory

lemma cen_image {n : ℕ} (a : E n ≃ᵃ[ℝ] E n) {K : Set (E n)} (hK : IsConvexBody K) :
    cen (a '' K) = a (cen K) := by
  set L : E n →L[ℝ] E n := LinearMap.toContinuousLinearMap (a.linear : E n →ₗ[ℝ] E n) with hL
  have ha : ∀ x, a x = L x + a 0 := by
    intro x
    have := a.map_vadd 0 x
    simpa [hL] using this
  have hm : MeasurableSet K := hK.compact.measurableSet
  have hd : ∀ x ∈ K, HasFDerivWithinAt a L K x := by
    intro x _
    have h1 : HasFDerivAt (fun x => L x + a 0) L x := L.hasFDerivAt.add_const _
    have h2 : (a : E n → E n) = fun x => L x + a 0 := funext ha
    rw [h2]
    exact h1.hasFDerivWithinAt
  have hv : volume K ≠ 0 := by
    have := (isOpen_interior.measure_pos volume hK.interior_nonempty)
    exact (this.trans_le (measure_mono interior_subset)).ne'
  have hvt : volume K ≠ ⊤ := hK.compact.measure_lt_top.ne
  have hvr : volume.real K ≠ 0 := by
    simp [Measure.real, ENNReal.toReal_eq_zero_iff, hv, hvt]
  have hdet : |L.det| ≠ 0 := by
    rw [abs_ne_zero]
    have : L.det = LinearMap.det (a.linear : E n →ₗ[ℝ] E n) := rfl
    rw [this]
    exact (LinearEquiv.isUnit_det' a.linear).ne_zero
  have hint : IntegrableOn (fun x : E n => x) K := continuous_id.continuousOn.integrableOn_compact hK.compact
  have i1 := integral_image_eq_integral_abs_det_fderiv_smul volume hm hd a.injective.injOn
    (fun x => x)
  have i2 := integral_image_eq_integral_abs_det_fderiv_smul volume hm hd a.injective.injOn
    (fun _ => (1 : ℝ))
  have i3 : volume.real (a '' K) = |L.det| * volume.real K := by
    simpa [mul_comm] using i2
  have i4 : ∫ x in K, a x = L (∫ x in K, x) + volume.real K • a 0 := by
    have : ∫ x in K, a x = ∫ x in K, (L x + a 0) := by simp only [← ha]
    rw [this, integral_add (L.integrable_comp hint) (integrableOn_const hvt),
      L.integral_comp_comm hint]
    simp
  unfold cen
  rw [setAverage_eq, setAverage_eq, i1, i3, integral_smul, i4, ha ((volume.real K)⁻¹ • _), L.map_smul, smul_add, smul_add,
    smul_smul, smul_smul, smul_smul]
  have k1 : (|L.det| * volume.real K)⁻¹ * |L.det| = (volume.real K)⁻¹ := by field_simp
  have k2 : (volume.real K)⁻¹ * volume.real K = 1 := by field_simp
  rw [k1, k2, one_smul]

lemma exists_equiv {n : ℕ} (b b' : AffineBasis (Fin (n + 1)) ℝ (E n)) :
    ∃ e : E n ≃ᵃ[ℝ] E n, ∀ i, e (b i) = b' i := by
  let L : E n ≃ₗ[ℝ] E n := (b.basisOf 0).equiv (b'.basisOf 0) (Equiv.refl _)
  refine ⟨AffineEquiv.mk' (fun x => L (x - b 0) + b' 0) L (b 0) (by intro p; simp), ?_⟩
  intro i
  change L (b i - b 0) + b' 0 = b' i
  by_cases hi : i = 0
  · subst hi; simp
  · have h1 : L (b.basisOf 0 ⟨i, hi⟩) = b'.basisOf 0 ⟨i, hi⟩ :=
      (b.basisOf 0).equiv_apply _ _ (Equiv.refl _)
    rw [AffineBasis.basisOf_apply, AffineBasis.basisOf_apply] at h1
    simp only [vsub_eq_sub] at h1
    rw [h1]; abel

/-- the affine basis of the vertices of a simplex -/
lemma simplex_basis {n : ℕ} {T : Set (E n)} (hT : IsSimplex T) :
    ∃ b : AffineBasis (Fin (n + 1)) ℝ (E n), T = convexHull ℝ (Set.range b) := by
  obtain ⟨v, hv, rfl⟩ := hT
  refine ⟨⟨v, hv, ?_⟩, rfl⟩
  rw [hv.affineSpan_eq_top_iff_card_eq_finrank_add_one]
  simp

lemma simplex_body {n : ℕ} (b : AffineBasis (Fin (n + 1)) ℝ (E n)) :
    IsConvexBody (convexHull ℝ (Set.range b)) :=
  ⟨convex_convexHull _ _, (Set.finite_range b).isCompact_convexHull (𝕜 := ℝ),
    ⟨_, b.centroid_mem_interior_convexHull⟩⟩

lemma image_simplex {n : ℕ} (a : E n ≃ᵃ[ℝ] E n) (v : Fin (n + 1) → E n) :
    a '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range fun i => a (v i)) := by
  have h := (a : E n →ᵃ[ℝ] E n).image_convexHull (Set.range v)
  rw [← Set.range_comp] at h
  exact h

lemma cen_simplex {n : ℕ} (b : AffineBasis (Fin (n + 1)) ℝ (E n)) :
    cen (convexHull ℝ (Set.range b)) = ∑ i, ((n : ℝ) + 1)⁻¹ • b i := by
  set g := cen (convexHull ℝ (Set.range b)) with hg
  have key : ∀ i j, b.coord i g = b.coord j g := by
    intro i j
    let π : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap i j
    obtain ⟨e, he⟩ := exists_equiv b (b.reindex π)
    have he' : ∀ k, e (b k) = b (π k) := by
      intro k; rw [he, AffineBasis.reindex_apply]; simp [π]
    have himg : e '' convexHull ℝ (Set.range b) = convexHull ℝ (Set.range b) := by
      rw [image_simplex]
      congr 1
      have : (fun i => e (b i)) = b ∘ π := funext he'
      rw [this, π.surjective.range_comp]
    have h1 : e g = g := by
      have := cen_image e (simplex_body b)
      rw [himg] at this
      exact this.symm
    have h2 : g = ∑ k, b.coord k g • b k := (b.linear_combination_coord_eq_self g).symm
    have h3 : e g = Finset.univ.affineCombination ℝ (b ∘ π) (fun k => b.coord k g) := by
      conv_lhs => rw [← b.affineCombination_coord_eq_self g]
      have := Finset.univ.map_affineCombination (⇑b) (fun k => b.coord k g)
        (b.sum_coord_apply_eq_one g) (e : E n →ᵃ[ℝ] E n)
      rw [AffineEquiv.coe_toAffineMap] at this
      rw [this]
      congr 1
      exact congrArg _ (funext he')
    have h4 : b.coord j (e g) = b.coord i g := by
      rw [h3, Finset.map_affineCombination _ _ _ (b.sum_coord_apply_eq_one g),
        Finset.affineCombination_eq_linear_combination _ _ _ (b.sum_coord_apply_eq_one g),
        Finset.sum_eq_single i]
      · simp [π]
      · intro k _ hk
        have : j ≠ π k := by
          intro h
          apply hk
          have : π i = j := Equiv.swap_apply_left i j
          exact (π.injective (this.trans h)).symm
        simp [b.coord_apply_ne this]
      · simp
    rw [← h4, h1]
  have hs := b.sum_coord_apply_eq_one g
  have hc : ∀ i, b.coord i g = ((n : ℝ) + 1)⁻¹ := by
    intro i
    rw [Finset.sum_congr rfl (fun j _ => key j i)] at hs
    simp at hs
    exact eq_inv_of_mul_eq_one_right hs
  conv_lhs => rw [← b.linear_combination_coord_eq_self g]
  simp only [hc]

/-! ### The body -/

/-- the quartic form of the body -/
def F (x : E 3) : ℝ := x 0 ^ 4 + 2 * x 1 ^ 4 + 3 * x 2 ^ 4 + 4 * (x 0 + x 1 + x 2) ^ 4

/-- The body `x₁⁴ + 2x₂⁴ + 3x₃⁴ + 4(x₁+x₂+x₃)⁴ ≤ 1`. -/
def M : Set (E 3) := {x | F x ≤ 1}

lemma F_cont : Continuous F := by unfold F; fun_prop

lemma F_smul (t : ℝ) (x : E 3) : F (t • x) = t ^ 4 * F x := by
  simp only [F, PiLp.smul_apply, smul_eq_mul]; ring

lemma M_neg {x : E 3} (hx : x ∈ M) : -x ∈ M := by
  have := F_smul (-1) x
  simp only [neg_smul, one_smul] at this
  change F (-x) ≤ 1
  rw [this]; norm_num; exact hx

lemma M_body : IsConvexBody M := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    have hc := (Even.convexOn_pow (𝕜 := ℝ) (n := 4) (by decide)).2
    have q : ∀ s t : ℝ, (a * s + b * t) ^ 4 ≤ a * s ^ 4 + b * t ^ 4 := fun s t => by
      have := hc (Set.mem_univ s) (Set.mem_univ t) ha hb hab
      simpa using this
    change F x ≤ 1 at hx
    change F y ≤ 1 at hy
    change F (a • x + b • y) ≤ 1
    have q0 := q (x 0) (y 0)
    have q1 := q (x 1) (y 1)
    have q2 := q (x 2) (y 2)
    have q3 := q (x 0 + x 1 + x 2) (y 0 + y 1 + y 2)
    have hF : F (a • x + b • y) ≤ a * F x + b * F y := by
      simp only [F, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have e : a * x 0 + b * y 0 + (a * x 1 + b * y 1) + (a * x 2 + b * y 2)
        = a * (x 0 + x 1 + x 2) + b * (y 0 + y 1 + y 2) := by ring
      rw [e]; linarith
    calc F (a • x + b • y) ≤ a * F x + b * F y := hF
      _ ≤ a * 1 + b * 1 := by gcongr
      _ = 1 := by linarith
  · refine (isCompact_closedBall (0 : E 3) 2).of_isClosed_subset
      (isClosed_le F_cont continuous_const) ?_
    intro x hx
    change F x ≤ 1 at hx
    have p : ∀ s : ℝ, s ^ 4 ≤ 1 → s ^ 2 ≤ 1 := fun s hs => by nlinarith [sq_nonneg (s ^ 2 - 1)]
    have q0 : 0 ≤ x 0 ^ 4 := by positivity
    have q1 : 0 ≤ x 1 ^ 4 := by positivity
    have q2 : 0 ≤ x 2 ^ 4 := by positivity
    have q3 : 0 ≤ (x 0 + x 1 + x 2) ^ 4 := by positivity
    unfold F at hx
    have r0 := p (x 0) (by linarith)
    have r1 := p (x 1) (by linarith)
    have r2 := p (x 2) (by linarith)
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  · refine ⟨0, mem_interior.2 ⟨{x | F x < 1}, fun x (hx : F x < 1) => show F x ≤ 1 from hx.le,
      isOpen_lt F_cont continuous_const, ?_⟩⟩
    simp [F]

lemma cen_M : cen M = 0 := by
  have h := cen_image (LinearEquiv.neg ℝ : E 3 ≃ₗ[ℝ] E 3).toAffineEquiv M_body
  have h2 : (LinearEquiv.neg ℝ : E 3 ≃ₗ[ℝ] E 3).toAffineEquiv '' M = M := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using M_neg hy
    · intro hx
      exact ⟨-x, M_neg hx, by simp⟩
  rw [h2] at h
  have h3 : cen M = -cen M := by simpa using h
  have h4 : (2 : ℝ) • cen M = 0 := by rw [two_smul]; nth_rewrite 1 [h3]; simp
  exact (smul_eq_zero.1 h4).resolve_left (by norm_num)

lemma cen_homothety {c : E 3} {l : ℝ} (hl : 0 < l) :
    cen (AffineMap.homothety c l '' M) = AffineMap.homothety c l (0 : E 3) := by
  have h := cen_image (AffineEquiv.homothetyUnitsMulHom c (Units.mk0 l hl.ne')) M_body
  rw [AffineEquiv.coe_homothetyUnitsMulHom_apply, cen_M] at h
  exact h

/-- Every admissible ratio is bounded below. -/
lemma bound {d : ℝ} (hd : ∀ A, Adm A → 324 + d ≤ H A) {T : Set (E 3)} (hT : IsSimplex T)
    {l : ℝ} (hl : 0 < l) {a : E 3 ≃ᵃ[ℝ] E 3} {c : E 3} (h1 : M ⊆ a '' T)
    (h2 : a '' T ⊆ AffineMap.homothety c l '' M) (h3 : cen M = cen (a '' T))
    (h4 : cen (a '' T) = cen (AffineMap.homothety c l '' M)) : 81 + d / 4 ≤ l ^ 4 := by
  -- the vertices of `a '' T`
  obtain ⟨b, hb⟩ : ∃ b : AffineBasis (Fin 4) ℝ (E 3), a '' T = convexHull ℝ (Set.range b) := by
    obtain ⟨v, hv, rfl⟩ := hT
    refine simplex_basis ⟨fun i => a (v i), ?_, image_simplex a v⟩
    exact hv.map' (a : E 3 →ᵃ[ℝ] E 3) a.injective
  have hsum : b 0 + b 1 + b 2 + b 3 = 0 := by
    have h := cen_simplex b
    rw [← hb, ← h3, cen_M, ← Finset.smul_sum] at h
    have h' := (smul_eq_zero.1 h.symm).resolve_left (by norm_num)
    rw [Fin.sum_univ_four] at h'
    exact h'
  have hhom : ∀ x : E 3, AffineMap.homothety c l x = l • x := by
    have h0 : AffineMap.homothety c l (0 : E 3) = 0 := by
      rw [← cen_homothety hl, ← h4, ← h3, cen_M]
    intro x
    rw [AffineMap.homothety_apply] at h0 ⊢
    simp only [vsub_eq_sub, vadd_eq_add] at h0 ⊢
    have : l • (x - c) + c = l • x + (l • (0 - c) + c) := by
      rw [smul_sub, smul_sub, smul_zero]; abel
    rw [this, h0, add_zero]
  have hvert : ∀ i, F (b i) ≤ l ^ 4 := by
    intro i
    have : b i ∈ a '' T := by rw [hb]; exact subset_convexHull ℝ _ ⟨i, rfl⟩
    obtain ⟨x, hx, hx'⟩ := h2 this
    rw [hhom] at hx'
    rw [← hx', F_smul]
    have hx : F x ≤ 1 := hx
    have : 0 < l ^ 4 := by positivity
    nlinarith
  -- the half sums of vertices
  let B : Fin 3 → E 3 := ![(2 : ℝ)⁻¹ • (b 0 + b 1), (2 : ℝ)⁻¹ • (b 0 + b 2), (2 : ℝ)⁻¹ • (b 0 + b 3)]
  let A : Fin 3 → Fin 3 → ℝ := fun i k => B i k
  have hG : ∀ u v w : ℝ, G A u v w = F (u • B 0 + v • B 1 + w • B 2) := by
    intro u v w
    simp only [G, F, A, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    congr 3
    ring
  have b3 : b 3 = -b 0 - b 1 - b 2 := by
    have : b 3 = (b 0 + b 1 + b 2 + b 3) - b 0 - b 1 - b 2 := by abel
    rw [this, hsum]; abel
  have hcoord : ∀ u v w : ℝ, ∀ i, b.coord i (u • B 0 + v • B 1 + w • B 2)
      = (![1 + (u + v + w), 1 + (u - v - w), 1 + (-u + v - w), 1 + (-u - v + w)] i) / 4 := by
    intro u v w i
    have hw : ∑ i : Fin 4, (![1 + (u + v + w), 1 + (u - v - w), 1 + (-u + v - w),
        1 + (-u - v + w)] i) / 4 = 1 := by
      simp [Fin.sum_univ_four]; ring
    have e : u • B 0 + v • B 1 + w • B 2 = Finset.univ.affineCombination ℝ b
        (fun i => (![1 + (u + v + w), 1 + (u - v - w), 1 + (-u + v - w),
        1 + (-u - v + w)] i) / 4) := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_four]
      simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [b3]
      module
    rw [e, b.coord_apply_combination_of_mem (Finset.mem_univ i) hw]
  have hin : ∀ x ∈ M, ∀ i, 0 ≤ b.coord i x := by
    intro x hx
    have := h1 hx
    rw [hb, b.convexHull_eq_nonneg_coord] at this
    exact this
  -- bound for the coordinates on the body
  have hone : ∀ u v w : ℝ, G A u v w ≤ 1 →
      |u + v + w| ≤ 1 ∧ |u - v - w| ≤ 1 ∧ |-u + v - w| ≤ 1 ∧ |-u - v + w| ≤ 1 := by
    intro u v w h
    have m1 : u • B 0 + v • B 1 + w • B 2 ∈ M := by
      change F _ ≤ 1; rw [← hG]; exact h
    have m2 : (-u) • B 0 + (-v) • B 1 + (-w) • B 2 ∈ M := by
      have := M_neg m1
      convert this using 1
      module
    have c1 := hin _ m1
    have c2 := hin _ m2
    simp only [hcoord] at c1 c2
    have c10 := c1 0
    have c11 := c1 1
    have c12 := c1 2
    have c13 := c1 3
    have c20 := c2 0
    have c21 := c2 1
    have c22 := c2 2
    have c23 := c2 3
    simp at c10 c11 c12 c13 c20 c21 c22 c23
    refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;>
      linarith
  have hhomG : ∀ t u v w : ℝ, G A (t * u) (t * v) (t * w) = t ^ 4 * G A u v w := by
    intro t u v w
    have r : ∀ a b c : ℝ, t * u * a + t * v * b + t * w * c = t * (u * a + v * b + w * c) := by
      intro a b c; ring
    unfold G; rw [r, r, r, r]; ring
  have habs : ∀ s : ℝ, |s| ≤ 1 → s ^ 4 ≤ 1 := by
    intro s hs
    have h := pow_le_one₀ (n := 4) (abs_nonneg s) hs
    rwa [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul] at h
  have hAdm : Adm A := by
    intro u v w
    have main : ∀ e : ℝ, 0 < e → ∃ t : ℝ, 0 < t ^ 4 ∧ t ^ 4 * (G A u v w + e) = 1 := by
      intro e he
      have hp : 0 < G A u v w + e := add_pos_of_nonneg_of_pos (G_nonneg _ _ _ _) he
      refine ⟨Real.sqrt (Real.sqrt (G A u v w + e)⁻¹), by positivity, ?_⟩
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
      exact inv_mul_cancel₀ hp.ne'
    have fin : ∀ s : ℝ, (∀ t : ℝ, G A (t * u) (t * v) (t * w) ≤ 1 → (t * s) ^ 4 ≤ 1) →
        s ^ 4 ≤ G A u v w := by
      intro s hs
      refine le_of_forall_pos_le_add fun e he => ?_
      obtain ⟨t, ht, ht'⟩ := main e he
      have := hs t (by rw [hhomG]; nlinarith)
      rw [mul_pow, ← ht'] at this
      exact le_of_mul_le_mul_left this ht
    refine ⟨fin _ fun t ht => ?_, fin _ fun t ht => ?_, fin _ fun t ht => ?_, fin _ fun t ht => ?_⟩
    · have := habs _ (hone _ _ _ ht).1; convert this using 2; ring
    · have := habs _ (hone _ _ _ ht).2.1; convert this using 2; ring
    · have := habs _ (hone _ _ _ ht).2.2.1; convert this using 2; ring
    · have := habs _ (hone _ _ _ ht).2.2.2; convert this using 2; ring
  have hH := hd A hAdm
  have v0 : (1 : ℝ) • B 0 + (1 : ℝ) • B 1 + (1 : ℝ) • B 2 = b 0 := by
    simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; rw [b3]; module
  have v1 : (1 : ℝ) • B 0 + (-1 : ℝ) • B 1 + (-1 : ℝ) • B 2 = b 1 := by
    simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; rw [b3]; module
  have v2 : (-1 : ℝ) • B 0 + (1 : ℝ) • B 1 + (-1 : ℝ) • B 2 = b 2 := by
    simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; rw [b3]; module
  have v3 : (-1 : ℝ) • B 0 + (-1 : ℝ) • B 1 + (1 : ℝ) • B 2 = b 3 := by
    simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; rw [b3]; module
  unfold H at hH
  rw [hG, hG, hG, hG, v0, v1, v2, v3] at hH
  linarith [hvert 0, hvert 1, hvert 2, hvert 3]

/-- the vertices of a large regular simplex around the body -/
noncomputable def tet : Fin 4 → E 3 :=
  ![!₂[3, 3, 3], !₂[3, -3, -3], !₂[-3, 3, -3], !₂[-3, -3, 3]]

lemma tet_comb (x : E 3) : ∑ i, (![1 + (x 0 + x 1 + x 2) / 3, 1 + (x 0 - x 1 - x 2) / 3,
    1 + (-x 0 + x 1 - x 2) / 3, 1 + (-x 0 - x 1 + x 2) / 3] i / 4) • tet i = x := by
  ext k
  fin_cases k <;> simp [tet, Fin.sum_univ_four] <;> ring

lemma tet_indep : AffineIndependent ℝ tet := by
  rw [affineIndependent_iff]
  intro s w hw h i hi
  have hw' : ∑ j, (if j ∈ s then w j else 0) = 0 := by simpa using hw
  have h' : ∑ j, (if j ∈ s then w j else 0) • tet j = 0 := by
    simpa [ite_smul] using h
  have : (if i ∈ s then w i else 0) = 0 := by
    obtain ⟨W, hW⟩ : ∃ W : Fin 4 → ℝ, W = fun j => if j ∈ s then w j else 0 := ⟨_, rfl⟩
    have hWi : ∀ j, (if j ∈ s then w j else 0) = W j := fun j => by rw [hW]
    simp only [hWi] at hw' h' ⊢
    clear hWi hW h hw hi
    have e0 := congrArg (fun x : E 3 => x 0) h'
    have e1 := congrArg (fun x : E 3 => x 1) h'
    have e2 := congrArg (fun x : E 3 => x 2) h'
    simp [Fin.sum_univ_four, tet] at e0 e1 e2 hw'
    fin_cases i <;> simp <;> linarith
  simpa [hi] using this

lemma set_nonempty {T : Set (E 3)} (hT : IsSimplex T) :
    {l : ℝ | 0 < l ∧ ∃ (a : E 3 ≃ᵃ[ℝ] E 3) (c : E 3),
    M ⊆ a '' T ∧ a '' T ⊆ AffineMap.homothety c l '' M ∧
    cen M = cen (a '' T) ∧ cen (a '' T) = cen (AffineMap.homothety c l '' M)}.Nonempty := by
  obtain ⟨b, rfl⟩ := simplex_basis hT
  obtain ⟨b', hb'⟩ : ∃ b' : AffineBasis (Fin 4) ℝ (E 3), ⇑b' = tet := by
    refine ⟨⟨tet, tet_indep, ?_⟩, rfl⟩
    rw [tet_indep.affineSpan_eq_top_iff_card_eq_finrank_add_one]
    simp
  obtain ⟨a, ha⟩ := exists_equiv b b'
  have him : a '' convexHull ℝ (Set.range b) = convexHull ℝ (Set.range tet) := by
    rw [image_simplex]; congr 1; rw [← hb']; exact congrArg _ (funext ha)
  have hc : cen (convexHull ℝ (Set.range tet)) = 0 := by
    rw [← hb', cen_simplex, hb', ← Finset.smul_sum]
    have : ∑ i, tet i = 0 := by
      ext k; fin_cases k <;> simp [tet, Fin.sum_univ_four]
    rw [this, smul_zero]
  have hh : ∀ x : E 3, AffineMap.homothety (0 : E 3) (100 : ℝ) x = (100 : ℝ) • x := by
    intro x; simp [AffineMap.homothety_apply]
  refine ⟨100, by norm_num, a, 0, ?_, ?_, ?_, ?_⟩
  · rw [him]
    intro x hx
    rw [← tet_comb x]
    have hx : F x ≤ 1 := hx
    have p : ∀ s : ℝ, s ^ 4 ≤ 1 → |s| ≤ 1 := fun s hs => by
      rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (s ^ 2 - 1)]
    have q0 : 0 ≤ x 0 ^ 4 := by positivity
    have q1 : 0 ≤ x 1 ^ 4 := by positivity
    have q2 : 0 ≤ x 2 ^ 4 := by positivity
    have q3 : 0 ≤ (x 0 + x 1 + x 2) ^ 4 := by positivity
    unfold F at hx
    have r0 := abs_le.1 (p (x 0) (by linarith))
    have r1 := abs_le.1 (p (x 1) (by linarith))
    have r2 := abs_le.1 (p (x 2) (by linarith))
    refine (convex_convexHull ℝ _).sum_mem ?_ ?_ (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
    · intro i _
      fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_four]; ring
  · rw [him]
    refine convexHull_min ?_ ?_
    · rintro _ ⟨i, rfl⟩
      refine ⟨(100 : ℝ)⁻¹ • tet i, ?_, ?_⟩
      · change F _ ≤ 1
        rw [F_smul]
        fin_cases i <;> simp [F, tet] <;> norm_num
      · rw [hh, smul_smul]; norm_num
    · have := M_body.convex.affine_image (AffineMap.homothety (0 : E 3) (100 : ℝ))
      exact this
  · rw [him, hc, cen_M]
  · rw [him, hc, cen_homothety (by norm_num), hh, smul_zero]

lemma main {T : Set (E 3)} (hT : IsSimplex T) : (3 : ℝ) < dcen M T := by
  obtain ⟨d, hd, hgap⟩ := gap
  obtain ⟨r, hr3, hr⟩ : ∃ r : ℝ, 3 < r ∧ r ^ 4 ≤ 81 + d / 4 := by
    refine ⟨Real.sqrt (Real.sqrt (81 + d / 4)), ?_, ?_⟩
    · rw [Real.lt_sqrt (by norm_num), Real.lt_sqrt (by norm_num)]
      linarith
    · rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
  refine hr3.trans_le (le_csInf (set_nonempty hT) ?_)
  rintro l ⟨hl, a, c, h1, h2, h3, h4⟩
  have := bound hgap hT hl h1 h2 h3 h4
  exact (pow_le_pow_iff_left₀ (by linarith) hl.le (by norm_num : (4 : ℕ) ≠ 0)).1 (hr.trans this)

theorem solution : Statement := by
  refine ⟨⟨M, M_body, fun T hT => main hT⟩, M, convexHull ℝ (Set.range tet), M_body, ?_,
    main ⟨tet, tet_indep, rfl⟩⟩
  obtain ⟨b, hb⟩ := simplex_basis (T := convexHull ℝ (Set.range tet)) ⟨tet, tet_indep, rfl⟩
  rw [hb]
  exact simplex_body b

end Swarm
