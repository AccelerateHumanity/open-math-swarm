import Mathlib

namespace Swarm

open scoped RealInnerProductSpace

/-- Euclidean three-space. -/
abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A convex body in `E`: a compact convex set with nonempty interior. -/
def IsConvexBody (K : Set E) : Prop := IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

/-- `K` is centrally symmetric: it is mapped to itself by the reflection in some point `c`. -/
def IsCentrallySymmetric (K : Set E) : Prop := ∃ c : E, ∀ x ∈ K, (2 : ℝ) • c - x ∈ K

/-- The Banach–Mazur distance (Definition 1 of the source): the infimum of all `r > 0` such that
`D ⊆ a(C) ⊆ h(D)` for some invertible affine map `a` and some homothety `h` with ratio `r`
(and arbitrary centre `p`). -/
noncomputable def dBM (C D : Set E) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ∃ (a : E ≃ᵃ[ℝ] E) (p : E),
    D ⊆ a '' C ∧ a '' C ⊆ AffineMap.homothety p r '' D}

/-- The Euclidean unit ball `B`. -/
def ball3 : Set E := {x | ‖x‖ ≤ 1}

/-- The octahedron `B_1^3`. -/
def octahedron : Set E := {x | ∑ i, |x i| ≤ 1}

/-- The cube `B_∞^3`. -/
def cube : Set E := {x | ∀ i, |x i| ≤ 1}

/-- Problem 50 of M. Lassak and S. J. Szarek, "Banach-Mazur distance and related methods of comparing convex
bodies", arXiv:2611.21947, answered with the linear rate: there is an absolute constant `C` such that for every
centrally symmetric convex body `K` in `ℝ³` and every `ε > 0`, if `d_BM(K, B) ≥ √3 - ε` then
`min {d_BM(K, B_1^3), d_BM(K, B_∞^3)} - 1` is at most `C ε` in absolute value, i.e. is `O(ε)`. -/
def Statement : Prop :=
  ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∀ K : Set E, IsConvexBody K → IsCentrallySymmetric K →
    Real.sqrt 3 - ε ≤ dBM K ball3 →
      |min (dBM K octahedron) (dBM K cube) - 1| ≤ C * ε

lemma poly (x y z η : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (h : |x + y + z| ≤ 3 - η) :
    η * ((x + y + z) ^ 2 - 1) ≤ 8 * ((1 - x ^ 2) + (1 - y ^ 2) + (1 - z ^ 2)) := by
  have key : ∀ x y z : ℝ, |x| ≤ 1 → |y| ≤ 1 → |z| ≤ 1 → |x + y + z| ≤ 3 - η → 0 ≤ y → 0 ≤ z →
      η * ((x + y + z) ^ 2 - 1) ≤ 8 * ((1 - x ^ 2) + (1 - y ^ 2) + (1 - z ^ 2)) := by
    intro x y z hx hy hz h hy0 hz0
    rw [abs_le] at hx hy hz h
    rcases le_total 0 x with hx0 | hx0
    · have hD : η ≤ (1 - x ^ 2) + (1 - y ^ 2) + (1 - z ^ 2) := by nlinarith
      have hu : (x + y + z) ^ 2 - 1 ≤ 8 := by nlinarith
      nlinarith
    · set D := (1 - x ^ 2) + (1 - y ^ 2) + (1 - z ^ 2) with hDdef
      have hD0 : 0 ≤ D := by nlinarith
      have hD3 : D ≤ 3 := by nlinarith
      have hu1 : x + y + z ≤ 1 + D := by nlinarith
      have hu2 : -1 ≤ x + y + z := by linarith
      have hu : (x + y + z) ^ 2 - 1 ≤ 5 * D := by nlinarith
      nlinarith
  have hneg : |(-x) + (-y) + (-z)| ≤ 3 - η := by
    rw [← abs_neg]; convert h using 2; ring
  have hx' := (abs_neg x).trans_le hx
  have hy' := (abs_neg y).trans_le hy
  have hz' := (abs_neg z).trans_le hz
  rcases le_total 0 x with a | a <;> rcases le_total 0 y with b | b <;>
    rcases le_total 0 z with c | c
  · exact key x y z hx hy hz h b c
  · have := key z x y hz hx hy (by convert h using 2; ring) a b
    convert this using 1 <;> ring
  · have := key y x z hy hx hz (by convert h using 2; ring) a c
    convert this using 1 <;> ring
  · have := key (-x) (-y) (-z) hx' hy' hz' hneg (by linarith) (by linarith)
    convert this using 1 <;> ring
  · exact key x y z hx hy hz h b c
  · have := key (-y) (-x) (-z) hy' hx' hz' (by convert hneg using 2; ring) (by linarith) (by linarith)
    convert this using 1 <;> ring
  · have := key (-z) (-x) (-y) hz' hx' hy' (by convert hneg using 2; ring) (by linarith) (by linarith)
    convert this using 1 <;> ring
  · have := key (-x) (-y) (-z) hx' hy' hz' hneg (by linarith) (by linarith)
    convert this using 1 <;> ring

lemma offdiag (k m n x y z : ℝ) (hk : 3/10 ≤ k) (hm : 3/10 ≤ m) (hn : 3/10 ≤ n)
    (hs : k + m + n = 1)
    (hx : x ^ 2 ≤ 1/1600) (hy : y ^ 2 ≤ 1/1600) (hz : z ^ 2 ≤ 1/1600) :
    |k * x + m * x + n * (y * z)| ≤ 1/50 := by
  have hx' : |x| ≤ 1/40 := abs_le_of_sq_le_sq (by norm_num; linarith) (by norm_num)
  have hyz : |y * z| ≤ 1/1600 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y - z), sq_nonneg (y + z)]
  rw [abs_le] at *
  constructor <;> nlinarith

lemma sq_thirds (k : ℝ) : (k - 1/3) ^ 2 = k ^ 2 - 2/3 * k + 1/9 := by ring

lemma near_third (k κ : ℝ) (h : κ ≤ 1/10000) (hk : (k - 1/3) ^ 2 ≤ κ) : 3/10 ≤ k := by
  have : |k - 1/3| ≤ 1/100 := abs_le_of_sq_le_sq (by linarith) (by norm_num)
  rw [abs_le] at this; linarith

set_option maxHeartbeats 1000000 in
/-- the numerical heart -/
lemma numer (d κ k m n x y z : ℝ) (hk : 0 ≤ k) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hs : k + m + n = 1) (hd : 0 < d)
    (h0 : d ^ 2 * (k + m * x ^ 2 + n * y ^ 2) ≤ 1)
    (h1 : d ^ 2 * (k * x ^ 2 + m + n * z ^ 2) ≤ 1)
    (h2 : d ^ 2 * (k * y ^ 2 + m * z ^ 2 + n) ≤ 1) :
    d ^ 2 ≤ 3 ∧ (0 < κ → κ ≤ 1/10000 → 3 ≤ d ^ 2 * (1 + 3 * κ) →
      3 - 10 * κ ≤ d ^ 2 * (k + m * x ^ 2 + n * y ^ 2) + d ^ 2 * (k * x ^ 2 + m + n * z ^ 2)
        + d ^ 2 * (k * y ^ 2 + m * z ^ 2 + n) ∧
      |d ^ 2 * (k * x + m * x + n * (y * z))| ≤ 3/50 ∧
      |d ^ 2 * (k * y + n * y + m * (x * z))| ≤ 3/50 ∧
      |d ^ 2 * (m * z + n * z + k * (x * y))| ≤ 3/50) := by
  have hd2 : 0 < d ^ 2 := by positivity
  set S := k ^ 2 + m ^ 2 + n ^ 2 + 2 * (k * m * x ^ 2 + k * n * y ^ 2 + m * n * z ^ 2) with hS
  have hT : d ^ 2 * S ≤ 1 := by
    have a0 := mul_le_mul_of_nonneg_left h0 hk
    have a1 := mul_le_mul_of_nonneg_left h1 hm
    have a2 := mul_le_mul_of_nonneg_left h2 hn
    have : d ^ 2 * S = k * (d ^ 2 * (k + m * x ^ 2 + n * y ^ 2))
      + m * (d ^ 2 * (k * x ^ 2 + m + n * z ^ 2)) + n * (d ^ 2 * (k * y ^ 2 + m * z ^ 2 + n)) := by
      rw [hS]; ring
    rw [this]; linarith
  have p1 : 0 ≤ k * m * x ^ 2 := by positivity
  have p2 : 0 ≤ k * n * y ^ 2 := by positivity
  have p3 : 0 ≤ m * n * z ^ 2 := by positivity
  have hsq : 1/3 ≤ k ^ 2 + m ^ 2 + n ^ 2 := by
    linarith [sq_nonneg (k - 1/3), sq_nonneg (m - 1/3), sq_nonneg (n - 1/3),
      sq_thirds k, sq_thirds m, sq_thirds n]
  have hS3 : 1/3 ≤ S := by rw [hS]; linarith
  have hd3 : d ^ 2 ≤ 3 := by nlinarith
  refine ⟨hd3, fun hκ hκ1 hdκ => ?_⟩
  have hSκ : S ≤ 1/3 + κ := by
    have h1 := mul_le_mul_of_nonneg_right hT (show 0 ≤ 1 + 3 * κ by linarith)
    have h2 := mul_le_mul_of_nonneg_left hdκ (show 0 ≤ S by linarith)
    have h3 : S * (d ^ 2 * (1 + 3 * κ)) = d ^ 2 * S * (1 + 3 * κ) := by ring
    linarith
  have hdev : (k - 1/3) ^ 2 + (m - 1/3) ^ 2 + (n - 1/3) ^ 2 ≤ κ := by
    have : (k - 1/3) ^ 2 + (m - 1/3) ^ 2 + (n - 1/3) ^ 2 = k ^ 2 + m ^ 2 + n ^ 2 - 2/3 * (k + m + n) + 1/3 := by ring
    rw [this, hs]; linarith
  have hk3 : 3/10 ≤ k := near_third k κ hκ1 (by linarith [sq_nonneg (m - 1/3), sq_nonneg (n - 1/3)])
  have hm3 : 3/10 ≤ m := near_third m κ hκ1 (by linarith [sq_nonneg (k - 1/3), sq_nonneg (n - 1/3)])
  have hn3 : 3/10 ≤ n := near_third n κ hκ1 (by linarith [sq_nonneg (m - 1/3), sq_nonneg (k - 1/3)])
  have hsum : 2 * (k * m * x ^ 2 + k * n * y ^ 2 + m * n * z ^ 2) ≤ κ := by linarith
  have aux : ∀ p q w : ℝ, 3/10 ≤ p → 3/10 ≤ q → 2 * (p * q * w ^ 2) ≤ κ → w ^ 2 ≤ 1/1600 := by
    intro p q w hp hq h
    have : 9/100 ≤ p * q := by nlinarith
    have := mul_le_mul_of_nonneg_right this (sq_nonneg w)
    linarith
  have hx := aux k m x hk3 hm3 (by linarith)
  have hy := aux k n y hk3 hn3 (by linarith)
  have hz := aux m n z hm3 hn3 (by linarith)
  have sc : ∀ w : ℝ, |w| ≤ 1/50 → |d ^ 2 * w| ≤ 3/50 := by
    intro w hw
    rw [abs_mul, abs_of_pos hd2]
    nlinarith [abs_nonneg w]
  refine ⟨?_, sc _ (offdiag k m n x y z hk3 hm3 hn3 hs hx hy hz),
    sc _ (offdiag k n m y x z hk3 hn3 hm3 (by linarith) hy hx hz),
    sc _ (offdiag m n k z x y hm3 hn3 hk3 (by linarith) hz hx hy)⟩
  have e : k * (1 - d ^ 2 * (k + m * x ^ 2 + n * y ^ 2)) + m * (1 - d ^ 2 * (k * x ^ 2 + m + n * z ^ 2))
      + n * (1 - d ^ 2 * (k * y ^ 2 + m * z ^ 2 + n)) = 1 - d ^ 2 * S := by
    rw [hS]
    have : n = 1 - k - m := by linarith
    subst this; ring
  have e2 : 1 - d ^ 2 * S ≤ 3 * κ := by
    have : d ^ 2 * (1/3) ≤ d ^ 2 * S := mul_le_mul_of_nonneg_left hS3 hd2.le
    nlinarith
  have b0 := mul_le_mul_of_nonneg_right hk3 (sub_nonneg.2 h0)
  have b1 := mul_le_mul_of_nonneg_right hm3 (sub_nonneg.2 h1)
  have b2 := mul_le_mul_of_nonneg_right hn3 (sub_nonneg.2 h2)
  linarith

set_option maxHeartbeats 2000000 in
lemma core {J : Type*} (s : Finset J) (a : Fin 3 → E) (μ : Fin 3 → ℝ) (b : J → E) (l : J → ℝ)
    (ha : ∀ i, ‖a i‖ = 1) (hμ : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1)
    (hl : ∀ j ∈ s, 0 ≤ l j) (hl1 : ∑ j ∈ s, l j = 1)
    (Q : ∀ u v : E, ∑ i, μ i * (⟪u, a i⟫ * ⟪v, a i⟫) = ∑ j ∈ s, l j * (⟪u, b j⟫ * ⟪v, b j⟫))
    (d : ℝ) (hd : 0 < d) (hab : ∀ i, ∀ j ∈ s, |d * ⟪a i, b j⟫| ≤ 1) :
    d ^ 2 ≤ 3 ∧ ∀ κ, 0 < κ → κ ≤ 1/10000 → 3 ≤ d ^ 2 * (1 + 3 * κ) →
      ∀ t : Fin 3 → ℝ, ∃ j ∈ s, (1 - 100 * κ) * ∑ i, |t i| ≤ |∑ i, t i * (d * ⟪a i, b j⟫)| := by
  have hself : ∀ i, ⟪a i, a i⟫ = (1 : ℝ) := fun i => by
    rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have Q' : ∀ i k, d ^ 2 * ∑ r, μ r * (⟪a i, a r⟫ * ⟪a k, a r⟫) =
      ∑ j ∈ s, l j * ((d * ⟪a i, b j⟫) * (d * ⟪a k, b j⟫)) := by
    intro i k
    rw [Q, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have Qle : ∀ i, d ^ 2 * ∑ r, μ r * (⟪a i, a r⟫ * ⟪a i, a r⟫) ≤ 1 := by
    intro i
    rw [Q', ← hl1]
    refine Finset.sum_le_sum fun j hj => ?_
    have := hab i j hj
    rw [abs_le] at this
    have h1 : (d * ⟪a i, b j⟫) * (d * ⟪a i, b j⟫) ≤ 1 := by nlinarith
    nlinarith [hl j hj]
  have c10 : ⟪a 1, a 0⟫ = ⟪a 0, a 1⟫ := real_inner_comm _ _
  have c20 : ⟪a 2, a 0⟫ = ⟪a 0, a 2⟫ := real_inner_comm _ _
  have c21 : ⟪a 2, a 1⟫ = ⟪a 1, a 2⟫ := real_inner_comm _ _
  set x := ⟪a 0, a 1⟫ with hx
  set y := ⟪a 0, a 2⟫ with hy
  set z := ⟪a 1, a 2⟫ with hz
  have q0 := Qle 0
  have q1 := Qle 1
  have q2 := Qle 2
  have e00 := Q' 0 0
  have e11 := Q' 1 1
  have e22 := Q' 2 2
  have e01 := Q' 0 1
  have e02 := Q' 0 2
  have e12 := Q' 1 2
  simp only [Fin.sum_univ_three, hself, c10, c20, c21, ← hx, ← hy, ← hz] at q0 q1 q2 e00 e11 e22 e01 e02 e12 hμ1
  obtain ⟨hd3, hrest⟩ := numer d 0 (μ 0) (μ 1) (μ 2) x y z (hμ 0) (hμ 1) (hμ 2) hμ1 hd
    (by linarith) (by linarith) (by linarith)
  refine ⟨hd3, fun κ hκ hκ1 hdκ t => ?_⟩
  obtain ⟨g0, g1, g2, g3⟩ := (numer d κ (μ 0) (μ 1) (μ 2) x y z (hμ 0) (hμ 1) (hμ 2) hμ1 hd
    (by linarith) (by linarith) (by linarith)).2 hκ hκ1 hdκ
  by_contra hcon
  push Not at hcon
  obtain ⟨σ, hσ, hσt⟩ : ∃ σ : Fin 3 → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ ∀ i, t i = |t i| * σ i := by
    refine ⟨fun i => if 0 ≤ t i then 1 else -1, fun i => ?_, fun i => ?_⟩
    · by_cases h : 0 ≤ t i <;> simp [h]
    · by_cases h : 0 ≤ t i
      · simp [h, abs_of_nonneg h]
      · simp [h, abs_of_neg (not_le.1 h)]
  have hσ2 : ∀ i, σ i ^ 2 = 1 := fun i => by rcases hσ i with h | h <;> rw [h] <;> norm_num
  have hσa : ∀ i, |σ i| = 1 := fun i => by rcases hσ i with h | h <;> rw [h] <;> norm_num
  have pt : ∀ j ∈ s, 100 * κ * ((σ 0 * (d * ⟪a 0, b j⟫) + σ 1 * (d * ⟪a 1, b j⟫) + σ 2 * (d * ⟪a 2, b j⟫)) ^ 2 - 1)
      ≤ 8 * ((1 - (d * ⟪a 0, b j⟫) ^ 2) + (1 - (d * ⟪a 1, b j⟫) ^ 2) + (1 - (d * ⟪a 2, b j⟫) ^ 2)) := by
    intro j hj
    have ab : ∀ i, |σ i * (d * ⟪a i, b j⟫)| ≤ 1 := fun i => by
      rw [abs_mul, hσa, one_mul]; exact hab i j hj
    have := poly _ _ _ (100 * κ) (ab 0) (ab 1) (ab 2) (by linarith) (by linarith) ?_
    · simpa only [mul_pow, hσ2, one_mul] using this
    by_contra hbig
    push Not at hbig
    have hc := hcon j hj
    simp only [Fin.sum_univ_three] at hc
    have ab0 := abs_le.1 (ab 0)
    have ab1 := abs_le.1 (ab 1)
    have ab2 := abs_le.1 (ab 2)
    have t0 := abs_nonneg (t 0)
    have t1 := abs_nonneg (t 1)
    have t2 := abs_nonneg (t 2)
    have eq : t 0 * (d * ⟪a 0, b j⟫) + t 1 * (d * ⟪a 1, b j⟫) + t 2 * (d * ⟪a 2, b j⟫) =
        |t 0| * (σ 0 * (d * ⟪a 0, b j⟫)) + |t 1| * (σ 1 * (d * ⟪a 1, b j⟫))
        + |t 2| * (σ 2 * (d * ⟪a 2, b j⟫)) := by
      nth_rw 1 [hσt 0, hσt 1, hσt 2]; ring
    rw [eq] at hc
    have hc := abs_lt.1 hc
    rcases lt_abs.1 hbig with h | h
    · have i0 := mul_le_mul_of_nonneg_left (show 1 - 100 * κ ≤ σ 0 * (d * ⟪a 0, b j⟫) by linarith) t0
      have i1 := mul_le_mul_of_nonneg_left (show 1 - 100 * κ ≤ σ 1 * (d * ⟪a 1, b j⟫) by linarith) t1
      have i2 := mul_le_mul_of_nonneg_left (show 1 - 100 * κ ≤ σ 2 * (d * ⟪a 2, b j⟫) by linarith) t2
      linarith [hc.2]
    · have i0 := mul_le_mul_of_nonneg_left (show 1 - 100 * κ ≤ -(σ 0 * (d * ⟪a 0, b j⟫)) by linarith) t0
      have i1 := mul_le_mul_of_nonneg_left (show 1 - 100 * κ ≤ -(σ 1 * (d * ⟪a 1, b j⟫)) by linarith) t1
      have i2 := mul_le_mul_of_nonneg_left (show 1 - 100 * κ ≤ -(σ 2 * (d * ⟪a 2, b j⟫)) by linarith) t2
      linarith [hc.1]
  have su := Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (pt j hj) (hl j hj)
  have L : ∑ j ∈ s, l j * (100 * κ * ((σ 0 * (d * ⟪a 0, b j⟫) + σ 1 * (d * ⟪a 1, b j⟫) + σ 2 * (d * ⟪a 2, b j⟫)) ^ 2 - 1))
      = 100 * κ * (∑ j ∈ s, l j * ((d * ⟪a 0, b j⟫) * (d * ⟪a 0, b j⟫))
        + ∑ j ∈ s, l j * ((d * ⟪a 1, b j⟫) * (d * ⟪a 1, b j⟫))
        + ∑ j ∈ s, l j * ((d * ⟪a 2, b j⟫) * (d * ⟪a 2, b j⟫))
        + 2 * (σ 0 * σ 1) * ∑ j ∈ s, l j * ((d * ⟪a 0, b j⟫) * (d * ⟪a 1, b j⟫))
        + 2 * (σ 0 * σ 2) * ∑ j ∈ s, l j * ((d * ⟪a 0, b j⟫) * (d * ⟪a 2, b j⟫))
        + 2 * (σ 1 * σ 2) * ∑ j ∈ s, l j * ((d * ⟪a 1, b j⟫) * (d * ⟪a 2, b j⟫)) - ∑ j ∈ s, l j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination (100 * κ * l j * (d * ⟪a 0, b j⟫) ^ 2) * hσ2 0
      + (100 * κ * l j * (d * ⟪a 1, b j⟫) ^ 2) * hσ2 1 + (100 * κ * l j * (d * ⟪a 2, b j⟫) ^ 2) * hσ2 2
  have R : ∑ j ∈ s, l j * (8 * ((1 - (d * ⟪a 0, b j⟫) ^ 2) + (1 - (d * ⟪a 1, b j⟫) ^ 2) + (1 - (d * ⟪a 2, b j⟫) ^ 2)))
      = 8 * (3 * ∑ j ∈ s, l j - ∑ j ∈ s, l j * ((d * ⟪a 0, b j⟫) * (d * ⟪a 0, b j⟫))
        - ∑ j ∈ s, l j * ((d * ⟪a 1, b j⟫) * (d * ⟪a 1, b j⟫))
        - ∑ j ∈ s, l j * ((d * ⟪a 2, b j⟫) * (d * ⟪a 2, b j⟫))) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [L, R, ← e00, ← e11, ← e22, ← e01, ← e02, ← e12, hl1] at su
  have sg : ∀ i k w w', w = w' → |w'| ≤ 3/50 → -(3/50) ≤ (σ i * σ k) * w := by
    intro i k w w' hw h
    subst hw
    have : |(σ i * σ k) * w| ≤ 3/50 := by rw [abs_mul, abs_mul, hσa, hσa]; simpa using h
    exact (abs_le.1 this).1
  have s1 := sg 0 1 (d ^ 2 * (μ 0 * (1 * x) + μ 1 * (x * 1) + μ 2 * (y * z))) _ (by ring) g1
  have s2 := sg 0 2 (d ^ 2 * (μ 0 * (1 * y) + μ 1 * (x * z) + μ 2 * (y * 1))) _ (by ring) g2
  have s3 := sg 1 2 (d ^ 2 * (μ 0 * (x * y) + μ 1 * (1 * z) + μ 2 * (z * 1))) _ (by ring) g3
  generalize d ^ 2 * (μ 0 * (1 * x) + μ 1 * (x * 1) + μ 2 * (y * z)) = X1 at *
  generalize d ^ 2 * (μ 0 * (1 * y) + μ 1 * (x * z) + μ 2 * (y * 1)) = X2 at *
  generalize d ^ 2 * (μ 0 * (x * y) + μ 1 * (1 * z) + μ 2 * (z * 1)) = X3 at *
  have ed : d ^ 2 * (μ 0 + μ 1 * x ^ 2 + μ 2 * y ^ 2) + d ^ 2 * (μ 0 * x ^ 2 + μ 1 + μ 2 * z ^ 2)
      + d ^ 2 * (μ 0 * y ^ 2 + μ 1 * z ^ 2 + μ 2) =
      d ^ 2 * (μ 0 * (1 * 1) + μ 1 * (x * x) + μ 2 * (y * y)) +
      d ^ 2 * (μ 0 * (x * x) + μ 1 * (1 * 1) + μ 2 * (z * z)) +
      d ^ 2 * (μ 0 * (y * y) + μ 1 * (z * z) + μ 2 * (1 * 1)) := by ring
  rw [ed] at g0
  nlinarith

end Swarm
