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

/-! ### Norms on `E` and the optimal position -/

/-- `g` is a norm on `E` (as a bare function). -/
structure Nrm (g : E → ℝ) : Prop where
  cont : Continuous g
  add : ∀ x y, g (x + y) ≤ g x + g y
  smul : ∀ (t : ℝ) x, g (t • x) = |t| * g x
  pos : ∀ x, x ≠ 0 → 0 < g x

lemma Nrm.zero {g : E → ℝ} (h : Nrm g) : g 0 = 0 := by
  have := h.smul 0 0; simpa using this

lemma Nrm.nonneg {g : E → ℝ} (h : Nrm g) (x : E) : 0 ≤ g x := by
  by_cases hx : x = 0
  · rw [hx, h.zero]
  · exact (h.pos x hx).le

lemma Nrm.neg {g : E → ℝ} (h : Nrm g) (x : E) : g (-x) = g x := by
  have := h.smul (-1) x; simpa using this

lemma sphere_ne : (Metric.sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one

lemma exists_opt {g : E → ℝ} (hg : Nrm g) : ∃ (T : E →L[ℝ] E) (d : ℝ),
    (∀ x, g x ≤ ‖T x‖ ∧ ‖T x‖ ≤ d * g x) ∧
    ∀ (T' : E →L[ℝ] E) (r : ℝ), (∀ x, g x ≤ ‖T' x‖ ∧ ‖T' x‖ ≤ r * g x) → d ≤ r := by
  obtain ⟨m, hm, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn sphere_ne hg.cont.continuousOn
  obtain ⟨M, hM, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn sphere_ne hg.cont.continuousOn
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hM0 : M ≠ 0 := by rintro rfl; simp at hM
  have gm := hg.pos m hm0
  have gM := hg.pos M hM0
  have scale : ∀ x : E, x ≠ 0 → ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := fun x hx => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  have geq : ∀ x : E, x ≠ 0 → g x = ‖x‖ * g (‖x‖⁻¹ • x) := fun x hx => by
    rw [hg.smul, abs_of_nonneg (by positivity), ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_mul]
  have lo : ∀ x, g m * ‖x‖ ≤ g x := fun x => by
    by_cases hx : x = 0
    · simp [hx, hg.zero]
    · rw [geq x hx, mul_comm]
      exact mul_le_mul_of_nonneg_left (hmin (scale x hx)) (norm_nonneg x)
  have hi : ∀ x, g x ≤ g M * ‖x‖ := fun x => by
    by_cases hx : x = 0
    · simp [hx, hg.zero]
    · rw [geq x hx, mul_comm]
      exact mul_le_mul_of_nonneg_right (hmax (scale x hx)) (norm_nonneg x)
  set r0 := g M / g m with hr0
  have hr0' : 0 ≤ r0 := by positivity
  set P : Set ((E →L[ℝ] E) × ℝ) :=
    {p | (∀ x, g x ≤ ‖p.1 x‖ ∧ ‖p.1 x‖ ≤ p.2 * g x) ∧ 0 ≤ p.2 ∧ p.2 ≤ r0} with hP
  have hPc : IsClosed P := by
    have c1 : ∀ x : E, Continuous fun p : (E →L[ℝ] E) × ℝ => ‖p.1 x‖ := fun x => by fun_prop
    have c2 : ∀ x : E, Continuous fun p : (E →L[ℝ] E) × ℝ => p.2 * g x := fun x => by fun_prop
    have : P = (⋂ x, ({p | g x ≤ ‖p.1 x‖} ∩ {p | ‖p.1 x‖ ≤ p.2 * g x})) ∩
        ({p | 0 ≤ p.2} ∩ {p | p.2 ≤ r0}) := by
      ext p; simp [hP]
    rw [this]
    refine (isClosed_iInter fun x => (isClosed_le continuous_const (c1 x)).inter
      (isClosed_le (c1 x) (c2 x))).inter ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  have : ProperSpace (E →L[ℝ] E) := FiniteDimensional.proper ℝ _
  have hPk : IsCompact P := by
    refine ((isCompact_closedBall (0 : E →L[ℝ] E) (r0 * g M)).prod (isCompact_Icc (a := (0:ℝ)) (b := r0))).of_isClosed_subset hPc ?_
    rintro ⟨T, r⟩ ⟨h1, h2, h3⟩
    refine ⟨?_, h2, h3⟩
    rw [mem_closedBall_zero_iff]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    calc ‖T x‖ ≤ r * g x := (h1 x).2
      _ ≤ r0 * (g M * ‖x‖) := mul_le_mul h3 (hi x) (hg.nonneg x) hr0'
      _ = _ := by ring
  have hPn : P.Nonempty := by
    refine ⟨((g M) • ContinuousLinearMap.id ℝ E, r0), fun x => ?_, hr0', le_rfl⟩
    have : ‖((g M) • ContinuousLinearMap.id ℝ E) x‖ = g M * ‖x‖ := by
      simp [norm_smul, abs_of_pos gM]
    simp only [this]
    refine ⟨hi x, ?_⟩
    rw [hr0, div_mul_eq_mul_div, le_div_iff₀ gm]
    nlinarith [lo x]
  obtain ⟨⟨T, d⟩, ⟨hT1, hT2, hT3⟩, hT⟩ := hPk.exists_isMinOn hPn continuous_snd.continuousOn
  refine ⟨T, d, hT1, fun T' r h => ?_⟩
  by_cases hr : r ≤ r0
  · have : 0 ≤ r := by
      have := (h m).1.trans (h m).2
      nlinarith
    exact hT (show (T', r) ∈ P from ⟨h, this, hr⟩)
  · exact hT3.trans (not_le.1 hr).le

lemma lim_le {F G : ℝ × (E × E) → ℝ} (cF : Continuous F) (cG : Continuous G)
    {u : ℕ → ℝ × (E × E)} {q : ℝ × (E × E)} (hu : Filter.Tendsto u Filter.atTop (nhds q))
    (h : ∀ n, F (u n) ≤ G (u n)) : F q ≤ G q :=
  le_of_tendsto_of_tendsto' ((cF.tendsto q).comp hu) ((cG.tendsto q).comp hu) h

lemma ader_aux {g : E → ℝ} {d : ℝ} (h : ∀ x, g x ≤ ‖x‖ ∧ ‖x‖ ≤ d * g x) (A : E →L[ℝ] E)
    {t : ℝ} (t0 : 0 < t) {y z : E} (n1 : ‖y‖ = 1) (n2 : ‖z‖ = 1)
    (hh : d * ‖z + t • A z‖ * g y ≤ ‖y + t • A y‖ * g z) :
    2 * ⟪z, A z⟫ + t * ‖A z‖ ^ 2 ≤ 2 * ⟪y, A y⟫ + t * ‖A y‖ ^ 2 := by
  have v1 := (h y).2
  have v2 := (h z).1
  rw [n1] at v1
  rw [n2] at v2
  have le : ‖z + t • A z‖ ≤ ‖y + t • A y‖ := by
    have e1 := mul_le_mul_of_nonneg_left v1 (norm_nonneg (z + t • A z))
    have e2 := mul_le_mul_of_nonneg_left v2 (norm_nonneg (y + t • A y))
    linarith
  have sq := pow_le_pow_left₀ (norm_nonneg _) le 2
  rw [norm_add_sq_real, norm_add_sq_real, n1, n2, norm_smul, norm_smul, inner_smul_right,
    inner_smul_right, Real.norm_of_nonneg t0.le] at sq
  refine le_of_mul_le_mul_left ?_ t0
  linarith

set_option maxHeartbeats 2000000 in
/-- Ader's condition. -/
lemma ader {g : E → ℝ} (hg : Nrm g) {d : ℝ} (hd : 0 < d) (h : ∀ x, g x ≤ ‖x‖ ∧ ‖x‖ ≤ d * g x)
    (hopt : ∀ (T' : E →L[ℝ] E) (r : ℝ), (∀ x, g x ≤ ‖T' x‖ ∧ ‖T' x‖ ≤ r * g x) → d ≤ r)
    (A : E →L[ℝ] E) : ∃ y z : E, ‖y‖ = 1 ∧ d * g y = 1 ∧ ‖z‖ = 1 ∧ g z = 1 ∧ ⟪z, A z⟫ ≤ ⟪y, A y⟫ := by
  have hS := isCompact_sphere (0 : E) 1
  have hne : ∀ x ∈ Metric.sphere (0 : E) 1, x ≠ 0 := by rintro x hx rfl; simp at hx
  have step : ∀ t : ℝ, ∃ p ∈ Metric.sphere (0 : E) 1 ×ˢ Metric.sphere (0 : E) 1,
      d * ‖p.2 + t • A p.2‖ * g p.1 ≤ ‖p.1 + t • A p.1‖ * g p.2 := by
    intro t
    have cq : ContinuousOn (fun x : E => ‖x + t • A x‖ / g x) (Metric.sphere (0 : E) 1) := by
      have c1 : Continuous fun x : E => ‖x + t • A x‖ :=
        (continuous_id.add (A.continuous.const_smul t)).norm
      refine ContinuousOn.div c1.continuousOn hg.cont.continuousOn fun x hx => (hg.pos x (hne x hx)).ne'
    obtain ⟨y, hy, hymax⟩ := hS.exists_isMaxOn sphere_ne cq
    obtain ⟨z, hz, hzmin⟩ := hS.exists_isMinOn sphere_ne cq
    have gy := hg.pos y (hne y hy)
    have gz := hg.pos z (hne z hz)
    refine ⟨(y, z), ⟨hy, hz⟩, ?_⟩
    by_contra hcon
    push Not at hcon
    simp only at hcon
    set M := ‖y + t • A y‖ / g y with hM
    set m := ‖z + t • A z‖ / g z with hm
    have hMm : M < d * m := by
      rw [hM, hm, mul_div_assoc', div_lt_div_iff₀ gy gz]; exact hcon
    have hM0 : 0 ≤ M := by positivity
    have hm0 : 0 < m := by
      by_contra h0
      have : m = 0 := le_antisymm (not_lt.1 h0) (by positivity)
      rw [this] at hMm; linarith
    have bd : ∀ x : E, m * g x ≤ ‖x + t • A x‖ ∧ ‖x + t • A x‖ ≤ M * g x := by
      intro x
      by_cases hx : x = 0
      · simp [hx, hg.zero]
      have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx'.ne']
      have a1 : m ≤ _ := hzmin hu
      have a2 : _ ≤ M := hymax hu
      have e : ‖‖x‖⁻¹ • x + t • A (‖x‖⁻¹ • x)‖ / g (‖x‖⁻¹ • x) = ‖x + t • A x‖ / g x := by
        have : ‖x‖⁻¹ • x + t • A (‖x‖⁻¹ • x) = ‖x‖⁻¹ • (x + t • A x) := by
          rw [map_smul, smul_add, smul_comm t]
        rw [this, norm_smul, hg.smul, norm_inv, norm_norm, abs_of_pos (inv_pos.2 hx'),
          mul_div_mul_left _ _ (inv_pos.2 hx').ne']
      simp only [e] at a1 a2
      exact ⟨(le_div_iff₀ (hg.pos x hx)).1 a1, (div_le_iff₀ (hg.pos x hx)).1 a2⟩
    have := hopt (m⁻¹ • (ContinuousLinearMap.id ℝ E + t • A)) (M / m) fun x => by
      have e : ‖(m⁻¹ • (ContinuousLinearMap.id ℝ E + t • A)) x‖ = m⁻¹ * ‖x + t • A x‖ := by
        have : (m⁻¹ • (ContinuousLinearMap.id ℝ E + t • A)) x = m⁻¹ • (x + t • A x) := rfl
        rw [this, norm_smul, Real.norm_of_nonneg (inv_pos.2 hm0).le]
      rw [e]
      constructor
      · rw [← div_eq_inv_mul, le_div_iff₀ hm0]; linarith [(bd x).1]
      · rw [← div_eq_inv_mul, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (bd x).2 hm0.le
    rw [le_div_iff₀ hm0] at this
    linarith
  choose p hp hpt using fun n : ℕ => step (1 / ((n : ℝ) + 1))
  obtain ⟨q, hq, φ, hφ, hlim⟩ := (hS.prod hS).tendsto_subseq hp
  have ht : Filter.Tendsto (fun n => 1 / (((φ n : ℕ) : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hall : Filter.Tendsto (fun n => (1 / (((φ n : ℕ) : ℝ) + 1), p (φ n))) Filter.atTop
      (nhds ((0 : ℝ), q)) := ht.prodMk_nhds hlim
  have hy1 : ‖q.1‖ = 1 := mem_sphere_zero_iff_norm.1 hq.1
  have hz1 : ‖q.2‖ = 1 := mem_sphere_zero_iff_norm.1 hq.2
  have lim1 : d * ‖q.2 + (0:ℝ) • A q.2‖ * g q.1 ≤ ‖q.1 + (0:ℝ) • A q.1‖ * g q.2 := by
    have c1 : Continuous fun w : ℝ × (E × E) => d * ‖w.2.2 + w.1 • A w.2.2‖ * g w.2.1 :=
      (continuous_const.mul ((continuous_snd.snd).add
        (continuous_fst.smul (A.continuous.comp continuous_snd.snd))).norm).mul
        (hg.cont.comp continuous_snd.fst)
    have c2 : Continuous fun w : ℝ × (E × E) => ‖w.2.1 + w.1 • A w.2.1‖ * g w.2.2 :=
      (((continuous_snd.fst).add
        (continuous_fst.smul (A.continuous.comp continuous_snd.fst))).norm).mul
        (hg.cont.comp continuous_snd.snd)
    exact lim_le c1 c2 hall fun n => hpt (φ n)
  simp only [zero_smul, add_zero, hy1, hz1, one_mul, mul_one] at lim1
  have u1 := (h q.1).2
  have u2 := (h q.2).1
  rw [hy1] at u1
  rw [hz1] at u2
  refine ⟨q.1, q.2, hy1, by linarith, hz1, by linarith, ?_⟩
  have fin : ∀ n, 2 * ⟪(p (φ n)).2, A (p (φ n)).2⟫ + (1 / (((φ n : ℕ) : ℝ) + 1)) * ‖A (p (φ n)).2‖ ^ 2
      ≤ 2 * ⟪(p (φ n)).1, A (p (φ n)).1⟫ + (1 / (((φ n : ℕ) : ℝ) + 1)) * ‖A (p (φ n)).1‖ ^ 2 := by
    intro n
    exact ader_aux h A (by positivity) (mem_sphere_zero_iff_norm.1 (hp (φ n)).1)
      (mem_sphere_zero_iff_norm.1 (hp (φ n)).2) (hpt (φ n))
  have cc : ∀ f : ℝ × (E × E) → E, Continuous f → Continuous fun w : ℝ × (E × E) =>
      2 * ⟪f w, A (f w)⟫ + w.1 * ‖A (f w)‖ ^ 2 := fun f hf =>
    (continuous_const.mul (hf.inner (A.continuous.comp hf))).add
      (continuous_fst.mul ((A.continuous.comp hf).norm.pow 2))
  have F := lim_le (cc (fun w => w.2.2) continuous_snd.snd) (cc (fun w => w.2.1) continuous_snd.fst)
    hall fin
  simp only [zero_mul, add_zero] at F
  linarith

lemma contact {g : E → ℝ} (hg : Nrm g) (h : ∀ x, g x ≤ ‖x‖) {z : E} (hz : ‖z‖ = 1) (hz1 : g z = 1)
    (x : E) : |⟪z, x⟫| ≤ g x := by
  have key : ∀ x : E, ⟪z, x⟫ ≤ g x := by
    intro x
    by_contra hcon
    push Not at hcon
    have gx := hg.nonneg x
    set δ := ⟪z, x⟫ - g x with hδ
    have hδ0 : 0 < δ := by linarith
    set s := min (1 / (g x + 1)) (δ / (‖x‖ ^ 2 + 1)) with hs
    have hs0 : 0 < s := lt_min (by positivity) (by positivity)
    have s1 : s * (g x + 1) ≤ 1 := by
      have := min_le_left (1 / (g x + 1)) (δ / (‖x‖ ^ 2 + 1))
      rwa [← hs, le_div_iff₀ (by positivity)] at this
    have s2 : s * (‖x‖ ^ 2 + 1) ≤ δ := by
      have := min_le_right (1 / (g x + 1)) (δ / (‖x‖ ^ 2 + 1))
      rwa [← hs, le_div_iff₀ (by positivity)] at this
    have a : 1 ≤ ‖z - s • x‖ + s * g x := by
      calc 1 = g ((z - s • x) + s • x) := by rw [sub_add_cancel, hz1]
        _ ≤ g (z - s • x) + g (s • x) := hg.add _ _
        _ ≤ _ := by rw [hg.smul, abs_of_pos hs0]; linarith [h (z - s • x)]
    have b := pow_le_pow_left₀ (show 0 ≤ 1 - s * g x by linarith) (show 1 - s * g x ≤ ‖z - s • x‖ by linarith) 2
    rw [norm_sub_sq_real, hz, inner_smul_right, norm_smul, Real.norm_of_nonneg hs0.le] at b
    have c : s * (2 * δ) ≤ s * (s * ‖x‖ ^ 2) := by nlinarith [sq_nonneg (s * g x)]
    have := le_of_mul_le_mul_left c hs0
    linarith
  rw [abs_le]
  constructor
  · have := key (-x)
    rw [hg.neg, inner_neg_right] at this
    linarith
  · exact key x

/-! ### The decomposition on few contact points -/

/-- the quadratic coordinates of a point -/
def quad (x : E) : Fin 6 → ℝ := ![x 0 * x 0, x 1 * x 1, x 2 * x 2, x 0 * x 1, x 0 * x 2, x 1 * x 2]

lemma quad_cont : Continuous quad := by
  unfold quad
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

/-- linear functional computing `⟪u,x⟫⟪v,x⟫` from `quad x` -/
def lf (u v : E) : (Fin 6 → ℝ) →ₗ[ℝ] ℝ :=
  (u 0 * v 0) • LinearMap.proj 0 + (u 1 * v 1) • LinearMap.proj 1 + (u 2 * v 2) • LinearMap.proj 2
  + (u 0 * v 1 + u 1 * v 0) • LinearMap.proj 3 + (u 0 * v 2 + u 2 * v 0) • LinearMap.proj 4
  + (u 1 * v 2 + u 2 * v 1) • LinearMap.proj 5

lemma inner3 (u v : E) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

lemma lf_quad (u v x : E) : lf u v (quad x) = ⟪u, x⟫ * ⟪v, x⟫ := by
  rw [inner3, inner3]
  simp [lf, quad]
  ring

/-- the trace functional -/
def tr6 : (Fin 6 → ℝ) →ₗ[ℝ] ℝ :=
  (1 : ℝ) • LinearMap.proj 0 + (1 : ℝ) • LinearMap.proj 1 + (1 : ℝ) • LinearMap.proj 2

lemma tr6_quad (x : E) : tr6 (quad x) = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner3]
  simp [tr6, quad]

/-- every linear functional of `quad` is a quadratic form -/
lemma exists_form (f : (Fin 6 → ℝ) →ₗ[ℝ] ℝ) : ∃ A : E →L[ℝ] E, ∀ x, ⟪x, A x⟫ = f (quad x) := by
  set c : Fin 6 → ℝ := fun i => f (Pi.single i 1) with hc
  let L : E →ₗ[ℝ] E :=
    { toFun := fun x => !₂[c 0 * x 0 + c 3 * x 1 + c 4 * x 2, c 1 * x 1 + c 5 * x 2, c 2 * x 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp <;> ring }
  refine ⟨LinearMap.toContinuousLinearMap L, fun x => ?_⟩
  have : f (quad x) = ∑ i, quad x i * c i := by
    conv_lhs => rw [pi_eq_sum_univ' (quad x)]
    simp [map_sum, hc]
  rw [this, inner3]
  simp [Fin.sum_univ_succ, quad, L]
  ring

lemma pad {ι : Type} (s : Finset ι) (hs : s.card ≤ 3) (p : ι → E) (w : ι → ℝ) (Y : Set E)
    (hp : ∀ i ∈ s, p i ∈ Y) (hw : ∀ i ∈ s, 0 ≤ w i) (y0 : E) (hy0 : y0 ∈ Y) :
    ∃ (a : Fin 3 → E) (μ : Fin 3 → ℝ), (∀ i, a i ∈ Y) ∧ (∀ i, 0 ≤ μ i) ∧
      ∀ F : E → ℝ, ∑ i, μ i * F (a i) = ∑ j ∈ s, w j * F (p j) := by
  classical
  have : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  rcases this with h | h | h | h
  · rw [Finset.card_eq_zero] at h
    subst h
    exact ⟨fun _ => y0, fun _ => 0, fun _ => hy0, fun _ => le_rfl, fun F => by simp⟩
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h
    refine ⟨![p x, y0, y0], ![w x, 0, 0], ?_, ?_, fun F => by simp [Fin.sum_univ_three]⟩
    · intro i; fin_cases i <;> simp [hy0, hp x]
    · intro i; fin_cases i <;> simp [hw x]
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 h
    refine ⟨![p x, p y, y0], ![w x, w y, 0], ?_, ?_, fun F => by simp [Fin.sum_univ_three, hxy]⟩
    · intro i; fin_cases i <;> simp [hy0, hp x, hp y]
    · intro i; fin_cases i <;> simp [hw x, hw y]
  · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 h
    refine ⟨![p x, p y, p z], ![w x, w y, w z], ?_, ?_, fun F => by
      simp [Fin.sum_univ_three, hxy, hxz, hyz]; ring⟩
    · intro i; fin_cases i <;> simp [hp x, hp y, hp z]
    · intro i; fin_cases i <;> simp [hw x, hw y, hw z]

lemma hull_compact {C : Set (Fin 6 → ℝ)} (hC : IsCompact C) : IsCompact (convexHull ℝ C) := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | ⟨c0, hc0⟩
  · simp
  have himg : convexHull ℝ C = (fun p : (Fin 7 → ℝ) × (Fin 7 → (Fin 6 → ℝ)) => ∑ k, p.1 k • p.2 k) ''
      (stdSimplex ℝ (Fin 7) ×ˢ Set.univ.pi fun _ => C) := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨ι, _, q, w, hq, haff, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hcard : Fintype.card ι ≤ Fintype.card (Fin 7) := by
        have := haff.card_le_finrank_succ
        have h6 : Module.finrank ℝ (vectorSpan ℝ (Set.range q)) ≤ 6 := by
          have := Submodule.finrank_le (vectorSpan ℝ (Set.range q))
          simpa using this
        rw [Fintype.card_fin]
        omega
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
      have ne : ∀ k, k ∉ Set.range e → Function.extend e w 0 k = 0 := fun k hk =>
        Function.extend_apply' _ _ _ (by simpa using hk)
      refine ⟨(Function.extend e w 0, Function.extend e q fun _ => c0), ⟨⟨fun k => ?_, ?_⟩, fun k _ => ?_⟩, ?_⟩
      · by_cases hk : k ∈ Set.range e
        · obtain ⟨i, rfl⟩ := hk
          simp only [e.injective.extend_apply]; exact (hw i).le
        · simp only [ne k hk]; exact le_rfl
      · rw [← hw1]
        exact (Fintype.sum_of_injective e e.injective _ _ ne fun i => (e.injective.extend_apply _ _ _).symm).symm
      · by_cases hk : k ∈ Set.range e
        · obtain ⟨i, rfl⟩ := hk
          simp only [e.injective.extend_apply]; exact hq ⟨i, rfl⟩
        · have : Function.extend e q (fun _ => c0) k = c0 := Function.extend_apply' _ _ _ (by simpa using hk)
          change Function.extend e q (fun _ => c0) k ∈ C
          rw [this]; exact hc0
      · rw [← hsum]
        refine (Fintype.sum_of_injective e e.injective _ _ (fun k hk => ?_) fun i => ?_).symm
        · simp only [ne k hk, zero_smul]
        · simp only [e.injective.extend_apply]
    · rintro _ ⟨⟨w, q⟩, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      exact (convex_convexHull ℝ C).sum_mem (fun k _ => h1 k) h2
        fun k _ => subset_convexHull ℝ C (h3 k (Set.mem_univ k))
  rw [himg]
  exact ((isCompact_stdSimplex ℝ (Fin 7)).prod (isCompact_univ_pi fun _ => hC)).image (by fun_prop)

lemma decomp (Y Z : Set E) (hY : IsCompact Y) (hZ : IsCompact Z) (hY1 : ∀ y ∈ Y, ‖y‖ = 1)
    (hZ1 : ∀ z ∈ Z, ‖z‖ = 1)
    (H : ∀ A : E →L[ℝ] E, ∃ y ∈ Y, ∃ z ∈ Z, ⟪z, A z⟫ ≤ ⟪y, A y⟫) :
    ∃ (ι : Type) (S T : Finset ι) (p : ι → E) (w : ι → ℝ), (S.card ≤ 3 ∨ T.card ≤ 3) ∧
      (∀ i ∈ S, p i ∈ Y) ∧ (∀ i ∈ T, p i ∈ Z) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i ∈ S, w i = 1 ∧ ∑ i ∈ T, w i = 1 ∧
      ∀ u v : E, ∑ i ∈ S, w i * (⟪u, p i⟫ * ⟪v, p i⟫) = ∑ i ∈ T, w i * (⟪u, p i⟫ * ⟪v, p i⟫) := by
  classical
  have hcomp : IsCompact (convexHull ℝ (quad '' Y ∪ (fun x => -quad x) '' Z)) :=
    hull_compact ((hY.image quad_cont).union (hZ.image quad_cont.neg))
  have h0 : (0 : Fin 6 → ℝ) ∈ convexHull ℝ (quad '' Y ∪ (fun x => -quad x) '' Z) := by
    by_contra hn
    obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hcomp.isClosed hn
    rw [map_zero] at hu
    obtain ⟨A, hA⟩ := exists_form (-(f : (Fin 6 → ℝ) →ₗ[ℝ] ℝ))
    obtain ⟨y, hy, z, hz, hyz⟩ := H A
    rw [hA, hA] at hyz
    have h1 := hf (quad y) (subset_convexHull ℝ _ (Or.inl ⟨y, hy, rfl⟩))
    have h2 := hf (-quad z) (subset_convexHull ℝ _ (Or.inr ⟨z, hz, rfl⟩))
    rw [map_neg] at h2
    simp at hyz
    linarith
  obtain ⟨ι, _, q, w, hq, haff, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull h0
  have hcard : Fintype.card ι ≤ 7 := by
    have := haff.card_le_finrank_succ
    have h6 : Module.finrank ℝ (vectorSpan ℝ (Set.range q)) ≤ 6 := by
      have := Submodule.finrank_le (vectorSpan ℝ (Set.range q))
      simpa using this
    omega
  have hch : ∀ i, ∃ x : E, (q i ∈ quad '' Y → x ∈ Y ∧ quad x = q i) ∧
      (q i ∉ quad '' Y → x ∈ Z ∧ quad x = - q i) := by
    intro i
    by_cases hi : q i ∈ quad '' Y
    · obtain ⟨x, hx, hx2⟩ := hi
      exact ⟨x, fun _ => ⟨hx, hx2⟩, fun h => absurd ⟨x, hx, hx2⟩ h⟩
    · rcases hq ⟨i, rfl⟩ with h | ⟨x, hx, hx2⟩
      · exact absurd h hi
      · exact ⟨x, fun h => absurd h hi, fun _ => ⟨hx, by rw [← hx2]; simp⟩⟩
  choose p hp1 hp2 using hch
  set S := Finset.univ.filter fun i => q i ∈ quad '' Y with hS
  set T := Finset.univ.filter fun i => q i ∉ quad '' Y with hT
  have split : ∀ f : (Fin 6 → ℝ) →ₗ[ℝ] ℝ, ∑ i ∈ S, w i * f (quad (p i)) = ∑ i ∈ T, w i * f (quad (p i)) := by
    intro f
    have e := congrArg f hsum
    rw [map_sum, map_zero, ← Finset.sum_filter_add_sum_filter_not Finset.univ fun i => q i ∈ quad '' Y] at e
    have e1 : ∑ i ∈ S, f (w i • q i) = ∑ i ∈ S, w i * f (quad (p i)) :=
      Finset.sum_congr rfl fun i hi => by
        rw [(hp1 i (Finset.mem_filter.1 hi).2).2, map_smul, smul_eq_mul]
    have e2 : ∑ i ∈ T, f (w i • q i) = - ∑ i ∈ T, w i * f (quad (p i)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi => by
        rw [(hp2 i (Finset.mem_filter.1 hi).2).2, map_smul, smul_eq_mul, map_neg]; ring
    rw [e1, e2] at e
    linarith
  have hpS : ∀ i ∈ S, p i ∈ Y := fun i hi => (hp1 i (Finset.mem_filter.1 hi).2).1
  have hpT : ∀ i ∈ T, p i ∈ Z := fun i hi => (hp2 i (Finset.mem_filter.1 hi).2).1
  have trS : ∑ i ∈ S, w i * tr6 (quad (p i)) = ∑ i ∈ S, w i :=
    Finset.sum_congr rfl fun i hi => by rw [tr6_quad, hY1 _ (hpS i hi)]; ring
  have trT : ∑ i ∈ T, w i * tr6 (quad (p i)) = ∑ i ∈ T, w i :=
    Finset.sum_congr rfl fun i hi => by rw [tr6_quad, hZ1 _ (hpT i hi)]; ring
  have wST : ∑ i ∈ S, w i = ∑ i ∈ T, w i := by rw [← trS, ← trT, split]
  have wsum : ∑ i ∈ S, w i + ∑ i ∈ T, w i = 1 := by
    rw [← hw1]; exact Finset.sum_filter_add_sum_filter_not _ _ _
  have cardST : S.card + T.card ≤ 7 := by
    have : S.card + T.card = (Finset.univ : Finset ι).card :=
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι)) (fun i => q i ∈ quad '' Y)
    rw [Finset.card_univ] at this
    omega
  refine ⟨ι, S, T, p, fun i => 2 * w i, by omega, hpS, hpT, fun i => by linarith [hw i], ?_, ?_, ?_⟩
  · rw [← Finset.mul_sum]; linarith
  · rw [← Finset.mul_sum]; linarith
  · intro u v
    have := split (lf u v)
    simp only [lf_quad] at this
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [this]

lemma main_norm {g : E → ℝ} (hg : Nrm g) {d : ℝ} (hd : 0 < d) (h : ∀ x, g x ≤ ‖x‖ ∧ ‖x‖ ≤ d * g x)
    (hopt : ∀ (T' : E →L[ℝ] E) (r : ℝ), (∀ x, g x ≤ ‖T' x‖ ∧ ‖T' x‖ ≤ r * g x) → d ≤ r) :
    d ^ 2 ≤ 3 ∧ ∀ κ, 0 < κ → κ ≤ 1/10000 → 3 ≤ d ^ 2 * (1 + 3 * κ) →
      (∃ z : Fin 3 → E, (∀ i x, |⟪z i, x⟫| ≤ g x) ∧ ∀ t : Fin 3 → ℝ, ∃ q, g q ≤ 1 ∧
        (1 - 100 * κ) * ∑ i, |t i| ≤ |∑ i, t i * ⟪z i, q⟫|) ∨
      (∃ y : Fin 3 → E, (∀ i, g (y i) ≤ 1) ∧ ∀ t : Fin 3 → ℝ,
        (1 - 100 * κ) * ∑ i, |t i| ≤ g (∑ i, t i • y i)) := by
  set Y : Set E := {y | ‖y‖ = 1 ∧ d * g y = 1} with hYdef
  set Z : Set E := {z | ‖z‖ = 1 ∧ g z = 1} with hZdef
  have hY : IsCompact Y := by
    refine (isCompact_sphere (0 : E) 1).of_isClosed_subset ?_ fun y hy => mem_sphere_zero_iff_norm.2 hy.1
    exact (isClosed_eq continuous_norm continuous_const).inter
      (isClosed_eq (continuous_const.mul hg.cont) continuous_const)
  have hZ : IsCompact Z := by
    refine (isCompact_sphere (0 : E) 1).of_isClosed_subset ?_ fun y hy => mem_sphere_zero_iff_norm.2 hy.1
    exact (isClosed_eq continuous_norm continuous_const).inter (isClosed_eq hg.cont continuous_const)
  have cz : ∀ z ∈ Z, ∀ x, |⟪z, x⟫| ≤ g x := fun z hz x => contact hg (fun x => (h x).1) hz.1 hz.2 x
  have cyz : ∀ y ∈ Y, ∀ z ∈ Z, |d * ⟪z, y⟫| ≤ 1 := fun y hy z hz => by
    rw [abs_mul, abs_of_pos hd, ← hy.2]
    exact mul_le_mul_of_nonneg_left (cz z hz y) hd.le
  have A0 := ader hg hd h hopt
  obtain ⟨y0, z0, hy0, hy0', hz0, hz0', -⟩ := A0 0
  obtain ⟨ι, S, T, p, w, hcard, hpS, hpT, hw, hwS, hwT, hQ⟩ := decomp Y Z hY hZ (fun y hy => hy.1)
    (fun z hz => hz.1) fun A => by
      obtain ⟨y, z, h1, h2, h3, h4, h5⟩ := A0 A
      exact ⟨y, ⟨h1, h2⟩, z, ⟨h3, h4⟩, h5⟩
  rcases hcard with hc | hc
  · obtain ⟨a, μ, haY, hμ, hF⟩ := pad S hc p w Y hpS (fun i _ => hw i) y0 ⟨hy0, hy0'⟩
    obtain ⟨c1, c2⟩ := core T a μ p w (fun i => (haY i).1) hμ
      (by have := hF fun _ => 1; simpa [hwS] using this) (fun i _ => hw i) hwT
      (fun u v => by rw [← hQ, hF fun x => ⟪u, x⟫ * ⟪v, x⟫]) d hd
      (fun i j hj => by rw [real_inner_comm]; exact cyz _ (haY i) _ (hpT j hj))
    refine ⟨c1, fun κ h1 h2 h3 => Or.inr ⟨fun i => d • a i, fun i => ?_, fun t => ?_⟩⟩
    · rw [hg.smul, abs_of_pos hd, (haY i).2]
    · obtain ⟨j, hj, hj2⟩ := c2 κ h1 h2 h3 t
      refine hj2.trans ?_
      have := cz (p j) (hpT j hj) (∑ i, t i • d • a i)
      convert this using 2
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_right, inner_smul_right, real_inner_comm]
  · obtain ⟨a, μ, haY, hμ, hF⟩ := pad T hc p w Z hpT (fun i _ => hw i) z0 ⟨hz0, hz0'⟩
    obtain ⟨c1, c2⟩ := core S a μ p w (fun i => (haY i).1) hμ
      (by have := hF fun _ => 1; simpa [hwT] using this) (fun i _ => hw i) hwS
      (fun u v => by rw [hQ, hF fun x => ⟪u, x⟫ * ⟪v, x⟫]) d hd
      (fun i j hj => cyz _ (hpS j hj) _ (haY i))
    refine ⟨c1, fun κ h1 h2 h3 => Or.inl ⟨a, fun i => cz _ (haY i), fun t => ?_⟩⟩
    obtain ⟨j, hj, hj2⟩ := c2 κ h1 h2 h3 t
    refine ⟨d • p j, ?_, ?_⟩
    · rw [hg.smul, abs_of_pos hd, (hpS j hj).2]
    · simpa only [inner_smul_right] using hj2

/-! ### From norms back to bodies -/

/-- If `D ⊆ L K' ⊆ ρ D`, where `K' = {g' ≤ 1}` is a linear image of a translate of `K`, then `1 ≤ d_BM(K,D) ≤ ρ`. -/
lemma dBM_le {K D : Set E} {c : E} {g : E → ℝ} (hK : ∀ x, x ∈ K ↔ g (x - c) ≤ 1) (e L : E ≃ₗ[ℝ] E)
    {ρ : ℝ} (hρ : 0 < ρ) (hD : Bornology.IsBounded D) (hD2 : D.Nontrivial)
    (h1 : ∀ x ∈ D, g (e.symm (L.symm x)) ≤ 1) (h2 : ∀ x, g (e.symm x) ≤ 1 → ρ⁻¹ • L x ∈ D) :
    1 ≤ dBM K D ∧ dBM K D ≤ ρ := by
  have mem : ρ ∈ {r : ℝ | 0 < r ∧ ∃ (a : E ≃ᵃ[ℝ] E) (p : E),
      D ⊆ a '' K ∧ a '' K ⊆ AffineMap.homothety p r '' D} := by
    refine ⟨hρ, (AffineEquiv.constVAdd ℝ E (-c)).trans (e.trans L).toAffineEquiv, 0, ?_, ?_⟩
    · intro x hx
      refine ⟨c + e.symm (L.symm x), (hK _).2 (by simpa using h1 x hx), ?_⟩
      simp
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨ρ⁻¹ • L (e (x - c)), h2 _ (by simpa using (hK x).1 hx), ?_⟩
      simp [AffineMap.homothety_apply, smul_smul, hρ.ne', sub_eq_neg_add]
  constructor
  · refine le_csInf ⟨ρ, mem⟩ ?_
    rintro r ⟨hr, a, p, h3, h4⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hD2
    have hdiam : 0 < Metric.diam D :=
      (dist_pos.2 hxy).trans_le (Metric.dist_le_diam_of_mem hD hx hy)
    have : Metric.diam D ≤ r * Metric.diam D := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) fun u hu v hv => ?_
      obtain ⟨u', hu', rfl⟩ := h4 (h3 hu)
      obtain ⟨v', hv', rfl⟩ := h4 (h3 hv)
      have : dist (AffineMap.homothety p r u') (AffineMap.homothety p r v') = r * dist u' v' := by
        rw [dist_eq_norm, dist_eq_norm, AffineMap.homothety_apply, AffineMap.homothety_apply]
        simp only [vsub_eq_sub, vadd_eq_add, add_sub_add_right_eq_sub]
        rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr.le]
      rw [this]
      exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hD hu' hv') hr.le
    nlinarith
  · exact csInf_le ⟨0, fun r hr => hr.1.le⟩ mem

lemma coord_le_norm (x : E) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x i

lemma norm_sq3 (x : E) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner3]; ring

lemma cube_norm {x : E} (hx : x ∈ cube) : ‖x‖ ≤ Real.sqrt 3 := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [norm_sq3]
  have := fun i => sq_le_one_iff_abs_le_one (x i) |>.2 (hx i)
  linarith [this 0, this 1, this 2]

lemma octa_sub_cube : octahedron ⊆ cube := fun x hx i =>
  (Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans hx

lemma cube_bdd : Bornology.IsBounded cube :=
  (Metric.isBounded_closedBall (x := (0 : E)) (r := Real.sqrt 3)).subset fun _ hx =>
    mem_closedBall_zero_iff.2 (cube_norm hx)

lemma nontriv {D : Set E} (h : octahedron ⊆ D) : D.Nontrivial := by
  refine ⟨0, h (by simp [octahedron]), EuclideanSpace.single 0 1, h ?_, fun h => ?_⟩
  · simp [octahedron, Fin.sum_univ_three]
  · have := congrArg (fun x : E => x 0) h
    simp at this

lemma nrm_gauge {K : Set E} (hc : IsCompact K) (hv : Convex ℝ K) (h0 : (0 : E) ∈ interior K)
    (hs : ∀ x ∈ K, -x ∈ K) : Nrm (gauge K) ∧ ∀ x, x ∈ K ↔ gauge K x ≤ 1 := by
  have hn : K ∈ nhds (0 : E) := mem_interior_iff_mem_nhds.1 h0
  have ha : Absorbent ℝ K := absorbent_nhds_zero hn
  refine ⟨⟨continuous_gauge hv hn, gauge_add_le hv ha, fun t x => ?_, fun x hx => ?_⟩, fun x => ?_⟩
  · rcases le_total 0 t with h | h
    · rw [gauge_smul_of_nonneg h, abs_of_nonneg h, smul_eq_mul]
    · have : t • x = -((-t) • x) := by simp
      rw [this, gauge_neg hs, gauge_smul_of_nonneg (by linarith), abs_of_nonpos h, smul_eq_mul]
  · exact (gauge_pos ha ((NormedSpace.isVonNBounded_iff ℝ).2 hc.isBounded)).2 hx
  · rw [gauge_le_one_iff_mem_closure hv hn, hc.isClosed.closure_eq]

/-- every functional on `E` in terms of an injective triple of inner products -/
lemma triple_equiv (z : Fin 3 → E) (hz : ∀ x, (∀ i, ⟪z i, x⟫ = 0) → x = 0) :
    ∃ L : E ≃ₗ[ℝ] E, ∀ x i, L x i = ⟪z i, x⟫ := by
  let L0 : E →ₗ[ℝ] E :=
    { toFun := fun x => WithLp.toLp 2 fun i => ⟪z i, x⟫
      map_add' := fun x y => by ext i; simp [inner_add_right]
      map_smul' := fun r x => by ext i; simp [inner_smul_right] }
  have hL0 : ∀ x i, L0 x i = ⟪z i, x⟫ := fun x i => rfl
  have inj : Function.Injective L0 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact hz x fun i => by rw [← hL0, hx]; rfl
  exact ⟨LinearEquiv.ofInjectiveEndo L0 inj, fun x i => rfl⟩

lemma comb_equiv (y : Fin 3 → E) (hy : ∀ t : Fin 3 → ℝ, ∑ i, t i • y i = 0 → t = 0) :
    ∃ L : E ≃ₗ[ℝ] E, ∀ x, L x = ∑ i, x i • y i := by
  let L0 : E →ₗ[ℝ] E :=
    { toFun := fun x => ∑ i, x i • y i
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [mul_smul, Finset.smul_sum] }
  have inj : Function.Injective L0 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have := hy (fun i => x i) hx
    ext i
    exact congrFun this i
  exact ⟨LinearEquiv.ofInjectiveEndo L0 inj, fun x => rfl⟩

lemma nrm_convex {g : E → ℝ} (hg : Nrm g) (r : ℝ) : Convex ℝ {x | g x ≤ r} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at *
  calc g (a • x + b • y) ≤ a * g x + b * g y := by
        have := hg.add (a • x) (b • y)
        rwa [hg.smul, hg.smul, abs_of_nonneg ha, abs_of_nonneg hb] at this
    _ ≤ a * r + b * r := by gcongr
    _ = r := by rw [← add_mul, hab, one_mul]

lemma cube_case {g : E → ℝ} (hg : Nrm g) {η : ℝ} (hη : η < 1) (z : Fin 3 → E)
    (h1 : ∀ i x, |⟪z i, x⟫| ≤ g x)
    (h2 : ∀ t : Fin 3 → ℝ, ∃ q, g q ≤ 1 ∧ (1 - η) * ∑ i, |t i| ≤ |∑ i, t i * ⟪z i, q⟫|) :
    ∃ L : E ≃ₗ[ℝ] E, (∀ x ∈ cube, g (L.symm x) ≤ 1) ∧ ∀ x, g x ≤ 1 → ((1 - η)⁻¹)⁻¹ • L x ∈ cube := by
  have h1η : 0 < 1 - η := by linarith
  have indep : ∀ t : Fin 3 → ℝ, ∑ i, t i • z i = 0 → t = 0 := by
    intro t ht
    obtain ⟨q, -, hq⟩ := h2 t
    have : ∑ i, t i * ⟪z i, q⟫ = 0 := by
      have := congrArg (fun v : E => ⟪v, q⟫) ht
      simpa [sum_inner, inner_smul_left] using this
    rw [this, abs_zero] at hq
    have hs : ∑ i, |t i| ≤ 0 := by
      by_contra hcon
      have := mul_pos h1η (not_le.1 hcon)
      linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (t i)).1
      (le_antisymm hs (Finset.sum_nonneg fun i _ => abs_nonneg (t i)))
    funext i
    exact abs_eq_zero.1 (this i (Finset.mem_univ i))
  obtain ⟨M, hM⟩ := comb_equiv z indep
  obtain ⟨L, hL⟩ := triple_equiv z fun x hx => by
    obtain ⟨w, rfl⟩ := M.surjective x
    have : ⟪M w, M w⟫ = 0 := by
      nth_rw 1 [hM w]
      rw [sum_inner]
      exact Finset.sum_eq_zero fun i _ => by rw [inner_smul_left, hx i, mul_zero]
    exact inner_self_eq_zero.1 this
  have inc : ∀ x, (∀ i, |⟪z i, x⟫| ≤ 1 - η) → g x ≤ 1 := by
    intro x hx
    by_contra hcon
    obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point (nrm_convex hg 1)
      (isClosed_le hg.cont continuous_const) (show x ∉ {x | g x ≤ 1} from hcon)
    obtain ⟨w, hw⟩ := M.surjective ((InnerProductSpace.toDual ℝ E).symm f)
    have hfv : ∀ v, f v = ∑ i, w i * ⟪z i, v⟫ := by
      intro v
      rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := v) (y := f), ← hw, hM, sum_inner]
      exact Finset.sum_congr rfl fun i _ => by rw [inner_smul_left]; rfl
    obtain ⟨q, hq, hq2⟩ := h2 fun i => w i
    rw [← hfv] at hq2
    have b1 := hf q hq
    have b2 := hf (-q) (by simpa [hg.neg] using hq)
    rw [map_neg] at b2
    have b3 : |f q| < u := abs_lt.2 ⟨by linarith, b1⟩
    have b4 : f x ≤ (1 - η) * ∑ i, |w i| := by
      rw [hfv, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      calc w i * ⟪z i, x⟫ ≤ |w i * ⟪z i, x⟫| := le_abs_self _
        _ = |w i| * |⟪z i, x⟫| := abs_mul _ _
        _ ≤ |w i| * (1 - η) := mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)
        _ = _ := mul_comm _ _
    linarith
  refine ⟨L.trans (LinearEquiv.smulOfNeZero ℝ E (1 - η)⁻¹ (inv_ne_zero h1η.ne')), ?_, ?_⟩
  · intro x hx
    apply inc
    intro i
    obtain ⟨v, rfl⟩ := (L.trans (LinearEquiv.smulOfNeZero ℝ E (1 - η)⁻¹ (inv_ne_zero h1η.ne'))).surjective x
    rw [LinearEquiv.symm_apply_apply]
    have := hx i
    simp only [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, PiLp.smul_apply, hL,
      smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 h1η)] at this
    rwa [inv_mul_le_iff₀ h1η, mul_one] at this
  · intro x hx i
    simp only [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, inv_inv, smul_smul,
      mul_inv_cancel₀ h1η.ne', one_smul, hL]
    exact (h1 i x).trans hx

lemma octa_case {g : E → ℝ} (hg : Nrm g) {η : ℝ} (hη : η < 1) (y : Fin 3 → E)
    (h1 : ∀ i, g (y i) ≤ 1)
    (h2 : ∀ t : Fin 3 → ℝ, (1 - η) * ∑ i, |t i| ≤ g (∑ i, t i • y i)) :
    ∃ L : E ≃ₗ[ℝ] E, (∀ x ∈ octahedron, g (L.symm x) ≤ 1) ∧
      ∀ x, g x ≤ 1 → ((1 - η)⁻¹)⁻¹ • L x ∈ octahedron := by
  have h1η : 0 < 1 - η := by linarith
  have indep : ∀ t : Fin 3 → ℝ, ∑ i, t i • y i = 0 → t = 0 := by
    intro t ht
    have hq := h2 t
    rw [ht, hg.zero] at hq
    have hs : ∑ i, |t i| ≤ 0 := by
      by_contra hcon
      have := mul_pos h1η (not_le.1 hcon)
      linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (t i)).1
      (le_antisymm hs (Finset.sum_nonneg fun i _ => abs_nonneg (t i)))
    funext i
    exact abs_eq_zero.1 (this i (Finset.mem_univ i))
  obtain ⟨M, hM⟩ := comb_equiv y indep
  refine ⟨M.symm, fun x hx => ?_, fun x hx => ?_⟩
  · rw [LinearEquiv.symm_symm, hM, Fin.sum_univ_three]
    have hx' : |x 0| + |x 1| + |x 2| ≤ 1 := by
      have : ∑ i, |x i| ≤ 1 := hx
      rwa [Fin.sum_univ_three] at this
    have a1 := hg.add (x 0 • y 0 + x 1 • y 1) (x 2 • y 2)
    have a2 := hg.add (x 0 • y 0) (x 1 • y 1)
    rw [hg.smul] at a1 a2
    rw [hg.smul] at a2
    have m : ∀ i, |x i| * g (y i) ≤ |x i| := fun i => by
      simpa using mul_le_mul_of_nonneg_left (h1 i) (abs_nonneg (x i))
    linarith [m 0, m 1, m 2]
  · obtain ⟨w, rfl⟩ := M.surjective x
    have := h2 fun i => w i
    rw [← hM] at this
    change ∑ i, |(((1 - η)⁻¹)⁻¹ • M.symm (M w)) i| ≤ 1
    simp only [inv_inv, LinearEquiv.symm_apply_apply, PiLp.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos h1η, ← Finset.mul_sum]
    exact this.trans hx

/-- Problem 50 has a positive answer, with a linear rate. -/
theorem solution : Statement := by
  refine ⟨50000, fun ε hε K ⟨hKc, hKv, hKi⟩ ⟨c, hKs⟩ hK => ?_⟩
  -- translate the centre to the origin
  set K0 : Set E := (fun x => x + c) ⁻¹' K with hK0
  have c0 : IsCompact K0 := (Homeomorph.addRight c).isCompact_preimage.2 hKc
  have v0 : Convex ℝ K0 := hKv.translate_preimage_left c
  have s0 : ∀ x ∈ K0, -x ∈ K0 := by
    intro x hx
    have := hKs _ hx
    have e : (2 : ℝ) • c - (x + c) = -x + c := by rw [two_smul]; abel
    rw [e] at this
    exact this
  have i0 : (0 : E) ∈ interior K0 := by
    obtain ⟨x, hx⟩ := hKi
    have hx1 : x - c ∈ interior K0 := by
      change x - c ∈ interior ((Homeomorph.addRight c) ⁻¹' K)
      rw [← (Homeomorph.addRight c).preimage_interior]
      simpa using hx
    have hx2 : -(x - c) ∈ K0 := s0 _ (interior_subset hx1)
    have := v0.combo_interior_self_mem_interior hx1 hx2 (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    convert this using 1
    rw [smul_neg, add_neg_cancel]
  obtain ⟨hg0, hmem⟩ := nrm_gauge c0 v0 i0 s0
  have hKg : ∀ x, x ∈ K ↔ gauge K0 (x - c) ≤ 1 := fun x => by
    rw [← hmem]; simp [hK0]
  obtain ⟨T, d, hT, hopt⟩ := exists_opt hg0
  have Tinj : Function.Injective T.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    have h1 := hg0.pos x hne
    have h2 := (hT x).1
    have : T x = 0 := hx
    rw [this, norm_zero] at h2
    linarith
  set e : E ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveEndo T.toLinearMap Tinj with he
  have heT : ∀ x, e x = T x := fun x => rfl
  set g : E → ℝ := fun x => gauge K0 (e.symm x) with hgdef
  have ecs : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  have hg : Nrm g := by
    refine ⟨hg0.cont.comp ecs, fun x y => ?_, fun t x => ?_, fun x hx => ?_⟩
    · simp only [hgdef, map_add]; exact hg0.add _ _
    · simp only [hgdef, map_smul]; exact hg0.smul _ _
    · exact hg0.pos _ (by simpa using hx)
  have hpos : ∀ x, g x ≤ ‖x‖ ∧ ‖x‖ ≤ d * g x := fun x => by
    have := hT (e.symm x)
    rwa [← heT, LinearEquiv.apply_symm_apply] at this
  have hoptg : ∀ (T' : E →L[ℝ] E) (r : ℝ), (∀ x, g x ≤ ‖T' x‖ ∧ ‖T' x‖ ≤ r * g x) → d ≤ r := by
    intro T' r h
    refine hopt (T'.comp T) r fun x => ?_
    have := h (T x)
    simp only [hgdef, ← heT, LinearEquiv.symm_apply_apply] at this
    simpa [← heT] using this
  have hd1 : 1 ≤ d := by
    obtain ⟨u, hu⟩ := sphere_ne
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    have h1 := hg.pos u hu0
    have h2 := (hpos u).1.trans (hpos u).2
    by_contra hcon
    nlinarith
  have hd0 : 0 < d := by linarith
  obtain ⟨hd3, hstab⟩ := main_norm hg hd0 hpos hoptg
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s3' : 0 < Real.sqrt 3 := by positivity
  have s32 : Real.sqrt 3 ≤ 2 := by nlinarith
  have hds : d ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le hd3
  -- the distance to the ball is at most `d`
  have hball : dBM K ball3 ≤ d := by
    have bb : Bornology.IsBounded ball3 :=
      (Metric.isBounded_closedBall (x := (0 : E)) (r := 1)).subset fun _ hx =>
        mem_closedBall_zero_iff.2 hx
    have bn : ball3.Nontrivial := by
      refine ⟨0, by simp [ball3], EuclideanSpace.single 0 1, by simp [ball3], fun h => ?_⟩
      have := congrArg (fun x : E => x 0) h
      simp at this
    refine (dBM_le hKg e (LinearEquiv.refl ℝ E) hd0 bb bn (fun x hx => ?_) fun x hx => ?_).2
    · exact (hpos x).1.trans hx
    · change ‖d⁻¹ • x‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hd0).le, inv_mul_le_iff₀ hd0]
      have : g x ≤ 1 := hx
      nlinarith [(hpos x).2]
  have hlow : Real.sqrt 3 - ε ≤ d := hK.trans hball
  -- crude bounds, valid for all `K`
  have crude : ∀ D : Set E, octahedron ⊆ D → D ⊆ cube → 1 ≤ dBM K D ∧ dBM K D ≤ 6 := by
    intro D hD1 hD2
    refine dBM_le hKg e (LinearEquiv.smulOfNeZero ℝ E (Real.sqrt 3) s3'.ne') (by norm_num)
      (cube_bdd.subset hD2) (nontriv hD1) (fun x hx => ?_) fun x hx => ?_
    · refine (hpos _).1.trans ?_
      obtain ⟨v, rfl⟩ := (LinearEquiv.smulOfNeZero ℝ E (Real.sqrt 3) s3'.ne').surjective x
      rw [LinearEquiv.symm_apply_apply]
      have := cube_norm (hD2 hx)
      rw [LinearEquiv.smulOfNeZero_apply, norm_smul, Real.norm_of_nonneg s3'.le] at this
      nlinarith
    · apply hD1
      have hx1 : g x ≤ 1 := hx
      have hx2 : ‖x‖ ≤ Real.sqrt 3 := by nlinarith [(hpos x).2]
      change ∑ i, |((6 : ℝ)⁻¹ • (LinearEquiv.smulOfNeZero ℝ E (Real.sqrt 3) s3'.ne') x) i| ≤ 1
      simp only [LinearEquiv.smulOfNeZero_apply, PiLp.smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos s3', ← Finset.mul_sum]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 6⁻¹)]
      have hs : ∑ i, |x i| ≤ 3 := by
        rw [Fin.sum_univ_three]
        have h2 : ‖x‖ ^ 2 ≤ 3 := by rw [← s3]; exact pow_le_pow_left₀ (norm_nonneg x) hx2 2
        rw [norm_sq3, ← sq_abs (x 0), ← sq_abs (x 1), ← sq_abs (x 2)] at h2
        nlinarith [sq_nonneg (|x 0| - 1), sq_nonneg (|x 1| - 1), sq_nonneg (|x 2| - 1)]
      have hs0 : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      nlinarith
  obtain ⟨o1, o2⟩ := crude octahedron subset_rfl octa_sub_cube
  obtain ⟨q1, q2⟩ := crude cube octa_sub_cube subset_rfl
  have hmin1 : 1 ≤ min (dBM K octahedron) (dBM K cube) := le_min o1 q1
  rw [abs_of_nonneg (by linarith)]
  rcases le_or_gt ε (1/10000) with hs | hs
  · have hd4 : 3 ≤ d ^ 2 * (1 + 3 * ε) := by
      have h1 : (Real.sqrt 3 - ε) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by nlinarith) hlow 2
      have h2 : 3 - 4 * ε ≤ d ^ 2 := by nlinarith
      nlinarith
    have hη : 100 * ε < 1 := by linarith
    have hη0 : 0 < 1 - 100 * ε := by linarith
    have hρ : (1 - 100 * ε)⁻¹ ≤ 1 + 200 * ε := by
      rw [inv_le_iff_one_le_mul₀ hη0]; nlinarith
    rcases hstab ε hε hs hd4 with ⟨z, hz1, hz2⟩ | ⟨y, hy1, hy2⟩
    · obtain ⟨L, hL1, hL2⟩ := cube_case hg hη z hz1 hz2
      have := (dBM_le hKg e L (inv_pos.2 hη0) cube_bdd (nontriv octa_sub_cube) hL1 hL2).2
      have := min_le_right (dBM K octahedron) (dBM K cube)
      linarith
    · obtain ⟨L, hL1, hL2⟩ := octa_case hg hη y hy1 hy2
      have := (dBM_le hKg e L (inv_pos.2 hη0) (cube_bdd.subset octa_sub_cube)
        (nontriv subset_rfl) hL1 hL2).2
      have := min_le_left (dBM K octahedron) (dBM K cube)
      linarith
  · have := min_le_right (dBM K octahedron) (dBM K cube)
    linarith

end Swarm
