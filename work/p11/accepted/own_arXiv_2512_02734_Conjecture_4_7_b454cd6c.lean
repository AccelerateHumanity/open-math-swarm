import Mathlib

namespace Swarm

open Finset

/-- `P` is an `m × n` biquadratic form: `P(x,y) = ∑ a i j k l * x i * y j * x k * y l`
for some real coefficients `a`. -/
def IsBiquadraticForm {m n : ℕ} (P : (Fin m → ℝ) → (Fin n → ℝ) → ℝ) : Prop :=
  ∃ a : Fin m → Fin n → Fin m → Fin n → ℝ, ∀ x y,
    P x y = ∑ i, ∑ j, ∑ k, ∑ l, a i j k l * x i * y j * x k * y l

/-- `P` is symmetric (Definition 4.1 of the paper): it is invariant under every permutation of the
`x`-variables and, separately, under every permutation of the `y`-variables. -/
def IsSymmetricForm {m n : ℕ} (P : (Fin m → ℝ) → (Fin n → ℝ) → ℝ) : Prop :=
  (∀ (σ : Equiv.Perm (Fin m)) x y, P (fun i => x (σ i)) y = P x y) ∧
  (∀ (τ : Equiv.Perm (Fin n)) x y, P x (fun j => y (τ j)) = P x y)

/-- `P` is positive semidefinite: `P(x,y) ≥ 0` for all real `x`, `y`. -/
def IsPSDForm {m n : ℕ} (P : (Fin m → ℝ) → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x y, 0 ≤ P x y

/-- `P` is a sum of `r` squares of bilinear forms in `(x, y)`. -/
def IsSumOfSquares {m n : ℕ} (P : (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (r : ℕ) : Prop :=
  ∃ f : Fin r → ((Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ), ∀ x y, P x y = ∑ p, (f p x y) ^ 2

/-- Conjecture 4.7 of "Sum of Squares Decompositions for Structured Biquadratic Forms"
(arXiv:2512.02734): a `3 × 3` symmetric PSD biquadratic form can always be expressed as the sum of
at most five squares of bilinear forms. -/
def Statement : Prop :=
  ∀ P : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ,
    IsBiquadraticForm P → IsSymmetricForm P → IsPSDForm P →
      ∃ r : ℕ, r ≤ 5 ∧ IsSumOfSquares P r

/-- The counterexample `|x|² |y|² - (1/9) (∑ x)² (∑ y)²`. -/
noncomputable def Q (x y : Fin 3 → ℝ) : ℝ :=
  (∑ i, x i ^ 2) * (∑ j, y j ^ 2) - (1 / 9) * (∑ i, x i) ^ 2 * (∑ j, y j) ^ 2

lemma Q_biquadratic : IsBiquadraticForm Q := by
  refine ⟨fun i j k l => (if i = k ∧ j = l then 1 else 0) - 1 / 9, fun x y => ?_⟩
  simp [Q, Fin.sum_univ_three]
  ring

lemma Q_symmetric : IsSymmetricForm Q := by
  constructor
  · intro σ x y
    simp only [Q]
    rw [Equiv.sum_comp σ (fun i => x i ^ 2), Equiv.sum_comp σ x]
  · intro τ x y
    simp only [Q]
    rw [Equiv.sum_comp τ (fun i => y i ^ 2), Equiv.sum_comp τ y]

lemma cs3 (x : Fin 3 → ℝ) : (∑ i, x i) ^ 2 ≤ 3 * ∑ i, x i ^ 2 := by
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 2)]

lemma Q_psd : IsPSDForm Q := by
  intro x y
  have h := mul_le_mul (cs3 x) (cs3 y) (sq_nonneg _) (by positivity)
  simp only [Q]
  nlinarith [h]

/-- The final algebraic contradiction. -/
lemma algebra_core (p q p' q' r r' s s' : ℝ)
    (h1 : q * q' + r * r' = 0) (h2 : p * p' + r * s = 0) (h3 : p * p' + r' * s' = 0)
    (h4 : q * q' + s * s' = 0) (h5 : r * s' + r' * s = 0)
    (n1 : p ^ 2 + q ^ 2 + r ^ 2 = 1) (n2 : p ^ 2 + q' ^ 2 + r' ^ 2 = 1)
    (n3 : p' ^ 2 + q ^ 2 + s ^ 2 = 1) (n4 : p' ^ 2 + q' ^ 2 + s' ^ 2 = 1) : False := by
  have e1 : s * (s' ^ 2 + r' ^ 2) = 0 := by linear_combination (-s') * h1 + s' * h4 + r' * h5
  have key : r * r' = 0 ∧ r * s = 0 ∧ r' * s = 0 ∧ r' * s' = 0 ∧ r * s' = 0 ∧ s * s' = 0 := by
    rcases mul_eq_zero.1 e1 with h | h
    · subst h
      refine ⟨by linarith, by ring, by ring, by linarith, by linarith, by ring⟩
    · have a : s' = 0 := by nlinarith [sq_nonneg s', sq_nonneg r']
      have b : r' = 0 := by nlinarith [sq_nonneg s', sq_nonneg r']
      subst a; subst b
      refine ⟨by ring, by linarith, by ring, by ring, by ring, by ring⟩
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key
  have hq : q * q' = 0 := by linarith
  have hp : p * p' = 0 := by linarith
  rcases mul_eq_zero.1 hq with a | a <;> rcases mul_eq_zero.1 hp with b | b <;>
    subst a <;> subst b
  · have : r ≠ 0 := by rintro rfl; norm_num at n1
    have a1 : r' = 0 := by simpa [this] using k1
    have a2 : s = 0 := by simpa [this] using k2
    subst a1; subst a2
    nlinarith [sq_nonneg s']
  · have : s ≠ 0 := by rintro rfl; norm_num at n3
    have a1 : r = 0 := by simpa [this] using k2
    have a2 : s' = 0 := by simpa [this] using k6
    subst a1; subst a2
    nlinarith [sq_nonneg r']
  · have : r' ≠ 0 := by rintro rfl; norm_num at n2
    have a1 : r = 0 := by simpa [this] using k1
    have a2 : s' = 0 := by simpa [this] using k4
    subst a1; subst a2
    nlinarith [sq_nonneg s]
  · have : s' ≠ 0 := by rintro rfl; norm_num at n4
    have a1 : r' = 0 := by simpa [this] using k4
    have a2 : s = 0 := by simpa [this] using k6
    subst a1; subst a2
    nlinarith [sq_nonneg r]

/-- There are no nine vectors `c i j` in `ℝ⁵` with `c 0 0 = 0`, the other eight of unit length,
and satisfying the orthogonality relations of `|x|² |y|² - x₀² y₀²`. -/
lemma no_vectors (c : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 5))
    (h00 : c 0 0 = 0)
    (hn : ∀ i j, ¬ (i = 0 ∧ j = 0) → inner ℝ (c i j) (c i j) = (1 : ℝ))
    (hr : ∀ i j l, j ≠ l → inner ℝ (c i j) (c i l) = (0 : ℝ))
    (hc : ∀ i k j, i ≠ k → inner ℝ (c i j) (c k j) = (0 : ℝ))
    (hx : ∀ i k j l, i ≠ k → j ≠ l →
      inner ℝ (c i j) (c k l) + inner ℝ (c i l) (c k j) = (0 : ℝ)) : False := by
  have z : ∀ j k : Fin 3, j ≠ 0 → k ≠ 0 → inner ℝ (c 0 j) (c k 0) = (0 : ℝ) := by
    intro j k hj hk
    have := hx 0 k j 0 (Ne.symm hk) hj
    simpa [h00] using this
  let v : Fin 5 → EuclideanSpace ℝ (Fin 5) := ![c 0 1, c 0 2, c 1 0, c 2 0, 0]
  let S : Set (Fin 5) := {i | i ≠ 4}
  have hv : Orthonormal ℝ (S.domRestrict v) := by
    have nn : ∀ i j, ¬ (i = 0 ∧ j = 0) → ‖c i j‖ = 1 := by
      intro i j h
      have h1 := hn i j h
      rw [real_inner_self_eq_norm_sq] at h1
      nlinarith [norm_nonneg (c i j)]
    have z' : ∀ j k : Fin 3, j ≠ 0 → k ≠ 0 → inner ℝ (c k 0) (c 0 j) = (0 : ℝ) := by
      intro j k hj hk
      rw [real_inner_comm]; exact z j k hj hk
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact nn 0 1 (by decide)
      · exact nn 0 2 (by decide)
      · exact nn 1 0 (by decide)
      · exact nn 2 0 (by decide)
      · exact absurd rfl hi
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      fin_cases i
      · fin_cases j
        · exact absurd rfl hij
        · exact hr 0 1 2 (by decide)
        · exact z 1 1 (by decide) (by decide)
        · exact z 1 2 (by decide) (by decide)
        · exact absurd rfl hj
      · fin_cases j
        · exact hr 0 2 1 (by decide)
        · exact absurd rfl hij
        · exact z 2 1 (by decide) (by decide)
        · exact z 2 2 (by decide) (by decide)
        · exact absurd rfl hj
      · fin_cases j
        · exact z' 1 1 (by decide) (by decide)
        · exact z' 2 1 (by decide) (by decide)
        · exact absurd rfl hij
        · exact hc 1 2 0 (by decide)
        · exact absurd rfl hj
      · fin_cases j
        · exact z' 1 2 (by decide) (by decide)
        · exact z' 2 2 (by decide) (by decide)
        · exact hc 2 1 0 (by decide)
        · exact absurd rfl hij
        · exact absurd rfl hj
      · fin_cases j
        · exact absurd rfl hi
        · exact absurd rfl hi
        · exact absurd rfl hi
        · exact absurd rfl hi
        · exact absurd rfl hi
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have b0 : b 0 = c 0 1 := hb 0 (by simp [S])
  have b1 : b 1 = c 0 2 := hb 1 (by simp [S])
  have b2 : b 2 = c 1 0 := hb 2 (by simp [S])
  have b3 : b 3 = c 2 0 := hb 3 (by simp [S])
  have ex : ∀ u w : EuclideanSpace ℝ (Fin 5), inner ℝ u w =
      inner ℝ (c 0 1) u * inner ℝ (c 0 1) w + inner ℝ (c 0 2) u * inner ℝ (c 0 2) w
      + inner ℝ (c 1 0) u * inner ℝ (c 1 0) w + inner ℝ (c 2 0) u * inner ℝ (c 2 0) w
      + inner ℝ (b 4) u * inner ℝ (b 4) w := by
    intro u w
    rw [← b.sum_inner_mul_inner u w, Fin.sum_univ_five, b0, b1, b2, b3]
    simp only [real_inner_comm u]
  -- vanishing coordinates
  have a11 := hc 0 1 1 (by decide)
  have a12 := hr 1 0 1 (by decide)
  have a21 := hc 0 1 2 (by decide)
  have a22 := hr 1 0 2 (by decide)
  have a31 := hc 0 2 1 (by decide)
  have a32 := hr 2 0 1 (by decide)
  have a41 := hc 0 2 2 (by decide)
  have a42 := hr 2 0 2 (by decide)
  -- mixed relations
  have m1 := hx 0 1 1 2 (by decide) (by decide)
  have m2 := hx 0 2 1 2 (by decide) (by decide)
  have m3 := hx 1 2 0 1 (by decide) (by decide)
  have m4 := hx 1 2 0 2 (by decide) (by decide)
  rw [real_inner_comm (c 2 0) (c 1 1)] at m3
  rw [real_inner_comm (c 2 0) (c 1 2)] at m4
  have n1 := hn 1 1 (by decide)
  have n2 := hn 1 2 (by decide)
  have n3 := hn 2 1 (by decide)
  have n4 := hn 2 2 (by decide)
  have o1 := hr 1 1 2 (by decide)
  have o2 := hc 1 2 1 (by decide)
  have o3 := hc 1 2 2 (by decide)
  have o4 := hr 2 1 2 (by decide)
  have o5 := hx 1 2 1 2 (by decide) (by decide)
  rw [ex] at n1 n2 n3 n4 o1 o2 o3 o4
  rw [ex (c 1 1), ex (c 1 2)] at o5
  have m1' : inner ℝ (c 0 1) (c 1 2) = -(inner ℝ (c 0 2) (c 1 1) : ℝ) := by linarith
  have m2' : inner ℝ (c 0 1) (c 2 2) = -(inner ℝ (c 0 2) (c 2 1) : ℝ) := by linarith
  have m3' : inner ℝ (c 1 0) (c 2 1) = -(inner ℝ (c 2 0) (c 1 1) : ℝ) := by linarith
  have m4' : inner ℝ (c 1 0) (c 2 2) = -(inner ℝ (c 2 0) (c 1 2) : ℝ) := by linarith
  rw [a11, a12] at n1
  rw [a21, a22, m1'] at n2
  rw [a31, a32, m3'] at n3
  rw [a41, a42, m2', m4'] at n4
  rw [a11, a12, a21, a22] at o1
  rw [a11, a12, a31, a32] at o2
  rw [a21, a22, a41, a42, m1', m2'] at o3
  rw [a31, a32, a41, a42, m3', m4'] at o4
  rw [a11, a12, a21, a22, a31, a32, a41, a42] at o5
  exact algebra_core (inner ℝ (c 0 2) (c 1 1)) (inner ℝ (c 2 0) (c 1 1))
    (inner ℝ (c 0 2) (c 2 1)) (inner ℝ (c 2 0) (c 1 2))
    (inner ℝ (b 4) (c 1 1)) (inner ℝ (b 4) (c 1 2)) (inner ℝ (b 4) (c 2 1)) (inner ℝ (b 4) (c 2 2))
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)

/-- An orthonormal basis of `ℝ³` whose first vector is `(1,1,1)/√3`. -/
lemma exists_basis : ∃ w : Fin 3 → Fin 3 → ℝ,
    (∀ i j, ∑ k, w i k * w j k = if i = j then 1 else 0) ∧
    (∑ k, w 0 k) ^ 2 = 3 ∧ (∑ k, w 1 k) = 0 ∧ (∑ k, w 2 k) = 0 := by
  have h3 : (√3)⁻¹ * (√3)⁻¹ = (1 / 3 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h2 : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h6 : (√6)⁻¹ * (√6)⁻¹ = (1 / 6 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  generalize (√3)⁻¹ = α at h3
  generalize (√2)⁻¹ = β at h2
  generalize (√6)⁻¹ = γ at h6
  refine ⟨![![α, α, α], ![β, -β, 0], ![γ, γ, -2 * γ]], ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] <;> nlinarith
  · simp [Fin.sum_univ_three]; nlinarith
  · simp [Fin.sum_univ_three]
  · simp [Fin.sum_univ_three]; ring

/-- `Q` is not a sum of five squares of bilinear forms. -/
lemma Q_not_five : ¬ IsSumOfSquares Q 5 := by
  rintro ⟨f, hf⟩
  obtain ⟨w, hw, s0, s1, s2⟩ := exists_basis
  -- polarised identities
  have pol1 : ∀ x y y', ∑ p, f p x y * f p x y' =
      (∑ i, x i * x i) * (∑ j, y j * y' j) - (1 / 9) * (∑ i, x i) ^ 2 * ((∑ j, y j) * ∑ j, y' j) := by
    intro x y y'
    have e1 := hf x (y + y')
    have e2 := hf x y
    have e3 := hf x y'
    simp only [Q, map_add, Pi.add_apply, Fin.sum_univ_five,
      Fin.sum_univ_three] at e1 e2 e3 ⊢
    linear_combination (-1 / 2) * e1 + (1 / 2) * e2 + (1 / 2) * e3
  have pol2 : ∀ x x' y, ∑ p, f p x y * f p x' y =
      (∑ i, x i * x' i) * (∑ j, y j * y j) - (1 / 9) * ((∑ i, x i) * ∑ i, x' i) * (∑ j, y j) ^ 2 := by
    intro x x' y
    have e1 := hf (x + x') y
    have e2 := hf x y
    have e3 := hf x' y
    simp only [Q, map_add, LinearMap.add_apply, Pi.add_apply, Fin.sum_univ_five,
      Fin.sum_univ_three] at e1 e2 e3 ⊢
    linear_combination (-1 / 2) * e1 + (1 / 2) * e2 + (1 / 2) * e3
  have pol3 : ∀ x x' y y', ∑ p, f p x y * f p x' y' + ∑ p, f p x y' * f p x' y =
      2 * (∑ i, x i * x' i) * (∑ j, y j * y' j)
        - (2 / 9) * ((∑ i, x i) * ∑ i, x' i) * ((∑ j, y j) * ∑ j, y' j) := by
    intro x x' y y'
    have e1 := pol2 x x' (y + y')
    have e2 := pol2 x x' y
    have e3 := pol2 x x' y'
    simp only [map_add, Pi.add_apply, Fin.sum_univ_five,
      Fin.sum_univ_three] at e1 e2 e3 ⊢
    linear_combination e1 - e2 - e3
  have sz : ∀ i, i ≠ 0 → ∑ k, w i k = 0 := by
    intro i hi
    fin_cases i
    · exact absurd rfl hi
    · exact s1
    · exact s2
  have spair : ∀ i j, i ≠ j → (∑ k, w i k) * ∑ k, w j k = 0 := by
    intro i j hij
    by_cases h : i = 0
    · rw [sz j (fun h' => hij (h.trans h'.symm)), mul_zero]
    · rw [sz i h, zero_mul]
  let c : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 5) := fun i j => WithLp.toLp 2 (fun p => f p (w i) (w j))
  have ic : ∀ i j k l, inner ℝ (c i j) (c k l) = ∑ p, f p (w i) (w j) * f p (w k) (w l) := by
    intro i j k l
    simp [c, PiLp.inner_apply, mul_comm]
  refine no_vectors c ?_ ?_ ?_ ?_ ?_
  · have h : inner ℝ (c 0 0) (c 0 0) = (0 : ℝ) := by
      rw [ic, pol1, hw, ← pow_two (∑ k, w 0 k), s0]; norm_num
    exact inner_self_eq_zero.1 h
  · intro i j hij
    rw [ic, pol1, hw, hw]
    by_cases h : i = 0
    · have hj : j ≠ 0 := fun h' => hij ⟨h, h'⟩
      rw [sz j hj]; simp
    · rw [sz i h]; simp
  · intro i j l hjl
    rw [ic, pol1, hw, hw, spair j l hjl]; simp [hjl]
  · intro i k j hik
    rw [ic, pol2, hw, hw, spair i k hik]; simp [hik]
  · intro i k j l hik hjl
    rw [ic, ic, pol3, hw, hw, spair i k hik]; simp [hik]

lemma pad (P : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (r : ℕ) (hr : r ≤ 5) (h : IsSumOfSquares P r) :
    IsSumOfSquares P 5 := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun p => if h : p.1 < r then f ⟨p.1, h⟩ else 0, fun x y => ?_⟩
  rw [hf]
  interval_cases r <;> simp [Fin.sum_univ_succ]

/-- The conjecture is false: `|x|² |y|² - (1/9) (∑ x)² (∑ y)²` is a counterexample. -/
theorem solution : ¬ Statement := by
  intro h
  obtain ⟨r, hr, hs⟩ := h Q Q_biquadratic Q_symmetric Q_psd
  exact Q_not_five (pad Q r hr hs)

end Swarm
