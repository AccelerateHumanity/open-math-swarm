import Mathlib

namespace Swarm

open Finset

/-- An `m × n` real biquadratic tensor `A = (a_{ijkl})`, with `i, k ∈ [m]` and `j, l ∈ [n]`;
the entry `a_{ijkl}` is `A i j k l`. -/
abbrev BQ (m n : ℕ) : Type := Fin m → Fin n → Fin m → Fin n → ℝ

/-- `A` is symmetric: `a_{ijkl} = a_{kjil} = a_{klij}` for all indices. -/
def IsSymmetric {m n : ℕ} (A : BQ m n) : Prop :=
  ∀ i j k l, A i j k l = A k j i l ∧ A k j i l = A k l i j

/-- The biquadratic form `P(x, y) = ∑ a_{ijkl} x_i x_k y_j y_l` of a biquadratic tensor. -/
def form {m n : ℕ} (A : BQ m n) (x : Fin m → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, A i j k l * x i * x k * y j * y l

/-- `A` is an SOS tensor: its biquadratic form is a finite sum of squares of bilinear forms
`∑ c_{ij} x_i y_j`. -/
def IsSOS {m n : ℕ} (A : BQ m n) : Prop :=
  ∃ (N : ℕ) (c : Fin N → Fin m → Fin n → ℝ), ∀ (x : Fin m → ℝ) (y : Fin n → ℝ),
    form A x y = ∑ r, (∑ i, ∑ j, c r i j * x i * y j) ^ 2

/-- `lam` is an M-eigenvalue of `A`: there are `x`, `y` with `‖x‖₂ = ‖y‖₂ = 1` such that
`∑_{k,j,l} a_{ijkl} y_j x_k y_l = lam x_i` for all `i` and
`∑_{i,k,l} a_{ijkl} x_i x_k y_l = lam y_j` for all `j`. -/
def IsMEigenvalue {m n : ℕ} (A : BQ m n) (lam : ℝ) : Prop :=
  ∃ (x : Fin m → ℝ) (y : Fin n → ℝ), ∑ i, x i ^ 2 = 1 ∧ ∑ j, y j ^ 2 = 1 ∧
    (∀ i, ∑ k, ∑ j, ∑ l, A i j k l * y j * x k * y l = lam * x i) ∧
    (∀ j, ∑ i, ∑ k, ∑ l, A i j k l * x i * x k * y l = lam * y j)

/-- The M-identity tensor: `I_{ijkl} = 1` if `i = k` and `j = l`, and `0` otherwise. -/
def MIdentity (m n : ℕ) : BQ m n := fun i j k l => if i = k ∧ j = l then 1 else 0

/-- `A` is a Z-biquadratic tensor: every off-diagonal entry (every entry that is not of the
form `a_{ijij}`) is nonpositive. -/
def IsZ {m n : ℕ} (A : BQ m n) : Prop :=
  ∀ i j k l, ¬(i = k ∧ j = l) → A i j k l ≤ 0

/-- `A` is an M-biquadratic tensor: it is a Z-biquadratic tensor, written as `A = α I - B` with
`B` entrywise nonnegative, and `α ≥ λ_max(B)`, the largest M-eigenvalue of `B`. -/
def IsM {m n : ℕ} (A : BQ m n) : Prop :=
  IsZ A ∧ ∃ (α : ℝ) (B : BQ m n), (∀ i j k l, 0 ≤ B i j k l) ∧
    (∀ i j k l, A i j k l = α * MIdentity m n i j k l - B i j k l) ∧
    ∃ lamMax : ℝ, IsGreatest {lam : ℝ | IsMEigenvalue B lam} lamMax ∧ lamMax ≤ α

/-- Conjecture 3.1 of "Sum of Squares Decompositions for Structured Biquadratic Forms"
(arXiv:2512.02734): every symmetric M-biquadratic tensor (of any size `m × n`) is an SOS
tensor. -/
def Statement : Prop :=
  ∀ (m n : ℕ) (A : BQ m n), IsSymmetric A → IsM A → IsSOS A

/-- The symmetric tensor of Choi's 1975 biquadratic form. -/
noncomputable def choi : BQ 3 3 := fun i j k l =>
  if i = k ∧ j = l then (if i = j then 1 else if j = i + 1 then 2 else 0)
  else if (i = j ∧ k = l) ∨ (i = l ∧ j = k) then -1 / 2 else 0

/-- The nonnegative tensor `2 I - choi`. -/
noncomputable def choiB : BQ 3 3 := fun i j k l => 2 * MIdentity 3 3 i j k l - choi i j k l

lemma choi_symm : IsSymmetric choi := by
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [choi]

lemma choi_Z : IsZ choi := by
  intro i j k l h
  unfold choi
  rw [ite_eq_right h]
  split_ifs <;> norm_num

lemma choiB_nonneg (i j k l : Fin 3) : 0 ≤ choiB i j k l := by
  unfold choiB choi MIdentity
  split_ifs <;> norm_num

lemma choi_form (x y : Fin 3 → ℝ) : form choi x y =
    x 0 ^ 2 * y 0 ^ 2 + x 1 ^ 2 * y 1 ^ 2 + x 2 ^ 2 * y 2 ^ 2
    - 2 * (x 0 * x 1 * y 0 * y 1 + x 1 * x 2 * y 1 * y 2 + x 2 * x 0 * y 2 * y 0)
    + 2 * (x 0 ^ 2 * y 1 ^ 2 + x 1 ^ 2 * y 2 ^ 2 + x 2 ^ 2 * y 0 ^ 2) := by
  simp [form, choi, Fin.sum_univ_three]
  ring

/-- One of the three cases of Choi's proof of nonnegativity. -/
lemma key (a b c p q r : ℝ) (h : r ^ 2 ≤ q ^ 2) :
    0 ≤ a ^ 2 * p ^ 2 + b ^ 2 * q ^ 2 + c ^ 2 * r ^ 2
    - 2 * (a * b * p * q + b * c * q * r + c * a * r * p)
    + 2 * (a ^ 2 * q ^ 2 + b ^ 2 * r ^ 2 + c ^ 2 * p ^ 2) := by
  have h1 : 0 ≤ a ^ 2 * (q ^ 2 - r ^ 2) := mul_nonneg (sq_nonneg a) (by linarith)
  have e : a ^ 2 * p ^ 2 + b ^ 2 * q ^ 2 + c ^ 2 * r ^ 2
    - 2 * (a * b * p * q + b * c * q * r + c * a * r * p)
    + 2 * (a ^ 2 * q ^ 2 + b ^ 2 * r ^ 2 + c ^ 2 * p ^ 2)
    = (a * p - b * q + c * r) ^ 2 + 2 * (c * p - a * r) ^ 2 + 2 * (b * r) ^ 2
      + 2 * (a ^ 2 * (q ^ 2 - r ^ 2)) := by ring
  rw [e]
  positivity

lemma choi_nonneg (x y : Fin 3 → ℝ) : 0 ≤ form choi x y := by
  rw [choi_form]
  rcases le_total (y 2 ^ 2) (y 1 ^ 2) with h | h
  · linarith [key (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) h]
  rcases le_total (y 0 ^ 2) (y 2 ^ 2) with h' | h'
  · linarith [key (x 1) (x 2) (x 0) (y 1) (y 2) (y 0) h']
  · linarith [key (x 2) (x 0) (x 1) (y 2) (y 0) (y 1) (h.trans h')]

lemma choiB_form (x y : Fin 3 → ℝ) :
    form choiB x y = 2 * ((∑ i, x i ^ 2) * ∑ j, y j ^ 2) - form choi x y := by
  simp [form, choiB, MIdentity, choi, Fin.sum_univ_three]
  ring

lemma form_of_eigen {m n : ℕ} (A : BQ m n) (lam : ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ)
    (hx : ∑ i, x i ^ 2 = 1)
    (h : ∀ i, ∑ k, ∑ j, ∑ l, A i j k l * y j * x k * y l = lam * x i) :
    form A x y = lam := by
  have : form A x y = ∑ i, x i * ∑ k, ∑ j, ∑ l, A i j k l * y j * x k * y l := by
    unfold form
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [this]
  calc ∑ i, x i * ∑ k, ∑ j, ∑ l, A i j k l * y j * x k * y l
      = ∑ i, lam * x i ^ 2 := Finset.sum_congr rfl fun i _ => by rw [h i]; ring
    _ = lam := by rw [← Finset.mul_sum, hx, mul_one]

lemma choiB_greatest : IsGreatest {lam : ℝ | IsMEigenvalue choiB lam} 2 := by
  constructor
  · refine ⟨![1, 0, 0], ![0, 0, 1], ?_, ?_, ?_, ?_⟩
    · simp [Fin.sum_univ_three]
    · simp [Fin.sum_univ_three]
    · intro i
      fin_cases i <;> simp [choiB, choi, MIdentity, Fin.sum_univ_three]
    · intro j
      fin_cases j <;> simp [choiB, choi, MIdentity, Fin.sum_univ_three]
  · rintro lam ⟨x, y, hx, hy, h, -⟩
    have h1 := form_of_eigen choiB lam x y hx h
    rw [choiB_form, hx, hy] at h1
    linarith [choi_nonneg x y]

lemma choi_M : IsM choi :=
  ⟨choi_Z, 2, choiB, choiB_nonneg, fun i j k l => by unfold choiB; ring, 2,
    choiB_greatest, le_refl _⟩

lemma choi_not_SOS : ¬ IsSOS choi := by
  rintro ⟨N, c, h⟩
  -- zero diagonal coefficients force `c₀₂ = c₁₀ = c₂₁ = 0` in every square
  have z : ∀ f : Fin N → ℝ, 0 = ∑ r, f r ^ 2 → ∀ r, f r = 0 := by
    intro f hf r
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => sq_nonneg (f r))).1 hf.symm r
      (Finset.mem_univ r)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have z1 : ∀ r, c r 0 2 = 0 := z _ (by
    have := h ![1, 0, 0] ![0, 0, 1]
    rw [choi_form] at this
    simpa [Fin.sum_univ_three] using this)
  have z2 : ∀ r, c r 1 0 = 0 := z _ (by
    have := h ![0, 1, 0] ![1, 0, 0]
    rw [choi_form] at this
    simpa [Fin.sum_univ_three] using this)
  have z3 : ∀ r, c r 2 1 = 0 := z _ (by
    have := h ![0, 0, 1] ![0, 1, 0]
    rw [choi_form] at this
    simpa [Fin.sum_univ_three] using this)
  have d0 : 1 = ∑ r, c r 0 0 ^ 2 := by
    have := h ![1, 0, 0] ![1, 0, 0]
    rw [choi_form] at this
    simpa [Fin.sum_univ_three] using this
  have p01 : 2 = ∑ r, c r 0 1 ^ 2 := by
    have := h ![1, 0, 0] ![0, 1, 0]
    rw [choi_form] at this
    simpa [Fin.sum_univ_three] using this
  have p12 : 2 = ∑ r, c r 1 2 ^ 2 := by
    have := h ![0, 1, 0] ![0, 0, 1]
    rw [choi_form] at this
    simpa [Fin.sum_univ_three] using this
  have p20 : 2 = ∑ r, c r 2 0 ^ 2 := by
    have := h ![0, 0, 1] ![1, 0, 0]
    rw [choi_form] at this
    simpa [Fin.sum_univ_three] using this
  -- polarisation: the sum of the squares of `u + w` vanishes
  have pol : ∀ u v w : Fin N → ℝ, 2 = ∑ r, (u r + v r + w r) ^ 2 →
      2 = ∑ r, (u r - v r + w r) ^ 2 → 2 = ∑ r, v r ^ 2 → ∀ r, u r + w r = 0 := by
    intro u v w h1 h2 h3
    refine z _ ?_
    have : ∑ r, (u r + v r + w r) ^ 2 + ∑ r, (u r - v r + w r) ^ 2
        = 2 * ∑ r, (u r + w r) ^ 2 + 2 * ∑ r, v r ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    linarith
  have s01 := pol (fun r => c r 0 0) (fun r => c r 0 1) (fun r => c r 1 1)
    (by
      have := h ![1, 1, 0] ![1, 1, 0]
      rw [choi_form] at this
      simp [Fin.sum_univ_three, z1, z2, z3] at this
      norm_num at this
      rw [this])
    (by
      have := h ![1, -1, 0] ![1, -1, 0]
      rw [choi_form] at this
      simp [Fin.sum_univ_three, z1, z2, z3] at this
      norm_num at this
      rw [this]; exact Finset.sum_congr rfl fun r _ => by ring) p01
  have s12 := pol (fun r => c r 1 1) (fun r => c r 1 2) (fun r => c r 2 2)
    (by
      have := h ![0, 1, 1] ![0, 1, 1]
      rw [choi_form] at this
      simp [Fin.sum_univ_three, z1, z2, z3] at this
      norm_num at this
      rw [this])
    (by
      have := h ![0, 1, -1] ![0, 1, -1]
      rw [choi_form] at this
      simp [Fin.sum_univ_three, z1, z2, z3] at this
      norm_num at this
      rw [this]; exact Finset.sum_congr rfl fun r _ => by ring) p12
  have s20 := pol (fun r => c r 0 0) (fun r => c r 2 0) (fun r => c r 2 2)
    (by
      have := h ![1, 0, 1] ![1, 0, 1]
      rw [choi_form] at this
      simp [Fin.sum_univ_three, z1, z2, z3] at this
      norm_num at this
      rw [this]; exact Finset.sum_congr rfl fun r _ => by ring)
    (by
      have := h ![1, 0, -1] ![1, 0, -1]
      rw [choi_form] at this
      simp [Fin.sum_univ_three, z1, z2, z3] at this
      norm_num at this
      rw [this]; exact Finset.sum_congr rfl fun r _ => by ring) p20
  have c0 : ∀ r, c r 0 0 = 0 := fun r => by
    have h1 := s01 r
    have h2 := s12 r
    have h3 := s20 r
    linarith
  simp [c0] at d0

/-- Conjecture 3.1 is false: the tensor of Choi's form is a symmetric M-biquadratic tensor that
is not SOS. -/
theorem solution : ¬ Statement := fun H =>
  choi_not_SOS (H 3 3 choi choi_symm choi_M)

end Swarm
