import Mathlib

namespace Swarm

open Finset
open scoped MatrixOrder

/-- An `m × n` real biquadratic tensor `A = (a_{ijkl})`, with `i, k ∈ [m]` and `j, l ∈ [n]`;
the entry `a_{ijkl}` is `A i j k l`. -/
abbrev BQ (m n : ℕ) : Type := Fin m → Fin n → Fin m → Fin n → ℝ

/-- `A` is symmetric: `a_{ijkl} = a_{kjil} = a_{klij}` for all indices. -/
def IsSymmetric {m n : ℕ} (A : BQ m n) : Prop :=
  ∀ i j k l, A i j k l = A k j i l ∧ A k j i l = A k l i j

/-- The biquadratic form `P(x, y) = ∑ a_{ijkl} x_i y_j x_k y_l` of a biquadratic tensor. -/
def form {m n : ℕ} (A : BQ m n) (x : Fin m → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, A i j k l * x i * y j * x k * y l

/-- `A` is an SOS tensor: its biquadratic form is a finite sum of squares of bilinear forms
`∑ c_{ij} x_i y_j`. -/
def IsSOS {m n : ℕ} (A : BQ m n) : Prop :=
  ∃ (N : ℕ) (c : Fin N → Fin m → Fin n → ℝ), ∀ (x : Fin m → ℝ) (y : Fin n → ℝ),
    form A x y = ∑ r, (∑ i, ∑ j, c r i j * x i * y j) ^ 2

/-- The tensor `ā`: `ā_{ijkl} = a_{ijkl}` if `(i, j) ≠ (k, l)`, and `ā_{ijij} = 0`. -/
def offDiag {m n : ℕ} (A : BQ m n) : BQ m n :=
  fun i j k l => if i = k ∧ j = l then 0 else A i j k l

/-- `A` is a `B₀`-biquadratic tensor: conditions (3) and (4) of arXiv:2512.02734, that is
`(1/2) ∑_{i₂} (∑_{j₂} a_{i j i₂ j₂} + ∑_{j₁} a_{i j₁ i₂ j}) ≥ 0` for all `i, j`, and
`(1/(2mn)) ∑_{i₂} (∑_{j₂} a_{i j i₂ j₂} + ∑_{j₁} a_{i j₁ i₂ j}) ≥ max {ā_{i j i₂ j₂}, ā_{i j₁ i₂ j}}`
for all `i, i₂` and `j, j₁, j₂`. -/
def IsB0 {m n : ℕ} (A : BQ m n) : Prop :=
  (∀ (i : Fin m) (j : Fin n),
    0 ≤ (1 / 2 : ℝ) * ∑ i₂, ((∑ j₂, A i j i₂ j₂) + ∑ j₁, A i j₁ i₂ j)) ∧
  (∀ (i i₂ : Fin m) (j j₁ j₂ : Fin n),
    max (offDiag A i j i₂ j₂) (offDiag A i j₁ i₂ j) ≤
      (1 / (2 * (m : ℝ) * (n : ℝ))) *
        ∑ i₂', ((∑ j₂', A i j i₂' j₂') + ∑ j₁', A i j₁' i₂' j))

/-- Conjecture 3.2 of "Sum of Squares Decompositions for Structured Biquadratic Forms"
(arXiv:2512.02734): every symmetric `B₀`-biquadratic tensor (of any size `m × n`) is an SOS
tensor. -/
def Statement : Prop :=
  ∀ (m n : ℕ) (A : BQ m n), IsSymmetric A → IsB0 A → IsSOS A

/-- The kernel `min (t i) (t j)` is positive semidefinite for `t ≥ 0`. -/
lemma min_kernel {ι : Type*} [DecidableEq ι] (z : ι → ℝ) :
    ∀ (N : ℕ) (s : Finset ι) (t : ι → ℝ), s.card = N → (∀ i ∈ s, 0 ≤ t i) →
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, min (t i) (t j) * z i * z j := by
  intro N
  induction N with
  | zero =>
    intro s t hs _
    rw [Finset.card_eq_zero.1 hs]; simp
  | succ N ih =>
    intro s t hs ht
    obtain ⟨a, ha, hmin⟩ := s.exists_min_image t (Finset.card_pos.1 (by omega))
    have h1 := ih (s.erase a) (fun i => t i - t a)
      (by rw [Finset.card_erase_of_mem ha, hs]; rfl)
      (fun i hi => sub_nonneg.2 (hmin i (Finset.mem_of_mem_erase hi)))
    have h2 : ∑ i ∈ s, ∑ j ∈ s, min (t i) (t j) * z i * z j
        = t a * (∑ i ∈ s, z i) ^ 2
          + ∑ i ∈ s, ∑ j ∈ s, min (t i - t a) (t j - t a) * z i * z j := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [min_sub_sub_right]; ring
    have h3 : ∑ i ∈ s, ∑ j ∈ s, min (t i - t a) (t j - t a) * z i * z j
        = ∑ i ∈ s.erase a, ∑ j ∈ s.erase a, min (t i - t a) (t j - t a) * z i * z j := by
      symm
      have e : ∀ i ∈ s, ∑ j ∈ s.erase a, min (t i - t a) (t j - t a) * z i * z j
          = ∑ j ∈ s, min (t i - t a) (t j - t a) * z i * z j := fun i hi =>
        Finset.sum_erase _ (by
          rw [sub_self, min_eq_right (sub_nonneg.2 (hmin i hi))]; ring)
      rw [Finset.sum_congr rfl fun i hi => e i (Finset.mem_of_mem_erase hi)]
      refine Finset.sum_erase _ (Finset.sum_eq_zero fun j hj => ?_)
      rw [sub_self, min_eq_left (sub_nonneg.2 (hmin j hj))]; ring
    rw [h2, h3]
    have := mul_nonneg (ht a ha) (sq_nonneg (∑ i ∈ s, z i))
    linarith

/-- A symmetric matrix with nonpositive off-diagonal entries and nonnegative row sums has a
nonnegative quadratic form. -/
lemma z_matrix {ι : Type*} [Fintype ι] (L : ι → ι → ℝ) (hs : ∀ i j, L i j = L j i)
    (hz : ∀ i j, i ≠ j → L i j ≤ 0) (hr : ∀ i, 0 ≤ ∑ j, L i j) (z : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, L i j * z i * z j := by
  have h1 : ∑ i, ∑ j, L i j * z i ^ 2 = ∑ i, ∑ j, L i j * z j ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs]
  have h2 : 0 ≤ ∑ i, ∑ j, L i j * z i ^ 2 := Finset.sum_nonneg fun i _ => by
    rw [← Finset.sum_mul]; exact mul_nonneg (hr i) (sq_nonneg _)
  have h3 : ∑ i, ∑ j, L i j * (z i - z j) ^ 2 ≤ 0 :=
    Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => by
      by_cases h : i = j
      · simp [h]
      · exact mul_nonpos_of_nonpos_of_nonneg (hz i j h) (sq_nonneg _)
  have h4 : ∑ i, ∑ j, L i j * (z i - z j) ^ 2 = ∑ i, ∑ j, L i j * z i ^ 2
      + ∑ i, ∑ j, L i j * z j ^ 2 - 2 * ∑ i, ∑ j, L i j * z i * z j := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- The quadratic form of a symmetric `B₀`-matrix is nonnegative. Here `t i` is the mean of
row `i`, which is nonnegative and bounds the off-diagonal entries of row `i`. -/
lemma b0_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ι → ι → ℝ)
    (hs : ∀ i j, M i j = M j i) (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i)
    (hr : ∀ i, ∑ j, M i j = Fintype.card ι * t i)
    (hb : ∀ i j, i ≠ j → M i j ≤ t i) (z : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, M i j * z i * z j := by
  have h1 := min_kernel z _ Finset.univ t rfl (fun i _ => ht i)
  have h2 := z_matrix (fun i j => M i j - min (t i) (t j))
    (fun i j => by rw [hs i j, min_comm])
    (fun i j h => sub_nonpos.2 (le_min (hb i j h) (hs i j ▸ hb j i h.symm)))
    (fun i => by
      have : ∑ j, min (t i) (t j) ≤ ∑ _j : ι, t i :=
        Finset.sum_le_sum fun j _ => min_le_left _ _
      rw [Finset.sum_sub_distrib, hr i]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      linarith) z
  have h3 : ∑ i, ∑ j, M i j * z i * z j = ∑ i, ∑ j, min (t i) (t j) * z i * z j
      + ∑ i, ∑ j, (M i j - min (t i) (t j)) * z i * z j := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- If the unfolding of `A` is a positive semidefinite matrix, then `A` is SOS. -/
lemma sos_of_psd {m n : ℕ} (A : BQ m n)
    (h : (Matrix.of fun p q : Fin m × Fin n => A p.1 p.2 q.1 q.2).PosSemidef) : IsSOS A := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  let e := Fintype.equivFin (Fin m × Fin n)
  refine ⟨_, fun r i j => C (e.symm r) (i, j), fun x y => ?_⟩
  have hA : ∀ p q : Fin m × Fin n, A p.1 p.2 q.1 q.2 = ∑ r, C r p * C r q := fun p q => by
    have := congrFun (congrFun hC p) q
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose] using this
  have h1 : form A x y = ∑ p : Fin m × Fin n, ∑ q : Fin m × Fin n,
      A p.1 p.2 q.1 q.2 * x p.1 * y p.2 * x q.1 * y q.2 := by
    simp only [form, Fintype.sum_prod_type]
  rw [h1, e.symm.sum_comp (fun r => (∑ i, ∑ j, C r (i, j) * x i * y j) ^ 2)]
  have h2 : ∀ r, (∑ i, ∑ j, C r (i, j) * x i * y j) ^ 2
      = ∑ p : Fin m × Fin n, ∑ q : Fin m × Fin n,
        (C r p * x p.1 * y p.2) * (C r q * x q.1 * y q.2) := fun r => by
    rw [← Finset.sum_mul_sum, ← sq, Fintype.sum_prod_type]
  simp only [h2]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hA, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- Conjecture 3.2 is true. -/
theorem solution : Statement := by
  intro m n A hs hB
  have sym : ∀ i j k l, A i j k l = A k l i j := fun i j k l =>
    (hs i j k l).1.trans (hs i j k l).2
  have sw : ∀ i j k l, A i l k j = A i j k l := fun i j k l =>
    ((hs i l k j).1).trans (sym k l i j)
  apply sos_of_psd
  have hsum : ∀ (i : Fin m) (j : Fin n),
      ∑ i₂, ((∑ j₂, A i j i₂ j₂) + ∑ j₁, A i j₁ i₂ j)
        = 2 * ∑ q : Fin m × Fin n, A i j q.1 q.2 := fun i j => by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_congr rfl fun l _ => sw i j k l]; ring
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z => ?_
  · ext p q
    simpa using sym q.1 q.2 p.1 p.2
  · have key := b0_matrix (fun p q : Fin m × Fin n => A p.1 p.2 q.1 q.2)
      (fun p q => sym _ _ _ _)
      (fun p => (∑ q : Fin m × Fin n, A p.1 p.2 q.1 q.2) / ((m : ℝ) * n))
      (fun p => by
        have := hB.1 p.1 p.2
        rw [hsum] at this
        exact div_nonneg (by linarith) (by positivity))
      (fun p => by
        have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos p.1).ne'
        have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos p.2).ne'
        simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
        field_simp)
      (fun p q h => by
        have h1 := (le_max_left _ _).trans (hB.2 p.1 q.1 p.2 q.2 q.2)
        have h2 : ¬(p.1 = q.1 ∧ p.2 = q.2) := fun h' => h (Prod.ext h'.1 h'.2)
        rw [hsum, offDiag, ite_eq_right h2] at h1
        refine h1.trans (le_of_eq ?_)
        have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos p.1).ne'
        have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos p.2).ne'
        field_simp) z
    refine key.trans (le_of_eq ?_)
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp; ring

end Swarm
