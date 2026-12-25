import Mathlib

/-!
# A complement of the Ball-Carlen-Lieb inequality is false for every `p ≠ 2`

Source: Teng Zhang, "From Clarkson-McCarthy inequality to Ball-Carlen-Lieb inequality",
arXiv:2410.12244v1, Conjecture 4.2 (and its `n`-operator form, Conjecture 5.1).

The counterexample consists of mutually orthogonal rank-one projections.
-/

namespace Swarm

open scoped ENNReal InnerProductSpace ComplexOrder

section Definitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The diagonal sum `∑ i, ⟪b i, T (b i)⟫` of a positive operator `T` in the Hilbert basis `b`,
as an extended nonnegative real number. -/
noncomputable def diagSum {ι : Type*} (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (⟪b i, T (b i)⟫_ℂ).re

/-- The usual trace `Tr T ∈ [0, ∞]` of a positive bounded operator `T` on a Hilbert space: the
diagonal sum in a Hilbert basis (one exists by `exists_hilbertBasis`). It does not depend on the
basis, see `posTrace_eq_diagSum`. -/
noncomputable def posTrace (T : H →L[ℂ] H) : ℝ≥0∞ :=
  diagSum (exists_hilbertBasis ℂ H).choose_spec.choose T

/-- `Tr |X| ^ p ∈ [0, ∞]`, where `|X| = (X* X)^(1/2)` is `CFC.abs X` and the real power is that of
the continuous functional calculus. -/
noncomputable def schattenTrace (p : ℝ) (X : H →L[ℂ] H) : ℝ≥0∞ :=
  posTrace (CFC.abs X ^ p)

/-- The Schatten (quasi-)norm `‖X‖_p = (Tr |X| ^ p) ^ (1 / p)`, for `X` in the Schatten class. -/
noncomputable def schattenNorm (p : ℝ) (X : H →L[ℂ] H) : ℝ :=
  (schattenTrace p X).toReal ^ (1 / p)

/-- The `p`-Schatten class `B_p(H)`: compact operators `X` with `Tr |X| ^ p < ∞`. -/
def IsSchatten (p : ℝ) (X : H →L[ℂ] H) : Prop :=
  IsCompactOperator X ∧ schattenTrace p X < ∞

end Definitions

/-- **Conjecture 4.2 of arXiv:2410.12244.** Let `H` be a complex separable Hilbert space and let
`A, B ∈ B_p(H)`. Then for `p ≥ 2`,
`2 (‖A‖_p ^ 2 + ‖B‖_p ^ 2) ^ (p / 2) ≤ ‖A + B‖_p ^ p + ‖A - B‖_p ^ p`,
and for `0 < p ≤ 2` the inequality is reversed. -/
def Statement : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (p : ℝ) (A B : H →L[ℂ] H),
    IsSchatten p A → IsSchatten p B →
      (2 ≤ p → 2 * (schattenNorm p A ^ 2 + schattenNorm p B ^ 2) ^ (p / 2) ≤
        schattenNorm p (A + B) ^ p + schattenNorm p (A - B) ^ p) ∧
      (0 < p → p ≤ 2 → schattenNorm p (A + B) ^ p + schattenNorm p (A - B) ^ p ≤
        2 * (schattenNorm p A ^ 2 + schattenNorm p B ^ 2) ^ (p / 2))

/-- The inequalities of **Conjecture 5.1 of arXiv:2410.12244**, with the numbers `ω_1, …, ω_n`
(here `ω n j` for `j = 0, …, n - 1`) left as a parameter. For `A_1, …, A_n ∈ B_p(H)` and `p ≥ 2`,
`n (∑ j, ‖A_j‖_p ^ 2) ^ (p / 2) ≤ ∑_{k = 1}^n ‖∑ j, ω_j ^ k A_j‖_p ^ p`,
and for `0 < p ≤ 2` the inequality is reversed. -/
def Conjecture51With (ω : (n : ℕ) → Fin n → ℂ) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (p : ℝ) (n : ℕ) (_ : 1 ≤ n) (A : Fin n → H →L[ℂ] H),
    (∀ j, IsSchatten p (A j)) →
      (2 ≤ p → n * (∑ j, schattenNorm p (A j) ^ 2) ^ (p / 2) ≤
        ∑ k : Fin n, schattenNorm p (∑ j, ω n j ^ ((k : ℕ) + 1) • A j) ^ p) ∧
      (0 < p → p ≤ 2 → ∑ k : Fin n, schattenNorm p (∑ j, ω n j ^ ((k : ℕ) + 1) • A j) ^ p ≤
        n * (∑ j, schattenNorm p (A j) ^ 2) ^ (p / 2))

/-- Conjecture 5.1 with `ω_j = exp((j - 1) i π / n)`, as printed in the paper. -/
def Conjecture51Printed : Prop :=
  Conjecture51With fun n j => Complex.exp (((j : ℕ) * Real.pi / n : ℝ) * Complex.I)

/-- Conjecture 5.1 with the `n`-th roots of unity `ω_j = exp(2 (j - 1) i π / n)`, for which the
identity (5.2) of the paper holds and the case `n = 2` is Conjecture 4.2. -/
def Conjecture51Roots : Prop :=
  Conjecture51With fun n j => Complex.exp ((2 * (j : ℕ) * Real.pi / n : ℝ) * Complex.I)

section Trace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Parseval in extended nonnegative reals. -/
lemma tsum_parseval {ι : Type*} (b : HilbertBasis ι ℂ H) (x : H) :
    ∑' i, ENNReal.ofReal (‖⟪b i, x⟫_ℂ‖ ^ 2) = ENNReal.ofReal (‖x‖ ^ 2) := by
  have h := b.hasSum_inner_mul_inner x x
  have h2 : HasSum (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
    have h3 := Complex.hasSum_re h
    convert h3 using 1
    · ext i
      rw [← inner_conj_symm x (b i), ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    · rw [inner_self_eq_norm_sq_to_K]
      norm_cast
  rw [← h2.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) h2.summable]

lemma diagSum_star_mul_self {ι : Type*} (b : HilbertBasis ι ℂ H) (S : H →L[ℂ] H) :
    diagSum b (star S * S) = ∑' i, ENNReal.ofReal (‖S (b i)‖ ^ 2) := by
  unfold diagSum
  congr 1
  ext i
  congr 1
  rw [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

lemma diagSum_swap {ι κ : Type*} (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H)
    (S : H →L[ℂ] H) : diagSum b (star S * S) = diagSum c (star (star S) * star S) := by
  rw [diagSum_star_mul_self, diagSum_star_mul_self]
  simp_rw [← tsum_parseval c (S _), ← tsum_parseval b (star S _)]
  rw [tsum_comm]
  congr 1; ext j; congr 1; ext i
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, RCLike.norm_conj]

/-- The trace of a positive operator does not depend on the Hilbert basis. -/
theorem posTrace_eq_diagSum {ι : Type*} (b : HilbertBasis ι ℂ H) {T : H →L[ℂ] H} (hT : 0 ≤ T) :
    posTrace T = diagSum b T := by
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT
  unfold posTrace
  rw [diagSum_swap _ b, ← diagSum_swap b b]

end Trace

section Projections

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A positive real power of an orthogonal projection is the projection itself. -/
lemma rpow_of_isStarProjection {Q : H →L[ℂ] H} (hQ : IsStarProjection Q) {p : ℝ} (hp : 0 < p) :
    Q ^ p = Q := by
  have h0 : 0 ≤ Q := hQ.nonneg
  have hs := (isStarProjection_iff_spectrum_subset_and_isSelfAdjoint.mp hQ).1
  rw [CFC.rpow_def]
  conv_rhs => rw [← cfc_id' (NNReal) Q]
  apply cfc_congr
  intro x hx
  have hx' : (x : ℝ) ∈ spectrum ℝ Q := by
    simpa using (spectrum.algebraMap_mem_iff (R := NNReal) ℝ (r := x) (a := Q)).mpr hx
  rcases hs hx' with h | h
  · have : x = 0 := by exact_mod_cast h
    simp [this, hp.ne']
  · have : x = 1 := by exact_mod_cast Set.mem_singleton_iff.mp h
    simp [this]

/-- The rank-one projection onto the line spanned by a unit vector `x`. -/
noncomputable def proj (x : H) : H →L[ℂ] H := InnerProductSpace.rankOne ℂ x x

omit [CompleteSpace H] in
lemma isCompact_proj (x : H) : IsCompactOperator (proj x) := by
  unfold proj
  rw [InnerProductSpace.rankOne_def']
  have h : IsCompactOperator (innerSL ℂ x) :=
    isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ x)
  exact h.clm_comp (ContinuousLinearMap.toSpanSingleton ℂ x)

variable {n : ℕ} {e : Fin n → H}

lemma star_combo_mul (he : Orthonormal ℂ e) (c : Fin n → ℂ) (hc : ∀ j, ‖c j‖ = 1) :
    star (∑ j, c j • proj (e j)) * (∑ j, c j • proj (e j)) = ∑ j, proj (e j) := by
  have hs : ∀ j, star (proj (e j)) = proj (e j) := fun j => by
    simp [proj, ContinuousLinearMap.star_eq_adjoint]
  have hm : ∀ i j, proj (e i) * proj (e j) = if i = j then proj (e j) else 0 := by
    intro i j
    ext v
    have := orthonormal_iff_ite.mp he i j
    split_ifs with h
    · subst h
      simp [proj, he.1 i]
    · simp [proj, this, h]
  have hcc : ∀ j, star (c j) * c j = 1 := fun j => by
    have := Complex.conj_mul' (c j)
    simpa [hc j] using this
  simp only [star_sum, star_smul, hs, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, hm, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, smul_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, hcc j, one_smul]

lemma isStarProjection_sum (he : Orthonormal ℂ e) : IsStarProjection (∑ j, proj (e j)) := by
  have h := star_combo_mul he (fun _ => 1) (fun _ => by simp)
  simp only [one_smul] at h
  have hsa : star (∑ j, proj (e j)) = ∑ j, proj (e j) := by
    simp [proj, ContinuousLinearMap.star_eq_adjoint]
  rw [hsa] at h
  exact ⟨h, hsa⟩

/-- `Tr |∑ c_j P_j| ^ p = n` for `n` mutually orthogonal rank-one projections `P_j` and unimodular
coefficients `c_j`. -/
lemma schattenTrace_combo (he : Orthonormal ℂ e) (c : Fin n → ℂ) (hc : ∀ j, ‖c j‖ = 1)
    {p : ℝ} (hp : 0 < p) : schattenTrace p (∑ j, c j • proj (e j)) = n := by
  have hQ := isStarProjection_sum he
  have habs : CFC.abs (∑ j, c j • proj (e j)) = ∑ j, proj (e j) := by
    unfold CFC.abs
    rw [star_combo_mul he c hc]
    exact CFC.sqrt_unique hQ.isIdempotentElem hQ.nonneg
  unfold schattenTrace posTrace
  rw [habs, rpow_of_isStarProjection hQ hp]
  generalize (exists_hilbertBasis ℂ H).choose_spec.choose = b
  unfold diagSum
  have h1 : ∀ i, ENNReal.ofReal (⟪b i, (∑ j, proj (e j)) (b i)⟫_ℂ).re =
      ∑ j, ENNReal.ofReal (‖⟪b i, e j⟫_ℂ‖ ^ 2) := by
    intro i
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    congr 1
    rw [sum_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [proj, InnerProductSpace.rankOne_apply, inner_smul_right]
    rw [← inner_conj_symm (e j) (b i), ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  simp_rw [h1]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  simp_rw [tsum_parseval b, he.1]
  simp

lemma schattenNorm_combo (he : Orthonormal ℂ e) (c : Fin n → ℂ) (hc : ∀ j, ‖c j‖ = 1)
    {p : ℝ} (hp : 0 < p) : schattenNorm p (∑ j, c j • proj (e j)) ^ p = n := by
  unfold schattenNorm
  rw [schattenTrace_combo he c hc hp, ENNReal.toReal_natCast, ← Real.rpow_mul (by positivity),
    one_div_mul_cancel hp.ne', Real.rpow_one]

lemma schattenTrace_proj {x : H} (hx : ‖x‖ = 1) {p : ℝ} (hp : 0 < p) :
    schattenTrace p (proj x) = 1 := by
  have he : Orthonormal ℂ (fun _ : Fin 1 => x) :=
    ⟨fun _ => hx, fun i j h => absurd (Subsingleton.elim i j) h⟩
  simpa using schattenTrace_combo he (fun _ => 1) (fun _ => by simp) hp

lemma schattenNorm_proj {x : H} (hx : ‖x‖ = 1) {p : ℝ} (hp : 0 < p) :
    schattenNorm p (proj x) = 1 := by
  simp [schattenNorm, schattenTrace_proj hx hp]

lemma isSchatten_proj {x : H} (hx : ‖x‖ = 1) {p : ℝ} (hp : 0 < p) : IsSchatten p (proj x) :=
  ⟨isCompact_proj x, by simp [schattenTrace_proj hx hp]⟩

/-- For every `p > 2` and any two orthonormal vectors `e 0, e 1` of any Hilbert space, the
projections `A = P_{e 0}`, `B = P_{e 1}` violate the inequality of Conjecture 4.2. -/
theorem fails_of_two_lt {e : Fin 2 → H} (he : Orthonormal ℂ e) {p : ℝ} (hp : 2 < p) :
    schattenNorm p (proj (e 0) + proj (e 1)) ^ p + schattenNorm p (proj (e 0) - proj (e 1)) ^ p <
      2 * (schattenNorm p (proj (e 0)) ^ 2 + schattenNorm p (proj (e 1)) ^ 2) ^ (p / 2) := by
  have hp0 : 0 < p := by linarith
  have h1 := schattenNorm_combo he ![1, 1] (by simp [Fin.forall_fin_two]) hp0
  have h2 := schattenNorm_combo he ![1, -1] (by simp [Fin.forall_fin_two]) hp0
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul,
    ← sub_eq_add_neg] at h1 h2
  rw [h1, h2, schattenNorm_proj (he.1 0) hp0, schattenNorm_proj (he.1 1) hp0]
  have := Real.rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) (show (1 : ℝ) < p / 2 by linarith)
  norm_num at this ⊢
  linarith

/-- For every `0 < p < 2` the same projections violate the reversed inequality. -/
theorem fails_of_lt_two {e : Fin 2 → H} (he : Orthonormal ℂ e) {p : ℝ} (hp0 : 0 < p)
    (hp : p < 2) :
    2 * (schattenNorm p (proj (e 0)) ^ 2 + schattenNorm p (proj (e 1)) ^ 2) ^ (p / 2) <
      schattenNorm p (proj (e 0) + proj (e 1)) ^ p +
        schattenNorm p (proj (e 0) - proj (e 1)) ^ p := by
  have h1 := schattenNorm_combo he ![1, 1] (by simp [Fin.forall_fin_two]) hp0
  have h2 := schattenNorm_combo he ![1, -1] (by simp [Fin.forall_fin_two]) hp0
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul,
    ← sub_eq_add_neg] at h1 h2
  rw [h1, h2, schattenNorm_proj (he.1 0) hp0, schattenNorm_proj (he.1 1) hp0]
  have := Real.rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) (show p / 2 < (1 : ℝ) by linarith)
  norm_num at this ⊢
  linarith

/-- The `n`-operator inequality fails for every `n ≥ 2`, every `p > 2` and all unimodular
numbers `ω_j`, for `n` mutually orthogonal rank-one projections. -/
theorem fails_n_of_two_lt (hn : 2 ≤ n) (he : Orthonormal ℂ e) (ω : Fin n → ℂ)
    (hω : ∀ j, ‖ω j‖ = 1) {p : ℝ} (hp : 2 < p) :
    ∑ k : Fin n, schattenNorm p (∑ j, ω j ^ ((k : ℕ) + 1) • proj (e j)) ^ p <
      n * (∑ j, schattenNorm p (proj (e j)) ^ 2) ^ (p / 2) := by
  have hp0 : 0 < p := by linarith
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  simp_rw [fun k : Fin n => schattenNorm_combo he (fun j => ω j ^ ((k : ℕ) + 1))
    (fun j => by simp [hω j]) hp0, fun j => schattenNorm_proj (he.1 j) hp0]
  have := Real.rpow_lt_rpow_of_exponent_lt hn' (show (1 : ℝ) < p / 2 by linarith)
  rw [Real.rpow_one] at this
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_pow, mul_one]
  exact mul_lt_mul_of_pos_left this (by linarith)

/-- The reversed `n`-operator inequality fails for every `n ≥ 2` and every `0 < p < 2`. -/
theorem fails_n_of_lt_two (hn : 2 ≤ n) (he : Orthonormal ℂ e) (ω : Fin n → ℂ)
    (hω : ∀ j, ‖ω j‖ = 1) {p : ℝ} (hp0 : 0 < p) (hp : p < 2) :
    n * (∑ j, schattenNorm p (proj (e j)) ^ 2) ^ (p / 2) <
      ∑ k : Fin n, schattenNorm p (∑ j, ω j ^ ((k : ℕ) + 1) • proj (e j)) ^ p := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  simp_rw [fun k : Fin n => schattenNorm_combo he (fun j => ω j ^ ((k : ℕ) + 1))
    (fun j => by simp [hω j]) hp0, fun j => schattenNorm_proj (he.1 j) hp0]
  have := Real.rpow_lt_rpow_of_exponent_lt hn' (show p / 2 < (1 : ℝ) by linarith)
  rw [Real.rpow_one] at this
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_pow, mul_one]
  exact mul_lt_mul_of_pos_left this (by linarith)

end Projections

/-- Conjecture 5.1 is false for all unimodular `ω_j`. -/
theorem not_conjecture51With (ω : (n : ℕ) → Fin n → ℂ) (hω : ∀ n j, ‖ω n j‖ = 1) :
    ¬ Conjecture51With ω := by
  intro h
  have he := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal
  have h3 := (h (EuclideanSpace ℂ (Fin 2)) 3 2 (by norm_num) (fun j => proj _)
    (fun j => isSchatten_proj (he.1 j) (by norm_num))).1 (by norm_num)
  exact absurd h3 (not_le.mpr (fails_n_of_two_lt le_rfl he (ω 2) (hω 2) (by norm_num)))

/-- Conjecture 5.1 is false, with `ω_j` as printed and with `ω_j` the `n`-th roots of unity. -/
theorem not_conjecture51 : ¬ Conjecture51Printed ∧ ¬ Conjecture51Roots :=
  ⟨not_conjecture51With _ fun _ _ => Complex.norm_exp_ofReal_mul_I _,
    not_conjecture51With _ fun _ _ => Complex.norm_exp_ofReal_mul_I _⟩

/-- Conjecture 4.2 is false. By `fails_of_two_lt` and `fails_of_lt_two` it fails for every
`p ≠ 2`; here `p = 3` and `H = ℂ²` are used. -/
theorem solution : ¬ Statement := by
  intro h
  have he := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal
  have h3 := (h (EuclideanSpace ℂ (Fin 2)) 3 _ _ (isSchatten_proj (he.1 0) (by norm_num))
    (isSchatten_proj (he.1 1) (by norm_num))).1 (by norm_num)
  exact absurd h3 (not_le.mpr (fails_of_two_lt he (by norm_num)))

end Swarm
