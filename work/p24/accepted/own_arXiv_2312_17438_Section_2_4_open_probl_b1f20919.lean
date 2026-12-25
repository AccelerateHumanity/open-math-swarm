import Mathlib

namespace Swarm

open MeasureTheory Set
open scoped ENNReal

/-- The variance `V(f) = ∫_{ℝⁿ} |x|² |f(x)|² dx` (Euclidean `|x|`), as an extended nonnegative
number, so that `V(f) = ∞` when the integral diverges. -/
noncomputable def variance {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ‖x‖ₑ ^ 2 * ‖f x‖ₑ ^ 2

/-- Inequality (52) of arXiv:2312.17438 for a given function `f` on `ℝⁿ`, exponent `q`,
and constants `β`, `C`: `‖f‖₁ / ‖f‖_q ≤ C (V(f) / ‖f‖_q²)^β`. -/
def Ineq52 {n : ℕ} (q β C : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  eLpNorm f 1 volume / eLpNorm f (ENNReal.ofReal q) volume ≤
    ENNReal.ofReal C * (variance f / eLpNorm f (ENNReal.ofReal q) volume ^ 2) ^ β

/-- Open Problem 25 of arXiv:2312.17438 (Dias, Luef, Prata) asks for constants `β, C > 0`
depending only on `n` and `q` such that (52) holds for all nonzero `f ∈ L¹(ℝⁿ) ∩ L^∞(ℝⁿ)`.
Proposition 27 answers no except when `n > 2` and `2n/(n+2) < q ≤ 2`; whether (52) holds there
is open problem 4 of Section 2.4. This statement is the negative answer in that whole range:
for every such `n` and `q`, no such constants exist. -/
def Statement : Prop :=
  ∀ n : ℕ, 2 < n → ∀ q : ℝ, 2 * (n : ℝ) / (n + 2) < q → q ≤ 2 →
    ¬ ∃ β C : ℝ, 0 < β ∧ 0 < C ∧
      ∀ f : EuclideanSpace ℝ (Fin n) → ℂ,
        MemLp f 1 volume → MemLp f ∞ volume → ¬ f =ᵐ[volume] 0 → Ineq52 q β C f

/-- The profile `(1+|x|)^{-n}`. -/
noncomputable def G (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (((1 + ‖x‖) ^ (-(n : ℝ)) : ℝ) : ℂ)

/-- The truncated profile. -/
noncomputable def F (n k : ℕ) : EuclideanSpace ℝ (Fin n) → ℂ :=
  (Metric.ball 0 ((k : ℝ) + 1)).indicator (G n)

lemma G_cont (n : ℕ) : Continuous (G n) := by
  unfold G
  refine Complex.continuous_ofReal.comp ?_
  refine Continuous.rpow_const (by fun_prop) (fun x => Or.inl ?_)
  positivity

lemma G_enorm (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖G n x‖ₑ = ENNReal.ofReal ((1 + ‖x‖) ^ (-(n : ℝ))) := by
  have h : 0 ≤ (1 + ‖x‖) ^ (-(n : ℝ)) := by positivity
  rw [← ofReal_norm]
  unfold G
  rw [Complex.norm_real, Real.norm_of_nonneg h]

lemma G_ne (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : G n x ≠ 0 := by
  have h : 0 < (1 + ‖x‖) ^ (-(n : ℝ)) := by positivity
  unfold G
  exact_mod_cast h.ne'

lemma G_norm_le (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ‖G n x‖ ≤ 1 := by
  have h : 0 ≤ (1 + ‖x‖) ^ (-(n : ℝ)) := by positivity
  unfold G
  rw [Complex.norm_real, Real.norm_of_nonneg h]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by simp)

/-- The full profile is not integrable (logarithmic divergence). -/
lemma G_lintegral (n : ℕ) (hn : 2 < n) :
    ∫⁻ x : EuclideanSpace ℝ (Fin n), ‖G n x‖ₑ = ∞ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  by_contra hne
  have hint : Integrable (G n) volume :=
    ⟨(G_cont n).aestronglyMeasurable, lt_top_iff_ne_top.2 hne⟩
  have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      (1 + ‖x‖) ^ (-(n : ℝ))) volume := by
    refine hint.norm.congr (Filter.Eventually.of_forall fun x => ?_)
    have h : 0 ≤ (1 + ‖x‖) ^ (-(n : ℝ)) := by positivity
    simp only [G]
    rw [Complex.norm_real, Real.norm_of_nonneg h]
  replace h2 := (integrable_fun_norm_addHaar volume
    (f := fun r : ℝ => (1 + r) ^ (-(n : ℝ)))).1 h2
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at h2
  have h3 := (h2.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul ((2 : ℝ) ^ (n : ℝ))
  refine not_integrableOn_Ioi_inv (a := 1) (h3.mono' (by fun_prop) ?_)
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => ?_)
  have hr1 : (1 : ℝ) < r := hr
  have hr0 : (0 : ℝ) < r := by linarith
  rw [Real.norm_of_nonneg (by positivity)]
  have h4 : (2 * r) ^ (-(n : ℝ)) ≤ (1 + r) ^ (-(n : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by simp)
  have h5 : r⁻¹ = 2 ^ (n : ℝ) * (r ^ (n - 1) * (2 * r) ^ (-(n : ℝ))) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, Real.rpow_natCast, mul_pow]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    field_simp
    ring
  rw [h5]
  gcongr

lemma G_var (n : ℕ) (hn : 2 < n) : variance (G n) < ∞ := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  refine lt_of_le_of_lt ?_ (finite_integral_one_add_norm
    (E := EuclideanSpace ℝ (Fin n)) (μ := volume) (r := 2 * n - 2) ?_)
  · refine lintegral_mono fun x => ?_
    rw [G_enorm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg x),
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 0 < 1 + ‖x‖ := by positivity
    have h2 : (1 + ‖x‖) ^ (-(2 * (n : ℝ) - 2)) =
        (1 + ‖x‖) ^ 2 * ((1 + ‖x‖) ^ (-(n : ℝ))) ^ 2 := by
      rw [← Real.rpow_natCast ((1 + ‖x‖) ^ (-(n : ℝ))) 2, ← Real.rpow_mul h1.le,
        ← Real.rpow_natCast (1 + ‖x‖) 2, ← Real.rpow_add h1]
      congr 1
      push_cast
      ring
    rw [h2]
    gcongr
    linarith
  · simp only [finrank_euclideanSpace, Fintype.card_fin]
    linarith

lemma G_Lq (n : ℕ) (hn : 2 < n) (q : ℝ) (hq : 1 < q) :
    eLpNorm (G n) (ENNReal.ofReal q) volume < ∞ := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  have hq0 : 0 < q := by linarith
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by simpa using hq0) ENNReal.ofReal_ne_top
    (G_cont n).aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le]
  refine lt_of_le_of_lt (le_of_eq ?_) (finite_integral_one_add_norm
    (E := EuclideanSpace ℝ (Fin n)) (μ := volume) (r := n * q) ?_)
  · refine lintegral_congr fun x => ?_
    rw [G_enorm, ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le,
      ← Real.rpow_mul (by positivity), neg_mul]
  · simp only [finrank_euclideanSpace, Fintype.card_fin]
    nlinarith

/-- The negative answer for all `n > 2` and all `q > 1`. -/
theorem main (n : ℕ) (hn : 2 < n) (q : ℝ) (hq : 1 < q) :
    ¬ ∃ β C : ℝ, 0 < β ∧ 0 < C ∧
      ∀ f : EuclideanSpace ℝ (Fin n) → ℂ,
        MemLp f 1 volume → MemLp f ∞ volume → ¬ f =ᵐ[volume] 0 → Ineq52 q β C f := by
  rintro ⟨β, C, hβ, -, H⟩
  have hq0 : ENNReal.ofReal q ≠ 0 := by simpa using (by linarith : 0 < q)
  have hle : ∀ k x, ‖F n k x‖ₑ ≤ ‖G n x‖ₑ := fun k x => eNorm_indicator_le_eNorm_self _ _
  have hmeas : ∀ k, AEStronglyMeasurable (F n k) volume := fun k =>
    (G_cont n).aestronglyMeasurable.indicator Metric.isOpen_ball.measurableSet
  -- every truncation is nonzero
  have hF0 : ¬ F n 0 =ᵐ[volume] 0 := by
    intro h
    have hb : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) = 0 := by
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 h)
      have : F n 0 x = G n x := indicator_of_mem (by simpa using hx) _
      simpa [this] using G_ne n x
    exact (Metric.measure_ball_pos volume _ one_pos).ne' hb
  set a := eLpNorm (F n 0) (ENNReal.ofReal q) volume with ha
  set b := eLpNorm (G n) (ENNReal.ofReal q) volume with hb
  have ha0 : a ≠ 0 := fun h => hF0 ((eLpNorm_eq_zero_iff hq0).1 h)
  have hbt : b < ∞ := G_Lq n hn q hq
  have hNb : ∀ k, eLpNorm (F n k) (ENNReal.ofReal q) volume ≤ b := fun k =>
    eLpNorm_indicator_le _ Metric.isOpen_ball.measurableSet.nullMeasurableSet
  have haN : ∀ k, a ≤ eLpNorm (F n k) (ENNReal.ofReal q) volume := by
    intro k
    refine eLpNorm_mono_eNorm (hmeas 0) fun x => ?_
    exact eNorm_indicator_le_of_subset (Metric.ball_subset_ball (by simp)) _ _
  -- uniform bound for the L¹ norms
  set M := ENNReal.ofReal C * (variance (G n) / a ^ 2) ^ β * b with hM
  have hMt : M < ∞ := by
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_) hbt
    refine ENNReal.rpow_lt_top_of_nonneg hβ.le ?_
    exact (ENNReal.div_lt_top (G_var n hn).ne (pow_ne_zero 2 ha0)).ne
  have key : ∀ k, eLpNorm (F n k) 1 volume ≤ M := by
    intro k
    have hN0 : eLpNorm (F n k) (ENNReal.ofReal q) volume ≠ 0 := fun h =>
      ha0 (le_antisymm (h ▸ haN k) zero_le)
    have hNt : eLpNorm (F n k) (ENNReal.ofReal q) volume ≠ ∞ := ((hNb k).trans_lt hbt).ne
    have htop : MemLp (F n k) ∞ volume := by
      refine memLp_top_of_bound (hmeas k) 1 (Filter.Eventually.of_forall fun x => ?_)
      exact (norm_indicator_le_norm_self _ _).trans (G_norm_le n x)
    have hone : MemLp (F n k) 1 volume := by
      rw [memLp_one_iff_integrable]
      refine IntegrableOn.integrable_indicator ?_ Metric.isOpen_ball.measurableSet
      exact ((G_cont n).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 ((k : ℝ) + 1))).mono_set Metric.ball_subset_closedBall
    have h0 : ¬ F n k =ᵐ[volume] 0 := fun h =>
      hN0 ((eLpNorm_eq_zero_iff hq0).2 h)
    have h := H (F n k) hone htop h0
    unfold Ineq52 at h
    rw [ENNReal.div_le_iff hN0 hNt] at h
    refine h.trans ?_
    have hv : variance (F n k) ≤ variance (G n) := by
      refine lintegral_mono fun x => ?_
      gcongr
      exact hle k x
    rw [hM]
    gcongr
    · exact haN k
    · exact hNb k
  -- exhaustion by balls
  have hU : (⋃ k : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1)) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
    exact ⟨k, by simp; linarith⟩
  have hdir : Directed (· ⊆ ·)
      (fun k : ℕ => Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1)) := by
    refine Monotone.directed_le (fun i j hij => Metric.ball_subset_ball ?_)
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith
  have hfin : ∫⁻ x, ‖G n x‖ₑ ≤ M := by
    rw [← setLIntegral_univ, ← hU, setLIntegral_iUnion_of_directed _ hdir]
    refine iSup_le fun k => ?_
    have := key k
    rw [eLpNorm_one_eq_lintegral_eNorm (hmeas k)] at this
    simp only [F, eNorm_indicator_eq_indicator_eNorm] at this
    rwa [lintegral_indicator Metric.isOpen_ball.measurableSet] at this
  rw [G_lintegral n hn] at hfin
  exact hMt.ne (top_le_iff.1 hfin)

theorem solution : Statement := by
  intro n hn q hq _
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  refine main n hn q (lt_trans ?_ hq)
  rw [lt_div_iff₀ (by linarith)]
  linarith

end Swarm
