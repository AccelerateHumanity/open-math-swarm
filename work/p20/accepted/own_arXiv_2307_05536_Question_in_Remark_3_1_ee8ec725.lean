import Mathlib

namespace Swarm

open MeasureTheory Filter Topology AddCircle
open scoped ENNReal InnerProductSpace ComplexConjugate

/-- For an orthonormal basis `E = (eₙ)` of a complex Hilbert space `H`, the set
`H_E = {x ∈ H : ∑ₙ |⟨x, eₙ⟩| < ∞}`. -/
def ellOneSpace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : HilbertBasis ℕ ℂ H) : Set H :=
  {x | Summable fun n => ‖⟪x, E n⟫_ℂ‖}

/-- Question in Remark 3.11 of C. Heil and P.-T. Yu, *ℓ¹-bounded sets*, arXiv:2307.05536, answered
affirmatively: every separable infinite-dimensional complex Hilbert space `H` has two orthonormal
bases `E` and `R` (Mathlib's `HilbertBasis`, indexed by `ℕ`) such that `H_E ∩ H_R = {0}`. -/
def Statement : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H →
    ∃ E R : HilbertBasis ℕ ℂ H, ellOneSpace E ∩ ellOneSpace R = {0}

/-- The circle `ℝ/ℤ`. -/
abbrev C1 := AddCircle (1 : ℝ)

/-- Normalised Haar measure on the circle. -/
noncomputable abbrev mu : Measure C1 := haarAddCircle

/-- Unimodular numbers with real part `1/(n+1)`. -/
lemma exists_unimodular (n : ℕ) : ∃ c : ℂ, ‖c‖ = 1 ∧ c.re = 1 / ((n : ℝ) + 1) := by
  have h0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine ⟨⟨1 / ((n : ℝ) + 1), √(1 - (1 / ((n : ℝ) + 1)) ^ 2)⟩, ?_, rfl⟩
  have h2 : 0 ≤ 1 - (1 / ((n : ℝ) + 1)) ^ 2 := by nlinarith
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk,
    Real.mul_self_sqrt h2]
  ring

/-- A measurable level function on the circle such that every set `{N > n}` is, up to a null set,
a dense open set. -/
lemma exists_level : ∃ N : C1 → ℕ, Measurable N ∧
    ∀ n, ∃ W : Set C1, IsOpen W ∧ Dense W ∧ ∀ᵐ x ∂mu, x ∈ W → n < N x := by
  classical
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense C1
  have hD0 : mu D = 0 := hDc.measure_zero _
  have hU : ∀ n : ℕ, ∃ U ⊇ D, IsOpen U ∧ mu U < ((n : ℝ≥0∞) + 1)⁻¹ := fun n =>
    D.exists_isOpen_lt_of_lt _ (by rw [hD0]; exact ENNReal.inv_pos.mpr (by finiteness))
  choose U hDU hUo hUm using hU
  have hnull : mu (⋂ n, U n) = 0 := by
    refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) ?_
      fun n => (measure_mono (Set.iInter_subset _ n)).trans (hUm n).le) bot_le
    have := (tendsto_add_atTop_iff_nat 1).mpr ENNReal.tendsto_inv_nat_nhds_zero
    simpa using this
  have hex : ∀ x, ∃ n, x ∉ U n ∨ x ∈ ⋂ n, U n := by
    intro x
    by_cases h : x ∈ ⋂ n, U n
    · exact ⟨0, Or.inr h⟩
    · simp only [Set.mem_iInter, not_forall] at h
      exact ⟨h.choose, Or.inl h.choose_spec⟩
  refine ⟨fun x => Nat.find (hex x), measurable_find hex fun k => ?_, fun n => ?_⟩
  · exact (hUo k).measurableSet.compl.union (MeasurableSet.iInter fun n => (hUo n).measurableSet)
  · refine ⟨⋂ k ∈ Finset.range (n + 1), U k, isOpen_biInter_finset fun k _ => hUo k,
      hDd.mono (Set.subset_iInter₂ fun k _ => hDU k), ?_⟩
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx hxW
    rw [Nat.lt_find_iff]
    intro m hm h
    rcases h with h | h
    · exact h (Set.mem_iInter₂.mp hxW m (Finset.mem_range.mpr (by omega)))
    · exact hx h

/-- There is a measurable unimodular `h` on the circle such that `F = h G` almost everywhere with
`F, G` continuous forces `G = 0`. -/
lemma exists_wild : ∃ h : C1 → ℂ, Measurable h ∧ (∀ x, ‖h x‖ = 1) ∧
    ∀ F G : C(C1, ℂ), (∀ᵐ x ∂mu, F x = h x * G x) → G = 0 := by
  obtain ⟨N, hN, hW⟩ := exists_level
  choose c hc1 hcre using exists_unimodular
  refine ⟨fun x => c (N x), (measurable_from_nat (f := c)).comp hN, fun x => hc1 _, ?_⟩
  intro F G hFG
  have key : ∀ x, F x = c (N x) * G x →
      (F x * conj (G x)).re = 1 / ((N x : ℝ) + 1) * Complex.normSq (G x) := by
    intro x hx
    rw [hx, mul_assoc, Complex.mul_conj, Complex.re_mul_ofReal, hcre]
  by_contra hG
  have hne : ∃ x, G x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hG (ContinuousMap.ext hcon)
  have hVo : IsOpen {x | G x ≠ 0} := isOpen_ne_fun G.continuous continuous_const
  obtain ⟨x, hxV, hx⟩ : ∃ x, G x ≠ 0 ∧ F x = c (N x) * G x := by
    by_contra hcon
    push Not at hcon
    refine (hVo.measure_pos mu hne).ne' ?_
    refine measure_mono_null (fun y hy => ?_) (ae_iff.mp hFG)
    exact hcon y hy
  obtain ⟨W, hWo, hWd, hWN⟩ := hW (N x)
  set S : Set C1 := {y | 1 / ((N x : ℝ) + 2) * Complex.normSq (G y) < (F y * conj (G y)).re} with hS
  have hSo : IsOpen S := by
    apply isOpen_lt
    · exact continuous_const.mul (Complex.continuous_normSq.comp G.continuous)
    · exact Complex.continuous_re.comp
        (F.continuous.mul (Complex.continuous_conj.comp G.continuous))
  have hxS : x ∈ S := by
    rw [hS, Set.mem_ofPred_eq, key x hx]
    refine mul_lt_mul_of_pos_right ?_ (Complex.normSq_pos.mpr hxV)
    have h1 : (0 : ℝ) < (N x : ℝ) + 1 := by positivity
    have h2 : (N x : ℝ) + 1 < (N x : ℝ) + 2 := by linarith
    exact one_div_lt_one_div_of_lt h1 h2
  have hne2 : (S ∩ W).Nonempty := hWd.inter_open_nonempty S hSo ⟨x, hxS⟩
  refine ((hSo.inter hWo).measure_pos mu hne2).ne' ?_
  have hae : ∀ᵐ y ∂mu, y ∉ S ∩ W := by
    filter_upwards [hFG, hWN] with y hy hyW hySW
    have h1 : N x < N y := hyW hySW.2
    have h2 : 1 / ((N x : ℝ) + 2) * Complex.normSq (G y) < (F y * conj (G y)).re := hySW.1
    rw [key y hy] at h2
    have h3 : 1 / ((N y : ℝ) + 1) ≤ 1 / ((N x : ℝ) + 2) := by
      have : (N x : ℝ) + 1 ≤ N y := by exact_mod_cast h1
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    exact absurd h2 (not_lt.mpr (mul_le_mul_of_nonneg_right h3 (Complex.normSq_nonneg _)))
  exact measure_eq_zero_iff_ae_notMem.mpr hae

/-- The Hilbert space `L²(ℝ/ℤ)`. -/
noncomputable abbrev L2 := Lp ℂ 2 mu

/-- An `L²` function with absolutely summable Fourier coefficients is a.e. equal to a continuous
function. -/
lemma continuous_of_summable (f : L2) (hf : Summable fun n => ‖⟪fourierBasis n, f⟫_ℂ‖) :
    ∃ F : C(C1, ℂ), f =ᵐ[mu] F := by
  have h1 : Summable fun n : ℤ => ⟪fourierBasis n, f⟫_ℂ • (fourier n : C(C1, ℂ)) := by
    refine Summable.of_norm ?_
    simpa [norm_smul, fourier_norm] using hf
  refine ⟨∑' n : ℤ, ⟪fourierBasis n, f⟫_ℂ • (fourier n : C(C1, ℂ)), ?_⟩
  have h2 := h1.hasSum.mapL (ContinuousMap.toLp (E := ℂ) 2 mu ℂ)
  have h3 := (fourierBasis (T := (1 : ℝ))).hasSum_repr f
  have h4 : f = ContinuousMap.toLp (E := ℂ) 2 mu ℂ
      (∑' n : ℤ, ⟪fourierBasis n, f⟫_ℂ • (fourier n : C(C1, ℂ))) := by
    refine h3.unique ?_
    convert h2 using 2 with n
    rw [map_smul, HilbertBasis.repr_apply_apply, coe_fourierBasis]
  conv_lhs => rw [h4]
  exact ContinuousMap.coeFn_toLp mu _

/-- Multiplication by a bounded measurable function on `L²`. -/
lemma exists_mul (h : C1 → ℂ) (hm : Measurable h) (hn : ∀ x, ‖h x‖ = 1) (f : L2) :
    ∃ g : L2, g =ᵐ[mu] fun x => h x * f x := by
  have : MemLp (fun x => h x * f x) 2 mu := by
    refine (Lp.memLp f).of_le (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
    filter_upwards with x
    simp [hn]
  exact ⟨this.toLp _, this.coeFn_toLp⟩

/-- Two orthonormal bases of `L²(ℝ/ℤ)` such that no nonzero function has absolutely summable
coefficients with respect to both. -/
lemma exists_bases_L2 : ∃ A B : HilbertBasis ℤ ℂ L2, ∀ f : L2,
    Summable (fun n => ‖⟪A n, f⟫_ℂ‖) → Summable (fun n => ‖⟪B n, f⟫_ℂ‖) → f = 0 := by
  obtain ⟨h, hm, hn, hwild⟩ := exists_wild
  have hcm : Measurable fun x => conj (h x) := Complex.continuous_conj.measurable.comp hm
  have hcn : ∀ x, ‖conj (h x)‖ = 1 := fun x => by rw [RCLike.norm_conj, hn]
  have hcc : ∀ x, h x * conj (h x) = 1 := fun x => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
  choose M hM using exists_mul h hm hn
  choose M' hM' using exists_mul _ hcm hcn
  have adj : ∀ f g : L2, ⟪M f, g⟫_ℂ = ⟪f, M' g⟫_ℂ := by
    intro f g
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hM f, hM' g] with x h1 h2
    rw [h1, h2]
    simp only [RCLike.inner_apply, map_mul]
    ring
  have hMM : ∀ f, M' (M f) = f := by
    intro f
    refine Lp.ext ?_
    filter_upwards [hM f, hM' (M f)] with x h1 h2
    rw [h2, h1, ← mul_assoc, mul_comm (conj (h x)), hcc, one_mul]
  have hM0 : ∀ f, M' f = 0 → f = 0 := by
    intro f hf
    refine Lp.ext ?_
    have h0 := hM' f
    rw [hf] at h0
    filter_upwards [h0, Lp.coeFn_zero ℂ 2 mu] with x h1 h2
    rw [h2] at h1 ⊢
    have h3 : h x * (conj (h x) * f x) = 0 := by rw [← h1]; simp
    rwa [← mul_assoc, hcc, one_mul] at h3
  let A : HilbertBasis ℤ ℂ L2 := fourierBasis
  have ho : Orthonormal ℂ fun n => M (A n) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [adj, hMM]
    exact orthonormal_iff_ite.mp A.orthonormal i j
  have hspan : (Submodule.span ℂ (Set.range fun n => M (A n)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    apply hM0
    have h0 : ∀ n, ⟪A n, M' f⟫_ℂ = 0 := fun n => by
      rw [← adj]
      exact (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨n, rfl⟩)
    refine A.repr.map_eq_zero_iff.mp ?_
    ext n
    rw [HilbertBasis.repr_apply_apply, h0]
    rfl
  let B : HilbertBasis ℤ ℂ L2 := HilbertBasis.mkOfOrthogonalEqBot ho hspan
  have hB : ∀ n, B n = M (A n) := fun n => by
    simp only [B, HilbertBasis.coe_mkOfOrthogonalEqBot]
  refine ⟨A, B, fun f h1 h2 => ?_⟩
  obtain ⟨F, hF⟩ := continuous_of_summable f h1
  obtain ⟨G, hG⟩ := continuous_of_summable (M' f) (by simpa only [hB, adj] using h2)
  have hG0 : G = 0 := by
    refine hwild F G ?_
    filter_upwards [hF, hG, hM' f] with x h3 h4 h5
    rw [← h3, ← h4, h5, ← mul_assoc, hcc, one_mul]
  apply hM0
  refine Lp.ext ?_
  filter_upwards [hG, Lp.coeFn_zero ℂ 2 mu] with x h3 h4
  rw [h3, h4, hG0]
  rfl

/-- A separable infinite-dimensional Hilbert space has an orthonormal basis indexed by `ℤ`. -/
lemma exists_basis_int {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (hH : ¬ FiniteDimensional ℂ H) :
    ∃ (s : Set H) (_ : HilbertBasis s ℂ H), Nonempty (ℤ ≃ s) := by
  obtain ⟨s, b, hb⟩ := exists_hilbertBasis ℂ H
  have hs : Infinite s := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have := Fintype.ofFinite s
    exact hH (Module.Basis.finiteDimensional_of_finite b.toOrthonormalBasis.toBasis)
  have hdist : ∀ i j : s, i ≠ j → 1 ≤ dist (b i) (b j) := by
    intro i j hij
    have h1 : ⟪b i, b i - b j⟫_ℂ = 1 := by
      rw [inner_sub_right, b.orthonormal.2 hij, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
      simp
    have h2 := norm_inner_le_norm (𝕜 := ℂ) (b i) (b i - b j)
    rw [h1, b.orthonormal.1 i, one_mul, norm_one] at h2
    rwa [dist_eq_norm]
  have hcount : Countable s := by
    have hd : Pairwise (Function.onFun Disjoint fun i : s => Metric.ball (b i) (1 / 2)) := by
      intro i j hij
      exact Metric.ball_disjoint_ball (by linarith [hdist i j hij])
    exact hd.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
      (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  have : Denumerable s := Classical.choice (nonempty_denumerable s)
  exact ⟨s, b, ⟨Denumerable.equiv₂ ℤ s⟩⟩

/-- Reindexing of Hilbert bases. -/
lemma reindex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι κ : Type*} (b : HilbertBasis ι ℂ H) (e : κ ≃ ι) :
    ∃ b' : HilbertBasis κ ℂ H, ∀ k, b' k = b (e k) := by
  have ho : Orthonormal ℂ (fun k => b (e k)) := b.orthonormal.comp e e.injective
  have hr : Set.range (fun k => b (e k)) = Set.range b := e.surjective.range_comp b
  refine ⟨HilbertBasis.mk ho (by rw [hr, b.dense_span]), fun k => ?_⟩
  rw [HilbertBasis.coe_mk]

/-- The answer to the question is yes, in every separable infinite-dimensional complex Hilbert
space. -/
theorem solution : Statement := by
  intro H _ _ _ _ hH
  obtain ⟨A, B, hAB⟩ := exists_bases_L2
  obtain ⟨s, b, ⟨e⟩⟩ := exists_basis_int hH
  obtain ⟨b', -⟩ := reindex b e
  let V : H ≃ₗᵢ[ℂ] L2 := b'.repr.trans A.repr.symm
  have htrans : ∀ X : HilbertBasis ℤ ℂ L2, ∃ E : HilbertBasis ℕ ℂ H,
      ∀ x, Summable (fun n => ‖⟪x, E n⟫_ℂ‖) → Summable (fun n => ‖⟪X n, V x⟫_ℂ‖) := by
    intro X
    let X' : HilbertBasis ℤ ℂ H := ⟨V.trans X.repr⟩
    let j : ℕ ≃ ℤ := Denumerable.equiv₂ ℕ ℤ
    obtain ⟨E, hE⟩ := reindex X' j
    refine ⟨E, fun x hx => ?_⟩
    rw [← j.summable_iff]
    refine hx.congr fun n => ?_
    rw [hE, norm_inner_symm, ← HilbertBasis.repr_apply_apply, Function.comp_apply,
      ← HilbertBasis.repr_apply_apply]
    rfl
  obtain ⟨E, hE⟩ := htrans A
  obtain ⟨R, hR⟩ := htrans B
  refine ⟨E, R, Set.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · constructor <;> simp [ellOneSpace, summable_zero]
  · rintro x ⟨hx1, hx2⟩
    exact V.map_eq_zero_iff.mp (hAB (V x) (hE x hx1) (hR x hx2))

end Swarm
