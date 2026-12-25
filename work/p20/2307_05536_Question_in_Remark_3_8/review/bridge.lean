import Mathlib

namespace Swarm

open scoped InnerProductSpace

/-- A sequence `e` in a complex Hilbert space `H` is a Riesz basis if it is the image of an
orthonormal (Hilbert) basis of `H` under a bounded invertible linear operator of `H` onto itself. -/
def IsRieszBasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : ℕ → H) : Prop :=
  ∃ (b : HilbertBasis ℕ ℂ H) (T : H ≃L[ℂ] H), ∀ n, e n = T (b n)

/-- The space `H_E = {x ∈ H : ∑ₙ |⟨x, eₙ⟩| < ∞}` of a sequence `E = (eₙ)`. -/
def HE {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e : ℕ → H) : Set H :=
  {x | Summable fun n => ‖⟪x, e n⟫_ℂ‖}

/-- The question in Remark 3.8 of C. Heil and P.-T. Yu, *ℓ¹-bounded sets*, arXiv:2307.05536,
answered affirmatively: if `H` is a separable infinite-dimensional complex Hilbert space, then for
every Riesz basis `E` of `H` there is a Riesz basis `R` of `H` such that `H_E` is a proper subset
of `H_R`. -/
def Statement : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H →
    ∀ E : ℕ → H, IsRieszBasis E → ∃ R : ℕ → H, IsRieszBasis R ∧ HE E ⊂ HE R

/-- Halving the index and the value preserves sums. -/
lemma hasSum_half {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {c : ℕ → F} {s : F}
    (h : HasSum c s) : HasSum (fun n => (1 / 2 : ℝ) • c (n / 2)) s := by
  have h' : HasSum (fun n => (1 / 2 : ℝ) • c n) ((1 / 2 : ℝ) • s) := h.const_smul _
  have := HasSum.even_add_odd (f := fun n => (1 / 2 : ℝ) • c (n / 2))
    (m := (1 / 2 : ℝ) • s) (m' := (1 / 2 : ℝ) • s)
    (by convert h' using 4; omega) (by convert h' using 4; omega)
  rwa [← add_smul, add_halves, one_smul] at this

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The vectors `(b₂ₘ + b₂ₘ₊₁)/√2` are orthonormal. -/
lemma orthonormal_pairs (b : HilbertBasis ℕ ℂ H) :
    Orthonormal ℂ fun m : ℕ => ((√2 : ℝ) : ℂ)⁻¹ • (b (2 * m) + b (2 * m + 1)) := by
  classical
  have hs : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [orthonormal_iff_ite]
  intro i j
  have hb := orthonormal_iff_ite.1 b.orthonormal
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, map_inv₀, Complex.conj_ofReal, hs]
  simp only [inner_add_left, inner_add_right, hb]
  by_cases h : i = j
  · subst h; simp; norm_num
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h]
    simp

/-- The operator `bₙ ↦ ½ b_{⌊n/2⌋}` is bounded with norm less than one. -/
lemma exists_shift (b : HilbertBasis ℕ ℂ H) :
    ∃ W : H →L[ℂ] H, ‖W‖ < 1 ∧ ∀ n, W (b n) = (1 / 2 : ℂ) • b (n / 2) := by
  classical
  have ho := orthonormal_pairs b
  let J : H →ₗᵢ[ℂ] H := ho.orthogonalFamily.linearIsometry.comp b.repr.toLinearIsometry
  have hJ : ∀ m, J (b m) = ((√2 : ℝ) : ℂ)⁻¹ • (b (2 * m) + b (2 * m + 1)) := by
    intro m
    simp [J, b.repr_self, OrthogonalFamily.linearIsometry_apply_single]
  have hs : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  refine ⟨((√2 : ℝ) : ℂ)⁻¹ • ContinuousLinearMap.adjoint J.toContinuousLinearMap, ?_, ?_⟩
  · rw [norm_smul, LinearIsometryEquiv.norm_map]
    have h1 : ‖J.toContinuousLinearMap‖ ≤ 1 := J.norm_toContinuousLinearMap_le
    have h2 : ‖((√2 : ℝ) : ℂ)⁻¹‖ < 1 := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt] <;> norm_num)
    nlinarith [norm_nonneg J.toContinuousLinearMap, norm_nonneg (((√2 : ℝ) : ℂ)⁻¹)]
  · intro n
    apply b.repr.injective
    ext m
    have hb := orthonormal_iff_ite.1 b.orthonormal
    rw [b.repr_apply_apply, b.repr_apply_apply, smul_apply, inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap, hJ,
      inner_smul_left, ← mul_assoc, map_inv₀, Complex.conj_ofReal, hs, inner_smul_right,
      inner_add_left, hb, hb, hb]
    congr 1
    by_cases h : m = n / 2
    · rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h]; simp
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left h]; simp
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h]; simp

/-- For every Riesz basis `E`, the sequence `rₙ = eₙ - ½ e_{⌊n/2⌋}` is a Riesz basis and
`H_E` is a proper subset of `H_R`. -/
theorem explicit (E : ℕ → H) (hE : IsRieszBasis E) :
    IsRieszBasis (fun n => E n - (1 / 2 : ℂ) • E (n / 2)) ∧
      HE E ⊂ HE (fun n => E n - (1 / 2 : ℂ) • E (n / 2)) := by
  classical
  obtain ⟨b, T, hT⟩ := hE
  obtain ⟨W, hW1, hW⟩ := exists_shift b
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hW1
  let A : H ≃L[ℂ] H := (ContinuousLinearEquiv.unitsEquiv ℂ H u).trans T
  have hA : ∀ n, E n - (1 / 2 : ℂ) • E (n / 2) = A (b n) := by
    intro n
    have : ContinuousLinearEquiv.unitsEquiv ℂ H u (b n) = b n - (1 / 2 : ℂ) • b (n / 2) := by
      rw [ContinuousLinearEquiv.unitsEquiv_apply, hu, sub_apply, hW]; rfl
    rw [ContinuousLinearEquiv.trans_apply, this, map_sub, map_smul, hT, hT]
  have hin : ∀ x n, ⟪x, E n - (1 / 2 : ℂ) • E (n / 2)⟫_ℂ
      = ⟪x, E n⟫_ℂ - (1 / 2 : ℝ) • ⟪x, E (n / 2)⟫_ℂ := by
    intro x n
    rw [inner_sub_right, inner_smul_right, Complex.real_smul]; norm_num
  refine ⟨⟨b, A, hA⟩, (Set.ssubset_iff_of_subset ?_).2 ?_⟩
  · intro x hx
    have hx' : Summable fun n => ‖⟪x, E n⟫_ℂ‖ := hx
    have h2 := (hasSum_half hx'.hasSum).summable
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hx'.add h2)
    rw [hin]
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_smul]; norm_num
  · let x : H := ContinuousLinearMap.adjoint (A.symm : H →L[ℂ] H) (b 1)
    have hx : ∀ n, ⟪x, E n - (1 / 2 : ℂ) • E (n / 2)⟫_ℂ = if n = 1 then 1 else 0 := by
      intro n
      rw [hA, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearEquiv.coe_coe,
        A.symm_apply_apply, orthonormal_iff_ite.1 b.orthonormal]
      simp [eq_comm]
    refine ⟨x, ?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := {1}) fun n hn => ?_
      have hn' : n ≠ 1 := by simpa using hn
      rw [hx, ite_eq_right hn', norm_zero]
    · intro h
      have h' : Summable fun n => ‖⟪x, E n⟫_ℂ‖ := h
      have hs := h'.of_norm.hasSum
      have h0 := hs.sub (hasSum_half hs)
      simp only [← hin, hx, sub_self] at h0
      exact one_ne_zero ((hasSum_ite_eq 1 (1 : ℂ)).unique h0)

end

theorem solution : Statement := by
  intro H _ _ _ _ _ E hE
  exact ⟨_, explicit E hE⟩


/-! Reviewer's bridge lemmas: the definitions unfold to the paper's wording. -/
section Review
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The inner product used in `HE` is the one of the inner product space; membership means that
the partial sums `∑_{n<N} |⟨x,eₙ⟩|` are bounded. -/
theorem mem_HE_iff (e : ℕ → H) (x : H) :
    x ∈ HE e ↔ ∃ C : ℝ, ∀ N, ∑ n ∈ Finset.range N,
      ‖(InnerProductSpace.toInner (𝕜 := ℂ) (E := H)).inner x (e n)‖ ≤ C := by
  constructor
  · intro h
    have h' : Summable fun n => ‖(InnerProductSpace.toInner (𝕜 := ℂ) (E := H)).inner x (e n)‖ := h
    exact ⟨_, fun N => h'.sum_le_tsum _ (fun _ _ => norm_nonneg _)⟩
  · rintro ⟨C, hC⟩
    exact summable_of_sum_range_le (fun _ => norm_nonneg _) hC

/-- `IsRieszBasis` in textbook words: image of a complete orthonormal sequence under a bounded
linear bijection. -/
theorem isRieszBasis_iff [CompleteSpace H] (e : ℕ → H) :
    IsRieszBasis e ↔ ∃ (v : ℕ → H) (T : H →L[ℂ] H), Orthonormal ℂ v ∧
      Dense (Submodule.span ℂ (Set.range v) : Set H) ∧ Function.Bijective T ∧
      ∀ n, e n = T (v n) := by
  constructor
  · rintro ⟨b, T, h⟩
    exact ⟨b, T, b.orthonormal, Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span,
      T.bijective, h⟩
  · rintro ⟨v, T, hv, hd, hT, h⟩
    refine ⟨HilbertBasis.mk hv (Submodule.dense_iff_topologicalClosure_eq_top.1 hd).ge,
      ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.2 hT.1)
        (LinearMap.range_eq_top.2 hT.2), fun n => ?_⟩
    simp [h]

/-- Nonvacuous: every space in the statement has a Riesz basis. -/
theorem exists_isRieszBasis [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hH : ¬ FiniteDimensional ℂ H) : ∃ e : ℕ → H, IsRieszBasis e := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℂ H
  have hc : Countable w := by
    have ho := b.orthonormal
    refine (Set.countable_iff_exists_injective.1 ?_ |> fun ⟨f, hf⟩ => ⟨f, hf⟩)
    have : Pairwise fun i j : w => 1 ≤ dist (b i) (b j) := by
      intro i j hij
      have h1 : ‖b i - b j‖ ^ 2 = 2 := by
        rw [@norm_sub_sq ℂ, ho.2 hij, ho.1, ho.1]; norm_num
      rw [dist_eq_norm]; nlinarith [norm_nonneg (b i - b j)]
    have hd : Pairwise (Function.onFun Disjoint fun i : w => Metric.ball (b i) (1/2)) := by
      intro i j hij
      exact Metric.ball_disjoint_ball (by linarith [this hij])
    have := Pairwise.countable_of_isOpen_disjoint hd (fun _ => Metric.isOpen_ball)
      (fun i => ⟨b i, by simp⟩)
    exact Set.countable_coe_iff.1 this
  have hi : Infinite w := by
    by_contra hf
    have := not_infinite_iff_finite.1 hf
    have := Fintype.ofFinite w
    exact hH (b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite)
  obtain ⟨f⟩ := nonempty_equiv_of_countable (α := ℕ) (β := w)
  refine ⟨fun n => b (f n), (isRieszBasis_iff _).2 ⟨fun n => b (f n), .id ℂ H,
    b.orthonormal.comp f f.injective, ?_, Function.bijective_id, fun _ => rfl⟩⟩
  have : Set.range (fun n => b (f n)) = Set.range b := f.surjective.range_comp b
  rw [this]
  exact Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span

end Review
end Swarm
#print axioms Swarm.mem_HE_iff
#print axioms Swarm.isRieszBasis_iff
#print axioms Swarm.exists_isRieszBasis
