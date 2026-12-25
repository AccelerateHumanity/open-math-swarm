import Mathlib

namespace Swarm

open Filter Topology
open scoped ENNReal InnerProductSpace

/-- A sequence `e` in a complex Hilbert space `H` is a Riesz basis if it is the image of an
orthonormal (Hilbert) basis of `H` under a bounded invertible linear operator of `H` onto itself. -/
def IsRieszBasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : ℕ → H) : Prop :=
  ∃ (b : HilbertBasis ℕ ℂ H) (T : H ≃L[ℂ] H), ∀ n, e n = T (b n)

/-- `M ⊆ H` is `ℓ¹`-bounded if there is a Riesz basis `e` of `H` such that
`sup_{x ∈ M} ∑ₙ |⟨x, eₙ⟩| < ∞` (sums and supremum taken in `[0, ∞]`). -/
def IsEllOneBounded {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : Set H) : Prop :=
  ∃ e : ℕ → H, IsRieszBasis e ∧ ⨆ x ∈ M, ∑' n, ‖⟪x, e n⟫_ℂ‖ₑ < ⊤

/-- Conjecture 4.10 of C. Heil and P.-T. Yu, *ℓ¹-bounded sets*, arXiv:2307.05536:
if `H` is a separable infinite-dimensional complex Hilbert space and `M` is a bounded subset of `H`
that is uniformly separated, meaning `inf_{x ≠ y ∈ M} ‖x - y‖ ≠ 0` (`Set.einfsep M` is this infimum
taken in `[0, ∞]`), then `M` is `ℓ¹`-bounded. -/
def Statement : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H →
    ∀ M : Set H, Bornology.IsBounded M → M.einfsep ≠ 0 → IsEllOneBounded M

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Some choice of signs makes the signed sum at least as large as in the orthogonal case. -/
lemma exists_signs (g : ℕ → H) (K : Finset ℕ) :
    ∃ ε : ℕ → ℂ, (∀ k, ‖ε k‖ = 1) ∧ ∑ k ∈ K, ‖g k‖ ^ 2 ≤ ‖∑ k ∈ K, ε k • g k‖ ^ 2 := by
  classical
  induction K using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, by simp, by simp⟩
  | insert a K ha ih =>
    obtain ⟨ε, h1, h2⟩ := ih
    have key : ∀ s : ℂ, ∑ k ∈ insert a K, (Function.update ε a s) k • g k
        = s • g a + ∑ k ∈ K, ε k • g k := by
      intro s
      rw [Finset.sum_insert ha, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hk ha)]
    have hn : ∀ s : ℂ, ‖s‖ = 1 → ∀ k, ‖(Function.update ε a s) k‖ = 1 := by
      intro s hs k
      by_cases h : k = a
      · subst h; simpa using hs
      · rw [Function.update_of_ne h]; exact h1 k
    have par := parallelogram_law_with_norm ℂ (∑ k ∈ K, ε k • g k) (g a)
    by_cases h : ‖(∑ k ∈ K, ε k • g k) - g a‖ ≤ ‖(∑ k ∈ K, ε k • g k) + g a‖
    · refine ⟨Function.update ε a 1, hn 1 (by simp), ?_⟩
      rw [key, Finset.sum_insert ha, one_smul, add_comm (g a)]
      nlinarith [norm_nonneg ((∑ k ∈ K, ε k • g k) - g a)]
    · refine ⟨Function.update ε a (-1), hn (-1) (by simp), ?_⟩
      rw [key, Finset.sum_insert ha, neg_one_smul, neg_add_eq_sub]
      push Not at h
      nlinarith [norm_nonneg ((∑ k ∈ K, ε k • g k) + g a)]

/-- If `∑_{k ∈ K} |⟨x, f k⟩| ≤ C` on the unit ball of `S`, then the projections of the `f k`
to `S` have square sum at most `C²`. -/
lemma sum_proj_le (S : Submodule ℂ H) [S.HasOrthogonalProjection] (f : ℕ → H) (C : ℝ)
    (K : Finset ℕ) (h : ∀ x ∈ S, ‖x‖ ≤ 1 → ∑ k ∈ K, ‖⟪x, f k⟫_ℂ‖ ≤ C) :
    ∑ k ∈ K, ‖S.starProjection (f k)‖ ^ 2 ≤ C ^ 2 := by
  obtain ⟨ε, h1, h2⟩ := exists_signs (fun k => S.starProjection (f k)) K
  refine h2.trans ?_
  set y := ∑ k ∈ K, ε k • S.starProjection (f k) with hy
  have hyS : y ∈ S := S.sum_mem fun k _ => S.smul_mem _ (S.starProjection_apply_mem _)
  have hC : 0 ≤ C := by simpa using h 0 S.zero_mem (by simp)
  have hle : ‖y‖ ≤ C := by
    by_cases h0 : ‖y‖ = 0
    · rw [h0]; exact hC
    have hpos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hx := h (((‖y‖⁻¹ : ℝ) : ℂ) • y) (S.smul_mem _ hyS) (by
      rw [norm_smul]; simp [h0])
    have e1 : ∑ k ∈ K, ‖⟪((‖y‖⁻¹ : ℝ) : ℂ) • y, f k⟫_ℂ‖ = ‖y‖⁻¹ * ∑ k ∈ K, ‖⟪y, f k⟫_ℂ‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_smul_left, norm_mul]; simp
    have e2 : ‖y‖ ^ 2 ≤ ∑ k ∈ K, ‖⟪y, f k⟫_ℂ‖ := by
      have : ‖⟪y, y⟫_ℂ‖ = ‖y‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]; simp
      rw [← this]
      conv_lhs => rw [hy]
      rw [← hy, inner_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [inner_smul_right, norm_mul, h1, one_mul,
        ← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr hyS]
    rw [e1, inv_mul_le_iff₀ hpos] at hx
    nlinarith
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- The members of an orthonormal sequence tend weakly to `0`. -/
lemma tendsto_inner_zero {u : ℕ → H} (hu : Orthonormal ℂ u) (z : H) :
    Tendsto (fun n => ⟪u n, z⟫_ℂ) atTop (𝓝 0) := by
  have h := (hu.inner_products_summable z).tendsto_atTop_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h2 := (Real.continuous_sqrt.tendsto 0).comp h
  simpa [Function.comp_def, Real.sqrt_sq] using h2

/-- Core contradiction: a sequence with a lower frame bound on an orthonormal sequence of `S`
cannot be `ℓ¹`-bounded on the unit ball of `S`. -/
lemma no_bound (S : Submodule ℂ H) [S.HasOrthogonalProjection] (f : ℕ → H) (C A : ℝ) (hA : 0 < A)
    (v : ℕ → H) (hv : Orthonormal ℂ v) (hvS : ∀ j, v j ∈ S)
    (hf : ∀ j, ∃ s, A ≤ s ∧ HasSum (fun k => ‖⟪v j, f k⟫_ℂ‖ ^ 2) s)
    (h : ∀ K : Finset ℕ, ∀ x ∈ S, ‖x‖ ≤ 1 → ∑ k ∈ K, ‖⟪x, f k⟫_ℂ‖ ≤ C) : False := by
  have main : ∀ N : ℕ, (N : ℝ) * A ≤ C ^ 2 := by
    intro N
    choose s hs1 hs2 using hf
    have hsum : HasSum (fun k => ∑ j ∈ Finset.range N, ‖⟪v j, f k⟫_ℂ‖ ^ 2)
        (∑ j ∈ Finset.range N, s j) := hasSum_sum fun j _ => hs2 j
    have hle : ∑ j ∈ Finset.range N, s j ≤ C ^ 2 := by
      refine hasSum_le_of_sum_le hsum fun K => ?_
      refine le_trans (Finset.sum_le_sum fun k _ => ?_) (sum_proj_le S f C K (h K))
      have hb := hv.sum_inner_products_le (s := Finset.range N) (S.starProjection (f k))
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) hb
      rw [← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (hvS j)]
    refine le_trans ?_ hle
    calc (N : ℝ) * A = ∑ j ∈ Finset.range N, A := by simp
      _ ≤ _ := Finset.sum_le_sum fun j _ => hs1 j
  obtain ⟨N, hN⟩ := exists_nat_gt (C ^ 2 / A)
  rw [div_lt_iff₀ hA] at hN
  exact absurd (main N) (not_le.mpr hN)

/-- A Riesz basis has a positive lower frame bound (stated on unit vectors). -/
lemma riesz_lower [CompleteSpace H] {e : ℕ → H} (he : IsRieszBasis e) :
    ∃ A : ℝ, 0 < A ∧ ∀ x : H, ‖x‖ = 1 → ∃ s, A ≤ s ∧ HasSum (fun k => ‖⟪x, e k⟫_ℂ‖ ^ 2) s := by
  obtain ⟨b, T, hT⟩ := he
  set c : ℝ := ‖(T.symm : H →L[ℂ] H)‖ + 1 with hc
  have hcpos : 0 < c := by positivity
  refine ⟨(c ^ 2)⁻¹, by positivity, fun x hx => ?_⟩
  set y := ContinuousLinearMap.adjoint (T : H →L[ℂ] H) x with hy
  refine ⟨‖y‖ ^ 2, ?_, ?_⟩
  · have h1 : ‖x‖ ^ 2 ≤ ‖y‖ * (c * ‖x‖) := by
      have : ⟪x, x⟫_ℂ = ⟪y, T.symm x⟫_ℂ := by
        rw [hy, ContinuousLinearMap.adjoint_inner_left]; simp
      have h2 : ‖⟪x, x⟫_ℂ‖ = ‖x‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp
      rw [← h2, this]
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      refine ((T.symm : H →L[ℂ] H).le_opNorm x).trans ?_
      exact mul_le_mul_of_nonneg_right (by simp [hc]) (norm_nonneg _)
    rw [hx] at h1
    rw [inv_le_iff_one_le_mul₀ (by positivity), ← mul_pow]
    exact one_le_pow₀ (by linarith)
  · have h := b.hasSum_inner_mul_inner y y
    have h' := (Complex.hasSum_re h)
    have e0 : (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [e0] at h'
    refine h'.congr_fun ?_ |> id
    intro k
    have : ⟪x, e k⟫_ℂ = ⟪y, b k⟫_ℂ := by
      rw [hT, hy, ContinuousLinearMap.adjoint_inner_left]; simp
    rw [this, ← inner_conj_symm (b k) y, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast

/-- An infinite-dimensional Hilbert space contains orthonormal families `v j`, `u (m, n)`,
orthogonal to each other. -/
lemma exists_family [CompleteSpace H] (hH : ¬ FiniteDimensional ℂ H) :
    ∃ w : ℕ ⊕ (ℕ × ℕ) → H, Orthonormal ℂ w := by
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ H
  have hs : Infinite s := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have := Fintype.ofFinite s
    exact hH (Module.Basis.finiteDimensional_of_finite b.toOrthonormalBasis.toBasis)
  obtain ⟨g⟩ : Nonempty (ℕ ⊕ (ℕ × ℕ) ↪ s) :=
    ⟨(Equiv.toEmbedding (Denumerable.eqv _)).trans (Infinite.natEmbedding s)⟩
  exact ⟨b ∘ g, b.orthonormal.comp g g.injective⟩

/-- In *every* separable infinite-dimensional complex Hilbert space there is a bounded set with
mutual distances at least `1` that is not `ℓ¹`-bounded. -/
theorem counterexample [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hH : ¬ FiniteDimensional ℂ H) :
    ∃ M : Set H, Bornology.IsBounded M ∧ (∀ x ∈ M, ∀ y ∈ M, x ≠ y → 1 ≤ dist x y) ∧
      ¬ IsEllOneBounded M := by
  obtain ⟨w, hw⟩ := exists_family hH
  set u : ℕ × ℕ → H := fun p => w (Sum.inr p) with hu
  have huo : Orthonormal ℂ u := hw.comp _ Sum.inr_injective
  have hvo : Orthonormal ℂ (fun j => w (Sum.inl j)) := hw.comp _ Sum.inl_injective
  set S : Submodule ℂ H := (Submodule.span ℂ (Set.range u))ᗮ with hS
  have hSu : ∀ x ∈ S, ∀ p, ⟪u p, x⟫_ℂ = 0 := fun x hx p =>
    (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span ⟨p, rfl⟩)
  have hvS : ∀ j, w (Sum.inl j) ∈ S := by
    intro j
    rw [hS, Submodule.mem_orthogonal]
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨p, rfl⟩ := hz; exact hw.2 (by simp)
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul a z _ hz => rw [inner_smul_left, hz, mul_zero]
  let B : Set H := {x | x ∈ S ∧ ‖x‖ ≤ 1}
  have : Nonempty B := ⟨⟨0, S.zero_mem, by simp⟩⟩
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  let d : ℕ → B := TopologicalSpace.denseSeq B
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq B
  refine ⟨Set.range fun p : ℕ × ℕ => (d p.1 : H) + u p, ?_, ?_, ?_⟩
  · refine isBounded_iff_forall_norm_le.mpr ⟨2, ?_⟩
    rintro _ ⟨p, rfl⟩
    have h1 := (d p.1).2.2
    have h2 := huo.1 p
    calc _ ≤ ‖(d p.1 : H)‖ + ‖u p‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hne
    have hpq : p ≠ q := fun h => hne (by rw [h])
    have h1 : ⟪u p, ((d p.1 : H) + u p) - ((d q.1 : H) + u q)⟫_ℂ = 1 := by
      rw [inner_sub_right, inner_add_right, inner_add_right, hSu _ (d p.1).2.1,
        hSu _ (d q.1).2.1, huo.2 hpq, inner_self_eq_norm_sq_to_K, huo.1 p]
      simp
    have h2 := norm_inner_le_norm (𝕜 := ℂ) (u p) (((d p.1 : H) + u p) - ((d q.1 : H) + u q))
    rw [h1, huo.1 p, one_mul, norm_one] at h2
    rw [dist_eq_norm]
    exact h2
  · rintro ⟨e, he, hsup⟩
    set R := ⨆ x ∈ Set.range (fun p : ℕ × ℕ => (d p.1 : H) + u p), ∑' n, ‖⟪x, e n⟫_ℂ‖ₑ with hR
    obtain ⟨A, hA, hlow⟩ := riesz_lower he
    have hfin : ∀ K : Finset ℕ, ∀ p : ℕ × ℕ,
        ∑ k ∈ K, ‖⟪(d p.1 : H) + u p, e k⟫_ℂ‖ ≤ R.toReal := by
      intro K p
      have h1 : ∑ k ∈ K, ‖⟪(d p.1 : H) + u p, e k⟫_ℂ‖ₑ ≤ R :=
        (sum_le_tsum K).trans
          (le_iSup₂_of_le (f := fun x _ => ∑' n, ‖⟪x, e n⟫_ℂ‖ₑ) _ ⟨p, rfl⟩ le_rfl)
      have h2 := ENNReal.toReal_mono hsup.ne h1
      rw [ENNReal.toReal_sum (fun _ _ => eNorm_ne_top)] at h2
      simpa using h2
    have hdense : ∀ K : Finset ℕ, ∀ m : ℕ, ∑ k ∈ K, ‖⟪(d m : H), e k⟫_ℂ‖ ≤ R.toReal := by
      intro K m
      have ht : Tendsto (fun n => ∑ k ∈ K, ‖⟪(d m : H) + u (m, n), e k⟫_ℂ‖) atTop
          (𝓝 (∑ k ∈ K, ‖⟪(d m : H), e k⟫_ℂ‖)) := by
        refine tendsto_finsetSum _ fun k _ => ?_
        have h0 := tendsto_inner_zero
          (huo.comp (fun n : ℕ => (m, n)) (fun a b h => (Prod.mk.inj h).2)) (e k)
        have h1 := (h0.const_add ⟪(d m : H), e k⟫_ℂ).norm
        simpa [inner_add_left, Function.comp_def] using h1
      exact le_of_tendsto' ht fun n => hfin K (m, n)
    refine no_bound S e R.toReal A hA _ hvo hvS (fun j => hlow _ (hvo.1 j)) ?_
    intro K x hx hx1
    have hcl : IsClosed {z : B | ∑ k ∈ K, ‖⟪(z : H), e k⟫_ℂ‖ ≤ R.toReal} := by
      refine isClosed_le ?_ continuous_const
      fun_prop
    exact hd.induction_on (p := fun z : B => ∑ k ∈ K, ‖⟪(z : H), e k⟫_ℂ‖ ≤ R.toReal)
      ⟨x, hx, hx1⟩ hcl (hdense K)

end

/-- Conjecture 4.10 is false. -/
theorem solution : ¬ Statement := by
  intro hst
  let L := lp (fun _ : ℕ => ℂ) 2
  let b : HilbertBasis ℕ ℂ L := ⟨LinearIsometryEquiv.refl ℂ L⟩
  have : TopologicalSpace.SeparableSpace L := by
    have h1 : TopologicalSpace.IsSeparable (Set.range b) := (Set.countable_range b).isSeparable
    have h2 := (h1.span (R := ℂ)).closure
    have h3 : closure ((Submodule.span ℂ (Set.range b) : Submodule ℂ L) : Set L) = Set.univ := by
      rw [← Submodule.topologicalClosure_coe, b.dense_span]; rfl
    rw [h3] at h2
    exact TopologicalSpace.isSeparable_univ_iff.mp h2
  have hinf : ¬ FiniteDimensional ℂ L := by
    intro h
    have := b.orthonormal.linearIndependent.finite
    exact not_finite ℕ
  obtain ⟨M, hM1, hM2, hM3⟩ := counterexample (H := L) hinf
  refine hM3 (hst L hinf M hM1 ?_)
  have : (1 : ℝ≥0∞) ≤ M.einfsep := by
    rw [Set.le_einfsep_iff]
    intro x hx y hy hxy
    rw [edist_dist]
    exact ENNReal.one_le_ofReal.mpr (hM2 x hx y hy hxy)
  exact (lt_of_lt_of_le one_pos this).ne'

end Swarm
