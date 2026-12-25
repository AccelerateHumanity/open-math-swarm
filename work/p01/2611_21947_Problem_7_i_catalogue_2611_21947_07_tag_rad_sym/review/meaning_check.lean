import Swarm.Cown_arXiv_2611_21947_Problem_7_i_68bfd7fc
/-! Checks that the definitions in solution.lean mean what the paper says. -/
namespace Swarm
open Set
open scoped ENNReal

/-- (1) of the paper, literally: `a` any affine map (not assumed bijective), ratio `l > 0`
(no assumption `1 ≤ l`). -/
noncomputable def dPaper {n : ℕ} (C D : Set (Euc n)) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ l : ℝ, r = ENNReal.ofReal l ∧ 0 < l ∧
    ∃ (a : Euc n →ᵃ[ℝ] Euc n) (p : Euc n),
      D ⊆ a '' C ∧ a '' C ⊆ AffineMap.homothety p l '' D}

theorem one_le_ratio {n : ℕ} (hn : 1 ≤ n) {D : Set (Euc n)} (hD : IsSymBody D) {l : ℝ}
    (hl : 0 < l) {p : Euc n} (h : D ⊆ AffineMap.homothety p l '' D) : 1 ≤ l := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hb := hD.compact.isBounded
  have h1 : Metric.diam D ≤ l * Metric.diam D := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    intro x hx y hy
    obtain ⟨x', hx', rfl⟩ := h hx
    obtain ⟨y', hy', rfl⟩ := h hy
    have : dist (AffineMap.homothety p l x') (AffineMap.homothety p l y') = l * dist x' y' := by
      simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, dist_add_right,
        dist_smul₀, dist_sub_right, Real.norm_eq_abs, abs_of_pos hl]
    rw [this]
    exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hb hx' hy') hl.le
  have h2 : 0 < Metric.diam D := by
    refine Metric.diam_pos ?_ hb
    obtain ⟨x, hx⟩ := hD.interior_nonempty
    exact (infinite_of_mem_nhds x (mem_interior_iff_mem_nhds.1 hx)).nontrivial
  nlinarith

theorem dBM_eq_dPaper {n : ℕ} (hn : 1 ≤ n) {C D : Set (Euc n)} (hD : IsSymBody D) :
    dBM C D = dPaper C D := by
  unfold dBM dPaper
  congr 1
  ext r
  constructor
  · rintro ⟨l, rfl, hl, a, p, h1, h2⟩
    exact ⟨l, rfl, by linarith, a.toAffineMap, p, h1, h2⟩
  · rintro ⟨l, rfl, hl, a, p, h1, h2⟩
    have hs : Function.Surjective a := by
      rw [← AffineMap.range_eq_top_iff_surjective] <;> try infer_instance
      have : affineSpan ℝ D ≤ (⊤ : AffineSubspace ℝ (Euc n)).map a := by
        rw [affineSpan_le]
        intro x hx
        obtain ⟨y, _, rfl⟩ := h1 hx
        exact ⟨y, trivial, rfl⟩
      have hT : affineSpan ℝ D = ⊤ := by
        refine top_le_iff.1 ?_
        rw [← isOpen_interior.affineSpan_eq_top hD.interior_nonempty]
        exact affineSpan_mono ℝ interior_subset
      rw [hT] at this
      refine eq_top_iff.2 fun x _ => ?_
      obtain ⟨y, _, h⟩ := this (AffineSubspace.mem_top ℝ _ x)
      exact ⟨y, h⟩
    have hls : Function.Surjective a.linear := (AffineMap.linear_surjective_iff a).2 hs
    have hb : Function.Bijective a := by
      rw [← AffineMap.linear_bijective_iff]
      exact ⟨LinearMap.injective_iff_surjective.2 hls, hls⟩
    exact ⟨l, rfl, one_le_ratio hn hD hl (h1.trans h2), AffineEquiv.ofBijective hb, p,
      by simpa using h1, by simpa using h2⟩

/-- `dBM ≥ 1`, so the radius is not small for a silly reason. -/
theorem one_le_radius (n : ℕ) : 1 ≤ radius n := by
  refine le_iInf fun K => le_iSup_of_le K (le_sInf ?_)
  rintro r ⟨l, rfl, hl, -⟩
  simpa using hl

/-- What the theorem gives: one centre `K` and one `ρ < √n` serving all `L`,
with the literal distance of the paper. -/
theorem unfolded (n : ℕ) (hn : 3 ≤ n) : ∃ K : Set (Euc n), IsSymBody K ∧ ∃ ρ : ℝ, 1 ≤ ρ ∧
    ρ < Real.sqrt n ∧ ∀ L, IsSymBody L → dPaper K L ≤ ENNReal.ofReal ρ := by
  have h := solution n hn
  have h1 := one_le_radius n
  unfold radius at h
  obtain ⟨K, hK⟩ := iInf_lt_iff.1 h
  have hK1 : 1 ≤ ⨆ L : {L : Set (Euc n) // IsSymBody L}, dBM K.1 L.1 := h1.trans (iInf_le _ K)
  have hf := ne_top_of_lt hK
  refine ⟨K, K.2, _, ?_, (ENNReal.lt_ofReal_iff_toReal_lt hf).1 hK, fun L hL => ?_⟩
  · simpa using ENNReal.toReal_mono hf hK1
  · rw [ENNReal.ofReal_toReal hf, ← dBM_eq_dPaper (by lia) hL]
    exact le_iSup (fun L : {L : Set (Euc n) // IsSymBody L} => dBM K.1 L.1) ⟨L, hL⟩

#print IsSymBody
#print axioms dBM_eq_dPaper
#print axioms unfolded
end Swarm
