import FormalConjectures.Books.OpenProblemsInTopologyII.Chapter19

/-!
# `IsTotallyMAD` is never satisfied

A countably infinite subfamily `ℬ` of a MAD family is totally bounded with respect to itself:
for any infinite `ℬ' ⊆ ℬ` and any `h`, a member `B ∈ ℬ'` meets the union in `B \ Iio (h B)`.
Hence no family is `IsTotallyMAD`, and `problem_410` is false.
-/

open Set Cardinal OpenProblemsInTopologyII.Chapter19

namespace Swarm

theorem not_isTotallyMAD (𝒜 : Set (Set ℕ)) : ¬ IsTotallyMAD 𝒜 := by
  rintro ⟨hMAD, hT⟩
  have hinf : 𝒜.Infinite := hMAD.1.1
  have hmem : ∀ A ∈ 𝒜, A.Infinite := hMAD.1.2.1
  obtain ⟨ℬ, hℬsub, hℬinf, hℬcount⟩ : ∃ ℬ ⊆ 𝒜, ℬ.Infinite ∧ ℬ.Countable := by
    refine ⟨range (fun n => ((Set.Infinite.natEmbedding 𝒜 hinf) n : Set ℕ)), ?_, ?_,
      Set.countable_range _⟩
    · rintro _ ⟨n, rfl⟩
      exact ((Set.Infinite.natEmbedding 𝒜 hinf) n).2
    · apply infinite_range_of_injective
      intro a b hab
      exact (Set.Infinite.natEmbedding 𝒜 hinf).injective (Subtype.ext hab)
  have hℬcard : #ℬ < 𝔠 :=
    lt_of_le_of_lt (Cardinal.mk_le_aleph0_iff.mpr hℬcount.to_subtype)
      Cardinal.aleph0_lt_continuum
  apply hT ℬ hℬsub hℬinf ℬ hℬsub hℬcard
  unfold IsTotallyBoundedWrt
  refine ⟨hℬinf, hℬinf, ?_⟩
  intro ℬ' hℬ' hℬ'inf h
  obtain ⟨B, hB⟩ := hℬ'inf.nonempty
  refine ⟨B, hℬ' hB, ?_⟩
  have hBinf : B.Infinite := hmem B (hℬsub (hℬ' hB))
  refine (hBinf.sdiff (Set.finite_Iio (h ⟨B, hB⟩))).mono ?_
  intro x hx
  refine ⟨hx.1, ?_⟩
  exact mem_iUnion.mpr ⟨⟨B, hB⟩, hx⟩

theorem solution : ¬ (type_of% @OpenProblemsInTopologyII.Chapter19.problem_410) := by
  rintro ⟨𝒜, h𝒜⟩
  exact not_isTotallyMAD 𝒜 h𝒜

end Swarm
