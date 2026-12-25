import FormalConjectures.Paper.ReedOmegaDeltaChi

namespace Swarm

open SimpleGraph

/-- Finite version implies the version for arbitrary graphs (compactness). -/
theorem infinite_of_finite
    (h : type_of% @ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture_for_finite_graphs) :
    type_of% @ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture := by
  classical
  intro V G
  show 2 * G.chromaticNumber ≤ G.ecliqueNum + G.emaxDegree + 2
  by_cases htop : G.ecliqueNum + G.emaxDegree = ⊤
  · rw [htop]; simp
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp htop
  rw [← hm]
  have key : G.Colorable ((m + 2) / 2) := by
    apply nonempty_hom_of_forall_finite_subgraph_hom
    intro H hH
    haveI : Fintype H.verts := hH.fintype
    apply Classical.choice
    change H.coe.Colorable ((m + 2) / 2)
    have h1 := @h H.verts _ _ H.coe _
    simp only at h1
    have hω : (H.coe.cliqueNum : ℕ∞) ≤ G.ecliqueNum := by
      obtain ⟨s, hs⟩ := H.coe.exists_isNClique_cliqueNum
      have hc : G.IsClique ((s.map (Function.Embedding.subtype _) : Finset V) : Set V) := by
        intro a ha b hb hab
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
        obtain ⟨a', ha', rfl⟩ := ha
        obtain ⟨b', hb', rfl⟩ := hb
        have := hs.isClique (Finset.mem_coe.mpr ha') (Finset.mem_coe.mpr hb')
          (fun e => hab (by rw [e]))
        exact H.adj_sub this
      have := le_iSup₂ (f := fun (s : Finset V) (_ : G.IsClique (s : Set V)) => (s.card : ℕ∞)) _ hc
      simpa [ecliqueNum, hs.card_eq] using this
    have hΔ : (H.coe.maxDegree : ℕ∞) ≤ G.emaxDegree := by
      rcases isEmpty_or_nonempty H.verts with he | hne
      · simp
      obtain ⟨v, hv⟩ := H.coe.exists_maximal_degree_vertex
      rw [hv]
      refine le_trans ?_ (le_iSup (fun v => G.edegree v) v.1)
      show _ ≤ (G.neighborSet v.1).encard
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← Set.coe_fintypeCard,
        ← Function.Injective.encard_image Subtype.val_injective]
      apply Set.encard_le_encard
      rintro _ ⟨w, hw, rfl⟩
      exact H.adj_sub hw
    have h2 : 2 * H.coe.chromaticNumber ≤ (m : ℕ∞) + 2 := by
      refine h1.trans ?_
      rw [hm]
      gcongr
    have hfin : H.coe.chromaticNumber ≠ ⊤ :=
      chromaticNumber_ne_top_iff_exists.mpr ⟨_, H.coe.colorable_of_fintype⟩
    obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp hfin
    rw [← hc] at h2
    have h3 : 2 * c ≤ m + 2 := by exact_mod_cast h2
    apply chromaticNumber_le_iff_colorable.mp
    rw [← hc]
    exact_mod_cast (by omega : c ≤ (m + 2) / 2)
  have h4 := chromaticNumber_le_iff_colorable.mpr key
  calc 2 * G.chromaticNumber ≤ 2 * (((m + 2) / 2 : ℕ) : ℕ∞) := by gcongr
    _ ≤ (m : ℕ∞) + 2 := by exact_mod_cast (by omega : 2 * ((m + 2) / 2) ≤ m + 2)

/-- The version for arbitrary graphs specialises to the finite one. -/
theorem finite_of_infinite
    (h : type_of% @ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture) :
    type_of% @ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture_for_finite_graphs := by
  intro V _ _ G _
  show 2 * G.chromaticNumber ≤ G.cliqueNum + G.maxDegree + 2
  have h1 : 2 * G.chromaticNumber ≤ G.ecliqueNum + G.emaxDegree + 2 := h G
  refine h1.trans ?_
  have hω : G.ecliqueNum ≤ G.cliqueNum :=
    iSup₂_le fun s hs => by exact_mod_cast hs.card_le_cliqueNum
  have hΔ : G.emaxDegree ≤ G.maxDegree := by
    refine iSup_le fun v => ?_
    rw [edegree, ← Set.coe_fintypeCard, SimpleGraph.card_neighborSet_eq_degree]
    exact_mod_cast G.degree_le_maxDegree v
  gcongr

theorem equivalence :
    (type_of% @ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture) ↔
      type_of% @ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture_for_finite_graphs :=
  ⟨finite_of_infinite, infinite_of_finite⟩

end Swarm

#print axioms Swarm.equivalence
