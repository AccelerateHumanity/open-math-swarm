/-! ### Turning a basis and all its copies into circuits -/

section Construction

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Fintype V] {κ : Type} [DecidableEq κ] [Fintype κ]

/-- `K_{d+2}` minus an edge is independent -/
lemma GI_clique_del {T : Finset V} (hT : T.card = Fintype.card κ + 1) (hκ : 0 < Fintype.card κ)
    {e : Sym2 V} (he : e ∈ cliqueEdges T) : GI κ (cliqueEdges T \ {e}) := by
  induction e with | _ a b =>
  obtain ⟨hab, ha, hb⟩ := mem_clique.1 he
  have h1 : GI κ (cliqueEdges (T.erase a)) :=
    GI_clique (by rw [Finset.card_erase_of_mem ha, hT]; simp) hκ
  have h2 := h1.zero_ext (x := a) (T := (T.erase a).erase b) (fun e he hae => by
      simpa using he.2 a hae) (by simp) (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, hb⟩),
        Finset.card_erase_of_mem ha, hT]
      omega)
  refine h2.mono ?_
  rintro ⟨u, v⟩ ⟨he1, he2⟩
  change s(u, v) ∈ _ at he1
  change s(u, v) ∈ _
  replace he2 : s(u, v) ≠ s(a, b) := he2
  obtain ⟨huv, hu, hv⟩ := mem_clique.1 he1
  by_cases hua : u = a
  · subst hua
    right
    refine mk_mem_star.2 (Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨huv.symm, hv⟩⟩)
    rintro rfl; exact he2 rfl
  by_cases hva : v = a
  · subst hva
    right
    rw [Sym2.eq_swap] at he2 ⊢
    refine mk_mem_star.2 (Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨huv, hu⟩⟩)
    rintro rfl; exact he2 rfl
  · exact Or.inl (mem_clique.2 ⟨huv, Finset.mem_erase.2 ⟨hua, hu⟩, Finset.mem_erase.2 ⟨hva, hv⟩⟩)

/-- The generic `d`-rigidity matroid, `d + 1 = |κ|`. -/
noncomputable def genMatroid (V : Type) [DecidableEq V] [Fintype V] (κ : Type) [DecidableEq κ]
    [Fintype κ] (hκ : 0 < Fintype.card κ) : Matroid (Sym2 V) :=
  (IndepMatroid.ofFinite (E := cliqueEdges (Finset.univ : Finset V)) (Set.toFinite _)
    (fun F => F ⊆ cliqueEdges Finset.univ ∧ GI κ F)
    ⟨Set.empty_subset _, (GI_clique (κ := κ) (T := ∅) (by simp) hκ).mono (Set.empty_subset _)⟩
    (fun I J hJ hIJ => ⟨hIJ.trans hJ.1, hJ.2.mono hIJ⟩)
    (by
      rintro I J ⟨hI1, hI2⟩ ⟨hJ1, hJ2⟩ hlt
      obtain ⟨p, hp⟩ := exists_generic (V := V) (κ := κ)
      obtain ⟨e, heJ, heI, he⟩ := (hp I hI2).aug (hp J hJ2) (fun e he => (hI1 he).1)
        (fun e he => (hJ1 he).1) hlt
      exact ⟨e, heJ, heI, Set.insert_subset (hJ1 heJ) hI1, p, he⟩)
    (fun I hI => hI.1)).matroid

lemma genMatroid_indep (hκ : 0 < Fintype.card κ) {F : Set (Sym2 V)} :
    (genMatroid V κ hκ).Indep F ↔ F ⊆ cliqueEdges Finset.univ ∧ GI κ F := Iff.rfl

lemma GI_card {d : ℕ} (hκ : Fintype.card κ = d + 1) (hd : d ≤ Fintype.card V) {F : Set (Sym2 V)}
    (hF : F ⊆ cliqueEdges Finset.univ) (h : GI κ F) :
    F.ncard + (d + 1).choose 2 ≤ d * Fintype.card V := by
  have hκ' : 0 < Fintype.card κ := by omega
  obtain ⟨J, -, hJ2, hJ3⟩ := spanning_bound d (M := genMatroid V κ hκ')
    (fun S hS => by
      rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
      refine ⟨⟨fun h => not_GI_clique (κ := κ) (by omega) h.2,
        clique_mono (Finset.subset_univ _)⟩, fun e he => ⟨?_, GI_clique_del (by omega) hκ' he⟩⟩
      exact Set.sdiff_subset.trans (clique_mono (Finset.subset_univ _)))
    (fun S => clique_mono (Finset.subset_univ _)) (Fintype.card V) hd Finset.univ rfl
  have hI : (genMatroid V κ hκ').Indep F := ⟨hF, h⟩
  have h1 : F.encard ≤ J.card := by
    rw [← hI.eRk_eq_encard]
    calc (genMatroid V κ hκ').eRk F ≤ (genMatroid V κ hκ').eRk
          ((genMatroid V κ hκ').closure J) := Matroid.eRk_mono _ (hF.trans hJ2)
      _ = _ := Matroid.eRk_closure_eq _ _
      _ ≤ _ := Matroid.eRk_le_encard _ _
      _ = J.card := Set.encard_coe_eq_coe_finsetCard J
  rw [← (Set.toFinite F).cast_ncard_eq] at h1
  have h2 : F.ncard ≤ J.card := by exact_mod_cast h1
  rw [Finset.card_univ] at hJ3
  omega

/-- What is required of the graph `E`: it has as many edges as the rank of the generic matroid,
exchanging one edge for a non-edge always gives an independent graph which is not a copy
of `E`. -/
structure Acceptable (κ : Type) [Fintype κ] (d : ℕ) (E : Finset (Sym2 V)) : Prop where
  sub : (E : Set (Sym2 V)) ⊆ cliqueEdges Finset.univ
  card : E.card + (d + 1).choose 2 = d * Fintype.card V
  big : (d + 2).choose 2 ≤ E.card
  ne : ∃ g ∈ cliqueEdges (Finset.univ : Finset V), g ∉ E
  exch : ∀ f ∈ E, ∀ g ∈ cliqueEdges (Finset.univ : Finset V), g ∉ E →
    GI κ (insert g ((E : Set (Sym2 V)) \ {f}))
  iso : ∀ f ∈ E, ∀ g ∈ cliqueEdges (Finset.univ : Finset V), g ∉ E → ∀ σ : Equiv.Perm V,
    insert g ((E : Set (Sym2 V)) \ {f}) ≠ Sym2.map σ '' (E : Set (Sym2 V))

/-- independence in the modified matroid -/
def MIndep (κ : Type) [Fintype κ] (E : Finset (Sym2 V)) (F : Set (Sym2 V)) : Prop :=
  F ⊆ cliqueEdges Finset.univ ∧ GI κ F ∧
    ¬ ∃ σ : Equiv.Perm V, F = Sym2.map σ '' (E : Set (Sym2 V))

lemma map_clique_univ (σ : Equiv.Perm V) {F : Set (Sym2 V)}
    (hF : F ⊆ cliqueEdges Finset.univ) : Sym2.map σ '' F ⊆ cliqueEdges Finset.univ := by
  rintro _ ⟨e, he, rfl⟩
  have := hF he
  induction e with | _ a b =>
  rw [mem_clique] at this
  rw [Sym2.map_mk, mem_clique]
  exact ⟨fun h => this.1 (σ.injective h), by simp, by simp⟩

lemma map_symm_map (σ : Equiv.Perm V) (F : Set (Sym2 V)) :
    Sym2.map σ.symm '' (Sym2.map σ '' F) = F := by
  rw [Set.image_image]
  have : ∀ e : Sym2 V, Sym2.map σ.symm (Sym2.map σ e) = e := by
    intro e; rw [Sym2.map_map]; simp
  simp [this]

lemma map_map' (σ τ : Equiv.Perm V) (F : Set (Sym2 V)) :
    Sym2.map τ '' (Sym2.map σ '' F) = Sym2.map (σ.trans τ) '' F := by
  rw [Set.image_image]
  congr 1
  ext e; rw [Sym2.map_map]; rfl

lemma ncard_map (σ : Equiv.Perm V) (E : Finset (Sym2 V)) :
    (Sym2.map σ '' (E : Set (Sym2 V))).ncard = E.card := by
  rw [Set.ncard_image_of_injective _ (Sym2.map.injective σ.injective), Set.ncard_coe_finset]

lemma Acceptable.nonempty {d : ℕ} {E : Finset (Sym2 V)} (h : Acceptable κ d E) : E.Nonempty := by
  rw [← Finset.card_pos]
  exact lt_of_lt_of_le (Nat.choose_pos (by omega)) h.big

/-- exchanging an edge of a copy of `E` gives an independent set of the modified matroid -/
lemma Acceptable.exch_copy {d : ℕ} {E : Finset (Sym2 V)} (h : Acceptable κ d E)
    (σ : Equiv.Perm V) {f g : Sym2 V} (hf : f ∈ Sym2.map σ '' (E : Set (Sym2 V)))
    (hg : g ∈ cliqueEdges (Finset.univ : Finset V)) (hgE : g ∉ Sym2.map σ '' (E : Set (Sym2 V))) :
    MIndep κ E (insert g ((Sym2.map σ '' (E : Set (Sym2 V))) \ {f})) := by
  obtain ⟨f', hf', rfl⟩ := hf
  have hinj := Sym2.map.injective σ.injective
  have hgg : Sym2.map σ (Sym2.map σ.symm g) = g := by rw [Sym2.map_map]; simp
  have hg' : Sym2.map σ.symm g ∈ cliqueEdges (Finset.univ : Finset V) :=
    map_clique_univ σ.symm (F := {g}) (by simpa using hg) ⟨g, rfl, rfl⟩
  have hgE' : Sym2.map σ.symm g ∉ E := fun hh => hgE ⟨_, hh, hgg⟩
  have key : insert g ((Sym2.map σ '' (E : Set (Sym2 V))) \ {Sym2.map σ f'}) =
      Sym2.map σ '' (insert (Sym2.map σ.symm g) ((E : Set (Sym2 V)) \ {f'})) := by
    rw [Set.image_insert_eq, hgg, Set.image_sdiff hinj, Set.image_singleton]
  refine ⟨?_, ?_, ?_⟩
  · refine Set.insert_subset hg (Set.sdiff_subset.trans (map_clique_univ σ h.sub))
  · rw [key]; exact (h.exch f' hf' _ hg' hgE').map σ
  · rintro ⟨τ, hτ⟩
    rw [key] at hτ
    apply h.iso f' hf' _ hg' hgE' (τ.trans σ.symm)
    rw [← map_map', ← hτ, map_symm_map]

/-- The modified matroid. -/
noncomputable def modMatroid {d : ℕ} {E : Finset (Sym2 V)} (h : Acceptable κ d E)
    (hκ : Fintype.card κ = d + 1) (hd : d ≤ Fintype.card V) : Matroid (Sym2 V) :=
  (IndepMatroid.ofFinite (E := cliqueEdges (Finset.univ : Finset V)) (Set.toFinite _)
    (MIndep κ E)
    (by
      obtain ⟨f, hf⟩ := h.nonempty
      obtain ⟨g, hg, hgE⟩ := h.ne
      refine ⟨Set.empty_subset _, (h.exch f hf g hg hgE).mono (Set.empty_subset _), ?_⟩
      rintro ⟨σ, hσ⟩
      have : Sym2.map σ f ∈ (∅ : Set (Sym2 V)) := by rw [hσ]; exact ⟨f, hf, rfl⟩
      exact this)
    (by
      rintro I J ⟨hJ1, hJ2, hJ3⟩ hIJ
      refine ⟨hIJ.trans hJ1, hJ2.mono hIJ, ?_⟩
      rintro ⟨σ, rfl⟩
      have h1 := GI_card hκ hd hJ1 hJ2
      have h2 := h.card
      apply hJ3
      refine ⟨σ, (Set.eq_of_subset_of_ncard_le hIJ ?_ (Set.toFinite _)).symm⟩
      rw [ncard_map]; omega)
    (by
      rintro I J ⟨hI1, hI2, hI3⟩ ⟨hJ1, hJ2, hJ3⟩ hlt
      obtain ⟨p, hp⟩ := exists_generic (V := V) (κ := κ)
      obtain ⟨e, heJ, heI, he⟩ := (hp I hI2).aug (hp J hJ2) (fun e he => (hI1 he).1)
        (fun e he => (hJ1 he).1) hlt
      by_cases hcopy : ∃ σ : Equiv.Perm V, insert e I = Sym2.map σ '' (E : Set (Sym2 V))
      · obtain ⟨σ, hσ⟩ := hcopy
        -- there is another edge of `J` which can be added
        obtain ⟨g, hgJ, hg⟩ : ∃ g ∈ J, g ∉ insert e I := by
          by_contra hcon
          push Not at hcon
          have h3 : J = insert e I := Set.eq_of_subset_of_ncard_le hcon (by
            rw [Set.ncard_insert_of_notMem heI (Set.toFinite _)]; omega) (Set.toFinite _)
          exact hJ3 ⟨σ, h3.trans hσ⟩
        refine ⟨g, hgJ, fun h => hg (Or.inr h), ?_⟩
        have h4 := h.exch_copy σ (f := e) (g := g) (by rw [← hσ]; exact Or.inl rfl) (hJ1 hgJ)
          (by rw [← hσ]; exact hg)
        rw [← hσ] at h4
        have h5 : insert e I \ {e} = I := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨h1 | h1, h2⟩
            · exact absurd h1 h2
            · exact h1
          · exact fun h => ⟨Or.inr h, by rintro rfl; exact heI h⟩
        rwa [h5] at h4
      · exact ⟨e, heJ, heI, Set.insert_subset (hJ1 heJ) hI1, ⟨p, he⟩, hcopy⟩)
    (fun I hI => hI.1)).matroid

variable {d : ℕ} {E : Finset (Sym2 V)} (h : Acceptable κ d E)
    (hκ : Fintype.card κ = d + 1) (hd : d ≤ Fintype.card V)

lemma modMatroid_indep {F : Set (Sym2 V)} : (modMatroid h hκ hd).Indep F ↔ MIndep κ E F := Iff.rfl

lemma modMatroid_ground : (modMatroid h hκ hd).E = cliqueEdges Finset.univ := rfl

lemma modMatroid_abstract (hd1 : 1 ≤ d) : IsAbstractRigidityMatroid d (modMatroid h hκ hd) := by
  have hcirc : ∀ S : Finset V, S.card = d + 2 →
      (modMatroid h hκ hd).IsCircuit (cliqueEdges S) := by
    intro S hS
    rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
    refine ⟨⟨fun h' => not_GI_clique (κ := κ) (by omega) h'.2.1,
        clique_mono (Finset.subset_univ _)⟩, fun e he => ⟨?_, GI_clique_del (by omega) (by omega) he,
          ?_⟩⟩
    · exact Set.sdiff_subset.trans (clique_mono (Finset.subset_univ _))
    · rintro ⟨σ, hσ⟩
      have h1 := congrArg Set.ncard hσ
      rw [ncard_map] at h1
      have h2 := Set.ncard_sdiff_singleton_lt_of_mem he (Set.toFinite _)
      have h3 : (cliqueEdges S).ncard = (d + 2).choose 2 := by
        rw [← coe_cliqueFin, Set.ncard_coe_finset, card_cliqueFin, hS]
      have := h.big
      omega
  refine ⟨hd1, hd, by rw [modMatroid_ground, edgeSet_top_eq], ?_, hcirc⟩
  have hr : d * Fintype.card V - (d + 1).choose 2 = E.card := by have := h.card; omega
  rw [hr]
  apply le_antisymm
  · obtain ⟨J, -, hJ2, hJ3⟩ := spanning_bound d hcirc
      (fun S => clique_mono (Finset.subset_univ _)) (Fintype.card V) hd Finset.univ rfl
    rw [Finset.card_univ] at hJ3
    have h4 := h.card
    have h5 : J.card ≤ E.card := by omega
    calc (modMatroid h hκ hd).eRank = (modMatroid h hκ hd).eRk (cliqueEdges Finset.univ) :=
          Matroid.eRank_def _
      _ ≤ (modMatroid h hκ hd).eRk ((modMatroid h hκ hd).closure J) := Matroid.eRk_mono _ hJ2
      _ = _ := Matroid.eRk_closure_eq _ _
      _ ≤ _ := Matroid.eRk_le_encard _ _
      _ = J.card := Set.encard_coe_eq_coe_finsetCard J
      _ ≤ E.card := by exact_mod_cast h5
  · obtain ⟨f, hf⟩ := h.nonempty
    obtain ⟨g, hg, hgE⟩ := h.ne
    have hsymm : Sym2.map (Equiv.refl V) '' (E : Set (Sym2 V)) = E := by simp
    have h6 := h.exch_copy (Equiv.refl V) (f := f) (g := g) (by rw [hsymm]; exact hf) hg
      (by rw [hsymm]; exact hgE)
    rw [hsymm] at h6
    have h7 := Matroid.Indep.encard_le_eRank ((modMatroid_indep h hκ hd).2 h6)
    refine le_trans (le_of_eq ?_) h7
    rw [Set.encard_insert_of_notMem (show g ∉ (E : Set (Sym2 V)) \ {f} from fun hh => hgE hh.1), Set.encard_sdiff_singleton_add_one hf,
      Set.encard_coe_eq_coe_finsetCard]

lemma modMatroid_symm : IsSymmetricMatroid (modMatroid h hκ hd) := by
  have one : ∀ G G' : SimpleGraph V, G ≃g G' → (modMatroid h hκ hd).Indep G.edgeSet →
      (modMatroid h hκ hd).Indep G'.edgeSet := by
    intro G G' φ hG
    rw [modMatroid_indep] at hG ⊢
    have hG' : G'.edgeSet = Sym2.map φ.toEquiv '' G.edgeSet := by
      ext e
      induction e with | _ a b =>
      constructor
      · intro hab
        refine ⟨s(φ.symm a, φ.symm b), ?_, by simp⟩
        exact φ.symm.map_adj_iff.2 hab
      · rintro ⟨e', he', h⟩
        rw [← h]
        induction e' with | _ u v =>
        exact φ.map_adj_iff.2 he'
    refine ⟨?_, ?_, ?_⟩
    · rw [hG']; exact map_clique_univ φ.toEquiv hG.1
    · rw [hG']; exact hG.2.1.map _
    · rintro ⟨σ, hσ⟩
      apply hG.2.2
      refine ⟨σ.trans φ.toEquiv.symm, ?_⟩
      rw [← map_map', ← hσ, hG', map_symm_map]
  intro G G' ⟨φ⟩
  exact ⟨one G G' φ, one G' G φ.symm⟩

/-- `E` is a circuit of the modified matroid. -/
lemma modMatroid_circuit : (modMatroid h hκ hd).IsCircuit E := by
  have hsymm : Sym2.map (Equiv.refl V) '' (E : Set (Sym2 V)) = E := by simp
  rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
  refine ⟨⟨fun h' => h'.2.2 ⟨Equiv.refl V, hsymm.symm⟩, h.sub⟩, fun f hf => ?_⟩
  obtain ⟨g, hg, hgE⟩ := h.ne
  have h6 := h.exch_copy (Equiv.refl V) (f := f) (g := g) (by rw [hsymm]; exact hf) hg
      (by rw [hsymm]; exact hgE)
  rw [hsymm] at h6
  exact ((modMatroid_indep h hκ hd).2 h6).subset (Set.subset_insert _ _)

end Construction

