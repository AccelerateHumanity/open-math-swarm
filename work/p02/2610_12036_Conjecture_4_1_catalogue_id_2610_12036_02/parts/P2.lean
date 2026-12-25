/-! ### Symmetry, small circuits, and the obstruction to extending by one vertex -/

section Symm

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma IsSymmetricMatroid.map_iff {M : Matroid (Sym2 V)} (hM : IsSymmetricMatroid M)
    (σ : Equiv.Perm V) {F : Set (Sym2 V)} (hF : F ⊆ cliqueEdges Finset.univ) :
    M.Indep (Sym2.map σ '' F) ↔ M.Indep F := by
  have hF' : ∀ e ∈ F, ¬ e.IsDiag := fun e he => (hF he).1
  have h1 : (SimpleGraph.fromEdgeSet F).edgeSet = F := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_diff]
    exact ⟨fun h => h.1, fun h => ⟨h, fun h' => hF' e h (by simpa using h')⟩⟩
  have h2 : (SimpleGraph.fromEdgeSet (Sym2.map σ '' F)).edgeSet = Sym2.map σ '' F := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_diff]
    refine ⟨fun h => h.1, fun h => ⟨h, fun h' => ?_⟩⟩
    obtain ⟨g, hg, rfl⟩ := h
    apply hF' g hg
    induction g with | _ a b =>
    simpa using h'
  have h3 : Nonempty (SimpleGraph.fromEdgeSet F ≃g
      SimpleGraph.fromEdgeSet (Sym2.map σ '' F)) := by
    refine ⟨⟨σ, ?_⟩⟩
    intro a b
    simp only [SimpleGraph.fromEdgeSet_adj]
    have : s(σ a, σ b) ∈ Sym2.map σ '' F ↔ s(a, b) ∈ F := by
      rw [← Sym2.map_mk]
      exact (Sym2.map.injective σ.injective).mem_set_image
    rw [this]; simp
  have := hM _ _ h3
  rw [h1, h2] at this
  exact this.symm

/-- neighbours of `x` with respect to the edge set `F` -/
def nb (F : Finset (Sym2 V)) (x : V) : Finset V := Finset.univ.filter (fun y => s(x, y) ∈ F)

lemma mem_nb {F : Finset (Sym2 V)} {x y : V} : y ∈ nb F x ↔ s(x, y) ∈ F := by simp [nb]

lemma handshake (F : Finset (Sym2 V)) (hF : (F : Set (Sym2 V)) ⊆ cliqueEdges Finset.univ) :
    ∑ x, (nb F x).card = 2 * F.card := by
  classical
  have h := SimpleGraph.sum_degrees_eq_twice_card_edges
    (SimpleGraph.fromEdgeSet (F : Set (Sym2 V)))
  have h1 : (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).edgeFinset = F := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_diff]
    exact ⟨fun h => h.1, fun h => ⟨h, fun h' => (hF h).1 (by simpa using h')⟩⟩
  rw [h1] at h
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp only [mem_nb, SimpleGraph.mem_neighborFinset, SimpleGraph.fromEdgeSet_adj]
  exact ⟨fun h => ⟨h, (mem_clique.1 (hF h)).1⟩, fun h => h.1⟩

/-- In a circuit every vertex which is touched has degree at least `d + 1`. -/
lemma IsAbstractRigidityMatroid.circuit_degree {d : ℕ} {M : Matroid (Sym2 V)}
    (hM : IsAbstractRigidityMatroid d M) (hn : d + 1 ≤ Fintype.card V)
    {C : Finset (Sym2 V)} (hC : M.IsCircuit C) {x : V} (hx : (nb C x).Nonempty) :
    d + 1 ≤ (nb C x).card := by
  by_contra hlt
  have hCE : (C : Set (Sym2 V)) ⊆ cliqueEdges Finset.univ := by
    rw [← edgeSet_top_eq, ← hM.ground_eq]; exact hC.subset_ground
  obtain ⟨y, hy⟩ := hx
  have hss : {e ∈ (C : Set (Sym2 V)) | x ∉ e} ⊂ (C : Set (Sym2 V)) :=
    ⟨fun e he => he.1, fun h => (h (mem_nb.1 hy : s(x, y) ∈ (C : Set _))).2 (by simp)⟩
  have hI := hC.ssubset_indep hss
  have h := hM.zero_ext hn hI (x := x) (T := nb C x) (by
      rintro ⟨a, b⟩ he
      obtain ⟨he1, he2⟩ := he
      obtain ⟨hab, -, -⟩ := mem_clique.1 (hCE he1)
      refine mem_clique.2 ⟨hab, ?_, ?_⟩
      · simp; rintro rfl; exact he2 (by simp)
      · simp; rintro rfl; exact he2 (by simp))
    (fun h => (mem_clique.1 (hCE (mem_nb.1 h))).1 rfl) (by omega)
  apply hC.not_indep
  refine h.subset fun e he => ?_
  by_cases hxe : x ∈ e
  · right
    obtain ⟨z, rfl⟩ := hxe
    exact mk_mem_star.2 (mem_nb.2 he)
  · exact Or.inl ⟨he, hxe⟩

/-- A circuit with as many edges as `K_{d+2}` is a copy of `K_{d+2}`. -/
lemma IsAbstractRigidityMatroid.small_circuit {d : ℕ} {M : Matroid (Sym2 V)}
    (hM : IsAbstractRigidityMatroid d M) (hn : d + 1 ≤ Fintype.card V)
    {C : Finset (Sym2 V)} (hC : M.IsCircuit C) (hcard : C.card = (d + 2).choose 2) :
    ∃ T : Finset V, T.card = d + 2 ∧ (C : Set (Sym2 V)) = cliqueEdges T := by
  have hCE : (C : Set (Sym2 V)) ⊆ cliqueEdges Finset.univ := by
    rw [← edgeSet_top_eq, ← hM.ground_eq]; exact hC.subset_ground
  let T : Finset V := Finset.univ.filter (fun x => (nb C x).Nonempty)
  have hCT : C ⊆ cliqueFin T := by
    rintro ⟨a, b⟩ he
    have he' : s(a, b) ∈ C := he
    refine mem_cliqueFin.2 (mem_clique.2 ⟨(mem_clique.1 (hCE he')).1, ?_, ?_⟩)
    · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨b, mem_nb.2 he'⟩
    · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨a, mem_nb.2 (by rw [Sym2.eq_swap]; exact he')⟩
  have hsum : T.card * (d + 1) ≤ 2 * C.card := by
    rw [← handshake C hCE, ← smul_eq_mul]
    calc T.card • (d + 1) ≤ ∑ x ∈ T, (nb C x).card :=
          Finset.card_nsmul_le_sum _ _ _ fun x hx => hM.circuit_degree hn hC (by
            simpa [T] using hx)
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h2 : 2 * (d + 2).choose 2 = (d + 2) * (d + 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (d + 2)).two_dvd
  rw [hcard, h2] at hsum
  have hT1 : T.card ≤ d + 2 := Nat.le_of_mul_le_mul_right hsum (Nat.succ_pos d)
  have hle := Finset.card_le_card hCT
  rw [card_cliqueFin, hcard] at hle
  have hT2 : d + 2 ≤ T.card := by
    by_contra hlt
    have h3 : T.card ≤ d + 1 := by omega
    have h4 := Nat.choose_le_choose 2 h3
    have h5 : (d + 2).choose 2 = (d + 1).choose 1 + (d + 1).choose 2 := Nat.choose_succ_succ _ _
    rw [Nat.choose_one_right] at h5
    omega
  have hT : T.card = d + 2 := le_antisymm hT1 hT2
  refine ⟨T, hT, ?_⟩
  rw [← coe_cliqueFin, Finset.coe_inj]
  exact Finset.eq_of_subset_of_card_le hCT (by rw [card_cliqueFin, hT, hcard])

/-- **The obstruction.** Let `D` be a circuit of a symmetric abstract `d`-rigidity matroid, `v'` a
vertex which `D` does not touch, `v` and `w` non-adjacent vertices of `D`, `w` of degree at most
`d + 1`. Delete `w` from `D` and add `v'` as a twin of `v`: the result is dependent. -/
lemma twin_dependent {d : ℕ} {M : Matroid (Sym2 V)}
    (hM : IsAbstractRigidityMatroid d M) (hsym : IsSymmetricMatroid M)
    (hn : d + 1 ≤ Fintype.card V) {D : Finset (Sym2 V)} (hD : M.IsCircuit D) {v v' w : V}
    (hv' : ∀ e ∈ D, v' ∉ e) (hvw : v ≠ w) (hadj : s(v, w) ∉ D)
    (hv : (nb D v).Nonempty) (hw : (nb D w).Nonempty) (hwd : (nb D w).card ≤ d + 1) :
    ¬ M.Indep ({e ∈ (D : Set (Sym2 V)) | w ∉ e} ∪ star v' (nb D v)) := by
  intro hI
  have hDE : (D : Set (Sym2 V)) ⊆ cliqueEdges Finset.univ := by
    rw [← edgeSet_top_eq, ← hM.ground_eq]; exact hD.subset_ground
  obtain ⟨u, hu⟩ := hv
  obtain ⟨z, hz⟩ := hw
  rw [mem_nb] at hu hz
  have hvv' : v ≠ v' := by rintro rfl; exact hv' _ hu (by simp)
  have hwv' : w ≠ v' := by rintro rfl; exact hv' _ hz (by simp)
  have hzv : z ≠ v := by rintro rfl; rw [Sym2.eq_swap] at hz; exact hadj hz
  have hzv' : z ≠ v' := by rintro rfl; exact hv' _ hz (by simp)
  have hloop : ∀ a, s(a, a) ∉ D := fun a h => (mem_clique.1 (hDE h)).1 rfl
  -- the big independent set
  have hJ := hM.zero_ext hn hI (x := w) (T := (nb D w).erase z) (by
      rintro ⟨a, b⟩ he
      have : s(a, b) ∈ cliqueEdges (Finset.univ : Finset V) ∧ w ∉ s(a, b) := by
        rcases he with he | he
        · exact ⟨hDE he.1, he.2⟩
        · obtain ⟨y, hy, hye⟩ := mem_star.1 he
          have hye : s(v', y) = s(a, b) := hye
          rw [← hye]
          rw [mem_nb] at hy
          refine ⟨mem_clique.2 ⟨?_, by simp, by simp⟩, ?_⟩
          · rintro rfl; exact hv' _ hy (by simp)
          · simp only [Sym2.mem_iff, not_or]
            refine ⟨hwv', ?_⟩
            rintro rfl; exact hadj hy
      obtain ⟨h1, h2⟩ := this
      simp only [Sym2.mem_iff, not_or] at h2
      exact mem_clique.2 ⟨(mem_clique.1 h1).1, by simpa using fun h => h2.1 h.symm,
        by simpa using fun h => h2.2 h.symm⟩)
    (fun h => hloop w (mem_nb.1 (Finset.mem_of_mem_erase h)))
    (by rw [Finset.card_erase_of_mem (mem_nb.2 hz)]; omega)
  set I' := ({e ∈ (D : Set (Sym2 V)) | w ∉ e} ∪ star v' (nb D v)) ∪
    (star w ((nb D w).erase z) : Set (Sym2 V)) with hI'
  have hDI : (D : Set (Sym2 V)) ⊆ insert s(w, z) I' := by
    intro e he
    by_cases hwe : w ∈ e
    · obtain ⟨y, rfl⟩ := hwe
      by_cases hyz : y = z
      · subst hyz; exact Or.inl rfl
      · right; right
        exact mk_mem_star.2 (Finset.mem_erase.2 ⟨hyz, mem_nb.2 he⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨he, hwe⟩))
  -- the image of `D`
  let σ : Equiv.Perm V := Equiv.swap v v'
  have hσD : ¬ M.Indep (Sym2.map σ '' (D : Set (Sym2 V))) := by
    rw [hsym.map_iff σ hDE]; exact hD.not_indep
  have hσI : Sym2.map σ '' (D : Set (Sym2 V)) ⊆ insert s(w, z) I' := by
    rintro _ ⟨e, he, rfl⟩
    by_cases hve : v ∈ e
    · obtain ⟨y, rfl⟩ := hve
      have hyv : y ≠ v := by rintro rfl; exact hloop _ he
      have hyv' : y ≠ v' := by rintro rfl; exact hv' _ he (by simp)
      right; left; right
      rw [Sym2.map_mk]
      simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hyv hyv']
      exact mk_mem_star.2 (mem_nb.2 he)
    · have : Sym2.map σ e = e := by
        have h2 := hv' e he
        induction e with | _ a b =>
        simp only [Sym2.mem_iff, not_or] at hve h2
        rw [Sym2.map_mk]
        simp only [σ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hve.1) (Ne.symm h2.1),
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hve.2) (Ne.symm h2.2)]
      rw [this]; exact hDI he
  have hσE : Sym2.map σ '' (D : Set (Sym2 V)) ⊆ M.E := by
    refine hσI.trans (insert_subset ?_ hJ.subset_ground)
    exact hD.subset_ground hz
  obtain ⟨C, hCσ, hC⟩ := (Matroid.Dep.exists_isCircuit_subset ⟨hσD, hσE⟩)
  have e1 := hC.eq_fundCircuit_of_subset hJ (hCσ.trans hσI)
  have e2 := hD.eq_fundCircuit_of_subset hJ hDI
  have : s(v, u) ∈ Sym2.map σ '' (D : Set (Sym2 V)) := hCσ (by rw [e1, ← e2]; exact hu)
  obtain ⟨g, hg, hgu⟩ := this
  apply hv' g hg
  have : v ∈ Sym2.map σ g := by rw [hgu]; simp
  rw [Sym2.mem_map] at this
  obtain ⟨a, ha, hav⟩ := this
  have : a = v' := by
    rw [← Equiv.symm_apply_eq] at hav
    rw [← hav]; simp [σ]
  exact this ▸ ha

end Symm

