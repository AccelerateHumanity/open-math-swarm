/-! ### Abstract rigidity matroids: spanning sets and 0-extensions -/

section Abstract

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

/-- The star with centre `x` and leaves `T`. -/
def star (x : V) (T : Finset V) : Finset (Sym2 V) := T.image (fun y => s(x, y))

lemma mem_star {x : V} {T : Finset V} {e : Sym2 V} : e ∈ star x T ↔ ∃ y ∈ T, s(x, y) = e := by
  simp [star]

lemma card_star (x : V) (T : Finset V) : (star x T).card = T.card := by
  apply Finset.card_image_of_injective
  intro a b h
  exact Sym2.congr_right.1 h

lemma mk_mem_star {x u : V} {T : Finset V} : s(x, u) ∈ star x T ↔ u ∈ T := by
  rw [mem_star]
  constructor
  · rintro ⟨y, hy, h⟩
    rwa [← Sym2.congr_right.1 h]
  · exact fun h => ⟨u, h, rfl⟩

lemma mem_clique {S : Finset V} {a b : V} :
    s(a, b) ∈ cliqueEdges S ↔ a ≠ b ∧ a ∈ S ∧ b ∈ S := by
  simp [cliqueEdges]

lemma clique_mono {S T : Finset V} (h : S ⊆ T) : cliqueEdges S ⊆ cliqueEdges T :=
  fun _ he => ⟨he.1, fun v hv => h (he.2 v hv)⟩

/-- finset version of the edge set of a clique -/
def cliqueFin (S : Finset V) : Finset (Sym2 V) := S.offDiag.image (fun p => s(p.1, p.2))

lemma coe_cliqueFin (S : Finset V) : (cliqueFin S : Set (Sym2 V)) = cliqueEdges S := by
  ext e
  induction e with | _ a b =>
  rw [mem_clique]
  simp only [cliqueFin, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_offDiag,
    Prod.exists, Sym2.eq_iff]
  constructor
  · rintro ⟨x, y, ⟨h1, h2, h3⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact ⟨h3, h1, h2⟩
    · exact ⟨h3.symm, h2, h1⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨a, b, ⟨h2, h3, h1⟩, Or.inl ⟨rfl, rfl⟩⟩

lemma mem_cliqueFin {S : Finset V} {e : Sym2 V} : e ∈ cliqueFin S ↔ e ∈ cliqueEdges S := by
  rw [← coe_cliqueFin]; simp

lemma card_cliqueFin (S : Finset V) : (cliqueFin S).card = S.card.choose 2 :=
  Sym2.card_image_offDiag S

lemma edgeSet_top_eq [Fintype V] :
    (⊤ : SimpleGraph V).edgeSet = cliqueEdges (Finset.univ : Finset V) := by
  ext e
  induction e with | _ a b =>
  rw [mem_clique]; simp

/-- the closure step -/
lemma closure_step (d : ℕ) {M : Matroid (Sym2 V)}
    (hC : ∀ S : Finset V, S.card = d + 2 → M.IsCircuit (cliqueEdges S))
    {X T : Finset V} {x : V} (hx : x ∉ X) (hT : T ⊆ X) (hTd : T.card = d)
    {J : Set (Sym2 V)} (hJE : J ⊆ M.E) (hstar : (star x T : Set (Sym2 V)) ⊆ M.E)
    (hJ : cliqueEdges X ⊆ M.closure J) :
    cliqueEdges (insert x X) ⊆ M.closure (J ∪ star x T) := by
  have h1 : M.closure J ⊆ M.closure (J ∪ star x T) :=
    M.closure_subset_closure subset_union_left
  have h2 : (star x T : Set (Sym2 V)) ⊆ M.closure (J ∪ star x T) :=
    subset_union_right.trans (M.subset_closure _ (union_subset hJE hstar))
  have key : ∀ u ∈ X, s(x, u) ∈ M.closure (J ∪ star x T) := by
    intro u hu
    by_cases huT : u ∈ T
    · exact h2 (mk_mem_star.2 huT)
    have hxu : x ≠ u := by rintro rfl; exact hx hu
    have hxT : x ∉ T := fun h => hx (hT h)
    have hcard : (insert x (insert u T)).card = d + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hxu, hxT]), Finset.card_insert_of_notMem huT, hTd]
    have hc := hC _ hcard
    have := hc.mem_closure_sdiff_singleton_of_mem (e := s(x, u)) (by simp [mem_clique, hxu])
    refine M.closure_subset_closure_of_subset_closure ?_ this
    rintro f ⟨hf, hfe⟩
    have aux : ∀ z ∈ insert x (insert u T), z ≠ x → s(x, z) ≠ s(x, u) →
        s(x, z) ∈ M.closure (J ∪ star x T) := by
      intro z hz hzx hzu
      apply h2
      have : z ∈ T := by
        simp only [Finset.mem_insert] at hz
        rcases hz with h | h | h
        · exact absurd h hzx
        · subst h; exact absurd rfl hzu
        · exact h
      exact mk_mem_star.2 this
    induction f with | _ a b =>
    rw [mem_clique] at hf
    obtain ⟨hab, ha, hb⟩ := hf
    by_cases hax : a = x
    · subst hax; exact aux b hb hab.symm hfe
    by_cases hbx : b = x
    · subst hbx; rw [Sym2.eq_swap]; exact aux a ha hab (fun h => hfe (Sym2.eq_swap.trans h))
    apply h1; apply hJ
    rw [mem_clique]
    have hh : ∀ z ∈ insert x (insert u T), z ≠ x → z ∈ X := by
      intro z hz hzx
      simp only [Finset.mem_insert] at hz
      rcases hz with h | h | h
      · exact absurd h hzx
      · exact h ▸ hu
      · exact hT h
    exact ⟨hab, hh a ha hax, hh b hb hbx⟩
  intro f hf
  induction f with | _ a b =>
  rw [mem_clique] at hf
  obtain ⟨hab, ha, hb⟩ := hf
  rw [Finset.mem_insert] at ha hb
  rcases ha with rfl | ha
  · rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact key b hb
  · rcases hb with rfl | hb
    · rw [Sym2.eq_swap]; exact key a ha
    · exact h1 (hJ (mem_clique.2 ⟨hab, ha, hb⟩))

lemma star_subset_clique {x : V} {T X : Finset V} (hx : x ∉ T) (hxX : x ∈ X) (hT : T ⊆ X) :
    (star x T : Set (Sym2 V)) ⊆ cliqueEdges X := by
  intro e he
  obtain ⟨y, hy, rfl⟩ := mem_star.1 he
  exact mem_clique.2 ⟨by rintro rfl; exact hx hy, hxX, hT hy⟩

lemma choose_aux (d : ℕ) : d.choose 2 + (d + 1).choose 2 = d * d := by
  have h := Nat.choose_succ_succ d 1
  have h2 := Nat.triangle_succ d
  rw [Nat.choose_two_right, Nat.choose_two_right]
  have h3 : d + 1 - 1 = d := rfl
  rw [h3] at *
  have h4 : (d+1) * d / 2 = d * (d-1) / 2 + d := h2
  have h5 : 2 ∣ d * (d - 1) := (Nat.even_mul_pred_self d).two_dvd
  obtain ⟨k, hk⟩ := h5
  rw [h4, hk]
  have : 2 * k / 2 = k := by omega
  rw [this]
  have : d * (d-1) + d = d * d := by
    cases d with
    | zero => rfl
    | succ n => simp; ring
  omega

lemma spanning_bound (d : ℕ) {M : Matroid (Sym2 V)}
    (hC : ∀ S : Finset V, S.card = d + 2 → M.IsCircuit (cliqueEdges S))
    (hE : ∀ S : Finset V, cliqueEdges S ⊆ M.E) :
    ∀ k, d ≤ k → ∀ X : Finset V, X.card = k → ∃ J : Finset (Sym2 V),
      (J : Set (Sym2 V)) ⊆ cliqueEdges X ∧ cliqueEdges X ⊆ M.closure J ∧
      J.card + (d + 1).choose 2 ≤ d * X.card := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro X hX
    refine ⟨cliqueFin X, (coe_cliqueFin X).subset, ?_, ?_⟩
    · rw [coe_cliqueFin]; exact M.subset_closure _ (hE X)
    · rw [card_cliqueFin, hX, choose_aux]
  | succ k hk ih =>
    intro X hX
    obtain ⟨x, hx⟩ : X.Nonempty := by rw [← Finset.card_pos]; omega
    have hc : (X.erase x).card = k := by rw [Finset.card_erase_of_mem hx, hX]; rfl
    obtain ⟨J, hJ1, hJ2, hJ3⟩ := ih _ hc
    obtain ⟨T, hT, hTd⟩ := Finset.exists_subset_card_eq (hk.trans hc.ge)
    have hxT : x ∉ T := fun h => by simpa using hT h
    have hs : (star x T : Set (Sym2 V)) ⊆ cliqueEdges X :=
      star_subset_clique hxT hx (hT.trans (Finset.erase_subset _ _))
    refine ⟨J ∪ star x T, ?_, ?_, ?_⟩
    · rw [Finset.coe_union]
      exact union_subset (hJ1.trans (clique_mono (Finset.erase_subset _ _))) hs
    · have := closure_step d hC (Finset.notMem_erase x X) hT hTd (hJ1.trans (hE _))
        (hs.trans (hE _)) hJ2
      rwa [Finset.insert_erase hx, ← Finset.coe_union] at this
    · have := Finset.card_union_le J (star x T)
      rw [card_star, hTd] at this
      rw [hX]; rw [hc] at hJ3
      nlinarith

lemma choose_le {d n : ℕ} (h : d ≤ n) : (d + 1).choose 2 ≤ d * n := by
  have := choose_aux d
  nlinarith

variable [Fintype V]

lemma IsAbstractRigidityMatroid.clique_subset {d : ℕ} {M : Matroid (Sym2 V)}
    (hM : IsAbstractRigidityMatroid d M) (S : Finset V) : cliqueEdges S ⊆ M.E := by
  rw [hM.ground_eq, edgeSet_top_eq]; exact clique_mono (Finset.subset_univ _)

/-- 0-extensions preserve independence in every abstract `d`-rigidity matroid. -/
lemma IsAbstractRigidityMatroid.zero_ext {d : ℕ} {M : Matroid (Sym2 V)}
    (hM : IsAbstractRigidityMatroid d M) (hn : d + 1 ≤ Fintype.card V) {x : V}
    {I : Set (Sym2 V)} (hI : M.Indep I) (hIx : I ⊆ cliqueEdges (Finset.univ.erase x))
    {T : Finset V} (hxT : x ∉ T) (hT : T.card ≤ d) : M.Indep (I ∪ star x T) := by
  classical
  have hc : (Finset.univ.erase x : Finset V).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl
  obtain ⟨T', hTT', hT'X, hT'd⟩ := Finset.exists_subsuperset_card_eq
    (s := T) (t := Finset.univ.erase x) (n := d)
    (fun y hy => by simp; rintro rfl; exact hxT hy) hT (by omega)
  have hxT' : x ∉ T' := fun h => by simpa using hT'X h
  obtain ⟨J, hJ1, hJ2, hJ3⟩ := spanning_bound d hM.isCircuit_clique hM.clique_subset
    (Fintype.card V - 1) (by omega) _ hc
  obtain ⟨B, hB, hIB⟩ := hI.subset_isBasis_of_subset hIx (hM.clique_subset _)
  have hs : (star x T' : Set (Sym2 V)) ⊆ M.E :=
    (star_subset_clique hxT' (Finset.mem_univ x) (Finset.subset_univ _)).trans (hM.clique_subset _)
  have hcl := closure_step d hM.isCircuit_clique (Finset.notMem_erase x Finset.univ) hT'X hT'd
    hB.indep.subset_ground hs hB.subset_closure
  rw [Finset.insert_erase (Finset.mem_univ x), ← edgeSet_top_eq, ← hM.ground_eq] at hcl
  have hsp : M.Spanning (B ∪ star x T') :=
    (Matroid.spanning_iff_ground_subset_closure (union_subset hB.indep.subset_ground hs)).2 hcl
  obtain ⟨B', hB', hBB'⟩ := hsp.exists_isBase_subset
  have hfin : (B ∪ (star x T' : Set (Sym2 V))).Finite := Set.toFinite _
  have h1 : B.encard ≤ J.card := by
    rw [hB.encard_eq_eRk]
    calc M.eRk (cliqueEdges (Finset.univ.erase x)) ≤ M.eRk (M.closure J) := M.eRk_mono hJ2
      _ = M.eRk J := M.eRk_closure_eq _
      _ ≤ _ := M.eRk_le_encard _
      _ = J.card := Set.encard_coe_eq_coe_finsetCard J
  have h2 : (B ∪ (star x T' : Set (Sym2 V))).encard ≤ B'.encard := by
    rw [hB'.encard_eq_eRank, hM.eRank_eq]
    refine (Set.encard_union_le _ _).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard, card_star, hT'd]
    refine (add_le_add_left h1 _).trans ?_
    norm_cast
    rw [hc] at hJ3
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 := ⟨Fintype.card V - 1, by omega⟩
    rw [hm] at hJ3 ⊢
    simp only [Nat.add_sub_cancel] at hJ3
    have : d * (m + 1) = d * m + d := by ring
    omega
  have h3 : B' = B ∪ star x T' := Set.Finite.eq_of_subset_of_encard_le (Set.toFinite _) hBB' h2
  refine (h3 ▸ hB'.indep).subset ?_
  refine union_subset_union hIB ?_
  intro e he
  obtain ⟨y, hy, rfl⟩ := mem_star.1 he
  exact mem_star.2 ⟨y, hTT' hy, rfl⟩

end Abstract

