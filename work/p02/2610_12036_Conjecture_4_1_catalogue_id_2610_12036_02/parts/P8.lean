/-! ### The planar graph: abstract consequences of the strong count -/

section Planar

set_option linter.unusedSectionVars false

variable {U : Type} [DecidableEq U] [Fintype U]

/-- no proper vertex set with at least four vertices is tight -/
def Strong (G : Finset (Sym2 U)) : Prop :=
  ∀ Y : Finset U, 4 ≤ Y.card → Y ≠ Finset.univ → ind G Y + 4 ≤ 2 * Y.card

lemma ind_small (G : Finset (Sym2 U)) {Y : Finset U} (h2 : 2 ≤ Y.card) (h3 : Y.card ≤ 3) :
    ind G Y + 3 ≤ 2 * Y.card := by
  have := ind_le_choose G Y
  have h : Y.card = 2 ∨ Y.card = 3 := by omega
  rcases h with h | h <;> rw [h] at this ⊢ <;> simp [Nat.choose] at this <;> omega

lemma sparse_of_strong {G : Finset (Sym2 U)} (hG : Strong G)
    (hc : G.card + 3 = 2 * Fintype.card U) : Sparse G := by
  intro Y hY
  by_cases h3 : Y.card ≤ 3
  · exact ind_small G hY h3
  by_cases hu : Y = Finset.univ
  · subst hu
    have : ind G Finset.univ ≤ G.card := Finset.card_le_card Finset.inter_subset_left
    rw [Finset.card_univ]; omega
  · have := hG Y (by omega) hu; omega

lemma exch_sparse {G : Finset (Sym2 U)} (hG : Strong G)
    (hc : G.card + 3 = 2 * Fintype.card U) {g e : Sym2 U} (hg : g ∉ G) (he : e ∈ insert g G) :
    Sparse ((insert g G).erase e) := by
  intro Y hY
  by_cases h3 : Y.card ≤ 3
  · exact ind_small _ hY h3
  by_cases hu : Y = Finset.univ
  · subst hu
    have h1 : ind ((insert g G).erase e) Finset.univ ≤ ((insert g G).erase e).card :=
      Finset.card_le_card Finset.inter_subset_left
    rw [Finset.card_erase_of_mem he, Finset.card_insert_of_notMem hg] at h1
    rw [Finset.card_univ]; omega
  · have h1 := hG Y (by omega) hu
    have h2 : ind ((insert g G).erase e) Y ≤ ind G Y + 1 := by
      unfold ind
      refine (Finset.card_le_card (t := insert g (G ∩ cliqueFin Y)) ?_).trans
        (Finset.card_insert_le _ _)
      intro f hf
      simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_insert] at hf ⊢
      tauto
    omega

/-- delete `w` and make it a twin of `v` -/
def twin (G : Finset (Sym2 U)) (v w : U) : Finset (Sym2 U) := del G w ∪ star w (nb G v)

lemma twin_sparse {G : Finset (Sym2 U)} (hG : Strong G)
    (hc : G.card + 3 = 2 * Fintype.card U) {v w : U} (hvw : v ≠ w) (hadj : s(v, w) ∉ G)
    (hloop : s(v, v) ∉ G) (hdeg : (nb G v).card ≤ 3) : Sparse (twin G v w) := by
  have hs := sparse_of_strong hG hc
  intro Y hY
  by_cases h3 : Y.card ≤ 3
  · exact ind_small _ hY h3
  have hwn : w ∉ nb G v := fun h => hadj (mem_nb.1 h)
  have hvn : v ∉ nb G v := fun h => hloop (mem_nb.1 h)
  by_cases hw : w ∈ Y
  · have h1 : ind (twin G v w) Y ≤ ind G (Y.erase w) + (nb G v ∩ Y).card := by
      unfold ind
      rw [← card_star w (nb G v ∩ Y)]
      refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
      rintro ⟨a, b⟩ he
      change s(a, b) ∈ _ at he
      change s(a, b) ∈ _
      rw [Finset.mem_inter, mem_cliqueFin, mem_clique] at he
      obtain ⟨he, hab, ha, hb⟩ := he
      rcases Finset.mem_union.1 he with he | he
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
        simp only [Sym2.mem_iff, not_or] at h2
        refine Finset.mem_union_left _ (Finset.mem_inter.2 ⟨h1, mem_cliqueFin.2
          (mem_clique.2 ⟨hab, Finset.mem_erase.2 ⟨Ne.symm h2.1, ha⟩,
            Finset.mem_erase.2 ⟨Ne.symm h2.2, hb⟩⟩)⟩)
      · obtain ⟨y, hy, hye⟩ := mem_star.1 he
        refine Finset.mem_union_right _ ?_
        rw [← hye]
        refine mk_mem_star.2 (Finset.mem_inter.2 ⟨hy, ?_⟩)
        rcases Sym2.eq_iff.1 hye with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h2]; exact hb
        · rw [h2]; exact ha
    have hYw : (Y.erase w).card + 1 = Y.card := Finset.card_erase_add_one hw
    by_cases hv : v ∈ Y
    · have h2 : (nb G v ∩ Y).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans hdeg
      by_cases h4 : Y.card = 4
      · have h5 : ind G (Y.erase w) ≤ 3 := by
          refine (ind_le_choose _ _).trans ?_
          rw [show (Y.erase w).card = 3 by omega]; decide
        have h6 : (nb G v ∩ Y).card ≤ 2 := by
          have : nb G v ∩ Y ⊆ (Y.erase w).erase v := by
            intro y hy
            rw [Finset.mem_inter] at hy
            refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, hy.2⟩⟩
            · rintro rfl; exact hvn hy.1
            · rintro rfl; exact hwn hy.1
          have h7 := Finset.card_le_card this
          have h8 := Finset.card_erase_add_one (Finset.mem_erase.2 ⟨hvw, hv⟩)
          omega
        omega
      · have h5 := hG (Y.erase w) (by omega) (fun h => by
          have := Finset.mem_univ w; rw [← h] at this; simp at this)
        omega
    · -- compare with the set where `w` is replaced by `v`
      have hv' : v ∉ Y.erase w := fun h => hv (Finset.mem_of_mem_erase h)
      have h2 : ind G (Y.erase w) + (nb G v ∩ Y).card ≤ ind G (insert v (Y.erase w)) := by
        unfold ind
        rw [← card_star v (nb G v ∩ Y), ← Finset.card_union_of_disjoint]
        · apply Finset.card_le_card
          intro e he
          rcases Finset.mem_union.1 he with he | he
          · rw [Finset.mem_inter] at he ⊢
            exact ⟨he.1, mem_cliqueFin.2 (clique_mono (Finset.subset_insert _ _)
              (mem_cliqueFin.1 he.2))⟩
          · obtain ⟨y, hy, rfl⟩ := mem_star.1 he
            rw [Finset.mem_inter] at hy
            refine Finset.mem_inter.2 ⟨mem_nb.1 hy.1, mem_cliqueFin.2 (mem_clique.2 ⟨?_, by simp,
              Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨?_, hy.2⟩)⟩)⟩
            · rintro rfl; exact hvn hy.1
            · rintro rfl; exact hwn hy.1
        · rw [Finset.disjoint_left]
          intro e he he'
          obtain ⟨y, -, rfl⟩ := mem_star.1 he'
          exact hv' (mem_clique.1 (mem_cliqueFin.1 (Finset.mem_inter.1 he).2)).2.1
      have h5 := hs (insert v (Y.erase w)) (by rw [Finset.card_insert_of_notMem hv']; omega)
      rw [Finset.card_insert_of_notMem hv'] at h5
      omega
  · have h1 : ind (twin G v w) Y ≤ ind G Y := by
      apply Finset.card_le_card
      intro e he
      rw [Finset.mem_inter] at he ⊢
      refine ⟨?_, he.2⟩
      rcases Finset.mem_union.1 he.1 with h | h
      · exact (Finset.mem_filter.1 h).1
      · obtain ⟨y, -, rfl⟩ := mem_star.1 h
        exact absurd (mem_clique.1 (mem_cliqueFin.1 he.2)).2.1 hw
    have := hs Y hY
    omega

/-! degree sequences -/

/-- no two degrees differ by exactly one -/
def Gap (E : Finset (Sym2 U)) : Prop := ∀ x y, (nb E x).card ≠ (nb E y).card + 1

lemma nb_map {E E' : Finset (Sym2 U)} {σ : Equiv.Perm U}
    (h : (E' : Set (Sym2 U)) = Sym2.map σ '' (E : Set (Sym2 U))) (x : U) :
    (nb E' (σ x)).card = (nb E x).card := by
  rw [← Finset.card_map σ.toEmbedding (s := nb E x)]
  congr 1
  ext y
  rw [mem_nb, ← Finset.mem_coe, h, Finset.mem_map]
  constructor
  · rintro ⟨e, he, hey⟩
    refine ⟨σ.symm y, ?_, by simp⟩
    rw [mem_nb]
    have : e = s(x, σ.symm y) := by
      apply Sym2.map.injective σ.injective
      rw [hey]; simp
    rw [← this]; exact he
  · rintro ⟨z, hz, rfl⟩
    exact ⟨s(x, z), mem_nb.1 hz, rfl⟩

/-- a graph with a vertex whose degree is not a degree of `E` is not a copy of `E` -/
lemma not_copy {E E' : Finset (Sym2 U)} {x : U} (h : ∀ y, (nb E y).card ≠ (nb E' x).card) :
    ¬ ∃ σ : Equiv.Perm U, (E' : Set (Sym2 U)) = Sym2.map σ '' (E : Set (Sym2 U)) := by
  rintro ⟨σ, hσ⟩
  apply h (σ.symm x)
  rw [← nb_map hσ]; simp

lemma Gap.not_copy {E : Finset (Sym2 U)} (hE : Gap E) {f g : Sym2 U} (hf : f ∈ E)
    (hfd : ¬ f.IsDiag) (hg : g ∉ E) : ¬ ∃ σ : Equiv.Perm U,
      ((insert g (E.erase f) : Finset (Sym2 U)) : Set (Sym2 U)) =
        Sym2.map σ '' (E : Set (Sym2 U)) := by
  obtain ⟨a, haf, hag⟩ : ∃ a, a ∈ f ∧ a ∉ g := by
    by_contra hcon
    push Not at hcon
    induction f with | _ a b =>
    have hab : a ≠ b := by simpa using hfd
    have := (Sym2.mem_and_mem_iff hab).1 ⟨hcon a (by simp), hcon b (by simp)⟩
    exact hg (this ▸ hf)
  obtain ⟨b, rfl⟩ := haf
  apply Swarm.not_copy (x := a)
  have : nb (insert g (E.erase s(a, b))) a = (nb E a).erase b := by
    ext y
    simp only [mem_nb, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact absurd (h ▸ by simp) hag
      · exact ⟨fun h => h1 (by rw [h]), h2⟩
    · rintro ⟨h1, h2⟩
      exact Or.inr ⟨fun h => h1 (Sym2.congr_right.1 h), h2⟩
  intro y hy
  rw [this] at hy
  have h1 := Finset.card_erase_add_one (mem_nb.2 hf)
  exact hE a y (by omega)

lemma Gap.twin_not_copy {E : Finset (Sym2 U)} (hE : Gap E) {v w z : U} (hzv : s(v, z) ∈ E)
    (hzw : s(z, w) ∉ E) (hzw' : z ≠ w) : ¬ ∃ σ : Equiv.Perm U,
      (twin E v w : Set (Sym2 U)) = Sym2.map σ '' (E : Set (Sym2 U)) := by
  apply Swarm.not_copy (x := z)
  have : nb (twin E v w) z = insert w (nb E z) := by
    ext y
    simp only [mem_nb, twin, del, Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inr h.1
      · obtain ⟨u, hu, h⟩ := mem_star.1 h
        rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd h1.symm hzw'
        · exact Or.inl h1.symm
    · rintro (rfl | h)
      · right
        rw [Sym2.eq_swap]
        exact mk_mem_star.2 (mem_nb.2 hzv)
      · left
        refine ⟨h, ?_⟩
        simp only [Sym2.mem_iff, not_or]
        exact ⟨hzw'.symm, by rintro rfl; exact hzw h⟩
  intro y hy
  rw [this, Finset.card_insert_of_notMem (fun h => hzw (mem_nb.1 h))] at hy
  exact hE y z hy

end Planar

