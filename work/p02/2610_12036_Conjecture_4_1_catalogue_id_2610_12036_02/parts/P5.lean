/-! ### Laman's theorem (sufficiency of the count) -/

section Laman

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Fintype V] {κ : Type} [DecidableEq κ] [Fintype κ]

/-- number of edges of `H` induced by `Y` -/
def ind (H : Finset (Sym2 V)) (Y : Finset V) : ℕ := (H ∩ cliqueFin Y).card

/-- the count `|E(Y)| ≤ 2|Y| - 3` -/
def Sparse (H : Finset (Sym2 V)) : Prop := ∀ Y : Finset V, 2 ≤ Y.card → ind H Y + 3 ≤ 2 * Y.card

lemma ind_mono {H H' : Finset (Sym2 V)} (h : H ⊆ H') (Y : Finset V) : ind H Y ≤ ind H' Y :=
  Finset.card_le_card (Finset.inter_subset_inter_right h)

lemma ind_super (H : Finset (Sym2 V)) (Y Z : Finset V) :
    ind H Y + ind H Z ≤ ind H (Y ∪ Z) + ind H (Y ∩ Z) := by
  unfold ind
  rw [← Finset.card_union_add_card_inter]
  apply add_le_add
  · apply Finset.card_le_card
    intro e he
    simp only [Finset.mem_union, Finset.mem_inter, mem_cliqueFin] at he ⊢
    rcases he with he | he
    · exact ⟨he.1, clique_mono Finset.subset_union_left he.2⟩
    · exact ⟨he.1, clique_mono Finset.subset_union_right he.2⟩
  · apply Finset.card_le_card
    rintro ⟨a, b⟩ he
    change s(a, b) ∈ _ at he
    change s(a, b) ∈ _
    simp only [Finset.mem_inter, mem_cliqueFin, mem_clique] at he ⊢
    tauto

lemma ind_le_choose (H : Finset (Sym2 V)) (Y : Finset V) : ind H Y ≤ Y.card.choose 2 := by
  rw [← card_cliqueFin]; exact Finset.card_le_card Finset.inter_subset_right

/-- the edges avoiding `x` -/
def del (H : Finset (Sym2 V)) (x : V) : Finset (Sym2 V) := H.filter (fun e => x ∉ e)

lemma eq_del_union_star (H : Finset (Sym2 V)) (x : V) :
    (H : Set (Sym2 V)) = (del H x : Set (Sym2 V)) ∪ star x (nb H x) := by
  ext e
  constructor
  · intro he
    by_cases hx : x ∈ e
    · obtain ⟨y, rfl⟩ := hx
      exact Or.inr (mk_mem_star.2 (mem_nb.2 he))
    · exact Or.inl (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨he, hx⟩))
  · rintro (h | h)
    · exact (Finset.mem_filter.1 h).1
    · obtain ⟨y, hy, rfl⟩ := mem_star.1 h
      exact mem_nb.1 hy

lemma tight_of {H : Finset (Sym2 V)} (hH : Sparse H) {x a b : V} (hab : a ≠ b) (hxa : x ≠ a)
    (hxb : x ≠ b) (hx : ∀ e ∈ H, x ∉ e) (h : ¬ (s(a, b) ∉ H ∧ Sparse (insert s(a, b) H))) :
    ∃ Y : Finset V, a ∈ Y ∧ b ∈ Y ∧ x ∉ Y ∧ 2 * Y.card ≤ ind H Y + 3 := by
  by_cases h1 : s(a, b) ∈ H
  · refine ⟨{a, b}, by simp, by simp, by simp [hxa, hxb], ?_⟩
    have : 1 ≤ ind H {a, b} :=
      Finset.card_pos.2 ⟨s(a, b), Finset.mem_inter.2 ⟨h1, mem_cliqueFin.2
        (mem_clique.2 ⟨hab, by simp, by simp⟩)⟩⟩
    rw [Finset.card_pair hab]; omega
  · have h2 : ¬ Sparse (insert s(a, b) H) := fun h' => h ⟨h1, h'⟩
    unfold Sparse at h2
    push Not at h2
    obtain ⟨Y, hY, hlt⟩ := h2
    have h3 := hH Y hY
    have hmem : a ∈ Y ∧ b ∈ Y := by
      by_contra hcon
      have : ind (insert s(a, b) H) Y = ind H Y := by
        unfold ind
        congr 1
        rw [Finset.insert_inter_of_notMem]
        rw [mem_cliqueFin, mem_clique]; tauto
      omega
    have h4 : ind (insert s(a, b) H) Y ≤ ind H Y + 1 := by
      unfold ind
      refine (Finset.card_le_card (t := insert s(a, b) (H ∩ cliqueFin Y)) ?_).trans
        (Finset.card_insert_le _ _)
      intro e he
      simp only [Finset.mem_inter, Finset.mem_insert] at he ⊢
      tauto
    refine ⟨Y.erase x, by simp [hxa.symm, hmem], by simp [hxb.symm, hmem], by simp, ?_⟩
    have h5 : ind H Y ≤ ind H (Y.erase x) := by
      apply Finset.card_le_card
      rintro ⟨u, v⟩ he
      change s(u, v) ∈ _ at he
      change s(u, v) ∈ _
      simp only [Finset.mem_inter, mem_cliqueFin, mem_clique, Finset.mem_erase] at he ⊢
      have := hx _ he.1
      simp only [Sym2.mem_iff, not_or] at this
      exact ⟨he.1, he.2.1, ⟨Ne.symm this.1, he.2.2.1⟩, ⟨Ne.symm this.2, he.2.2.2⟩⟩
    have h6 : (Y.erase x).card ≤ Y.card := Finset.card_le_card (Finset.erase_subset _ _)
    omega

/-- Sufficiency in Laman's theorem. -/
theorem laman (hκ : Fintype.card κ = 3) : ∀ k, ∀ X : Finset V, X.card = k →
    ∀ H : Finset (Sym2 V), H ⊆ cliqueFin X → Sparse H → GI κ (H : Set (Sym2 V)) := by
  intro k
  induction k with
  | zero =>
    intro X hX H hH _
    refine (GI_clique (κ := κ) (T := X) (by omega) (by omega)).mono ?_
    rw [← coe_cliqueFin]; exact_mod_cast hH
  | succ k ih =>
    intro X hX H hH hs
    by_cases hk : X.card ≤ 3
    · refine (GI_clique (κ := κ) (T := X) (by omega) (by omega)).mono ?_
      rw [← coe_cliqueFin]; exact_mod_cast hH
    push Not at hk
    -- a vertex of degree at most three
    obtain ⟨x, hxX, hx3⟩ : ∃ x ∈ X, (nb H x).card ≤ 3 := by
      by_contra hcon
      push Not at hcon
      have h1 : X.card * 4 ≤ ∑ x ∈ X, (nb H x).card := by
        rw [← smul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ fun x hx => hcon x hx
      have h2 : ∑ x ∈ X, (nb H x).card ≤ ∑ x, (nb H x).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [handshake H (by
        intro e he
        exact clique_mono (Finset.subset_univ _) (mem_cliqueFin.1 (hH he)))] at h2
      have h3 := hs X (by omega)
      have h4 : ind H X = H.card := by
        unfold ind; rw [Finset.inter_eq_left.2 hH]
      omega
    have hloop : x ∉ nb H x := fun h =>
      (mem_clique.1 (mem_cliqueFin.1 (hH (mem_nb.1 h)))).1 rfl
    have hcard : (X.erase x).card = k := by rw [Finset.card_erase_of_mem hxX, hX]; rfl
    have hdx : ∀ e ∈ del H x, x ∉ e := fun e he => (Finset.mem_filter.1 he).2
    have hdH : del H x ⊆ H := Finset.filter_subset _ _
    have hdX : del H x ⊆ cliqueFin (X.erase x) := by
      rintro ⟨a, b⟩ he
      have h1 := hdx _ he
      have h2 := mem_clique.1 (mem_cliqueFin.1 (hH (hdH he)))
      change x ∉ s(a, b) at h1
      simp only [Sym2.mem_iff, not_or] at h1
      exact mem_cliqueFin.2 (mem_clique.2 ⟨h2.1, Finset.mem_erase.2 ⟨Ne.symm h1.1, h2.2.1⟩,
        Finset.mem_erase.2 ⟨Ne.symm h1.2, h2.2.2⟩⟩)
    have hds : Sparse (del H x) := fun Y hY => le_trans (by have := ind_mono hdH Y; omega) (hs Y hY)
    rw [eq_del_union_star H x]
    by_cases h2 : (nb H x).card ≤ 2
    · exact (ih _ hcard _ hdX hds).zero_ext hdx hloop (by omega)
    have h3 : (nb H x).card = 3 := by omega
    obtain ⟨a, b, z, hab, haz, hbz, hnb⟩ := Finset.card_eq_three.1 h3
    have hxa : x ≠ a := by rintro rfl; exact hloop (by simp [hnb])
    have hxb : x ≠ b := by rintro rfl; exact hloop (by simp [hnb])
    have hxz : x ≠ z := by rintro rfl; exact hloop (by simp [hnb])
    have haX : a ∈ X := (mem_clique.1 (mem_cliqueFin.1 (hH (mem_nb.1 (by rw [hnb]; simp :
      a ∈ nb H x))))).2.2
    have hbX : b ∈ X := (mem_clique.1 (mem_cliqueFin.1 (hH (mem_nb.1 (by rw [hnb]; simp :
      b ∈ nb H x))))).2.2
    have hzX : z ∈ X := (mem_clique.1 (mem_cliqueFin.1 (hH (mem_nb.1 (by rw [hnb]; simp :
      z ∈ nb H x))))).2.2
    -- if a pair can be joined we are done
    have good : ∀ a b z : V, a ≠ b → a ≠ z → b ≠ z → x ≠ a → x ≠ b → x ≠ z → a ∈ X → b ∈ X →
        nb H x = {a, b, z} → (s(a, b) ∉ del H x ∧ Sparse (insert s(a, b) (del H x))) →
        GI κ ((del H x : Set (Sym2 V)) ∪ star x (nb H x)) := by
      intro a b z hab haz hbz hxa hxb hxz haX hbX hnb h
      rw [hnb]
      refine GI.one_ext hκ hdx hab haz hbz hxa hxb hxz (by simpa using h.1) ?_
      rw [← Finset.coe_insert]
      refine ih _ hcard _ ?_ h.2
      intro e he
      rcases Finset.mem_insert.1 he with rfl | he
      · exact mem_cliqueFin.2 (mem_clique.2 ⟨hab, Finset.mem_erase.2 ⟨hxa.symm, haX⟩,
          Finset.mem_erase.2 ⟨hxb.symm, hbX⟩⟩)
      · exact hdX he
    by_contra hcon
    obtain ⟨Y1, ha1, hb1, hx1, ht1⟩ := tight_of hds hab hxa hxb hdx
      (fun h => hcon (good a b z hab haz hbz hxa hxb hxz haX hbX hnb h))
    obtain ⟨Y2, ha2, hz2, hx2, ht2⟩ := tight_of hds haz hxa hxz hdx
      (fun h => hcon (good a z b haz hab hbz.symm hxa hxz hxb haX hzX
        (by rw [hnb]; ext; simp; tauto) h))
    obtain ⟨Y3, hb3, hz3, hx3', ht3⟩ := tight_of hds hbz hxb hxz hdx
      (fun h => hcon (good b z a hbz hab.symm haz.symm hxb hxz hxa hbX hzX
        (by rw [hnb]; ext; simp; tauto) h))
    -- a set containing all three neighbours is not tight
    have tri : ∀ Y : Finset V, a ∈ Y → b ∈ Y → z ∈ Y → x ∉ Y →
        ind (del H x) Y + 4 ≤ 2 * Y.card := by
      intro Y ha hb hz hx
      have h1 := hs (insert x Y) (by
        rw [Finset.card_insert_of_notMem hx]
        have := Finset.card_pos.2 ⟨a, ha⟩
        omega)
      rw [Finset.card_insert_of_notMem hx] at h1
      have h2 : ind (del H x) Y + 3 ≤ ind H (insert x Y) := by
        have hdis : Disjoint (del H x ∩ cliqueFin Y) (star x (nb H x)) := by
          rw [Finset.disjoint_left]
          intro e he he'
          obtain ⟨y, -, rfl⟩ := mem_star.1 he'
          exact hdx _ (Finset.mem_inter.1 he).1 (by simp)
        unfold ind
        rw [← h3, ← card_star x (nb H x), ← Finset.card_union_of_disjoint hdis]
        apply Finset.card_le_card
        intro e he
        rcases Finset.mem_union.1 he with he | he
        · rw [Finset.mem_inter] at he ⊢
          exact ⟨hdH he.1, mem_cliqueFin.2 (clique_mono (Finset.subset_insert _ _)
            (mem_cliqueFin.1 he.2))⟩
        · obtain ⟨y, hy, rfl⟩ := mem_star.1 he
          refine Finset.mem_inter.2 ⟨mem_nb.1 hy, mem_cliqueFin.2 (mem_clique.2 ⟨?_, by simp, ?_⟩)⟩
          · rintro rfl; exact hloop hy
          · rw [hnb] at hy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl <;> simp [*]
      omega
    -- two of the tight sets meet in one vertex only
    have meet : ∀ Y Z : Finset V, 2 * Y.card ≤ ind (del H x) Y + 3 →
        2 * Z.card ≤ ind (del H x) Z + 3 → x ∉ Y → x ∉ Z → a ∈ Y ∪ Z → b ∈ Y ∪ Z → z ∈ Y ∪ Z →
        (Y ∩ Z).card ≤ 1 := by
      intro Y Z hY hZ hxY hxZ ha hb hz
      by_contra hcard
      have h1 := hds (Y ∩ Z) (by omega)
      have h2 := ind_super (del H x) Y Z
      have h3 := tri (Y ∪ Z) ha hb hz (by simp [hxY, hxZ])
      have h4 := Finset.card_union_add_card_inter Y Z
      omega
    have m12 := meet Y1 Y2 ht1 ht2 hx1 hx2 (by simp [ha1]) (by simp [hb1]) (by simp [hz2])
    have m13 := meet Y1 Y3 ht1 ht3 hx1 hx3' (by simp [ha1]) (by simp [hb1]) (by simp [hz3])
    have m23 := meet Y2 Y3 ht2 ht3 hx2 hx3' (by simp [ha2]) (by simp [hb3]) (by simp [hz2])
    have disj : ∀ Y Z : Finset V, (Y ∩ Z).card ≤ 1 →
        Disjoint (del H x ∩ cliqueFin Y) (del H x ∩ cliqueFin Z) := by
      intro Y Z h
      rw [Finset.disjoint_left]
      rintro ⟨u, v⟩ h1 h2
      have h1 := mem_clique.1 (mem_cliqueFin.1 (Finset.mem_inter.1 h1).2)
      have h2 := mem_clique.1 (mem_cliqueFin.1 (Finset.mem_inter.1 h2).2)
      exact h1.1 (Finset.card_le_one.1 h u (Finset.mem_inter.2 ⟨h1.2.1, h2.2.1⟩) v
        (Finset.mem_inter.2 ⟨h1.2.2, h2.2.2⟩))
    have hU := tri (Y1 ∪ Y2 ∪ Y3) (by simp [ha1]) (by simp [hb1]) (by simp [hz2])
      (by simp [hx1, hx2, hx3'])
    have hsum : ind (del H x) Y1 + ind (del H x) Y2 + ind (del H x) Y3 ≤
        ind (del H x) (Y1 ∪ Y2 ∪ Y3) := by
      unfold ind
      rw [← Finset.card_union_of_disjoint (disj _ _ m12), ← Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.2 ⟨disj _ _ m13, disj _ _ m23⟩)]
      apply Finset.card_le_card
      intro e he
      simp only [Finset.mem_union, Finset.mem_inter, mem_cliqueFin] at he ⊢
      rcases he with (he | he) | he
      · exact ⟨he.1, clique_mono (fun v hv => by simp [hv]) he.2⟩
      · exact ⟨he.1, clique_mono (fun v hv => by simp [hv]) he.2⟩
      · exact ⟨he.1, clique_mono (fun v hv => by simp [hv]) he.2⟩
    have c1 := Finset.card_union_add_card_inter Y1 Y2
    have c2 := Finset.card_union_add_card_inter (Y1 ∪ Y2) Y3
    have c3 : 1 ≤ (Y1 ∩ Y2).card := Finset.card_pos.2 ⟨a, by simp [ha1, ha2]⟩
    have c4 : 2 ≤ ((Y1 ∪ Y2) ∩ Y3).card := by
      rw [← Finset.card_pair hbz]
      apply Finset.card_le_card
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> simp [*]
    omega

end Laman

