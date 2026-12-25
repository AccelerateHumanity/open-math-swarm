
/-- A shortest path from `v` to `x`. -/
lemma geo {G : SimpleGraph α} (h : G.Connected) (v x : α) : ∃ X : ℕ → α, X (G.dist v x) = x ∧
    (∀ i ≤ G.dist v x, G.dist v (X i) = i) ∧ ∀ i < G.dist v x, G.Adj (X i) (X (i + 1)) := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist v x
  refine ⟨p.getVert, by rw [← hp, p.getVert_length], ?_, fun i hi =>
    p.adj_getVert_succ (by omega)⟩
  intro i hi
  have h1 : G.dist v (p.getVert i) ≤ i :=
    (dist_le (p.take i)).trans (by rw [Walk.length_take]; exact min_le_left _ _)
  have h2 : G.dist (p.getVert i) x ≤ G.dist v x - i :=
    (dist_le (p.drop i)).trans (by rw [Walk.length_drop, hp])
  have h3 := h.dist_triangle (u := v) (v := p.getVert i) (w := x)
  omega

lemma sq_adj {G : SimpleGraph α} (h : G.Connected) (u x : α) :
    (graphSquare G).Adj u x ↔ u ≠ x ∧ G.dist u x ≤ 2 := by
  have e : G.edist u x = (G.dist u x : ℕ∞) := (h.preconnected u x).coe_dist_eq_edist.symm
  change (u ≠ x ∧ G.edist u x ≤ 2) ↔ _
  rw [e]
  exact and_congr_right fun _ => by exact_mod_cast Iff.rfl

lemma sq_edist {G : SimpleGraph α} (h : G.Connected) (v : α) : ∀ (d : ℕ) (x : α),
    G.dist v x = d → (graphSquare G).edist v x ≤ (((d + 1) / 2 : ℕ) : ℕ∞) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro x hx
    by_cases hvx : v = x
    · subst hvx; simp
    by_cases h2 : d ≤ 2
    · have ha := (sq_adj h v x).mpr ⟨hvx, hx ▸ h2⟩
      have h0 : d ≠ 0 := by
        rintro rfl
        exact hvx (h.dist_eq_zero_iff.mp hx)
      have e : (d + 1) / 2 = 1 := by omega
      rw [e, edist_eq_one_iff_adj.mpr ha]
      simp
    · obtain ⟨X, X1, X2, X3⟩ := geo h v x
      rw [hx] at X1 X2 X3
      have a1 := ih (d - 2) (by omega) (X (d - 2)) (X2 _ (by omega))
      have b1 := X3 (d - 2) (by omega)
      have b2 := X3 (d - 1) (by omega)
      rw [show d - 2 + 1 = d - 1 by omega] at b1
      rw [show d - 1 + 1 = d by omega, X1] at b2
      have b3 : G.dist (X (d - 2)) x ≤ 2 := by
        have := h.dist_triangle (u := X (d - 2)) (v := X (d - 1)) (w := x)
        rw [dist_eq_one_iff_adj.mpr b1, dist_eq_one_iff_adj.mpr b2] at this
        exact this
      have b4 : X (d - 2) ≠ x := by
        intro e
        have := X2 (d - 2) (by omega)
        rw [e, hx] at this; omega
      have a2 := edist_eq_one_iff_adj.mpr ((sq_adj h _ _).mpr ⟨b4, b3⟩)
      refine (SimpleGraph.edist_triangle (v := X (d - 2))).trans ?_
      rw [a2]
      refine (add_le_add_left a1 1).trans ?_
      have e : (d + 1) / 2 = (d - 2 + 1) / 2 + 1 := by omega
      rw [e]; push_cast; exact le_rfl

theorem solution : type_of% @WrittenOnTheWallII.GraphConjecture183.conjecture183 := by
  intro α _ _ _ G _ h
  classical
  have hconn : Cn G univ := by
    intro f hf x _ y _
    obtain ⟨w⟩ := h.preconnected x y
    induction w with
    | nil => rfl
    | cons ha _ ih => exact (hf _ (mem_univ _) _ (mem_univ _) ha).trans (ih (mem_univ _) (mem_univ _))
  have fin : ∀ (D B : Finset α) (k N : ℕ), D.Nonempty → Cn G D →
      (∀ x, x ∉ D → ∃ y ∈ D, G.Adj x y) → Bip G B → D.card + k ≤ B.card →
      N ≤ Fintype.card α + k → (N : ℝ) ≤ Ls G + b G := by
    intro D B k N d1 d2 d3 d4 d5 d6
    have l1 := Ls_ge G d1 d2 d3
    have l2 := b_ge G d4
    have l3 : (D.card : ℝ) + k ≤ B.card := by exact_mod_cast d5
    have l4 : (N : ℝ) ≤ Fintype.card α + k := by exact_mod_cast d6
    linarith
  obtain ⟨v, hv⟩ := (graphSquare G).exists_maximal_degree_vertex
  set R := (graphSquare G).radius.toNat with hR
  let far : Finset α := univ.filter (fun x => 3 ≤ G.dist v x)
  have mfar : ∀ x, x ∈ far ↔ 3 ≤ G.dist v x := fun x => by simp [far]
  have hcount : (graphSquare G).maxDegree + 1 + far.card = Fintype.card α := by
    rw [hv, ← card_neighborFinset_eq_degree]
    have hvn : v ∉ (graphSquare G).neighborFinset v := by simp
    rw [← card_insert_of_notMem hvn, ← card_union_of_disjoint, ← card_univ]
    · congr 1
      ext x
      simp only [mem_union, mem_insert, mem_neighborFinset, mfar, sq_adj h, mem_univ, iff_true]
      by_cases e : x = v
      · exact Or.inl (Or.inl e)
      · by_cases e2 : G.dist v x ≤ 2
        · exact Or.inl (Or.inr ⟨fun h => e h.symm, e2⟩)
        · exact Or.inr (by omega)
    · rw [Finset.disjoint_left]
      intro x hx hx'
      rw [mfar] at hx'
      rcases mem_insert.mp hx with rfl | hx
      · simp at hx'
      · rw [mem_neighborFinset, sq_adj h] at hx
        omega
  obtain ⟨w, hw⟩ := (graphSquare G).exists_edist_eq_eccent_of_finite v
  set e := G.dist v w with he
  have hRe : 2 * R ≤ e + 1 := by
    have h1 : (graphSquare G).radius ≤ (((e + 1) / 2 : ℕ) : ℕ∞) :=
      (radius_le_eccent (u := v)).trans (hw ▸ sq_edist h v e w he.symm)
    have h2 : R ≤ (e + 1) / 2 := by
      have := ENat.toNat_le_toNat h1 (ENat.coe_ne_top _)
      rwa [ENat.toNat_coe] at this
    omega
  obtain ⟨X, X1, X2, X3⟩ := geo h v w
  rw [← he] at X1 X2 X3
  have hXinj : ∀ i j, i ≤ e → j ≤ e → X i = X j → i = j := by
    intro i j a b c
    rw [← X2 i a, ← X2 j b, c]
  have hsub : (Finset.Icc 3 e).image X ⊆ far := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    rw [Finset.mem_Icc] at hi
    rw [mfar, X2 i hi.2]; exact hi.1
  have hcim : ((Finset.Icc 3 e).image X).card = e + 1 - 3 := by
    rw [card_image_of_injOn, Nat.card_Icc]
    intro i hi j hj hij
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
    exact hXinj i j hi.2 hj.2 hij
  have hfar := card_le_card hsub
  rw [hcim] at hfar
  suffices hmain : (((graphSquare G).maxDegree + 2 * R : ℕ) : ℝ) ≤ Ls G + b G by
    push_cast at hmain
    exact hmain
  by_cases hc : 2 * R ≤ far.card + 2
  · obtain ⟨y, hy⟩ : ∃ y, G.Adj v y := by
      obtain ⟨y, hy⟩ := card_pos.mp (h.preconnected.degree_pos_of_nontrivial v)
      exact ⟨y, (mem_neighborFinset _ _ _).mp hy⟩
    obtain ⟨D, B, d1, d2, d3, d4, d5⟩ := greedy hconn 1 _ {v} {v, y} le_rfl (singleton_nonempty _)
      (by
        intro f _ a ha b hb
        rw [mem_singleton] at ha hb
        rw [ha, hb]) (by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Or.inl (by simp)
        · exact Or.inr ⟨v, by simp, hy.symm⟩) (by
        refine ⟨fun x => decide (x = v), ?_⟩
        intro a ha b hb hab
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab.ne rfl).elim
        · simp [hab.ne']
        · simp [hab.ne]
        · exact (hab.ne rfl).elim) (by rw [card_pair hy.ne, card_singleton])
      ⟨fun _ => y, fun _ _ _ _ _ => rfl, fun z hz r hr ha => by
        simp only [mem_insert, mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact (hz.2 r (by simp) ha).elim
        · rfl⟩
    exact fin D B 1 _ d1 d2 d3 d4 d5 (by omega)
  · have hfe : (Finset.Icc 3 e).image X = far := eq_of_subset_of_card_le hsub (by omega)
    have hdiff : ∀ x y, G.Adj x y → G.dist v y ≤ G.dist v x + 1 := by
      intro x y hxy
      have := h.dist_triangle (u := v) (v := x) (w := y)
      rwa [dist_eq_one_iff_adj.mpr hxy] at this
    by_cases hT : Tight G
    · exfalso
      by_cases h3 : e = 3
      · have huf : ∀ x, 3 ≤ G.dist v x → x = w := by
          intro x hx
          rw [← mfar, ← hfe, h3] at hx
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
          rw [Finset.mem_Icc] at hi
          obtain rfl : i = 3 := by omega
          rw [← h3]; exact X1
        have hwv : v ≠ w := by
          intro hh
          have : G.dist v w = 0 := by rw [← hh]; simp
          omega
        refine unique_far (G := G) (v := v) (w := w) ⟨hconn, hT, ?_, ?_, hwv⟩ ?_
        · intro y hy hy'
          have a1 := dist_eq_one_iff_adj.mpr hy.symm
          have a2 := hdiff y w hy'
          omega
        · intro ha
          have := dist_eq_one_iff_adj.mpr ha
          omega
        · intro x hx
          have hd : G.dist v x ≤ 2 := by
            by_contra hh
            exact hx (huf x (by omega))
          obtain ⟨Y, Y1, Y2, Y3⟩ := geo h v x
          have Y0 : Y 0 = v := ((h.dist_eq_zero_iff).mp (Y2 0 (by omega))).symm
          obtain h0 | h0 | h0 : G.dist v x = 0 ∨ G.dist v x = 1 ∨ G.dist v x = 2 := by omega
          · exact Or.inl ((h.dist_eq_zero_iff).mp h0).symm
          · exact Or.inr (Or.inl (dist_eq_one_iff_adj.mp h0))
          · right; right
            rw [h0] at Y1 Y3
            exact ⟨Y 1, Y0 ▸ (Y3 0 (by omega)).symm, Y1 ▸ Y3 1 (by omega)⟩
      · have he5 : 5 ≤ e := by omega
        have c1 := X3 (e - 3) (by omega)
        have c2 := X3 (e - 2) (by omega)
        have c3 := X3 (e - 1) (by omega)
        rw [show e - 3 + 1 = e - 2 by omega] at c1
        rw [show e - 2 + 1 = e - 1 by omega] at c2
        rw [show e - 1 + 1 = e by omega] at c3
        have d0 := X2 (e - 3) (by omega)
        have d1 := X2 (e - 2) (by omega)
        have d2 := X2 (e - 1) (by omega)
        have d3 := X2 e le_rfl
        refine leaf hconn hT c1 c2 c3 ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro ha; have := hdiff _ _ ha; omega
        · intro ha; have := hdiff _ _ ha; omega
        · intro ha; have := hdiff _ _ ha; omega
        · intro ha; have := hXinj _ _ (by omega) (by omega) ha; omega
        · intro ha; have := hXinj _ _ (by omega) (by omega) ha; omega
        · intro ha; have := hXinj _ _ (by omega) (by omega) ha; omega
        · intro z hz
          have a1 := hdiff _ _ hz.symm
          have a2 : z ∈ far := (mfar z).mpr (by omega)
          rw [← hfe] at a2
          obtain ⟨i, hi, rfl⟩ := mem_image.mp a2
          rw [Finset.mem_Icc] at hi
          have a3 := X2 i hi.2
          have a4 : i ≠ e := by rintro rfl; exact hz.ne rfl
          obtain rfl : i = e - 1 := by omega
          rfl
    · unfold Tight at hT
      push Not at hT
      obtain ⟨D, B, d1, d2, d3, d4, d5⟩ := hT
      exact fin D B 2 _ d1 d2 d3 d4 (by omega) (by omega)

end Swarm
