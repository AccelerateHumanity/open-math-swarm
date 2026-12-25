/-! ### From weights to branch sets -/

/-- number of vertices of type `x` used by a list of pairs -/
def cnt (L : List (Fin 16 × Fin 16)) (x : Fin 16) : ℕ :=
  (L.map (fun d => (if d.1 = x then 1 else 0) + (if d.2 = x then 1 else 0))).sum

/-- repeat every pair according to its multiplicity -/
def expand (D : List (Fin 16 × Fin 16 × ℕ)) : List (Fin 16 × Fin 16) :=
  D.flatMap (fun d => List.replicate d.2.2 (d.1, d.2.1))

theorem cnt_expand (D : List (Fin 16 × Fin 16 × ℕ)) (x : Fin 16) :
    cnt (expand D) x = load D x := by
  induction D with
  | nil => rfl
  | cons d D ih =>
    simp only [cnt, expand, load] at ih ⊢
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
      List.sum_cons, List.map_replicate, List.sum_replicate, smul_eq_mul]
    congr 1
    split_ifs <;> ring

theorem realize {W : Type*} [DecidableEq W] (π : W → Fin 16) (X : Finset W)
    (L : List (Fin 16 × Fin 16)) (hL : ∀ d ∈ L, d.1 ≠ d.2)
    (hX : ∀ x, cnt L x ≤ (X.filter (fun p => π p = x)).card) :
    ∃ (B : Finset (Finset W)) (Y : Finset W), Y ⊆ X ∧
      (∀ b ∈ B, b ⊆ Y ∧ ∃ p q, p ≠ q ∧ b = {p, q} ∧ (π p, π q) ∈ L) ∧
      (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → Disjoint b b') ∧
      Y.card = 2 * B.card ∧ B.card = L.length ∧
      ∀ x, (Y.filter (fun p => π p = x)).card = cnt L x := by
  induction L with
  | nil => exact ⟨∅, ∅, by simp, by simp, by simp, by simp, by simp, by simp [cnt]⟩
  | cons d L ih =>
    have hc : ∀ x, cnt (d :: L) x
        = (if d.1 = x then 1 else 0) + (if d.2 = x then 1 else 0) + cnt L x := by
      intro x; simp [cnt]
    obtain ⟨B, Y, hYX, hB, hdis, h1, h2, h3⟩ := ih (fun d' hd' => hL d' (List.mem_cons_of_mem _ hd'))
      (fun x => by have := hX x; rw [hc] at this; omega)
    have hd := hL d List.mem_cons_self
    have hpick : ∀ x, cnt L x < cnt (d :: L) x → ∃ p ∈ X, p ∉ Y ∧ π p = x := by
      intro x hx
      have h4 : (Y.filter (fun p => π p = x)).card < (X.filter (fun p => π p = x)).card := by
        rw [h3]; exact hx.trans_le (hX x)
      obtain ⟨p, hp, hp'⟩ := Finset.exists_mem_notMem_of_card_lt_card h4
      simp only [Finset.mem_filter] at hp hp'
      exact ⟨p, hp.1, fun h => hp' ⟨h, hp.2⟩, hp.2⟩
    obtain ⟨p, hpX, hpY, hp⟩ := hpick d.1 (by rw [hc]; simp)
    obtain ⟨q, hqX, hqY, hq⟩ := hpick d.2 (by rw [hc]; simp)
    have hpq : p ≠ q := by rintro rfl; exact hd (hp.symm.trans hq)
    have hnew : ∀ b ∈ B, Disjoint ({p, q} : Finset W) b := by
      intro b hb
      rw [Finset.disjoint_left]
      intro z hz hzb
      have := (hB b hb).1 hzb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hpY this
      · exact hqY this
    have hnot : ({p, q} : Finset W) ∉ B := by
      intro h
      exact hpY ((hB _ h).1 (by simp))
    have hqins : p ∉ insert q Y := by simp [hpq, hpY]
    refine ⟨insert {p, q} B, insert p (insert q Y), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      simp only [Finset.mem_insert] at hz
      rcases hz with rfl | rfl | hz
      · exact hpX
      · exact hqX
      · exact hYX hz
    · intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · refine ⟨?_, p, q, hpq, rfl, ?_⟩
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          tauto
        · rw [hp, hq]; exact List.mem_cons_self
      · obtain ⟨h4, p', q', h5, h6, h7⟩ := hB b hb
        exact ⟨fun z hz => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h4 hz)), p', q', h5, h6,
          List.mem_cons_of_mem _ h7⟩
    · intro b hb b' hb' hbb
      rcases Finset.mem_insert.1 hb with rfl | hb <;> rcases Finset.mem_insert.1 hb' with rfl | hb'
      · exact absurd rfl hbb
      · exact hnew _ hb'
      · exact (hnew _ hb).symm
      · exact hdis b hb b' hb' hbb
    · rw [Finset.card_insert_of_notMem hqins, Finset.card_insert_of_notMem hqY,
        Finset.card_insert_of_notMem hnot]; omega
    · rw [Finset.card_insert_of_notMem hnot, h2]; rfl
    · intro x
      rw [hc, ← h3, Finset.filter_insert, Finset.filter_insert, hp, hq]
      have hq' : q ∉ Y.filter (fun p => π p = x) := fun h => hqY (Finset.mem_filter.1 h).1
      have hp' : p ∉ Y.filter (fun p => π p = x) := fun h => hpY (Finset.mem_filter.1 h).1
      by_cases e1 : d.1 = x <;> by_cases e2 : d.2 = x
      · exact absurd (e1.trans e2.symm) hd
      · simp [e1, e2, hp']; omega
      · simp [e1, e2, hq']; omega
      · simp [e1, e2]

/-- every set of vertices of a graph of Clebsch type carries a model of at least half its size -/
theorem half_model {W : Type*} [DecidableEq W] (G : SimpleGraph W) (π : W → Fin 16)
    (hG : ∀ p q, G.Adj p q ↔ p ≠ q ∧ A (π p) (π q) = false) (n : ℕ) :
    ∀ X : Finset W, X.card = n →
      ∃ B, IsModel2 G B ∧ (∀ b ∈ B, b ⊆ X) ∧ X.card ≤ 2 * B.card := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X hXn
  have hsum : ∀ Z : Finset W, Z.card = ∑ x, (Z.filter (fun p => π p = x)).card :=
    fun Z => Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ) (fun _ _ => by simp)
  rcases step (fun x => (X.filter (fun p => π p = x)).card) with ⟨L, hL, hc⟩ | ⟨D, hD⟩
  · -- a clique with half of the vertices
    refine ⟨(X.filter (fun p => π p ∈ L)).image (fun p => {p}), ⟨?_, ?_⟩, ?_, ?_⟩
    · intro b hb
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hb
      exact Or.inl ⟨p, rfl⟩
    · intro b hb b' hb' hbb
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hb'
      have hpq : p ≠ q := fun h => hbb (by rw [h])
      refine ⟨by simpa using hpq, p, by simp, q, by simp, (hG p q).2 ⟨hpq, ?_⟩⟩
      exact hL _ (Finset.mem_filter.1 hp).2 _ (Finset.mem_filter.1 hq).2
    · intro b hb
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hb
      simpa using (Finset.mem_filter.1 hp).1
    · rw [Finset.card_image_of_injective _ Finset.singleton_injective]
      have h1 : (X.filter (fun p => π p ∈ L)).card
          = ∑ x ∈ L, (X.filter (fun p => π p = x)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (s := X.filter (fun p => π p ∈ L)) (f := π) (t := L)
          (fun p hp => Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2)]
        apply Finset.sum_congr rfl
        intro x hx
        congr 1
        ext p
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hx⟩, h2⟩
      rw [h1, hsum X]; exact hc
  · -- a connected dominating matching
    have hmem : ∀ a b, (a, b) ∈ expand D → ∃ d ∈ D, d.1 = a ∧ d.2.1 = b := by
      intro a b hab
      obtain ⟨d, hd, h⟩ := List.mem_flatMap.1 hab
      have := List.eq_of_mem_replicate h
      simp only [Prod.mk.injEq] at this
      exact ⟨d, hd, this.1.symm, this.2.symm⟩
    obtain ⟨B, Y, hYX, hB, hdis, h1, h2, h3⟩ := realize π X (expand D)
      (by
        rintro ⟨a, b⟩ hab
        obtain ⟨d, hd, rfl, rfl⟩ := hmem a b hab
        exact (hD.ne d hd).1)
      (by intro x; rw [cnt_expand]; exact hD.le x)
    have hpos : 0 < B.card := by
      rw [h2, List.length_pos_iff_exists_mem]
      obtain ⟨d, hd, h⟩ := hD.pos
      exact ⟨(d.1, d.2.1), List.mem_flatMap.2 ⟨d, hd, List.mem_replicate.2 ⟨by omega, rfl⟩⟩⟩
    have hcard : (X \ Y).card + Y.card = X.card := Finset.card_sdiff_add_card_eq_card hYX
    obtain ⟨B', hB', hBX', hc'⟩ := ih (X \ Y).card (by omega) (X \ Y) rfl
    have hne' : ∀ b ∈ B', b.Nonempty := by
      intro b hb
      rcases hB'.1 b hb with ⟨p, rfl⟩ | ⟨p, q, -, rfl⟩ <;> simp
    have hcross : ∀ b ∈ B, ∀ b' ∈ B', Disjoint b b' ∧ ∃ p ∈ b, ∃ q ∈ b', G.Adj p q := by
      intro b hb b' hb'
      obtain ⟨hbY, p, q, hpq, rfl, hl⟩ := hB b hb
      obtain ⟨d, hd, hd1, hd2⟩ := hmem _ _ hl
      have hdisj : Disjoint ({p, q} : Finset W) b' := by
        rw [Finset.disjoint_left]
        intro z hz hz'
        exact (Finset.mem_sdiff.1 (hBX' b' hb' hz')).2 (hbY hz)
      refine ⟨hdisj, ?_⟩
      obtain ⟨z, hz⟩ := hne' b' hb'
      have hzXY := Finset.mem_sdiff.1 (hBX' b' hb' hz)
      have hzp : p ≠ z := by
        rintro rfl; exact hzXY.2 (hbY (by simp))
      have hzq : q ≠ z := by
        rintro rfl; exact hzXY.2 (hbY (by simp))
      by_contra hcon
      have e1 : A (π z) (π p) = true := by
        by_contra h
        refine hcon ⟨p, by simp, z, hz, ((hG z p).2 ⟨hzp.symm, by simpa using h⟩).symm⟩
      have e2 : A (π z) (π q) = true := by
        by_contra h
        refine hcon ⟨q, by simp, z, hz, ((hG z q).2 ⟨hzq.symm, by simpa using h⟩).symm⟩
      have h4 := hD.sat d hd (π z) (by rw [hd1]; exact e1) (by rw [hd2]; exact e2)
      rw [← cnt_expand, ← h3] at h4
      have h5 : Y.filter (fun p => π p = π z) = X.filter (fun p => π p = π z) :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hYX) h4.ge
      have h6 : z ∈ X.filter (fun p => π p = π z) := Finset.mem_filter.2 ⟨hzXY.1, rfl⟩
      rw [← h5] at h6
      exact hzXY.2 (Finset.mem_filter.1 h6).1
    refine ⟨B ∪ B', ⟨?_, ?_⟩, ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_union.1 hb with hb | hb
      · obtain ⟨-, p, q, hpq, rfl, hl⟩ := hB b hb
        obtain ⟨d, hd, hd1, hd2⟩ := hmem _ _ hl
        exact Or.inr ⟨p, q, (hG p q).2 ⟨hpq, by rw [← hd1, ← hd2]; exact (hD.ne d hd).2⟩, rfl⟩
      · exact hB'.1 b hb
    · intro b hb b' hb' hbb
      rcases Finset.mem_union.1 hb with hb | hb <;> rcases Finset.mem_union.1 hb' with hb' | hb'
      · have hdj := hdis b hb b' hb' hbb
        refine ⟨hdj, ?_⟩
        obtain ⟨-, p, q, hpq, rfl, hl⟩ := hB b hb
        obtain ⟨-, p', q', hpq', rfl, hl'⟩ := hB b' hb'
        obtain ⟨d, hd, hd1, hd2⟩ := hmem _ _ hl
        obtain ⟨d', hd', hd1', hd2'⟩ := hmem _ _ hl'
        have hj := hD.joined d hd d' hd'
        rw [hd1, hd2, hd1', hd2'] at hj
        have hneq : ∀ a ∈ ({p, q} : Finset W), ∀ b ∈ ({p', q'} : Finset W), a ≠ b := by
          intro a ha b hb hab
          exact Finset.disjoint_left.1 hdj ha (hab ▸ hb)
        by_contra hcon
        have hA : ∀ a ∈ ({p, q} : Finset W), ∀ b ∈ ({p', q'} : Finset W), A (π a) (π b) = true := by
          intro a ha b hb
          by_contra h
          exact hcon ⟨a, ha, b, hb, (hG a b).2 ⟨hneq a ha b hb, by simpa using h⟩⟩
        rw [hA p (by simp) p' (by simp), hA p (by simp) q' (by simp), hA q (by simp) p' (by simp),
          hA q (by simp) q' (by simp)] at hj
        simp at hj
      · exact hcross b hb b' hb'
      · obtain ⟨h4, p, hp, q, hq, h5⟩ := hcross b' hb' b hb
        exact ⟨h4.symm, q, hq, p, hp, h5.symm⟩
      · exact hB'.2 b hb b' hb' hbb
    · intro b hb
      rcases Finset.mem_union.1 hb with hb | hb
      · exact (hB b hb).1.trans hYX
      · exact (hBX' b hb).trans Finset.sdiff_subset
    · rw [Finset.card_union_of_disjoint]
      · omega
      · rw [Finset.disjoint_left]
        intro b hb hb'
        have := (hcross b hb b hb').1
        rw [disjoint_self] at this
        exact (hne' b hb').ne_empty this

/-! ### The statement -/

/-- The Clebsch graph: vertices are the vectors of `{0,1}^4`, two of them adjacent iff they differ
in exactly one coordinate (hypercube edges) or in all four coordinates (opposite vertices). -/
def clebsch : SimpleGraph (Fin 4 → Bool) where
  Adj x y := hammingDist x y = 1 ∨ hammingDist x y = 4
  symm := ⟨fun x y h => by rwa [hammingDist_comm y x]⟩
  loopless := ⟨fun x h => by simp at h⟩

/-- The inflation of `H` in which every vertex `v` is replaced by a clique of size `c v`
(possibly `0`), and cliques of adjacent vertices are completely joined. -/
def inflation {V : Type*} (H : SimpleGraph V) (c : V → ℕ) : SimpleGraph (Σ v, Fin (c v)) where
  Adj p q := p ≠ q ∧ (p.1 = q.1 ∨ H.Adj p.1 q.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm (fun h => h.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Question 4.3 of arXiv:2512.17114 (Costa, Luu, Wood, Yip) in the case of the Clebsch graph,
answered affirmatively: every inflation `G` of the complement of the Clebsch graph satisfies
Seymour's strengthening of Hadwiger's conjecture, that is, `G` has a complete graph model with
`χ(G)` branch sets, each of them a single vertex or the two ends of an edge. -/
def Statement : Prop :=
  ∀ c : (Fin 4 → Bool) → ℕ, ∃ B : Finset (Finset (Σ v, Fin (c v))),
    IsModel2 (inflation clebschᶜ c) B ∧ (B.card : ℕ∞) = (inflation clebschᶜ c).chromaticNumber

/-- binary code of a vector -/
def code (x : Fin 4 → Bool) : Fin 16 :=
  Fin.ofNat 16 ((x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat + 8 * (x 3).toNat)

theorem code_adj : ∀ x y : Fin 4 → Bool,
    (x = y ∨ (x ≠ y ∧ ¬ (hammingDist x y = 1 ∨ hammingDist x y = 4))) ↔
      A (code x) (code y) = false := by decide +kernel

theorem solution : Statement := by
  intro c
  have hG : ∀ p q : (Σ v, Fin (c v)), (inflation clebschᶜ c).Adj p q ↔
      p ≠ q ∧ A (code p.1) (code q.1) = false := by
    intro p q
    rw [← code_adj p.1 q.1]
    simp only [inflation, clebsch, SimpleGraph.compl_adj]
  obtain ⟨B, hB, hcol⟩ := exists_model_colorable (inflation clebschᶜ c)
    (fun X => half_model _ (fun p => code p.1) hG _ X rfl)
  have h1 := hcol.chromaticNumber_le
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.coe_ne_top _) h1)
  rw [← hn] at h1 ⊢
  obtain ⟨B', hB', hc'⟩ := Finset.exists_subset_card_eq (Nat.cast_le.1 h1)
  exact ⟨B', ⟨fun b hb => hB.1 b (hB' hb), fun b hb b' hb' => hB.2 b (hB' hb) b' (hB' hb')⟩,
    by rw [hc']⟩

end Swarm
