section Extremal

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- number of neighbours of `x` in `S`. -/
def dg (x : V) (S : Finset V) : ℕ := (S.filter (fun y => G.Adj x y)).card

/-- number of adjacent pairs in `A × B`; `pr G S S` is twice the number of edges inside `S`. -/
def pr (A B : Finset V) : ℕ := ∑ x ∈ A, dg G x B

theorem pr_comm (A B : Finset V) : pr G A B = pr G B A := by
  simp only [pr, dg, card_filter]
  rw [sum_comm]
  simp only [G.adj_comm]

theorem dg_union (x : V) {A B : Finset V} (h : Disjoint A B) :
    dg G x (A ∪ B) = dg G x A + dg G x B := by
  simp only [dg, card_filter]; exact sum_union h

theorem pr_split {A B : Finset V} (h : Disjoint A B) :
    pr G (A ∪ B) (A ∪ B) = pr G A A + 2 * pr G B A + pr G B B := by
  have h1 : pr G (A ∪ B) (A ∪ B) = pr G A (A ∪ B) + pr G B (A ∪ B) := sum_union h
  have h2 : ∀ C, pr G C (A ∪ B) = pr G C A + pr G C B := by
    intro C; simp only [pr, dg_union G _ h, sum_add_distrib]
  rw [h1, h2, h2, pr_comm G A B]; ring

theorem pr_erase {S : Finset V} {y : V} (hy : y ∈ S) :
    pr G S S = 2 * dg G y S + pr G (S.erase y) (S.erase y) := by
  have hd : Disjoint {y} (S.erase y) := by simp
  have hu : {y} ∪ S.erase y = S := by rw [← insert_eq, insert_erase hy]
  have h := pr_split G hd
  rw [hu, pr_comm G (S.erase y) {y}] at h
  have h1 : dg G y {y} = 0 := by simp [dg, filter_singleton]
  have h2 : dg G y S = dg G y {y} + dg G y (S.erase y) := by rw [← dg_union G y hd, hu]
  simp only [pr, sum_singleton] at h ⊢
  omega

/-- every `K₄` has a vertex not adjacent to any outside vertex with three neighbours in the `K₄`. -/
def Q : Prop := ∀ W : Finset V, G.IsNClique 4 W →
  ∃ a ∈ W, ∀ x, x ∉ W → 3 ≤ dg G x W → ¬ G.Adj x a

variable {G}

theorem Q.le_three (hQ : Q G) {W : Finset V} (hW : G.IsNClique 4 W) {x : V} (hx : x ∉ W) :
    dg G x W ≤ 3 := by
  obtain ⟨a, ha, h⟩ := hQ W hW
  by_contra hlt
  have h1 : W.filter (fun y => G.Adj x y) = W :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [hW.card_eq]; unfold dg at hlt; omega)
  have h2 : a ∈ W.filter (fun y => G.Adj x y) := by rw [h1]; exact ha
  exact h x hx (by omega) (mem_filter.1 h2).2

theorem Q.indep (hQ : Q G) {W : Finset V} (hW : G.IsNClique 4 W) {x y : V} (hx : x ∉ W)
    (hy : y ∉ W) (hx3 : 3 ≤ dg G x W) (hy3 : 3 ≤ dg G y W) : ¬ G.Adj x y := by
  intro hxy
  obtain ⟨a, ha, h⟩ := hQ W hW
  have key : ∀ z, z ∉ W → 3 ≤ dg G z W → ∀ w ∈ W.erase a, G.Adj z w := by
    intro z hz hz3 w hw
    have hs : W.filter (fun y => G.Adj z y) ⊆ W.erase a := by
      intro u hu
      rw [mem_filter] at hu
      exact mem_erase.2 ⟨fun hua => h z hz hz3 (hua ▸ hu.2), hu.1⟩
    have h1 := eq_of_subset_of_card_le hs (by
      rw [card_erase_of_mem ha, hW.card_eq]; exact hz3)
    rw [← h1] at hw
    exact (mem_filter.1 hw).2
  have hW' : G.IsNClique 4 (insert x (W.erase a)) := by
    have h3 : G.IsNClique 3 (W.erase a) := by
      refine ⟨hW.isClique.subset (by simp), ?_⟩
      rw [card_erase_of_mem ha, hW.card_eq]
    exact h3.insert (key x hx hx3)
  have hy' : y ∉ insert x (W.erase a) := by
    simp only [mem_insert, not_or]
    exact ⟨hxy.ne', fun h => hy (mem_of_mem_erase h)⟩
  have h4 := hQ.le_three hW' hy'
  have h5 : (insert x (W.erase a)).filter (fun z => G.Adj y z) = insert x (W.erase a) := by
    apply filter_true_of_mem
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact hxy.symm
    · exact key y hy hy3 z hz
  unfold dg at h4
  rw [h5, hW'.card_eq] at h4
  omega

theorem pr_clique {W : Finset V} (hW : G.IsNClique 4 W) : pr G W W = 12 := by
  have : ∀ x ∈ W, dg G x W = 3 := by
    intro x hx
    have : W.filter (fun y => G.Adj x y) = W.erase x := by
      ext y
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2.ne', h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, hW.isClique hx h2 h1.symm⟩
    rw [dg, this, card_erase_of_mem hx, hW.card_eq]
  rw [pr, sum_congr rfl this, sum_const, hW.card_eq]; rfl

/-- Turán's theorem inside `S`. -/
theorem pr_cliqueFree (S : Finset V) (h : ∀ W ⊆ S, ¬ G.IsNClique 4 W) :
    pr G S S ≤ 2 * (S.card ^ 2 / 3) := by
  let H := G.induce (S : Set V)
  have hf : H.CliqueFree (3 + 1) := by
    intro W hW
    refine h (W.map (Function.Embedding.subtype _)) ?_ ?_
    · intro x hx
      obtain ⟨y, -, rfl⟩ := mem_map.1 hx
      exact y.2
    · have := hW.map (f := Function.Embedding.subtype _)
      refine this.mono ?_
      intro x y hxy
      rw [SimpleGraph.map_adj] at hxy
      obtain ⟨u, v, huv, rfl, rfl⟩ := hxy
      exact huv
  classical
  have h1 := hf.card_edgeFinset_le
  rw [SimpleGraph.turanNumber_three] at h1
  have h2 := H.sum_degrees_eq_twice_card_edges
  have h3 : ∀ x : (S : Set V), H.degree x = dg G x S := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, dg,
      ← card_map (Function.Embedding.subtype (· ∈ (S : Set V)))]
    congr 1
    ext y
    simp only [mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.subtype_apply, mem_filter]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨u.2, hu⟩
    · rintro ⟨hy, hxy⟩; exact ⟨⟨y, hy⟩, hxy, rfl⟩
  have h4 : pr G S S = ∑ x : (S : Set V), H.degree x := by
    simp only [h3, pr]
    exact (sum_coe_sort S (fun x => dg G x S)).symm
  have h5 : Fintype.card (S : Set V) = S.card := by simp
  rw [h5] at h1
  rw [h4, h2]
  omega

theorem sq_step (m : ℕ) : (m + 1) ^ 2 / 3 = m ^ 2 / 3 + (2 * m + 2) / 3 := by
  obtain ⟨k, s, hs, rfl⟩ : ∃ k s, s < 3 ∧ m = 3 * k + s := ⟨m / 3, m % 3, by omega, by omega⟩
  have e1 : (3 * k + s + 1) ^ 2 = 3 * (3 * k ^ 2 + 2 * k * (s + 1)) + (s + 1) ^ 2 := by ring
  have e2 : (3 * k + s) ^ 2 = 3 * (3 * k ^ 2 + 2 * k * s) + s ^ 2 := by ring
  rw [e1, e2]
  interval_cases s <;> omega

theorem sq_step4 (m : ℕ) : (m + 4) ^ 2 / 3 = m ^ 2 / 3 + 2 * m + 3 + (2 * m + 8) / 3 := by
  have h1 := sq_step m
  have h2 : (m + 2) ^ 2 / 3 = (m + 1) ^ 2 / 3 + (2 * (m + 1) + 2) / 3 := sq_step (m + 1)
  have h3 : (m + 3) ^ 2 / 3 = (m + 2) ^ 2 / 3 + (2 * (m + 2) + 2) / 3 := sq_step (m + 2)
  have h4 : (m + 4) ^ 2 / 3 = (m + 3) ^ 2 / 3 + (2 * (m + 3) + 2) / 3 := sq_step (m + 3)
  have h5 : (2 * m + 2) / 3 + (2 * (m + 1) + 2) / 3 + (2 * (m + 2) + 2) / 3 = 2 * m + 3 := by
    obtain h | h | h : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    all_goals omega
  have h6 : 2 * (m + 3) + 2 = 2 * m + 8 := by ring
  rw [h6] at h4
  omega

/-- facts about a `K₄` inside `S`. `X` is the set of vertices with three neighbours in it. -/
theorem step (hQ : Q G) {S W : Finset V} (hWS : W ⊆ S) (hW : G.IsNClique 4 W) :
    ∃ X : Finset V, X ⊆ S \ W ∧ (∀ y ∈ X, 3 ≤ dg G y W) ∧
      pr G S S = 12 + 2 * pr G (S \ W) W + pr G (S \ W) (S \ W) ∧
      pr G (S \ W) W ≤ 2 * (S \ W).card + X.card ∧
      (∀ v ∈ S \ W, dg G v W = 0 → pr G (S \ W) W + 2 ≤ 2 * (S \ W).card + X.card) ∧
      ∀ y ∈ X, dg G y S + X.card + 1 ≤ S.card := by
  refine ⟨(S \ W).filter (fun x => 3 ≤ dg G x W), filter_subset _ _,
    fun y hy => (mem_filter.1 hy).2, ?_, ?_, ?_, ?_⟩
  · have := pr_split G (disjoint_sdiff (s := W) (t := S))
    rwa [union_sdiff_of_subset hWS, pr_clique hW] at this
  · rw [card_filter, mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    have := hQ.le_three hW (mem_sdiff.1 hx).2
    split_ifs <;> omega
  · intro v hv hv0
    rw [card_filter, mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib, pr,
      ← add_sum_erase _ _ hv, ← add_sum_erase _ _ hv, hv0]
    have : ∑ x ∈ (S \ W).erase v, dg G x W ≤
        ∑ x ∈ (S \ W).erase v, (2 + if 3 ≤ dg G x W then 1 else 0) := by
      apply sum_le_sum
      intro x hx
      have := hQ.le_three hW (mem_sdiff.1 (mem_of_mem_erase hx)).2
      split_ifs <;> omega
    simp only [show ¬ 3 ≤ 0 by omega, ite_false]
    omega
  · intro y hy
    set X := (S \ W).filter (fun x => 3 ≤ dg G x W) with hX
    obtain ⟨a, ha, h⟩ := hQ W hW
    have hy' := mem_filter.1 hy
    have hyW := (mem_sdiff.1 hy'.1).2
    have haX : a ∉ X := fun h => (mem_sdiff.1 (mem_filter.1 h).1).2 ha
    have hd : Disjoint (S.filter (fun z => G.Adj y z)) (insert a X) := by
      rw [disjoint_left]
      intro z hz hz'
      have hz2 := (mem_filter.1 hz).2
      rcases mem_insert.1 hz' with rfl | hz'
      · exact h y hyW hy'.2 hz2
      · have hz'' := mem_filter.1 hz'
        exact hQ.indep hW hyW (mem_sdiff.1 hz''.1).2 hy'.2 hz''.2 hz2
    have hs : S.filter (fun z => G.Adj y z) ∪ insert a X ⊆ S := by
      apply union_subset (filter_subset _ _)
      apply insert_subset (hWS ha)
      exact (filter_subset _ _).trans sdiff_subset
    have := card_le_card hs
    rw [card_union_of_disjoint hd, card_insert_of_notMem haX] at this
    unfold dg
    omega

/-- A graph with property `Q` has at most one edge more than the Turán graph. -/
theorem boundC (hQ : Q G) : ∀ (n : ℕ) (S : Finset V), S.card = n →
    pr G S S ≤ 2 * (n ^ 2 / 3) + 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hS
    by_cases hf : ∀ W ⊆ S, ¬ G.IsNClique 4 W
    · have := pr_cliqueFree S hf
      rw [hS] at this; omega
    push Not at hf
    obtain ⟨W, hWS, hW⟩ := hf
    obtain ⟨X, hX, -, h1, h2, -, h4⟩ := step hQ hWS hW
    have hm : (S \ W).card + 4 = n := by
      have := card_sdiff_add_card_eq_card hWS
      rw [hW.card_eq] at this; omega
    have hXc := card_le_card hX
    set m := (S \ W).card with hmdef
    have hs4 := sq_step4 m
    by_cases hm0 : m = 0
    · have hE : S \ W = ∅ := card_eq_zero.1 (by rw [← hmdef]; exact hm0)
      have h5 : pr G (S \ W) W = 0 := by rw [hE]; simp [pr]
      have h6 : pr G (S \ W) (S \ W) = 0 := by rw [hE]; simp [pr]
      rw [h5, h6] at h1
      rw [← hm, hm0]
      omega
    by_cases hx : 3 * X.card + 1 ≤ 2 * m
    · have h5 := ih m (by omega) (S \ W) rfl
      rw [← hm, hs4]
      omega
    · obtain ⟨y, hy⟩ : X.Nonempty := by rw [← card_pos]; omega
      have hyS : y ∈ S := (mem_sdiff.1 (hX hy)).1
      have h5 := ih (m + 3) (by omega) (S.erase y) (by rw [card_erase_of_mem hyS]; omega)
      have h6 := pr_erase G hyS
      have h7 := h4 y hy
      have h8 := sq_step (m + 3)
      rw [show m + 3 + 1 = m + 4 by omega] at h8
      rw [← hm, h8]
      omega

/-- With a vertex that has no neighbour in some `K₄` there are fewer edges than in `T(n,3)`. -/
theorem boundD (hQ : Q G) {W : Finset V} (hW : G.IsNClique 4 W) {v : V} (hv : v ∉ W)
    (hv0 : dg G v W = 0) : ∀ (n : ℕ) (S : Finset V), S.card = n → W ⊆ S → v ∈ S →
    pr G S S + 2 ≤ 2 * (n ^ 2 / 3) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hS hWS hvS
    obtain ⟨X, hX, hX3, h1, -, h3, h4⟩ := step hQ hWS hW
    have hm : (S \ W).card + 4 = n := by
      have := card_sdiff_add_card_eq_card hWS
      rw [hW.card_eq] at this; omega
    have hvM : v ∈ S \ W := mem_sdiff.2 ⟨hvS, hv⟩
    have h3 := h3 v hvM hv0
    have hm1 : 0 < (S \ W).card := card_pos.2 ⟨v, hvM⟩
    have h5 := boundC hQ _ (S \ W) rfl
    set m := (S \ W).card with hmdef
    have hs4 := sq_step4 m
    by_cases hx : 3 * X.card + 1 ≤ 2 * m
    · rw [← hm, hs4]
      omega
    · obtain ⟨y, hy⟩ : X.Nonempty := by rw [← card_pos]; omega
      have hyS : y ∈ S := (mem_sdiff.1 (hX hy)).1
      have hyW : y ∉ W := (mem_sdiff.1 (hX hy)).2
      have hyv : v ≠ y := by
        rintro rfl
        have := hX3 v hy
        omega
      have h5 := ih (m + 3) (by omega) (S.erase y) (by rw [card_erase_of_mem hyS]; omega)
        (fun w hw => mem_erase.2 ⟨fun h => hyW (h ▸ hw), hWS hw⟩) (mem_erase.2 ⟨hyv, hvS⟩)
      have h6 := pr_erase G hyS
      have h7 := h4 y hy
      have h8 := sq_step (m + 3)
      rw [show m + 3 + 1 = m + 4 by omega] at h8
      rw [← hm, h8]
      omega

end Extremal

section Final

theorem k4_vertices {V : Type*} [DecidableEq V] {G : SimpleGraph V} {W : Finset V}
    (h : G.IsNClique 4 W) : ∃ a b c d, G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧
      G.Adj b d ∧ G.Adj c d ∧ W = {a, b, c, d} := by
  obtain ⟨a, ha⟩ : W.Nonempty := by rw [← card_pos, h.card_eq]; omega
  have h3 : (W.erase a).card = 3 := by rw [card_erase_of_mem ha, h.card_eq]
  obtain ⟨b, c, d, bc, bd, cd, he⟩ := card_eq_three.1 h3
  have hW : W = {a, b, c, d} := by rw [← insert_erase ha, he]
  have hm : ∀ x ∈ ({b, c, d} : Finset V), x ∈ W ∧ a ≠ x := by
    intro x hx
    rw [← he, mem_erase] at hx
    exact ⟨hx.2, hx.1.symm⟩
  have hb := hm b (by simp)
  have hc := hm c (by simp)
  have hd := hm d (by simp)
  exact ⟨a, b, c, d, h.isClique ha hb.1 hb.2, h.isClique ha hc.1 hc.2, h.isClique ha hd.1 hd.2,
    h.isClique hb.1 hc.1 bc, h.isClique hb.1 hd.1 bd, h.isClique hc.1 hd.1 cd, hW⟩

/-- three residues without an induced path, before and after a move: impossible. -/
theorem residues {x y u w : ℕ} (hx : x < 3) (hy : y < 3) (hu : u < 3) (hw : w < 3) (h : u ≠ w)
    (a1 : x ≠ u → u ≠ y → x ≠ y) (a2 : u ≠ x → x ≠ y → u ≠ y) (a3 : u ≠ y → y ≠ x → u ≠ x)
    (b1 : x ≠ w → w ≠ y → x ≠ y) (b2 : w ≠ x → x ≠ y → w ≠ y) (b3 : w ≠ y → y ≠ x → w ≠ x) :
    False := by
  interval_cases x <;> interval_cases y <;> interval_cases u <;> interval_cases w <;> simp_all

theorem dg_four {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x a b c d : V} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    dg G x {a, b, c, d} = (if G.Adj x a then 1 else 0) + ((if G.Adj x b then 1 else 0) +
      ((if G.Adj x c then 1 else 0) + if G.Adj x d then 1 else 0)) := by
  rw [dg, card_filter, sum_insert (by simp [ab, ac, ad]), sum_insert (by simp [bc, bd]),
    sum_insert (by simp [cd]), sum_singleton]

/-- What the local lemma says about a `K₄` of a connected graph with `mob G = 2`. -/
theorem clique_facts {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hc : G.Connected) (hm : mob G = 2) {W : Finset V}
    (hW : G.IsNClique 4 W) :
    (∃ v, v ∉ W ∧ dg G v W = 0) ∧ ∃ a ∈ W, ∀ x, x ∉ W → 3 ≤ dg G x W → ¬ G.Adj x a := by
  obtain ⟨a, b, c, d, ab, ac, ad, bc, bd, cd, rfl⟩ := k4_vertices hW
  obtain ⟨v, T, S, g⟩ := exists_sys hm ab ac ad bc bd cd
  obtain ⟨⟨e1, e2, e3, e4⟩, a', ha', h⟩ := local_lemma hc S g
  have f : ∀ w, 2 ≤ G.dist w v → v ≠ w ∧ ¬ G.Adj v w := by
    intro w hw
    constructor
    · rintro rfl; simp at hw
    · intro h; rw [d1 h.symm] at hw; omega
  constructor
  · refine ⟨v, ?_, ?_⟩
    · simp [(f a e1).1, (f b e2).1, (f c e3).1, (f d e4).1]
    · rw [dg_four ab.ne ac.ne ad.ne bc.ne bd.ne cd.ne]
      simp [(f a e1).2, (f b e2).2, (f c e3).2, (f d e4).2]
  · refine ⟨a', by simp only [mem_insert, mem_singleton]; exact ha', fun x hx h3 => ?_⟩
    simp only [mem_insert, mem_singleton, not_or] at hx
    refine h x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 ?_
    rw [dg_four ab.ne ac.ne ad.ne bc.ne bd.ne cd.ne] at h3
    unfold Three
    by_cases p : G.Adj x a <;> by_cases q : G.Adj x b <;> by_cases r : G.Adj x c <;>
      by_cases s : G.Adj x d <;> simp [p, q, r, s] at h3 ⊢

theorem turan_edges (n : ℕ) : (SimpleGraph.turanGraph n 3).edgeSet.ncard = n ^ 2 / 3 := by
  rw [← SimpleGraph.turanNumber_three, SimpleGraph.turanNumber, ← SimpleGraph.coe_edgeFinset,
    Set.ncard_coe_finset]

/-- The mobile general position number of `T(n,3)` is two for `n ≥ 4`. -/
theorem mob_turanGraph {n : ℕ} (hn : 4 ≤ n) : mob (SimpleGraph.turanGraph n 3) = 2 := by
  have h2 : 2 ≤ mob (SimpleGraph.turanGraph n 3) := by
    refine (two_le_mob (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩) ?_).1
    simp [SimpleGraph.turanGraph_adj]
  refine le_antisymm ?_ h2
  by_contra hlt
  have hne : {k | ∃ S : Finset (Fin n), S.card = k ∧
      IsMobile (SimpleGraph.turanGraph n 3) S}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have : mob (SimpleGraph.turanGraph n 3) = 0 := by rw [mob, h]; simp
    omega
  obtain ⟨S, hS, hg, l, hl, hv⟩ := Nat.sSup_mem hne bdd
  change S.card = mob _ at hS
  -- no induced path on three vertices
  have np : ∀ T : Finset (Fin n), IsGenPos (SimpleGraph.turanGraph n 3) T →
      ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ z → (x : ℕ) % 3 ≠ y % 3 → (y : ℕ) % 3 ≠ z % 3 →
      (x : ℕ) % 3 ≠ z % 3 := by
    intro T hT x hx y hy z hz hxz h1 h2 h3
    exact not_genPos_path hx hy hz hxz h1 h2 (fun h => (SimpleGraph.turanGraph_adj.1 h) h3) hT
  cases l with
  | nil =>
    have hall : ∀ v, v ∈ S := by
      intro v
      obtain ⟨S', h1, h2⟩ := hv v
      simp only [List.mem_singleton] at h1
      exact h1 ▸ h2
    have := np S hg ⟨0, by omega⟩ (hall _) ⟨1, by omega⟩ (hall _) ⟨3, by omega⟩ (hall _)
      (by simp) (by simp) (by simp)
    simp at this
  | cons S' l =>
    rw [List.isChain_cons_cons] at hl
    obtain ⟨⟨-, hg', u, hu, u', hu', hadj, rfl⟩, -⟩ := hl
    have hcard : 1 < (S.erase u).card := by rw [card_erase_of_mem hu]; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hcard
    have hxu := (mem_erase.1 hx).1
    have hyu := (mem_erase.1 hy).1
    have hxS := (mem_erase.1 hx).2
    have hyS := (mem_erase.1 hy).2
    have hxu' : x ≠ u' := fun h => hu' (h ▸ hxS)
    have hyu' : y ≠ u' := fun h => hu' (h ▸ hyS)
    have hx' := mem_insert_of_mem (b := u') hx
    have hy' := mem_insert_of_mem (b := u') hy
    have hu'' := mem_insert_self u' (S.erase u)
    rw [SimpleGraph.turanGraph_adj] at hadj
    have a1 := np S hg x hxS u hu y hyS hxy
    have a2 := np S hg u hu x hxS y hyS hyu.symm
    have a3 := np S hg u hu y hyS x hxS hxu.symm
    have b1 := np _ hg' x hx' u' hu'' y hy' hxy
    have b2 := np _ hg' u' hu'' x hx' y hy' hyu'.symm
    have b3 := np _ hg' u' hu'' y hy' x hx' hxu'.symm
    exact residues (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
      (Nat.mod_lt _ (by omega)) hadj a1 a2 a3 b1 b2 b3

/-- For `n = 3` the graph `T(3,3) = K₃` has mobile general position number three, so the printed
range `n ≥ 3` has to be read as `n ≥ 4`. -/
theorem mob_turanGraph_three : mob (SimpleGraph.turanGraph 3 3) = 3 := by
  have hg : IsGenPos (SimpleGraph.turanGraph 3 3) univ := by
    have : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [this]
    have h1 : (SimpleGraph.turanGraph 3 3).Adj 0 1 := by simp [SimpleGraph.turanGraph_adj]
    have h2 : (SimpleGraph.turanGraph 3 3).Adj 0 2 := by simp [SimpleGraph.turanGraph_adj]
    have h3 : (SimpleGraph.turanGraph 3 3).Adj 1 2 := by simp [SimpleGraph.turanGraph_adj]
    apply genPos_triple <;> rw [d1 h1, d1 h2, d1 h3] <;> omega
  have hm : IsMobile (SimpleGraph.turanGraph 3 3) univ :=
    ⟨hg, [], .singleton _, fun v => ⟨univ, by simp, mem_univ v⟩⟩
  apply le_antisymm
  · refine csSup_le ⟨_, univ, rfl, hm⟩ ?_
    rintro k ⟨S, rfl, -⟩
    simpa using card_le_univ S
  · simpa using le_mob hm

/-- Conjecture 3.4 holds for all `n ≥ 4`. -/
theorem solution : Statement := by
  classical
  intro n hn
  refine ⟨mob_turanGraph hn, fun G hm => ?_⟩
  have hG : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  by_cases hf : G.CliqueFree (3 + 1)
  · have h1 := hf.card_edgeFinset_le
    rw [Fintype.card_fin, SimpleGraph.turanNumber_three] at h1
    rw [turan_edges, hG]
    refine ⟨h1, fun h => ?_⟩
    have hmax : G.IsTuranMaximal 3 := by
      refine ⟨hf, fun {H} _ hH => ?_⟩
      have h2 := hH.card_edgeFinset_le
      rw [Fintype.card_fin, SimpleGraph.turanNumber_three] at h2
      rw [h]; convert h2
    have := (SimpleGraph.isTuranMaximal_iff_nonempty_iso_turanGraph (by omega)).1 hmax
    rwa [Fintype.card_fin] at this
  · -- a `K₄` forces strictly fewer edges
    simp only [SimpleGraph.CliqueFree, not_forall, not_not] at hf
    obtain ⟨W, hW⟩ := hf
    obtain ⟨a, b, c, d, ab, -⟩ := k4_vertices hW
    have hc : G.Connected := by
      by_contra hcon
      have := (two_le_mob ab).2 hcon
      omega
    have hQ : Q G := fun W hW => (clique_facts hc hm hW).2
    obtain ⟨v, hv, hv0⟩ := (clique_facts hc hm hW).1
    have hb := boundD hQ hW hv hv0 n univ (by simp) (subset_univ _) (mem_univ _)
    have he : pr G univ univ = 2 * G.edgeFinset.card := by
      rw [← G.sum_degrees_eq_twice_card_edges, pr]
      refine sum_congr rfl fun x _ => ?_
      rw [dg, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    rw [he] at hb
    rw [turan_edges, hG]
    exact ⟨by omega, fun h => by omega⟩

end Final
