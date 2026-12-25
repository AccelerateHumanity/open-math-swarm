import Mathlib

/-!
A counterexample to Conjecture 1.11 of J. Cooper, D. N. Desai, A. Sahay,
"Principal eigenvectors and principal ratios in hypergraph Turán problems", arXiv:2401.10344.
The counterexample has r = 4, k = 1: two disjoint 4-graphs on five vertices with three edges each,
joined by one edge having three vertices in the first and one vertex in the second.
-/

namespace Swarm

/-- An `r`-graph (`r`-uniform hypergraph) with vertex set `V`: a finite set of edges,
each of which is an `r`-element subset of `V`. -/
structure RGraph (r : ℕ) (V : Type) where
  /-- the edge set -/
  edges : Finset (Finset V)
  /-- every edge has exactly `r` vertices -/
  uniform : ∀ e ∈ edges, e.card = r

/-- The `r`-graph `H` is connected: any two vertices are joined by a walk in which consecutive
vertices lie in a common edge (and there is at least one vertex). -/
def IsConnected {r : ℕ} {W : Type} (H : RGraph r W) : Prop :=
  (SimpleGraph.fromRel (fun u v : W => ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e)).Connected

/-- `e` is a `k`-bridge of `H` (Definition 1.5): there is a partition `V(H) = A ⊔ B`
(here `B` is the complement of `A`) such that `e` is the unique edge of `H` with
`|e ∩ A| ≥ k` and `e ∩ B ≠ ∅`. -/
def IsKBridge {r : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (k : ℕ) (H : RGraph r W) (e : Finset W) : Prop :=
  ∃ A : Finset W, (e ∈ H.edges ∧ k ≤ (e ∩ A).card ∧ (e ∩ Aᶜ).Nonempty) ∧
    ∀ e' ∈ H.edges, k ≤ (e' ∩ A).card → (e' ∩ Aᶜ).Nonempty → e' = e

/-- `H` is `k`-bridgeless: it has no `k`-bridge (Definition 1.5). -/
def IsKBridgeless {r : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (k : ℕ) (H : RGraph r W) : Prop :=
  ∀ e, ¬ IsKBridge k H e

/-- `G` is `k`-tight (Definition 1.4, Nikiforov): `G` has an edge, and for every proper subset
`U` of the vertex set that contains an edge of `G` there is an edge `e` of `G` with
`k ≤ |e ∩ U| ≤ r - 1`. -/
def IsKTight {r : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (k : ℕ) (G : RGraph r V) : Prop :=
  G.edges.Nonempty ∧
    ∀ U : Finset V, U ≠ Finset.univ → (∃ e ∈ G.edges, e ⊆ U) →
      ∃ e ∈ G.edges, k ≤ (e ∩ U).card ∧ (e ∩ U).card ≤ r - 1

/-- `G` contains a copy of `H` as a (not necessarily induced) subgraph: there is an injection of
the vertices of `H` into those of `G` that maps every edge of `H` to an edge of `G`. -/
def ContainsCopy {r : ℕ} {W V : Type} [DecidableEq V] (H : RGraph r W) (G : RGraph r V) : Prop :=
  ∃ φ : W ↪ V, ∀ e ∈ H.edges, e.map φ ∈ G.edges

/-- `G` is an edge-maximal member of `F(H)`: it is `H`-free, and every `H`-free `r`-graph on the
same vertex set that contains `G` is contained in `G`. -/
def IsEdgeMaximalFree {r : ℕ} {W V : Type} [DecidableEq V]
    (H : RGraph r W) (G : RGraph r V) : Prop :=
  ¬ ContainsCopy H G ∧
    ∀ G' : RGraph r V, ¬ ContainsCopy H G' → G.edges ⊆ G'.edges → G'.edges ⊆ G.edges

/-- `F(H)` is a `k`-tight family (Definition 1.6): every edge-maximal `G` in `F(H)` is `k`-tight.
As `k`-tightness only makes sense for graphs with an edge, `G` ranges over the graphs with at
least `r` vertices (on fewer vertices the only `r`-graph is the edgeless one). -/
def IsKTightFamily {r : ℕ} {W : Type} (k : ℕ) (H : RGraph r W) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : RGraph r V),
    r ≤ Fintype.card V → IsEdgeMaximalFree H G → IsKTight k G

/-- Conjecture 1.11 of Cooper, Desai and Sahay (arXiv:2401.10344): for every connected `r`-graph
`H` and every `1 ≤ k ≤ r - 1`, the `r`-graph `H` is `k`-bridgeless if and only if `F(H)`, the
family of `H`-free `r`-graphs, is a `k`-tight family. -/
def Statement : Prop :=
  ∀ (r k : ℕ), 1 ≤ k → k ≤ r - 1 →
    ∀ (W : Type) [Fintype W] [DecidableEq W] (H : RGraph r W), IsConnected H →
      (IsKBridgeless k H ↔ IsKTightFamily k H)

/-- The edges of the counterexample. -/
def E0 : Finset (Finset (Fin 10)) :=
  {{0,1,3,4}, {0,2,3,4}, {1,2,3,4}, {0,1,2,5}, {5,6,8,9}, {5,7,8,9}, {6,7,8,9}}

/-- The counterexample: a connected 4-graph on ten vertices with seven edges. -/
def H0 : RGraph 4 (Fin 10) := ⟨E0, by decide +kernel⟩

lemma H0_connected : IsConnected H0 := by
  have adj : ∀ u v : Fin 10, u ≠ v → (∃ e ∈ E0, u ∈ e ∧ v ∈ e) →
      (SimpleGraph.fromRel (fun u v : Fin 10 => ∃ e ∈ H0.edges, u ∈ e ∧ v ∈ e)).Reachable u v := by
    intro u v h1 h2
    exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨h1, Or.inl h2⟩)
  have key : ∀ v : Fin 10,
      (SimpleGraph.fromRel (fun u v : Fin 10 => ∃ e ∈ H0.edges, u ∈ e ∧ v ∈ e)).Reachable 0 v := by
    have h5 := adj 0 5 (by decide) (by decide +kernel)
    have h8 := h5.trans (adj 5 8 (by decide) (by decide +kernel))
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact adj 0 1 (by decide) (by decide +kernel)
    · exact adj 0 2 (by decide) (by decide +kernel)
    · exact adj 0 3 (by decide) (by decide +kernel)
    · exact adj 0 4 (by decide) (by decide +kernel)
    · exact h5
    · exact h8.trans (adj 8 6 (by decide) (by decide +kernel))
    · exact h8.trans (adj 8 7 (by decide) (by decide +kernel))
    · exact h8
    · exact h8.trans (adj 8 9 (by decide) (by decide +kernel))
  have : Nonempty (Fin 10) := ⟨0⟩
  exact SimpleGraph.Connected.mk (fun u v => (key u).symm.trans (key v))

lemma H0_bridge : IsKBridge 1 H0 {0,1,2,5} := by
  refine ⟨{0,1,2,3,4}, ?_, ?_⟩
  · decide +kernel
  · decide +kernel

/-- The finite check behind `key`, with the indicator of `A` given by ten Booleans. -/
lemma keyBool : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Bool,
    let s : Fin 7 → ℕ := ![a0.toNat + a1.toNat + a3.toNat + a4.toNat,
      a0.toNat + a2.toNat + a3.toNat + a4.toNat, a1.toNat + a2.toNat + a3.toNat + a4.toNat,
      a0.toNat + a1.toNat + a2.toNat + a5.toNat, a5.toNat + a6.toNat + a8.toNat + a9.toNat,
      a5.toNat + a7.toNat + a8.toNat + a9.toNat, a6.toNat + a7.toNat + a8.toNat + a9.toNat]
    ∀ i : Fin 7, (∀ j : Fin 7, j ≠ i → s j = 0 ∨ s j = 4) →
      s i ≠ 2 ∧ (s i = 3 → a0.toNat + a1.toNat + a2.toNat + a3.toNat + a4.toNat + a5.toNat
        + a6.toNat + a7.toNat + a8.toNat + a9.toNat ≤ 8) := by
  decide +kernel

/-- The seven edges of `H0`, enumerated. -/
def ed : Fin 7 → Finset (Fin 10) :=
  ![{0,1,3,4}, {0,2,3,4}, {1,2,3,4}, {0,1,2,5}, {5,6,8,9}, {5,7,8,9}, {6,7,8,9}]

lemma ed_mem : ∀ j, ed j ∈ E0 := by decide +kernel

lemma ed_inj : ∀ i j, j ≠ i → ed j ≠ ed i := by decide +kernel

lemma ed_surj : ∀ h ∈ E0, ∃ i, ed i = h := by decide +kernel

lemma card_inter_four (A : Finset (Fin 10)) (a b c d : Fin 10) (h : [a, b, c, d].Nodup) :
    (({a, b, c, d} : Finset (Fin 10)) ∩ A).card = (decide (a ∈ A)).toNat + (decide (b ∈ A)).toNat
      + (decide (c ∈ A)).toNat + (decide (d ∈ A)).toNat := by
  have hs : ∀ x, (decide (x ∈ A)).toNat = if x ∈ A then 1 else 0 := by
    intro x; by_cases hx : x ∈ A <;> simp [hx]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, h6, -⟩ := h
  rw [← Finset.filter_mem_eq_inter, Finset.card_filter, hs, hs, hs, hs,
    Finset.sum_insert (by simp [h1, h2, h3]), Finset.sum_insert (by simp [h4, h5]),
    Finset.sum_insert (by simp [h6]), Finset.sum_singleton]
  ring

/-- If at most one edge `h` of `H0` crosses the partition `(A, Aᶜ)`, then `h` does not meet `A`
in exactly two vertices, and if it meets `A` in three then `Aᶜ` has at least two vertices. -/
lemma key (A : Finset (Fin 10)) (h : Finset (Fin 10)) (hh : h ∈ E0)
    (H : ∀ h' ∈ E0, h' ≠ h → (h' ∩ A).card = 0 ∨ (h' ∩ A).card = 4) :
    (h ∩ A).card ≠ 2 ∧ ((h ∩ A).card = 3 → 2 ≤ Aᶜ.card) := by
  obtain ⟨i, rfl⟩ := ed_surj h hh
  have hA : A.card = (decide (0 ∈ A)).toNat + (decide (1 ∈ A)).toNat + (decide (2 ∈ A)).toNat
      + (decide (3 ∈ A)).toNat + (decide (4 ∈ A)).toNat + (decide (5 ∈ A)).toNat
      + (decide (6 ∈ A)).toNat + (decide (7 ∈ A)).toNat + (decide (8 ∈ A)).toNat
      + (decide (9 ∈ A)).toNat := by
    have hs : ∀ x, (decide (x ∈ A)).toNat = if x ∈ A then 1 else 0 := by
      intro x; by_cases hx : x ∈ A <;> simp [hx]
    have h1 : A.card = ∑ x : Fin 10, if x ∈ A then 1 else 0 := by simp
    rw [h1, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_eight]
    simp only [hs]
    rfl
  have hkb := keyBool (decide (0 ∈ A)) (decide (1 ∈ A)) (decide (2 ∈ A)) (decide (3 ∈ A))
    (decide (4 ∈ A)) (decide (5 ∈ A)) (decide (6 ∈ A)) (decide (7 ∈ A)) (decide (8 ∈ A))
    (decide (9 ∈ A))
  rw [← hA] at hkb
  extract_lets s at hkb
  have hs : ∀ j, s j = (ed j ∩ A).card := by
    intro j
    fin_cases j
    · exact (card_inter_four A 0 1 3 4 (by decide)).symm
    · exact (card_inter_four A 0 2 3 4 (by decide)).symm
    · exact (card_inter_four A 1 2 3 4 (by decide)).symm
    · exact (card_inter_four A 0 1 2 5 (by decide)).symm
    · exact (card_inter_four A 5 6 8 9 (by decide)).symm
    · exact (card_inter_four A 5 7 8 9 (by decide)).symm
    · exact (card_inter_four A 6 7 8 9 (by decide)).symm
  have h2 := hkb i (by
    intro j hj
    rw [hs]
    exact H _ (ed_mem j) (ed_inj i j hj))
  rw [hs] at h2
  refine ⟨h2.1, fun h3 => ?_⟩
  have h4 := h2.2 h3
  rw [Finset.card_compl, Fintype.card_fin]
  omega

/-- Adding to an edge-maximal graph a non-edge `f` creates a copy that uses `f`; if no edge of
`G` crosses `U`, this restricts how `f` meets `U`. -/
lemma cross {V : Type} [Fintype V] [DecidableEq V] (G : RGraph 4 V)
    (hG : IsEdgeMaximalFree H0 G) (U : Finset V)
    (hU : ∀ e ∈ G.edges, (e ∩ U).card = 0 ∨ (e ∩ U).card = 4)
    (f : Finset V) (hf : f.card = 4) (hfG : f ∉ G.edges) :
    (f ∩ U).card ≠ 2 ∧ ((f ∩ U).card = 3 → 2 ≤ Uᶜ.card) := by
  classical
  let G' : RGraph 4 V := ⟨insert f G.edges, by
    intro e he
    rcases Finset.mem_insert.1 he with rfl | he
    · exact hf
    · exact G.uniform e he⟩
  have hcopy : ContainsCopy H0 G' := by
    by_contra hno
    exact hfG (hG.2 G' hno (Finset.subset_insert _ _) (Finset.mem_insert_self _ _))
  obtain ⟨φ, hφ⟩ := hcopy
  have hex : ∃ h ∈ E0, h.map φ = f := by
    by_contra hno
    push Not at hno
    exact hG.1 ⟨φ, fun e he => (Finset.mem_insert.1 (hφ e he)).resolve_left (hno e he)⟩
  obtain ⟨h, hh, hhf⟩ := hex
  let A : Finset (Fin 10) := Finset.univ.filter (fun i => φ i ∈ U)
  have hcard : ∀ e : Finset (Fin 10), (e.map φ ∩ U).card = (e ∩ A).card := by
    intro e
    rw [← Finset.card_map φ (s := e ∩ A)]
    congr 1
    ext v
    simp only [Finset.mem_inter, Finset.mem_map, A, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hv⟩
      exact ⟨i, ⟨hi, hv⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hv⟩, rfl⟩
      exact ⟨⟨i, hi, rfl⟩, hv⟩
  have hk := key A h hh (by
    intro h' hh' hne
    rw [← hcard]
    refine hU _ ((Finset.mem_insert.1 (hφ h' hh')).resolve_left ?_)
    intro h1
    exact hne (Finset.map_injective φ (h1.trans hhf.symm)))
  rw [← hcard, hhf] at hk
  refine ⟨hk.1, fun h3 => (hk.2 h3).trans ?_⟩
  rw [← Finset.card_map φ (s := Aᶜ)]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hv
  simpa [A] using hi

/-- Every edge-maximal `H0`-free 4-graph on at least four vertices is 1-tight. -/
lemma H0_family : IsKTightFamily 1 H0 := by
  intro V _ _ G hV hG
  constructor
  · by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    obtain ⟨f, -, hf⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (n := 4)
      (by simpa using hV)
    -- the added edge would be the only edge, but `H0` has seven
    let G' : RGraph 4 V := ⟨{f}, by intro e he; rw [Finset.mem_singleton.1 he]; exact hf⟩
    have hcopy : ContainsCopy H0 G' := by
      by_contra hno
      have := hG.2 G' hno (by simp [hne]) (Finset.mem_singleton_self f)
      simp [hne] at this
    obtain ⟨φ, hφ⟩ := hcopy
    have h1 := Finset.mem_singleton.1 (hφ {0,1,3,4} (by decide +kernel))
    have h2 := Finset.mem_singleton.1 (hφ {0,2,3,4} (by decide +kernel))
    exact absurd (Finset.map_injective φ (h1.trans h2.symm)) (by decide)
  · rintro U hU ⟨e, he, heU⟩
    by_contra hno
    push Not at hno
    have hU' : ∀ e ∈ G.edges, (e ∩ U).card = 0 ∨ (e ∩ U).card = 4 := by
      intro e he
      have h1 := hno e he
      have h2 : (e ∩ U).card ≤ 4 := (Finset.card_le_card Finset.inter_subset_left).trans
        (G.uniform e he).le
      omega
    have hU4 : 4 ≤ U.card := (G.uniform e he).symm.le.trans (Finset.card_le_card heU)
    have hc1 : 1 ≤ Uᶜ.card := by
      rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, Finset.compl_eq_empty_iff]
      exact hU
    -- a set with `a` vertices in `U` and `b` outside
    have mk : ∀ a b : ℕ, a + b = 4 → a ≤ U.card → b ≤ Uᶜ.card →
        ∃ f : Finset V, f.card = 4 ∧ (f ∩ U).card = a := by
      intro a b hab ha hb
      obtain ⟨s, hs, hsa⟩ := Finset.exists_subset_card_eq ha
      obtain ⟨t, ht, htb⟩ := Finset.exists_subset_card_eq hb
      have hd : Disjoint t U := by
        rw [Finset.disjoint_left]
        intro x hx
        exact Finset.mem_compl.1 (ht hx)
      refine ⟨s ∪ t, ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint (hd.symm.mono_left hs), hsa, htb, hab]
      · rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hs,
          Finset.disjoint_iff_inter_eq_empty.1 hd, Finset.union_empty, hsa]
    by_cases hc : 2 ≤ Uᶜ.card
    · obtain ⟨f, hf, hfU⟩ := mk 2 2 rfl (by omega) hc
      refine (cross G hG U hU' f hf ?_).1 hfU
      intro hmem
      have := hU' f hmem
      omega
    · obtain ⟨f, hf, hfU⟩ := mk 3 1 rfl (by omega) hc1
      refine hc ((cross G hG U hU' f hf ?_).2 hfU)
      intro hmem
      have := hU' f hmem
      omega

/-- Conjecture 1.11 is false. -/
theorem solution : ¬ Statement := by
  intro h
  exact (h 4 1 le_rfl (by norm_num) (Fin 10) H0 H0_connected).2 H0_family _ H0_bridge

end Swarm
