import Mathlib

namespace Swarm

open SimpleGraph

/-- A subgraph `S` is a star `K_{1,s}`: it is isomorphic to the complete bipartite graph with one
vertex (the centre) on one side and `s` vertices (the leaves) on the other. (`s = 0`, a single
vertex, is allowed; this only makes existence statements easier to satisfy.) -/
def IsStar {V : Type} {G : SimpleGraph V} (S : G.Subgraph) : Prop :=
  ∃ s : ℕ, Nonempty (S.coe ≃g completeBipartiteGraph (Fin 1) (Fin s))

/-- `H` is the (vertex-)disjoint union of a star and a matching. The matching may be empty. -/
def IsStarPlusMatching {V : Type} {G : SimpleGraph V} (H : G.Subgraph) : Prop :=
  ∃ S M : G.Subgraph, IsStar S ∧ M.IsMatching ∧ Disjoint S.verts M.verts ∧ H = S ⊔ M

/-- `H 1, ..., H m` is an ascending subgraph decomposition of `G`: every edge of `G` lies in
exactly one of the subgraphs `H 1, ..., H m`, the subgraph `H i` has exactly `i` edges, and `H i`
is isomorphic to a subgraph of `H (i + 1)`. (Values of `H` outside `1, ..., m` are irrelevant.) -/
def IsAscendingDecomposition {V : Type} (G : SimpleGraph V) (m : ℕ) (H : ℕ → G.Subgraph) : Prop :=
  (∀ e ∈ G.edgeSet, ∃! i, i ∈ Finset.Icc 1 m ∧ e ∈ (H i).edgeSet) ∧
  (∀ i ∈ Finset.Icc 1 m, (H i).edgeSet.ncard = i) ∧
  (∀ i, 1 ≤ i → i + 1 ≤ m → (H i).coe.IsContained (H (i + 1)).coe)

/-- Katsamaktsis, Letzter, Pokrovskiy, Sudakov, "Ascending Subgraph Decomposition",
arXiv:2308.11613, Problem 26 (affirmative form): every sufficiently large (finite, simple) graph
`G` with `(m+1 choose 2)` edges has an ascending subgraph decomposition `H_1, ..., H_m` where each
`H_i` is a disjoint union of a star and a matching. -/
def Statement : Prop :=
  ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    G.edgeSet.ncard = (m + 1).choose 2 →
    ∃ H : ℕ → G.Subgraph, IsAscendingDecomposition G m H ∧
      ∀ i ∈ Finset.Icc 1 m, IsStarPlusMatching (H i)

/-- If every edge meets the image of `y` and every `y j` has at most one neighbour in `H`,
then `H` has at most `a` edges. -/
lemma ncard_le {V : Type} {G : SimpleGraph V} (H : G.Subgraph) {a : ℕ} (y : Fin a → V)
    (h1 : ∀ u v, H.Adj u v → ∃ j, u = y j ∨ v = y j)
    (h2 : ∀ j u v, H.Adj (y j) u → H.Adj (y j) v → u = v) :
    H.edgeSet.ncard ≤ a := by
  classical
  let g : Fin a → Sym2 V := fun j =>
    if h : ∃ x, H.Adj (y j) x then s(y j, h.choose) else s(y j, y j)
  have key : ∀ j x, H.Adj (y j) x → g j = s(y j, x) := by
    intro j x hx
    have h : ∃ x, H.Adj (y j) x := ⟨x, hx⟩
    simp only [g, dite_eq_left h]
    rw [h2 j _ _ h.choose_spec hx]
  have hsub : H.edgeSet ⊆ Set.range g := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      intro he
      have he' : H.Adj u v := he
      obtain ⟨j, rfl | rfl⟩ := h1 u v he'
      · exact ⟨j, key j v he'⟩
      · exact ⟨j, (key j u he'.symm).trans Sym2.eq_swap⟩
  calc H.edgeSet.ncard ≤ (Set.range g).ncard := Set.ncard_le_ncard hsub (Set.finite_range g)
    _ ≤ a := by
      rw [← Set.image_univ]
      refine (Set.ncard_image_le Set.finite_univ).trans ?_
      simp [Set.ncard_univ]

/-- In a star plus a disjoint matching there is a vertex `c` such that every other vertex has at
most one neighbour. -/
lemma exists_centre {V : Type} {G : SimpleGraph V} {H : G.Subgraph} (h : IsStarPlusMatching H) :
    ∃ c, ∀ w, w ≠ c → ∀ u v, H.Adj w u → H.Adj w v → u = v := by
  obtain ⟨S, M, ⟨s, ⟨φ⟩⟩, hM, hd, rfl⟩ := h
  refine ⟨(φ.symm (Sum.inl 0)).1, ?_⟩
  have hS : ∀ w u, w ≠ (φ.symm (Sum.inl 0)).1 → S.Adj w u → u = (φ.symm (Sum.inl 0)).1 := by
    intro w u hw hu
    have hadj : S.coe.Adj ⟨w, hu.fst_mem⟩ ⟨u, hu.snd_mem⟩ := hu
    have h' := φ.map_rel_iff.2 hadj
    rcases hx : φ ⟨w, hu.fst_mem⟩ with i | i
    · exfalso
      apply hw
      have : φ.symm (Sum.inl 0) = ⟨w, hu.fst_mem⟩ := by
        rw [Subsingleton.elim (0 : Fin 1) i, ← hx]; exact φ.symm_apply_apply _
      rw [this]
    · rcases hz : φ ⟨u, hu.snd_mem⟩ with k | k
      · have : φ.symm (Sum.inl 0) = ⟨u, hu.snd_mem⟩ := by
          rw [Subsingleton.elim (0 : Fin 1) k, ← hz]; exact φ.symm_apply_apply _
        rw [this]
      · rw [hx, hz] at h'
        simp at h'
  have hdis : ∀ w, w ∈ S.verts → w ∈ M.verts → False := fun w h1 h2 =>
    Set.disjoint_left.1 hd h1 h2
  intro w hw u v hu hv
  rw [Subgraph.sup_adj] at hu hv
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · rw [hS w u hw hu, hS w v hw hv]
  · exact (hdis w hu.fst_mem hv.fst_mem).elim
  · exact (hdis w hv.fst_mem hu.fst_mem).elim
  · exact (hM hu.fst_mem).unique hu hv

/-- A star plus a disjoint matching in a bipartite graph with sides of size `a` has at most `a`
edges. -/
lemma bipartite_bound {a : ℕ} {G : SimpleGraph (Fin a ⊕ Fin a)}
    (hG : G ≤ completeBipartiteGraph (Fin a) (Fin a)) {H : G.Subgraph}
    (h : IsStarPlusMatching H) : H.edgeSet.ncard ≤ a := by
  obtain ⟨c, hc⟩ := exists_centre h
  have hb : ∀ u v, H.Adj u v → (completeBipartiteGraph (Fin a) (Fin a)).Adj u v :=
    fun u v huv => hG huv.adj_sub
  rcases c with c | c
  · refine ncard_le H Sum.inr ?_ (fun j u v => hc _ (by simp) u v)
    intro u v huv
    have := hb u v huv
    rcases u with u | u <;> rcases v with v | v <;> simp_all
  · refine ncard_le H Sum.inl ?_ (fun j u v => hc _ (by simp) u v)
    intro u v huv
    have := hb u v huv
    rcases u with u | u <;> rcases v with v | v <;> simp_all

/-- For every `m ≥ 5` some bipartite graph with sides of size `m - 1` has exactly
`(m+1 choose 2)` edges. -/
lemma exists_graph {m : ℕ} (hm : 5 ≤ m) :
    ∃ G : SimpleGraph (Fin (m - 1) ⊕ Fin (m - 1)),
      G ≤ completeBipartiteGraph (Fin (m - 1)) (Fin (m - 1)) ∧
      G.edgeSet.ncard = (m + 1).choose 2 := by
  classical
  let f : Fin (m - 1) × Fin (m - 1) → Sym2 (Fin (m - 1) ⊕ Fin (m - 1)) :=
    fun p => s(Sum.inl p.1, Sum.inr p.2)
  have hf : Function.Injective f := by
    rintro ⟨i, j⟩ ⟨k, l⟩ h
    simpa [f] using h
  have hcard : (m + 1).choose 2 ≤ (Finset.univ : Finset (Fin (m - 1) × Fin (m - 1))).card := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h1 : 5 + k - 1 = k + 4 := by omega
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, h1]
    rw [Nat.choose_two_right]
    apply Nat.div_le_of_le_mul
    have h2 : 5 + k + 1 - 1 = 5 + k := by omega
    rw [h2]
    nlinarith
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq hcard
  have hE : (SimpleGraph.fromEdgeSet (f '' (T : Set _))).edgeSet = f '' (T : Set _) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_sdiff, and_iff_left_iff_imp]
    rintro ⟨p, -, rfl⟩
    simp [f]
  refine ⟨SimpleGraph.fromEdgeSet (f '' (T : Set _)), ?_, ?_⟩
  · intro u v huv
    rw [SimpleGraph.fromEdgeSet_adj] at huv
    obtain ⟨⟨p, -, hp⟩, -⟩ := huv
    rcases Sym2.eq_iff.1 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rw [hE, Set.ncard_image_of_injective _ hf, Set.ncard_coe_finset, hT]

/-- Stronger form: for *every* `m ≥ 5` there is a graph with `(m+1 choose 2)` edges in which no
subgraph with exactly `m` edges is a star plus a disjoint matching. -/
theorem no_large_piece {m : ℕ} (hm : 5 ≤ m) :
    ∃ G : SimpleGraph (Fin (m - 1) ⊕ Fin (m - 1)), G.edgeSet.ncard = (m + 1).choose 2 ∧
      ∀ H : G.Subgraph, IsStarPlusMatching H → H.edgeSet.ncard ≠ m := by
  obtain ⟨G, hG, hc⟩ := exists_graph hm
  refine ⟨G, hc, fun H hH h => ?_⟩
  have := bipartite_bound hG hH
  omega

/-- The answer to Problem 26 is negative. -/
theorem solution : ¬ Statement := by
  rintro ⟨m₀, h⟩
  obtain ⟨G, hc, hno⟩ := no_large_piece (m := max m₀ 5) (le_max_right _ _)
  obtain ⟨H, ⟨-, hcard, -⟩, hst⟩ := h (max m₀ 5) (le_max_left _ _) _ G hc
  have hm : max m₀ 5 ∈ Finset.Icc 1 (max m₀ 5) :=
    Finset.mem_Icc.2 ⟨le_trans (by norm_num) (le_max_right _ _), le_rfl⟩
  exact hno _ (hst _ hm) (hcard _ hm)

end Swarm
