import Mathlib
namespace Swarm
open SimpleGraph

/-- `S` is a family of pairwise disjoint branch sets, each a vertex or the two ends of an edge,
with an edge between any two of them. -/
def IsModel2 {W : Type*} [DecidableEq W] (G : SimpleGraph W) (B : Finset (Finset W)) : Prop :=
  (∀ b ∈ B, (∃ p, b = {p}) ∨ ∃ p q, G.Adj p q ∧ b = {p, q}) ∧
  (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → Disjoint b b' ∧ ∃ p ∈ b, ∃ q ∈ b', G.Adj p q)

/-- auxiliary graph: complement of `G` plus `d` universal vertices -/
def auxG {W : Type*} (G : SimpleGraph W) (d : ℕ) : SimpleGraph (W ⊕ Fin d) where
  Adj x y := x ≠ y ∧ ∀ p q, x = Sum.inl p → y = Sum.inl q → ¬ G.Adj p q
  symm := ⟨fun x y h => ⟨h.1.symm, fun p q hp hq hpq => h.2 q p hq hp hpq.symm⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

theorem colorable_of_pm {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) (d h : ℕ)
    (hd : Fintype.card W + d = 2 * h) (M : (auxG G d).Subgraph) (hM : M.IsPerfectMatching) :
    G.Colorable h := by
  classical
  have hs : ∀ v, v ∈ M.verts := fun v => hM.2 v
  let f : W ⊕ Fin d → M.edgeSet := fun v => hM.1.toEdge ⟨v, hs v⟩
  have hf : ∀ u v, f u = f v → u = v ∨ M.Adj u v := by
    intro u v huv
    have h1 := hM.1.mem_coe_toEdge (hs u)
    have h2 := hM.1.mem_coe_toEdge (hs v)
    by_cases huv' : u = v
    · exact Or.inl huv'
    right
    have h3 : v ∈ ((hM.1.toEdge ⟨u, hs u⟩ : M.edgeSet) : Sym2 (W ⊕ Fin d)) := by
      have : hM.1.toEdge ⟨u, hs u⟩ = hM.1.toEdge ⟨v, hs v⟩ := huv
      rw [this]; exact h2
    have h4 := (Sym2.mem_and_mem_iff huv').1 ⟨h1, h3⟩
    have h5 := (hM.1.toEdge ⟨u, hs u⟩).2
    rw [h4] at h5
    exact h5
  have hfib : ∀ e : M.edgeSet, 2 ≤ (Finset.univ.filter (fun v => f v = e)).card := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : M.Adj x y := he
      have hx : f x = ⟨s(x, y), he⟩ := hM.1.toEdge_eq_of_adj hxy
      have hy : f y = ⟨s(x, y), he⟩ := by
        have h0 : f y = ⟨s(y, x), hxy.symm⟩ := hM.1.toEdge_eq_of_adj hxy.symm
        rw [h0]; exact Subtype.ext Sym2.eq_swap
      rw [← Finset.card_pair hxy.ne]
      apply Finset.card_le_card
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [hx, hy]
  have hcard : Fintype.card M.edgeSet ≤ h := by
    have := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => by simp)
    have h2 : Fintype.card M.edgeSet * 2 ≤ ∑ e : M.edgeSet, (Finset.univ.filter (fun v => f v = e)).card := by
      rw [← smul_eq_mul, Fintype.card, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun e _ => hfib e)
    rw [← this] at h2
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at h2
    omega
  let C : G.Coloring M.edgeSet := Coloring.mk (fun p => f (Sum.inl p)) (by
    intro p q hpq he
    rcases hf _ _ he with h1 | h1
    · exact hpq.ne (Sum.inl_injective h1)
    · exact (M.adj_sub h1).2 p q rfl rfl hpq)
  exact C.colorable.mono hcard

theorem exists_model_colorable {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    (H : ∀ X : Finset W, ∃ B, IsModel2 G B ∧ (∀ b ∈ B, b ⊆ X) ∧ X.card ≤ 2 * B.card) :
    ∃ B, IsModel2 G B ∧ G.Colorable B.card := by
  classical
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset (Finset W))).filter (fun B => IsModel2 G B)) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by constructor <;> intro b hb <;> simp at hb⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB hmax
  refine ⟨B, hB, ?_⟩
  obtain ⟨B1, hB1, -, hc1⟩ := H Finset.univ
  have h1 := hmax B1 hB1
  rw [Finset.card_univ] at hc1
  obtain ⟨d, hd⟩ : ∃ d, Fintype.card W + d = 2 * B.card := ⟨2 * B.card - Fintype.card W, by omega⟩
  suffices hpm : ∃ M : (auxG G d).Subgraph, M.IsPerfectMatching by
    obtain ⟨M, hM⟩ := hpm
    exact colorable_of_pm G d _ hd M hM
  rw [SimpleGraph.tutte]
  intro u hu
  unfold IsTutteViolator at hu
  set K := ((⊤ : (auxG G d).Subgraph).deleteVerts u).coe with hK
  have hKadj : ∀ x y : ((⊤ : (auxG G d).Subgraph).deleteVerts u).verts,
      (auxG G d).Adj x.1 y.1 → K.Adj x y := by
    intro x y hxy
    have hx := x.2; have hy := y.2
    simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ, true_and] at hx hy
    simp [hK, hx, hy, hxy]
  have hmem : ∀ x : W ⊕ Fin d, x ∉ u → x ∈ ((⊤ : (auxG G d).Subgraph).deleteVerts u).verts := by
    intro x hx; simp [hx]
  have hnot : ∀ x : ((⊤ : (auxG G d).Subgraph).deleteVerts u).verts, x.1 ∉ u := by
    intro x; have := x.2; simpa using this
  by_cases hD : ∃ j : Fin d, (Sum.inr j : W ⊕ Fin d) ∉ u
  · obtain ⟨j, hj⟩ := hD
    have hcon : ∀ x, K.connectedComponentMk x = K.connectedComponentMk ⟨Sum.inr j, hmem _ hj⟩ := by
      intro x
      rw [ConnectedComponent.eq]
      by_cases hx : x.1 = Sum.inr j
      · have : x = ⟨Sum.inr j, hmem _ hj⟩ := Subtype.ext hx
        rw [this]
      · apply Adj.reachable
        apply hKadj
        exact ⟨hx, fun p q _ h => by simp at h⟩
    have hsub : K.oddComponents ⊆ {K.connectedComponentMk ⟨Sum.inr j, hmem _ hj⟩} := by
      intro k _
      induction k using ConnectedComponent.ind with
      | _ v => exact hcon v
    have hle := Set.ncard_le_ncard hsub (Set.finite_singleton _)
    rw [Set.ncard_singleton] at hle
    have hu0 : u.ncard = 0 := by omega
    have hodd : K.oddComponents.ncard = 1 := by omega
    have h2 : Odd K.oddComponents.ncard := by rw [hodd]; exact odd_one
    rw [SimpleGraph.odd_ncard_oddComponents] at h2
    have hue : u = ∅ := (Set.ncard_eq_zero (Set.toFinite u)).1 hu0
    subst hue
    have h3 : Nat.card ((⊤ : (auxG G d).Subgraph).deleteVerts ∅).verts = 2 * B.card := by
      rw [Subgraph.deleteVerts_empty, Subgraph.verts_top, Nat.card_congr (Equiv.Set.univ _), Nat.card_eq_fintype_card,
        Fintype.card_sum, Fintype.card_fin, hd]
    rw [h3] at h2
    exact (Nat.not_odd_iff_even.2 (even_two_mul _)) h2
  · push Not at hD
    have : Fintype K.ConnectedComponent := Fintype.ofFinite _
    -- vertices of `W` in a component
    let X : K.ConnectedComponent → Finset W := fun k =>
      Finset.univ.filter (fun p => ∃ hp : (Sum.inl p : W ⊕ Fin d) ∉ u,
        K.connectedComponentMk ⟨Sum.inl p, hmem _ hp⟩ = k)
    have hXdisj : ∀ k k', k ≠ k' → ∀ p ∈ X k, ∀ q ∈ X k', G.Adj p q := by
      intro k k' hkk p hp q hq
      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      obtain ⟨hp, rfl⟩ := hp
      obtain ⟨hq, rfl⟩ := hq
      by_contra hpq
      apply hkk
      rw [ConnectedComponent.eq]
      by_cases he : p = q
      · subst he; rfl
      · apply Adj.reachable
        apply hKadj
        refine ⟨fun h => he (Sum.inl_injective h), ?_⟩
        intro p' q' h1 h2
        rw [← Sum.inl_injective h1, ← Sum.inl_injective h2]; exact hpq
    have hXcard : ∀ k, (X k).card = k.supp.ncard := by
      intro k
      rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (Sum.inl_injective (β := Fin d)),
        ← Set.ncard_image_of_injective _ (Subtype.val_injective)]
      congr 1
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hp' := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
        obtain ⟨hp1, hp2⟩ := hp'
        exact ⟨⟨Sum.inl p, hmem _ hp1⟩, hp2, rfl⟩
      · rintro ⟨⟨x, hx⟩, hxk, rfl⟩
        have hxu := hnot ⟨x, hx⟩
        rcases x with p | j
        · exact ⟨p, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxu, hxk⟩), rfl⟩
        · exact absurd (hD j) hxu
    choose Bk hBk hBkX hBkc using fun k => H (X k)
    let BB : Finset (Finset W) := Finset.univ.biUnion Bk
    have hne : ∀ k, ∀ b ∈ Bk k, b.Nonempty := by
      intro k b hb
      rcases (hBk k).1 b hb with ⟨p, rfl⟩ | ⟨p, q, -, rfl⟩ <;> simp
    have hcross : ∀ k k', k ≠ k' → ∀ b ∈ Bk k, ∀ b' ∈ Bk k', Disjoint b b' ∧ ∃ p ∈ b, ∃ q ∈ b', G.Adj p q := by
      intro k k' hkk b hb b' hb'
      constructor
      · rw [Finset.disjoint_left]
        intro p hp hp'
        exact G.loopless.irrefl p (hXdisj k k' hkk p (hBkX k b hb hp) p (hBkX k' b' hb' hp'))
      · obtain ⟨p, hp⟩ := hne k b hb
        obtain ⟨q, hq⟩ := hne k' b' hb'
        exact ⟨p, hp, q, hq, hXdisj k k' hkk p (hBkX k b hb hp) q (hBkX k' b' hb' hq)⟩
    have hBB : IsModel2 G BB := by
      constructor
      · intro b hb
        obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hb
        exact (hBk k).1 b hk
      · intro b hb b' hb' hbb
        obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hb
        obtain ⟨k', -, hk'⟩ := Finset.mem_biUnion.1 hb'
        by_cases hkk : k = k'
        · subst hkk; exact (hBk k).2 b hk b' hk' hbb
        · exact hcross k k' hkk b hk b' hk'
    have hBBc : BB.card = ∑ k, (Bk k).card := by
      apply Finset.card_biUnion
      intro k _ k' _ hkk
      refine Finset.disjoint_left.2 ?_
      intro b hb hb'
      have := (hcross k k' hkk b hb b hb').1
      rw [disjoint_self] at this
      exact (hne k b hb).ne_empty this
    have hle := hmax BB hBB
    have hsumX : Fintype.card W + d = ∑ k, (X k).card + u.ncard := by
      have h1 : ∑ k, (X k).card = (Finset.univ.filter (fun p => (Sum.inl p : W ⊕ Fin d) ∉ u)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext p; simp [X]
        · intro k _ k' _ hkk
          refine Finset.disjoint_left.2 ?_
          intro p hp hp'
          exact G.loopless.irrefl p (hXdisj k k' hkk p hp p hp')
      have h2 : (Finset.univ.filter (fun p => (Sum.inl p : W ⊕ Fin d) ∉ u)).card = uᶜ.ncard := by
        rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (Sum.inl_injective (β := Fin d))]
        congr 1
        ext x
        rcases x with p | j
        · simp
        · simp [hD j]
      have h3 := Set.ncard_add_ncard_compl u
      rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin] at h3
      omega
    have hsum2 : ∑ k, (X k).card + K.oddComponents.ncard ≤ ∑ k, 2 * (Bk k).card := by
      have : K.oddComponents.ncard = ∑ k : K.ConnectedComponent, if Odd k.supp.ncard then 1 else 0 := by
        rw [Finset.sum_boole, ← Set.ncard_coe_finset]
        simp [oddComponents]
      rw [this, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro k _
      have := hBkc k
      split_ifs with ho
      · rw [← hXcard k] at ho
        obtain ⟨m, hm⟩ := ho
        omega
      · omega
    rw [← Finset.mul_sum, ← hBBc] at hsum2
    omega

end Swarm
