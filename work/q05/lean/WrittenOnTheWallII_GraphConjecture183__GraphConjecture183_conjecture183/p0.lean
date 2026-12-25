import FormalConjectures.WrittenOnTheWallII.GraphConjecture183

namespace Swarm

open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `f` is constant along the edges of `G` inside `M`. -/
def LC (G : SimpleGraph α) (M : Finset α) (f : α → ℕ) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, G.Adj x y → f x = f y

/-- `M` induces a connected (or empty) subgraph. -/
def Cn (G : SimpleGraph α) (M : Finset α) : Prop :=
  ∀ f, LC G M f → ∀ x ∈ M, ∀ y ∈ M, f x = f y

lemma cn_extend {G : SimpleGraph α} {D E : Finset α} (hD : Cn G D) (hDE : D ⊆ E)
    (h : ∀ x ∈ E, x ∉ D → ∃ y ∈ D, G.Adj x y) : Cn G E := by
  intro f hf
  have key : ∀ x ∈ E, ∃ y ∈ D, f x = f y := by
    intro x hx
    by_cases hxD : x ∈ D
    · exact ⟨x, hxD, rfl⟩
    · obtain ⟨y, hy, ha⟩ := h x hx hxD
      exact ⟨y, hy, hf x hx y (hDE hy) ha⟩
  intro x hx y hy
  obtain ⟨x', hx', e1⟩ := key x hx
  obtain ⟨y', hy', e2⟩ := key y hy
  rw [e1, e2]
  exact hD f (fun a ha b hb hab => hf a (hDE ha) b (hDE hb) hab) x' hx' y' hy'

/-- A connected dominating set yields a spanning tree with many leaves. -/
lemma Ls_ge [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj] {D : Finset α}
    (hne : D.Nonempty) (hD : Cn G D) (hdom : ∀ x, x ∉ D → ∃ y ∈ D, G.Adj x y) :
    (Fintype.card α : ℝ) - D.card ≤ Ls G := by
  classical
  have hp : ∀ x, ∃ y, x ∉ D → y ∈ D ∧ G.Adj x y := by
    intro x
    by_cases h : x ∈ D
    · exact ⟨x, fun h' => (h' h).elim⟩
    · obtain ⟨y, hy⟩ := hdom x h
      exact ⟨y, fun _ => hy⟩
  choose p hp using hp
  let H : SimpleGraph α :=
    { Adj := fun u v => G.Adj u v ∧
        ((u ∈ D ∧ v ∈ D) ∨ (u ∉ D ∧ v = p u) ∨ (v ∉ D ∧ u = p v))
      symm := by
        constructor
        rintro u v ⟨h, h'⟩
        exact ⟨h.symm, by tauto⟩
      loopless := ⟨fun u h => h.1.ne rfl⟩ }
  have hHG : H ≤ G := fun _ _ h => h.1
  have hin : ∀ x ∈ D, ∀ y ∈ D, H.Reachable x y := by
    intro x hx y hy
    have := hD (fun v => if H.Reachable x v then 1 else 0) (by
      intro u hu v hv huv
      have ha : H.Adj u v := ⟨huv, Or.inl ⟨hu, hv⟩⟩
      have e : H.Reachable x u ↔ H.Reachable x v :=
        ⟨fun h => h.trans ha.reachable, fun h => h.trans ha.symm.reachable⟩
      simp only [e]) x hx y hy
    by_contra hc
    simp [hc] at this
  have hto : ∀ x, ∃ y ∈ D, H.Reachable x y := by
    intro x
    by_cases hx : x ∈ D
    · exact ⟨x, hx, Reachable.refl x⟩
    · have ha : H.Adj x (p x) := ⟨(hp x hx).2, Or.inr (Or.inl ⟨hx, rfl⟩)⟩
      exact ⟨p x, (hp x hx).1, ha.reachable⟩
  have hHc : H.Connected := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨x', hx', h1⟩ := hto x
    obtain ⟨y', hy', h2⟩ := hto y
    exact h1.trans ((hin x' hx' y' hy').trans h2.symm)
  obtain ⟨T, hTH, hT⟩ := hHc.exists_isTree_le
  have hTG := hTH.trans hHG
  let T' : Subgraph G := SimpleGraph.toSubgraph T hTG
  have hiso : T'.coe ≃g T :=
    { toEquiv := Equiv.Set.univ α
      map_rel_iff' := by intro a b; rfl }
  have hT' : T'.IsSpanning ∧ T'.coe.IsTree := by
    refine ⟨fun v => Set.mem_univ v, ?_⟩
    exact hiso.isTree_iff.mpr hT
  have hleaf : ∀ x, x ∉ D → T'.degree x = 1 := by
    intro x hx
    rw [Subgraph.degree_eq_one_iff_existsUnique_adj]
    obtain ⟨y, hy⟩ : ∃ y, T.Adj x y := by
      have := hT.connected.preconnected.degree_pos_of_nontrivial x
      obtain ⟨y, hy⟩ := card_pos.mp this
      exact ⟨y, (mem_neighborFinset _ _ _).mp hy⟩
    have huniq : ∀ v, T.Adj x v → v = p x := by
      intro v hv
      obtain ⟨-, h | h | h⟩ := hTH hv
      · exact (hx h.1).elim
      · exact h.2
      · exact (hx (h.2 ▸ (hp v h.1).1)).elim
    exact ⟨y, hy, fun v hv => (huniq v hv).trans (huniq y hy).symm⟩
  have hbd : BddAbove (Set.image (fun T : Subgraph G =>
      ((T.verts.toFinset.filter (fun v => T.degree v = 1)).card : ℝ))
      { T : Subgraph G | T.IsSpanning ∧ IsTree T.coe }) := by
    refine ⟨Fintype.card α, ?_⟩
    rintro _ ⟨T, -, rfl⟩
    exact Nat.cast_le.mpr (card_le_univ _)
  have hle : ((T'.verts.toFinset.filter (fun v => T'.degree v = 1)).card : ℝ) ≤ Ls G := by
    unfold Ls
    refine le_trans (le_of_eq ?_) (le_csSup hbd ⟨T', hT', rfl⟩)
    rfl
  have hsub : Dᶜ ⊆ T'.verts.toFinset.filter (fun v => T'.degree v = 1) := by
    intro x hx
    refine mem_filter.mpr ⟨?_, hleaf x (mem_compl.mp hx)⟩
    rw [Set.mem_toFinset]
    exact Set.mem_univ x
  have h1 := card_le_card hsub
  have h2 := card_compl_add_card D
  have h3 : (Fintype.card α : ℝ) = (Dᶜ.card : ℝ) + D.card := by exact_mod_cast h2.symm
  have h4 : (Dᶜ.card : ℝ) ≤ ((T'.verts.toFinset.filter (fun v => T'.degree v = 1)).card : ℝ) := by
    exact_mod_cast h1
  linarith
