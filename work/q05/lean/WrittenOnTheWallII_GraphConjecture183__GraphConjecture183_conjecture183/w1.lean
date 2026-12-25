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

/-- `B` induces a bipartite subgraph. -/
def Bip (G : SimpleGraph α) (B : Finset α) : Prop :=
  ∃ c : α → Bool, ∀ u ∈ B, ∀ v ∈ B, G.Adj u v → c u ≠ c v

/-- `z` is outside the closed neighbourhood of `X`. -/
def Out (G : SimpleGraph α) (X : Finset α) (z : α) : Prop :=
  z ∉ X ∧ ∀ x ∈ X, ¬ G.Adj z x

lemma b_ge (G : SimpleGraph α) {B : Finset α} (hB : Bip G B) : (B.card : ℝ) ≤ b G := by
  classical
  obtain ⟨c, hc⟩ := hB
  have : B.card ≤ largestInducedBipartiteSubgraphSize G := by
    apply le_csSup
    · exact ⟨Fintype.card α, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
    · refine ⟨B, (induce_isBipartite_iff_exists_coloring G _).mpr
        ⟨fun v => if c v then 0 else 1, ?_⟩, rfl⟩
      intro u hu v hv huv
      have := hc u hu v hv huv
      cases h1 : c u <;> cases h2 : c v <;> simp_all
  unfold b
  exact_mod_cast this

/-- Greedy growth of a connected dominating set together with a bipartite set. -/
lemma greedy {G : SimpleGraph α} (hG : Cn G univ) (k : ℕ) : ∀ (m : ℕ) (X W : Finset α),
    Fintype.card α - X.card ≤ m → X.Nonempty → Cn G X →
    (∀ w ∈ W, w ∈ X ∨ ∃ x ∈ X, G.Adj w x) → Bip G W → X.card + k ≤ W.card →
    (∃ l : α → α, (∀ z z', Out G X z → Out G X z' → G.Adj z z' → l z = l z') ∧
      ∀ z, Out G X z → ∀ r ∈ W, G.Adj z r → l z = r) →
    ∃ D B : Finset α, D.Nonempty ∧ Cn G D ∧ (∀ x, x ∉ D → ∃ y ∈ D, G.Adj x y) ∧ Bip G B ∧
      D.card + k ≤ B.card := by
  classical
  intro m
  induction m with
  | zero =>
    intro X W hm h1 h2 h3 h4 h5 _
    refine ⟨X, W, h1, h2, ?_, h4, h5⟩
    intro x hx
    have : X = univ := (card_eq_iff_eq_univ X).mp (le_antisymm (card_le_univ X) (by omega))
    exact (hx (this ▸ mem_univ x)).elim
  | succ m ih =>
    intro X W hm h1 h2 h3 h4 h5 ⟨l, l1, l2⟩
    by_cases hno : ∀ z, ¬ Out G X z
    · refine ⟨X, W, h1, h2, ?_, h4, h5⟩
      intro x hx
      by_contra hc
      push Not at hc
      exact hno x ⟨hx, hc⟩
    have step : ∀ t y, Out G X t → G.Adj t y → y ∉ X → (∃ x ∈ X, G.Adj y x) →
        (∃ l' : α → α,
          (∀ z z', Out G (insert y X) z → Out G (insert y X) z' → G.Adj z z' → l' z = l' z') ∧
          ∀ z, Out G (insert y X) z → ∀ r ∈ insert t W, G.Adj z r → l' z = r) →
        ∃ D B : Finset α, D.Nonempty ∧ Cn G D ∧ (∀ x, x ∉ D → ∃ y ∈ D, G.Adj x y) ∧ Bip G B ∧
          D.card + k ≤ B.card := by
      intro t y ht hty hyX hyx hl
      have htW : t ∉ W := by
        intro h
        rcases h3 t h with h | ⟨x, hx, ha⟩
        · exact ht.1 h
        · exact ht.2 x hx ha
      have hlt : X.card < Fintype.card α := by
        have := card_lt_card (ssubset_insert hyX)
        exact this.trans_le (card_le_univ _)
      refine ih (insert y X) (insert t W) ?_ (insert_nonempty _ _) ?_ ?_ ?_ ?_ hl
      · rw [card_insert_of_notMem hyX]; omega
      · refine cn_extend h2 (subset_insert _ _) ?_
        intro x hx hx'
        rcases mem_insert.mp hx with rfl | h
        · exact hyx
        · exact (hx' h).elim
      · intro w hw
        rcases mem_insert.mp hw with rfl | h
        · exact Or.inr ⟨y, mem_insert_self _ _, hty⟩
        · rcases h3 w h with h | ⟨x, hx, ha⟩
          · exact Or.inl (mem_insert_of_mem h)
          · exact Or.inr ⟨x, mem_insert_of_mem hx, ha⟩
      · obtain ⟨c, hc⟩ := h4
        refine ⟨Function.update c t (!c (l t)), ?_⟩
        intro u hu v hv huv
        rcases mem_insert.mp hu with hu' | hu' <;> rcases mem_insert.mp hv with hv' | hv'
        · exact (huv.ne (hu'.trans hv'.symm)).elim
        · subst hu'
          have hne : v ≠ u := huv.ne'
          rw [Function.update_self, Function.update_of_ne hne, l2 u ht v hv' huv]
          cases c v <;> simp
        · subst hv'
          have hne : u ≠ v := huv.ne
          rw [Function.update_self, Function.update_of_ne hne, l2 v ht u hu' huv.symm]
          cases c u <;> simp
        · have a1 : u ≠ t := fun e => htW (e ▸ hu')
          have a2 : v ≠ t := fun e => htW (e ▸ hv')
          rw [Function.update_of_ne a1, Function.update_of_ne a2]
          exact hc u hu' v hv' huv
      · rw [card_insert_of_notMem hyX, card_insert_of_notMem htW]; omega
    have sub : ∀ y z, Out G (insert y X) z → Out G X z ∧ ¬ G.Adj z y := by
      intro y z hz
      exact ⟨⟨fun h => hz.1 (mem_insert_of_mem h), fun x hx => hz.2 x (mem_insert_of_mem hx)⟩,
        hz.2 y (mem_insert_self _ _)⟩
    by_cases hW : ∃ t, Out G X t ∧ ∃ r ∈ W, G.Adj t r
    · obtain ⟨t, ht, y, hy, hty⟩ := hW
      have hyX : y ∉ X := fun h => ht.2 y h hty
      have hlt : l t = y := l2 t ht y hy hty
      refine step t y ht hty hyX ((h3 y hy).resolve_left hyX)
        ⟨fun z => if l z = y then t else l z, ?_, ?_⟩
      · intro z z' hz hz' ha
        simp only [l1 z z' (sub y z hz).1 (sub y z' hz').1 ha]
      · intro z hz r hr ha
        obtain ⟨o1, o2⟩ := sub y z hz
        rcases mem_insert.mp hr with rfl | hr
        · have : l z = y := (l1 z r o1 ht ha).trans hlt
          simp [this]
        · have e := l2 z o1 r hr ha
          have : l z ≠ y := by
            rw [e]; rintro rfl; exact o2 ha
          simp only [this, if_false]
          exact e
    · push Not at hW hno
      obtain ⟨z0, hz0⟩ := hno
      obtain ⟨x0, hx0⟩ := h1
      obtain ⟨t, y, ht, hy, hty⟩ : ∃ t y, Out G X t ∧ ¬ Out G X y ∧ G.Adj t y := by
        by_contra hc
        push Not at hc
        have := hG (fun v => if Out G X v then 1 else 0) (by
          intro u _ v _ huv
          by_cases a : Out G X u <;> by_cases a' : Out G X v
          · simp [a, a']
          · exact (hc u v a a' huv).elim
          · exact (hc v u a' a huv.symm).elim
          · simp [a, a']) z0 (mem_univ _) x0 (mem_univ _)
        have hx : ¬ Out G X x0 := fun h => h.1 hx0
        simp [hz0, hx] at this
      have hyX : y ∉ X := fun h => ht.2 y h hty
      have hyx : ∃ x ∈ X, G.Adj y x := by
        by_contra hc
        push Not at hc
        exact hy ⟨hyX, hc⟩
      refine step t y ht hty hyX hyx ⟨fun _ => t, fun _ _ _ _ _ => rfl, ?_⟩
      intro z hz r hr ha
      rcases mem_insert.mp hr with rfl | hr
      · rfl
      · exact (hW z (sub y z hz).1 r hr ha).elim

/-- Every bipartite set has at most one vertex more than any connected dominating set. -/
def Tight (G : SimpleGraph α) : Prop :=
  ∀ D B : Finset α, D.Nonempty → Cn G D → (∀ x, x ∉ D → ∃ y ∈ D, G.Adj x y) → Bip G B →
    B.card ≤ D.card + 1

lemma key {G : SimpleGraph α} (hG : Cn G univ) (hT : Tight G) {X W : Finset α}
    (h1 : X.Nonempty) (h2 : Cn G X) (h3 : ∀ w ∈ W, w ∈ X ∨ ∃ x ∈ X, G.Adj w x)
    (h4 : Bip G W) (h5 : X.card + 2 ≤ W.card) (r0 : α) :
    ∃ z, Out G X z ∧ ∃ r ∈ W, G.Adj z r ∧ r ≠ r0 := by
  by_contra hc
  push Not at hc
  obtain ⟨D, B, d1, d2, d3, d4, d5⟩ := greedy hG 2 _ X W le_rfl h1 h2 h3 h4 h5
    ⟨fun _ => r0, fun _ _ _ _ _ => rfl, fun z hz r hr ha => (hc z hz r hr ha).symm⟩
  have := hT D B d1 d2 d3 d4
  omega

lemma claw_aux {G : SimpleGraph α} (hG : Cn G univ) (hT : Tight G) : ∀ (m : ℕ) (X R : Finset α),
    Fintype.card α - (X ∪ R).card ≤ m → X.Nonempty → Cn G X →
    (∀ r ∈ R, r ∉ X ∧ ∃ x ∈ X, G.Adj r x) → 3 ≤ R.card → Bip G (X ∪ R) → False := by
  classical
  intro m
  induction m with
  | zero =>
    intro X R hm h1 h2 h3 h4 h5
    have hd : Disjoint X R := by
      rw [Finset.disjoint_right]; exact fun r hr => (h3 r hr).1
    have hu : X ∪ R = univ :=
      (card_eq_iff_eq_univ _).mp (le_antisymm (card_le_univ _) (by omega))
    obtain ⟨z, hz, -⟩ := key hG hT (W := X ∪ R) h1 h2 (by
      intro w hw
      rcases mem_union.mp hw with h | h
      · exact Or.inl h
      · exact Or.inr (h3 w h).2) h5 (by rw [card_union_of_disjoint hd]; omega) h1.choose
    have := hu ▸ mem_univ z
    rcases mem_union.mp this with h | h
    · exact hz.1 h
    · obtain ⟨x, hx, ha⟩ := (h3 z h).2
      exact hz.2 x hx ha
  | succ m ih =>
    intro X R hm h1 h2 h3 h4 h5
    obtain ⟨c, hc⟩ := h5
    obtain ⟨r1, hr1, r2, hr2, hne, hcc⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (s := R) (t := (univ : Finset Bool)) (by simp; omega) (f := c) (fun _ _ => mem_univ _)
    set X' := (X ∪ R).filter (fun x => x ≠ r1 ∧ x ≠ r2) with hX'
    have mem' : ∀ x, x ∈ X' ↔ (x ∈ X ∨ x ∈ R) ∧ x ≠ r1 ∧ x ≠ r2 := by
      intro x; rw [hX', mem_filter, mem_union]
    have hXX : X ⊆ X' := fun x hx => (mem' x).mpr ⟨Or.inl hx,
      fun e => (h3 r1 hr1).1 (e ▸ hx), fun e => (h3 r2 hr2).1 (e ▸ hx)⟩
    have hcard : (X ∪ R).card = X'.card + 2 := by
      have : X' = ((X ∪ R).erase r1).erase r2 := by
        ext x; rw [mem', mem_erase, mem_erase, mem_union]; tauto
      rw [this, card_erase_of_mem (mem_erase.mpr ⟨hne.symm, mem_union_right _ hr2⟩),
        card_erase_of_mem (mem_union_right _ hr1)]
      have : R.card ≤ (X ∪ R).card := card_le_card subset_union_right
      omega
    obtain ⟨z, hz, r, hr, hzr, -⟩ : ∃ z, Out G X' z ∧ ∃ r ∈ X ∪ R, G.Adj z r ∧ True := by
      obtain ⟨z, hz, r, hr, hzr, -⟩ := key hG hT (X := X') (W := X ∪ R) (h1.mono hXX)
        (cn_extend h2 hXX (by
          intro x hx hx'
          exact (h3 x ((((mem' x).mp hx).1).resolve_left hx')).2)) (by
          intro w hw
          rcases mem_union.mp hw with h | h
          · exact Or.inl (hXX h)
          · obtain ⟨x, hx, ha⟩ := (h3 w h).2
            exact Or.inr ⟨x, hXX hx, ha⟩) ⟨c, hc⟩ (by omega) h1.choose
      exact ⟨z, hz, r, hr, hzr, trivial⟩
    have hzW : z ∉ X ∪ R := by
      intro h
      rcases mem_union.mp h with h | h
      · exact hz.1 (hXX h)
      · obtain ⟨x, hx, ha⟩ := (h3 z h).2
        exact hz.2 x (hXX hx) ha
    have hnb : ∀ s ∈ X ∪ R, G.Adj z s → c s = c r1 := by
      intro s hs ha
      by_contra hcs
      refine hz.2 s ((mem' s).mpr ⟨mem_union.mp hs, ?_, ?_⟩) ha
      · rintro rfl; exact hcs rfl
      · rintro rfl; exact hcs hcc.symm
    have hrR : r ∈ R := by
      rcases mem_union.mp hr with h | h
      · exact (hz.2 r (hXX h) hzr).elim
      · exact h
    have hzX : z ∉ X := fun h => hzW (mem_union_left _ h)
    have hzR : z ∉ R := fun h => hzW (mem_union_right _ h)
    have hun : insert r X ∪ insert z (R.erase r) = insert z (X ∪ R) := by
      ext x
      simp only [mem_union, mem_insert, mem_erase]
      by_cases hx : x = r
      · subst hx; tauto
      · tauto
    refine ih (insert r X) (insert z (R.erase r)) ?_ (insert_nonempty _ _) ?_ ?_ ?_ ?_
    · rw [hun, card_insert_of_notMem hzW]; omega
    · refine cn_extend h2 (subset_insert _ _) ?_
      intro x hx hx'
      rcases mem_insert.mp hx with rfl | h
      · exact (h3 _ hrR).2
      · exact (hx' h).elim
    · intro s hs
      rcases mem_insert.mp hs with rfl | hs
      · exact ⟨by rw [mem_insert, not_or]; exact ⟨hzr.ne, hzX⟩, r, mem_insert_self _ _, hzr⟩
      · obtain ⟨e1, e2⟩ := mem_erase.mp hs
        obtain ⟨a1, x, hx, a2⟩ := h3 s e2
        exact ⟨by rw [mem_insert, not_or]; exact ⟨e1, a1⟩, x, mem_insert_of_mem hx, a2⟩
    · rw [card_insert_of_notMem (fun h => hzR (mem_of_mem_erase h)), card_erase_of_mem hrR]
      omega
    · rw [hun]
      refine ⟨Function.update c z (!c r1), ?_⟩
      intro u hu v hv huv
      rcases mem_insert.mp hu with hu' | hu' <;> rcases mem_insert.mp hv with hv' | hv'
      · exact (huv.ne (hu'.trans hv'.symm)).elim
      · subst hu'
        rw [Function.update_self, Function.update_of_ne huv.ne', hnb v hv' huv]
        cases c r1 <;> simp
      · subst hv'
        rw [Function.update_self, Function.update_of_ne huv.ne, hnb u hu' huv.symm]
        cases c r1 <;> simp
      · have a1 : u ≠ z := fun e => hzW (e ▸ hu')
        have a2 : v ≠ z := fun e => hzW (e ▸ hv')
        rw [Function.update_of_ne a1, Function.update_of_ne a2]
        exact hc u hu' v hv' huv

/-- Tight graphs have no induced claw. -/
lemma claw {G : SimpleGraph α} (hG : Cn G univ) (hT : Tight G) {x p q r : α}
    (h1 : G.Adj x p) (h2 : G.Adj x q) (h3 : G.Adj x r) (n1 : p ≠ q) (n2 : p ≠ r) (n3 : q ≠ r) :
    G.Adj p q ∨ G.Adj p r ∨ G.Adj q r := by
  by_contra hc
  push Not at hc
  obtain ⟨c1, c2, c3⟩ := hc
  refine claw_aux hG hT _ {x} {p, q, r} le_rfl (singleton_nonempty _) ?_ ?_ ?_ ?_
  · intro f _ a ha b hb
    rw [mem_singleton] at ha hb
    rw [ha, hb]
  · intro s hs
    simp only [mem_insert, mem_singleton] at hs ⊢
    rcases hs with rfl | rfl | rfl
    · exact ⟨h1.ne', x, rfl, h1.symm⟩
    · exact ⟨h2.ne', x, rfl, h2.symm⟩
    · exact ⟨h3.ne', x, rfl, h3.symm⟩
  · rw [card_eq_three.mpr ⟨p, q, r, n1, n2, n3, rfl⟩]
  · refine ⟨fun v => decide (v = x), ?_⟩
    intro u hu v hv huv
    simp only [mem_union, mem_insert, mem_singleton] at hu hv
    have c1' := fun h => c1 (G.symm h)
    have c2' := fun h => c2 (G.symm h)
    have c3' := fun h => c3 (G.symm h)
    by_cases e1 : u = x <;> by_cases e2 : v = x
    · exact (huv.ne (e1.trans e2.symm)).elim
    · simp [e1, e2]
    · simp [e1, e2]
    · exfalso
      rcases hu with hu | rfl | rfl | rfl <;> rcases hv with hv | rfl | rfl | rfl <;>
        first
        | exact e1 hu
        | exact e2 hv
        | exact huv.ne rfl
        | exact c1 huv
        | exact c2 huv
        | exact c3 huv
        | exact c1' huv
        | exact c2' huv
        | exact c3' huv
end Swarm
