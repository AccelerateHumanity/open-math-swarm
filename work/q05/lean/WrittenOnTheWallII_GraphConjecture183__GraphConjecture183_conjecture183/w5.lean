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
          simp only [this, ite_false]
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
    have c1' := fun (h : G.Adj q p) => c1 h.symm
    have c2' := fun (h : G.Adj r p) => c2 h.symm
    have c3' := fun (h : G.Adj r q) => c3 h.symm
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

/-- `c` runs around an induced cycle of length `l`. -/
structure Hole (G : SimpleGraph α) (c : ℤ → α) (l : ℤ) : Prop where
  per : ∀ i, c (i + l) = c i
  ne : ∀ i j, i < j → j < i + l → c i ≠ c j
  adj : ∀ i j, i < j → j < i + l → (G.Adj (c i) (c j) ↔ j = i + 1 ∨ j = i + l - 1)

/-- `p 0, ..., p (m - 1)` is an induced path. -/
def IP (G : SimpleGraph α) (p : ℤ → α) (m : ℤ) : Prop :=
  ∀ i j, 0 ≤ i → i < j → j < m → p i ≠ p j ∧ (G.Adj (p i) (p j) ↔ j = i + 1)

/-- No induced path with `m` vertices contains both `v` and `w`. -/
def NP (G : SimpleGraph α) (v w : α) (m : ℤ) : Prop :=
  ∀ p, IP G p m → (∃ i, 0 ≤ i ∧ i < m ∧ p i = v) → (∃ i, 0 ≤ i ∧ i < m ∧ p i = w) → False

lemma Hole.shift {G : SimpleGraph α} {c : ℤ → α} {l : ℤ} (h : Hole G c l) (k : ℤ) :
    Hole G (fun i => c (i + k)) l := by
  refine ⟨fun i => ?_, fun i j h1 h2 => h.ne _ _ (by omega) (by omega), fun i j h1 h2 => ?_⟩
  · have := h.per (i + k)
    rw [← this]; congr 1; ring
  · have := h.adj (i + k) (j + k) (by omega) (by omega)
    rw [this]; omega

lemma Hole.refl {G : SimpleGraph α} {c : ℤ → α} {l : ℤ} (h : Hole G c l) (k : ℤ) :
    Hole G (fun i => c (k - i)) l := by
  refine ⟨fun i => ?_, fun i j h1 h2 => (h.ne _ _ (by omega) (by omega)).symm, fun i j h1 h2 => ?_⟩
  · have := h.per (k - (i + l))
    rw [← this]; congr 1; ring
  · have := h.adj (k - j) (k - i) (by omega) (by omega)
    rw [G.adj_comm, this]; omega

lemma Hole.per_mul {G : SimpleGraph α} {c : ℤ → α} {l : ℤ} (h : Hole G c l) (i : ℤ) (n : ℕ) :
    c (i + l * n) = c i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := h.per (i + l * n)
    rw [← ih, ← this]; congr 1; push_cast; ring

lemma Hole.window {G : SimpleGraph α} {c : ℤ → α} {l : ℤ} (h : Hole G c l) (hl : 0 < l)
    (k i : ℤ) : ∃ j, k ≤ j ∧ j < k + l ∧ c j = c i := by
  have h1 := Int.emod_nonneg (i - k) hl.ne'
  have h2 := Int.emod_lt_of_pos (i - k) hl
  have h3 := Int.emod_add_mul_ediv (i - k) l
  refine ⟨k + (i - k) % l, by omega, by omega, ?_⟩
  rcases le_total 0 ((i - k) / l) with h0 | h0
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
    have := h.per_mul (k + (i - k) % l) n
    rw [← this]; congr 1; rw [hn] at h3; linarith
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -((i - k) / l))
    have := h.per_mul i n
    rw [← this]; congr 1
    have : (i - k) / l = -(n : ℤ) := by omega
    rw [this] at h3; linarith

lemma Hole.mk' {G : SimpleGraph α} {q : ℤ → α} {l : ℤ} (hl : 0 < l)
    (h : ∀ i j, 0 ≤ i → i < j → j < l → q i ≠ q j ∧ (G.Adj (q i) (q j) ↔ j = i + 1 ∨ j = i + l - 1)) :
    Hole G (fun i => q (i % l)) l := by
  have main : ∀ i j, i < j → j < i + l → (0 ≤ i % l ∧ i % l < l ∧ 0 ≤ j % l ∧ j % l < l) ∧
      (j % l - i % l = j - i ∨ j % l - i % l = j - i - l) := by
    intro i j h1 h2
    have a1 := Int.emod_nonneg i hl.ne'
    have a2 := Int.emod_lt_of_pos i hl
    have b1 := Int.emod_nonneg j hl.ne'
    have b2 := Int.emod_lt_of_pos j hl
    refine ⟨⟨a1, a2, b1, b2⟩, ?_⟩
    by_cases hc : i % l + (j - i) < l
    · left
      have : j % l = i % l + (j - i) := by
        have e : j = i % l + (j - i) + l * (i / l) := by
          have := Int.emod_add_mul_ediv i l; linarith
        have e2 : j % l = (i % l + (j - i) + l * (i / l)) % l := by rw [← e]
        rw [e2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) hc]
      omega
    · right
      have : j % l = i % l + (j - i) - l := by
        have e : j = i % l + (j - i) - l + l * (i / l + 1) := by
          have := Int.emod_add_mul_ediv i l; linarith
        have e2 : j % l = (i % l + (j - i) - l + l * (i / l + 1)) % l := by rw [← e]
        rw [e2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
  refine ⟨fun i => by simp, fun i j h1 h2 => ?_, fun i j h1 h2 => ?_⟩
  · obtain ⟨⟨a1, a2, b1, b2⟩, h3⟩ := main i j h1 h2
    rcases h3 with h3 | h3
    · exact (h _ _ a1 (by omega) b2).1
    · exact (h _ _ b1 (by omega) a2).1.symm
  · obtain ⟨⟨a1, a2, b1, b2⟩, h3⟩ := main i j h1 h2
    rcases h3 with h3 | h3
    · rw [(h _ _ a1 (by omega) b2).2]; omega
    · rw [G.adj_comm, (h _ _ b1 (by omega) a2).2]; omega

/-- `z` sees exactly the vertices `c i` with `P i`, for `i` in the window from `k` of length `l`. -/
def Sees (G : SimpleGraph α) (c : ℤ → α) (l : ℤ) (z : α) (k : ℤ) (P : ℤ → Prop) : Prop :=
  ∀ i, k ≤ i → i < k + l → z ≠ c i ∧ (G.Adj z (c i) ↔ P i)

/-- A vertex with exactly one neighbour on a hole gives a long path. -/
lemma pend {G : SimpleGraph α} {c : ℤ → α} {l : ℤ} {v w z : α} (h : Hole G c l) (hl : 5 ≤ l)
    (hnp : NP G v w l) (hv : ∃ i, c i = v) (hw : ∃ i, c i = w)
    (hvw : ∀ y, G.Adj y v → G.Adj y w → False) (hne : v ≠ w)
    {k m : ℤ} (hm : m = k - 1 ∨ m = k + 1)
    (hz : ∀ i, k - 1 ≤ i → i < k - 1 + l → z ≠ c i ∧ (i ≠ m → (G.Adj z (c i) ↔ i = k)))
    (h1 : c m ≠ v) (h2 : c m ≠ w) : False := by
  have hz' : ∀ i, k + 1 - l < i → i ≤ k + 1 → z ≠ c i ∧
      (i ≠ m → i ≠ m - l → (G.Adj z (c i) ↔ i = k)) := by
    intro i a b
    by_cases hi : k - 1 ≤ i
    · have := hz i hi (by omega)
      exact ⟨this.1, fun h _ => this.2 h⟩
    · have := hz (i + l) (by omega) (by omega)
      rw [h.per] at this
      refine ⟨this.1, fun _ h => ?_⟩
      rw [this.2 (by omega)]; omega
  rcases hm with rfl | rfl
  · refine hnp (fun i => if i = 0 then z else c (k - 1 + i)) ?_ ?_ ?_
    · intro i j a1 a2 a3
      by_cases hi : i = 0
      · subst hi
        have := hz (k - 1 + j) (by omega) (by omega)
        simp only [ite_true, if_neg (by omega : ¬ j = 0)]
        refine ⟨this.1, ?_⟩
        rw [this.2 (by omega)]; omega
      · simp only [if_neg hi, if_neg (by omega : ¬ j = 0)]
        refine ⟨h.ne _ _ (by omega) (by omega), ?_⟩
        rw [h.adj _ _ (by omega) (by omega)]; omega
    · obtain ⟨i, rfl⟩ := hv
      obtain ⟨j, b1, b2, b3⟩ := h.window (by omega) (k - 1) i
      have : j ≠ k - 1 := by rintro rfl; exact h1 b3
      refine ⟨j - (k - 1), by omega, by omega, ?_⟩
      rw [if_neg (by omega), ← b3]; congr 1; ring
    · obtain ⟨i, rfl⟩ := hw
      obtain ⟨j, b1, b2, b3⟩ := h.window (by omega) (k - 1) i
      have : j ≠ k - 1 := by rintro rfl; exact h2 b3
      refine ⟨j - (k - 1), by omega, by omega, ?_⟩
      rw [if_neg (by omega), ← b3]; congr 1; ring
  · refine hnp (fun i => if i = 0 then z else c (k + 1 - i)) ?_ ?_ ?_
    · intro i j a1 a2 a3
      by_cases hi : i = 0
      · subst hi
        have := hz' (k + 1 - j) (by omega) (by omega)
        simp only [ite_true, if_neg (by omega : ¬ j = 0)]
        refine ⟨this.1, ?_⟩
        rw [this.2 (by omega) (by omega)]; omega
      · simp only [if_neg hi, if_neg (by omega : ¬ j = 0)]
        refine ⟨(h.ne _ _ (by omega) (by omega)).symm, ?_⟩
        rw [G.adj_comm, h.adj _ _ (by omega) (by omega)]; omega
    · obtain ⟨i, rfl⟩ := hv
      obtain ⟨j, b1, b2, b3⟩ := h.window (by omega) (k + 2 - l) i
      have : j ≠ k + 1 := by rintro rfl; exact h1 b3
      refine ⟨k + 1 - j, by omega, by omega, ?_⟩
      rw [if_neg (by omega), ← b3]; congr 1; ring
    · obtain ⟨i, rfl⟩ := hw
      obtain ⟨j, b1, b2, b3⟩ := h.window (by omega) (k + 2 - l) i
      have : j ≠ k + 1 := by rintro rfl; exact h2 b3
      refine ⟨k + 1 - j, by omega, by omega, ?_⟩
      rw [if_neg (by omega), ← b3]; congr 1; ring

/-- A vertex cannot have exactly one neighbour on a hole that is as long as possible. -/
lemma no_one {G : SimpleGraph α} {c : ℤ → α} {l : ℤ} {v w z : α} (h : Hole G c l) (hl : 5 ≤ l)
    (hnp : NP G v w l) (hv : ∃ i, c i = v) (hw : ∃ i, c i = w)
    (hvw : ∀ y, G.Adj y v → G.Adj y w → False) (hne : v ≠ w)
    {k : ℤ} (hz : ∀ i, k - 1 ≤ i → i < k - 1 + l → z ≠ c i ∧ (G.Adj z (c i) ↔ i = k)) : False := by
  have a1 : G.Adj (c k) (c (k - 1)) :=
    ((h.adj (k - 1) k (by omega) (by omega)).mpr (by omega)).symm
  have a2 : G.Adj (c k) (c (k + 1)) := (h.adj k (k + 1) (by omega) (by omega)).mpr (by omega)
  have a3 := h.ne (k - 1) (k + 1) (by omega) (by omega)
  by_cases hc : c (k - 1) ≠ v ∧ c (k - 1) ≠ w
  · exact pend h hl hnp hv hw hvw hne (k := k) (Or.inl rfl)
      (fun i b1 b2 => ⟨(hz i b1 b2).1, fun _ => (hz i b1 b2).2⟩) hc.1 hc.2
  · refine pend h hl hnp hv hw hvw hne (k := k) (Or.inr rfl)
      (fun i b1 b2 => ⟨(hz i b1 b2).1, fun _ => (hz i b1 b2).2⟩) ?_ ?_
    · intro e
      by_cases e2 : c (k - 1) = w
      · exact hvw _ (e ▸ a2) (e2 ▸ a1)
      · have : c (k - 1) = v := by by_contra h'; exact hc ⟨h', e2⟩
        exact a3 (this.trans e.symm)
    · intro e
      by_cases e2 : c (k - 1) = v
      · exact hvw _ (e2 ▸ a1) (e ▸ a2)
      · have : c (k - 1) = w := by by_contra h'; exact hc ⟨e2, h'⟩
        exact a3 (this.trans e.symm)

/-- A vertex cannot have exactly two consecutive neighbours on such a hole. -/
lemma no_two {G : SimpleGraph α} {c : ℤ → α} {l : ℤ} {v w z : α} (h : Hole G c l) (hl : 5 ≤ l)
    (hnp : NP G v w l) (hv : ∃ i, c i = v) (hw : ∃ i, c i = w)
    (hvw : ∀ y, G.Adj y v → G.Adj y w → False) (hvw' : ¬ G.Adj v w) (hne : v ≠ w)
    {k : ℤ} (hz : Sees G c l z k (fun i => i = k ∨ i = k + 1)) : False := by
  have a1 : G.Adj (c k) (c (k + 1)) := (h.adj k (k + 1) (by omega) (by omega)).mpr (by omega)
  by_cases hc : c k ≠ v ∧ c k ≠ w
  · refine pend h hl hnp hv hw hvw hne (z := z) (k := k + 1) (m := k) (Or.inl (by ring)) ?_ hc.1 hc.2
    intro i b1 b2
    have := hz i (by omega) (by omega)
    refine ⟨this.1, fun hi => ?_⟩
    rw [this.2]; omega
  · refine pend h hl hnp hv hw hvw hne (z := z) (k := k) (m := k + 1) (Or.inr rfl) ?_ ?_ ?_
    · intro i b1 b2
      by_cases hi : i = k - 1
      · subst hi
        have := hz (k - 1 + l) (by omega) (by omega)
        rw [h.per] at this
        refine ⟨this.1, fun hi => ?_⟩
        rw [this.2]; omega
      · have := hz i (by omega) (by omega)
        refine ⟨this.1, fun hi => ?_⟩
        rw [this.2]; omega
    · intro e
      by_cases e2 : c k = w
      · exact hvw' (e ▸ e2 ▸ a1.symm)
      · have : c k = v := by by_contra h'; exact hc ⟨h', e2⟩
        exact a1.ne (this.trans e.symm)
    · intro e
      by_cases e2 : c k = v
      · exact hvw' (e2 ▸ e ▸ a1)
      · have : c k = w := by by_contra h'; exact hc ⟨e2, h'⟩
        exact a1.ne (this.trans e.symm)

/-- The vertices `c a, ..., c b`. -/
def Arc (c : ℤ → α) (a b : ℤ) : Finset α := (Finset.Icc a b).image c

lemma mem_Arc {c : ℤ → α} {a b : ℤ} {x : α} : x ∈ Arc c a b ↔ ∃ i, a ≤ i ∧ i ≤ b ∧ c i = x := by
  simp only [Arc, mem_image, Finset.mem_Icc, and_assoc]

lemma card_Arc {c : ℤ → α} {a b : ℤ} (h : ∀ i j, a ≤ i → i < j → j ≤ b → c i ≠ c j) :
    (Arc c a b).card = (b + 1 - a).toNat := by
  rw [Arc, card_image_of_injOn, Int.card_Icc]
  intro i hi j hj e
  simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
  rcases lt_trichotomy i j with h' | h' | h'
  · exact (h i j hi.1 h' hj.2 e).elim
  · exact h'
  · exact (h j i hj.1 h' hi.2 e.symm).elim

lemma cn_Arc {G : SimpleGraph α} {c : ℤ → α} {a b : ℤ}
    (h : ∀ i, a ≤ i → i < b → G.Adj (c i) (c (i + 1))) : Cn G (Arc c a b) := by
  intro f hf
  have key : ∀ n : ℕ, a + n ≤ b → f (c (a + n)) = f (c a) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      push_cast at hn ⊢
      rw [← ih (by omega), ← add_assoc]
      exact (hf _ (mem_Arc.mpr ⟨a + n, by omega, by omega, rfl⟩) _
        (mem_Arc.mpr ⟨a + n + 1, by omega, by omega, rfl⟩) (h _ (by omega) (by omega))).symm
  have key' : ∀ x ∈ Arc c a b, f x = f (c a) := by
    intro x hx
    obtain ⟨i, h1, h2, rfl⟩ := mem_Arc.mp hx
    have := key (i - a).toNat (by omega)
    rwa [show a + ((i - a).toNat : ℤ) = i by omega] at this
  intro x hx y hy
  rw [key' x hx, key' y hy]

lemma bip_Arc {G : SimpleGraph α} {c : ℤ → α} {a b : ℤ}
    (h : ∀ i j, a ≤ i → i < j → j ≤ b → c i ≠ c j ∧ (G.Adj (c i) (c j) → (j - i) % 2 = 1)) :
    Bip G (Arc c a b) := by
  classical
  have hinj : ∀ i j, a ≤ i → i ≤ b → a ≤ j → j ≤ b → c i = c j → i = j := by
    intro i j h1 h2 h3 h4 e
    rcases lt_trichotomy i j with h' | h' | h'
    · exact ((h i j h1 h' h4).1 e).elim
    · exact h'
    · exact ((h j i h3 h' h2).1 e.symm).elim
  have hcol : ∀ i, a ≤ i → i ≤ b →
      ((∃ j, a ≤ j ∧ j ≤ b ∧ c j = c i ∧ j % 2 = 0) ↔ i % 2 = 0) := by
    intro i h1 h2
    constructor
    · rintro ⟨j, h3, h4, e, h5⟩
      rwa [← hinj j i h3 h4 h1 h2 e]
    · exact fun h5 => ⟨i, h1, h2, rfl, h5⟩
  refine ⟨fun v => decide (∃ j, a ≤ j ∧ j ≤ b ∧ c j = v ∧ j % 2 = 0), ?_⟩
  intro u hu v hv huv
  obtain ⟨i, h1, h2, rfl⟩ := mem_Arc.mp hu
  obtain ⟨j, h3, h4, rfl⟩ := mem_Arc.mp hv
  simp only [hcol i h1 h2, hcol j h3 h4]
  rcases lt_trichotomy i j with h' | h' | h'
  · have := (h i j h1 h' h4).2 huv
    intro e
    have := decide_eq_decide.mp e
    omega
  · subst h'; exact (huv.ne rfl).elim
  · have := (h j i h3 h' h2).2 huv.symm
    intro e
    have := decide_eq_decide.mp e
    omega

/-- A hole through `v` and `w` such that no induced path through both has as many vertices. -/
structure Good (G : SimpleGraph α) (v w : α) (c : ℤ → α) (l : ℤ) : Prop where
  hole : Hole G c l
  seven : 7 ≤ l
  np : NP G v w l
  hv : ∃ i, c i = v
  hw : ∃ i, c i = w

lemma Good.shift {G : SimpleGraph α} {v w : α} {c : ℤ → α} {l : ℤ} (h : Good G v w c l) (k : ℤ) :
    Good G v w (fun i => c (i + k)) l := by
  refine ⟨h.hole.shift k, h.seven, h.np, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := h.hv
    exact ⟨i - k, by simp [hi]⟩
  · obtain ⟨i, hi⟩ := h.hw
    exact ⟨i - k, by simp [hi]⟩

lemma Good.refl {G : SimpleGraph α} {v w : α} {c : ℤ → α} {l : ℤ} (h : Good G v w c l) (k : ℤ) :
    Good G v w (fun i => c (k - i)) l := by
  refine ⟨h.hole.refl k, h.seven, h.np, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := h.hv
    exact ⟨k - i, by simp [hi]⟩
  · obtain ⟨i, hi⟩ := h.hw
    exact ⟨k - i, by simp [hi]⟩

/-- The standing assumptions on `G`, `v`, `w`. -/
structure Base (G : SimpleGraph α) (v w : α) : Prop where
  conn : Cn G univ
  tight : Tight G
  far : ∀ y, G.Adj y v → G.Adj y w → False
  nadj : ¬ G.Adj v w
  ne : v ≠ w

lemma step1 {G : SimpleGraph α} {v w : α} (B : Base G v w) {c : ℤ → α} {l : ℤ}
    (g : Good G v w c l) {u : α} {j : ℤ} (hj : 4 ≤ j) (hj' : j ≤ l - 2)
    (hu : Sees G c l u 0 (fun i => i = 1 ∨ i = 2 ∨ i = j ∨ i = j + 1)) :
    ∃ t, Sees G c l t 0 (fun i => i ≤ 3) := by
  have h := g.hole
  have hl := g.seven
  have huX : u ∉ Arc c 4 (l - 1) := by
    intro hh
    obtain ⟨i, h1, h2, h3⟩ := mem_Arc.mp hh
    exact (hu i (by omega) (by omega)).1 h3.symm
  have hX : ∀ i, 4 ≤ i → i ≤ l - 1 → c i ∈ insert u (Arc c 4 (l - 1)) := fun i h1 h2 =>
    mem_insert_of_mem (mem_Arc.mpr ⟨i, h1, h2, rfl⟩)
  obtain ⟨z, hz, r, hr, hzr, -⟩ := key B.conn B.tight (X := insert u (Arc c 4 (l - 1)))
    (W := Arc c 1 (l - 1)) (insert_nonempty _ _) (by
      have h1 : Cn G (Arc c 4 (l - 1)) :=
        cn_Arc fun i a b => (h.adj i (i + 1) (by omega) (by omega)).mpr (by omega)
      refine cn_extend h1 (subset_insert _ _) ?_
      intro x hx hx'
      rcases mem_insert.mp hx with rfl | hx
      · exact ⟨c j, mem_Arc.mpr ⟨j, by omega, by omega, rfl⟩,
          (hu j (by omega) (by omega)).2.mpr (by omega)⟩
      · exact (hx' hx).elim) (by
      intro x hx
      obtain ⟨i, h1, h2, rfl⟩ := mem_Arc.mp hx
      by_cases hi : 4 ≤ i
      · exact Or.inl (hX i hi h2)
      · right
        by_cases hi3 : i = 3
        · subst hi3
          exact ⟨c 4, hX 4 (by omega) (by omega), (h.adj 3 4 (by omega) (by omega)).mpr (by omega)⟩
        · exact ⟨u, mem_insert_self _ _, ((hu i (by omega) (by omega)).2.mpr (by omega)).symm⟩)
    (bip_Arc fun i j a1 a2 a3 => ⟨h.ne i j a2 (by omega), fun ha => by
      have := (h.adj i j a2 (by omega)).mp ha
      omega⟩) (by
      rw [card_insert_of_notMem huX, card_Arc fun i j a1 a2 a3 => h.ne i j a2 (by omega),
        card_Arc fun i j a1 a2 a3 => h.ne i j a2 (by omega)]
      omega) v
  have hzu : ¬ G.Adj z u := hz.2 u (mem_insert_self _ _)
  have hzu' : z ≠ u := fun e => hz.1 (e ▸ mem_insert_self _ _)
  have hn : ∀ i, 4 ≤ i → i ≤ l - 1 → ¬ G.Adj z (c i) := fun i a b => hz.2 _ (hX i a b)
  have hne : ∀ i, 0 ≤ i → i < 0 + l → z ≠ c i := by
    intro i a b e
    subst e
    by_cases hi : 4 ≤ i
    · exact hz.1 (hX i hi (by omega))
    by_cases h3 : i = 3
    · exact hn 4 (by omega) (by omega) ((h.adj i 4 (by omega) (by omega)).mpr (by omega))
    by_cases h0 : i = 0
    · exact hn (l - 1) (by omega) (by omega) ((h.adj i (l - 1) (by omega) (by omega)).mpr (by omega))
    · exact hzu ((hu i (by omega) (by omega)).2.mpr (by omega)).symm
  have ad : ∀ i j, i < j → j < i + l → (j = i + 1 ∨ j = i + l - 1) → G.Adj (c i) (c j) :=
    fun i j a b e => (h.adj i j a b).mpr e
  have nad : ∀ i j, i < j → j < i + l → ¬ (j = i + 1 ∨ j = i + l - 1) → ¬ G.Adj (c i) (c j) :=
    fun i j a b e e' => e ((h.adj i j a b).mp e')
  have u1 : G.Adj (c 1) u := ((hu 1 (by omega) (by omega)).2.mpr (by omega)).symm
  have u2 : G.Adj (c 2) u := ((hu 2 (by omega) (by omega)).2.mpr (by omega)).symm
  have u0 : ¬ G.Adj (c 0) u := fun e => by
    have := (hu 0 (by omega) (by omega)).2.mp e.symm; omega
  have u3 : ¬ G.Adj (c 3) u := fun e => by
    have := (hu 3 (by omega) (by omega)).2.mp e.symm; omega
  have ne0 := (hu 0 (by omega) (by omega)).1
  have ne3 := (hu 3 (by omega) (by omega)).1
  have z0 := hne 0 (by omega) (by omega)
  have z1 := hne 1 (by omega) (by omega)
  have z2 := hne 2 (by omega) (by omega)
  have z3 := hne 3 (by omega) (by omega)
  have A1 : G.Adj z (c 1) → G.Adj z (c 0) := by
    intro ha
    rcases claw B.conn B.tight (ad 0 1 (by omega) (by omega) (by omega)).symm u1 ha.symm
      ne0.symm z0.symm hzu'.symm with e | e | e
    · exact (u0 e).elim
    · exact e.symm
    · exact (hzu e.symm).elim
  have A2 : G.Adj z (c 2) → G.Adj z (c 3) := by
    intro ha
    rcases claw B.conn B.tight (ad 2 3 (by omega) (by omega) (by omega)) u2 ha.symm
      ne3.symm z3.symm hzu'.symm with e | e | e
    · exact (u3 e).elim
    · exact e.symm
    · exact (hzu e.symm).elim
  have A0 : G.Adj z (c 0) → G.Adj z (c 1) := by
    intro ha
    rcases claw B.conn B.tight (ad 0 1 (by omega) (by omega) (by omega))
      (ad 0 (l - 1) (by omega) (by omega) (by omega)) ha.symm
      (h.ne 1 (l - 1) (by omega) (by omega)) z1.symm (hne (l - 1) (by omega) (by omega)).symm
      with e | e | e
    · exact (nad 1 (l - 1) (by omega) (by omega) (by omega) e).elim
    · exact e.symm
    · exact (hn (l - 1) (by omega) (by omega) e.symm).elim
  have A3 : G.Adj z (c 3) → G.Adj z (c 2) := by
    intro ha
    rcases claw B.conn B.tight (ad 2 3 (by omega) (by omega) (by omega)).symm
      (ad 3 4 (by omega) (by omega) (by omega)) ha.symm
      (h.ne 2 4 (by omega) (by omega)) z2.symm (hne 4 (by omega) (by omega)).symm
      with e | e | e
    · exact (nad 2 4 (by omega) (by omega) (by omega) e).elim
    · exact e.symm
    · exact (hn 4 (by omega) (by omega) e.symm).elim
  by_cases p : G.Adj z (c 1) <;> by_cases q : G.Adj z (c 2)
  · refine ⟨z, fun i a b => ⟨hne i a b, ⟨fun e => ?_, fun e => ?_⟩⟩⟩
    · by_contra hc
      exact hn i (by omega) (by omega) e
    · obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      exacts [A1 p, p, q, A2 q]
  · exfalso
    refine no_two h (by omega) g.np g.hv g.hw B.far B.nadj B.ne (z := z) (k := 0) ?_
    intro i a b
    refine ⟨hne i a b, ⟨fun e => ?_, fun e => ?_⟩⟩
    · by_contra hc
      by_cases hi : 4 ≤ i
      · exact hn i hi (by omega) e
      obtain rfl | rfl : i = 2 ∨ i = 3 := by omega
      exacts [q e, q (A3 e)]
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      exacts [A1 p, p]
  · exfalso
    refine no_two h (by omega) g.np g.hv g.hw B.far B.nadj B.ne (z := z) (k := 2) ?_
    have hh : ∀ i, 0 ≤ i → i < 0 + l → (G.Adj z (c i) ↔ i = 2 ∨ i = 3) := by
      intro i a b
      refine ⟨fun e => ?_, fun e => ?_⟩
      · by_contra hc
        by_cases hi : 4 ≤ i
        · exact hn i hi (by omega) e
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        exacts [p (A0 e), p e]
      · obtain rfl | rfl : i = 2 ∨ i = 3 := by omega
        exacts [q, A2 q]
    intro i a b
    by_cases hi : i < l
    · refine ⟨hne i (by omega) (by omega), ?_⟩
      rw [hh i (by omega) (by omega)]; omega
    · have e : c (i - l) = c i := by rw [← h.per (i - l)]; congr 1; ring
      rw [← e]
      refine ⟨hne (i - l) (by omega) (by omega), ?_⟩
      rw [hh (i - l) (by omega) (by omega)]; omega
  · exfalso
    obtain ⟨i, a, b, rfl⟩ := mem_Arc.mp hr
    by_cases hi : 4 ≤ i
    · exact hn i hi (by omega) hzr
    obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    exacts [p hzr, q hzr, q (A3 hzr)]

lemma step2 {G : SimpleGraph α} {v w : α} (B : Base G v w) {c : ℤ → α} {l : ℤ}
    (g : Good G v w c l) {t : α} (ht : Sees G c l t 0 (fun i => i ≤ 3))
    {k : ℤ} (hk : 4 ≤ k) (hk' : k ≤ l - 2) :
    ∃ u, Sees G c l u 0 (fun i => i = 1 ∨ i = 2 ∨ i = k ∨ i = k + 1) := by
  have h := g.hole
  have hl := g.seven
  have hcl : c l = c 0 := by have := h.per 0; rwa [zero_add] at this
  set X := insert t (Arc c 3 (k - 1) ∪ Arc c (k + 2) l) with hXdef
  have hX : ∀ i, 3 ≤ i → i ≤ l → i ≠ k → i ≠ k + 1 → c i ∈ X := by
    intro i h1 h2 h3 h4
    refine mem_insert_of_mem (mem_union.mpr ?_)
    by_cases hi : i < k
    · exact Or.inl (mem_Arc.mpr ⟨i, h1, by omega, rfl⟩)
    · exact Or.inr (mem_Arc.mpr ⟨i, by omega, h2, rfl⟩)
  have hX0 : c 0 ∈ X := hcl ▸ hX l (by omega) le_rfl (by omega) (by omega)
  have htX : t ∈ X := mem_insert_self _ _
  have ad : ∀ i j, i < j → j < i + l → (j = i + 1 ∨ j = i + l - 1) → G.Adj (c i) (c j) :=
    fun i j a b e => (h.adj i j a b).mpr e
  have nad : ∀ i j, i < j → j < i + l → ¬ (j = i + 1 ∨ j = i + l - 1) → ¬ G.Adj (c i) (c j) :=
    fun i j a b e e' => e ((h.adj i j a b).mp e')
  have t3 : G.Adj t (c 3) := (ht 3 (by omega) (by omega)).2.mpr (by omega)
  have t0 : G.Adj t (c l) := hcl ▸ (ht 0 (by omega) (by omega)).2.mpr (by omega)
  obtain ⟨z, hz, r, hr, hzr, -⟩ := key B.conn B.tight (X := X)
    (W := Arc c 2 l) (insert_nonempty _ _) (by
      have h1 : Cn G (Arc c 3 (k - 1)) := cn_Arc fun i a b => ad i (i + 1) (by omega) (by omega) (by omega)
      have h2 : Cn G (Arc c (k + 2) l) := cn_Arc fun i a b => ad i (i + 1) (by omega) (by omega) (by omega)
      intro f hf
      have hh : ∀ x ∈ X, f x = f t := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · rfl
        rcases mem_union.mp hx with hx | hx
        · rw [h1 f (fun a ha b hb => hf a (mem_insert_of_mem (mem_union_left _ ha)) b
            (mem_insert_of_mem (mem_union_left _ hb))) x hx (c 3)
            (mem_Arc.mpr ⟨3, by omega, by omega, rfl⟩)]
          exact (hf t htX (c 3) (hX 3 (by omega) (by omega) (by omega) (by omega)) t3).symm
        · rw [h2 f (fun a ha b hb => hf a (mem_insert_of_mem (mem_union_right _ ha)) b
            (mem_insert_of_mem (mem_union_right _ hb))) x hx (c l)
            (mem_Arc.mpr ⟨l, by omega, by omega, rfl⟩)]
          exact (hf t htX (c l) (hX l (by omega) (by omega) (by omega) (by omega)) t0).symm
      intro x hx y hy
      rw [hh x hx, hh y hy]) (by
      intro x hx
      obtain ⟨i, h1, h2, rfl⟩ := mem_Arc.mp hx
      by_cases hi2 : i = 2
      · subst hi2
        exact Or.inr ⟨t, htX, ((ht 2 (by omega) (by omega)).2.mpr (by omega)).symm⟩
      by_cases hik : i = k
      · subst hik
        exact Or.inr ⟨c (i - 1), hX _ (by omega) (by omega) (by omega) (by omega),
          (ad (i - 1) i (by omega) (by omega) (by omega)).symm⟩
      by_cases hik' : i = k + 1
      · subst hik'
        exact Or.inr ⟨c (k + 2), hX _ (by omega) (by omega) (by omega) (by omega),
          ad (k + 1) (k + 2) (by omega) (by omega) (by omega)⟩
      exact Or.inl (hX i (by omega) h2 hik hik'))
    (bip_Arc fun i j a1 a2 a3 => ⟨h.ne i j a2 (by omega), fun ha => by
      have := (h.adj i j a2 (by omega)).mp ha
      omega⟩) (by
      have e1 : X.card ≤ (Arc c 3 (k - 1) ∪ Arc c (k + 2) l).card + 1 := card_insert_le _ _
      have e2 := card_union_le (Arc c 3 (k - 1)) (Arc c (k + 2) l)
      have e3 : (Arc c 3 (k - 1)).card = (k - 1 + 1 - 3).toNat :=
        card_Arc fun i j a1 a2 a3 => h.ne i j a2 (by omega)
      have e4 : (Arc c (k + 2) l).card = (l + 1 - (k + 2)).toNat :=
        card_Arc fun i j a1 a2 a3 => h.ne i j a2 (by omega)
      have e5 : (Arc c 2 l).card = (l + 1 - 2).toNat :=
        card_Arc fun i j a1 a2 a3 => h.ne i j a2 (by omega)
      omega) v
  have hn : ∀ i, 0 ≤ i → i < 0 + l → i ≠ 1 → i ≠ 2 → i ≠ k → i ≠ k + 1 → ¬ G.Adj z (c i) := by
    intro i a b e1 e2 e3 e4
    by_cases hi : i = 0
    · subst hi; exact hz.2 _ hX0
    · exact hz.2 _ (hX i (by omega) (by omega) e3 e4)
  have hzt : ¬ G.Adj z t := hz.2 t htX
  have hne : ∀ i, 0 ≤ i → i < 0 + l → z ≠ c i := by
    intro i a b e
    subst e
    by_cases h1 : i ≤ 3
    · exact hzt ((ht i a b).2.mpr h1).symm
    by_cases h2 : i = k
    · subst h2
      exact hn (i - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (ad (i - 1) i (by omega) (by omega) (by omega)).symm
    by_cases h3 : i = k + 1
    · subst h3
      exact hz.2 _ (hX (k + 2) (by omega) (by omega) (by omega) (by omega))
        (ad (k + 1) (k + 2) (by omega) (by omega) (by omega))
    · exact hz.1 (hX i (by omega) (by omega) h2 h3)
  have hn' : ¬ G.Adj z (c (k + 2)) :=
    hz.2 _ (hX (k + 2) (by omega) (by omega) (by omega) (by omega))
  have hne' : z ≠ c (k + 2) := fun e =>
    hz.1 (e ▸ hX (k + 2) (by omega) (by omega) (by omega) (by omega))
  have pr : ∀ a, ¬ G.Adj z (c (a - 1)) → z ≠ c (a - 1) → z ≠ c (a + 1) →
      G.Adj z (c a) → G.Adj z (c (a + 1)) := by
    intro a h1 h2 h3 ha
    rcases claw B.conn B.tight (ad (a - 1) a (by omega) (by omega) (by omega)).symm
      (ad a (a + 1) (by omega) (by omega) (by omega)) ha.symm
      (h.ne (a - 1) (a + 1) (by omega) (by omega)) h2.symm h3.symm with e | e | e
    · exact (nad (a - 1) (a + 1) (by omega) (by omega) (by omega) e).elim
    · exact (h1 e.symm).elim
    · exact e.symm
  have pl : ∀ a, ¬ G.Adj z (c (a + 1)) → z ≠ c (a - 1) → z ≠ c (a + 1) →
      G.Adj z (c a) → G.Adj z (c (a - 1)) := by
    intro a h1 h2 h3 ha
    rcases claw B.conn B.tight (ad (a - 1) a (by omega) (by omega) (by omega)).symm
      (ad a (a + 1) (by omega) (by omega) (by omega)) ha.symm
      (h.ne (a - 1) (a + 1) (by omega) (by omega)) h2.symm h3.symm with e | e | e
    · exact (nad (a - 1) (a + 1) (by omega) (by omega) (by omega) e).elim
    · exact e.symm
    · exact (h1 e.symm).elim
  have B1 : G.Adj z (c 1) → G.Adj z (c 2) := pr 1
    (hn 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (hne 0 (by omega) (by omega)) (hne 2 (by omega) (by omega))
  have B2 : G.Adj z (c 2) → G.Adj z (c 1) := pl 2
    (hn 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (hne 1 (by omega) (by omega)) (hne 3 (by omega) (by omega))
  have B3 : G.Adj z (c k) → G.Adj z (c (k + 1)) := pr k
    (hn (k - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (hne (k - 1) (by omega) (by omega)) (hne (k + 1) (by omega) (by omega))
  have B4 : G.Adj z (c (k + 1)) → G.Adj z (c k) := by
    intro ha
    have := pl (k + 1) (by rwa [show k + 1 + 1 = k + 2 by ring])
      (by rw [show k + 1 - 1 = k by ring]; exact hne k (by omega) (by omega))
      (by rwa [show k + 1 + 1 = k + 2 by ring]) ha
    rwa [show k + 1 - 1 = k by ring] at this
  by_cases p : G.Adj z (c 1) <;> by_cases q : G.Adj z (c k)
  · refine ⟨z, fun i a b => ⟨hne i a b, ⟨fun e => ?_, fun e => ?_⟩⟩⟩
    · by_contra hc
      exact hn i a b (by omega) (by omega) (by omega) (by omega) e
    · rcases e with rfl | rfl | rfl | rfl
      exacts [p, B1 p, q, B3 q]
  · exfalso
    refine no_two h (by omega) g.np g.hv g.hw B.far B.nadj B.ne (z := z) (k := 1) ?_
    intro i a b
    by_cases hi : i = l
    · subst hi
      rw [hcl]
      refine ⟨hne 0 (by omega) (by omega), ⟨fun e => ?_, fun e => by omega⟩⟩
      exact (hn 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e).elim
    refine ⟨hne i (by omega) (by omega), ⟨fun e => ?_, fun e => ?_⟩⟩
    · by_contra hc
      by_cases h1 : i = k
      · subst h1; exact q e
      by_cases h2 : i = k + 1
      · subst h2; exact q (B4 e)
      exact hn i (by omega) (by omega) (by omega) (by omega) h1 h2 e
    · obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
      exacts [p, B1 p]
  · exfalso
    refine no_two h (by omega) g.np g.hv g.hw B.far B.nadj B.ne (z := z) (k := k) ?_
    have hh : ∀ i, 0 ≤ i → i < 0 + l → (G.Adj z (c i) ↔ i = k ∨ i = k + 1) := by
      intro i a b
      refine ⟨fun e => ?_, fun e => ?_⟩
      · by_contra hc
        by_cases h1 : i = 1
        · subst h1; exact p e
        by_cases h2 : i = 2
        · subst h2; exact p (B2 e)
        exact hn i (by omega) (by omega) h1 h2 (by omega) (by omega) e
      · rcases e with rfl | rfl
        exacts [q, B3 q]
    intro i a b
    by_cases hi : i < l
    · refine ⟨hne i (by omega) (by omega), ?_⟩
      rw [hh i (by omega) (by omega)]
    · have e : c (i - l) = c i := by rw [← h.per (i - l)]; congr 1; ring
      rw [← e]
      refine ⟨hne (i - l) (by omega) (by omega), ?_⟩
      rw [hh (i - l) (by omega) (by omega)]; omega
  · exfalso
    obtain ⟨i, a, b, rfl⟩ := mem_Arc.mp hr
    by_cases h1 : i = 2
    · subst h1; exact p (B2 hzr)
    by_cases h2 : i = k
    · subst h2; exact q hzr
    by_cases h3 : i = k + 1
    · subst h3; exact q (B4 hzr)
    exact hz.2 _ (hX i (by omega) b h2 h3) hzr

/-- One chord-like vertex at `v = c 1` leads to a common neighbour of `v` and `w`. -/
lemma chord {G : SimpleGraph α} {v w : α} (B : Base G v w) {c : ℤ → α} {l : ℤ}
    (g : Good G v w c l) (h1 : c 1 = v) {b j0 : ℤ} (hb : 4 ≤ b) (hb' : b ≤ l - 2) (hw : c b = w)
    (hj : 4 ≤ j0) (hj' : j0 ≤ l - 2) (hbj : b ≠ j0) {u : α}
    (u1 : G.Adj u (c 1)) (u2 : G.Adj u (c 2)) (uj : G.Adj u (c j0)) : False := by
  have h := g.hole
  have hl := g.seven
  have ad : ∀ i j, i < j → j < i + l → (j = i + 1 ∨ j = i + l - 1) → G.Adj (c i) (c j) :=
    fun i j a b e => (h.adj i j a b).mpr e
  have nad : ∀ i j, i < j → j < i + l → ¬ (j = i + 1 ∨ j = i + l - 1) → ¬ G.Adj (c i) (c j) :=
    fun i j a b e e' => e ((h.adj i j a b).mp e')
  have hne : ∀ i, 0 ≤ i → i < 0 + l → u ≠ c i := by
    intro i a b e
    subst e
    have k1 : i = 0 ∨ i = 2 := by
      by_contra hc
      by_cases hi : i = 1
      · subst hi; exact u1.ne rfl
      · exact nad 1 i (by omega) (by omega) (by omega) u1.symm
    rcases k1 with rfl | rfl
    · exact nad 0 j0 (by omega) (by omega) (by omega) uj
    · exact u2.ne rfl
  have tri : ∀ i j k, i + 1 < j → j + 1 < k → k < i + l - 1 → G.Adj u (c i) → G.Adj u (c j) →
      G.Adj u (c k) → False := by
    intro i j k a1 a2 a3 b1 b2 b3
    rcases claw B.conn B.tight b1 b2 b3 (h.ne i j (by omega) (by omega))
      (h.ne i k (by omega) (by omega)) (h.ne j k (by omega) (by omega)) with e | e | e
    · exact nad i j (by omega) (by omega) (by omega) e
    · exact nad i k (by omega) (by omega) (by omega) e
    · exact nad j k (by omega) (by omega) (by omega) e
  have hside : G.Adj u (c (j0 - 1)) ∨ G.Adj u (c (j0 + 1)) := by
    rcases claw B.conn B.tight (ad (j0 - 1) j0 (by omega) (by omega) (by omega)).symm
      (ad j0 (j0 + 1) (by omega) (by omega) (by omega)) uj.symm
      (h.ne (j0 - 1) (j0 + 1) (by omega) (by omega)) (hne (j0 - 1) (by omega) (by omega)).symm
      (hne (j0 + 1) (by omega) (by omega)).symm with e | e | e
    · exact (nad (j0 - 1) (j0 + 1) (by omega) (by omega) (by omega) e).elim
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  obtain ⟨j, hj1, hj2, a1, a2, hjj⟩ : ∃ j, 3 ≤ j ∧ j ≤ l - 2 ∧ G.Adj u (c j) ∧
      G.Adj u (c (j + 1)) ∧ (j = 3 → j0 = 4) := by
    rcases hside with e | e
    · exact ⟨j0 - 1, by omega, by omega, e, by rwa [sub_add_cancel], by omega⟩
    · exact ⟨j0, by omega, by omega, uj, e, by omega⟩
  by_cases hj3 : 4 ≤ j
  · have hs : Sees G c l u 0 (fun i => i = 1 ∨ i = 2 ∨ i = j ∨ i = j + 1) := by
      intro i a b
      refine ⟨hne i a b, ⟨fun e => ?_, fun e => ?_⟩⟩
      · by_contra hc
        by_cases i0 : i = 0
        · subst i0; exact tri 0 2 j (by omega) (by omega) (by omega) e u2 a1
        by_cases i3 : i < j
        · exact tri 1 i (j + 1) (by omega) (by omega) (by omega) u1 e a2
        · exact tri 2 j i (by omega) (by omega) (by omega) u2 a1 e
      · rcases e with rfl | rfl | rfl | rfl <;> assumption
    obtain ⟨t, ht⟩ := step1 B g hj3 hj2 hs
    obtain ⟨y, hy⟩ := step2 B g ht hb hb'
    exact B.far y (h1 ▸ (hy 1 (by omega) (by omega)).2.mpr (by omega))
      (hw ▸ (hy b (by omega) (by omega)).2.mpr (by omega))
  · obtain rfl : j = 3 := by omega
    have hb5 : 5 ≤ b := by have := hjj rfl; omega
    norm_num at a2
    have hcl : c l = c 0 := by have := h.per 0; rwa [zero_add] at this
    have n0 : ¬ G.Adj u (c 0) := fun e =>
      tri 0 2 4 (by omega) (by omega) (by omega) e u2 a2
    have hs : Sees G (fun i => c (i + 1)) l u 0 (fun i => i ≤ 3) := by
      intro i a b
      by_cases hi : i = l - 1
      · subst hi
        dsimp only
        rw [sub_add_cancel, hcl]
        exact ⟨hne 0 (by omega) (by omega), ⟨fun e => (n0 e).elim, fun e => by omega⟩⟩
      refine ⟨hne (i + 1) (by omega) (by omega), ⟨fun e => ?_, fun e => ?_⟩⟩
      · by_contra hc
        by_cases i4 : i = 4
        · subst i4
          exact tri 1 3 5 (by omega) (by omega) (by omega) u1 a1 (by simpa using e)
        · exact tri 2 4 (i + 1) (by omega) (by omega) (by omega) u2 a2 e
      · obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        all_goals norm_num; assumption
    obtain ⟨y, hy⟩ := step2 B (g.shift 1) hs (k := b - 1) (by omega) (by omega)
    have g2 := g.shift (b - 1)
    have hs2 : Sees G (fun i => c (i + (b - 1))) l y 0
        (fun i => i = 1 ∨ i = 2 ∨ i = l + 3 - b ∨ i = l + 3 - b + 1) := by
      intro i c1 c2
      dsimp only
      by_cases hi : i + (b - 1) - 1 < l
      · have := hy (i + (b - 1) - 1) (by omega) (by omega)
        dsimp only at this
        rw [sub_add_cancel] at this
        refine ⟨this.1, ?_⟩
        rw [this.2]; omega
      · have := hy (i + (b - 1) - 1 - l) (by omega) (by omega)
        dsimp only at this
        rw [← h.per (i + (b - 1) - 1 - l + 1),
          show i + (b - 1) - 1 - l + 1 + l = i + (b - 1) by ring] at this
        refine ⟨this.1, ?_⟩
        rw [this.2]; omega
    obtain ⟨t, ht⟩ := step1 B g2 (by omega) (by omega) hs2
    obtain ⟨x, hx⟩ := step2 B g2 ht (k := l + 2 - b) (by omega) (by omega)
    have e1 := (hx 1 (by omega) (by omega)).2.mpr (by omega)
    have e2 := (hx (l + 2 - b) (by omega) (by omega)).2.mpr (by omega)
    dsimp only at e1 e2
    rw [show 1 + (b - 1) = b by ring, hw] at e1
    rw [show l + 2 - b + (b - 1) = 1 + l by ring, h.per, h1] at e2
    exact B.far x e2 e1

lemma no_good {G : SimpleGraph α} {v w : α} (B : Base G v w)
    (huniq : ∀ x, x ≠ w → x = v ∨ G.Adj v x ∨ ∃ y, G.Adj y v ∧ G.Adj y x)
    {c : ℤ → α} {l : ℤ} (g : Good G v w c l) : False := by
  obtain ⟨c, h1, g⟩ : ∃ c : ℤ → α, c 1 = v ∧ Good G v w c l := by
    obtain ⟨i, hi⟩ := g.hv
    exact ⟨_, by simp [hi], g.shift (i - 1)⟩
  have h := g.hole
  have hl := g.seven
  have hcl : c l = c 0 := by have := h.per 0; rwa [zero_add] at this
  obtain ⟨i, hi⟩ := g.hw
  obtain ⟨b, b1, b2, b3⟩ := h.window (by omega) 1 i
  rw [hi] at b3
  have ad : ∀ i j, i < j → j < i + l → (j = i + 1 ∨ j = i + l - 1) → G.Adj (c i) (c j) :=
    fun i j a b e => (h.adj i j a b).mpr e
  have nad : ∀ i j, i < j → j < i + l → ¬ (j = i + 1 ∨ j = i + l - 1) → ¬ G.Adj (c i) (c j) :=
    fun i j a b e e' => e ((h.adj i j a b).mp e')
  have c1 : b ≠ 1 := by rintro rfl; exact B.ne (h1.symm.trans b3)
  have c2 : b ≠ 2 := by
    rintro rfl; exact B.nadj (h1 ▸ b3 ▸ ad 1 2 (by omega) (by omega) (by omega))
  have c3 : b ≠ l := by
    rintro rfl; exact B.nadj (h1 ▸ b3 ▸ ad 1 b (by omega) (by omega) (by omega))
  have c4 : b ≠ 3 := by
    rintro rfl
    exact B.far (c 2) (h1 ▸ (ad 1 2 (by omega) (by omega) (by omega)).symm)
      (b3 ▸ ad 2 3 (by omega) (by omega) (by omega))
  have c5 : b ≠ l - 1 := by
    rintro rfl
    exact B.far (c l) (h1 ▸ (ad 1 l (by omega) (by omega) (by omega)).symm)
      (b3 ▸ (ad (l - 1) l (by omega) (by omega) (by omega)).symm)
  obtain ⟨j0, j1, j2, j3⟩ : ∃ j0, 4 ≤ j0 ∧ j0 ≤ l - 2 ∧ b ≠ j0 := by
    by_cases hb : b = 4
    · exact ⟨5, by omega, by omega, by omega⟩
    · exact ⟨4, by omega, by omega, by omega⟩
  have hxw : c j0 ≠ w := by
    rw [← b3]
    rcases lt_or_gt_of_ne j3 with e | e
    · exact (h.ne b j0 (by omega) (by omega)).symm
    · exact h.ne j0 b (by omega) (by omega)
  rcases huniq (c j0) hxw with e | e | ⟨u, u1, uj⟩
  · exact h.ne 1 j0 (by omega) (by omega) (h1.trans e.symm)
  · exact nad 1 j0 (by omega) (by omega) (by omega) (h1 ▸ e)
  · rw [← h1] at u1
    by_cases u2 : G.Adj u (c 2)
    · exact chord B g h1 (by omega) (by omega) b3 j1 j2 j3 u1 u2 uj
    have hn0 : u ≠ c 0 := by
      rintro rfl; exact nad 0 j0 (by omega) (by omega) (by omega) uj
    have hn2 : u ≠ c 2 := by
      rintro rfl; exact nad 2 j0 (by omega) (by omega) (by omega) uj
    have u0 : G.Adj u (c 0) := by
      rcases claw B.conn B.tight (ad 0 1 (by omega) (by omega) (by omega)).symm
        (ad 1 2 (by omega) (by omega) (by omega)) u1.symm (h.ne 0 2 (by omega) (by omega))
        hn0.symm hn2.symm with e | e | e
      · exact (nad 0 2 (by omega) (by omega) (by omega) e).elim
      · exact e.symm
      · exact (u2 e.symm).elim
    have pp : ∀ b, c (2 - (l + 2 - b)) = c b := by
      intro b
      rw [← h.per (2 - (l + 2 - b))]; congr 1; ring
    refine chord B (g.refl 2) (b := l + 2 - b) (j0 := l + 2 - j0) (u := u)
      (by norm_num [h1]) (by omega) (by omega) (by rw [pp, b3]) (by omega) (by omega) (by omega)
      (by norm_num; exact u1) (by norm_num; exact u0) (by rw [pp]; exact uj)

/-- On an even hole, every edge has a vertex that sees exactly its two ends. -/
lemma priv {G : SimpleGraph α} {v w : α} (B : Base G v w) {c : ℤ → α} {l : ℤ}
    (h : Hole G c l) (hl : 5 ≤ l) (hev : l % 2 = 0) (hnp : NP G v w l)
    (hv : ∃ i, c i = v) (hw : ∃ i, c i = w) (k : ℤ) :
    ∃ t, Sees G c l t k (fun i => i = k ∨ i = k + 1) := by
  have ad : ∀ i j, i < j → j < i + l → (j = i + 1 ∨ j = i + l - 1) → G.Adj (c i) (c j) :=
    fun i j a b e => (h.adj i j a b).mpr e
  have hX : ∀ i, k + 2 ≤ i → i ≤ k + l - 1 → c i ∈ Arc c (k + 2) (k + l - 1) :=
    fun i a b => mem_Arc.mpr ⟨i, a, b, rfl⟩
  obtain ⟨z, hz, r, hr, hzr, -⟩ := key B.conn B.tight (X := Arc c (k + 2) (k + l - 1))
    (W := Arc c k (k + l - 1)) ⟨_, hX (k + 2) (by omega) (by omega)⟩
    (cn_Arc fun i a b => ad i (i + 1) (by omega) (by omega) (by omega)) (by
      intro x hx
      obtain ⟨i, h1, h2, rfl⟩ := mem_Arc.mp hx
      by_cases hi : i = k
      · subst hi
        exact Or.inr ⟨_, hX (i + l - 1) (by omega) (by omega),
          ad i (i + l - 1) (by omega) (by omega) (by omega)⟩
      by_cases hi' : i = k + 1
      · subst hi'
        exact Or.inr ⟨_, hX (k + 2) (by omega) (by omega),
          ad (k + 1) (k + 2) (by omega) (by omega) (by omega)⟩
      exact Or.inl (hX i (by omega) h2))
    (bip_Arc fun i j a1 a2 a3 => ⟨h.ne i j a2 (by omega), fun ha => by
      have := (h.adj i j a2 (by omega)).mp ha
      omega⟩) (by
      have e1 : (Arc c (k + 2) (k + l - 1)).card = (k + l - 1 + 1 - (k + 2)).toNat :=
        card_Arc fun i j a1 a2 a3 => h.ne i j a2 (by omega)
      have e2 : (Arc c k (k + l - 1)).card = (k + l - 1 + 1 - k).toNat :=
        card_Arc fun i j a1 a2 a3 => h.ne i j a2 (by omega)
      omega) v
  have hn : ∀ i, k + 2 ≤ i → i ≤ k + l - 1 → ¬ G.Adj z (c i) := fun i a b => hz.2 _ (hX i a b)
  have hne : ∀ i, k ≤ i → i < k + l → z ≠ c i := by
    intro i a b e
    subst e
    by_cases hi : i = k
    · subst hi
      exact hn (i + l - 1) (by omega) (by omega) (ad i (i + l - 1) (by omega) (by omega) (by omega))
    by_cases hi' : i = k + 1
    · subst hi'
      exact hn (k + 2) (by omega) (by omega) (ad (k + 1) (k + 2) (by omega) (by omega) (by omega))
    exact hz.1 (hX i (by omega) (by omega))
  by_cases p : G.Adj z (c k) <;> by_cases q : G.Adj z (c (k + 1))
  · refine ⟨z, fun i a b => ⟨hne i a b, ⟨fun e => ?_, fun e => ?_⟩⟩⟩
    · by_contra hc
      exact hn i (by omega) (by omega) e
    · rcases e with rfl | rfl <;> assumption
  · exfalso
    refine no_one h hl hnp hv hw B.far B.ne (z := z) (k := k) ?_
    intro i a b
    by_cases hi : i = k - 1
    · subst hi
      rw [← h.per]
      refine ⟨hne _ (by omega) (by omega), ⟨fun e => ?_, fun e => by omega⟩⟩
      exact (hn _ (by omega) (by omega) e).elim
    refine ⟨hne i (by omega) (by omega), ⟨fun e => ?_, fun e => e ▸ p⟩⟩
    by_contra hc
    by_cases hi' : i = k + 1
    · subst hi'; exact q e
    exact hn i (by omega) (by omega) e
  · exfalso
    refine no_one h hl hnp hv hw B.far B.ne (z := z) (k := k + 1) ?_
    intro i a b
    refine ⟨hne i (by omega) (by omega), ⟨fun e => ?_, fun e => e ▸ q⟩⟩
    by_contra hc
    by_cases hi' : i = k
    · subst hi'; exact p e
    exact hn i (by omega) (by omega) e
  · exfalso
    obtain ⟨i, a, b, rfl⟩ := mem_Arc.mp hr
    by_cases hi : i = k
    · subst hi; exact p hzr
    by_cases hi' : i = k + 1
    · subst hi'; exact q hzr
    exact hn i (by omega) b hzr

/-- An induced path through `v` and `w` with `m` vertices. -/
def HasP (G : SimpleGraph α) (v w : α) (m : ℕ) : Prop :=
  ∃ p, IP G p m ∧ (∃ i, 0 ≤ i ∧ i < (m : ℤ) ∧ p i = v) ∧ (∃ i, 0 ≤ i ∧ i < (m : ℤ) ∧ p i = w)

lemma hasP_le {G : SimpleGraph α} {v w : α} {m : ℕ} (h : HasP G v w m) :
    m ≤ Fintype.card α := by
  obtain ⟨p, hp, -⟩ := h
  have := card_Arc (c := p) (a := 0) (b := m - 1) (fun i j a1 a2 a3 => (hp i j a1 a2 (by omega)).1)
  have h2 := card_le_univ (Arc p 0 (m - 1))
  omega

/-- A longest induced path through `v` and `w` closes up to an odd hole. -/
lemma exists_good {G : SimpleGraph α} {v w : α} (B : Base G v w) (h4 : HasP G v w 4)
    (hlen : ∀ c l, Hole G c l → (∃ i, c i = v) → (∃ i, c i = w) → l % 2 = 1 → 5 ≤ l → 7 ≤ l) :
    ∃ c l, Good G v w c l := by
  classical
  obtain ⟨m, hm4, hm, hmax⟩ : ∃ m, 4 ≤ m ∧ HasP G v w m ∧ ∀ n, m < n → ¬ HasP G v w n := by
    refine ⟨Nat.findGreatest (HasP G v w) (Fintype.card α), Nat.le_findGreatest (hasP_le h4) h4,
      Nat.findGreatest_spec (hasP_le h4) h4, fun n h1 h2 => ?_⟩
    exact Nat.findGreatest_is_greatest h1 (hasP_le h2) h2
  have hNP : ∀ l : ℤ, (m : ℤ) < l → NP G v w l := by
    intro l hl p h1 h2 h3
    have e : ((l.toNat : ℕ) : ℤ) = l := by omega
    exact hmax l.toNat (by omega) ⟨p, by rwa [e], by rwa [e], by rwa [e]⟩
  obtain ⟨p, hp, hv, hw⟩ := hm
  have hX : ∀ i, 1 ≤ i → i ≤ (m : ℤ) - 2 → p i ∈ Arc p 1 (m - 2) :=
    fun i a b => mem_Arc.mpr ⟨i, a, b, rfl⟩
  obtain ⟨z, hz, r, hr, hzr, -⟩ := key B.conn B.tight (X := Arc p 1 (m - 2))
    (W := Arc p 0 (m - 1)) ⟨_, hX 1 (by omega) (by omega)⟩
    (cn_Arc fun i a b => (hp i (i + 1) (by omega) (by omega) (by omega)).2.mpr rfl) (by
      intro x hx
      obtain ⟨i, h1, h2, rfl⟩ := mem_Arc.mp hx
      by_cases hi : i = 0
      · subst hi
        exact Or.inr ⟨_, hX 1 (by omega) (by omega),
          (hp 0 1 (by omega) (by omega) (by omega)).2.mpr rfl⟩
      by_cases hi' : i = m - 1
      · subst hi'
        exact Or.inr ⟨_, hX (m - 2) (by omega) (by omega),
          ((hp (m - 2) (m - 1) (by omega) (by omega) (by omega)).2.mpr (by ring)).symm⟩
      exact Or.inl (hX i (by omega) (by omega)))
    (bip_Arc fun i j a1 a2 a3 => ⟨(hp i j a1 a2 (by omega)).1, fun ha => by
      have := (hp i j a1 a2 (by omega)).2.mp ha
      omega⟩) (by
      have e1 : (Arc p 1 (m - 2)).card = ((m : ℤ) - 2 + 1 - 1).toNat :=
        card_Arc fun i j a1 a2 a3 => (hp i j (by omega) a2 (by omega)).1
      have e2 : (Arc p 0 (m - 1)).card = ((m : ℤ) - 1 + 1 - 0).toNat :=
        card_Arc fun i j a1 a2 a3 => (hp i j (by omega) a2 (by omega)).1
      omega) v
  have hn : ∀ i, 1 ≤ i → i ≤ (m : ℤ) - 2 → ¬ G.Adj z (p i) := fun i a b => hz.2 _ (hX i a b)
  have hne : ∀ i, 0 ≤ i → i < (m : ℤ) → z ≠ p i := by
    intro i a b e
    subst e
    by_cases hi : i = 0
    · subst hi
      exact hn 1 (by omega) (by omega) ((hp 0 1 (by omega) (by omega) (by omega)).2.mpr rfl)
    by_cases hi' : i = m - 1
    · subst hi'
      exact hn (m - 2) (by omega) (by omega)
        ((hp (m - 2) (m - 1) (by omega) (by omega) (by omega)).2.mpr (by ring)).symm
    exact hz.1 (hX i (by omega) (by omega))
  have hboth : G.Adj z (p 0) ∧ G.Adj z (p (m - 1)) := by
    have hor : G.Adj z (p 0) ∨ G.Adj z (p (m - 1)) := by
      obtain ⟨i, a, b, rfl⟩ := mem_Arc.mp hr
      by_cases hi : i = 0
      · subst hi; exact Or.inl hzr
      by_cases hi' : i = m - 1
      · subst hi'; exact Or.inr hzr
      exact (hn i (by omega) (by omega) hzr).elim
    by_contra hc
    by_cases q : G.Adj z (p 0)
    · have q' : ¬ G.Adj z (p (m - 1)) := fun h => hc ⟨q, h⟩
      refine hNP (m + 1) (by omega) (fun i => if i = 0 then z else p (i - 1)) ?_ ?_ ?_
      · intro i j a1 a2 a3
        by_cases hi : i = 0
        · subst hi
          simp only [ite_true, if_neg (by omega : ¬ j = 0)]
          refine ⟨hne _ (by omega) (by omega), ⟨fun e => ?_, fun e => ?_⟩⟩
          · by_contra hj
            by_cases hj' : j = m
            · subst hj'; exact q' e
            exact hn (j - 1) (by omega) (by omega) e
          · subst e; simpa using q
        · simp only [if_neg hi, if_neg (by omega : ¬ j = 0)]
          have := hp (i - 1) (j - 1) (by omega) (by omega) (by omega)
          refine ⟨this.1, ?_⟩
          rw [this.2]; omega
      · obtain ⟨i, a, b, e⟩ := hv
        exact ⟨i + 1, by omega, by omega, by rw [if_neg (by omega), ← e]; congr 1; ring⟩
      · obtain ⟨i, a, b, e⟩ := hw
        exact ⟨i + 1, by omega, by omega, by rw [if_neg (by omega), ← e]; congr 1; ring⟩
    · have q' := hor.resolve_left q
      refine hNP (m + 1) (by omega) (fun i => if i = m then z else p i) ?_ ?_ ?_
      · intro i j a1 a2 a3
        by_cases hj : j = m
        · simp only [if_pos hj, if_neg (by omega : ¬ i = m)]
          refine ⟨(hne _ (by omega) (by omega)).symm, ⟨fun e => ?_, fun e => ?_⟩⟩
          · by_contra hi
            by_cases hi' : i = 0
            · subst hi'; exact q e.symm
            exact hn i (by omega) (by omega) e.symm
          · have : i = m - 1 := by omega
            subst this; exact q'.symm
        · simp only [if_neg hj, if_neg (by omega : ¬ i = m)]
          exact hp i j (by omega) (by omega) (by omega)
      · obtain ⟨i, a, b, e⟩ := hv
        exact ⟨i, by omega, by omega, by rw [if_neg (by omega), ← e]⟩
      · obtain ⟨i, a, b, e⟩ := hw
        exact ⟨i, by omega, by omega, by rw [if_neg (by omega), ← e]⟩
  obtain ⟨c, hc, hcv, hcw⟩ : ∃ c, Hole G c (m + 1) ∧ (∃ i, c i = v) ∧ (∃ i, c i = w) := by
    refine ⟨_, Hole.mk' (q := fun i => if i = m then z else p i) (l := m + 1) (by omega) ?_, ?_, ?_⟩
    · intro i j a1 a2 a3
      by_cases hj : j = m
      · simp only [if_pos hj, if_neg (by omega : ¬ i = m)]
        refine ⟨(hne _ (by omega) (by omega)).symm, ⟨fun e => ?_, fun e => ?_⟩⟩
        · by_contra hi
          exact hn i (by omega) (by omega) e.symm
        · by_cases hi : i = 0
          · subst hi; exact hboth.1.symm
          · have : i = m - 1 := by omega
            subst this; exact hboth.2.symm
      · simp only [if_neg hj, if_neg (by omega : ¬ i = m)]
        have := hp i j (by omega) (by omega) (by omega)
        refine ⟨this.1, ?_⟩
        rw [this.2]; omega
    · obtain ⟨i, a, b, e⟩ := hv
      refine ⟨i, ?_⟩
      simp only [Int.emod_eq_of_lt a (by omega : i < (m : ℤ) + 1)]
      rw [if_neg (by omega), e]
    · obtain ⟨i, a, b, e⟩ := hw
      refine ⟨i, ?_⟩
      simp only [Int.emod_eq_of_lt a (by omega : i < (m : ℤ) + 1)]
      rw [if_neg (by omega), e]
  by_cases hpar : (m : ℤ) % 2 = 0
  · exact ⟨c, m + 1, hc, hlen c _ hc hcv hcw (by omega) (by omega), hNP _ (by omega), hcv, hcw⟩
  -- the closed path is an even hole
  obtain ⟨c, hc1, hc, hcw⟩ : ∃ c : ℤ → α, c 1 = v ∧ Hole G c (m + 1) ∧ ∃ i, c i = w := by
    obtain ⟨i, hi⟩ := hcv
    obtain ⟨j, hj⟩ := hcw
    exact ⟨_, by simp [hi], hc.shift (i - 1), j - (i - 1), by simp [hj]⟩
  have hcv : ∃ i, c i = v := ⟨1, hc1⟩
  have a12 : G.Adj (c 1) (c 2) := (hc.adj 1 2 (by omega) (by omega)).mpr (by omega)
  have hv2 : c 2 ≠ v := fun e => a12.ne (hc1.trans e.symm)
  have hw2 : c 2 ≠ w := fun e => B.nadj (hc1 ▸ e ▸ a12)
  obtain ⟨t1, ht1⟩ := priv B hc (by omega) (by omega) (hNP _ (by omega)) hcv hcw 1
  obtain ⟨t2, ht2⟩ := priv B hc (by omega) (by omega) (hNP _ (by omega)) hcv hcw 2
  have hS1 : ∀ i, 3 ≤ i → i ≤ (m : ℤ) + 2 → t1 ≠ c i ∧ (G.Adj t1 (c i) ↔ i = m + 2) := by
    intro i a b
    by_cases hi : i = m + 2
    · have := ht1 1 (by omega) (by omega)
      rw [← hc.per 1, show (1 : ℤ) + (m + 1) = m + 2 by ring] at this
      subst hi
      refine ⟨this.1, ?_⟩
      rw [this.2]; omega
    · have := ht1 i (by omega) (by omega)
      refine ⟨this.1, ?_⟩
      rw [this.2]; omega
  have hS2 : ∀ i, 3 ≤ i → i ≤ (m : ℤ) + 2 → t2 ≠ c i ∧ (G.Adj t2 (c i) ↔ i = 3) := by
    intro i a b
    have := ht2 i (by omega) (by omega)
    refine ⟨this.1, ?_⟩
    rw [this.2]; omega
  have h12 : t1 ≠ t2 := by
    rintro rfl
    have := (hS1 3 (by omega) (by omega)).2.mp ((hS2 3 (by omega) (by omega)).2.mpr rfl)
    omega
  -- the sequence t2, c 3, ..., c (m + 2) = c 1, t1
  let q : ℤ → α := fun i => if i = 0 then t2 else if i = m + 1 then t1 else c (i + 2)
  have q0 : q 0 = t2 := by simp [q]
  have q1 : q (m + 1) = t1 := by
    simp only [q]
    rw [if_neg (by omega)]; simp
  have qi : ∀ i, i ≠ 0 → i ≠ (m : ℤ) + 1 → q i = c (i + 2) := by
    intro i a b
    simp only [q]
    rw [if_neg a, if_neg b]
  have hqne : ∀ i j, 0 ≤ i → i < j → j < (m : ℤ) + 2 → q i ≠ q j ∧
      ((i = 0 ∧ j = m + 1) ∨ (G.Adj (q i) (q j) ↔ j = i + 1)) := by
    intro i j a1 a2 a3
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = m + 1
      · subst hj; rw [q0, q1]; exact ⟨h12.symm, Or.inl ⟨rfl, rfl⟩⟩
      · rw [q0, qi j (by omega) hj]
        have := hS2 (j + 2) (by omega) (by omega)
        refine ⟨this.1, Or.inr ?_⟩
        rw [this.2]; omega
    · rw [qi i hi (by omega)]
      by_cases hj : j = m + 1
      · subst hj; rw [q1]
        have := hS1 (i + 2) (by omega) (by omega)
        refine ⟨this.1.symm, Or.inr ?_⟩
        rw [G.adj_comm, this.2]; omega
      · rw [qi j (by omega) hj]
        refine ⟨hc.ne _ _ (by omega) (by omega), Or.inr ?_⟩
        rw [hc.adj _ _ (by omega) (by omega)]; omega
  have hqmem : ∀ x, (∃ i, c i = x) → c 2 ≠ x → ∃ i, 0 ≤ i ∧ i < (m : ℤ) + 2 ∧ q i = x := by
    rintro x ⟨i, rfl⟩ hx
    obtain ⟨j, b1, b2, b3⟩ := hc.window (by omega) 2 i
    have : j ≠ 2 := by rintro rfl; exact hx b3
    refine ⟨j - 2, by omega, by omega, ?_⟩
    rw [qi _ (by omega) (by omega), ← b3]; congr 1; ring
  by_cases ha : G.Adj t2 t1
  · have hH : Hole G (fun i => q (i % (m + 2))) (m + 2) := by
      refine Hole.mk' (by omega) ?_
      intro i j a1 a2 a3
      obtain ⟨e1, e2⟩ := hqne i j a1 a2 a3
      refine ⟨e1, ?_⟩
      rcases e2 with ⟨rfl, rfl⟩ | e2
      · rw [q0, q1]
        exact ⟨fun _ => by omega, fun _ => ha⟩
      · by_cases hh : i = 0 ∧ j = m + 1
        · obtain ⟨rfl, rfl⟩ := hh
          rw [q0, q1]
          exact ⟨fun _ => by omega, fun _ => ha⟩
        rw [e2]; omega
    have mm : ∀ x, (∃ i, c i = x) → c 2 ≠ x → ∃ i, q (i % ((m : ℤ) + 2)) = x := by
      intro x h1 h2
      obtain ⟨i, a, b, e⟩ := hqmem x h1 h2
      exact ⟨i, by rw [Int.emod_eq_of_lt a b, e]⟩
    have m1 := mm v hcv hv2
    have m2 := mm w hcw hw2
    exact ⟨_, _, hH, hlen _ _ hH m1 m2 (by omega) (by omega), hNP _ (by omega), m1, m2⟩
  · exfalso
    refine hNP (m + 2) (by omega) q ?_ (hqmem v hcv hv2) (hqmem w hcw hw2)
    intro i j a1 a2 a3
    obtain ⟨e1, e2⟩ := hqne i j a1 a2 a3
    refine ⟨e1, ?_⟩
    rcases e2 with ⟨rfl, rfl⟩ | e2
    · rw [q0, q1]
      exact ⟨fun h => (ha h).elim, fun _ => by omega⟩
    · exact e2

/-- Main case: `w` is the only vertex at distance at least three from `v`. -/
lemma unique_far {G : SimpleGraph α} {v w : α} (B : Base G v w)
    (huniq : ∀ x, x ≠ w → x = v ∨ G.Adj v x ∨ ∃ y, G.Adj y v ∧ G.Adj y x) : False := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, G.Adj w s := by
    by_contra hc
    push Not at hc
    have := B.conn (fun x => if x = w then 1 else 0) (by
      intro x _ y _ hxy
      have h1 : x ≠ w := fun e => hc y (e ▸ hxy)
      have h2 : y ≠ w := fun e => hc x (e ▸ hxy.symm)
      simp [h1, h2]) v (mem_univ _) w (mem_univ _)
    simp [B.ne] at this
  have hsv : s ≠ v := fun e => B.nadj (e ▸ hs.symm)
  have hsv' : ¬ G.Adj v s := fun e => B.far s e.symm hs.symm
  obtain ⟨a, a1, a2⟩ := ((huniq s hs.ne').resolve_left hsv).resolve_left hsv'
  have haw : ¬ G.Adj a w := fun e => B.far a a1 e
  have haw' : a ≠ w := fun e => B.nadj (e ▸ a1.symm)
  have h4 : HasP G v w 4 := by
    refine ⟨fun i => if i = 0 then v else if i = 1 then a else if i = 2 then s else w, ?_,
      ⟨0, by omega, by norm_num, by simp⟩, ⟨3, by omega, by norm_num, by simp⟩⟩
    intro i j b1 b2 b3
    norm_num at b3
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      · simp [a1.symm, a1.ne']
      · simp [hsv', hsv.symm]
      · simp [B.nadj, B.ne]
    · obtain rfl | rfl : j = 2 ∨ j = 3 := by omega
      · simp [a2, a2.ne]
      · simp [haw, haw']
    · obtain rfl : j = 3 := by omega
      simp [hs.symm, hs.ne']
  obtain ⟨c, l, g⟩ := exists_good B h4 (by
    intro c l h hv hw hodd hl
    by_contra hc
    obtain rfl : l = 5 := by omega
    obtain ⟨i, hi⟩ := hv
    obtain ⟨i', hi'⟩ := hw
    obtain ⟨j, b1, b2, b3⟩ := h.window (by omega) i i'
    rw [hi'] at b3
    have ad : ∀ i j, i < j → j < i + 5 → (j = i + 1 ∨ j = i + 5 - 1) → G.Adj (c i) (c j) :=
      fun i j a b e => (h.adj i j a b).mpr e
    obtain e | e | e | e | e : j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 := by omega
    · subst e; exact B.ne (hi.symm.trans b3)
    · subst e; exact B.nadj (hi ▸ b3 ▸ ad _ _ (by omega) (by omega) (by omega))
    · subst e
      exact B.far (c (i + 1)) (hi ▸ (ad i (i + 1) (by omega) (by omega) (by omega)).symm)
        (b3 ▸ ad (i + 1) (i + 2) (by omega) (by omega) (by omega))
    · subst e
      exact B.far (c (i + 4)) (hi ▸ (ad i (i + 4) (by omega) (by omega) (by omega)).symm)
        (b3 ▸ (ad (i + 3) (i + 4) (by omega) (by omega) (by omega)).symm)
    · subst e; exact B.nadj (hi ▸ b3 ▸ ad _ _ (by omega) (by omega) (by omega)))
  exact no_good B huniq g

/-- A leaf at the end of an induced path `y, q, p, w` is impossible in a tight graph. -/
lemma leaf {G : SimpleGraph α} (hG : Cn G univ) (hT : Tight G) {y q p w : α}
    (h1 : G.Adj y q) (h2 : G.Adj q p) (h3 : G.Adj p w) (n1 : ¬ G.Adj y p) (n2 : ¬ G.Adj y w)
    (n3 : ¬ G.Adj q w) (hyp : y ≠ p) (hyw : y ≠ w) (hqw : q ≠ w)
    (hw : ∀ z, G.Adj w z → z = p) : False := by
  classical
  obtain ⟨z, hz, r, hr, hzr, hry⟩ := key hG hT (X := {q, p}) (W := {y, q, p, w}) ⟨q, by simp⟩ (by
      intro f hf a ha b hb
      have e := hf q (by simp) p (by simp) h2
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [e]) (by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inr ⟨q, by simp, h1⟩
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
      · exact Or.inr ⟨p, by simp, h3.symm⟩) (by
      have n1' : ¬ G.Adj p y := fun h => n1 h.symm
      have n2' : ¬ G.Adj w y := fun h => n2 h.symm
      have n3' : ¬ G.Adj w q := fun h => n3 h.symm
      refine ⟨fun x => decide (x = y ∨ x = p), ?_⟩
      intro a ha b hb hab
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
        first
        | exact (hab.ne rfl).elim
        | exact (n1 hab).elim
        | exact (n2 hab).elim
        | exact (n3 hab).elim
        | exact (n1' hab).elim
        | exact (n2' hab).elim
        | exact (n3' hab).elim
        | simp [h1.ne, h1.ne', h2.ne, h2.ne', h3.ne, h3.ne', hyw.symm, hqw]) (by
      rw [card_pair h2.ne, card_insert_of_notMem (by simp [h1.ne, hyp, hyw]),
        card_insert_of_notMem (by simp [h2.ne, hqw]), card_pair h3.ne]) y
  have z1 : ¬ G.Adj z q := hz.2 q (by simp)
  have z2 : ¬ G.Adj z p := hz.2 p (by simp)
  simp only [mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact hry rfl
  · exact z1 hzr
  · exact z2 hzr
  · exact hz.1 (by rw [hw z hzr.symm]; simp)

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
