/-!
# The maximum size of a graph with mobile general position number two

Conjecture 3.4 of E. Shallcross, J. Tuite, A. Evans, A. Krishnakumar, S. Boshar,
"Solution to some conjectures on mobile position problems", arXiv:2507.16622.

`T(n,3)` is Mathlib's `SimpleGraph.turanGraph n 3`. The paper writes `n ≥ 3`, but for `n = 3` the
graph `T(3,3) = K₃` has mobile general position number `3` (`mob_turanGraph_three` below), so the
statement is meant, and proved here, for `n ≥ 4`.
-/

open Finset

section Defs

variable {V : Type*} [DecidableEq V]

/-- `S` is a general position set of `G`: no shortest path of `G` passes through more than two
vertices of `S`. (A walk whose length is the distance of its ends is the same as a shortest path;
vertices in different components are joined by no walk.) -/
def IsGenPos (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ (u v : V) (p : G.Walk u v), p.length = G.dist u v → (S.filter (· ∈ p.support)).card ≤ 2

/-- A legal move: `S` and `S'` are general position sets and `S'` arises from `S` by moving one robot
from a vertex `u ∈ S` to an adjacent vertex `u' ∉ S`. -/
def LegalMove (G : SimpleGraph V) (S S' : Finset V) : Prop :=
  IsGenPos G S ∧ IsGenPos G S' ∧ ∃ u ∈ S, ∃ u', u' ∉ S ∧ G.Adj u u' ∧ S' = insert u' (S.erase u)

/-- `S` is a mobile general position set: it is in general position and there is a sequence of legal
moves `S = S₀, S₁, …, S_m` such that every vertex of `G` belongs to some `S_i`. -/
def IsMobile (G : SimpleGraph V) (S : Finset V) : Prop :=
  IsGenPos G S ∧ ∃ l : List (Finset V), List.IsChain (LegalMove G) (S :: l) ∧
    ∀ v : V, ∃ S' ∈ S :: l, v ∈ S'

/-- The mobile general position number: the largest order of a mobile general position set. -/
noncomputable def mob (G : SimpleGraph V) : ℕ := sSup {k | ∃ S : Finset V, S.card = k ∧ IsMobile G S}

end Defs

/-- **Conjecture 3.4 of arXiv:2507.16622** (for `n ≥ 4`; the case `n = 3` of the printed statement
fails since `T(3,3) = K₃` has mobile general position number `3`): `T(n,3)` is the unique graph with
order `n`, mobile general position number two and maximum size. That is, `T(n,3)` has mobile general
position number two, every graph of order `n` with mobile general position number two has at most as
many edges as `T(n,3)`, and if it has equally many, then it is isomorphic to `T(n,3)`. -/
def Statement : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    mob (SimpleGraph.turanGraph n 3) = 2 ∧
    ∀ G : SimpleGraph (Fin n), mob G = 2 →
      G.edgeSet.ncard ≤ (SimpleGraph.turanGraph n 3).edgeSet.ncard ∧
      (G.edgeSet.ncard = (SimpleGraph.turanGraph n 3).edgeSet.ncard →
        Nonempty (G ≃g SimpleGraph.turanGraph n 3))

section Basic

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

theorem IsGenPos.mono {S S' : Finset V} (h : IsGenPos G S) (hs : S' ⊆ S) : IsGenPos G S' :=
  fun u v p hp => (card_le_card (filter_subset_filter _ hs)).trans (h u v p hp)

/-- positions on a shortest path determine distances. -/
theorem dist_getVert {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ p.length) : G.dist (p.getVert i) (p.getVert j) = j - i := by
  have key : ∀ (k i : ℕ), i + k ≤ p.length →
      ∃ q : G.Walk (p.getVert i) (p.getVert (i + k)), q.length = k := by
    intro k
    induction k with
    | zero => intro i _; exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | succ k ih =>
      intro i hi
      obtain ⟨q, hq⟩ := ih i (by omega)
      have h := p.adj_getVert_succ (i := i + k) (by omega)
      exact ⟨q.concat h, by rw [SimpleGraph.Walk.length_concat, hq]⟩
  obtain ⟨q1, h1⟩ := key i 0 (by omega)
  obtain ⟨q2, h2⟩ := key (j - i) i (by omega)
  obtain ⟨q3, h3⟩ := key (p.length - j) j (by omega)
  have le2 := SimpleGraph.dist_le q2
  rw [show i + (j - i) = j by omega] at le2
  obtain ⟨q2', h2'⟩ : ∃ q : G.Walk (p.getVert i) (p.getVert j), q.length = G.dist _ _ := by
    apply SimpleGraph.Reachable.exists_walk_length_eq_dist
    have := q2.reachable
    rwa [show i + (j - i) = j by omega] at this
  have q1' : ∃ q : G.Walk u (p.getVert i), q.length = i := by
    have := key i 0 (by omega); rwa [zero_add, SimpleGraph.Walk.getVert_zero] at this
  have q3' : ∃ q : G.Walk (p.getVert j) v, q.length = p.length - j := by
    have := key (p.length - j) j (by omega)
    rwa [show j + (p.length - j) = p.length by omega, SimpleGraph.Walk.getVert_length] at this
  obtain ⟨r1, l1⟩ := q1'
  obtain ⟨r3, l3⟩ := q3'
  have := SimpleGraph.dist_le ((r1.append q2').append r3)
  rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append] at this
  omega

theorem genPos_triple {x y z : V} (h1 : G.dist x y + G.dist x z ≠ G.dist y z)
    (h2 : G.dist x y + G.dist y z ≠ G.dist x z) (h3 : G.dist x z + G.dist y z ≠ G.dist x y) :
    IsGenPos G {x, y, z} := by
  intro u v p hp
  by_contra hlt
  have hc : ({x, y, z} : Finset V).card ≤ 3 := card_le_three
  have hf : ({x, y, z} : Finset V).filter (· ∈ p.support) = {x, y, z} :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have hm : ∀ w ∈ ({x, y, z} : Finset V), ∃ i ≤ p.length, p.getVert i = w := by
    intro w hw
    rw [← hf, mem_filter] at hw
    obtain ⟨i, hi, hi'⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 hw.2
    first
    | exact ⟨i, hi', hi⟩
    | exact ⟨i, hi, hi'⟩
  obtain ⟨i, hi, rfl⟩ := hm x (by simp)
  obtain ⟨j, hj, rfl⟩ := hm y (by simp)
  obtain ⟨k, hk, rfl⟩ := hm z (by simp)
  have D : ∀ i j, i ≤ p.length → j ≤ p.length →
      G.dist (p.getVert i) (p.getVert j) = (i - j) + (j - i) := by
    intro i j hi hj
    rcases le_total i j with h | h
    · rw [dist_getVert p hp h hj]; omega
    · rw [SimpleGraph.dist_comm, dist_getVert p hp h hi]; omega
  rw [D i j hi hj, D i k hi hk, D j k hj hk] at h1 h2 h3
  omega

/-- an induced path on three vertices is not in general position. -/
theorem not_genPos_path {x y z : V} {S : Finset V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxz : x ≠ z) (xy : G.Adj x y) (yz : G.Adj y z) (nxz : ¬ G.Adj x z) : ¬ IsGenPos G S := by
  intro h
  let p : G.Walk x z := .cons xy (.cons yz .nil)
  have hp : p.length = G.dist x z := by
    have h1 : G.dist x z ≤ 2 := SimpleGraph.dist_le p
    have h0 : G.dist x z ≠ 0 := SimpleGraph.dist_ne_zero_iff_ne_and_reachable.2 ⟨hxz, p.reachable⟩
    have h2 : G.dist x z ≠ 1 := fun h => nxz (SimpleGraph.dist_eq_one_iff_adj.1 h)
    change 2 = _
    omega
  have h3 := h x z p hp
  have hs : ({x, y, z} : Finset V) ⊆ S.filter (· ∈ p.support) := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rw [mem_filter]
    rcases hw with rfl | rfl | rfl <;> simp [p, *]
  have h4 := card_le_card hs
  rw [card_eq_three.2 ⟨x, y, z, xy.ne, hxz, yz.ne, rfl⟩] at h4
  omega

theorem LegalMove.symm {S S' : Finset V} (h : LegalMove G S S') : LegalMove G S' S := by
  obtain ⟨h1, h2, u, hu, u', hu', ha, rfl⟩ := h
  have hne : u ≠ u' := fun h => hu' (h ▸ hu)
  refine ⟨h2, h1, u', mem_insert_self _ _, u, ?_, ha.symm, ?_⟩
  · simp [hne]
  · rw [erase_insert (by simp [hu']), insert_erase hu]

/-- Lemma 2.4 of the paper: it is enough that every single vertex can be reached. -/
theorem isMobile_of_reach [Fintype V] {S : Finset V} (h : IsGenPos G S)
    (hr : ∀ v, ∃ S', Relation.ReflTransGen (LegalMove G) S S' ∧ v ∈ S') : IsMobile G S := by
  refine ⟨h, ?_⟩
  have key : ∀ A : Finset V, ∃ l : List (Finset V), List.IsChain (LegalMove G) (S :: l) ∧
      ∀ v ∈ A, ∃ S' ∈ S :: l, v ∈ S' := by
    intro A
    induction A using Finset.induction_on with
    | empty => exact ⟨[], .singleton _, by simp⟩
    | insert a A _ ih =>
      obtain ⟨l, hl, hA⟩ := ih
      obtain ⟨S', hS', ha⟩ := hr a
      -- from the last configuration back to `S`
      have back : ∀ (l : List (Finset V)) (S : Finset V), List.IsChain (LegalMove G) (S :: l) →
          Relation.ReflTransGen (LegalMove G) ((S :: l).getLast (List.cons_ne_nil _ _)) S := by
        intro l
        induction l with
        | nil => intro S _; exact .refl
        | cons B l ih =>
          intro S hS
          rw [List.isChain_cons_cons] at hS
          rw [List.getLast_cons (List.cons_ne_nil _ _)]
          exact (ih B hS.2).tail hS.1.symm
      obtain ⟨m, hm, hm'⟩ := List.exists_isChain_cons_of_relationReflTransGen
        ((back l S hl).trans hS')
      refine ⟨l ++ m, ?_, ?_⟩
      · rw [← List.cons_append]
        refine List.IsChain.append hl ?_ ?_
        · exact hm.tail
        · intro x hx y hy
          rw [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _)] at hx
          simp only [Option.mem_def, Option.some.injEq] at hx
          cases m with
          | nil => simp at hy
          | cons b m =>
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
            rw [List.isChain_cons_cons] at hm
            rw [← hx, ← hy]; exact hm.1
      · intro v hv
        rcases mem_insert.1 hv with rfl | hv
        · refine ⟨S', ?_, ha⟩
          have hmem : S' ∈ (S :: l).getLast (List.cons_ne_nil _ _) :: m := by
            rw [← hm']; exact List.getLast_mem _
          rcases List.mem_cons.1 hmem with h | h
          · rw [h, ← List.cons_append]
            exact List.mem_append_left _ (List.getLast_mem _)
          · rw [← List.cons_append]; exact List.mem_append_right _ h
        · obtain ⟨B, hB, hvB⟩ := hA v hv
          refine ⟨B, ?_, hvB⟩
          rw [← List.cons_append]; exact List.mem_append_left _ hB
  obtain ⟨l, hl, hA⟩ := key univ
  exact ⟨l, hl, fun v => hA v (mem_univ v)⟩

theorem bdd [Fintype V] : BddAbove {k | ∃ S : Finset V, S.card = k ∧ IsMobile G S} :=
  ⟨Fintype.card V, by rintro k ⟨S, rfl, -⟩; exact card_le_univ S⟩

theorem le_mob [Fintype V] {S : Finset V} (h : IsMobile G S) : S.card ≤ mob G :=
  le_csSup bdd ⟨S, rfl, h⟩

/-- three robots starting in a `K₄` of a graph with `mob G = 2` leave some vertex unvisited. -/
theorem exists_sys [Fintype V] (hc : G.Connected) (hm : mob G = 2) {a b c d : V}
    (ab : G.Adj a b) (ac : G.Adj a c) (ad : G.Adj a d) (bc : G.Adj b c) (bd : G.Adj b d)
    (cd : G.Adj c d) : ∃ v T, Sys G v T ∧ Good G T a b c d := by
  have hg : IsGenPos G {a, b, c} := by
    apply genPos_triple <;> rw [d1 ab, d1 ac, d1 bc] <;> omega
  have hcard : ({a, b, c} : Finset V).card = 3 := card_eq_three.2 ⟨a, b, c, ab.ne, ac.ne, bc.ne, rfl⟩
  have : ∃ v, ∀ S', Relation.ReflTransGen (LegalMove G) {a, b, c} S' → v ∉ S' := by
    by_contra hcon
    push Not at hcon
    have := le_mob (isMobile_of_reach hg hcon)
    omega
  obtain ⟨v, hv⟩ := this
  let T : V → V → V → Prop := fun x y z =>
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ IsGenPos G {x, y, z} ∧
      Relation.ReflTransGen (LegalMove G) {a, b, c} {x, y, z}
  refine ⟨v, T, ⟨?_, ?_, ?_, ?_⟩, ⟨ab, ac, ad, bc, bd, cd, ab.ne, ac.ne, bc.ne, hg, .refl⟩⟩
  · rintro x y z ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1.symm, h3, h2, ?_, ?_⟩ <;> rwa [Finset.insert_comm]
  · rintro x y z ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h2, h1, h3.symm, ?_, ?_⟩ <;> rwa [Finset.pair_comm]
  · rintro x y z x' ⟨h1, h2, h3, h4, h5⟩ hadj e1 e2 e3 e4 e5
    have n1 : x' ≠ y := by rintro rfl; simp at e1
    have n2 : x' ≠ z := by rintro rfl; simp at e2
    have hg' : IsGenPos G {x', y, z} := by
      apply genPos_triple <;>
      rw [SimpleGraph.dist_comm (u := x') (v := y), SimpleGraph.dist_comm (u := x') (v := z)] <;>
      omega
    refine ⟨n1, n2, h3, hg', h5.tail ⟨h4, hg', x, by simp, x', ?_, hadj, ?_⟩⟩
    · simp [n1, n2, hadj.ne']
    · rw [erase_insert (by simp [h1, h2])]
  · rintro x y z ⟨-, -, -, -, h5⟩ rfl
    exact hv _ h5 (by simp)

/-- Every component contains one or two robots. -/
def Spread (G : SimpleGraph V) (S : Finset V) : Prop :=
  (∀ v, ∃ x ∈ S, G.Reachable x v) ∧
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.Reachable x y → G.Reachable y z → x = y ∨ x = z ∨ y = z

theorem Spread.genPos {S : Finset V} (h : Spread G S) : IsGenPos G S := by
  intro u v p _
  by_contra hlt
  obtain ⟨x, hx, y, hy, z, hz, h1, h2, h3⟩ := two_lt_card.1 (not_le.1 hlt)
  simp only [mem_filter] at hx hy hz
  have r : ∀ w ∈ p.support, G.Reachable u w := fun w hw => (p.takeUntil w hw).reachable
  rcases h.2 x hx.1 y hy.1 z hz.1 ((r x hx.2).symm.trans (r y hy.2))
    ((r y hy.2).symm.trans (r z hz.2)) with h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h

theorem Spread.move {S : Finset V} (h : Spread G S) {x x' : V} (hx : x ∈ S) (hx' : x' ∉ S)
    (ha : G.Adj x x') : Spread G (insert x' (S.erase x)) := by
  constructor
  · intro v
    obtain ⟨y, hy, hr⟩ := h.1 v
    by_cases hyx : y = x
    · subst hyx
      exact ⟨x', mem_insert_self _ _, ha.symm.reachable.trans hr⟩
    · exact ⟨y, mem_insert_of_mem (mem_erase.2 ⟨hyx, hy⟩), hr⟩
  · -- pull back along `x' ↦ x`
    let f : V → V := fun w => if w = x' then x else w
    have f1 : ∀ w ∈ insert x' (S.erase x), f w ∈ S ∧ G.Reachable (f w) w := by
      intro w hw
      by_cases hwx : w = x'
      · simp only [f, hwx, ite_true]; exact ⟨hx, ha.reachable⟩
      · simp only [f, hwx, ite_false]
        exact ⟨(mem_erase.1 ((mem_insert.1 hw).resolve_left hwx)).2, .refl _⟩
    have f2 : ∀ w ∈ insert x' (S.erase x), ∀ y ∈ insert x' (S.erase x), f w = f y → w = y := by
      intro w hw y hy hwy
      by_cases h1 : w = x' <;> by_cases h2 : y = x'
      · rw [h1, h2]
      · simp only [f, h1, h2, ite_true, ite_false] at hwy
        exact absurd hwy.symm (mem_erase.1 ((mem_insert.1 hy).resolve_left h2)).1
      · simp only [f, h1, h2, ite_true, ite_false] at hwy
        exact absurd hwy (mem_erase.1 ((mem_insert.1 hw).resolve_left h1)).1
      · simpa only [f, h1, h2, ite_false] using hwy
    intro u hu y hy z hz h1 h2
    have := h.2 _ (f1 u hu).1 _ (f1 y hy).1 _ (f1 z hz).1
      ((f1 u hu).2.trans (h1.trans (f1 y hy).2.symm))
      ((f1 y hy).2.trans (h2.trans (f1 z hz).2.symm))
    rcases this with h | h | h
    · exact Or.inl (f2 _ hu _ hy h)
    · exact Or.inr (Or.inl (f2 _ hu _ hz h))
    · exact Or.inr (Or.inr (f2 _ hy _ hz h))

theorem Spread.isMobile [Fintype V] {S : Finset V} (h : Spread G S) : IsMobile G S := by
  refine isMobile_of_reach h.genPos fun v => ?_
  obtain ⟨x, hx, ⟨p⟩⟩ := h.1 v
  have key : ∀ (x v : V) (p : G.Walk x v) (S : Finset V), Spread G S → x ∈ S →
      ∃ S', Relation.ReflTransGen (LegalMove G) S S' ∧ v ∈ S' := by
    intro x v p
    induction p with
    | nil => intro S _ hx; exact ⟨S, .refl, hx⟩
    | @cons a b c hab q ih =>
      intro S hS ha
      by_cases hb : b ∈ S
      · exact ih S hS hb
      · have hS' := hS.move ha hb hab
        obtain ⟨S', h1, h2⟩ := ih _ hS' (mem_insert_self _ _)
        exact ⟨S', .head ⟨hS.genPos, hS'.genPos, a, ha, b, hb, hab, rfl⟩ h1, h2⟩
  exact key x v p S h hx

/-- With an edge there are at least two robots, and three if the graph is disconnected. -/
theorem two_le_mob [Fintype V] {a b : V} (hab : G.Adj a b) :
    2 ≤ mob G ∧ (¬ G.Connected → 3 ≤ mob G) := by
  classical
  let f : V → V := fun v => (G.connectedComponentMk v).out
  have hf : ∀ v, G.Reachable (f v) v := fun v =>
    SimpleGraph.ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk v))
  have hfe : ∀ {x y}, G.Reachable x y → f x = f y := fun {x y} h => by
    simp only [f, SimpleGraph.ConnectedComponent.sound h]
  -- an end of the edge that is not a representative
  obtain ⟨e, he⟩ : ∃ e, f e ≠ e := by
    by_contra hcon
    push Not at hcon
    exact hab.ne (by rw [← hcon a, ← hcon b, hfe hab.reachable])
  have hidem : ∀ x, f (f x) = f x := fun x => hfe (hf x)
  have he' : e ∉ univ.image f := by
    intro h
    obtain ⟨x, -, hx⟩ := mem_image.1 h
    exact he (by rw [← hx, hidem])
  let S := insert e (univ.image f)
  have hS : Spread G S := by
    constructor
    · intro v
      exact ⟨f v, mem_insert_of_mem (mem_image_of_mem f (mem_univ v)), hf v⟩
    · intro x hx y hy z hz h1 h2
      have hh : ∀ w ∈ S, w = e ∨ f w = w := by
        intro w hw
        rcases mem_insert.1 hw with h | h
        · exact Or.inl h
        · obtain ⟨x, -, rfl⟩ := mem_image.1 h
          exact Or.inr (hidem x)
      have e1 := hfe h1
      have e2 := hfe h2
      rcases hh x hx with h | h <;> rcases hh y hy with h' | h' <;> rcases hh z hz with h'' | h''
      · exact Or.inl (h.trans h'.symm)
      · exact Or.inl (h.trans h'.symm)
      · exact Or.inr (Or.inl (h.trans h''.symm))
      · exact Or.inr (Or.inr (by rw [← h', ← h'', e2]))
      · exact Or.inr (Or.inr (h'.trans h''.symm))
      · exact Or.inr (Or.inl (by rw [← h, ← h'', e1, e2]))
      · exact Or.inl (by rw [← h, ← h', e1])
      · exact Or.inl (by rw [← h, ← h', e1])
  have hc : S.card = (univ.image f).card + 1 := card_insert_of_notMem he'
  have hle := le_mob hS.isMobile
  constructor
  · have : 0 < (univ.image f).card := card_pos.2 ⟨f a, mem_image_of_mem f (mem_univ a)⟩
    omega
  · intro hn
    have : ∃ x y, ¬ G.Reachable x y := by
      by_contra hcon
      push Not at hcon
      exact hn ((SimpleGraph.connected_iff _).2 ⟨fun x y => hcon x y, ⟨a⟩⟩)
    obtain ⟨x, y, hxy⟩ := this
    have : 1 < (univ.image f).card := one_lt_card.2
      ⟨f x, mem_image_of_mem f (mem_univ x), f y, mem_image_of_mem f (mem_univ y), fun h =>
        hxy ((hf x).symm.trans (h ▸ hf y))⟩
    omega

end Basic
