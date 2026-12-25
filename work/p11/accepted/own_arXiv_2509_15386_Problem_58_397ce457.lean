import Mathlib

namespace Swarm

/-- `S` is a dominating set of `G`: every vertex outside `S` has a neighbour in `S`. -/
def IsDominating {W : Type} (G : SimpleGraph W) (S : Set W) : Prop :=
  ∀ v, v ∉ S → ∃ u ∈ S, G.Adj v u

/-- `S` is a global dominating set of `G`: it dominates both `G` and its complement. -/
def IsGlobalDominating {W : Type} (G : SimpleGraph W) (S : Set W) : Prop :=
  IsDominating G S ∧ IsDominating Gᶜ S

/-- Definition 1 of the paper: two disjoint sets form a global coalition if neither of them is a
global dominating set but their union is. -/
def IsGlobalCoalition {W : Type} (G : SimpleGraph W) (A B : Set W) : Prop :=
  Disjoint A B ∧ ¬ IsGlobalDominating G A ∧ ¬ IsGlobalDominating G B ∧
    IsGlobalDominating G (A ∪ B)

/-- Definition 2 of the paper: a global coalition partition (gc-partition) is a partition of the
vertex set (into nonempty classes) in which no class is a global dominating set and every class
forms a global coalition with another class. -/
def IsGCPartition {W : Type} (G : SimpleGraph W) (c : Set (Set W)) : Prop :=
  Setoid.IsPartition c ∧
    ∀ A ∈ c, ¬ IsGlobalDominating G A ∧ ∃ B ∈ c, B ≠ A ∧ IsGlobalCoalition G A B

/-- The global coalition graph `GCG(G, c)`: its vertices are the classes of `c`, and two classes
are adjacent iff they form a global coalition. -/
def gcGraph {W : Type} (G : SimpleGraph W) (c : Set (Set W)) : SimpleGraph c where
  Adj A B := IsGlobalCoalition G A.1 B.1
  symm := ⟨fun A B h => ⟨h.1.symm, h.2.2.1, h.2.1, by rw [Set.union_comm]; exact h.2.2.2⟩⟩
  loopless := ⟨fun A h => h.2.1 (by simpa using h.2.2.2)⟩

/-- Classification of the global coalition graphs, completing the answer to Problem 58 of "Global
coalitions in graphs" (arXiv:2509.15386), which asks whether every graph is realisable as a global
coalition graph. The literal question has the answer no because of isolated vertices; this was
formalised earlier in the-omega-institute/trureturing (issue 23084), which leaves graphs without
isolated vertices open. By definition every class of a gc-partition
has a partner, and the graphs `G` of the paper have at least two vertices, so a global coalition
graph has at least two vertices and no isolated vertex. The statement is that these are the only
restrictions: a finite graph `H` is isomorphic to `GCG(G, c)` for some finite graph `G` with at
least two vertices and some gc-partition `c` of `G` if and only if `H` has at least two vertices
and no isolated vertex. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] (H : SimpleGraph V),
    (∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W) (c : Set (Set W)),
        2 ≤ Fintype.card W ∧ IsGCPartition G c ∧ Nonempty (gcGraph G c ≃g H)) ↔
      (2 ≤ Fintype.card V ∧ ∀ v, ∃ w, H.Adj v w)

/-- Adjacency inside one copy of the host graph. The vertices are `inl a` for `a` a vertex of `H`,
forming a clique, and `inr (i, j)` for every ordered pair of non-adjacent, possibly equal,
vertices of `H`; the latter is adjacent to exactly the `inl a` with `a ≠ i, j`. -/
def baseAdj {V : Type} (H : SimpleGraph V) :
    V ⊕ {p : V × V // ¬ H.Adj p.1 p.2} → V ⊕ {p : V × V // ¬ H.Adj p.1 p.2} → Prop
  | .inl a, .inl b => a ≠ b
  | .inl a, .inr p => a ≠ p.1.1 ∧ a ≠ p.1.2
  | .inr p, .inl a => a ≠ p.1.1 ∧ a ≠ p.1.2
  | .inr _, .inr _ => False

/-- The host graph: two disjoint copies of the graph `baseAdj H`. -/
def host {V : Type} (H : SimpleGraph V) :
    SimpleGraph ((V ⊕ {p : V × V // ¬ H.Adj p.1 p.2}) × Bool) where
  Adj x y := x.2 = y.2 ∧ baseAdj H x.1 y.1
  symm := ⟨by
    rintro ⟨x | x, s⟩ ⟨y | y, t⟩ ⟨h, h'⟩
    · exact ⟨h.symm, Ne.symm h'⟩
    · exact ⟨h.symm, h'⟩
    · exact ⟨h.symm, h'⟩
    · exact h'.elim⟩
  loopless := ⟨by
    rintro ⟨x | x, s⟩ ⟨_, h'⟩
    · exact h' rfl
    · exact h'⟩

/-- The class of a vertex of the host graph, given the choice `f` for the vertices `inr p`. -/
def cls {V : Type} {H : SimpleGraph V} (f : {p : V × V // ¬ H.Adj p.1 p.2} → V)
    (x : (V ⊕ {p : V × V // ¬ H.Adj p.1 p.2}) × Bool) : V :=
  Sum.elim id f x.1

lemma gd_iff {V : Type} [Nonempty V] {H : SimpleGraph V}
    (f : {p : V × V // ¬ H.Adj p.1 p.2} → V)
    (hf : ∀ p, f p ≠ p.1.1 ∧ f p ≠ p.1.2) (T : Set V) :
    IsGlobalDominating (host H) (cls f ⁻¹' T) ↔
      ∀ i j, ¬ H.Adj i j → ∃ l ∈ T, l ≠ i ∧ l ≠ j := by
  constructor
  · rintro ⟨h, -⟩ i j hij
    by_cases hw : f ⟨(i, j), hij⟩ ∈ T
    · exact ⟨_, hw, hf ⟨(i, j), hij⟩⟩
    · obtain ⟨⟨u | u, s⟩, hu, -, h2⟩ := h (Sum.inr ⟨(i, j), hij⟩, true) hw
      · exact ⟨u, hu, h2⟩
      · exact h2.elim
  · intro h
    obtain ⟨i⟩ := ‹Nonempty V›
    obtain ⟨l, hl, -⟩ := h i i (H.loopless.irrefl i)
    constructor
    · rintro ⟨x | p, s⟩ hx
      · refine ⟨(Sum.inl l, s), hl, rfl, ?_⟩
        rintro rfl
        exact hx hl
      · obtain ⟨m, hm, h1⟩ := h p.1.1 p.1.2 p.2
        exact ⟨(Sum.inl m, s), hm, rfl, h1⟩
    · rintro ⟨x, s⟩ hx
      refine ⟨(Sum.inl l, !s), hl, ?_⟩
      rw [SimpleGraph.compl_adj]
      constructor
      · intro e
        have := congrArg Prod.snd e
        simp at this
      · rintro ⟨e, -⟩
        simp at e

lemma not_gd_single {V : Type} [Nonempty V] {H : SimpleGraph V}
    (f : {p : V × V // ¬ H.Adj p.1 p.2} → V)
    (hf : ∀ p, f p ≠ p.1.1 ∧ f p ≠ p.1.2) (a : V) :
    ¬ IsGlobalDominating (host H) (cls f ⁻¹' {a}) := by
  rw [gd_iff f hf]
  intro h
  obtain ⟨l, hl, h1, -⟩ := h a a (H.loopless.irrefl a)
  exact h1 hl

lemma coalition_iff {V : Type} [Nonempty V] {H : SimpleGraph V}
    (f : {p : V × V // ¬ H.Adj p.1 p.2} → V)
    (hf : ∀ p, f p ≠ p.1.1 ∧ f p ≠ p.1.2) (a b : V) :
    IsGlobalCoalition (host H) (cls f ⁻¹' {a}) (cls f ⁻¹' {b}) ↔ H.Adj a b := by
  unfold IsGlobalCoalition
  rw [← Set.preimage_union, gd_iff f hf ({a} ∪ {b})]
  constructor
  · rintro ⟨-, -, -, h⟩
    by_contra hab
    obtain ⟨l, hl, h1, h2⟩ := h a b hab
    rcases hl with hl | hl
    · exact h1 hl
    · exact h2 hl
  · intro hab
    refine ⟨?_, not_gd_single f hf a, not_gd_single f hf b, ?_⟩
    · refine Disjoint.preimage _ ?_
      simpa using hab.ne
    · intro i j hij
      by_contra hcon
      push Not at hcon
      have ha := hcon a (Or.inl rfl)
      have hb := hcon b (Or.inr rfl)
      by_cases hai : a = i
      · have hbj : b = j := hb (fun e => hab.ne (hai.trans e.symm))
        exact hij (hai ▸ hbj ▸ hab)
      · have haj : a = j := ha hai
        by_cases hbi : b = i
        · exact hij (hbi ▸ haj ▸ hab.symm)
        · exact hab.ne (haj.trans (hb hbi).symm)

theorem solution : Statement := by
  intro V _ H
  constructor
  · rintro ⟨W, _, G, c, hW, ⟨hc, hp⟩, ⟨e⟩⟩
    have hiso : ∀ v, ∃ w, H.Adj v w := by
      intro v
      obtain ⟨-, B, hB, -, hAB⟩ := hp (e.symm v).1 (e.symm v).2
      refine ⟨e ⟨B, hB⟩, ?_⟩
      have h : (gcGraph G c).Adj (e.symm v) ⟨B, hB⟩ := hAB
      simpa using e.map_adj_iff.2 h
    refine ⟨?_, hiso⟩
    have : Nonempty W := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨x⟩ := this
    obtain ⟨A, ⟨hA, -⟩, -⟩ := hc.2 x
    obtain ⟨w, hw⟩ := hiso (e ⟨A, hA⟩)
    exact Fintype.one_lt_card_iff.2 ⟨_, _, hw.ne⟩
  · rintro ⟨hV, hiso⟩
    classical
    have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    have hex : ∀ p : {p : V × V // ¬ H.Adj p.1 p.2}, ∃ l, l ≠ p.1.1 ∧ l ≠ p.1.2 := by
      rintro ⟨⟨i, j⟩, hij⟩
      obtain ⟨l, hl⟩ := hiso i
      exact ⟨l, hl.ne.symm, fun e => hij (e ▸ hl)⟩
    choose f hf using hex
    let F : V → Set ((V ⊕ {p : V × V // ¬ H.Adj p.1 p.2}) × Bool) := fun a => cls f ⁻¹' {a}
    have hmem : ∀ a, ((Sum.inl a, true) : (V ⊕ {p : V × V // ¬ H.Adj p.1 p.2}) × Bool) ∈ F a :=
      fun a => rfl
    have hF : Function.Injective F := by
      intro a b hab
      have h := hmem a
      rw [hab] at h
      exact h
    refine ⟨_, inferInstance, host H, Set.range F, ?_, ⟨⟨?_, ?_⟩, ?_⟩, ⟨?_⟩⟩
    · obtain ⟨a⟩ := hne
      exact Fintype.one_lt_card_iff.2 ⟨(Sum.inl a, true), (Sum.inl a, false), by simp⟩
    · rintro ⟨a, ha⟩
      have h := hmem a
      rw [ha] at h
      exact h
    · intro x
      refine ⟨F (cls f x), ⟨⟨_, rfl⟩, rfl⟩, ?_⟩
      rintro _ ⟨⟨a, rfl⟩, h⟩
      have h' : cls f x = a := h
      rw [h']
    · rintro _ ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := hiso a
      exact ⟨not_gd_single f hf a, F b, ⟨b, rfl⟩, fun h => hb.ne (hF h).symm,
        (coalition_iff f hf a b).2 hb⟩
    · exact (RelIso.mk (Equiv.ofInjective F hF) (by
        intro a b
        exact coalition_iff f hf a b) : H ≃g gcGraph (host H) (Set.range F)).symm

/-- The literal question "is every graph a global coalition graph?" has a negative answer for a
trivial reason: the one-vertex graph is not one. (For graphs with at least two vertices the
negative answer, via the edgeless graph, is due to the-omega-institute/trureturing, issue 23084.) -/
theorem not_every_graph : ¬ ∀ (V : Type) [Fintype V] (H : SimpleGraph V),
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W) (c : Set (Set W)),
      2 ≤ Fintype.card W ∧ IsGCPartition G c ∧ Nonempty (gcGraph G c ≃g H) := by
  intro h
  have := ((solution Unit ⊥).1 (h Unit ⊥)).1
  simp at this

end Swarm
