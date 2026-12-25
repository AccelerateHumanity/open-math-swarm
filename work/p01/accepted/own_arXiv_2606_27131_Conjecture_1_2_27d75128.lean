import Mathlib

namespace Swarm

open SimpleGraph

/-! ### Definitions (all graphs are finite and simple) -/

/-- The degree of a vertex: the number of its neighbours. -/
noncomputable def deg {V : Type} (G : SimpleGraph V) (v : V) : ℕ := (G.neighborSet v).ncard

/-- The chromatic index `χ'(G)`: the least number of colours in a proper edge colouring, that is,
the chromatic number of the line graph. -/
noncomputable def chromaticIndex {V : Type} (G : SimpleGraph V) : ℕ∞ := G.lineGraph.chromaticNumber

/-- `G` has maximum degree `3`. -/
def MaxDegThree {V : Type} (G : SimpleGraph V) : Prop := (∀ v, deg G v ≤ 3) ∧ ∃ v, deg G v = 3

/-- `G` is (edge-chromatic) `3`-critical: it is connected, has maximum degree `3`, `χ'(G) = 4`, and
`χ'(G - e) = 3` for every edge `e`. -/
structure IsThreeCritical {V : Type} (G : SimpleGraph V) : Prop where
  connected : G.Connected
  maxDeg : MaxDegThree G
  classTwo : chromaticIndex G = 4
  critical : ∀ e ∈ G.edgeSet, chromaticIndex (G.deleteEdges {e}) = 3

/-- A subgraph `H` is `3`-overfull if `|E(H)| > 3 ⌊|V(H)| / 2⌋`. -/
def IsOverfull {V : Type} {G : SimpleGraph V} (H : G.Subgraph) : Prop :=
  3 * (H.verts.ncard / 2) < H.edgeSet.ncard

/-- A nontrivial `3`-critical graph: one without a `3`-overfull subgraph. -/
def IsNontrivialCritical {V : Type} (G : SimpleGraph V) : Prop :=
  IsThreeCritical G ∧ ∀ H : G.Subgraph, ¬ IsOverfull H

/-- The connected component `C` contains a cycle. -/
def HasCycle {V : Type} {G : SimpleGraph V} (C : G.ConnectedComponent) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ G.connectedComponentMk v = C

/-- `G` is cyclically `k`-edge-connected: for every edge set `F` of size less than `k`, at most one
component of `G - F` contains a cycle. -/
def CyclicallyEdgeConnected {V : Type} (k : ℕ) (G : SimpleGraph V) : Prop :=
  ∀ F : Finset (Sym2 V), (F : Set (Sym2 V)) ⊆ G.edgeSet → F.card < k →
    ∀ C D : (G.deleteEdges (F : Set (Sym2 V))).ConnectedComponent, HasCycle C → HasCycle D → C = D

/-- A snark: a cubic class 2 graph that has no triangle and is cyclically `4`-edge-connected. -/
structure IsSnark {V : Type} (G : SimpleGraph V) : Prop where
  cubic : ∀ v, deg G v = 3
  classTwo : chromaticIndex G = 4
  triangleFree : G.CliqueFree 3
  cyclic : CyclicallyEdgeConnected 4 G

/-- The vertex-blowup of `H` at `x`: the vertex `x` is replaced by a triangle (the vertices
`Sum.inr i`), and every neighbour `w` of `x` is joined to the triangle vertex `σ w`, where `σ` is
injective. -/
def blowup {W : Type} (H : SimpleGraph W) (x : W) (σ : H.neighborSet x ↪ Fin 3) :
    SimpleGraph ({w : W // w ≠ x} ⊕ Fin 3) where
  Adj
    | .inl a, .inl b => H.Adj a b
    | .inl a, .inr i => ∃ h : H.Adj x a, σ ⟨a, h⟩ = i
    | .inr i, .inl a => ∃ h : H.Adj x a, σ ⟨a, h⟩ = i
    | .inr i, .inr j => i ≠ j
  symm := ⟨by
    rintro (a | i) (b | j) h
    · exact H.adj_symm h
    · exact h
    · exact h
    · exact Ne.symm h⟩
  loopless := ⟨by
    rintro (a | i) h
    · exact H.loopless.irrefl _ h
    · exact h rfl⟩

/-- The Hajós-join of disjoint graphs `G₁`, `G₂` with respect to `u₁v₁` and `u₂v₂`: delete both edges,
identify `u₁` with `u₂` (here `u₂` is dropped and `u₁` takes over its neighbours), and add the edge
`v₁v₂`. -/
def hajosJoin {V₁ V₂ : Type} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u₁ v₁ : V₁) (u₂ v₂ : V₂) :
    SimpleGraph (V₁ ⊕ {w : V₂ // w ≠ u₂}) where
  Adj
    | .inl a, .inl b => G₁.Adj a b ∧ s(a, b) ≠ s(u₁, v₁)
    | .inr a, .inr b => G₂.Adj a b
    | .inl a, .inr b => (a = u₁ ∧ G₂.Adj u₂ b ∧ b.1 ≠ v₂) ∨ (a = v₁ ∧ b.1 = v₂)
    | .inr b, .inl a => (a = u₁ ∧ G₂.Adj u₂ b ∧ b.1 ≠ v₂) ∨ (a = v₁ ∧ b.1 = v₂)
  symm := ⟨by
    rintro (a | i) (b | j) h
    · exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
    · exact h
    · exact h
    · exact G₂.adj_symm h⟩
  loopless := ⟨by
    rintro (a | i) h
    · exact G₁.loopless.irrefl _ h.1
    · exact G₂.loopless.irrefl _ h⟩

/-- `H` can be inserted in a Meredith-type extension (for `Δ = 3`): it is connected, has maximum
degree `3`, exactly three vertices of degree `2` (the connector vertices), and all its other vertices
have degree `3`. -/
structure IsInsertable {W : Type} (H : SimpleGraph W) : Prop where
  connected : H.Connected
  maxDeg : MaxDegThree H
  connectors : {w | deg H w = 2}.ncard = 3
  others : ∀ w, deg H w ≠ 2 → deg H w = 3

/-- The Meredith-type extension of `G` through `H` at `y`: delete `y` and join the connector vertices
of `H` (those of degree `2`) to the neighbours of `y` by the perfect matching `σ`. -/
def meredith {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) (y : V)
    (σ : {w : W // deg H w = 2} ≃ G.neighborSet y) : SimpleGraph ({v : V // v ≠ y} ⊕ W) where
  Adj
    | .inl a, .inl b => G.Adj a b
    | .inr a, .inr b => H.Adj a b
    | .inl a, .inr w => ∃ h : deg H w = 2, (σ ⟨w, h⟩ : V) = a
    | .inr w, .inl a => ∃ h : deg H w = 2, (σ ⟨w, h⟩ : V) = a
  symm := ⟨by
    rintro (a | i) (b | j) h
    · exact G.adj_symm h
    · exact h
    · exact h
    · exact H.adj_symm h⟩
  loopless := ⟨by
    rintro (a | i) h
    · exact G.loopless.irrefl _ h
    · exact H.loopless.irrefl _ h⟩

/-- `G` is obtained from a smaller `3`-critical graph by a vertex-blowup. -/
def FromBlowup {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W) (x : W) (σ : H.neighborSet x ↪ Fin 3),
    IsThreeCritical H ∧ Nat.card W < Nat.card V ∧ Nonempty (G ≃g blowup H x σ)

/-- `G` is obtained from two smaller `3`-critical graphs by a Hajós-join. -/
def FromHajosJoin {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (V₁ V₂ : Type) (_ : Finite V₁) (_ : Finite V₂) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u₁ v₁ : V₁) (u₂ v₂ : V₂), IsThreeCritical G₁ ∧ IsThreeCritical G₂ ∧
    Nat.card V₁ < Nat.card V ∧ Nat.card V₂ < Nat.card V ∧ G₁.Adj u₁ v₁ ∧ G₂.Adj u₂ v₂ ∧
    Nonempty (G ≃g hajosJoin G₁ G₂ u₁ v₁ u₂ v₂)

/-- `G` is obtained from a smaller `3`-critical graph by a Meredith-type extension at a vertex of
degree `3`. -/
def FromMeredith {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (V' W : Type) (_ : Finite V') (_ : Finite W) (G' : SimpleGraph V') (H : SimpleGraph W) (y : V')
    (σ : {w : W // deg H w = 2} ≃ G'.neighborSet y), IsThreeCritical G' ∧ IsInsertable H ∧
    deg G' y = 3 ∧ Nat.card V' < Nat.card V ∧ Nonempty (G ≃g meredith G' H y σ)

/-- `G` is obtained from a snark by deleting exactly one vertex (and nothing else). -/
def IsSnarkMinusVertex {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (W : Type) (_ : Finite W) (S : SimpleGraph W) (v : W),
    IsSnark S ∧ Nonempty (G ≃g S.induce {w | w ≠ v})

/-- `G` is obtained from a snark by deleting exactly two independent edges (edges without a common
end). -/
def IsSnarkMinusTwoEdges {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (W : Type) (_ : Finite W) (S : SimpleGraph W) (e f : Sym2 W),
    IsSnark S ∧ e ∈ S.edgeSet ∧ f ∈ S.edgeSet ∧ (∀ w, w ∈ e → w ∉ f) ∧
    Nonempty (G ≃g S.deleteEdges {e, f})

/-- arXiv:2606.27131, Conjecture 1.2: let `G` be a nontrivial `3`-critical graph that is not obtained
from smaller `3`-critical graphs by a vertex-blowup, a Hajós-join, or a Meredith-type extension. If
`|V(G)|` is odd, then `G` is obtained from a snark by deleting exactly one vertex; if `|V(G)|` is
even, then `G` is obtained from a snark by deleting exactly two independent edges. -/
def Statement : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), IsNontrivialCritical G →
    ¬ FromBlowup G → ¬ FromHajosJoin G → ¬ FromMeredith G →
    (Odd (Nat.card V) → IsSnarkMinusVertex G) ∧ (Even (Nat.card V) → IsSnarkMinusTwoEdges G)

/-! ### Two exhaustive searches and their correctness -/

/-- Backtracking search for a colouring with `3` colours; `true` means that there is none. The entry
`p` for an object lists how many steps back the earlier objects in conflict with it are. -/
def cs : List (List ℕ) → List ℕ → Bool
  | [], _ => false
  | p :: ps, l => [0, 1, 2].all fun c => (p.any fun j => Nat.beq (l.getD j 9) c) || cs ps (c :: l)

/-- `f` is a proper colouring of the objects `n, n+1, ...` described by the list. -/
def good (f : ℕ → ℕ) : List (List ℕ) → ℕ → List ℕ → Prop
  | [], _, _ => True
  | p :: ps, n, l => (∀ j ∈ p, l.getD j 9 ≠ f n) ∧ good f ps (n + 1) (f n :: l)

theorem cs_sound (f : ℕ → ℕ) (hf : ∀ i, f i < 3) :
    ∀ ps n l, cs ps l = true → good f ps n l → False
  | [], _, _, h, _ => by simp [cs] at h
  | p :: ps, n, l, h, g => by
    have h1 : f n ∈ [0, 1, 2] := by have := hf n; simp; omega
    have h2 := (List.all_eq_true.1 h) _ h1
    rcases Bool.or_eq_true_iff.1 h2 with h3 | h3
    · obtain ⟨j, hj, h4⟩ := List.any_eq_true.1 h3
      exact g.1 j hj (Nat.eq_of_beq_eq_true h4)
    · exact cs_sound f hf ps (n + 1) _ h3 g.2

/-- Search over all vertex sets with at most `B` boundary edges (a flagged vertex may not be used);
`true` means that all of them have a size accepted by `fin`. -/
def vs (B : ℕ) (fin : ℕ → Bool) : List (List ℕ × Bool) → List Bool → ℕ → ℕ → Bool
  | [], _, _, s => fin s
  | (p, d) :: ps, l, c, s => [true, false].all fun b => (b && d) ||
      (Nat.blt B (c + p.countP fun j => l.getD j false != b) ||
        vs B fin ps (b :: l) (c + p.countP fun j => l.getD j false != b) (s + b.toNat))

/-- The number of boundary edges. -/
def cutc (f : ℕ → Bool) : List (List ℕ × Bool) → ℕ → List Bool → ℕ
  | [], _, _ => 0
  | (p, _) :: ps, n, l => (p.countP fun j => l.getD j false != f n) + cutc f ps (n + 1) (f n :: l)

/-- The size of the vertex set. -/
def szc (f : ℕ → Bool) : List (List ℕ × Bool) → ℕ → ℕ
  | [], _ => 0
  | _ :: ps, n => (f n).toNat + szc f ps (n + 1)

/-- No flagged vertex is used. -/
def unfl (f : ℕ → Bool) : List (List ℕ × Bool) → ℕ → Prop
  | [], _ => True
  | (_, d) :: ps, n => (f n && d) = false ∧ unfl f ps (n + 1)

theorem vs_sound (B : ℕ) (fin : ℕ → Bool) (f : ℕ → Bool) :
    ∀ ps n l c s, vs B fin ps l c s = true → unfl f ps n → c + cutc f ps n l ≤ B →
      fin (s + szc f ps n) = true
  | [], _, _, _, _, h, _, _ => by simpa [vs, szc] using h
  | (p, d) :: ps, n, l, c, s, h, u, g => by
    have h1 : f n ∈ [true, false] := by cases f n <;> simp
    have h2 := (List.all_eq_true.1 h) _ h1
    rw [u.1, Bool.false_or] at h2
    simp only [cutc] at g
    rcases Bool.or_eq_true_iff.1 h2 with h3 | h3
    · rw [Nat.blt_eq] at h3
      omega
    · have := vs_sound B fin f ps (n + 1) _ _ _ h3 u.2 (by omega)
      simpa [szc, Nat.add_assoc] using this

/-! ### The graph -/

/-- First ends of the 35 edges. -/
def eu : Fin 35 → Fin 25 := ![14, 8, 13, 15, 12, 16, 7, 7, 1, 8, 9, 9, 11, 11, 5, 13, 1, 0, 
  2, 5, 3, 3, 2, 0, 4, 10, 22, 23, 21, 19, 18, 20, 20, 17, 17]

/-- Second ends of the 35 edges. -/
def ev : Fin 35 → Fin 25 := ![15, 14, 14, 16, 15, 23, 16, 8, 7, 9, 12, 10, 12, 13, 11, 18, 
  3, 1, 5, 6, 6, 4, 4, 2, 10, 17, 23, 24, 22, 22, 21, 21, 24, 20, 
  19]

/-- Neighbourhoods as bit masks. -/
def mask : Fin 25 → ℕ := ![6, 137, 49, 82, 1036, 2116, 40, 65794, 17024, 5376, 131600, 12320, 
  35328, 280576, 41216, 86016, 8421504, 1573888, 2105344, 4325376, 
  19005440, 5505024, 11010048, 21037056, 9437184]

/-- The counterexample: 25 vertices, 35 edges, girth 5, five vertices of degree 2. -/
def X : SimpleGraph (Fin 25) where
  Adj a b := (mask a).testBit b = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel X.Adj := fun a b => inferInstanceAs (Decidable ((mask a).testBit b = true))

theorem X_edge : ∀ i, X.Adj (eu i) (ev i) := by decide +kernel

theorem X_cover : ∀ a b, X.Adj a b → ∃ i, (eu i = a ∧ ev i = b) ∨ (eu i = b ∧ ev i = a) := by
  decide +kernel

/-- Two edges have a common end. -/
def share (i j : Fin 35) : Prop := eu i = eu j ∨ eu i = ev j ∨ ev i = eu j ∨ ev i = ev j

instance (i j : Fin 35) : Decidable (share i j) := by unfold share; infer_instance

/-- The edge with number `i`. -/
def ed (i : Fin 35) : Sym2 (Fin 25) := s(eu i, ev i)

theorem ed_mem (i : Fin 35) : ed i ∈ X.edgeSet := (mem_edgeSet X).2 (X_edge i)

theorem ed_inj : ∀ i j, ed i = ed j → i = j := by
  have : ∀ i j, (eu i = eu j ∧ ev i = ev j) ∨ (eu i = ev j ∧ ev i = eu j) → i = j := by
    decide +kernel
  intro i j h
  exact this i j (by simpa [ed] using h)

theorem mem_edge (x : Sym2 (Fin 25)) (hx : x ∈ X.edgeSet) : ∃ i, ed i = x := by
  induction x with
  | _ a b =>
    obtain ⟨i, h | h⟩ := X_cover a b hx
    · exact ⟨i, by simp [ed, h.1, h.2]⟩
    · exact ⟨i, by rw [ed, h.1, h.2, Sym2.eq_swap]⟩

theorem share_iff (i j : Fin 35) : share i j ↔ ∃ v, v ∈ ed i ∧ v ∈ ed j := by
  constructor
  · rintro (h | h | h | h)
    · exact ⟨eu i, by simp [ed], by simp [ed, h]⟩
    · exact ⟨eu i, by simp [ed], by simp [ed, h]⟩
    · exact ⟨ev i, by simp [ed], by simp [ed, h]⟩
    · exact ⟨ev i, by simp [ed], by simp [ed, h]⟩
  · rintro ⟨v, h1, h2⟩
    simp only [ed, Sym2.mem_iff] at h1 h2
    unfold share
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [← h1, ← h2]

/-- Colouring a spanning subgraph from a colouring of the edge numbers. -/
theorem colorable_of (H : SimpleGraph (Fin 25)) (hH : H ≤ X) (n : ℕ) (c : Fin 35 → Fin n)
    (hc : ∀ i j, ed i ∈ H.edgeSet → ed j ∈ H.edgeSet → i ≠ j → share i j → c i ≠ c j) :
    H.lineGraph.Colorable n := by
  have hm : ∀ x : H.edgeSet, ∃ i, ed i = x.1 := fun x => mem_edge x.1 (edgeSet_mono hH x.2)
  choose g hg using hm
  refine ⟨Coloring.mk (fun x => c (g x)) ?_⟩
  intro x y hxy
  rw [lineGraph_adj_iff_exists] at hxy
  refine hc _ _ (by rw [hg]; exact x.2) (by rw [hg]; exact y.2) ?_ ?_
  · intro h
    exact hxy.1 (Subtype.ext (by rw [← hg x, ← hg y, h]))
  · rw [share_iff, hg, hg]
    exact hxy.2

theorem not_colorable_two (H : SimpleGraph (Fin 25)) (i j k : Fin 35) (hi : ed i ∈ H.edgeSet)
    (hj : ed j ∈ H.edgeSet) (hk : ed k ∈ H.edgeSet) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (sij : share i j) (sik : share i k) (sjk : share j k) : ¬ H.lineGraph.Colorable 2 := by
  rintro ⟨C⟩
  have key : ∀ a b (ha : ed a ∈ H.edgeSet) (hb : ed b ∈ H.edgeSet), a ≠ b → share a b →
      C ⟨ed a, ha⟩ ≠ C ⟨ed b, hb⟩ := by
    intro a b ha hb hab hs
    apply C.valid
    rw [lineGraph_adj_iff_exists]
    exact ⟨fun h => hab (ed_inj _ _ (congrArg Subtype.val h)), (share_iff a b).1 hs⟩
  have h1 := key i j hi hj hij sij
  have h2 := key i k hi hk hik sik
  have h3 := key j k hj hk hjk sjk
  omega

/-- The conflict lists for the edges. -/
def epre : List (List ℕ) := [[], [0], [1, 0], [2], [3, 0], [1], [2, 0], [5, 0], [1, 0], [7, 
  1], [5, 0], [1, 0], [7, 1], [10, 0], [1, 0], [12, 1], [7], [8, 
  0], [3], [4, 0], [3, 0], [4, 0], [3, 0], [5, 4, 0], [12, 2, 1], 
  [13, 0], [20], [21, 0], [1], [2, 0], [14, 1], [2, 0], [4, 0], 
  [7, 1, 0], [8, 4, 0]]

theorem search_edges : cs epre [] = true := by decide +kernel

theorem X_not_three : ¬ X.lineGraph.Colorable 3 := by
  rintro ⟨C⟩
  let f : ℕ → ℕ := fun i => if h : i < 35 then (C ⟨ed ⟨i, h⟩, ed_mem _⟩ : Fin 3).1 else 0
  have hf : ∀ i, f i < 3 := by
    intro i
    simp only [f]
    split
    · exact Fin.isLt _
    · norm_num
  have key : ∀ i j : Fin 35, i ≠ j ∧ share i j → f i.1 ≠ f j.1 := by
    intro i j ⟨hij, hs⟩
    simp only [f, i.isLt, j.isLt, dite_eq_left, Fin.eta]
    intro h
    refine C.valid (v := ⟨ed i, ed_mem i⟩) (w := ⟨ed j, ed_mem j⟩) ?_ (Fin.ext h)
    rw [lineGraph_adj_iff_exists]
    exact ⟨fun h => hij (ed_inj _ _ (congrArg Subtype.val h)), (share_iff i j).1 hs⟩
  have key' : ∀ i j : ℕ, (∃ (hi : i < 35) (hj : j < 35),
      (⟨i, hi⟩ : Fin 35) ≠ ⟨j, hj⟩ ∧ share ⟨i, hi⟩ ⟨j, hj⟩) → f i ≠ f j :=
    fun i j ⟨hi, hj, h⟩ => key ⟨i, hi⟩ ⟨j, hj⟩ h
  refine cs_sound f hf epre 0 [] search_edges ?_
  clear_value f
  simp only [epre, good, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true, true_and, List.getD_cons_zero, List.getD_cons_succ, Nat.zero_add, Nat.reduceAdd]
  repeat' apply And.intro
  all_goals exact key' _ _ (by decide)

/-- A proper colouring with four colours. -/
def col4 : Fin 35 → Fin 4 := ![0, 1, 2, 1, 2, 0, 2, 0, 1, 2, 0, 1, 1, 0, 2, 1, 0, 2, 0, 1, 2, 
  1, 2, 1, 0, 2, 1, 2, 0, 2, 2, 1, 0, 3, 0]

/-- Colourings with three colours of the graph minus one edge, in base 4. -/
def cols : Fin 35 → ℕ := ![464159575187602826768, 84782627247192875600, 84782627247192875588, 
  450257020034566660388, 450257020034566660196, 169012325175904010852, 
  450257090317663208036, 450256769486882349668, 450257090317663085156, 
  155109713127233626724, 84782627245095723620, 155109713127225762404, 
  450257020034533106276, 450257020308085613156, 450257020034281448036, 
  84782627245045391972, 450257103700781245028, 450257090300483281508, 
  450257019897379365476, 450257102334981644900, 450257101510347924068, 
  450257101510347924068, 450257020172257272420, 450256949597354664548, 
  450256492406675939940, 155108587227323114084, 339555761766095463012, 
  339542250967213351524, 322860917947433034340, 338988308213046780516, 
  83629705741512286820, 76712176713871204964, 302684791616813212260, 
  7536886437460386404, 44128633409845666404]

/-- The colour of edge `i` in the colouring of `X` minus edge `e`. -/
def col (e i : Fin 35) : Fin 3 := ⟨cols e / 4 ^ i.1 % 4 % 3, Nat.mod_lt _ (by norm_num)⟩

theorem col4_ok : ∀ i j, i ≠ j → share i j → col4 i ≠ col4 j := by decide +kernel

theorem col_ok : ∀ i j, i ≠ j → share i j → ∀ e, i ≠ e → j ≠ e → col e i ≠ col e j := by
  decide +kernel

theorem chi_eq (H : SimpleGraph (Fin 25)) (n : ℕ) (h : H.lineGraph.Colorable (n + 1))
    (h' : ¬ H.lineGraph.Colorable n) : chromaticIndex H = ((n + 1 : ℕ) : ℕ∞) := by
  unfold chromaticIndex
  apply le_antisymm (chromaticNumber_le_iff_colorable.2 h)
  by_contra hlt
  rw [not_le] at hlt
  apply h'
  rw [← chromaticNumber_le_iff_colorable]
  exact Order.le_of_lt_add_one (by exact_mod_cast hlt)

/-! ### Degrees -/

/-- The degrees. -/
def dg (v : Fin 25) : ℕ := (Finset.univ.filter fun w => X.Adj v w).card

theorem deg_X (v : Fin 25) : deg X v = dg v := by
  unfold deg dg
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp

theorem dg_le : ∀ v, dg v ≤ 3 := by decide +kernel

/-! ### The graph is a nontrivial 3-critical graph -/

theorem X_connected : X.Connected := by
  have h : ∀ v : Fin 25, v ≠ 0 → ∃ w, w < v ∧ X.Adj v w := by decide +kernel
  have h0 : ∀ n (hn : n < 25), X.Reachable ⟨n, hn⟩ 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases h1 : (⟨n, hn⟩ : Fin 25) = 0
      · rw [h1]
      · obtain ⟨w, hw, ha⟩ := h _ h1
        exact ha.reachable.trans (ih w.1 hw w.2)
  exact ⟨fun a b => (h0 a.1 a.2).trans (h0 b.1 b.2).symm⟩

theorem mem_del (e i : Fin 35) : ed i ∈ (X.deleteEdges {ed e}).edgeSet ↔ i ≠ e := by
  rw [edgeSet_deleteEdges]
  constructor
  · rintro ⟨_, h⟩ rfl
    exact h rfl
  · exact fun h => ⟨X_edge i, fun h' => h (ed_inj _ _ h')⟩

theorem X_critical : IsThreeCritical X where
  connected := X_connected
  maxDeg := ⟨fun v => by rw [deg_X]; exact dg_le v, 1, by rw [deg_X]; decide +kernel⟩
  classTwo := chi_eq X 3 (colorable_of X le_rfl 4 col4 fun i j _ _ => col4_ok i j) X_not_three
  critical := by
    intro x hx
    obtain ⟨e, rfl⟩ := mem_edge x hx
    refine chi_eq _ 2 (colorable_of _ (deleteEdges_le _) 3 (col e) ?_) ?_
    · intro i j hi hj hij hs
      exact col_ok i j hij hs e ((mem_del e i).1 hi) ((mem_del e j).1 hj)
    · have h : ∀ e : Fin 35, ∃ t ∈ [((0 : Fin 35), (3 : Fin 35), (4 : Fin 35)), (8, 16, 17)],
          t.1 ≠ e ∧ t.2.1 ≠ e ∧ t.2.2 ≠ e ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
          share t.1 t.2.1 ∧ share t.1 t.2.2 ∧ share t.2.1 t.2.2 := by decide +kernel
      obtain ⟨t, -, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h e
      exact not_colorable_two _ t.1 t.2.1 t.2.2 ((mem_del _ _).2 h1) ((mem_del _ _).2 h2)
        ((mem_del _ _).2 h3) h4 h5 h6 h7 h8 h9

/-- The two ends of an edge. -/
def en (p : Fin 35 × Bool) : Fin 25 := if p.2 then eu p.1 else ev p.1

theorem en_ne : ∀ i, eu i ≠ ev i := by decide +kernel

theorem share_of_en (p q : Fin 35 × Bool) (h : en p = en q) : share p.1 q.1 := by
  unfold en at h
  unfold share
  split_ifs at h <;> simp [h]

/-- A subgraph that misses an edge has at most `3⌊|V|/2⌋` edges. -/
theorem count_edges (e : Fin 35) (I : Finset (Fin 35)) (S : Finset (Fin 25)) (he : e ∉ I)
    (hS : ∀ i ∈ I, eu i ∈ S ∧ ev i ∈ S) : I.card ≤ 3 * (S.card / 2) := by
  have h : ∀ c : Fin 3, (I.filter fun i => col e i = c).card ≤ S.card / 2 := by
    intro c
    have h1 : ((I.filter fun i => col e i = c) ×ˢ (Finset.univ : Finset Bool)).card ≤ S.card := by
      apply Finset.card_le_card_of_injOn en
      · rintro ⟨i, b⟩ hp
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter] at hp
        have := hS i hp.1.1
        cases b
        · exact this.2
        · exact this.1
      · rintro ⟨i, b⟩ hp ⟨j, b'⟩ hq hpq
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter] at hp hq
        have hij : i = j := by
          by_contra hij
          exact col_ok i j hij (share_of_en _ _ hpq) e (fun h => he (h ▸ hp.1.1))
            (fun h => he (h ▸ hq.1.1)) (hp.1.2.trans hq.1.2.symm)
        subst hij
        have := en_ne i
        cases b <;> cases b' <;> simp_all [en]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at h1
    omega
  have h2 := Finset.card_eq_sum_card_fiberwise (f := col e) (s := I) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  rw [h2, Fin.sum_univ_three]
  have := h 0
  have := h 1
  have := h 2
  omega

theorem X_nontrivial : IsNontrivialCritical X := by
  refine ⟨X_critical, ?_⟩
  intro H hH
  classical
  unfold IsOverfull at hH
  let I : Finset (Fin 35) := Finset.univ.filter fun i => ed i ∈ H.edgeSet
  let S : Finset (Fin 25) := Finset.univ.filter fun v => v ∈ H.verts
  have hS : H.verts.ncard = S.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp [S]
  have hI : H.edgeSet.ncard = I.card := by
    have : H.edgeSet = ed '' (I : Set (Fin 35)) := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, rfl⟩ := mem_edge x (H.edgeSet_subset hx)
        exact ⟨i, by simpa [I] using hx, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        simpa [I] using hi
    rw [this, Set.ncard_image_of_injective _ (fun i j h => ed_inj i j h), Set.ncard_coe_finset]
  have hIS : ∀ i ∈ I, eu i ∈ S ∧ ev i ∈ S := by
    intro i hi
    have h1 : H.Adj (eu i) (ev i) := by simpa [I, ed] using hi
    exact ⟨by simpa [S] using h1.fst_mem, by simpa [S] using h1.snd_mem⟩
  rw [hS, hI] at hH
  by_cases h : ∃ e, e ∉ I
  · obtain ⟨e, he⟩ := h
    exact absurd (count_edges e I S he hIS) (by omega)
  · push Not at h
    have h1 : I = Finset.univ := Finset.eq_univ_of_forall h
    have h2 : S = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro v
      have h3 : ∀ v, ∃ i, eu i = v ∨ ev i = v := by decide +kernel
      obtain ⟨i, rfl | rfl⟩ := h3 v
      · exact (hIS i (h i)).1
      · exact (hIS i (h i)).2
    rw [h1, h2] at hH
    simp at hH

/-! ### Small edge cuts -/

/-- The boundary of a vertex set, as ordered pairs (inner end, outer end). -/
def cutSet {V : Type} (G : SimpleGraph V) (S : Set V) : Set (V × V) :=
  {p | G.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S}

theorem cutSet_iso {V W : Type} [Finite V] {G : SimpleGraph V} {J : SimpleGraph W} (φ : G ≃g J)
    (S : Set W) : (cutSet G (φ ⁻¹' S)).ncard = (cutSet J S).ncard := by
  have : cutSet J S = (Prod.map φ φ) '' cutSet G (φ ⁻¹' S) := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(φ.symm a, φ.symm b), ⟨?_, ?_, ?_⟩, ?_⟩
      · exact φ.symm.map_adj_iff.2 h1
      · simpa using h2
      · simpa using h3
      · simp
    · rintro ⟨⟨c, d⟩, ⟨h1, h2, h3⟩, h4⟩
      simp only [Prod.map_apply, Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      exact ⟨φ.map_adj_iff.2 h1, h2, h3⟩
  rw [this, Set.ncard_image_of_injective _ (φ.injective.prodMap φ.injective)]

theorem deg_iso {V W : Type} {G : SimpleGraph V} {J : SimpleGraph W} (φ : G ≃g J) (v : V) :
    deg J (φ v) = deg G v := by
  unfold deg
  have : J.neighborSet (φ v) = φ '' G.neighborSet v := by
    ext w
    constructor
    · intro h
      exact ⟨φ.symm w, by
        have := φ.symm.map_adj_iff.2 h
        simpa using this, by simp⟩
    · rintro ⟨u, hu, rfl⟩
      exact φ.map_adj_iff.2 hu
  rw [this, Set.ncard_image_of_injective _ φ.injective]

/-- Earlier neighbours of every vertex; the flag marks the vertices of degree 2. -/
def vpre3 : List (List ℕ × Bool) := [([], true),
  ([0], false),
  ([1], false),
  ([1], false),
  ([1, 0], false),
  ([2], false),
  ([2, 0], true),
  ([5], false),
  ([0], false),
  ([0], false),
  ([5, 0], false),
  ([5], false),
  ([2, 0], false),
  ([1], false),
  ([5, 0], false),
  ([2, 0], false),
  ([8, 0], false),
  ([6], false),
  ([4], true),
  ([1], true),
  ([2], false),
  ([2, 0], false),
  ([2, 0], false),
  ([6, 0], false),
  ([3, 0], true)]

/-- Earlier neighbours of every vertex, without flags. -/
def vpre2 : List (List ℕ × Bool) := [([], false),
  ([0], false),
  ([1], false),
  ([1], false),
  ([1, 0], false),
  ([2], false),
  ([2, 0], false),
  ([5], false),
  ([0], false),
  ([0], false),
  ([5, 0], false),
  ([5], false),
  ([2, 0], false),
  ([1], false),
  ([5, 0], false),
  ([2, 0], false),
  ([8, 0], false),
  ([6], false),
  ([4], false),
  ([1], false),
  ([2], false),
  ([2, 0], false),
  ([2, 0], false),
  ([6, 0], false),
  ([3, 0], false)]

theorem search3 : vs 3 (fun s => Nat.ble s 1) vpre3 [] 0 0 = true := by decide +kernel

theorem search2 : vs 2 (fun s => Nat.ble s 1 || Nat.ble 24 s) vpre2 [] 0 0 = true := by
  decide +kernel

open Classical in
/-- Indicator function of a vertex set, on natural numbers. -/
noncomputable def ind (S : Set (Fin 25)) (n : ℕ) : Bool :=
  if h : n < 25 then decide (⟨n, h⟩ ∈ S) else false

theorem ind_iff (S : Set (Fin 25)) (v : Fin 25) : ind S v.1 = true ↔ v ∈ S := by
  simp [ind]

theorem size_eq (S : Set (Fin 25)) : szc (ind S) vpre3 0 = S.ncard ∧ szc (ind S) vpre2 0 = S.ncard := by
  classical
  have h : S.ncard = ∑ v : Fin 25, (ind S v.1).toNat := by
    have h1 : S = ((Finset.univ.filter fun v => v ∈ S : Finset (Fin 25)) : Set (Fin 25)) := by
      ext v; simp
    conv_lhs => rw [h1]
    rw [Set.ncard_coe_finset, Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ S
    · rw [(ind_iff S v).2 hv]; simp [hv]
    · rw [Bool.eq_false_iff.2 (fun h => hv ((ind_iff S v).1 h))]; simp [hv]
  rw [h, Fin.sum_univ_eq_sum_range (fun n => (ind S n).toNat) 25]
  generalize ind S = f
  simp only [vpre3, vpre2, szc, Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add,
    Nat.reduceAdd]
  constructor <;> ring

/-- One boundary edge or none. -/
def bd (f : ℕ → Bool) (a b : ℕ) : ℕ := if (f a != f b) = true then 1 else 0

theorem cut_eq (f : ℕ → Bool) :
    cutc f vpre3 0 [] = ∑ i : Fin 35, bd f (eu i).1 (ev i).1 ∧
    cutc f vpre2 0 [] = ∑ i : Fin 35, bd f (eu i).1 (ev i).1 := by
  have h : ∑ i : Fin 35, bd f (eu i).1 (ev i).1 =
      ((List.finRange 35).map fun i => bd f (eu i).1 (ev i).1).sum := by
    rw [← List.ofFn_eq_map, List.sum_ofFn]
  have h2 : ((List.finRange 35).map fun i => bd f (eu i).1 (ev i).1) =
      ([(14, 15), (8, 14), (13, 14), (15, 16), (12, 15), (16, 23), (7, 16), 
    (7, 8), (1, 7), (8, 9), (9, 12), (9, 10), (11, 12), (11, 13), (5, 11), 
    (13, 18), (1, 3), (0, 1), (2, 5), (5, 6), (3, 6), (3, 4), (2, 4), 
    (0, 2), (4, 10), (10, 17), (22, 23), (23, 24), (21, 22), (19, 22), 
    (18, 21), (20, 21), (20, 24), (17, 20), (17, 19)] : List (ℕ × ℕ)).map fun p => bd f p.1 p.2 := by
    have : (List.finRange 35).map (fun i => ((eu i).1, (ev i).1)) = [(14, 15), (8, 14), (13, 14), (15, 16), (12, 15), (16, 23), (7, 16), 
    (7, 8), (1, 7), (8, 9), (9, 12), (9, 10), (11, 12), (11, 13), (5, 11), 
    (13, 18), (1, 3), (0, 1), (2, 5), (5, 6), (3, 6), (3, 4), (2, 4), 
    (0, 2), (4, 10), (10, 17), (22, 23), (23, 24), (21, 22), (19, 22), 
    (18, 21), (20, 21), (20, 24), (17, 20), (17, 19)] := by decide +kernel
    rw [← this, List.map_map]
    rfl
  rw [h, h2]
  simp only [vpre3, vpre2, cutc, List.countP_cons, List.countP_nil, List.getD_cons_zero,
    List.getD_cons_succ, Nat.zero_add, Nat.reduceAdd, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, bd]
  constructor <;> ring

theorem cut_le (S : Set (Fin 25)) :
    ∑ i : Fin 35, bd (ind S) (eu i).1 (ev i).1 ≤ (cutSet X S).ncard := by
  classical
  have h : ∑ i : Fin 35, bd (ind S) (eu i).1 (ev i).1 =
      ((Finset.univ.filter fun i => (ind S (eu i).1 != ind S (ev i).1) = true :
        Finset (Fin 35)) : Set (Fin 35)).ncard := by
    rw [Set.ncard_coe_finset, Finset.card_filter]
    rfl
  rw [h]
  refine Set.ncard_le_ncard_of_injOn
    (fun i => if eu i ∈ S then (eu i, ev i) else (ev i, eu i)) ?_ ?_ (Set.toFinite _)
  · intro i hi
    have hi' : ind S (eu i).1 ≠ ind S (ev i).1 := by simpa using hi
    have h1 := ind_iff S (eu i)
    have h2 := ind_iff S (ev i)
    by_cases hu : eu i ∈ S
    · simp only [hu, ite_true]
      refine ⟨X_edge i, hu, fun hv => hi' ?_⟩
      rw [h1.2 hu, h2.2 hv]
    · simp only [hu, ite_false]
      refine ⟨(X_edge i).symm, ?_, hu⟩
      by_contra hv
      apply hi'
      rw [Bool.eq_false_iff.2 (fun h => hu (h1.1 h)), Bool.eq_false_iff.2 (fun h => hv (h2.1 h))]
  · intro i _ j _ hij
    apply ed_inj
    simp only at hij
    unfold ed
    split_ifs at hij <;> simp only [Prod.mk.injEq] at hij <;> simp [hij.1, hij.2]

theorem cut3 (S : Set (Fin 25)) (h : (cutSet X S).ncard ≤ 3) (hd : ∀ v ∈ S, deg X v ≠ 2) :
    S.ncard ≤ 1 := by
  have h1 := vs_sound 3 _ (ind S) vpre3 0 [] 0 0 search3 ?_ (by
    rw [Nat.zero_add, (cut_eq _).1]
    exact (cut_le S).trans h)
  · rw [Nat.zero_add, (size_eq S).1] at h1
    exact Nat.le_of_ble_eq_true h1
  · have key : ∀ v : Fin 25, dg v = 2 → ind S v.1 = false := by
      intro v hv
      rw [Bool.eq_false_iff]
      intro h
      exact hd v ((ind_iff S v).1 h) (by rw [deg_X, hv])
    have key' : ∀ n : ℕ, (∃ h : n < 25, dg ⟨n, h⟩ = 2) → ind S n = false :=
      fun n ⟨h, h'⟩ => key ⟨n, h⟩ h'
    generalize ind S = f at key'
    simp only [vpre3, unfl, Bool.and_false, Bool.and_true, Nat.zero_add, Nat.reduceAdd, true_and,
      and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact key' _ (by decide +kernel)

theorem cut2 (S : Set (Fin 25)) (h : (cutSet X S).ncard ≤ 2) : S.ncard ≤ 1 ∨ 24 ≤ S.ncard := by
  have h1 := vs_sound 2 _ (ind S) vpre2 0 [] 0 0 search2 (by simp [vpre2, unfl]) (by
    rw [Nat.zero_add, (cut_eq _).2]
    exact (cut_le S).trans h)
  rw [Nat.zero_add, (size_eq S).2] at h1
  rcases Bool.or_eq_true_iff.1 h1 with h2 | h2
  · exact Or.inl (Nat.le_of_ble_eq_true h2)
  · exact Or.inr (Nat.le_of_ble_eq_true h2)

/-! ### The graph is not obtained by one of the three operations -/

theorem X_not_blowup : ¬ FromBlowup X := by
  rintro ⟨W, _, H, x, σ, -, -, ⟨φ⟩⟩
  have h : ∀ a b, X.Adj a b → ∀ c, X.Adj a c → X.Adj b c → False := by decide +kernel
  have key : ∀ i j : Fin 3, i ≠ j → X.Adj (φ.symm (.inr i)) (φ.symm (.inr j)) :=
    fun i j hij => φ.symm.map_adj_iff.2 (show (blowup H x σ).Adj (.inr i) (.inr j) from hij)
  exact h _ _ (key 0 1 (by decide)) _ (key 0 2 (by decide)) (key 1 2 (by decide))

theorem card_of_critical {V : Type} [Finite V] {G : SimpleGraph V} (h : IsThreeCritical G) :
    4 ≤ Nat.card V := by
  obtain ⟨v, hv⟩ := h.maxDeg.2
  have h1 : (insert v (G.neighborSet v)).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by simp)]
    unfold deg at hv
    omega
  rw [← h1, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _)

theorem ncard_preimage_iso {W : Type} {J : SimpleGraph W} (φ : X ≃g J) (S : Set W) :
    (φ ⁻¹' S).ncard = S.ncard :=
  Set.ncard_preimage_of_injective_subset_range φ.injective (by simp [φ.surjective.range_eq])

theorem X_not_hajos : ¬ FromHajosJoin X := by
  rintro ⟨V₁, V₂, _, _, G₁, G₂, u₁, v₁, u₂, v₂, c₁, c₂, -, -, a₁, a₂, ⟨φ⟩⟩
  have n₁ := card_of_critical c₁
  have n₂ := card_of_critical c₂
  set J := hajosJoin G₁ G₂ u₁ v₁ u₂ v₂ with hJ
  have : Finite (V₁ ⊕ {w : V₂ // w ≠ u₂}) := inferInstance
  have hN : Nat.card (V₁ ⊕ {w : V₂ // w ≠ u₂}) = 25 := by
    rw [← Nat.card_congr φ.toEquiv]; simp
  -- the two neighbourhoods inside the identified vertex
  let A : Set V₁ := G₁.neighborSet u₁ \ {v₁}
  let B : Set {w : V₂ // w ≠ u₂} := {b | G₂.Adj u₂ b ∧ b.1 ≠ v₂}
  have hAB : A.ncard + B.ncard ≤ 3 := by
    have h1 : deg J (.inl u₁) ≤ 3 := by
      have := deg_iso φ (φ.symm (.inl u₁))
      rw [φ.apply_symm_apply] at this
      rw [this, deg_X]
      exact dg_le _
    have h2 : (Sum.inl '' A ∪ Sum.inr '' B : Set (V₁ ⊕ {w : V₂ // w ≠ u₂})) ⊆
        J.neighborSet (.inl u₁) := by
      rintro _ (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · refine ⟨ha.1, ?_⟩
        intro h
        rw [Sym2.eq_iff] at h
        rcases h with h | h
        · exact ha.2 h.2
        · exact a₁.ne h.1
      · exact Or.inl ⟨rfl, hb⟩
    have h3 := Set.ncard_le_ncard h2 (Set.toFinite _)
    rw [Set.ncard_union_eq (by
        rw [Set.disjoint_left]
        rintro _ ⟨a, -, rfl⟩ ⟨b, -, h⟩
        cases h) (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective] at h3
    exact h3.trans h1
  -- the first shore: `V₁` without the identified vertex
  have hS₁ : ∀ S : Set (V₁ ⊕ {w : V₂ // w ≠ u₂}), (cutSet J S).ncard ≤ 2 →
      S.ncard ≤ 1 ∨ 24 ≤ S.ncard := by
    intro S hS
    rw [← cutSet_iso φ] at hS
    rw [← ncard_preimage_iso φ]
    exact cut2 _ hS
  have e₁ : ({a : V₁ | a ≠ u₁}).ncard + 1 = Nat.card V₁ := by
    have := Set.ncard_add_ncard_compl ({u₁} : Set V₁)
    rw [Set.ncard_singleton] at this
    have h : ({u₁} : Set V₁)ᶜ = {a | a ≠ u₁} := rfl
    rw [h] at this
    omega
  have e₂ : Nat.card {w : V₂ // w ≠ u₂} + 1 = Nat.card V₂ := by
    have := Set.ncard_add_ncard_compl ({u₂} : Set V₂)
    rw [Set.ncard_singleton] at this
    have h : ({u₂} : Set V₂)ᶜ = {a | a ≠ u₂} := rfl
    rw [h] at this
    change Set.ncard {a | a ≠ u₂} + 1 = _
    omega
  rw [Nat.card_sum] at hN
  rcases (by omega : A.ncard ≤ 1 ∨ B.ncard ≤ 1) with h | h
  · have h1 : (cutSet J (Sum.inl '' {a | a ≠ u₁})).ncard ≤ 2 := by
      have hsub : cutSet J (Sum.inl '' {a | a ≠ u₁}) ⊆
          insert (.inl v₁, .inr ⟨v₂, a₂.ne'⟩) ((fun a => (.inl a, .inl u₁)) '' A) := by
        rintro ⟨p, q⟩ ⟨hadj, ⟨a, ha, rfl⟩, hq⟩
        rcases q with b | b
        · have hb : b = u₁ := by
            by_contra hb
            exact hq ⟨b, hb, rfl⟩
          subst hb
          right
          refine ⟨a, ⟨hadj.1.symm, ?_⟩, rfl⟩
          rintro rfl
          exact hadj.2 Sym2.eq_swap
        · left
          rcases hadj with hh | hh
          · exact absurd hh.1 ha
          · obtain ⟨rfl, hb⟩ := hh
            simp only [Prod.mk.injEq, true_and, Sum.inr.injEq]
            exact Subtype.ext hb
      refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
      refine (Set.ncard_insert_le _ _).trans ?_
      have := Set.ncard_image_le (f := fun a : V₁ =>
        ((.inl a, .inl u₁) : (V₁ ⊕ {w : V₂ // w ≠ u₂}) × (V₁ ⊕ {w : V₂ // w ≠ u₂})))
        (Set.toFinite A)
      omega
    have h2 := hS₁ _ h1
    rw [Set.ncard_image_of_injective _ Sum.inl_injective] at h2
    omega
  · have h1 : (cutSet J (Sum.inr '' Set.univ)).ncard ≤ 2 := by
      have hsub : cutSet J (Sum.inr '' Set.univ) ⊆
          insert (.inr ⟨v₂, a₂.ne'⟩, .inl v₁) ((fun b => (.inr b, .inl u₁)) '' B) := by
        rintro ⟨p, q⟩ ⟨hadj, ⟨b, -, rfl⟩, hq⟩
        rcases q with a | a
        · rcases hadj with hh | hh
          · obtain ⟨rfl, hb⟩ := hh
            exact Or.inr ⟨b, hb, rfl⟩
          · obtain ⟨rfl, hb⟩ := hh
            left
            simp only [Prod.mk.injEq, and_true, Sum.inr.injEq]
            exact Subtype.ext hb
        · exact absurd ⟨a, trivial, rfl⟩ hq
      refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
      refine (Set.ncard_insert_le _ _).trans ?_
      have := Set.ncard_image_le (f := fun b : {w : V₂ // w ≠ u₂} =>
        ((.inr b, .inl u₁) : (V₁ ⊕ {w : V₂ // w ≠ u₂}) × (V₁ ⊕ {w : V₂ // w ≠ u₂})))
        (Set.toFinite B)
      omega
    have h2 := hS₁ _ h1
    rw [Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ] at h2
    omega

theorem X_not_meredith : ¬ FromMeredith X := by
  rintro ⟨V', W, _, _, G', H, y, σ, -, hH, -, -, ⟨φ⟩⟩
  set J := meredith G' H y σ with hJ
  have hW : 3 ≤ Nat.card W := by
    rw [← hH.connectors, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _)
  have hcut : (cutSet J (Sum.inr '' Set.univ)).ncard ≤ 3 := by
    rw [← hH.connectors]
    refine Set.ncard_le_ncard_of_injOn (fun p => p.1.elim (fun _ => (hH.connected.nonempty).some) id)
      ?_ ?_ (Set.toFinite _)
    · rintro ⟨p, q⟩ ⟨hadj, ⟨w, -, rfl⟩, hq⟩
      rcases q with a | a
      · exact hadj.1
      · exact absurd ⟨a, trivial, rfl⟩ hq
    · rintro ⟨p, q⟩ ⟨hadj, ⟨w, -, rfl⟩, hq⟩ ⟨p', q'⟩ ⟨hadj', ⟨w', -, rfl⟩, hq'⟩ hww
      rcases q with a | a
      · rcases q' with a' | a'
        · have hww' : w = w' := hww
          subst hww'
          obtain ⟨h1, h2⟩ := hadj
          obtain ⟨h3, h4⟩ := hadj'
          have : a = a' := Subtype.ext (h2.symm.trans h4)
          rw [this]
        · exact absurd ⟨a', trivial, rfl⟩ hq'
      · exact absurd ⟨a, trivial, rfl⟩ hq
  have hdeg : ∀ w : W, deg J (.inr w) ≠ 2 := by
    intro w
    by_cases hw : deg H w = 2
    · have h1 : insert (.inl ⟨σ ⟨w, hw⟩, (σ ⟨w, hw⟩).2.ne'⟩) (Sum.inr '' H.neighborSet w) ⊆
          J.neighborSet (.inr w) := by
        rintro _ (rfl | ⟨b, hb, rfl⟩)
        · exact ⟨hw, rfl⟩
        · exact hb
      have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
      rw [Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
        Set.ncard_image_of_injective _ Sum.inr_injective] at h2
      unfold deg at hw ⊢
      omega
    · have h1 : Sum.inr '' H.neighborSet w ⊆ J.neighborSet (.inr w) := by
        rintro _ ⟨b, hb, rfl⟩
        exact hb
      have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
      rw [Set.ncard_image_of_injective _ Sum.inr_injective] at h2
      have h3 := hH.others w hw
      unfold deg at h3 ⊢
      omega
  have h1 := cut3 (φ ⁻¹' (Sum.inr '' Set.univ)) (by rw [cutSet_iso]; exact hcut) (by
    rintro v ⟨w, -, hw⟩
    rw [← deg_iso φ, ← hw]
    exact hdeg w)
  rw [ncard_preimage_iso, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ] at h1
  omega

/-! ### The graph is not a snark minus a vertex -/

/-- A cubic graph minus a vertex has at most three vertices of degree 2. -/
theorem X_not_minus_vertex : ¬ IsSnarkMinusVertex X := by
  rintro ⟨W, _, S, v, hS, ⟨φ⟩⟩
  have h5 : (Finset.univ.filter fun a => dg a = 2).card = 5 := by decide +kernel
  have h1 : ((Finset.univ.filter fun a => dg a = 2 : Finset (Fin 25)) : Set (Fin 25)).ncard ≤
      (S.neighborSet v).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun a => (φ a).1) ?_ ?_ (Set.toFinite _)
    · intro a ha
      have ha' : dg a = 2 := by simpa using ha
      by_contra hn
      have h2 : deg (S.induce {w | w ≠ v}) (φ a) = 2 := by rw [deg_iso, deg_X, ha']
      have h3 := hS.cubic (φ a).1
      have h4 : S.neighborSet (φ a).1 =
          Subtype.val '' (S.induce {w | w ≠ v}).neighborSet (φ a) := by
        ext w
        constructor
        · intro hw
          refine ⟨⟨w, ?_⟩, hw, rfl⟩
          rintro rfl
          exact hn (S.adj_symm hw)
        · rintro ⟨w', hw', rfl⟩
          exact hw'
      unfold deg at h2 h3
      rw [h4, Set.ncard_image_of_injective _ Subtype.val_injective, h2] at h3
      omega
    · intro a _ b _ hab
      exact φ.injective (Subtype.ext hab)
  have h2 := hS.cubic v
  unfold deg at h2
  rw [Set.ncard_coe_finset, h5, h2] at h1
  omega

/-- Conjecture 1.2 of arXiv:2606.27131 is false: the graph `X` of order 25 is a counterexample to its
odd-order part. -/
theorem solution : ¬ Statement := by
  intro h
  exact X_not_minus_vertex
    ((h (Fin 25) X X_nontrivial X_not_blowup X_not_hajos X_not_meredith).1 (by simp; decide))

end Swarm
