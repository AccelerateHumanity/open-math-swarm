import Mathlib

namespace Swarm

/-- A directed cycle in a digraph `G`: distinct vertices `v₀, …, v_{len-1}`, indexed cyclically,
with an arc of `G` from each vertex to the next one (and from the last one to the first).
Two opposite arcs form a cycle of length two. In a digraph without loops the length is at
least two. -/
structure DirCycle {V : Type} (G : Digraph V) where
  /-- the length of the cycle -/
  len : ℕ
  len_pos : 0 < len
  /-- the vertices in cyclic order -/
  vert : ZMod len → V
  inj : Function.Injective vert
  adj : ∀ i, G.Adj (vert i) (vert (i + 1))

/-- The set of vertices of a directed cycle. -/
def DirCycle.vertices {V : Type} {G : Digraph V} (c : DirCycle G) : Set V :=
  Set.range c.vert

/-- The set of arcs of a directed cycle. -/
def DirCycle.arcs {V : Type} {G : Digraph V} (c : DirCycle G) : Set (V × V) :=
  Set.range fun i => (c.vert i, c.vert (i + 1))

/-- `V(G)` can be covered by (at most) `m` edge-disjoint directed cycles. -/
def CoveredByEdgeDisjointCycles {V : Type} (G : Digraph V) (m : ℕ) : Prop :=
  ∃ r ≤ m, ∃ C : Fin r → DirCycle G,
    (∀ i j, i ≠ j → Disjoint (C i).arcs (C j).arcs) ∧ ∀ v, ∃ i, v ∈ (C i).vertices

/-- The minimum semi-degree of `G` is at least `x`: every vertex has at least `x` outneighbours
and at least `x` inneighbours. -/
def MinSemidegreeAtLeast {V : Type} (G : Digraph V) (x : ℚ) : Prop :=
  ∀ v, x ≤ ({w | G.Adj v w}.ncard : ℚ) ∧ x ≤ ({w | G.Adj w v}.ncard : ℚ)

/-- Conjecture 9.2 of A. Lo, V. Patel and M. A. Yıldız, "Cycle Partitions in Dense Regular Digraphs
and Oriented Graphs" (arXiv:2309.11677), for a fixed `k`: if `G` is a digraph (without loops) on `n`
vertices with minimum semi-degree at least `n/k`, then `V(G)` can be covered by `k - 1`
edge-disjoint cycles. -/
def StatementFor (k : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V), (∀ v, ¬ G.Adj v v) →
    MinSemidegreeAtLeast G ((Fintype.card V : ℚ) / k) → CoveredByEdgeDisjointCycles G (k - 1)

/-- Conjecture 9.2 of A. Lo, V. Patel and M. A. Yıldız, "Cycle Partitions in Dense Regular Digraphs
and Oriented Graphs" (arXiv:2309.11677): let `k ≥ 2` be a natural number. If `G` is a digraph on
`n` vertices with minimum semi-degree at least `n/k`, then `V(G)` can be covered by `k - 1`
edge-disjoint cycles. -/
def Statement : Prop := ∀ k : ℕ, 2 ≤ k → StatementFor k

/-- Around a cycle the increments of any integer function of the vertices sum to zero. -/
lemma sum_increments {V : Type} {G : Digraph V} (c : DirCycle G) [NeZero c.len] (g : V → ℤ) :
    ∑ i, (g (c.vert (i + 1)) - g (c.vert i)) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight (1 : ZMod c.len)) (fun i => g (c.vert i))

/-- Arcs of the 9-vertex example: complete digraphs on `{0,1,2,3}` and `{5,6,7,8}`, all arcs from
the first one to the vertex `4`, and all arcs from `4` to the second one. -/
abbrev adj9 (u w : Fin 9) : Prop := u ≠ w ∧ ((u ≤ 3 ∧ w ≤ 4) ∨ (4 ≤ u ∧ 5 ≤ w))

/-- The 9-vertex example. -/
def G9 : Digraph (Fin 9) := ⟨adj9⟩

lemma four_on_no_cycle (c : DirCycle G9) : (4 : Fin 9) ∉ c.vertices := by
  rintro ⟨i, hi⟩
  have : NeZero c.len := ⟨c.len_pos.ne'⟩
  let g : Fin 9 → ℤ := fun u => if 4 ≤ u then 1 else 0
  have key : ∀ u w : Fin 9, adj9 u w → 0 ≤ g w - g u ∧ (w = 4 → 0 < g w - g u) := by decide
  have hpos : 0 < ∑ j, (g (c.vert (j + 1)) - g (c.vert j)) := by
    refine Finset.sum_pos' (fun j _ => (key _ _ (c.adj j)).1) ⟨i - 1, Finset.mem_univ _, ?_⟩
    exact (key _ _ (c.adj (i - 1))).2 (by rw [sub_add_cancel]; exact hi)
  rw [sum_increments] at hpos
  exact lt_irrefl _ hpos

/-- A degree bound in `ℕ`, checked for a decidable relation, gives the semi-degree condition. -/
lemma semideg {n d k : ℕ} (hk : 0 < k) (hn : n ≤ d * k) (r : Fin n → Fin n → Prop)
    [∀ u w, Decidable (r u w)]
    (h : ∀ v, d ≤ (Finset.univ.filter fun w => r v w).card ∧
      d ≤ (Finset.univ.filter fun w => r w v).card) :
    MinSemidegreeAtLeast (⟨r⟩ : Digraph (Fin n)) ((Fintype.card (Fin n) : ℚ) / k) := by
  have hq : ((Fintype.card (Fin n) : ℚ) / k) ≤ d := by
    rw [div_le_iff₀ (by exact_mod_cast hk), Fintype.card_fin]
    exact_mod_cast hn
  intro v
  have h1 : {w | (⟨r⟩ : Digraph (Fin n)).Adj v w}.ncard
      = (Finset.univ.filter fun w => r v w).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext w; simp
  have h2 : {w | (⟨r⟩ : Digraph (Fin n)).Adj w v}.ncard
      = (Finset.univ.filter fun w => r w v).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext w; simp
  rw [h1, h2]
  exact ⟨hq.trans (by exact_mod_cast (h v).1), hq.trans (by exact_mod_cast (h v).2)⟩

/-- The conjecture fails for every single `k ≥ 3`. -/
theorem false_for_every_k (k : ℕ) (hk : 3 ≤ k) : ¬ StatementFor k := by
  intro h
  obtain ⟨r, -, C, -, hC⟩ := h (Fin 9) G9 (fun v hv => hv.1 rfl)
    (semideg (d := 3) (by omega) (by omega) adj9 (by decide))
  obtain ⟨i, hi⟩ := hC 4
  exact four_on_no_cycle (C i) hi

/-- Arcs of the strongly connected 12-vertex example: complete digraphs on `{0,…,4}` and
`{7,…,11}`, all arcs from the first one to `5` and `6`, all arcs from `5` and `6` to the second
one, and the single arc `(7, 0)` back. -/
abbrev adj12 (u w : Fin 12) : Prop :=
  u ≠ w ∧ ((u ≤ 4 ∧ w ≤ 6) ∨ (5 ≤ u ∧ 7 ≤ w) ∨ (u = 7 ∧ w = 0))

/-- The strongly connected 12-vertex example. -/
def G12 : Digraph (Fin 12) := ⟨adj12⟩

/-- On each cycle of `G12`, the visits to `{5, 6}` are at most as many as the uses of `(7, 0)`. -/
lemma visits_le (c : DirCycle G12) [NeZero c.len] :
    (Finset.univ.filter fun i => c.vert i = 5 ∨ c.vert i = 6).card ≤
      (Finset.univ.filter fun i => c.vert i = 7 ∧ c.vert (i + 1) = 0).card := by
  let g : Fin 12 → ℤ := fun u => if 5 ≤ u then 1 else 0
  have key : ∀ u w : Fin 12, adj12 u w →
      (if w = 5 ∨ w = 6 then (1 : ℤ) else 0) - (if u = 7 ∧ w = 0 then 1 else 0) ≤ g w - g u := by
    decide
  have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => key _ _ (c.adj j)
  rw [sum_increments, Finset.sum_sub_distrib] at h
  have e := Equiv.sum_comp (Equiv.addRight (1 : ZMod c.len))
    (fun i => if c.vert i = 5 ∨ c.vert i = 6 then (1 : ℤ) else 0)
  simp only [Equiv.coe_addRight] at e
  have h' := e.symm.trans_le (by convert sub_nonpos.mp h using 3 <;> congr)
  rw [Finset.sum_boole, Finset.sum_boole] at h'
  exact_mod_cast h'

/-- A cycle of `G12` through `5` or `6` uses the arc `(7, 0)`. -/
lemma back_mem (c : DirCycle G12) {x : Fin 12} (hx : x = 5 ∨ x = 6) (h : x ∈ c.vertices) :
    ((7, 0) : Fin 12 × Fin 12) ∈ c.arcs := by
  have : NeZero c.len := ⟨c.len_pos.ne'⟩
  obtain ⟨i, rfl⟩ := h
  have h1 : 0 < (Finset.univ.filter fun i => c.vert i = 5 ∨ c.vert i = 6).card :=
    Finset.card_pos.mpr ⟨i, by simpa using hx⟩
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (h1.trans_le (visits_le c))
  have hj := (Finset.mem_filter.mp hj).2
  exact ⟨j, by simp [hj.1, hj.2]⟩

/-- No cycle of `G12` contains both `5` and `6`. -/
lemma not_both (c : DirCycle G12) (h5 : (5 : Fin 12) ∈ c.vertices)
    (h6 : (6 : Fin 12) ∈ c.vertices) : False := by
  have : NeZero c.len := ⟨c.len_pos.ne'⟩
  obtain ⟨i, hi⟩ := h5
  obtain ⟨j, hj⟩ := h6
  have hij : i ≠ j := by
    rintro rfl
    rw [hi] at hj
    exact absurd hj (by decide)
  have h1 : 1 < (Finset.univ.filter fun i => c.vert i = 5 ∨ c.vert i = 6).card :=
    Finset.one_lt_card.mpr ⟨i, by simp [hi], j, by simp [hj], hij⟩
  have h2 : (Finset.univ.filter fun i => c.vert i = 7 ∧ c.vert (i + 1) = 0).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => c.inj ?_
    rw [(Finset.mem_filter.mp ha).2.1, (Finset.mem_filter.mp hb).2.1]
  have := visits_le c
  omega

lemma G12_strong (u w : Fin 12) : Relation.ReflTransGen G12.Adj u w := by
  have to0 : ∀ u : Fin 12, u = 0 ∨ adj12 u 0 ∨ (adj12 u 7 ∧ adj12 7 0) := by decide
  have from0 : ∀ w : Fin 12, w = 0 ∨ adj12 0 w ∨ (adj12 0 5 ∧ adj12 5 w) := by decide
  have h1 : Relation.ReflTransGen G12.Adj u 0 := by
    rcases to0 u with rfl | h | ⟨h, h'⟩
    · exact .refl
    · exact .single h
    · exact .tail (.single h) h'
  have h2 : Relation.ReflTransGen G12.Adj 0 w := by
    rcases from0 w with rfl | h | ⟨h, h'⟩
    · exact .refl
    · exact .single h
    · exact .tail (.single h) h'
  exact h1.trans h2

/-- Supplement: for every `k ≥ 3` the conclusion also fails for a strongly connected digraph. In
fact no number of edge-disjoint cycles covers its vertices. -/
theorem false_for_strongly_connected (k : ℕ) (hk : 3 ≤ k) :
    ∃ G : Digraph (Fin 12), (∀ v, ¬ G.Adj v v) ∧ (∀ u w, Relation.ReflTransGen G.Adj u w) ∧
      MinSemidegreeAtLeast G ((Fintype.card (Fin 12) : ℚ) / k) ∧
      ∀ m, ¬ CoveredByEdgeDisjointCycles G m := by
  refine ⟨G12, fun v hv => hv.1 rfl, G12_strong,
    semideg (d := 4) (by omega) (by omega) adj12 (by decide), ?_⟩
  rintro m ⟨r, -, C, hd, hC⟩
  obtain ⟨i, hi⟩ := hC 5
  obtain ⟨j, hj⟩ := hC 6
  by_cases hij : i = j
  · subst hij
    exact not_both _ hi hj
  · exact Set.disjoint_left.mp (hd i j hij) (back_mem _ (.inl rfl) hi) (back_mem _ (.inr rfl) hj)

/-- Conjecture 9.2 is false. -/
theorem solution : ¬ Statement := fun h => false_for_every_k 3 le_rfl (h 3 (by norm_num))

end Swarm
