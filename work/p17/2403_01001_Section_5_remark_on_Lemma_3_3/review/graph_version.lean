import Mathlib

namespace Swarm

open Hypergraph

/-- The set of vertices on fire at the end of round `r` when the arsonist burns `s 0, s 1, ...` in
rounds `1, 2, ...`. Nothing burns before round 1. In round `r + 1` the burned vertices stay burned,
the source `s r` is set on fire, and fire spreads to every vertex `v` for which there is a
non-singleton edge `e ∋ v` all of whose other vertices were on fire at the end of round `r`. -/
def fire {α : Type} (H : Hypergraph α) (s : ℕ → α) : ℕ → Set α
  | 0 => ∅
  | r + 1 => fire H s r ∪
      {v | ∃ e ∈ H.edgeSet, e.Nontrivial ∧ v ∈ e ∧ e \ {v} ⊆ fire H s r} ∪ {s r}

/-- `s 0, ..., s (k-1)` is a burning sequence of length `k` for `H`: every source is a vertex that
was not yet on fire at the end of the previous round (the sequence is valid), and after round `k`
every vertex is on fire. -/
def IsBurningSequence {α : Type} (H : Hypergraph α) (k : ℕ) (s : ℕ → α) : Prop :=
  (∀ r < k, s r ∈ H.vertexSet \ fire H s r) ∧ H.vertexSet ⊆ fire H s k

/-- The burning number `b(H)`: the minimum length of a burning sequence. -/
noncomputable def burningNumber {α : Type} (H : Hypergraph α) : ℕ :=
  sInf {k | ∃ s : ℕ → α, IsBurningSequence H k s}

/-- `x` and `y` are connected in `H`: they are joined by a chain of vertices in which consecutive
ones lie in a common edge. -/
def Joined {α : Type} (H : Hypergraph α) : α → α → Prop := Relation.ReflTransGen H.Adj

/-- A hypergraph is connected if any two of its vertices are joined. -/
def IsConnected {α : Type} (H : Hypergraph α) : Prop :=
  ∀ x ∈ H.vertexSet, ∀ y ∈ H.vertexSet, Joined H x y

/-- The vertex sets of the connected components of `H`. -/
def components {α : Type} (H : Hypergraph α) : Set (Set α) :=
  {C | ∃ x ∈ H.vertexSet, C = {y | y ∈ H.vertexSet ∧ Joined H x y}}

/-- The subhypergraph `H[C]` with vertex set `C` (more precisely `V(H) ∩ C`) and all edges of `H`
that are contained in `C`. For `C` a member of `components H` this is a connected component. -/
def sub {α : Type} (H : Hypergraph α) (C : Set α) : Hypergraph α where
  vertexSet := H.vertexSet ∩ C
  edgeSet := {e | e ∈ H.edgeSet ∧ e ⊆ C}
  subset_vertexSet_of_mem_edgeSet' := fun _ he =>
    Set.subset_inter (H.subset_vertexSet_of_mem_edgeSet' he.1) he.2

/-- A. C. Burgess, C. W. Jones, D. A. Pike, "Extending Graph Burning to Hypergraphs"
(arXiv:2403.01001), Section 5, remark on Lemma 3.3: the bound
`b(H) ≤ b(G₁) + ... + b(G_k) - k + 1` holds for every (finite) disconnected hypergraph `H` with
connected components `G₁, ..., G_k` that has at most one isolated vertex. The inequality is written
as `b(H) + k ≤ b(G₁) + ... + b(G_k) + 1` to avoid subtraction of natural numbers. -/
def Statement : Prop :=
  ∀ (α : Type) (H : Hypergraph α), H.vertexSet.Finite → ¬ IsConnected H →
    {v | v ∈ H.vertexSet ∧ H.IsIsolated v}.ncard ≤ 1 →
    burningNumber H + (components H).ncard ≤
      (∑ᶠ C ∈ components H, burningNumber (sub H C)) + 1

/-- The counterexample: the path `0 - 1 - 2 - 3` together with the isolated vertex `4`. -/
def P4K1 : Hypergraph (Fin 5) where
  vertexSet := Set.univ
  edgeSet := {{0, 1}, {1, 2}, {2, 3}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ => Set.subset_univ _

/-- Adjacency in the path `0 - 1 - 2 - 3`, as a decidable relation. -/
def nb (v u : Fin 5) : Prop :=
  (v = 0 ∧ u = 1) ∨ (v = 1 ∧ u = 0) ∨ (v = 1 ∧ u = 2) ∨ (v = 2 ∧ u = 1) ∨
    (v = 2 ∧ u = 3) ∨ (v = 3 ∧ u = 2)

instance : DecidableRel nb := fun v u => by unfold nb; infer_instance

lemma spread_pair {a b : Fin 5} (hab : a ≠ b) (v : Fin 5) (F : Set (Fin 5)) :
    (({a, b} : Set (Fin 5)).Nontrivial ∧ v ∈ ({a, b} : Set (Fin 5)) ∧
      ({a, b} : Set (Fin 5)) \ {v} ⊆ F) ↔ (v = a ∧ b ∈ F) ∨ (v = b ∧ a ∈ F) := by
  constructor
  · rintro ⟨-, hv, hF⟩
    rcases hv with rfl | rfl
    · exact Or.inl ⟨rfl, hF ⟨by simp, by simpa using hab.symm⟩⟩
    · exact Or.inr ⟨rfl, hF ⟨by simp, by simpa using hab⟩⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · refine ⟨Set.nontrivial_pair hab, by simp, ?_⟩
      rintro x ⟨rfl | rfl, hx⟩
      · exact absurd rfl hx
      · exact h
    · refine ⟨Set.nontrivial_pair hab, by simp, ?_⟩
      rintro x ⟨rfl | rfl, hx⟩
      · exact h
      · exact absurd rfl hx

lemma spread_iff (v : Fin 5) (F : Set (Fin 5)) :
    (∃ e ∈ P4K1.edgeSet, e.Nontrivial ∧ v ∈ e ∧ e \ {v} ⊆ F) ↔ ∃ u ∈ F, nb v u := by
  have h01 := spread_pair (a := 0) (b := 1) (by decide) v F
  have h12 := spread_pair (a := 1) (b := 2) (by decide) v F
  have h23 := spread_pair (a := 2) (b := 3) (by decide) v F
  have : (∃ e ∈ P4K1.edgeSet, e.Nontrivial ∧ v ∈ e ∧ e \ {v} ⊆ F) ↔
      ((v = 0 ∧ 1 ∈ F) ∨ (v = 1 ∧ 0 ∈ F)) ∨ ((v = 1 ∧ 2 ∈ F) ∨ (v = 2 ∧ 1 ∈ F)) ∨
        ((v = 2 ∧ 3 ∈ F) ∨ (v = 3 ∧ 2 ∈ F)) := by
    rw [← h01, ← h12, ← h23]
    simp only [P4K1, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
  rw [this]
  unfold nb
  constructor
  · rintro ((⟨h, h'⟩ | ⟨h, h'⟩) | (⟨h, h'⟩ | ⟨h, h'⟩) | (⟨h, h'⟩ | ⟨h, h'⟩)) <;>
      exact ⟨_, h', by simp [h]⟩
  · rintro ⟨u, hu, (⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩)⟩ <;> simp [h, hu]

lemma mem_fire_succ (s : ℕ → Fin 5) (r : ℕ) (v : Fin 5) :
    v ∈ fire P4K1 s (r + 1) ↔ v ∈ fire P4K1 s r ∨ (∃ u ∈ fire P4K1 s r, nb v u) ∨ v = s r := by
  rw [← spread_iff]
  simp only [fire, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, or_assoc]

lemma mem_fire_one (s : ℕ → Fin 5) (v : Fin 5) : v ∈ fire P4K1 s 1 ↔ v = s 0 := by
  rw [mem_fire_succ]; simp [fire]

lemma mem_fire_two (s : ℕ → Fin 5) (v : Fin 5) :
    v ∈ fire P4K1 s 2 ↔ v = s 0 ∨ nb v (s 0) ∨ v = s 1 := by
  rw [mem_fire_succ]; simp [mem_fire_one]

/-- The path component, as a vertex set. -/
def P : Set (Fin 5) := {v | v ≠ 4}

/-- `b(P₄ + K₁) ≥ 3`: two rounds burn at most four vertices. -/
lemma three_le : 3 ≤ burningNumber P4K1 := by
  refine le_csInf ?_ ?_
  · refine ⟨3, fun n => if n = 0 then 1 else if n = 1 then 4 else 3, ?_, ?_⟩
    · intro r hr
      refine ⟨Set.mem_univ _, ?_⟩
      interval_cases r
      · simp [fire]
      · rw [mem_fire_one]; decide
      · rw [mem_fire_two]; decide
    · intro v _
      rw [mem_fire_succ]
      simp only [mem_fire_two]
      clear * -
      revert v
      decide
  · rintro k ⟨s, -, hs⟩
    by_contra hk
    have hk : k < 3 := by omega
    interval_cases k
    · exact hs (Set.mem_univ 0)
    · have h0 := (mem_fire_one s 0).1 (hs (Set.mem_univ _))
      have h1 := (mem_fire_one s 1).1 (hs (Set.mem_univ _))
      exact absurd (h0.trans h1.symm) (by decide)
    · have h : ∀ v, v = s 0 ∨ nb v (s 0) ∨ v = s 1 :=
        fun v => (mem_fire_two s v).1 (hs (Set.mem_univ v))
      revert h
      generalize s 0 = a
      generalize s 1 = b
      revert a b
      decide

lemma sub_P_edges : (sub P4K1 P).edgeSet = P4K1.edgeSet := by
  ext e
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    rcases h with rfl | rfl | rfl <;> intro x hx <;> rcases hx with rfl | rfl <;>
      simp [P]

lemma fire_sub_P (s : ℕ → Fin 5) (r : ℕ) : fire (sub P4K1 P) s r = fire P4K1 s r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [fire, ih, sub_P_edges]

lemma b_path : burningNumber (sub P4K1 P) ≤ 2 := by
  refine Nat.sInf_le ⟨fun n => if n = 0 then 1 else 3, ?_, ?_⟩
  · intro r hr
    rw [fire_sub_P]
    interval_cases r
    · exact ⟨⟨Set.mem_univ _, by simp [P]⟩, by simp [fire]⟩
    · exact ⟨⟨Set.mem_univ _, by simp [P]⟩, by rw [mem_fire_one]; decide⟩
  · rintro v ⟨-, hv⟩
    rw [fire_sub_P, mem_fire_two]
    replace hv : v ≠ 4 := hv
    revert v
    decide

lemma b_point : burningNumber (sub P4K1 {4}) ≤ 1 := by
  refine Nat.sInf_le ⟨fun _ => 4, ?_, ?_⟩
  · intro r hr
    interval_cases r
    exact ⟨⟨Set.mem_univ _, rfl⟩, by simp [fire]⟩
  · rintro v ⟨-, hv⟩
    exact Or.inr hv

lemma adj_iff (x y : Fin 5) : P4K1.Adj x y ↔
    ((x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1)) ∨ ((x = 1 ∨ x = 2) ∧ (y = 1 ∨ y = 2)) ∨
      ((x = 2 ∨ x = 3) ∧ (y = 2 ∨ y = 3)) := by
  simp [Hypergraph.Adj, P4K1]

/-- Joined vertices lie on the same side of the partition into the path and the vertex `4`. -/
lemma joined_iff (x y : Fin 5) : Joined P4K1 x y ↔ (x = 4 ↔ y = 4) := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ h ih =>
      rw [ih]
      rw [adj_iff] at h
      rename_i b c _
      clear ih
      revert h
      clear * -
      revert b c
      decide
  · have h01 : P4K1.Adj 0 1 := by rw [adj_iff]; decide
    have h12 : P4K1.Adj 1 2 := by rw [adj_iff]; decide
    have h23 : P4K1.Adj 2 3 := by rw [adj_iff]; decide
    have to0 : ∀ z : Fin 5, z ≠ 4 → Joined P4K1 0 z ∧ Joined P4K1 z 0 := by
      intro z hz
      have hz' : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by revert z; decide
      rcases hz' with rfl | rfl | rfl | rfl
      · exact ⟨.refl, .refl⟩
      · exact ⟨.single h01, .single h01.symm⟩
      · exact ⟨(Relation.ReflTransGen.single h01).tail h12,
          (Relation.ReflTransGen.single h12.symm).tail h01.symm⟩
      · exact ⟨((Relation.ReflTransGen.single h01).tail h12).tail h23,
          ((Relation.ReflTransGen.single h23.symm).tail h12.symm).tail h01.symm⟩
    intro h
    by_cases hx : x = 4
    · rw [hx, h.1 hx]; exact Relation.ReflTransGen.refl
    · exact (to0 x hx).2.trans (to0 y (fun hy => hx (h.2 hy))).1

lemma components_eq : components P4K1 = {P, {4}} := by
  ext C
  simp only [components, joined_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, -, rfl⟩
    by_cases hx : x = 4
    · right; ext y; simp [hx, P4K1]
    · left; ext y; simp [hx, P4K1, P]
  · rintro (rfl | rfl)
    · exact ⟨0, Set.mem_univ _, by ext y; simp [P4K1, P]⟩
    · exact ⟨4, Set.mem_univ _, by ext y; simp [P4K1]⟩

lemma P_ne : P ≠ {4} := by
  intro h
  have : (4 : Fin 5) ∈ P := by rw [h]; rfl
  exact this rfl

lemma isolated_iff (v : Fin 5) : P4K1.IsIsolated v ↔ v = 4 := by
  simp only [Hypergraph.IsIsolated, P4K1, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq]
  revert v
  decide

/-- The remark is false: `H = P₄ + K₁` has `b(H) ≥ 3`, but `b(P₄) + b(K₁) - 2 + 1 ≤ 2`. -/
theorem solution : ¬ Statement := by
  intro h
  have h1 := h (Fin 5) P4K1 (Set.toFinite _)
    (fun hc => absurd ((joined_iff 0 4).1 (hc 0 (Set.mem_univ _) 4 (Set.mem_univ _))) (by decide))
    (by
      have : {v | v ∈ P4K1.vertexSet ∧ P4K1.IsIsolated v} = {4} := by
        ext v
        simp only [isolated_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun h => h.2, fun h => ⟨Set.mem_univ _, h⟩⟩
      rw [this, Set.ncard_singleton])
  rw [components_eq, Set.ncard_pair P_ne, finsum_mem_pair P_ne] at h1
  have := three_le
  have := b_path
  have := b_point
  omega

/-- Review check: the remark restricted to hypergraphs all of whose edges have exactly two vertices
(finite simple graphs). -/
def StatementGraph : Prop :=
  ∀ (α : Type) (H : Hypergraph α), H.vertexSet.Finite → (∀ e ∈ H.edgeSet, e.ncard = 2) →
    ¬ IsConnected H → {v | v ∈ H.vertexSet ∧ H.IsIsolated v}.ncard ≤ 1 →
    burningNumber H + (components H).ncard ≤
      (∑ᶠ C ∈ components H, burningNumber (sub H C)) + 1

theorem not_statementGraph : ¬ StatementGraph := by
  intro h
  have h1 := h (Fin 5) P4K1 (Set.toFinite _)
    (by
      intro e he
      simp only [P4K1, Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl <;> exact Set.ncard_pair (by decide))
    (fun hc => absurd ((joined_iff 0 4).1 (hc 0 (Set.mem_univ _) 4 (Set.mem_univ _))) (by decide))
    (by
      have : {v | v ∈ P4K1.vertexSet ∧ P4K1.IsIsolated v} = {4} := by
        ext v
        simp only [isolated_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun h => h.2, fun h => ⟨Set.mem_univ _, h⟩⟩
      rw [this, Set.ncard_singleton])
  rw [components_eq, Set.ncard_pair P_ne, finsum_mem_pair P_ne] at h1
  have := three_le
  have := b_path
  have := b_point
  omega

end Swarm

#print axioms Swarm.not_statementGraph
