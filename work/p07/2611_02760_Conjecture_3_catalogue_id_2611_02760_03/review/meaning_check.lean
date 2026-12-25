import Mathlib

namespace Swarm

/-- An oriented graph: a digraph without loops and without pairs of opposite arcs. -/
def IsOriented {V : Type*} (G : Digraph V) : Prop :=
  ∀ u v, G.Adj u v → ¬ G.Adj v u

/-- Weakly connected: the underlying undirected graph is connected. -/
def WeaklyConnected {V : Type*} (G : Digraph V) : Prop :=
  (SimpleGraph.fromRel G.Adj).Connected

/-- A (not necessarily induced) subgraph of `G`: a set of vertices and a set of arcs of `G`
with both ends in the vertex set. -/
@[ext] structure Sub {V : Type*} (G : Digraph V) where
  verts : Set V
  arcs : Set (V × V)
  arcs_sub : ∀ a ∈ arcs, G.Adj a.1 a.2 ∧ a.1 ∈ verts ∧ a.2 ∈ verts

/-- The subgraph `S` of `G` is isomorphic to `F`. -/
def Sub.IsCopy {V W : Type*} {G : Digraph V} (F : Digraph W) (S : Sub G) : Prop :=
  ∃ e : W ≃ S.verts, ∀ x y, F.Adj x y ↔ ((e x : V), (e y : V)) ∈ S.arcs

/-- The `F`-degree of `v`: the number of subgraphs of `G` isomorphic to `F` that contain `v`. -/
noncomputable def fDegree {V W : Type*} (F : Digraph W) (G : Digraph V) (v : V) : ℕ :=
  Nat.card {S : Sub G // S.IsCopy F ∧ v ∈ S.verts}

/-- `G` is `F`-irregular: distinct vertices have distinct `F`-degrees. -/
def FIrregular {V W : Type*} (F : Digraph W) (G : Digraph V) : Prop :=
  Function.Injective (fDegree F G)

/-- Conjecture 3 of arXiv:2611.02760 (Dovzhenok, Lukashenko, Filiuta): for every weakly connected
oriented graph `F` of order at least 3 there are infinitely many `F`-irregular oriented graphs.
Up to isomorphism there are finitely many graphs of each order, so "infinitely many" is
expressed by unbounded orders. -/
def Statement : Prop :=
  ∀ (k : ℕ) (F : Digraph (Fin k)), 3 ≤ k → IsOriented F → WeaklyConnected F →
    ∀ m : ℕ, ∃ n ≥ m, ∃ G : Digraph (Fin n), IsOriented G ∧ FIrregular F G

/-! Reviewer's sanity lemmas about the definitions (not part of the proof). -/

/-- No loops in an oriented graph. -/
theorem noLoop {V : Type*} {G : Digraph V} (h : IsOriented G) (v : V) : ¬ G.Adj v v :=
  fun a => h v v a a

/-- The graph used for weak connectivity is the underlying graph. -/
theorem underlying {V : Type*} {G : Digraph V} (h : IsOriented G) (u v : V) :
    (SimpleGraph.fromRel G.Adj).Adj u v ↔ (G.Adj u v ∨ G.Adj v u) := by
  rw [SimpleGraph.fromRel_adj]
  refine ⟨fun x => x.2, fun x => ⟨?_, x⟩⟩
  rintro rfl
  exact x.elim (noLoop h _) (noLoop h _)

/-- `Nat.card` in `fDegree` is an honest count: there are finitely many subgraphs. -/
theorem finiteSub {n : ℕ} (G : Digraph (Fin n)) : Finite (Sub G) :=
  Finite.of_injective (fun S : Sub G => (S.verts, S.arcs)) (by
    intro S T h
    simp only [Prod.mk.injEq] at h
    exact Sub.ext h.1 h.2)

/-- Isomorphism of digraphs. -/
def Iso {V W : Type*} (G : Digraph V) (H : Digraph W) : Prop :=
  ∃ e : V ≃ W, ∀ x y, G.Adj x y ↔ H.Adj (e x) (e y)

/-- The degree depends only on the isomorphism type of the pattern. -/
theorem fDegree_iso {V W W' : Type*} {F : Digraph W} {F' : Digraph W'} (h : Iso F F')
    (G : Digraph V) (v : V) : fDegree F G v = fDegree F' G v := by
  obtain ⟨e, he⟩ := h
  have : ∀ S : Sub G, S.IsCopy F ↔ S.IsCopy F' := by
    intro S
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨e.symm.trans g, fun x y => ?_⟩
      have := he (e.symm x) (e.symm y)
      simp only [Equiv.apply_symm_apply] at this
      rw [← this, hg]; rfl
    · rintro ⟨g, hg⟩
      exact ⟨e.trans g, fun x y => by rw [he, hg]; rfl⟩
  unfold fDegree
  simp only [this]

/-- The paper's wording: any finite pattern type, and infinitely many pairwise
non-isomorphic irregular graphs. -/
theorem literal (hS : Statement) {W : Type*} [Finite W] (F : Digraph W) (h3 : 3 ≤ Nat.card W)
    (hF : IsOriented F) (hc : WeaklyConnected F) :
    ∃ (n : ℕ → ℕ) (G : ∀ i, Digraph (Fin (n i))),
      (∀ i, IsOriented (G i) ∧ FIrregular F (G i)) ∧ ∀ i j, i ≠ j → ¬ Iso (G i) (G j) := by
  let e : W ≃ Fin (Nat.card W) := Finite.equivFin W
  let F' : Digraph (Fin (Nat.card W)) := ⟨fun x y => F.Adj (e.symm x) (e.symm y)⟩
  have hi : Iso F F' := ⟨e, fun x y => by simp [F']⟩
  have hF' : IsOriented F' := fun u v h => hF _ _ h
  have hc' : WeaklyConnected F' := by
    let g : SimpleGraph.fromRel F.Adj ≃g SimpleGraph.fromRel F'.Adj :=
      ⟨e, by intro a b; simp [SimpleGraph.fromRel_adj, F']⟩
    exact g.connected_iff.1 hc
  choose N hN G hG using hS _ F' h3 hF' hc'
  -- orders m 0 < m 1 < ..., each new bound exceeding the previous order
  let m : ℕ → ℕ := fun i => Nat.rec 0 (fun _ p => N p + 1) i
  have hm : StrictMono fun i => N (m i) := by
    apply strictMono_nat_of_lt_succ
    intro i
    exact Nat.lt_of_succ_le (hN (m (i + 1)))
  refine ⟨fun i => N (m i), fun i => G (m i), fun i => ⟨(hG _).1, ?_⟩, ?_⟩
  · intro x y h
    apply (hG (m i)).2
    rw [← fDegree_iso hi, ← fDegree_iso hi]; exact h
  · rintro i j hij ⟨f, -⟩
    exact hij (hm.injective (by simpa using Fintype.card_congr f))

#print axioms literal
end Swarm
