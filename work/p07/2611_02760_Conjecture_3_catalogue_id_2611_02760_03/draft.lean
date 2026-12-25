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

/-- Embeddings of `F` in `G`: injective arc-preserving maps. -/
def Emb {V W : Type*} (F : Digraph W) (G : Digraph V) : Type _ :=
  {φ : W → V // Function.Injective φ ∧ ∀ x y, F.Adj x y → G.Adj (φ x) (φ y)}

/-- The number of embeddings whose image contains `v` (the function `t` of the write-up). -/
noncomputable def embDegree {V W : Type*} (F : Digraph W) (G : Digraph V) (v : V) : ℕ :=
  Nat.card {φ : Emb F G // v ∈ Set.range φ.1}

/-- The copy of `F` that is the image of an embedding. -/
def Emb.image {V W : Type*} {F : Digraph W} {G : Digraph V} (φ : Emb F G) : Sub G where
  verts := Set.range φ.1
  arcs := {a | ∃ x y, F.Adj x y ∧ (φ.1 x, φ.1 y) = a}
  arcs_sub := by
    rintro _ ⟨x, y, h, rfl⟩
    exact ⟨φ.2.2 x y h, ⟨x, rfl⟩, ⟨y, rfl⟩⟩

theorem Emb.image_isCopy {V W : Type*} {F : Digraph W} {G : Digraph V} (φ : Emb F G) :
    φ.image.IsCopy F := by
  refine ⟨Equiv.ofInjective φ.1 φ.2.1, fun x y => ⟨fun h => ⟨x, y, h, rfl⟩, ?_⟩⟩
  rintro ⟨x', y', h, e⟩
  have h1 : φ.1 x' = φ.1 x := congrArg Prod.fst e
  have h2 : φ.1 y' = φ.1 y := congrArg Prod.snd e
  rwa [φ.2.1 h1, φ.2.1 h2] at h

/-- Automorphisms of `F`. -/
def AutF {W : Type*} (F : Digraph W) : Type _ :=
  {σ : W ≃ W // ∀ x y, F.Adj x y ↔ F.Adj (σ x) (σ y)}

/-- Embeddings with a given copy as image correspond to automorphisms of `F`. -/
theorem card_fiber {V W : Type*} {F : Digraph W} {G : Digraph V} (S : Sub G)
    (hS : S.IsCopy F) : Nonempty ({φ : Emb F G // φ.image = S} ≃ AutF F) := by
  obtain ⟨e, he⟩ := hS
  have key : ∀ φ : Emb F G, φ.image = S → (∀ x, φ.1 x ∈ S.verts) := by
    rintro φ rfl x; exact ⟨x, rfl⟩
  have arc : ∀ φ : Emb F G, φ.image = S → ∀ x y, F.Adj x y ↔ (φ.1 x, φ.1 y) ∈ S.arcs := by
    rintro φ rfl x y
    refine ⟨fun h => ⟨x, y, h, rfl⟩, ?_⟩
    rintro ⟨x', y', h, e⟩
    have h1 : φ.1 x' = φ.1 x := congrArg Prod.fst e
    have h2 : φ.1 y' = φ.1 y := congrArg Prod.snd e
    rwa [φ.2.1 h1, φ.2.1 h2] at h
  have bij : ∀ (φ : Emb F G) (h : φ.image = S),
      Function.Bijective (fun x => e.symm ⟨φ.1 x, key φ h x⟩) := by
    intro φ h
    refine ⟨fun x y hxy => φ.2.1 (by simpa using hxy), fun w => ?_⟩
    have : (e w : V) ∈ φ.image.verts := by rw [h]; exact (e w).2
    obtain ⟨x, hx⟩ := this
    exact ⟨x, by simp [hx]⟩
  refine ⟨{
    toFun := fun φ => ⟨Equiv.ofBijective _ (bij φ.1 φ.2), fun x y => ?_⟩
    invFun := fun σ => ⟨⟨fun x => (e (σ.1 x) : V), ?_, ?_⟩, ?_⟩
    left_inv := ?_
    right_inv := ?_ }⟩
  · rw [arc φ.1 φ.2, he]; simp
  · intro x y h; exact σ.1.injective (e.injective (Subtype.ext h))
  · intro x y h
    exact (S.arcs_sub _ ((he _ _).1 ((σ.2 x y).1 h))).1
  · ext a
    · constructor
      · rintro ⟨x, rfl⟩; exact (e (σ.1 x)).2
      · intro ha; exact ⟨σ.1.symm (e.symm ⟨a, ha⟩), by simp⟩
    · constructor
      · rintro ⟨x, y, h, rfl⟩; exact (he _ _).1 ((σ.2 x y).1 h)
      · intro ha
        obtain ⟨_, h1, h2⟩ := S.arcs_sub a ha
        refine ⟨σ.1.symm (e.symm ⟨a.1, h1⟩), σ.1.symm (e.symm ⟨a.2, h2⟩), ?_, by simp⟩
        rw [σ.2, he]; simpa using ha
  · rintro ⟨φ, h⟩; apply Subtype.ext; apply Subtype.ext; funext x; simp
  · rintro ⟨σ, h⟩; apply Subtype.ext; ext x; simp

/-- `t(v) = |Aut F| * deg_F(v)`. -/
theorem embDegree_eq {V W : Type*} [Finite V] [Finite W] (F : Digraph W) (G : Digraph V) (v : V) :
    embDegree F G v = Nat.card (AutF F) * fDegree F G v := by
  classical
  have e1 : {φ : Emb F G // v ∈ Set.range φ.1} ≃
      Σ S : {S : Sub G // S.IsCopy F ∧ v ∈ S.verts}, {φ : Emb F G // φ.image = S.1} :=
    { toFun := fun φ => ⟨⟨φ.1.image, φ.1.image_isCopy, φ.2⟩, ⟨φ.1, rfl⟩⟩
      invFun := fun p => ⟨p.2.1, by
        have h := p.1.2.2; rw [← p.2.2] at h; exact h⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨S, hS⟩, ⟨φ, h⟩⟩
        dsimp only at h
        subst h
        rfl }
  have e2 : (Σ S : {S : Sub G // S.IsCopy F ∧ v ∈ S.verts}, {φ : Emb F G // φ.image = S.1}) ≃
      {S : Sub G // S.IsCopy F ∧ v ∈ S.verts} × AutF F :=
    (Equiv.sigmaCongrRight fun S : {S : Sub G // S.IsCopy F ∧ v ∈ S.verts} =>
      (card_fiber S.1 S.2.1).some).trans (Equiv.sigmaEquivProd _ _)
  rw [embDegree, Nat.card_congr (e1.trans e2), Nat.card_prod, mul_comm]; rfl

/-- It suffices to make the embedding count injective. -/
theorem fIrregular_of_embDegree {V W : Type*} [Finite V] [Finite W] (F : Digraph W)
    (G : Digraph V) (h : Function.Injective (embDegree F G)) : FIrregular F G := by
  intro u v huv
  exact h (by rw [embDegree_eq, embDegree_eq, huv])

/-- MISSING STEP: the host graph of Section 2 of the write-up. -/
theorem exists_host (k : ℕ) (F : Digraph (Fin k)) (hk : 3 ≤ k) (hF : IsOriented F)
    (hc : WeaklyConnected F) (m : ℕ) :
    ∃ n ≥ m, ∃ G : Digraph (Fin n), IsOriented G ∧ Function.Injective (embDegree F G) := by
  sorry

theorem solution : Statement := by
  intro k F hk hF hc m
  obtain ⟨n, hn, G, hG, hi⟩ := exists_host k F hk hF hc m
  exact ⟨n, hn, G, hG, fIrregular_of_embDegree F G hi⟩

end Swarm
