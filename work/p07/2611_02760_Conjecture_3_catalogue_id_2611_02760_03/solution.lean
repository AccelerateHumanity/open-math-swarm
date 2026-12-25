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

/-! ### Counting embeddings inside a finite vertex set -/

section Counting

open Classical in
/-- Injective arc-preserving maps from `F` to the relation `A` with values in `V`. -/
noncomputable def EmbS {k : ℕ} {U : Type} (F : Digraph (Fin k)) (A : U → U → Prop) (V : Finset U) :
    Finset (Fin k → U) :=
  (Fintype.piFinset fun _ => V).filter
    (fun φ => Function.Injective φ ∧ ∀ w w', F.Adj w w' → A (φ w) (φ w'))

open Classical in
/-- The number of embeddings through `u`. -/
noncomputable def tc {k : ℕ} {U : Type} (F : Digraph (Fin k)) (A : U → U → Prop) (V : Finset U)
    (u : U) : ℕ := ((EmbS F A V).filter (fun φ => ∃ w, φ w = u)).card

theorem mem_EmbS {k : ℕ} {U : Type} {F : Digraph (Fin k)} {A : U → U → Prop} {V : Finset U}
    {φ : Fin k → U} : φ ∈ EmbS F A V ↔ (∀ w, φ w ∈ V) ∧ Function.Injective φ ∧
      ∀ w w', F.Adj w w' → A (φ w) (φ w') := by
  classical
  simp [EmbS, Fintype.mem_piFinset]

open Classical in
theorem card_fix {k : ℕ} {U : Type} (V : Finset U) (P0 : Finset (Fin k)) (r : Fin k → U) :
    ((Fintype.piFinset fun _ : Fin k => V).filter (fun φ => ∀ w ∈ P0, φ w = r w)).card
      ≤ V.card ^ (k - P0.card) := by
  have h1 : ((Fintype.piFinset fun _ : Fin k => V).filter (fun φ => ∀ w ∈ P0, φ w = r w)) ⊆
      Fintype.piFinset (fun w => if w ∈ P0 then {r w} else V) := by
    intro φ hφ
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hφ ⊢
    intro w
    by_cases hw : w ∈ P0
    · simp [hw, hφ.2 w hw]
    · simp [hw, hφ.1 w]
  refine (Finset.card_le_card h1).trans ?_
  rw [Fintype.card_piFinset]
  have : ∀ w : Fin k, (if w ∈ P0 then ({r w} : Finset U) else V).card
      = if w ∈ P0 then 1 else V.card := by
    intro w; split_ifs <;> simp
  simp only [this]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const_one, one_mul, Finset.prod_const]
  apply le_of_eq
  congr 1
  have : (Finset.univ.filter (fun w => w ∉ P0)) = P0ᶜ := by ext; simp
  rw [this, Finset.card_compl, Fintype.card_fin]

open Classical in
theorem card_cover {k j : ℕ} {U : Type} (V : Finset U) (zs : Fin j → U)
    (hz : Function.Injective zs) :
    ((Fintype.piFinset fun _ : Fin k => V).filter (fun φ => ∀ i, ∃ w, φ w = zs i)).card * V.card ^ j
      ≤ k ^ j * V.card ^ k := by
  have h1 : ((Fintype.piFinset fun _ : Fin k => V).filter (fun φ => ∀ i, ∃ w, φ w = zs i)) ⊆
      (Finset.univ : Finset (Fin j → Fin k)).biUnion (fun p =>
        (Fintype.piFinset fun _ : Fin k => V).filter (fun φ => ∀ i, φ (p i) = zs i)) := by
    intro φ hφ
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and] at hφ ⊢
    choose p hp using hφ.2
    exact ⟨p, hφ.1, hp⟩
  have h2 : ∀ p : Fin j → Fin k,
      ((Fintype.piFinset fun _ : Fin k => V).filter (fun φ => ∀ i, φ (p i) = zs i)).card
        * V.card ^ j ≤ V.card ^ k := by
    intro p
    rcases Finset.eq_empty_or_nonempty
      ((Fintype.piFinset fun _ : Fin k => V).filter (fun φ => ∀ i, φ (p i) = zs i)) with h | ⟨ψ, hψ⟩
    · rw [h]; simp
    · simp only [Finset.mem_filter] at hψ
      have pinj : Function.Injective p := by
        intro a b hab
        apply hz
        rw [← hψ.2 a, ← hψ.2 b, hab]
      have hc : (Finset.univ.image p).card = j := by
        rw [Finset.card_image_of_injective _ pinj]; simp
      have hjk : j ≤ k := by simpa using Fintype.card_le_of_injective p pinj
      have h3 := card_fix V (Finset.univ.image p) ψ
      rw [hc] at h3
      have h4 : ((Fintype.piFinset fun _ : Fin k => V).filter (fun φ => ∀ i, φ (p i) = zs i)) ⊆
          ((Fintype.piFinset fun _ : Fin k => V).filter
            (fun φ => ∀ w ∈ Finset.univ.image p, φ w = ψ w)) := by
        intro φ hφ
        simp only [Finset.mem_filter] at hφ ⊢
        refine ⟨hφ.1, ?_⟩
        intro w hw
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hw
        obtain ⟨i, rfl⟩ := hw
        rw [hφ.2, hψ.2]
      calc _ ≤ V.card ^ (k - j) * V.card ^ j :=
            Nat.mul_le_mul_right _ ((Finset.card_le_card h4).trans h3)
        _ = V.card ^ k := by rw [← pow_add, Nat.sub_add_cancel hjk]
  calc _ ≤ (∑ p : Fin j → Fin k,
        ((Fintype.piFinset fun _ : Fin k => V).filter (fun φ => ∀ i, φ (p i) = zs i)).card)
          * V.card ^ j := Nat.mul_le_mul_right _
            ((Finset.card_le_card h1).trans Finset.card_biUnion_le)
    _ ≤ ∑ p : Fin j → Fin k, V.card ^ k := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun p _ => h2 p
    _ = k ^ j * V.card ^ k := by simp

open Classical in
/-- Comparison of two vertices through an involution of the vertex set. -/
theorem transfer {k : ℕ} {U : Type} {F : Digraph (Fin k)} {A : U → U → Prop} {V : Finset U}
    (σ : U → U) (hσ : Function.Involutive σ) {u u' : U} (huu : σ u = u')
    (Gd Bd : Finset (Fin k → U))
    (hG : ∀ φ ∈ Gd, φ ∈ EmbS F A V ∧ (∃ w, φ w = u) ∧ (∀ w, φ w ≠ u') ∧ σ ∘ φ ∉ EmbS F A V)
    (hB : ∀ φ ∈ EmbS F A V, (∃ w, φ w = u') → (∀ w, φ w ≠ u) → σ ∘ φ ∉ EmbS F A V → φ ∈ Bd) :
    tc F A V u' + Gd.card ≤ tc F A V u + Bd.card := by
  have hu' : σ u' = u := by rw [← huu, hσ]
  set E := EmbS F A V
  have e1 : tc F A V u = (E.filter (fun φ => (∃ w, φ w = u) ∧ ∃ w, φ w = u')).card +
      (E.filter (fun φ => (∃ w, φ w = u) ∧ ¬ ∃ w, φ w = u')).card := by
    rw [tc, ← Finset.card_filter_add_card_filter_not (fun φ => ∃ w, φ w = u'),
      Finset.filter_filter, Finset.filter_filter]
  have e2 : tc F A V u' = (E.filter (fun φ => (∃ w, φ w = u) ∧ ∃ w, φ w = u')).card +
      (E.filter (fun φ => (∃ w, φ w = u') ∧ ¬ ∃ w, φ w = u)).card := by
    rw [tc, ← Finset.card_filter_add_card_filter_not (fun φ => ∃ w, φ w = u),
      Finset.filter_filter, Finset.filter_filter]
    congr 2
    ext φ; simp only [Finset.mem_filter]; tauto
  have e3 : (E.filter (fun φ => (∃ w, φ w = u') ∧ ¬ ∃ w, φ w = u)).card ≤
      ((E.filter (fun φ => (∃ w, φ w = u) ∧ ¬ ∃ w, φ w = u')) \ Gd).card + Bd.card := by
    rw [← Finset.card_filter_add_card_filter_not (fun φ => σ ∘ φ ∈ E)]
    apply Nat.add_le_add
    · apply Finset.card_le_card_of_injOn (fun φ => σ ∘ φ)
      · intro φ hφ
        simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq] at hφ
        obtain ⟨⟨h1, ⟨w, hw⟩, h3⟩, h4⟩ := hφ
        simp only [Finset.coe_sdiff, Finset.coe_filter, Set.mem_sdiff, Set.mem_ofPred_eq,
          Finset.mem_coe]
        refine ⟨⟨h4, ⟨w, by simp [hw, hu']⟩, ?_⟩, ?_⟩
        · rintro ⟨w', hw'⟩
          exact h3 ⟨w', by rw [← hσ (φ w')]; simp only [Function.comp] at hw'; rw [hw', hu']⟩
        · intro hg
          have := (hG _ hg).2.2.2
          apply this
          have : σ ∘ σ ∘ φ = φ := by funext x; exact hσ _
          rw [this]; exact h1
      · intro φ _ ψ _ h
        funext x
        exact hσ.injective (congrFun h x)
    · apply Finset.card_le_card
      intro φ hφ
      simp only [Finset.mem_filter] at hφ
      exact hB φ hφ.1.1 hφ.1.2.1 (fun w hw => hφ.1.2.2 ⟨w, hw⟩) hφ.2
  have e4 : Gd ⊆ (E.filter (fun φ => (∃ w, φ w = u) ∧ ¬ ∃ w, φ w = u')) := by
    intro φ hφ
    obtain ⟨h1, h2, h3, _⟩ := hG φ hφ
    simp only [Finset.mem_filter]
    exact ⟨h1, h2, fun ⟨w, hw⟩ => h3 w hw⟩
  have e5 := Finset.card_sdiff_add_card_eq_card e4
  omega

open Classical in
/-- Many injective maps with prescribed values on `Fx` and values in large sets elsewhere. -/
theorem many_maps {k L : ℕ} {U : Type} (C : Fin k → Finset U) (Fx : Finset (Fin k))
    (r : Fin k → U) (hC : ∀ w, k * L ≤ (C w).card) (hd : ∀ w ∈ Fx, ∀ w', r w ∉ C w')
    (hr : ∀ w ∈ Fx, ∀ w' ∈ Fx, r w = r w' → w = w') :
    ∃ S : Finset (Fin k → U), S.card = L ^ (k - Fx.card) ∧ ∀ φ ∈ S, Function.Injective φ ∧
      (∀ w ∈ Fx, φ w = r w) ∧ ∀ w ∉ Fx, φ w ∈ C w := by
  have hall : ∃ f : Fin k × Fin L → U, Function.Injective f ∧ ∀ x, f x ∈ C x.1 := by
    rw [← Finset.all_card_le_biUnion_card_iff_exists_injective (fun x : Fin k × Fin L => C x.1)]
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · calc s.card ≤ k * L := by simpa using Finset.card_le_univ s
        _ ≤ (C x.1).card := hC x.1
        _ ≤ _ := Finset.card_le_card (Finset.subset_biUnion_of_mem (fun x : Fin k × Fin L => C x.1) hx)
  obtain ⟨f, hf, hfC⟩ := hall
  let Φ : ({w // w ∉ Fx} → Fin L) → (Fin k → U) := fun c w =>
    if h : w ∈ Fx then r w else f (w, c ⟨w, h⟩)
  refine ⟨Finset.univ.image Φ, ?_, ?_⟩
  · rw [Finset.card_image_of_injective]
    · simp [Fintype.card_subtype_compl]
    · intro c d hcd
      funext ⟨w, hw⟩
      have := congrFun hcd w
      simp only [Φ, hw, dite_eq_right, not_false_eq_true] at this
      have := hf this
      simpa using this
  · intro φ hφ
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hφ
    obtain ⟨c, rfl⟩ := hφ
    refine ⟨?_, ?_, ?_⟩
    · intro w w' h
      by_cases h1 : w ∈ Fx <;> by_cases h2 : w' ∈ Fx
      · simp only [Φ, h1, h2, dite_eq_left] at h; exact hr _ h1 _ h2 h
      · simp only [Φ, h1, h2, dite_eq_left, dite_eq_right, not_false_eq_true] at h
        exact absurd (h ▸ hfC _) (hd w h1 w')
      · simp only [Φ, h1, h2, dite_eq_left, dite_eq_right, not_false_eq_true] at h
        exact absurd (h ▸ hfC _) (hd w' h2 w)
      · simp only [Φ, h1, h2, dite_eq_right, not_false_eq_true] at h
        have := hf h; simp only [Prod.mk.injEq] at this; exact this.1
    · intro w hw; simp [Φ, hw]
    · intro w hw; simp only [Φ, hw, dite_eq_right, not_false_eq_true]; exact hfC _

open Classical in
theorem cover_Em {k j : ℕ} {U : Type} {F : Digraph (Fin k)} {A : U → U → Prop} (V : Finset U)
    (zs : Fin j → U) (hz : Function.Injective zs) :
    ((EmbS F A V).filter (fun φ => ∀ i, ∃ w, φ w = zs i)).card * V.card ^ j
      ≤ k ^ j * V.card ^ k := by
  refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_)) (card_cover V zs hz)
  exact Finset.filter_subset_filter _ (Finset.filter_subset _ _)

open Classical in
theorem cov2 {n : ℕ} {U : Type} {F : Digraph (Fin (n + 3))} {A : U → U → Prop} {V : Finset U}
    (hM : 0 < V.card) {z1 z2 : U} (h : z1 ≠ z2) :
    ((EmbS F A V).filter (fun φ => (∃ w, φ w = z1) ∧ ∃ w, φ w = z2)).card
      ≤ (n + 3) ^ 2 * V.card ^ (n + 1) := by
  have h1 := cover_Em (F := F) (A := A) V ![z1, z2] (by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  refine Nat.le_of_mul_le_mul_right (h1.trans (le_of_eq ?_)) (pow_pos hM 2)
  ring

open Classical in
theorem cov3 {n : ℕ} {U : Type} {F : Digraph (Fin (n + 3))} {A : U → U → Prop} {V : Finset U}
    (hM : 0 < V.card) {z1 z2 z3 : U} (h : z1 ≠ z2) (h' : z1 ≠ z3) (h'' : z2 ≠ z3) :
    ((EmbS F A V).filter (fun φ => (∃ w, φ w = z1) ∧ (∃ w, φ w = z2) ∧ ∃ w, φ w = z3)).card
      ≤ (n + 3) ^ 3 * V.card ^ n := by
  have h1 := cover_Em (F := F) (A := A) V ![z1, z2, z3] (by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
  have h2 : ((EmbS F A V).filter (fun φ => (∃ w, φ w = z1) ∧ (∃ w, φ w = z2) ∧ ∃ w, φ w = z3)) =
      ((EmbS F A V).filter (fun φ => ∀ i, ∃ w, φ w = (![z1, z2, z3] : Fin 3 → U) i)) := by
    ext φ; simp [Fin.forall_fin_succ]
  rw [h2]
  refine Nat.le_of_mul_le_mul_right (h1.trans (le_of_eq ?_)) (pow_pos hM 3)
  ring

open Classical in
theorem cov4 {n : ℕ} {U : Type} {F : Digraph (Fin (n + 3))} {A : U → U → Prop} {V : Finset U}
    (hM : 0 < V.card) {z1 z2 z3 z4 : U} (h : z1 ≠ z2) (h' : z1 ≠ z3) (h'' : z2 ≠ z3)
    (i1 : z1 ≠ z4) (i2 : z2 ≠ z4) (i3 : z3 ≠ z4) :
    ((EmbS F A V).filter (fun φ => (∃ w, φ w = z1) ∧ (∃ w, φ w = z2) ∧ (∃ w, φ w = z3) ∧
      ∃ w, φ w = z4)).card * V.card ≤ (n + 3) ^ 4 * V.card ^ n := by
  have h1 := cover_Em (F := F) (A := A) V ![z1, z2, z3, z4] (by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
  have h2 : ((EmbS F A V).filter (fun φ => (∃ w, φ w = z1) ∧ (∃ w, φ w = z2) ∧ (∃ w, φ w = z3) ∧
      ∃ w, φ w = z4)) =
      ((EmbS F A V).filter (fun φ => ∀ i, ∃ w, φ w = (![z1, z2, z3, z4] : Fin 4 → U) i)) := by
    ext φ; simp [Fin.forall_fin_succ]
  rw [h2]
  refine Nat.le_of_mul_le_mul_right (le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_))) (pow_pos hM 3)
  · ring
  · ring

open Classical in
/-- The size of a union of sets of maps distinguished by the value at `w0`. -/
theorem fam_card {k m : ℕ} {U : Type} (J : Finset ℕ) (S : ℕ → Finset (Fin k → U))
    (hS : ∀ j ∈ J, (S j).card = m) (w0 : Fin k) (g : ℕ → U) (hg : Function.Injective g)
    (h : ∀ j ∈ J, ∀ φ ∈ S j, φ w0 = g j) : (J.biUnion S).card = J.card * m := by
  rw [Finset.card_biUnion, Finset.sum_congr rfl hS, Finset.sum_const, smul_eq_mul]
  intro i hi j hj hij
  change Disjoint (S i) (S j)
  rw [Finset.disjoint_left]
  intro φ h1 h2
  exact hij (hg ((h i hi φ h1).symm.trans (h j hj φ h2)))

end Counting
/-! ### The target graph `H` -/

section TargetSec

/-- Joined by an arc in some direction. -/
def Ed {V : Type} (F : Digraph V) (x y : V) : Prop := F.Adj x y ∨ F.Adj y x

theorem Ed.symm {V : Type} {F : Digraph V} {x y : V} (h : Ed F x y) : Ed F y x := Or.symm h

/-- Arc-preserving maps, not necessarily injective. -/
def IsHom {V W : Type} (F : Digraph W) (H : Digraph V) (φ : W → V) : Prop :=
  ∀ w w', F.Adj w w' → H.Adj (φ w) (φ w')

/-- A target graph with the two properties (H1) and (H2) used in the construction. -/
structure Target {k : ℕ} (F : Digraph (Fin k)) where
  h : ℕ
  pos : 0 < h
  H : Digraph (Fin h)
  ori : IsOriented H
  ph : Fin h → Fin k → Fin h
  hom : ∀ g, IsHom F H (ph g)
  u : Fin h → Fin k
  a : Fin h → Fin k
  e : Fin h → Fin k
  hua : ∀ g, u g ≠ a g
  hue : ∀ g, u g ≠ e g
  hae : ∀ g, a g ≠ e g
  Eua : ∀ g, Ed F (u g) (a g)
  Eae : ∀ g, Ed F (a g) (e g)
  hu : ∀ g, ph g (u g) = g
  sep : ∀ g g', g ≠ g' → ∃ O : Fin h → Prop, ¬ O g ∧ ¬ O g' ∧
    (∃ φ, IsHom F H φ ∧ ∀ w, φ w = g ∨ φ w = g' ∨ O (φ w)) ∧
    ¬ ∃ φ, IsHom F H φ ∧ ∀ w, φ w = g' ∨ O (φ w)

theorem conn_induct {k : ℕ} {F : Digraph (Fin k)} (hc : WeaklyConnected F) (S : Fin k → Prop)
    (u0 : Fin k) (h0 : S u0) (hs : ∀ x y, S x → Ed F x y → S y) (w : Fin k) : S w := by
  obtain ⟨p⟩ := hc.preconnected u0 w
  have : ∀ {x y : Fin k}, (SimpleGraph.fromRel F.Adj).Walk x y → S x → S y := by
    intro x y p
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun hx => ih (hs _ _ hx ((SimpleGraph.fromRel_adj _ _ _).1 h).2)
  exact this p h0

theorem exists_nbr {k : ℕ} {F : Digraph (Fin k)} (hk : 3 ≤ k) (hc : WeaklyConnected F)
    (y : Fin k) : ∃ w, Ed F y w := by
  by_contra hcon
  push Not at hcon
  have h1 := conn_induct hc (fun w => w = y) y rfl
    (fun x z hx hz => absurd (hx ▸ hz) (hcon z))
  have h2 := h1 ⟨0, by omega⟩
  have h3 := h1 ⟨1, by omega⟩
  rw [← h3] at h2
  simp at h2

theorem target_nonstar {k : ℕ} (F : Digraph (Fin k)) (hF : IsOriented F) (hk : 3 ≤ k)
    (hs : ∀ u, ∃ a e, Ed F u a ∧ Ed F a e ∧ e ≠ u) : Nonempty (Target F) := by
  classical
  let Pn : ℕ → Prop := fun n => ∃ H : Digraph (Fin n), IsOriented H ∧ ∃ φ, IsHom F H φ
  have hex : ∃ n, Pn n := ⟨k, F, hF, id, fun _ _ h => h⟩
  obtain ⟨n, hn, hmin⟩ : ∃ n, Pn n ∧ ∀ m < n, ¬ Pn m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  obtain ⟨H, hH, φ0, hφ0⟩ := hn
  have onto : ∀ φ, IsHom F H φ → ∀ g, ∃ w, φ w = g := by
    intro φ hφ g
    by_contra hcon
    push Not at hcon
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := g.2; omega⟩
    apply hmin m (by omega)
    have h1 : ∀ w, ∃ z, g.succAbove z = φ w := fun w => Fin.exists_succAbove_eq (hcon w)
    choose ψ hψ using h1
    refine ⟨⟨fun x y => H.Adj (g.succAbove x) (g.succAbove y)⟩, fun x y h => hH _ _ h, ψ, ?_⟩
    intro w w' h
    change H.Adj _ _
    rw [hψ, hψ]; exact hφ _ _ h
  have hloop : ∀ x y, Ed F x y → x ≠ y := by
    rintro x y h rfl
    rcases h with h | h <;> exact hF _ _ h h
  choose u hu using onto φ0 hφ0
  choose a e h1 h2 h3 using hs
  exact ⟨{ h := n, pos := Fin.pos (φ0 ⟨0, by omega⟩), H := H, ori := hH, ph := fun _ => φ0, hom := fun _ => hφ0
           u := u, a := fun g => a (u g), e := fun g => e (u g)
           hua := fun g => hloop _ _ (h1 _)
           hue := fun g => (h3 _).symm
           hae := fun g => hloop _ _ (h2 _)
           Eua := fun g => h1 _
           Eae := fun g => h2 _
           hu := hu
           sep := by
            intro g g' hg
            refine ⟨fun x => x ≠ g ∧ x ≠ g', by simp, by simp, ⟨φ0, hφ0, fun w => by tauto⟩, ?_⟩
            rintro ⟨φ, hφ, h⟩
            obtain ⟨w, hw⟩ := onto φ hφ g
            rcases h w with h | h
            · exact hg (hw ▸ h)
            · exact h.1 hw }⟩

theorem target_star {k : ℕ} (F : Digraph (Fin k)) (hF : IsOriented F) (hk : 3 ≤ k)
    (hc : WeaklyConnected F) (u0 : Fin k)
    (hs : ∀ a, Ed F u0 a → ∀ e, Ed F a e → e = u0) : Nonempty (Target F) := by
  classical
  have hloop : ∀ x y, Ed F x y → x ≠ y := by
    rintro x y h rfl
    rcases h with h | h <;> exact hF _ _ h h
  have hall : ∀ w, w = u0 ∨ Ed F u0 w := by
    apply conn_induct hc (fun w => w = u0 ∨ Ed F u0 w) u0 (Or.inl rfl)
    rintro x y (rfl | hx) hxy
    · exact Or.inr hxy
    · exact Or.inl (hs x hx y hxy)
  let H : Digraph (Fin 3) := ⟨fun x y => y = x + 1⟩
  have hH : IsOriented H := by
    intro x y h h'
    change y = x + 1 at h
    change x = y + 1 at h'
    revert x y; decide
  let f : Fin 3 → Fin k → Fin 3 := fun z w =>
    if w = u0 then z else if F.Adj w u0 then z - 1 else z + 1
  have hf : ∀ z, IsHom F H (f z) := by
    intro z w w' h
    change f z w' = f z w + 1
    by_cases h1 : w = u0
    · subst h1
      have h2 : w' ≠ w := (hloop _ _ (Or.inl h)).symm
      simp [f, h2, hF _ _ h]
    · by_cases h2 : w' = u0
      · subst h2; simp [f, h1, h]
      · exfalso
        apply h2
        exact hs w ((hall w).resolve_left h1) w' (Or.inl h)
  obtain ⟨l1, l2, hl1, hl2, hl⟩ : ∃ l1 l2 : Fin k, l1 ≠ u0 ∧ l2 ≠ u0 ∧ l1 ≠ l2 := by
    have : 2 < (Finset.univ : Finset (Fin k)).card := by rw [Finset.card_fin]; omega
    have h2 : 1 < ((Finset.univ : Finset (Fin k)).erase u0).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ha hb
    exact ⟨a, b, ha, hb, hab⟩
  have E1 := (hall l1).resolve_left hl1
  have E2 := (hall l2).resolve_left hl2
  exact ⟨{ h := 3, pos := by norm_num, H := H, ori := hH
           ph := fun g => f (if F.Adj l1 u0 then g + 1 else g - 1), hom := fun _ => hf _
           u := fun _ => l1, a := fun g => u0, e := fun g => l2
           hua := fun g => hl1
           hue := fun g => hl
           hae := fun g => hl2.symm
           Eua := fun g => E1.symm
           Eae := fun g => E2
           hu := by
            intro g
            by_cases h : F.Adj l1 u0 <;> simp [f, hl1, h]
           sep := by
            intro g g' hg
            by_cases hx : ∃ φ, IsHom F H φ ∧ ∀ w, φ w = g ∨ φ w = g'
            · obtain ⟨φ, h1, h2⟩ := hx
              refine ⟨fun _ => False, by simp, by simp, ⟨φ, h1, fun w => by have := h2 w; tauto⟩, ?_⟩
              rintro ⟨ψ, h3, h4⟩
              simp only [or_false] at h4
              have : ∀ x : Fin 3, ¬ H.Adj x x := fun x h => hH _ _ h h
              rcases E1 with h | h
              · have := h3 _ _ h; rw [h4, h4] at this; exact hH _ _ this this
              · have := h3 _ _ h; rw [h4, h4] at this; exact hH _ _ this this
            · refine ⟨fun x => x ≠ g ∧ x ≠ g', by simp, by simp,
                ⟨f 0, hf 0, fun w => by tauto⟩, ?_⟩
              rintro ⟨ψ, h3, h4⟩
              apply hx
              refine ⟨fun w => ψ w + (-g - g' - g), ?_, ?_⟩
              · intro w w' h
                have := h3 _ _ h
                change ψ w' = ψ w + 1 at this
                change ψ w' + _ = ψ w + _ + 1
                rw [this, add_right_comm]
              · intro w
                have h5 : ψ w ≠ g := by
                  rcases h4 w with h | h
                  · rw [h]; exact hg.symm
                  · exact h.1
                change ψ w + (-g - g' - g) = g ∨ ψ w + (-g - g' - g) = g'
                generalize ψ w = x at h5 ⊢
                clear * - h5 hg
                revert g g' x; decide }⟩

theorem exists_target {k : ℕ} (F : Digraph (Fin k)) (hF : IsOriented F) (hk : 3 ≤ k)
    (hc : WeaklyConnected F) : Nonempty (Target F) := by
  by_cases h : ∀ u, ∃ a e, Ed F u a ∧ Ed F a e ∧ e ≠ u
  · exact target_nonstar F hF hk h
  · push Not at h
    obtain ⟨u0, h⟩ := h
    exact target_star F hF hk hc u0 (fun a ha e he => h a e ha he)

end TargetSec
/-! ### The host graph -/

section HostSec

/-- Vertices of the host: main vertices `x K p v` and special vertices `s K p t`, `a K v`, `e K j`,
for every class `K`. -/
inductive U (ι : Type) : Type
  | x (K : ι) (p v : ℕ) : U ι
  | s (K : ι) (p t : ℕ) : U ι
  | a (K : ι) (v : ℕ) : U ι
  | e (K : ι) (j : ℕ) : U ι

/-- Classes: a vertex of the target and a component. -/
abbrev Target.I {k : ℕ} {F : Digraph (Fin k)} (D : Target F) : Type := Fin D.h × ZMod (6 * D.h + 1)

/-- The parameters of the host. -/
structure Host {k : ℕ} (F : Digraph (Fin k)) where
  D : Target F
  X : D.I → ℕ
  P : ℕ
  Q : ℕ
  b : ℕ

namespace Host

variable {k : ℕ} {F : Digraph (Fin k)} (Z : Host F)

/-- The type of a set of vertices. -/
def tyL (T : Z.D.I × Fin 4) : Fin Z.D.h :=
  if T.2 = 0 then T.1.1 else if T.2 = 3 then Z.D.ph T.1.1 (Z.D.e T.1.1)
  else Z.D.ph T.1.1 (Z.D.a T.1.1)

/-- The components to which a set is joined. -/
def inJ (T : Z.D.I × Fin 4) (j : ZMod (6 * Z.D.h + 1)) : Prop :=
  j = T.1.2 ∨ (T.2 ≠ 0 ∧ j = T.1.2 + ((3 * T.1.1.1 + T.2.1 : ℕ) : ZMod (6 * Z.D.h + 1)))

/-- The set containing a vertex. -/
def lab : U Z.D.I → Z.D.I × Fin 4
  | .x K _ _ => (K, 0)
  | .s K _ _ => (K, 1)
  | .a K _ => (K, 2)
  | .e K _ => (K, 3)

/-- The type of a vertex. -/
def ty (u : U Z.D.I) : Fin Z.D.h := Z.tyL (Z.lab u)

/-- The symmetric relation "joined, provided the types are adjacent". -/
def Jn : U Z.D.I → U Z.D.I → Prop
  | .x K _ _, .x K' _ _ => K.2 = K'.2
  | .x K p _, .s K' q _ => Z.inJ (K', 1) K.2 ∧ ¬ (K = K' ∧ p = q)
  | .s K' q _, .x K p _ => Z.inJ (K', 1) K.2 ∧ ¬ (K = K' ∧ p = q)
  | .x K _ v, .a K' w => Z.inJ (K', 2) K.2 ∧ ¬ (K = K' ∧ v = w)
  | .a K' w, .x K _ v => Z.inJ (K', 2) K.2 ∧ ¬ (K = K' ∧ v = w)
  | .x K _ _, .e K' _ => Z.inJ (K', 3) K.2
  | .e K' _, .x K _ _ => Z.inJ (K', 3) K.2
  | .s K q t, .e K' j => K = K' ∧ j < (Z.P * q + t) * Z.Q
  | .e K' j, .s K q t => K = K' ∧ j < (Z.P * q + t) * Z.Q
  | .a K v, .e K' j => K = K' ∧ j ≤ v
  | .e K' j, .a K v => K = K' ∧ j ≤ v
  | _, _ => False

theorem Jn_symm {y z : U Z.D.I} (h : Z.Jn y z) : Z.Jn z y := by
  cases y <;> cases z <;> simp only [Jn] at h ⊢ <;> first | exact h | exact h.symm

/-- The arcs of the host. -/
def A (y z : U Z.D.I) : Prop := Z.D.H.Adj (Z.ty y) (Z.ty z) ∧ Z.Jn y z

theorem A_oriented (y z : U Z.D.I) (h : Z.A y z) : ¬ Z.A z y := fun h' => Z.D.ori _ _ h.1 h'.1

/-- Membership in the finite vertex set. -/
def InV : U Z.D.I → Prop
  | .x K p v => p < Z.P ∧ v < Z.X K * Z.b
  | .s _ p t => t < p ∧ p < Z.P
  | .a K v => v < Z.X K * Z.b
  | .e K j => j < Z.X K * Z.b

open Classical in
/-- The main vertices of a class. -/
noncomputable def mainS (K : Z.D.I) : Finset (U Z.D.I) :=
  (Finset.range Z.P ×ˢ Finset.range (Z.X K * Z.b)).image (fun y => U.x K y.1 y.2)

open Classical in
/-- The special vertices of a class. -/
noncomputable def specS (K : Z.D.I) : Finset (U Z.D.I) :=
  ((Finset.range Z.P ×ˢ Finset.range Z.P).filter (fun y => y.2 < y.1)).image
      (fun y => U.s K y.1 y.2) ∪
    ((Finset.range (Z.X K * Z.b)).image (fun v => U.a K v) ∪
      (Finset.range (Z.X K * Z.b)).image (fun v => U.e K v))

open Classical in
/-- The vertex set of the host. -/
noncomputable def V : Finset (U Z.D.I) :=
  Finset.univ.biUnion fun K => Z.mainS K ∪ Z.specS K

theorem mem_V {y : U Z.D.I} : y ∈ Z.V ↔ Z.InV y := by
  classical
  cases y <;> simp [V, mainS, specS, InV]
  omega

open Classical in
/-- A permutation acting on the coordinates of the class `K` only. -/
noncomputable def mv (K : Z.D.I) (πp πv πe : ℕ → ℕ) (πs : ℕ × ℕ → ℕ × ℕ) : U Z.D.I → U Z.D.I
  | .x K' p v => if K' = K then .x K' (πp p) (πv v) else .x K' p v
  | .s K' p t => if K' = K then .s K' (πs (p, t)).1 (πs (p, t)).2 else .s K' p t
  | .a K' v => if K' = K then .a K' (πv v) else .a K' v
  | .e K' j => if K' = K then .e K' (πe j) else .e K' j

variable {Z}
variable {K : Z.D.I} {πp πv πe : ℕ → ℕ} {πs : ℕ × ℕ → ℕ × ℕ}

theorem mv_inv (h1 : Function.Involutive πp) (h2 : Function.Involutive πv)
    (h3 : Function.Involutive πe) (h4 : Function.Involutive πs) :
    Function.Involutive (Z.mv K πp πv πe πs) := by
  intro y
  cases y <;> by_cases h : ‹Z.D.I› = K <;> simp [mv, h, h1 _, h2 _, h3 _, h4 _]

theorem mv_lab (y : U Z.D.I) : Z.lab (Z.mv K πp πv πe πs y) = Z.lab y := by
  cases y <;> by_cases h : ‹Z.D.I› = K <;> simp [mv, h, lab]

theorem mv_InV (h1 : ∀ p < Z.P, πp p < Z.P) (h2 : ∀ v < Z.X K * Z.b, πv v < Z.X K * Z.b)
    (h3 : ∀ v < Z.X K * Z.b, πe v < Z.X K * Z.b)
    (h4 : ∀ p t, t < p → p < Z.P → (πs (p, t)).2 < (πs (p, t)).1 ∧ (πs (p, t)).1 < Z.P)
    (y : U Z.D.I) (hy : Z.InV y) : Z.InV (Z.mv K πp πv πe πs y) := by
  cases y with
  | x K' p v =>
    by_cases h : K' = K
    · subst h; simp only [mv, ite_true, InV] at hy ⊢; exact ⟨h1 _ hy.1, h2 _ hy.2⟩
    · simpa only [mv, h, ite_false] using hy
  | s K' p t =>
    by_cases h : K' = K
    · subst h; simp only [mv, ite_true, InV] at hy ⊢; exact h4 _ _ hy.1 hy.2
    · simpa only [mv, h, ite_false] using hy
  | a K' v =>
    by_cases h : K' = K
    · subst h; simp only [mv, ite_true, InV] at hy ⊢; exact h2 _ hy
    · simpa only [mv, h, ite_false] using hy
  | e K' v =>
    by_cases h : K' = K
    · subst h; simp only [mv, ite_true, InV] at hy ⊢; exact h3 _ hy
    · simpa only [mv, h, ite_false] using hy

variable (Z K πp πv πe πs) in
/-- The joined pairs whose images are not joined any more. -/
def Brk (y z : U Z.D.I) : Prop :=
  (∃ p v q t, y = .x K p v ∧ z = .s K q t ∧ p ≠ q ∧ πp p = (πs (q, t)).1) ∨
  (∃ q t j, y = .s K q t ∧ z = .e K j ∧ j < (Z.P * q + t) * Z.Q ∧
    ¬ πe j < (Z.P * (πs (q, t)).1 + (πs (q, t)).2) * Z.Q) ∨
  (∃ v j, y = .a K v ∧ z = .e K j ∧ j ≤ v ∧ ¬ πe j ≤ πv v)

theorem brk_of (h2 : Function.Injective πv) {y z : U Z.D.I} (h : Z.Jn y z)
    (h' : ¬ Z.Jn (Z.mv K πp πv πe πs y) (Z.mv K πp πv πe πs z)) :
    Z.Brk K πp πv πe πs y z ∨ Z.Brk K πp πv πe πs z y := by
  have key : ∀ y z : U Z.D.I, Z.Jn y z →
      ¬ Z.Jn (Z.mv K πp πv πe πs y) (Z.mv K πp πv πe πs z) →
      (∀ K' p v, z = .x K' p v → ∃ K' p v, y = .x K' p v) → (∀ K' j, y ≠ .e K' j) →
      Z.Brk K πp πv πe πs y z := by
    intro y z h h' hx he
    cases y with
    | e K1 j => exact absurd rfl (he _ _)
    | x K1 p v =>
      cases z with
      | x K2 p2 v2 =>
        exfalso; apply h'
        by_cases e1 : K1 = K <;> by_cases e2 : K2 = K <;> simpa [mv, e1, e2, Jn] using h
      | s K2 q t =>
        by_cases e1 : K1 = K <;> by_cases e2 : K2 = K
        · subst e1; subst e2
          simp only [mv, ite_true, Jn, true_and] at h h'
          left; exact ⟨p, v, q, t, rfl, rfl, h.2, by tauto⟩
        all_goals (exfalso; apply h'; simp only [mv, e1, e2, ite_true, ite_false, Jn] at h ⊢)
        · exact ⟨h.1, fun hh => e2 hh.1.symm⟩
        · exact ⟨h.1, fun hh => hh.1.elim⟩
        · exact h
      | a K2 w =>
        exfalso; apply h'
        by_cases e1 : K1 = K <;> by_cases e2 : K2 = K
        · subst e1; subst e2
          simp only [mv, ite_true, Jn, true_and] at h ⊢
          exact ⟨h.1, fun hh => h.2 (h2 hh)⟩
        all_goals simp only [mv, e1, e2, ite_true, ite_false, Jn] at h ⊢
        · exact ⟨h.1, fun hh => e2 hh.1.symm⟩
        · exact ⟨h.1, fun hh => hh.1.elim⟩
        · exact h
      | e K2 j =>
        exfalso; apply h'
        by_cases e1 : K1 = K <;> by_cases e2 : K2 = K <;> simpa [mv, e1, e2, Jn] using h
    | s K1 q t =>
      cases z with
      | x K2 p2 v2 => obtain ⟨_, _, _, hh⟩ := hx _ _ _ rfl; cases hh
      | s K2 _ _ => exact h.elim
      | a K2 _ => exact h.elim
      | e K2 j =>
        obtain ⟨rfl, h⟩ := h
        by_cases e1 : K1 = K
        · subst e1
          simp only [mv, ite_true, Jn, true_and] at h'
          right; left; exact ⟨q, t, j, rfl, rfl, h, h'⟩
        · exfalso; apply h'; simp only [mv, e1, ite_false, Jn, true_and]; exact h
    | a K1 v =>
      cases z with
      | x K2 p2 v2 => obtain ⟨_, _, _, hh⟩ := hx _ _ _ rfl; cases hh
      | s K2 _ _ => exact h.elim
      | a K2 _ => exact h.elim
      | e K2 j =>
        obtain ⟨rfl, h⟩ := h
        by_cases e1 : K1 = K
        · subst e1
          simp only [mv, ite_true, Jn, true_and] at h'
          right; right; exact ⟨v, j, rfl, rfl, h, h'⟩
        · exfalso; apply h'; simp only [mv, e1, ite_false, Jn, true_and]; exact h
  by_cases hc : (∀ K' p v, z = .x K' p v → ∃ K' p v, y = .x K' p v) ∧ (∀ K' j, y ≠ .e K' j)
  · left; exact key y z h h' hc.1 hc.2
  · right
    refine key z y (Z.Jn_symm h) (fun hh => h' (Z.Jn_symm hh)) ?_ ?_
    · rintro K' p v rfl
      by_contra h3
      exact hc ⟨fun K1 p1 v1 hh => (h3 ⟨K1, p1, v1, hh⟩).elim, fun _ _ hh => by cases hh⟩
    · rintro K' j rfl
      cases y with
      | x K1 p v => exact hc ⟨fun _ _ _ hh => ⟨_, _, _, rfl⟩, fun _ _ hh => by cases hh⟩
      | s K1 p v => exact hc ⟨fun _ _ _ hh => (by cases hh), fun _ _ hh => (by cases hh)⟩
      | a K1 v => exact hc ⟨fun _ _ _ hh => (by cases hh), fun _ _ hh => (by cases hh)⟩
      | e K1 v => exact h.elim

variable (Z) in
/-- Embeddings of `F` in the host. -/
noncomputable abbrev Em : Finset (Fin k → U Z.D.I) := EmbS F Z.A Z.V

variable (Z) in
/-- Number of embeddings through a vertex of the host. -/
noncomputable abbrev tH (y : U Z.D.I) : ℕ := tc F Z.A Z.V y

theorem bad_emb (h1 : Function.Involutive πp) (h2 : Function.Involutive πv)
    (h3 : Function.Involutive πe) (h4 : Function.Involutive πs)
    (hv : ∀ y, Z.InV y → Z.InV (Z.mv K πp πv πe πs y)) {φ : Fin k → U Z.D.I} (hφ : φ ∈ Z.Em)
    (hn : Z.mv K πp πv πe πs ∘ φ ∉ Z.Em) : ∃ w w', Ed F w w' ∧ Z.Brk K πp πv πe πs (φ w) (φ w') := by
  rw [mem_EmbS] at hφ hn
  by_contra hcon
  push Not at hcon
  apply hn
  refine ⟨fun w => Z.mem_V.2 (hv _ (Z.mem_V.1 (hφ.1 w))),
    (mv_inv h1 h2 h3 h4).injective.comp hφ.2.1, fun w w' hw => ?_⟩
  have h5 := hφ.2.2 w w' hw
  refine ⟨?_, ?_⟩
  · simp only [ty, Function.comp, mv_lab]; exact h5.1
  · by_contra h6
    rcases brk_of h2.injective h5.2 h6 with h | h
    · exact hcon _ _ (Or.inl hw) h
    · exact hcon _ _ (Or.inr hw) h

/-- An embedding using a pair whose image is not joined is not mapped to an embedding. -/
theorem not_emb_of {σ : U Z.D.I → U Z.D.I} {φ : Fin k → U Z.D.I} {w w' : Fin k} (hw : Ed F w w')
    (h : ¬ Z.Jn (σ (φ w)) (σ (φ w'))) : σ ∘ φ ∉ Z.Em := by
  intro hh
  rw [mem_EmbS] at hh
  rcases hw with hw | hw
  · exact h (hh.2.2 _ _ hw).2
  · exact h (Z.Jn_symm (hh.2.2 _ _ hw).2)

end Host

end HostSec
/-! ### Lower bounds for embeddings through special vertices -/

section Lower

namespace Host

variable {k : ℕ} {F : Digraph (Fin k)} {Z : Host F}

variable (Z) in
/-- `y` is joined to, and different from, all main vertices of the component of `K` outside
two levels and two columns. -/
def MC (K : Z.D.I) (p0 p1 v0 v1 : ℕ) (y : U Z.D.I) : Prop :=
  ∀ z p v, p ≠ p0 → p ≠ p1 → v ≠ v0 → v ≠ v1 → y ≠ .x (z, K.2) p v ∧ Z.Jn y (.x (z, K.2) p v)

variable (Z) in
/-- Main vertices of the component of `K` outside two levels and two columns. -/
def Cand (K : Z.D.I) (p0 p1 v0 v1 : ℕ) (y : U Z.D.I) : Prop :=
  ∃ z p v, p ≠ p0 ∧ p ≠ p1 ∧ v ≠ v0 ∧ v ≠ v1 ∧ y = .x (z, K.2) p v

theorem lbE (hX : ∀ K, 1 ≤ Z.X K) {L : ℕ} (hL : k * L ≤ (Z.P - 2) * (Z.b - 2)) (K : Z.D.I)
    (p0 p1 v0 v1 : ℕ) (Fx : Finset (Fin k)) (r : Fin k → U Z.D.I)
    (hr : ∀ w ∈ Fx, Z.InV (r w) ∧ Z.ty (r w) = Z.D.ph K.1 w)
    (hr2 : ∀ w ∈ Fx, ∀ w' ∈ Fx, r w = r w' → w = w')
    (hJ : ∀ w ∈ Fx, ∀ w' ∈ Fx, w ≠ w' → Z.Jn (r w) (r w'))
    (hC : ∀ w ∈ Fx, Z.MC K p0 p1 v0 v1 (r w)) :
    ∃ S : Finset (Fin k → U Z.D.I), S.card = L ^ (k - Fx.card) ∧ ∀ φ ∈ S, φ ∈ Z.Em ∧
      (∀ w ∈ Fx, φ w = r w) ∧ ∀ w ∉ Fx, Z.Cand K p0 p1 v0 v1 (φ w) := by
  classical
  let C : Fin k → Finset (U Z.D.I) := fun w =>
    ((((Finset.range Z.P).erase p0).erase p1) ×ˢ
      (((Finset.range (Z.X (Z.D.ph K.1 w, K.2) * Z.b)).erase v0).erase v1)).image
        (fun y => U.x (Z.D.ph K.1 w, K.2) y.1 y.2)
  have memC : ∀ w y, y ∈ C w → ∃ p v, p ≠ p0 ∧ p ≠ p1 ∧ v ≠ v0 ∧ v ≠ v1 ∧
      y = .x (Z.D.ph K.1 w, K.2) p v ∧ Z.InV y := by
    intro w y hy
    simp only [C, Finset.mem_image, Finset.mem_product, Finset.mem_erase, Finset.mem_range,
      Prod.exists] at hy
    obtain ⟨p, v, ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩, rfl⟩ := hy
    exact ⟨p, v, h2, h1, h5, h4, rfl, h3, h6⟩
  have hCc : ∀ w, k * L ≤ (C w).card := by
    intro w
    refine hL.trans ?_
    rw [Finset.card_image_of_injective _ (by
      rintro ⟨a, b⟩ ⟨c, d⟩ h; simpa using h), Finset.card_product]
    have e1 : ∀ (n a b : ℕ), n - 2 ≤ (((Finset.range n).erase a).erase b).card := by
      intro n a b
      have h1 := Finset.pred_card_le_card_erase (s := Finset.range n) (a := a)
      have h2 := Finset.pred_card_le_card_erase (s := (Finset.range n).erase a) (a := b)
      rw [Finset.card_range] at h1
      omega
    apply Nat.mul_le_mul (e1 _ _ _)
    refine le_trans ?_ (e1 _ _ _)
    have : Z.b ≤ Z.X (Z.D.ph K.1 w, K.2) * Z.b := Nat.le_mul_of_pos_left _ (hX _)
    omega
  obtain ⟨S, hS, hS2⟩ := many_maps C Fx r hCc (by
    intro w hw w' h
    obtain ⟨p, v, h1, h2, h3, h4, h5, _⟩ := memC _ _ h
    exact (hC w hw _ p v h1 h2 h3 h4).1 h5) hr2
  refine ⟨S, hS, fun φ hφ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hS2 φ hφ
  have hty : ∀ w, Z.InV (φ w) ∧ Z.ty (φ w) = Z.D.ph K.1 w := by
    intro w
    by_cases hw : w ∈ Fx
    · rw [h2 w hw]; exact hr w hw
    · obtain ⟨p, v, _, _, _, _, h5, h6⟩ := memC _ _ (h3 w hw)
      exact ⟨h6, by rw [h5]; rfl⟩
  have hjn : ∀ w w', w ≠ w' → Z.Jn (φ w) (φ w') := by
    intro w w' hne
    by_cases hw : w ∈ Fx <;> by_cases hw' : w' ∈ Fx
    · rw [h2 w hw, h2 w' hw']; exact hJ w hw w' hw' hne
    · obtain ⟨p, v, g1, g2, g3, g4, h5, h6⟩ := memC _ _ (h3 w' hw')
      rw [h2 w hw, h5]; exact (hC w hw _ p v g1 g2 g3 g4).2
    · obtain ⟨p, v, g1, g2, g3, g4, h5, h6⟩ := memC _ _ (h3 w hw)
      rw [h2 w' hw', h5]; exact Z.Jn_symm (hC w' hw' _ p v g1 g2 g3 g4).2
    · obtain ⟨p, v, g1, g2, g3, g4, h5, h6⟩ := memC _ _ (h3 w hw)
      obtain ⟨p', v', _, _, _, _, h5', h6'⟩ := memC _ _ (h3 w' hw')
      rw [h5, h5']; rfl
  refine ⟨mem_EmbS.2 ⟨fun w => Z.mem_V.2 (hty w).1, h1, fun w w' h => ⟨?_, ?_⟩⟩, h2, ?_⟩
  · rw [(hty w).2, (hty w').2]; exact Z.D.hom _ _ _ h
  · apply hjn
    rintro rfl
    exact Z.D.ori _ _ (Z.D.hom K.1 _ _ h) (Z.D.hom K.1 _ _ h)
  · intro w hw
    obtain ⟨p, v, g1, g2, g3, g4, h5, h6⟩ := memC _ _ (h3 w hw)
    exact ⟨_, p, v, g1, g2, g3, g4, h5⟩

theorem lb2 (hX : ∀ K, 1 ≤ Z.X K) {L : ℕ} (hL : k * L ≤ (Z.P - 2) * (Z.b - 2)) (K : Z.D.I)
    (p0 p1 v0 v1 : ℕ) (w1 w2 : Fin k) (hw : w1 ≠ w2) (y1 y2 : U Z.D.I) (hy : y1 ≠ y2)
    (i1 : Z.InV y1) (i2 : Z.InV y2) (t1 : Z.ty y1 = Z.D.ph K.1 w1) (t2 : Z.ty y2 = Z.D.ph K.1 w2)
    (j : Z.Jn y1 y2) (m1 : Z.MC K p0 p1 v0 v1 y1) (m2 : Z.MC K p0 p1 v0 v1 y2) :
    ∃ S : Finset (Fin k → U Z.D.I), S.card = L ^ (k - 2) ∧ ∀ φ ∈ S, φ ∈ Z.Em ∧
      φ w1 = y1 ∧ φ w2 = y2 ∧ ∀ w, w ≠ w1 → w ≠ w2 → Z.Cand K p0 p1 v0 v1 (φ w) := by
  classical
  obtain ⟨S, h1, h2⟩ := lbE hX hL K p0 p1 v0 v1 {w1, w2} (fun w => if w = w1 then y1 else y2)
    (by simp [hw.symm, i1, i2, t1, t2])
    (by simp [hw.symm, hy, hy.symm, hw])
    (by simp [hw.symm, hw, j, Z.Jn_symm j])
    (by simp [hw.symm, m1, m2])
  rw [Finset.card_pair hw] at h1
  refine ⟨S, h1, fun φ hφ => ?_⟩
  obtain ⟨g1, g2, g3⟩ := h2 φ hφ
  refine ⟨g1, by simpa using g2 w1 (by simp), by simpa [hw.symm] using g2 w2 (by simp), ?_⟩
  intro w n1 n2
  exact g3 w (by simp [n1, n2])

theorem lb3 (hX : ∀ K, 1 ≤ Z.X K) {L : ℕ} (hL : k * L ≤ (Z.P - 2) * (Z.b - 2)) (K : Z.D.I)
    (p0 p1 v0 v1 : ℕ) (w1 w2 w3 : Fin k) (hw : w1 ≠ w2) (hw' : w1 ≠ w3) (hw'' : w2 ≠ w3)
    (y1 y2 y3 : U Z.D.I) (hy : y1 ≠ y2) (hy' : y1 ≠ y3) (hy'' : y2 ≠ y3)
    (i1 : Z.InV y1) (i2 : Z.InV y2) (i3 : Z.InV y3) (t1 : Z.ty y1 = Z.D.ph K.1 w1)
    (t2 : Z.ty y2 = Z.D.ph K.1 w2) (t3 : Z.ty y3 = Z.D.ph K.1 w3)
    (j : Z.Jn y1 y2) (j' : Z.Jn y1 y3) (j'' : Z.Jn y2 y3) (m1 : Z.MC K p0 p1 v0 v1 y1)
    (m2 : Z.MC K p0 p1 v0 v1 y2) (m3 : Z.MC K p0 p1 v0 v1 y3) :
    ∃ S : Finset (Fin k → U Z.D.I), S.card = L ^ (k - 3) ∧ ∀ φ ∈ S, φ ∈ Z.Em ∧
      φ w1 = y1 ∧ φ w2 = y2 ∧ φ w3 = y3 ∧
      ∀ w, w ≠ w1 → w ≠ w2 → w ≠ w3 → Z.Cand K p0 p1 v0 v1 (φ w) := by
  classical
  obtain ⟨S, h1, h2⟩ := lbE hX hL K p0 p1 v0 v1 {w1, w2, w3}
    (fun w => if w = w1 then y1 else if w = w2 then y2 else y3)
    (by simp [hw.symm, hw'.symm, hw''.symm, i1, i2, i3, t1, t2, t3])
    (by simp [hw.symm, hy, hy.symm, hw, hw', hw'.symm, hw'', hw''.symm, hy', hy'.symm, hy'',
      hy''.symm])
    (by simp [hw.symm, hw, hw', hw'.symm, hw'', hw''.symm, j, Z.Jn_symm j, j', Z.Jn_symm j',
      j'', Z.Jn_symm j''])
    (by simp [hw.symm, hw'.symm, hw''.symm, m1, m2, m3])
  rw [Finset.card_eq_three.2 ⟨w1, w2, w3, hw, hw', hw'', rfl⟩] at h1
  refine ⟨S, h1, fun φ hφ => ?_⟩
  obtain ⟨g1, g2, g3⟩ := h2 φ hφ
  refine ⟨g1, by simpa using g2 w1 (by simp), by simpa [hw.symm] using g2 w2 (by simp),
    by simpa [hw'.symm, hw''.symm] using g2 w3 (by simp), ?_⟩
  intro w n1 n2 n3
  exact g3 w (by simp [n1, n2, n3])

theorem mc_x {K : Z.D.I} {p0 p1 v0 v1 p v : ℕ} (h : v = v0 ∨ v = v1) :
    Z.MC K p0 p1 v0 v1 (.x K p v) := by
  intro z p' v' _ _ h3 h4
  refine ⟨?_, rfl⟩
  intro hh
  simp only [U.x.injEq] at hh
  rcases h with h | h
  · exact h3 (hh.2.2.symm.trans h)
  · exact h4 (hh.2.2.symm.trans h)

theorem mc_a {K : Z.D.I} {p0 p1 v0 v1 v : ℕ} (h : v = v0 ∨ v = v1) :
    Z.MC K p0 p1 v0 v1 (.a K v) := by
  intro z p' v' _ _ h3 h4
  refine ⟨by simp, Or.inl rfl, ?_⟩
  rintro ⟨_, hh⟩
  rcases h with h | h
  · exact h3 (hh.trans h)
  · exact h4 (hh.trans h)

theorem mc_s {K : Z.D.I} {p0 p1 v0 v1 p t : ℕ} (h : p = p0 ∨ p = p1) :
    Z.MC K p0 p1 v0 v1 (.s K p t) := by
  intro z p' v' h3 h4 _ _
  refine ⟨by simp, Or.inl rfl, ?_⟩
  rintro ⟨_, hh⟩
  rcases h with h | h
  · exact h3 (hh.trans h)
  · exact h4 (hh.trans h)

theorem mc_e {K : Z.D.I} {p0 p1 v0 v1 j : ℕ} : Z.MC K p0 p1 v0 v1 (.e K j) := by
  intro z p' v' _ _ _ _
  exact ⟨by simp, Or.inl rfl⟩

theorem ty_x (K : Z.D.I) (p v : ℕ) : Z.ty (.x K p v) = Z.D.ph K.1 (Z.D.u K.1) := by
  rw [Z.D.hu]; rfl

theorem ty_s (K : Z.D.I) (p v : ℕ) : Z.ty (.s K p v) = Z.D.ph K.1 (Z.D.a K.1) := by
  simp [ty, tyL, lab]

theorem ty_a (K : Z.D.I) (v : ℕ) : Z.ty (.a K v) = Z.D.ph K.1 (Z.D.a K.1) := by
  simp [ty, tyL, lab]

theorem ty_e (K : Z.D.I) (v : ℕ) : Z.ty (.e K v) = Z.D.ph K.1 (Z.D.e K.1) := by
  simp [ty, tyL, lab]

theorem swap_inv (a b : ℕ) : Function.Involutive (Equiv.swap a b) := by
  intro x; simp

theorem swap_lt {a b n c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) : Equiv.swap a b c < n := by
  rw [Equiv.swap_apply_def]; split_ifs <;> assumption

/-! ### The order inside the special sets -/

theorem ordE (hX : ∀ K, 1 ≤ Z.X K) {L : ℕ} (hL0 : 0 < L) (hL : k * L ≤ (Z.P - 2) * (Z.b - 2))
    (K : Z.D.I) {j j' : ℕ} (h : j < j') (h' : j' < Z.X K * Z.b) :
    Z.tH (.e K j') < Z.tH (.e K j) := by
  obtain ⟨S, hS, hS2⟩ := lb2 hX hL K 0 0 j j (Z.D.a K.1) (Z.D.e K.1) (Z.D.hae _) (.a K j) (.e K j)
    (by simp) (show j < _ by omega) (show j < _ by omega) (ty_a _ _) (ty_e _ _) ⟨rfl, le_rfl⟩
    (mc_a (Or.inl rfl)) mc_e
  have hid : Function.Involutive (id : ℕ → ℕ) := fun _ => rfl
  have hid' : Function.Involutive (id : ℕ × ℕ → ℕ × ℕ) := fun _ => rfl
  have key := transfer (F := F) (A := Z.A) (V := Z.V)
    (Z.mv K id id (Equiv.swap j j') id) (mv_inv hid hid (swap_inv _ _) hid')
    (u := .e K j) (u' := .e K j') (by simp [mv]) S ∅ (by
      intro φ hφ
      obtain ⟨h1, h2, h3, h4⟩ := hS2 φ hφ
      refine ⟨h1, ⟨_, h3⟩, ?_, ?_⟩
      · intro w hw
        by_cases w1 : w = Z.D.a K.1
        · subst w1; rw [h2] at hw; cases hw
        · by_cases w2 : w = Z.D.e K.1
          · subst w2; rw [h3] at hw; simp only [U.e.injEq, true_and] at hw; omega
          · obtain ⟨_, _, _, _, _, _, _, hh⟩ := h4 w w1 w2
            rw [hh] at hw; cases hw
      · apply not_emb_of (Z.D.Eae K.1)
        rw [h2, h3]
        simp only [mv, ite_true, Jn, id, Equiv.swap_apply_left]
        omega) (by
      intro φ h1 _ h3 h4
      exfalso
      obtain ⟨w, w', _, hb⟩ := bad_emb hid hid (swap_inv _ _) hid' (fun y hy =>
        mv_InV (fun _ h => h) (fun _ h => h) (fun _ hv => swap_lt (by omega) h' hv)
          (fun _ _ h1 h2 => ⟨h1, h2⟩) y hy) h1 h4
      rcases hb with ⟨p, v, q, t, _, _, e3, e4⟩ | ⟨q, t, i, _, e2, e3, e4⟩ | ⟨v, i, _, e2, e3, e4⟩
      · exact e3 e4
      · by_cases hij : i = j
        · exact h3 w' (hij ▸ e2)
        · by_cases hij' : i = j'
          · subst hij'; rw [Equiv.swap_apply_right] at e4; simp only [id] at e4; omega
          · rw [Equiv.swap_apply_of_ne_of_ne hij hij'] at e4; exact e4 e3
      · by_cases hij : i = j
        · exact h3 w' (hij ▸ e2)
        · by_cases hij' : i = j'
          · subst hij'; rw [Equiv.swap_apply_right] at e4; simp only [id] at e4; omega
          · rw [Equiv.swap_apply_of_ne_of_ne hij hij'] at e4; exact e4 e3)
  have : 0 < S.card := by rw [hS]; exact pow_pos hL0 _
  simp only [Finset.card_empty] at key
  unfold tH
  omega

theorem ordA (hX : ∀ K, 1 ≤ Z.X K) {L : ℕ} (hL0 : 0 < L) (hL : k * L ≤ (Z.P - 2) * (Z.b - 2))
    (K : Z.D.I) {v' v : ℕ} (h : v' < v) (h' : v < Z.X K * Z.b) :
    Z.tH (.a K v') < Z.tH (.a K v) := by
  obtain ⟨S, hS, hS2⟩ := lb2 hX hL K 0 0 v v (Z.D.a K.1) (Z.D.e K.1) (Z.D.hae _) (.a K v) (.e K v)
    (by simp) h' h' (ty_a _ _) (ty_e _ _) ⟨rfl, le_rfl⟩
    (mc_a (Or.inl rfl)) mc_e
  have hid : Function.Involutive (id : ℕ → ℕ) := fun _ => rfl
  have hid' : Function.Involutive (id : ℕ × ℕ → ℕ × ℕ) := fun _ => rfl
  have key := transfer (F := F) (A := Z.A) (V := Z.V)
    (Z.mv K id (Equiv.swap v v') id id) (mv_inv hid (swap_inv _ _) hid hid')
    (u := .a K v) (u' := .a K v') (by simp [mv]) S ∅ (by
      intro φ hφ
      obtain ⟨h1, h2, h3, h4⟩ := hS2 φ hφ
      refine ⟨h1, ⟨_, h2⟩, ?_, ?_⟩
      · intro w hw
        by_cases w1 : w = Z.D.a K.1
        · subst w1; rw [h2] at hw; simp only [U.a.injEq, true_and] at hw; omega
        · by_cases w2 : w = Z.D.e K.1
          · subst w2; rw [h3] at hw; cases hw
          · obtain ⟨_, _, _, _, _, _, _, hh⟩ := h4 w w1 w2
            rw [hh] at hw; cases hw
      · apply not_emb_of (Z.D.Eae K.1)
        rw [h2, h3]
        simp only [mv, ite_true, Jn, id, Equiv.swap_apply_left]
        omega) (by
      intro φ h1 _ h3 h4
      exfalso
      obtain ⟨w, w', _, hb⟩ := bad_emb hid (swap_inv _ _) hid hid' (fun y hy =>
        mv_InV (fun _ h => h) (fun _ hv => swap_lt h' (by omega) hv) (fun _ h => h)
          (fun _ _ h1 h2 => ⟨h1, h2⟩) y hy) h1 h4
      rcases hb with ⟨p, v, q, t, _, _, e3, e4⟩ | ⟨q, t, i, _, e2, e3, e4⟩ | ⟨i, j, e1, _, e3, e4⟩
      · exact e3 e4
      · exact e4 e3
      · by_cases hij : i = v
        · exact h3 w (hij ▸ e1)
        · by_cases hij' : i = v'
          · subst hij'; rw [Equiv.swap_apply_right] at e4; simp only [id] at e4; omega
          · rw [Equiv.swap_apply_of_ne_of_ne hij hij'] at e4; exact e4 e3)
  have : 0 < S.card := by rw [hS]; exact pow_pos hL0 _
  simp only [Finset.card_empty] at key
  unfold tH
  omega

end Host

end Lower
/-! ### The order inside the sets `S` and inside the main classes -/

section Upper

namespace Host

variable {n : ℕ} {F : Digraph (Fin (n + 3))} {Z : Host F}

theorem V_pos {y : U Z.D.I} (h : Z.InV y) : 0 < Z.V.card := Finset.card_pos.2 ⟨y, Z.mem_V.2 h⟩

theorem inv_id : Function.Involutive (id : ℕ → ℕ) := fun _ => rfl

theorem level_lt {P q t q' t' : ℕ} (ht : t < P) (h : P * q' + t' < P * q + t) : q' ≤ q := by
  by_contra hh
  push Not at hh
  have : P * (q + 1) ≤ P * q' := Nat.mul_le_mul_left _ hh
  rw [Nat.mul_add] at this
  omega

theorem index_le {P q t : ℕ} (hq : q < P) (ht : t < P) : P * q + t + 1 ≤ P * P := by
  have : P * (q + 1) ≤ P * P := Nat.mul_le_mul_left _ hq
  rw [Nat.mul_add] at this
  omega

theorem ordS (hX : ∀ K, 1 ≤ Z.X K) {L : ℕ}
    (hL : (n + 3) * L ≤ (Z.P - 2) * (Z.b - 2))
    (hQ : Z.P * Z.P * Z.Q ≤ Z.b)
    (hS : Z.P * Z.P * ((n + 3) ^ 2 * Z.V.card ^ (n + 1)) < Z.Q * L ^ (n + 1))
    (K : Z.D.I) {q t q' t' : ℕ} (ht : t < q) (hq : q < Z.P) (ht' : t' < q') (hq' : q' < Z.P)
    (h : Z.P * q' + t' < Z.P * q + t) :
    Z.tH (.s K q' t') < Z.tH (.s K q t) := by
  classical
  have hne : (q, t) ≠ (q', t') := by
    intro hh; simp only [Prod.mk.injEq] at hh; obtain ⟨rfl, rfl⟩ := hh; omega
  have hidx := index_le hq (ht.trans hq)
  have hsz : ∀ j, j < (Z.P * q + t) * Z.Q → j < Z.X K * Z.b := by
    intro j hj
    have h1 : (Z.P * q + t) * Z.Q ≤ Z.P * Z.P * Z.Q := Nat.mul_le_mul_right _ (by omega)
    have h2 : Z.b ≤ Z.X K * Z.b := Nat.le_mul_of_pos_left _ (hX _)
    omega
  let J := Finset.Ico ((Z.P * q' + t') * Z.Q) ((Z.P * q + t) * Z.Q)
  have hS1 : ∀ j ∈ J, ∃ S : Finset (Fin (n + 3) → U Z.D.I), S.card = L ^ (n + 1) ∧
      ∀ φ ∈ S, φ ∈ Z.Em ∧ φ (Z.D.a K.1) = .s K q t ∧ φ (Z.D.e K.1) = .e K j ∧
        ∀ w, w ≠ Z.D.a K.1 → w ≠ Z.D.e K.1 → Z.Cand K q q' 0 0 (φ w) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact lb2 hX hL K q q' 0 0 (Z.D.a K.1) (Z.D.e K.1) (Z.D.hae _) (.s K q t) (.e K j)
      (by simp) ⟨ht, hq⟩ (hsz j hj.2) (ty_s _ _ _) (ty_e _ _) ⟨rfl, hj.2⟩
      (mc_s (Or.inl rfl)) mc_e
  choose! S hSc hS2 using hS1
  let Bd := (Finset.range Z.P ×ˢ Finset.range Z.P).biUnion (fun y =>
    if (U.s K q' t' : U Z.D.I) = .s K y.1 y.2 then ∅ else
      (EmbS F Z.A Z.V).filter (fun φ => (∃ w, φ w = .s K q' t') ∧ ∃ w, φ w = .s K y.1 y.2))
  have hBd : Bd.card ≤ Z.P * Z.P * ((n + 3) ^ 2 * Z.V.card ^ (n + 1)) := by
    have := Finset.card_biUnion_le_card_mul (Finset.range Z.P ×ˢ Finset.range Z.P) (fun y =>
      if (U.s K q' t' : U Z.D.I) = .s K y.1 y.2 then ∅ else
      (EmbS F Z.A Z.V).filter (fun φ => (∃ w, φ w = .s K q' t') ∧ ∃ w, φ w = .s K y.1 y.2))
      ((n + 3) ^ 2 * Z.V.card ^ (n + 1)) (by
        intro y _
        split_ifs with hh
        · simp
        · exact cov2 (V_pos (y := .s K q t) ⟨ht, hq⟩) hh)
    rwa [Finset.card_product, Finset.card_range] at this
  have hGd := fam_card J S hSc (Z.D.e K.1) (fun j => U.e K j)
    (fun a b hab => by simpa using hab) (fun j hj φ hφ => (hS2 j hj φ hφ).2.2.1)
  have key := transfer (F := F) (A := Z.A) (V := Z.V)
    (Z.mv K (Equiv.swap q q') id id (Equiv.swap (q, t) (q', t')))
    (mv_inv (swap_inv _ _) inv_id inv_id (by intro x; simp))
    (u := .s K q t) (u' := .s K q' t') (by simp [mv]) (J.biUnion S) Bd (by
      intro φ hφ
      rw [Finset.mem_biUnion] at hφ
      obtain ⟨j, hj, hφ⟩ := hφ
      obtain ⟨h1, h2, h3, h4⟩ := hS2 j hj φ hφ
      rw [Finset.mem_Ico] at hj
      refine ⟨h1, ⟨_, h2⟩, ?_, ?_⟩
      · intro w hw
        by_cases w1 : w = Z.D.a K.1
        · subst w1; rw [h2] at hw; simp only [U.s.injEq, true_and] at hw
          exact hne (Prod.ext hw.1 hw.2)
        · by_cases w2 : w = Z.D.e K.1
          · subst w2; rw [h3] at hw; cases hw
          · obtain ⟨_, _, _, _, _, _, _, hh⟩ := h4 w w1 w2
            rw [hh] at hw; cases hw
      · apply not_emb_of (Z.D.Eae K.1)
        rw [h2, h3]
        simp only [mv, ite_true, Jn, id, Equiv.swap_apply_left]
        omega) (by
      intro φ h1 h2 h3 h4
      obtain ⟨w, w', _, hb⟩ := bad_emb (swap_inv _ _) inv_id inv_id (by intro x; simp)
        (fun y hy => mv_InV (fun _ hv => swap_lt hq hq' hv) (fun _ h => h) (fun _ h => h)
          (fun p s h1 h2 => by
            rw [Equiv.swap_apply_def]
            split_ifs
            · exact ⟨ht', hq'⟩
            · exact ⟨ht, hq⟩
            · exact ⟨h1, h2⟩) y hy) h1 h4
      have hV := (mem_EmbS.1 h1).1
      have two : ∀ p s, φ w' = .s K p s ∨ φ w = .s K p s → (p, s) ≠ (q', t') → φ ∈ Bd := by
        intro p s hps hne'
        have hin : Z.InV (.s K p s) := by
          rcases hps with hps | hps
          · exact hps ▸ Z.mem_V.1 (hV w')
          · exact hps ▸ Z.mem_V.1 (hV w)
        rw [Finset.mem_biUnion]
        refine ⟨(p, s), ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_range]; exact ⟨hin.2, hin.1.trans hin.2⟩
        · dsimp only
          rw [ite_eq_right (by
            intro hh; simp only [U.s.injEq, true_and] at hh
            exact hne' (Prod.ext hh.1.symm hh.2.symm))]
          rw [Finset.mem_filter]
          exact ⟨h1, h2, by rcases hps with hps | hps; exacts [⟨_, hps⟩, ⟨_, hps⟩]⟩
      rcases hb with ⟨p, v, a, s, _, e2, e3, e4⟩ | ⟨a, s, i, e1, e2, e3, e4⟩ | ⟨i, j, e1, _, e3, e4⟩
      · by_cases c1 : (a, s) = (q', t')
        · exfalso
          rw [c1, Equiv.swap_apply_right] at e4
          simp only [Prod.mk.injEq] at c1
          have := (Equiv.swap q q').injective (e4.trans (Equiv.swap_apply_right q q').symm)
          exact e3 (this.trans c1.1.symm)
        · exact two a s (Or.inl e2) c1
      · by_cases c1 : (a, s) = (q', t')
        · exfalso
          rw [c1, Equiv.swap_apply_right] at e4
          simp only [Prod.mk.injEq] at c1
          rw [c1.1, c1.2] at e3
          have : (Z.P * q' + t') * Z.Q ≤ (Z.P * q + t) * Z.Q := Nat.mul_le_mul_right _ h.le
          simp only [id] at e4
          omega
        · exact two a s (Or.inr e1) c1
      · exact absurd e3 e4)
  have hJ : Z.Q ≤ J.card := by
    rw [Nat.card_Ico, ← Nat.sub_mul]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have h5 : Z.Q * L ^ (n + 1) ≤ (J.biUnion S).card := by
    rw [hGd]; exact Nat.mul_le_mul_right _ hJ
  unfold tH
  omega

theorem ordX (hX : ∀ K, 1 ≤ Z.X K) {L : ℕ}
    (hL : (n + 3) * L ≤ (Z.P - 2) * (Z.b - 2)) (hLM : L ≤ Z.V.card)
    (h4 : (n + 3) ^ 4 * Z.V.card ^ n < L ^ (n + 1))
    (K : Z.D.I) {p v v' : ℕ} (hp : p < Z.P) (h : v' < v) (hv : v < Z.X K * Z.b) :
    Z.tH (.x K p v) < Z.tH (.x K p v') := by
  classical
  have hM := V_pos (Z := Z) (y := .x K p v) ⟨hp, hv⟩
  set y : U Z.D.I := .x K p v with hy
  set y' : U Z.D.I := .x K p v' with hy'
  have hyy : y ≠ y' := by rw [hy, hy']; simp; omega
  let σ := Z.mv K id (Equiv.swap v v') id id
  have hσ : Function.Involutive σ := mv_inv inv_id (swap_inv _ _) inv_id (fun _ => rfl)
  have hbad : ∀ φ ∈ Z.Em, σ ∘ φ ∉ Z.Em → ∃ w w' j, Ed F w w' ∧ φ w = .a K v ∧ φ w' = .e K j ∧
      v' < j ∧ j ≤ v := by
    intro φ h1 h4
    obtain ⟨w, w', hww, hb⟩ := bad_emb inv_id (swap_inv _ _) inv_id (fun _ => rfl) (fun y hy =>
        mv_InV (fun _ h => h) (fun _ hw => swap_lt hv (by omega) hw) (fun _ h => h)
          (fun _ _ h1 h2 => ⟨h1, h2⟩) y hy) h1 h4
    rcases hb with ⟨p, v, q, t, _, _, e3, e4⟩ | ⟨q, t, i, _, e2, e3, e4⟩ | ⟨i, j, e1, e2, e3, e4⟩
    · exact absurd e4 e3
    · exact absurd e3 e4
    · by_cases hij : i = v
      · subst hij
        rw [Equiv.swap_apply_left] at e4
        simp only [id] at e4
        exact ⟨w, w', j, hww, e1, e2, by omega, e3⟩
      · by_cases hij' : i = v'
        · subst hij'; rw [Equiv.swap_apply_right] at e4; simp only [id] at e4; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hij hij'] at e4; exact absurd e3 e4
  let G0 := (EmbS F Z.A Z.V).filter (fun φ => (∃ w, φ w = y') ∧ (∀ w, φ w ≠ y) ∧ σ ∘ φ ∉ Z.Em)
  let B0 := (EmbS F Z.A Z.V).filter (fun φ => (∃ w, φ w = y) ∧ (∀ w, φ w ≠ y') ∧ σ ∘ φ ∉ Z.Em)
  have key := transfer (F := F) (A := Z.A) (V := Z.V) σ hσ (u := y') (u' := y)
    (by simp [σ, mv, hy, hy']) G0 B0 (by
      intro φ hφ
      rw [Finset.mem_filter] at hφ
      exact ⟨hφ.1, hφ.2.1, hφ.2.2.1, hφ.2.2.2⟩) (by
      intro φ h1 h2 h3 h4
      rw [Finset.mem_filter]
      exact ⟨h1, h2, h3, h4⟩)
  let J := Finset.Ioc v' v
  have hS1 : ∀ j ∈ J, ∃ S : Finset (Fin (n + 3) → U Z.D.I), S.card = L ^ n ∧
      ∀ φ ∈ S, φ ∈ Z.Em ∧ φ (Z.D.u K.1) = y' ∧ φ (Z.D.a K.1) = .a K v ∧ φ (Z.D.e K.1) = .e K j ∧
        ∀ w, w ≠ Z.D.u K.1 → w ≠ Z.D.a K.1 → w ≠ Z.D.e K.1 → Z.Cand K 0 0 v v' (φ w) := by
    intro j hj
    rw [Finset.mem_Ioc] at hj
    exact lb3 hX hL K 0 0 v v' (Z.D.u K.1) (Z.D.a K.1) (Z.D.e K.1) (Z.D.hua _) (Z.D.hue _)
      (Z.D.hae _) y' (.a K v) (.e K j) (by simp [hy']) (by simp [hy']) (by simp)
      ⟨hp, by omega⟩ hv (show j < _ by omega) (ty_x _ _ _) (ty_a _ _) (ty_e _ _)
      ⟨Or.inl rfl, by rintro ⟨_, hh⟩; omega⟩ (Or.inl rfl) ⟨rfl, hj.2⟩ (mc_x (Or.inr rfl))
      (mc_a (Or.inl rfl)) mc_e
  choose! S hSc hS2 using hS1
  have hGd := fam_card J S hSc (Z.D.e K.1) (fun j => U.e K j)
    (fun a b hab => by simpa using hab) (fun j hj φ hφ => (hS2 j hj φ hφ).2.2.2.1)
  have hsub : J.biUnion S ⊆ G0.filter (fun φ => ∃ w w', Ed F w w' ∧ φ w = y' ∧ φ w' = .a K v) := by
    intro φ hφ
    rw [Finset.mem_biUnion] at hφ
    obtain ⟨j, hj, hφ⟩ := hφ
    obtain ⟨h1, h2, h3, h5, h6⟩ := hS2 j hj φ hφ
    rw [Finset.mem_Ioc] at hj
    rw [Finset.mem_filter, Finset.mem_filter]
    refine ⟨⟨h1, ⟨_, h2⟩, ?_, ?_⟩, _, _, Z.D.Eua K.1, h2, h3⟩
    · intro w hw
      by_cases w1 : w = Z.D.u K.1
      · subst w1; exact hyy (hw.symm.trans h2)
      · by_cases w2 : w = Z.D.a K.1
        · subst w2; rw [h3] at hw; simp [hy] at hw
        · by_cases w3 : w = Z.D.e K.1
          · subst w3; rw [h5] at hw; simp [hy] at hw
          · obtain ⟨_, _, _, _, _, m1, _, hh⟩ := h6 w w1 w2 w3
            rw [hh] at hw; simp only [hy, U.x.injEq] at hw; exact m1 hw.2.2
    · apply not_emb_of (Z.D.Eae K.1)
      rw [h3, h5]
      simp only [σ, mv, ite_true, Jn, id, Equiv.swap_apply_left]
      omega
  -- the embeddings through all of `y, a_v', a_v, e_j`
  let R := J.biUnion (fun j => (EmbS F Z.A Z.V).filter (fun φ => (∃ w, φ w = y) ∧
    (∃ w, φ w = .a K v') ∧ (∃ w, φ w = .a K v) ∧ ∃ w, φ w = .e K j))
  have hR : R.card * L ≤ J.card * ((n + 3) ^ 4 * Z.V.card ^ n) := by
    calc R.card * L ≤ R.card * Z.V.card := Nat.mul_le_mul_left _ hLM
      _ ≤ (∑ j ∈ J, _) * Z.V.card := Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ ≤ _ := by
        rw [Finset.sum_mul, ← smul_eq_mul (a := J.card), ← Finset.sum_const]
        apply Finset.sum_le_sum
        intro j _
        exact cov4 hM (by simp [hy]) (by simp [hy]) (by simp; omega) (by simp [hy]) (by simp)
          (by simp)
  have hJpos : 0 < J.card := by rw [Nat.card_Ioc]; omega
  have hR2 : R.card < J.card * L ^ n := by
    have h7 : R.card * L < J.card * L ^ n * L := by
      refine lt_of_le_of_lt hR ?_
      rw [mul_assoc, ← pow_succ]
      exact Nat.mul_lt_mul_of_pos_left h4 hJpos
    exact lt_of_mul_lt_mul_right h7 (Nat.zero_le _)
  -- the exchange of `y` and `y'`
  let ρ : U Z.D.I → U Z.D.I := fun z => if z = y then y' else z
  have hB : B0.card ≤ R.card +
      (G0.filter (fun φ => ¬ ∃ w w', Ed F w w' ∧ φ w = y' ∧ φ w' = .a K v)).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := B0) (fun φ => ∃ w, φ w = .a K v')]
    apply Nat.add_le_add
    · apply Finset.card_le_card
      intro φ hφ
      simp only [B0, Finset.mem_filter] at hφ
      obtain ⟨⟨h1, h2, h3, h5⟩, h6⟩ := hφ
      obtain ⟨w, w', j, _, e1, e2, e3, e4⟩ := hbad φ h1 h5
      rw [Finset.mem_biUnion]
      refine ⟨j, Finset.mem_Ioc.2 ⟨e3, e4⟩, ?_⟩
      rw [Finset.mem_filter]
      exact ⟨h1, h2, h6, ⟨w, e1⟩, ⟨w', e2⟩⟩
    · apply Finset.card_le_card_of_injOn (fun φ => ρ ∘ φ)
      · intro φ hφ
        simp only [B0, Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq] at hφ
        obtain ⟨⟨h1, h2, h3, h5⟩, h6⟩ := hφ
        obtain ⟨w, w', j, hww, e1, e2, e3, e4⟩ := hbad φ h1 h5
        have h1' := mem_EmbS.1 h1
        have ρa : ∀ z, z ≠ y → ρ z = z := fun z hz => by simp [ρ, hz]
        have ρy : ρ y = y' := by simp [ρ]
        have hj1 : ∀ z, z ≠ .a K v' → Z.Jn y z → Z.Jn y' z := by
          intro z hz hj
          cases z with
          | x K1 p1 v1 => exact hj
          | s K1 p1 t1 => exact hj
          | e K1 j => exact hj
          | a K1 v1 =>
            refine ⟨hj.1, ?_⟩
            rintro ⟨rfl, rfl⟩
            exact hz rfl
        have hlab : ∀ z, Z.ty (ρ z) = Z.ty z := by
          intro z
          by_cases hz : z = y
          · rw [hz, ρy]; rfl
          · rw [ρa z hz]
        have hloop : ∀ w w', F.Adj w w' → φ w ≠ φ w' := by
          intro w w' h hh
          have := (h1'.2.2 w w' h).1
          rw [hh] at this
          exact Z.D.ori _ _ this this
        have hem : ρ ∘ φ ∈ Z.Em := by
          rw [mem_EmbS]
          refine ⟨?_, ?_, ?_⟩
          · intro w
            by_cases hz : φ w = y
            · simp only [Function.comp, hz, ρy]
              exact Z.mem_V.2 ⟨hp, by omega⟩
            · simp only [Function.comp, ρa _ hz]; exact h1'.1 w
          · intro a c hac
            simp only [Function.comp] at hac
            apply h1'.2.1
            by_cases ha : φ a = y <;> by_cases hc : φ c = y
            · rw [ha, hc]
            · rw [ha, ρy, ρa _ hc] at hac; exact absurd hac.symm (h3 c)
            · rw [hc, ρy, ρa _ ha] at hac; exact absurd hac (h3 a)
            · rwa [ρa _ ha, ρa _ hc] at hac
          · intro a c hac
            have h7 := h1'.2.2 a c hac
            refine ⟨by simp only [Function.comp, hlab]; exact h7.1, ?_⟩
            simp only [Function.comp]
            by_cases ha : φ a = y <;> by_cases hc : φ c = y
            · exact absurd (ha.trans hc.symm) (hloop _ _ hac)
            · rw [ha, ρy, ρa _ hc]
              exact hj1 _ (fun hh => h6 ⟨c, hh⟩) (ha ▸ h7.2)
            · rw [hc, ρy, ρa _ ha]
              exact Z.Jn_symm (hj1 _ (fun hh => h6 ⟨a, hh⟩) (Z.Jn_symm (hc ▸ h7.2)))
            · rw [ρa _ ha, ρa _ hc]; exact h7.2
        simp only [G0, Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq]
        refine ⟨⟨hem, ?_, ?_, ?_⟩, ?_⟩
        · obtain ⟨c, hc⟩ := h2
          exact ⟨c, by simp [hc, ρy]⟩
        · intro c hc
          simp only [Function.comp] at hc
          by_cases hz : φ c = y
          · rw [hz, ρy] at hc; exact hyy hc.symm
          · rw [ρa _ hz] at hc; exact hz hc
        · apply not_emb_of hww
          simp only [Function.comp, e1, e2]
          rw [ρa _ (by simp [hy]), ρa _ (by simp [hy])]
          simp only [σ, mv, ite_true, Jn, id, Equiv.swap_apply_left]
          omega
        · rintro ⟨c, c', hcc, g1, g2⟩
          simp only [Function.comp] at g1 g2
          have g3 : φ c = y := by
            by_contra hz
            rw [ρa _ hz] at g1; exact h3 c g1
          have g4 : φ c' = .a K v := by
            by_cases hz : φ c' = y
            · rw [hz, ρy] at g2; simp [hy'] at g2
            · rwa [ρa _ hz] at g2
          have g5 : Z.Jn (φ c) (φ c') := by
            rcases hcc with hcc | hcc
            · exact (h1'.2.2 _ _ hcc).2
            · exact Z.Jn_symm (h1'.2.2 _ _ hcc).2
          rw [g3, g4] at g5
          exact g5.2 ⟨rfl, rfl⟩
      · intro φ hφ ψ hψ hh
        simp only [B0, Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq] at hφ hψ
        funext c
        have h8 := congrFun hh c
        simp only [Function.comp, ρ] at h8
        split_ifs at h8 with a1 a2 a2
        · rw [a1, a2]
        · exact absurd h8.symm (hψ.1.2.2.1 c)
        · exact absurd h8 (hφ.1.2.2.1 c)
        · exact h8
  have hG := Finset.card_filter_add_card_filter_not (s := G0)
    (fun φ => ∃ w w', Ed F w w' ∧ φ w = y' ∧ φ w' = .a K v)
  have h9 := Finset.card_le_card hsub
  rw [hGd] at h9
  unfold tH
  omega

end Host

end Upper
/-! ### The order of the levels -/

section Levels

namespace Host

variable {n : ℕ} {F : Digraph (Fin (n + 3))} {Z : Host F}

theorem ordL_succ (hX : ∀ K, 1 ≤ Z.X K) {L : ℕ}
    (hL : (n + 3) * L ≤ (Z.P - 2) * (Z.b - 2)) (K : Z.D.I)
    (h3 : (3 * (Z.X K * Z.b) + Z.P * Z.P * (Z.P * Z.P * Z.Q)) * ((n + 3) ^ 3 * Z.V.card ^ n)
      < L ^ (n + 1))
    {p' v v' : ℕ} (hp : p' + 1 < Z.P) (hv : v < Z.X K * Z.b) (hv' : v' < Z.X K * Z.b) :
    Z.tH (.x K (p' + 1) v) < Z.tH (.x K p' v') := by
  classical
  have hM := V_pos (Z := Z) (y := .x K (p' + 1) v) ⟨hp, hv⟩
  set y : U Z.D.I := .x K (p' + 1) v with hy
  set y' : U Z.D.I := .x K p' v' with hy'
  set c := (n + 3) ^ 3 * Z.V.card ^ n with hc
  let πs : ℕ × ℕ → ℕ × ℕ := fun q =>
    if q.2 < p' then (Equiv.swap (p' + 1) p' q.1, q.2) else q
  have hπs : Function.Involutive πs := by
    rintro ⟨q, t⟩
    by_cases h : t < p' <;> simp [πs, h]
  let σ := Z.mv K (Equiv.swap (p' + 1) p') (Equiv.swap v v') id πs
  have hσ : Function.Involutive σ := mv_inv (swap_inv _ _) (swap_inv _ _) inv_id hπs
  have hσV : ∀ z, Z.InV z → Z.InV (σ z) := fun z hz =>
    mv_InV (fun _ h => swap_lt hp (by omega) h) (fun _ h => swap_lt hv hv' h) (fun _ h => h)
      (fun q t h1 h2 => by
        by_cases h : t < p'
        · simp only [πs, h, ite_true]
          refine ⟨?_, swap_lt hp (by omega) h2⟩
          rw [Equiv.swap_apply_def]; split_ifs <;> omega
        · simp only [πs, h, ite_false]; exact ⟨h1, h2⟩) z hz
  let B1 := (Finset.range (Z.X K * Z.b)).biUnion (fun v1 => (EmbS F Z.A Z.V).filter (fun φ =>
    (∃ w, φ w = y) ∧ (∃ w, φ w = .s K (p' + 1) p') ∧ ∃ w, φ w = .x K p' v1))
  let B2 := ((Finset.range Z.P ×ˢ Finset.range Z.P) ×ˢ Finset.range (Z.P * Z.P * Z.Q)).biUnion
    (fun z => (EmbS F Z.A Z.V).filter (fun φ =>
      (∃ w, φ w = y) ∧ (∃ w, φ w = .s K z.1.1 z.1.2) ∧ ∃ w, φ w = .e K z.2))
  let B3 := (Finset.range (Z.X K * Z.b) ×ˢ ({v, v'} : Finset ℕ)).biUnion
    (fun z => (EmbS F Z.A Z.V).filter (fun φ =>
      (∃ w, φ w = y) ∧ (∃ w, φ w = .a K z.2) ∧ ∃ w, φ w = .e K z.1))
  have c1 : B1.card ≤ Z.X K * Z.b * c := by
    refine (Finset.card_biUnion_le_card_mul _ _ c ?_).trans (by rw [Finset.card_range])
    intro z _
    exact cov3 hM (by simp [hy]) (by simp [hy]) (by simp)
  have c2 : B2.card ≤ Z.P * Z.P * (Z.P * Z.P * Z.Q) * c := by
    refine (Finset.card_biUnion_le_card_mul _ _ c ?_).trans (by
      rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range])
    intro z _
    exact cov3 hM (by simp [hy]) (by simp [hy]) (by simp)
  have c3 : B3.card ≤ Z.X K * Z.b * 2 * c := by
    refine (Finset.card_biUnion_le_card_mul _ _ c ?_).trans (by
      rw [Finset.card_product, Finset.card_range]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ Finset.card_le_two))
    intro z _
    exact cov3 hM (by simp [hy]) (by simp [hy]) (by simp)
  obtain ⟨S, hS, hS2⟩ := lb2 hX hL K p' (p' + 1) v v' (Z.D.u K.1) (Z.D.a K.1) (Z.D.hua _) y'
    (.s K (p' + 1) p') (by simp [hy']) ⟨by omega, hv'⟩ ⟨by omega, hp⟩ (ty_x _ _ _) (ty_s _ _ _)
    ⟨Or.inl rfl, by rintro ⟨_, hh⟩; omega⟩ (mc_x (Or.inr rfl)) (mc_s (Or.inr rfl))
  have key := transfer (F := F) (A := Z.A) (V := Z.V) σ hσ (u := y') (u' := y)
    (by simp [σ, mv, hy, hy']) S (B1 ∪ B2 ∪ B3) (by
      intro φ hφ
      obtain ⟨h1, h2, h3, h4⟩ := hS2 φ hφ
      refine ⟨h1, ⟨_, h2⟩, ?_, ?_⟩
      · intro w hw
        by_cases w1 : w = Z.D.u K.1
        · subst w1; rw [h2] at hw; simp [hy, hy'] at hw
        · by_cases w2 : w = Z.D.a K.1
          · subst w2; rw [h3] at hw; simp [hy] at hw
          · obtain ⟨_, _, _, _, m1, _, _, hh⟩ := h4 w w1 w2
            rw [hh] at hw; simp only [hy, U.x.injEq] at hw; exact m1 hw.2.1
      · apply not_emb_of (Z.D.Eua K.1)
        rw [h2, h3]
        simp [σ, mv, Jn, hy', πs]) (by
      intro φ h1 h2 h3 h4
      obtain ⟨w, w', _, hb⟩ := bad_emb (swap_inv _ _) (swap_inv _ _) inv_id hπs hσV h1 h4
      have hV := fun w => Z.mem_V.1 ((mem_EmbS.1 h1).1 w)
      rw [Finset.mem_union, Finset.mem_union]
      rcases hb with ⟨p, v1, q, t, e1, e2, e3, e4⟩ | ⟨q, t, i, e1, e2, e3, e4⟩ |
        ⟨i, j, e1, e2, e3, e4⟩
      · left; left
        have i1 := hV w
        have i2 := hV w'
        rw [e1] at i1
        rw [e2] at i2
        have ht : ¬ t < p' := by
          intro ht
          simp only [πs, ht, ite_true] at e4
          exact e3 ((Equiv.swap _ _).injective e4)
        simp only [πs, ht, ite_false] at e4
        have hqt : t < q := i2.1
        have : q = p' + 1 ∧ p = p' ∧ t = p' := by
          rw [Equiv.swap_apply_def] at e4
          split_ifs at e4 <;> omega
        obtain ⟨rfl, rfl, rfl⟩ := this
        rw [Finset.mem_biUnion]
        refine ⟨v1, Finset.mem_range.2 i1.2, ?_⟩
        rw [Finset.mem_filter]
        exact ⟨h1, h2, ⟨_, e2⟩, ⟨_, e1⟩⟩
      · left; right
        have i1 := hV w
        rw [e1] at i1
        rw [Finset.mem_biUnion]
        refine ⟨((q, t), i), ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_range]
          refine ⟨⟨i1.2, i1.1.trans i1.2⟩, lt_of_lt_of_le e3 (Nat.mul_le_mul_right _ ?_)⟩
          have := index_le i1.2 (i1.1.trans i1.2)
          omega
        · rw [Finset.mem_filter]
          exact ⟨h1, h2, ⟨_, e1⟩, ⟨_, e2⟩⟩
      · right
        have i2 := hV w'
        rw [e2] at i2
        rw [Finset.mem_biUnion]
        refine ⟨(j, i), ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_insert,
            Finset.mem_singleton]
          refine ⟨i2, ?_⟩
          by_contra hcon
          push Not at hcon
          rw [Equiv.swap_apply_of_ne_of_ne hcon.1 hcon.2] at e4
          exact e4 e3
        · rw [Finset.mem_filter]
          exact ⟨h1, h2, ⟨_, e1⟩, ⟨_, e2⟩⟩)
  have h8 : (B1 ∪ B2 ∪ B3).card ≤
      (3 * (Z.X K * Z.b) + Z.P * Z.P * (Z.P * Z.P * Z.Q)) * c := by
    refine (Finset.card_union_le _ _).trans ?_
    refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
    refine (Nat.add_le_add (Nat.add_le_add c1 c2) c3).trans (le_of_eq ?_)
    ring
  have hS' : S.card = L ^ (n + 1) := hS
  unfold tH
  omega

theorem ordL (hX : ∀ K, 1 ≤ Z.X K) {L : ℕ}
    (hL : (n + 3) * L ≤ (Z.P - 2) * (Z.b - 2)) (K : Z.D.I)
    (h3 : (3 * (Z.X K * Z.b) + Z.P * Z.P * (Z.P * Z.P * Z.Q)) * ((n + 3) ^ 3 * Z.V.card ^ n)
      < L ^ (n + 1))
    {p' v' : ℕ} (hv' : v' < Z.X K * Z.b) (p : ℕ) :
    p' < p → p < Z.P → ∀ v < Z.X K * Z.b, Z.tH (.x K p v) < Z.tH (.x K p' v') := by
  induction p with
  | zero => intro h; omega
  | succ p ih =>
    intro h1 h2 v hv
    rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | rfl
    · exact (ordL_succ hX hL K h3 h2 hv hv).trans (ih h (by omega) v hv)
    · exact ordL_succ hX hL K h3 h2 hv hv'

end Host

end Levels
/-! ### The leading term -/

section Leading

/-- The host with trivial parameters; it only carries the target. -/
def Target.triv {k : ℕ} {F : Digraph (Fin k)} (D : Target F) : Host F := ⟨D, fun _ => 1, 0, 0, 0⟩

/-- Labels of the sets of the host. -/
abbrev Target.Lb {k : ℕ} {F : Digraph (Fin k)} (D : Target F) : Type := D.I × Fin 4

/-- Two sets, one of them main, are joined up to few exceptions (if the types are adjacent). -/
def Target.Jid {k : ℕ} {F : Digraph (Fin k)} (D : Target F) (T T' : D.Lb) : Prop :=
  (T.2 = 0 ∧ D.triv.inJ T' T.1.2) ∨ (T'.2 = 0 ∧ D.triv.inJ T T'.1.2)

/-- Admissible assignments of sets to the vertices of `F`: `y` goes to `T`, all others to main
classes. -/
def Target.Adm {k : ℕ} {F : Digraph (Fin k)} (D : Target F) (T : D.Lb) (y : Fin k)
    (ψ : Fin k → D.Lb) : Prop :=
  ψ y = T ∧ (∀ w, w ≠ y → (ψ w).2 = 0) ∧
    ∀ w w', F.Adj w w' → D.H.Adj (D.triv.tyL (ψ w)) (D.triv.tyL (ψ w')) ∧ D.Jid (ψ w) (ψ w')

open Classical in
/-- The leading coefficient of the embedding count, as a function of the class sizes. -/
noncomputable def Target.lead {k : ℕ} {F : Digraph (Fin k)} (D : Target F) {R : Type}
    [CommSemiring R] (T : D.Lb) (ξ : D.I → R) : R :=
  ∑ y : Fin k, ∑ ψ ∈ Finset.univ.filter (D.Adm T y), ∏ w ∈ Finset.univ.erase y, ξ (ψ w).1

namespace Host

variable {n : ℕ} {F : Digraph (Fin (n + 3))} {Z : Host F}

theorem jid_of_jn {y z : U Z.D.I} (h : Z.Jn y z) (h' : (Z.lab y).2 = 0 ∨ (Z.lab z).2 = 0) :
    Z.D.Jid (Z.lab y) (Z.lab z) := by
  cases y <;> cases z <;> simp only [lab, Jn] at h h' ⊢ <;>
    first
    | exact Or.inl ⟨rfl, Or.inl h⟩
    | exact Or.inl ⟨rfl, h.1⟩
    | exact Or.inl ⟨rfl, h⟩
    | exact Or.inr ⟨rfl, h.1⟩
    | exact Or.inr ⟨rfl, h⟩
    | (exfalso; revert h'; decide)

theorem jid_symm {T T' : Z.D.Lb} (h : Z.D.Jid T T') : Z.D.Jid T' T := Or.symm h

theorem jn_of_jid {y z : U Z.D.I} (h : Z.D.Jid (Z.lab y) (Z.lab z)) (h1 : (Z.lab y).2 = 0)
    (h2 : (Z.lab z).2 = 0) : Z.Jn y z := by
  cases y <;> cases z <;> simp only [lab, Jn] at h h1 h2 ⊢ <;>
    first
    | (exfalso; revert h1; decide)
    | (exfalso; revert h2; decide)
    | skip
  rcases h with ⟨_, h | h⟩ | ⟨_, h | h⟩
  · exact h
  · exact absurd rfl h.1
  · exact h.symm
  · exact absurd rfl h.1

open Classical in
variable (Z) in
/-- The special vertices. -/
noncomputable def Spec : Finset (U Z.D.I) := Z.V.filter (fun z => (Z.lab z).2 ≠ 0)

open Classical in
variable (Z) in
/-- The few main vertices to which `u` is exceptionally not joined. -/
noncomputable def Miss (u : U Z.D.I) : Finset (U Z.D.I) :=
  Z.V.filter (fun z => (Z.lab z).2 = 0 ∧ Z.D.Jid (Z.lab u) (Z.lab z) ∧ ¬ Z.Jn u z)

theorem card_Miss (u : U Z.D.I) :
    (Z.Miss u).card ≤ Z.X (Z.lab u).1 * Z.b + Z.P := by
  classical
  cases u with
  | x K p v =>
    have : Z.Miss (.x K p v) = ∅ := by
      rw [Miss, Finset.filter_eq_empty_iff]
      rintro z _ ⟨h1, h2, h3⟩
      exact h3 (jn_of_jid h2 rfl h1)
    rw [this]; simp
  | s K p t =>
    have : Z.Miss (.s K p t) ⊆ (Finset.range (Z.X K * Z.b)).image (fun v => .x K p v) := by
      intro z hz
      rw [Miss, Finset.mem_filter] at hz
      obtain ⟨h0, h1, h2, h3⟩ := hz
      rw [mem_V] at h0
      cases z with
      | x K' p' v' =>
        have h4 : Z.inJ (K, 1) K'.2 := by
          rcases h2 with ⟨h, _⟩ | ⟨_, h⟩
          · exact absurd h (by simp [lab])
          · exact h
        have h5 : K' = K ∧ p' = p := by
          by_contra hh; exact h3 ⟨h4, hh⟩
        obtain ⟨rfl, rfl⟩ := h5
        exact Finset.mem_image.2 ⟨v', Finset.mem_range.2 h0.2, rfl⟩
      | s => simp [lab] at h1
      | a => simp [lab] at h1
      | e => simp [lab] at h1
    refine (Finset.card_le_card this).trans (Finset.card_image_le.trans ?_)
    simp [lab]
  | a K v =>
    have : Z.Miss (.a K v) ⊆ (Finset.range Z.P).image (fun p => .x K p v) := by
      intro z hz
      rw [Miss, Finset.mem_filter] at hz
      obtain ⟨h0, h1, h2, h3⟩ := hz
      rw [mem_V] at h0
      cases z with
      | x K' p' v' =>
        have h4 : Z.inJ (K, 2) K'.2 := by
          rcases h2 with ⟨h, _⟩ | ⟨_, h⟩
          · exact absurd h (by simp [lab])
          · exact h
        have h5 : K' = K ∧ v' = v := by
          by_contra hh; exact h3 ⟨h4, hh⟩
        obtain ⟨rfl, rfl⟩ := h5
        exact Finset.mem_image.2 ⟨p', Finset.mem_range.2 h0.1, rfl⟩
      | s => simp [lab] at h1
      | a => simp [lab] at h1
      | e => simp [lab] at h1
    refine (Finset.card_le_card this).trans (Finset.card_image_le.trans ?_)
    simp [lab]
  | e K j =>
    have : Z.Miss (.e K j) = ∅ := by
      rw [Miss, Finset.filter_eq_empty_iff]
      rintro z _ ⟨h1, h2, h3⟩
      apply h3
      cases z with
      | x K' p' v' =>
        rcases h2 with ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd h (by simp [lab])
        · exact h
      | s => simp [lab] at h1
      | a => simp [lab] at h1
      | e => simp [lab] at h1
    rw [this]; simp

theorem card_main (K : Z.D.I) :
    (Z.mainS K).card = Z.X K * (Z.P * Z.b) := by
  classical
  rw [mainS, Finset.card_image_of_injective _ (by
    rintro ⟨a, b⟩ ⟨c, d⟩ h; simpa using h), Finset.card_product, Finset.card_range,
    Finset.card_range]
  ring

theorem filter_lab (K : Z.D.I) [DecidablePred fun z => Z.lab z = (K, 0)] :
    Z.V.filter (fun z => Z.lab z = (K, 0)) = Z.mainS K := by
  classical
  ext z
  rw [Finset.mem_filter, mem_V]
  cases z <;> simp [mainS, lab, InV]
  · constructor
    · rintro ⟨h, rfl⟩; exact ⟨h, rfl⟩
    · rintro ⟨h, rfl⟩; exact ⟨h, rfl⟩

theorem card_spec_le (K : Z.D.I) : (Z.specS K).card ≤ Z.P * Z.P + 2 * (Z.X K * Z.b) := by
  classical
  rw [specS]
  refine (Finset.card_union_le _ _).trans ?_
  apply Nat.add_le_add
  · refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp
  · refine (Finset.card_union_le _ _).trans ?_
    rw [two_mul]
    apply Nat.add_le_add <;> exact Finset.card_image_le.trans (by simp)

theorem card_Spec : (Z.Spec).card ≤ ∑ K, (Z.P * Z.P + 2 * (Z.X K * Z.b)) := by
  classical
  have : Z.Spec ⊆ Finset.univ.biUnion Z.specS := by
    intro z hz
    rw [Spec, Finset.mem_filter, V, Finset.mem_biUnion] at hz
    obtain ⟨⟨K, _, h1⟩, h2⟩ := hz
    rw [Finset.mem_biUnion]
    refine ⟨K, Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.1 h1 with h | h
    · rw [mainS, Finset.mem_image] at h
      obtain ⟨_, _, rfl⟩ := h
      exact absurd rfl h2
    · exact h
  exact (Finset.card_le_card this).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun K _ => card_spec_le K))

theorem card_V : (Z.V).card ≤ ∑ K, (Z.X K * (Z.P * Z.b) + (Z.P * Z.P + 2 * (Z.X K * Z.b))) := by
  classical
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun K _ => ?_)
  refine (Finset.card_union_le _ _).trans ?_
  rw [card_main]
  exact Nat.add_le_add_left (card_spec_le K) _

open Classical in
/-- Maps with `y ↦ u` and a further value in a small set. -/
theorem two_fix (V : Finset (U Z.D.I)) (Y : Finset (U Z.D.I)) (u : U Z.D.I) {y w : Fin (n + 3)}
    (h : w ≠ y) :
    ((Fintype.piFinset fun _ : Fin (n + 3) => V).filter (fun φ => φ y = u ∧ φ w ∈ Y)).card
      ≤ Y.card * V.card ^ (n + 1) := by
  have h1 : ((Fintype.piFinset fun _ : Fin (n + 3) => V).filter (fun φ => φ y = u ∧ φ w ∈ Y)) ⊆
      Y.biUnion (fun z => (Fintype.piFinset fun _ : Fin (n + 3) => V).filter
        (fun φ => ∀ c ∈ ({y, w} : Finset (Fin (n + 3))), φ c = if c = y then u else z)) := by
    intro φ hφ
    rw [Finset.mem_filter] at hφ
    rw [Finset.mem_biUnion]
    refine ⟨φ w, hφ.2.2, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨hφ.1, ?_⟩
    simp [hφ.2.1, h]
  refine (Finset.card_le_card h1).trans (Finset.card_biUnion_le_card_mul _ _ _ ?_)
  intro z _
  have := card_fix V {y, w} (fun c => if c = y then u else z)
  rwa [Finset.card_pair h.symm] at this

open Classical in
/-- Maps with `y ↦ u` that identify two vertices. -/
theorem coll_fix (V : Finset (U Z.D.I)) (u : U Z.D.I) (y : Fin (n + 3)) {w w' : Fin (n + 3)}
    (h : w ≠ w') :
    ((Fintype.piFinset fun _ : Fin (n + 3) => V).filter (fun φ => φ y = u ∧ φ w = φ w')).card
      ≤ V.card ^ (n + 1) := by
  by_cases h1 : w = y
  · subst h1
    refine le_trans (Finset.card_le_card ?_)
      ((two_fix (Z := Z) V {u} u h.symm).trans (by simp))
    intro φ hφ
    rw [Finset.mem_filter] at hφ ⊢
    exact ⟨hφ.1, hφ.2.1, by rw [Finset.mem_singleton, ← hφ.2.2]; exact hφ.2.1⟩
  · by_cases h2 : w' = y
    · subst h2
      refine le_trans (Finset.card_le_card ?_)
        ((two_fix (Z := Z) V {u} u h).trans (by simp))
      intro φ hφ
      rw [Finset.mem_filter] at hφ ⊢
      exact ⟨hφ.1, hφ.2.1, by rw [Finset.mem_singleton, hφ.2.2]; exact hφ.2.1⟩
    · have h3 : ((Fintype.piFinset fun _ : Fin (n + 3) => V).filter
          (fun φ => φ y = u ∧ φ w = φ w')) ⊆
          V.biUnion (fun z => (Fintype.piFinset fun _ : Fin (n + 3) => V).filter
          (fun φ => ∀ c ∈ ({y, w, w'} : Finset (Fin (n + 3))), φ c = if c = y then u else z)) := by
        intro φ hφ
        rw [Finset.mem_filter] at hφ
        rw [Finset.mem_biUnion]
        refine ⟨φ w, Fintype.mem_piFinset.1 hφ.1 w, ?_⟩
        rw [Finset.mem_filter]
        refine ⟨hφ.1, ?_⟩
        simp [hφ.2.1, h1, h2, ← hφ.2.2]
      refine (Finset.card_le_card h3).trans ((Finset.card_biUnion_le_card_mul _ _ (V.card ^ n)
        ?_).trans (by rw [pow_succ, mul_comm]))
      intro z _
      have := card_fix V {y, w, w'} (fun c => if c = y then u else z)
      rwa [Finset.card_eq_three.2 ⟨y, w, w', Ne.symm h1, Ne.symm h2, h, rfl⟩] at this

open Classical in
/-- The ideal count. -/
theorem ideal_count (u : U Z.D.I) (hu : u ∈ Z.V) (y : Fin (n + 3)) :
    ((Fintype.piFinset fun _ : Fin (n + 3) => Z.V).filter
      (fun φ => φ y = u ∧ Z.D.Adm (Z.lab u) y (fun w => Z.lab (φ w)))).card
      = (∑ ψ ∈ Finset.univ.filter (Z.D.Adm (Z.lab u) y),
        ∏ w ∈ Finset.univ.erase y, Z.X (ψ w).1) * (Z.P * Z.b) ^ (n + 2) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun φ w => Z.lab (φ w))
    (t := Finset.univ.filter (Z.D.Adm (Z.lab u) y)) (by
      intro φ hφ
      rw [Finset.mem_coe, Finset.mem_filter] at hφ
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hφ.2.2⟩), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ψ hψ
  rw [Finset.mem_filter] at hψ
  have h1 : (((Fintype.piFinset fun _ : Fin (n + 3) => Z.V).filter
      (fun φ => φ y = u ∧ Z.D.Adm (Z.lab u) y (fun w => Z.lab (φ w)))).filter
      (fun φ => (fun w => Z.lab (φ w)) = ψ)) =
      Fintype.piFinset (fun w => if w = y then {u} else Z.mainS (ψ w).1) := by
    ext φ
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩ w
      by_cases hw : w = y
      · subst hw; simp [h2]
      · simp only [hw, ite_false]
        rw [← filter_lab, Finset.mem_filter]
        refine ⟨h1 w, ?_⟩
        rw [← h4]
        exact Prod.ext rfl (h3.2.1 w hw)
    · intro h
      have h2 : φ y = u := by simpa using h y
      have h3 : ∀ w, w ≠ y → φ w ∈ Z.V ∧ Z.lab (φ w) = ((ψ w).1, 0) := by
        intro w hw
        have := h w
        simp only [hw, ite_false] at this
        rwa [← filter_lab, Finset.mem_filter] at this
      have h4 : (fun w => Z.lab (φ w)) = ψ := by
        funext w
        by_cases hw : w = y
        · subst hw; rw [h2]; exact hψ.2.1.symm
        · rw [(h3 w hw).2]; exact Prod.ext rfl (hψ.2.2.1 w hw).symm
      refine ⟨⟨fun w => ?_, h2, ?_⟩, h4⟩
      · by_cases hw : w = y
        · subst hw; rw [h2]; exact hu
        · exact (h3 w hw).1
      · rw [h4]; exact hψ.2
  rw [h1, Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ y)]
  simp only [ite_true, Finset.card_singleton, one_mul]
  have h2 : ∀ w ∈ Finset.univ.erase y, (if w = y then {u} else Z.mainS (ψ w).1).card
      = Z.X (ψ w).1 * (Z.P * Z.b) := by
    intro w hw
    rw [ite_eq_right (Finset.ne_of_mem_erase hw), card_main]
  rw [Finset.prod_congr rfl h2, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rfl

theorem lead_estimate (u : U Z.D.I) (hu : u ∈ Z.V) (c : ℕ) (hc : 1 ≤ c)
    (h1 : Z.Spec.card ≤ c) (h2 : (Z.Miss u).card ≤ c) :
    Z.tH u ≤ Z.D.lead (Z.lab u) Z.X * (Z.P * Z.b) ^ (n + 2) +
        2 * (n + 3) ^ 3 * c * Z.V.card ^ (n + 1) ∧
      Z.D.lead (Z.lab u) Z.X * (Z.P * Z.b) ^ (n + 2) ≤ Z.tH u +
        2 * (n + 3) ^ 3 * c * Z.V.card ^ (n + 1) := by
  classical
  set M := Z.V.card
  let Ay : Fin (n + 3) → Finset (Fin (n + 3) → U Z.D.I) := fun y => Z.Em.filter (fun φ => φ y = u)
  let By : Fin (n + 3) → Finset (Fin (n + 3) → U Z.D.I) := fun y =>
    (Fintype.piFinset fun _ : Fin (n + 3) => Z.V).filter
      (fun φ => φ y = u ∧ Z.D.Adm (Z.lab u) y (fun w => Z.lab (φ w)))
  have e1 : Z.tH u = ∑ y, (Ay y).card := by
    unfold tH tc
    rw [← Finset.card_biUnion]
    · congr 1
      ext φ
      simp [Ay]
    · intro y _ y' _ hyy
      change Disjoint (Ay y) (Ay y')
      rw [Finset.disjoint_left]
      intro φ g1 g2
      rw [Finset.mem_filter] at g1 g2
      exact hyy ((mem_EmbS.1 g1.1).2.1 (g1.2.trans g2.2.symm))
  have e2 : Z.D.lead (Z.lab u) Z.X * (Z.P * Z.b) ^ (n + 2) = ∑ y, (By y).card := by
    unfold Target.lead
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => (ideal_count u hu y).symm
  have pim : ∀ φ : Fin (n + 3) → U Z.D.I, φ ∈ Z.Em →
      φ ∈ Fintype.piFinset fun _ : Fin (n + 3) => Z.V :=
    fun φ h => Fintype.mem_piFinset.2 (mem_EmbS.1 h).1
  have loop : ∀ w w', F.Adj w w' → w ≠ w' := by
    rintro w w' h rfl
    exact Z.D.ori _ _ (Z.D.hom (Z.lab u).1.1 _ _ h) (Z.D.hom (Z.lab u).1.1 _ _ h)
  have a1 : ∀ y, (Ay y).card ≤ (By y).card + 2 * (n + 3) ^ 2 * c * M ^ (n + 1) := by
    intro y
    let R := (Finset.univ.erase y).biUnion (fun w =>
      (Fintype.piFinset fun _ : Fin (n + 3) => Z.V).filter (fun φ => φ y = u ∧ φ w ∈ Z.Spec))
    have hR : R.card ≤ (n + 3) * (c * M ^ (n + 1)) := by
      refine (Finset.card_biUnion_le_card_mul _ _ (c * M ^ (n + 1)) ?_).trans ?_
      · intro w hw
        exact (two_fix (Z := Z) Z.V Z.Spec u (Finset.ne_of_mem_erase hw)).trans
          (Nat.mul_le_mul_right _ h1)
      · apply Nat.mul_le_mul_right
        exact (Finset.card_le_univ _).trans (by simp)
    have hsub : Ay y ⊆ By y ∪ R := by
      intro φ hφ
      rw [Finset.mem_filter] at hφ
      have h3 := mem_EmbS.1 hφ.1
      rw [Finset.mem_union]
      by_cases hm : ∀ w, w ≠ y → (Z.lab (φ w)).2 = 0
      · left
        rw [Finset.mem_filter]
        refine ⟨pim _ hφ.1, hφ.2, congrArg Z.lab hφ.2, hm, ?_⟩
        intro w w' hw
        refine ⟨(h3.2.2 w w' hw).1, jid_of_jn (h3.2.2 w w' hw).2 ?_⟩
        by_cases hy : w = y
        · right; exact hm w' (fun hh => loop _ _ hw (hy.trans hh.symm))
        · left; exact hm w hy
      · right
        push Not at hm
        obtain ⟨w, hw, hw2⟩ := hm
        rw [Finset.mem_biUnion]
        refine ⟨w, Finset.mem_erase.2 ⟨hw, Finset.mem_univ _⟩, ?_⟩
        rw [Finset.mem_filter]
        exact ⟨pim _ hφ.1, hφ.2, Finset.mem_filter.2 ⟨h3.1 w, hw2⟩⟩
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    apply Nat.add_le_add_left
    refine hR.trans ?_
    have : (n + 3) * (c * M ^ (n + 1)) * 1 ≤ (n + 3) * (c * M ^ (n + 1)) * (2 * (n + 3)) :=
      Nat.mul_le_mul_left _ (by omega)
    calc _ = (n + 3) * (c * M ^ (n + 1)) * 1 := (mul_one _).symm
      _ ≤ _ := this
      _ = _ := by ring
  have a2 : ∀ y, (By y).card ≤ (Ay y).card + 2 * (n + 3) ^ 2 * c * M ^ (n + 1) := by
    intro y
    let R := (Finset.univ.erase y).biUnion (fun w =>
      (Fintype.piFinset fun _ : Fin (n + 3) => Z.V).filter (fun φ => φ y = u ∧ φ w ∈ Z.Miss u))
    let R' := (Finset.univ : Finset (Fin (n + 3) × Fin (n + 3))).biUnion (fun w =>
      if w.1 = w.2 then ∅ else
      (Fintype.piFinset fun _ : Fin (n + 3) => Z.V).filter (fun φ => φ y = u ∧ φ w.1 = φ w.2))
    have hR : R.card ≤ (n + 3) * (c * M ^ (n + 1)) := by
      refine (Finset.card_biUnion_le_card_mul _ _ (c * M ^ (n + 1)) ?_).trans ?_
      · intro w hw
        exact (two_fix (Z := Z) Z.V (Z.Miss u) u (Finset.ne_of_mem_erase hw)).trans
          (Nat.mul_le_mul_right _ h2)
      · apply Nat.mul_le_mul_right
        exact (Finset.card_le_univ _).trans (by simp)
    have hR' : R'.card ≤ (n + 3) * (n + 3) * (c * M ^ (n + 1)) := by
      refine (Finset.card_biUnion_le_card_mul _ _ (c * M ^ (n + 1)) ?_).trans ?_
      · intro w hw
        split_ifs with hh
        · simp
        · exact (coll_fix (Z := Z) Z.V u y hh).trans (Nat.le_mul_of_pos_left _ hc)
      · simp
    have hsub : By y ⊆ Ay y ∪ (R ∪ R') := by
      intro φ hφ
      rw [Finset.mem_filter] at hφ
      obtain ⟨h3, h4, h5, h6, h7⟩ := hφ
      rw [Finset.mem_union, Finset.mem_union]
      by_cases hinj : Function.Injective φ
      · by_cases hm : ∃ w, w ≠ y ∧ φ w ∈ Z.Miss u
        · right; left
          obtain ⟨w, hw, hw2⟩ := hm
          rw [Finset.mem_biUnion]
          exact ⟨w, Finset.mem_erase.2 ⟨hw, Finset.mem_univ _⟩, Finset.mem_filter.2 ⟨h3, h4, hw2⟩⟩
        · left
          push Not at hm
          have hV := Fintype.mem_piFinset.1 h3
          have good : ∀ w, w ≠ y → Z.D.Jid (Z.lab u) (Z.lab (φ w)) → Z.Jn u (φ w) := by
            intro w hw hj
            by_contra hh
            exact hm w hw (Finset.mem_filter.2 ⟨hV w, h6 w hw, hj, hh⟩)
          rw [Finset.mem_filter]
          refine ⟨mem_EmbS.2 ⟨hV, hinj, fun w w' hw => ⟨(h7 w w' hw).1, ?_⟩⟩, h4⟩
          have h8 : Z.D.Jid (Z.lab (φ w)) (Z.lab (φ w')) := (h7 w w' hw).2
          by_cases hy : w = y
          · have hy' : w' ≠ y := fun hh => loop _ _ hw (hy.trans hh.symm)
            rw [hy, h4] at h8 ⊢
            exact good w' hy' h8
          · by_cases hy' : w' = y
            · rw [hy', h4] at h8 ⊢
              exact Z.Jn_symm (good w hy (jid_symm h8))
            · exact jn_of_jid h8 (h6 w hy) (h6 w' hy')
      · right; right
        simp only [Function.Injective, not_forall] at hinj
        obtain ⟨w, w', g1, g2⟩ := hinj
        rw [Finset.mem_biUnion]
        refine ⟨(w, w'), Finset.mem_univ _, ?_⟩
        simp only [g2, ite_false]
        exact Finset.mem_filter.2 ⟨h3, h4, g1⟩
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    apply Nat.add_le_add_left
    refine (Finset.card_union_le _ _).trans ((Nat.add_le_add hR hR').trans ?_)
    have : (n + 3) * (c * M ^ (n + 1)) * 1 ≤ (n + 3) * (c * M ^ (n + 1)) * (n + 3) :=
      Nat.mul_le_mul_left _ (by omega)
    calc _ = (n + 3) * (c * M ^ (n + 1)) * 1 + (n + 3) * (n + 3) * (c * M ^ (n + 1)) := by ring
      _ ≤ _ := Nat.add_le_add_right this _
      _ = _ := by ring
  have fin : ∀ f g : Fin (n + 3) → ℕ, (∀ y, f y ≤ g y + 2 * (n + 3) ^ 2 * c * M ^ (n + 1)) →
      ∑ y, f y ≤ ∑ y, g y + 2 * (n + 3) ^ 3 * c * M ^ (n + 1) := by
    intro f g h
    refine (Finset.sum_le_sum fun y _ => h y).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  rw [e1, e2]
  exact ⟨fin _ _ a1, fin _ _ a2⟩

end Host

end Leading
/-! ### The leading coefficients of different sets are different -/

section Separation

namespace Target

variable {k : ℕ} {F : Digraph (Fin k)} (D : Target F)

theorem no_loop {F : Digraph (Fin k)} (D : Target F) (g : Fin D.h) {w w' : Fin k}
    (h : F.Adj w w') : w ≠ w' := by
  rintro rfl
  exact D.ori _ _ (D.hom g _ _ h) (D.hom g _ _ h)

open Classical in
/-- The indicator of a component. -/
noncomputable def ind (j : ZMod (6 * D.h + 1)) : D.I → ℝ := fun K => if K.2 = j then 1 else 0

theorem lead_ind_pos (T : D.Lb) (j : ZMod (6 * D.h + 1)) (h : D.triv.inJ T j) :
    0 < D.lead T (D.ind j) := by
  classical
  let g := D.triv.tyL T
  let ψ : Fin k → D.Lb := fun w => if w = D.u g then T else ((D.ph g w, j), 0)
  have hψ : D.Adm T (D.u g) ψ := by
    refine ⟨by simp [ψ], fun w hw => by simp [ψ, hw], ?_⟩
    have hty : ∀ w, D.triv.tyL (ψ w) = D.ph g w := by
      intro w
      by_cases hw : w = D.u g
      · simp only [ψ, hw, ite_true]; exact (D.hu g).symm
      · simp only [ψ, hw, ite_false]; rfl
    intro w w' hww
    refine ⟨by rw [hty, hty]; exact D.hom g _ _ hww, ?_⟩
    have hne := D.no_loop g hww
    by_cases hw : w = D.u g
    · have hw' : w' ≠ D.u g := fun hh => hne (hw.trans hh.symm)
      simp only [ψ, hw, ite_true, hw', ite_false]
      exact Or.inr ⟨rfl, h⟩
    · by_cases hw' : w' = D.u g
      · simp only [ψ, hw, ite_true, hw', ite_false]
        exact Or.inl ⟨rfl, h⟩
      · simp only [ψ, hw, hw', ite_false]
        exact Or.inl ⟨rfl, Or.inl rfl⟩
  have hnn : ∀ K, 0 ≤ D.ind j K := by
    intro K; unfold ind; split_ifs <;> norm_num
  unfold lead
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun y =>
    ∑ ψ ∈ Finset.univ.filter (D.Adm T y), ∏ w ∈ Finset.univ.erase y, D.ind j (ψ w).1)
    (fun y _ => Finset.sum_nonneg fun ψ _ => Finset.prod_nonneg fun w _ => hnn _)
    (Finset.mem_univ (D.u g)))
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun ψ : Fin k → D.Lb =>
    ∏ w ∈ Finset.univ.erase (D.u g), D.ind j (ψ w).1)
    (fun ψ _ => Finset.prod_nonneg fun w _ => hnn _)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hψ⟩))
  apply Finset.prod_pos
  intro w hw
  have := Finset.ne_of_mem_erase hw
  simp [ψ, this, ind]

theorem lead_ind_zero (hk : 3 ≤ k) (hc : WeaklyConnected F) (T : D.Lb)
    (j : ZMod (6 * D.h + 1)) (h : ¬ D.triv.inJ T j) : D.lead T (D.ind j) = 0 := by
  classical
  unfold lead
  apply Finset.sum_eq_zero
  intro y _
  apply Finset.sum_eq_zero
  intro ψ hψ
  obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.1 hψ).2
  obtain ⟨w, hw⟩ := exists_nbr hk hc y
  have hwy : w ≠ y := by
    rcases hw with hw | hw
    · exact (D.no_loop ⟨0, D.pos⟩ hw).symm
    · exact D.no_loop ⟨0, D.pos⟩ hw
  have hj : D.Jid (ψ y) (ψ w) := by
    rcases hw with hw | hw
    · exact (h3 _ _ hw).2
    · exact Or.symm (h3 _ _ hw).2
  have h4 : D.triv.inJ T (ψ w).1.2 := by
    rw [h1] at hj
    rcases hj with ⟨h5, h6 | h6⟩ | ⟨_, h6⟩
    · exact Or.inl h6.symm
    · exact absurd (h2 w hwy) h6.1
    · exact h6
  apply Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hwy, Finset.mem_univ w⟩)
  have : (ψ w).1.2 ≠ j := fun hh => h (hh ▸ h4)
  simp [ind, this]

/-- The component sets determine all sets except for the types of main classes. -/
theorem inJ_inj {T T' : D.Lb} (h : ∀ j, D.triv.inJ T j ↔ D.triv.inJ T' j) :
    T = T' ∨ (T.2 = 0 ∧ T'.2 = 0 ∧ T.1.2 = T'.1.2) := by
  have cast0 : ∀ r : ℕ, 0 < r → r < 6 * D.h + 1 → ((r : ℕ) : ZMod (6 * D.h + 1)) ≠ 0 := by
    intro r h1 h2 h3
    rw [ZMod.natCast_eq_zero_iff] at h3
    exact absurd (Nat.le_of_dvd h1 h3) (by omega)
  obtain ⟨⟨g, i⟩, c⟩ := T
  obtain ⟨⟨g', i'⟩, c'⟩ := T'
  have hg := g.2
  have hg' := g'.2
  have hc := c.2
  have hc' := c'.2
  change ∀ j, (j = i ∨ (c ≠ 0 ∧ j = i + ((3 * g.1 + c.1 : ℕ) : ZMod (6 * D.h + 1)))) ↔
    (j = i' ∨ (c' ≠ 0 ∧ j = i' + ((3 * g'.1 + c'.1 : ℕ) : ZMod (6 * D.h + 1)))) at h
  change D.h > g.1 at hg
  change D.h > g'.1 at hg'
  have pos : ∀ c : Fin 4, c ≠ 0 → 0 < c.1 := fun c h => Nat.pos_of_ne_zero fun hh => h (Fin.ext hh)
  have a1 := (h i).1 (Or.inl rfl)
  have a2 := (h i').2 (Or.inl rfl)
  by_cases c0 : c = 0 <;> by_cases c0' : c' = 0
  · subst c0; subst c0'
    right
    rcases a1 with a1 | a1
    · exact ⟨rfl, rfl, a1⟩
    · exact absurd rfl a1.1
  · exfalso
    have b := (h _).2 (Or.inr ⟨c0', rfl⟩)
    have b1 := b.resolve_right (fun hh => hh.1 c0)
    have b2 := a2.resolve_right (fun hh => hh.1 c0)
    rw [b2] at b1
    exact cast0 _ (by have := pos _ c0'; omega) (by omega) (add_eq_left.1 b1)
  · exfalso
    have b := (h _).1 (Or.inr ⟨c0, rfl⟩)
    have b1 := b.resolve_right (fun hh => hh.1 c0')
    have b2 := a1.resolve_right (fun hh => hh.1 c0')
    rw [b2] at b1
    exact cast0 _ (by have := pos _ c0; omega) (by omega) (add_eq_left.1 b1)
  · left
    have p1 := pos _ c0
    have p2 := pos _ c0'
    have b := (h _).1 (Or.inr ⟨c0, rfl⟩)
    rcases a1 with a1 | ⟨_, a1⟩
    · subst a1
      rcases b with b | ⟨_, b⟩
      · exact absurd (add_eq_left.1 b) (cast0 _ (by omega) (by omega))
      · have b := add_left_cancel b
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at b
        have e1 : g = g' := Fin.ext (by omega)
        have e2 : c = c' := Fin.ext (by omega)
        rw [e1, e2]
    · exfalso
      rcases b with b | ⟨_, b⟩
      · rw [a1, add_assoc, ← Nat.cast_add] at b
        exact cast0 _ (by omega) (by omega) (add_eq_left.1 b)
      · rw [← a1] at b
        exact cast0 _ (by omega) (by omega) (add_eq_left.1 b)

open Classical in
/-- The partial derivative of the hom polynomial of the target. -/
noncomputable def dP (g : Fin D.h) (η : Fin D.h → ℝ) : ℝ :=
  ∑ y : Fin k, ∑ φ ∈ Finset.univ.filter (fun φ : Fin k → Fin D.h => IsHom F D.H φ ∧ φ y = g),
    ∏ w ∈ Finset.univ.erase y, η (φ w)

open Classical in
theorem lead_main (g : Fin D.h) (i : ZMod (6 * D.h + 1)) (η : Fin D.h → ℝ) :
    D.lead ((g, i), 0) (fun K => if K.2 = i then η K.1 else 0) = D.dP g η := by
  unfold lead dP
  apply Finset.sum_congr rfl
  intro y _
  have h1 : ∑ ψ ∈ Finset.univ.filter (D.Adm ((g, i), 0) y),
      ∏ w ∈ Finset.univ.erase y, (fun K : D.I => if K.2 = i then η K.1 else 0) (ψ w).1 =
      ∑ ψ ∈ (Finset.univ.filter (D.Adm ((g, i), 0) y)).filter (fun ψ => ∀ w, (ψ w).1.2 = i),
      ∏ w ∈ Finset.univ.erase y, (fun K : D.I => if K.2 = i then η K.1 else 0) (ψ w).1 := by
    symm
    apply Finset.sum_filter_of_ne
    intro ψ hψ hne w
    have h2 := (Finset.mem_filter.1 hψ).2
    by_cases hw : w = y
    · rw [hw, h2.1]
    · by_contra hh
      apply hne
      apply Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hw, Finset.mem_univ w⟩)
      simp [hh]
  rw [h1]
  refine Finset.sum_nbij' (fun ψ w => (ψ w).1.1) (fun φ w => ((φ w, i), 0)) ?_ ?_ ?_ ?_ ?_
  · intro ψ hψ
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hψ
    obtain ⟨h4, h5, h6⟩ := (Finset.mem_filter.1 h2).2
    have h7 : ∀ w, (ψ w).2 = 0 := by
      intro w
      by_cases hw : w = y
      · rw [hw, h4]
      · exact h5 w hw
    have h8 : ∀ w, D.triv.tyL (ψ w) = (ψ w).1.1 := by
      intro w; unfold Host.tyL; rw [h7 w]; rfl
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, by simp [h4]⟩
    intro w w' hw
    have := (h6 w w' hw).1
    rwa [h8, h8] at this
  · intro φ hφ
    obtain ⟨_, h2, h3⟩ := Finset.mem_filter.1 hφ
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
    · simp [h3]
    · intro w _; rfl
    · intro w w' hw
      exact ⟨h2 w w' hw, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    · intro w; rfl
  · intro ψ hψ
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hψ
    obtain ⟨h4, h5, h6⟩ := (Finset.mem_filter.1 h2).2
    funext w
    have h7 : (ψ w).2 = 0 := by
      by_cases hw : w = y
      · rw [hw, h4]
      · exact h5 w hw
    exact Prod.ext (Prod.ext rfl (h3 w).symm) h7.symm
  · intro φ _; rfl
  · intro ψ hψ
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hψ
    apply Finset.prod_congr rfl
    intro w _
    simp [h3 w]

theorem dP_ne {g g' : Fin D.h} (hg : g ≠ g') : ∃ η, D.dP g η ≠ D.dP g' η := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨O, o1, o2, ⟨φ0, hφ0, h0⟩, hno⟩ := D.sep g g' hg
  let η : ℝ → Fin D.h → ℝ := fun t j =>
    if j = g then t else if j = g' then 1 - t else if O j then 1 else 0
  let η' : Fin D.h → ℝ := fun j => if j = g then 1 else if j = g' then -1 else 0
  have hη : ∀ t j, HasDerivAt (fun t => η t j) (η' j) t := by
    intro t j
    by_cases h1 : j = g
    · simp only [η, η', h1, ite_true]; exact hasDerivAt_id t
    · by_cases h2 : j = g'
      · simp only [η, η', h2, hg.symm, ite_true, ite_false]
        simpa using (hasDerivAt_id t).const_sub 1
      · simp only [η, η', h1, h2, ite_false]; exact hasDerivAt_const _ _
  let p : ℝ → ℝ := fun t =>
    ∑ φ ∈ Finset.univ.filter (fun φ : Fin k → Fin D.h => IsHom F D.H φ), ∏ w, η t (φ w)
  have hp : ∀ t, HasDerivAt p 0 t := by
    intro t
    have h1 : HasDerivAt p (∑ φ ∈ Finset.univ.filter
        (fun φ : Fin k → Fin D.h => IsHom F D.H φ),
          ∑ y, (∏ w ∈ Finset.univ.erase y, η t (φ w)) • η' (φ y)) t := by
      apply HasDerivAt.fun_sum
      intro φ _
      exact HasDerivAt.fun_finsetProd (fun w _ => hη t (φ w))
    have h2 : (∑ φ ∈ Finset.univ.filter
        (fun φ : Fin k → Fin D.h => IsHom F D.H φ),
          ∑ y, (∏ w ∈ Finset.univ.erase y, η t (φ w)) • η' (φ y)) =
          D.dP g (η t) - D.dP g' (η t) := by
      unfold dP
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.filter_filter, ← Finset.filter_filter, Finset.sum_filter (fun φ : Fin k → Fin D.h => φ y = g),
        Finset.sum_filter (fun φ : Fin k → Fin D.h => φ y = g'), ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro φ _
      by_cases h1 : φ y = g
      · simp [η', h1, hg]
      · by_cases h2 : φ y = g'
        · simp [η', h2, hg.symm]
        · simp [η', h1, h2]
    rw [h2, hcon, sub_self] at h1
    exact h1
  have hconst := is_const_of_deriv_eq_zero (fun t => (hp t).differentiableAt)
    (fun t => (hp t).deriv) 0 (1 / 2)
  have z0 : p 0 = 0 := by
    apply Finset.sum_eq_zero
    intro φ hφ
    have hφ := (Finset.mem_filter.1 hφ).2
    have : ∃ w, ¬ (φ w = g' ∨ O (φ w)) := by
      by_contra hh
      push Not at hh
      exact hno ⟨φ, hφ, fun w => by have := hh w; tauto⟩
    obtain ⟨w, hw⟩ := this
    push Not at hw
    apply Finset.prod_eq_zero (Finset.mem_univ w)
    simp [η, hw.1, hw.2]
  have z1 : 0 < p (1 / 2) := by
    have nn : ∀ j, 0 ≤ η (1 / 2) j := by
      intro j; simp only [η]; split_ifs <;> norm_num
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (f := fun φ : Fin k → Fin D.h => ∏ w, η (1 / 2) (φ w))
      (fun φ _ => Finset.prod_nonneg fun w _ => nn _)
      (Finset.mem_filter.2 ⟨Finset.mem_univ φ0, hφ0⟩))
    apply Finset.prod_pos
    intro w _
    simp only [η]
    rcases h0 w with h | h | h
    · rw [h]; norm_num
    · rw [h]; simp only [hg.symm, ite_false, ite_true]; norm_num
    · split_ifs <;> norm_num
  rw [← hconst, z0] at z1
  exact lt_irrefl _ z1

theorem lead_pair (hk : 3 ≤ k) (hc : WeaklyConnected F) {T T' : D.Lb} (h : T ≠ T') :
    ∃ ξ : D.I → ℝ, D.lead T ξ ≠ D.lead T' ξ := by
  classical
  by_cases hJ : ∀ j, D.triv.inJ T j ↔ D.triv.inJ T' j
  · rcases D.inJ_inj hJ with h1 | ⟨h1, h2, h3⟩
    · exact absurd h1 h
    · obtain ⟨⟨g, i⟩, c⟩ := T
      obtain ⟨⟨g', i'⟩, c'⟩ := T'
      simp only at h1 h2 h3
      subst h1; subst h2; subst h3
      have hg : g ≠ g' := fun hh => h (by rw [hh])
      obtain ⟨η, hη⟩ := D.dP_ne hg
      exact ⟨fun K => if K.2 = i then η K.1 else 0, by rw [lead_main, lead_main]; exact hη⟩
  · push Not at hJ
    obtain ⟨j, hj⟩ := hJ
    refine ⟨D.ind j, ?_⟩
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [D.lead_ind_zero hk hc T' j h2]; exact (D.lead_ind_pos T j h1).ne'
    · rw [D.lead_ind_zero hk hc T j h1]; exact (D.lead_ind_pos T' j h2).ne

theorem lead_map {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (T : D.Lb)
    (ξ : D.I → R) : f (D.lead T ξ) = D.lead T (fun K => f (ξ K)) := by
  unfold lead
  simp only [map_sum, map_prod]

/-- Class sizes for which all leading coefficients are different. -/
theorem exists_sizes (hk : 3 ≤ k) (hc : WeaklyConnected F) :
    ∃ X : D.I → ℕ, (∀ K, 1 ≤ X K) ∧ ∀ T T' : D.Lb, T ≠ T' → D.lead T X ≠ D.lead T' X := by
  classical
  let L : D.Lb → MvPolynomial D.I ℝ := fun T => D.lead T MvPolynomial.X
  have hL : ∀ T ξ, MvPolynomial.eval ξ (L T) = D.lead T ξ := by
    intro T ξ
    rw [D.lead_map (MvPolynomial.eval ξ) T MvPolynomial.X]
    simp
  let Q : MvPolynomial D.I ℝ :=
    ∏ x ∈ (Finset.univ : Finset (D.Lb × D.Lb)).filter (fun x => x.1 ≠ x.2), (L x.1 - L x.2)
  have hQ : Q ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro x hx h
    obtain ⟨ξ, hξ⟩ := D.lead_pair hk hc (Finset.mem_filter.1 hx).2
    apply hξ
    rw [← hL, ← hL, sub_eq_zero.1 h]
  let s : Set ℝ := Set.range (fun m : ℕ => ((m + 1 : ℕ) : ℝ))
  have hs : s.Infinite := Set.infinite_range_of_injective (fun a b h => by
    have h1 : ((a + 1 : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) := h
    have h2 : a + 1 = b + 1 := Nat.cast_injective h1
    exact Nat.succ_injective h2)
  have : ∃ x ∈ Set.pi Set.univ (fun _ : D.I => s), MvPolynomial.eval x Q ≠ 0 := by
    by_contra hh
    push Not at hh
    exact hQ (MvPolynomial.funext_set (fun _ => s) (fun _ => hs) (fun x hx => by
      rw [hh x hx, map_zero]))
  obtain ⟨x, hx, hxQ⟩ := this
  choose X hX using fun K => hx K (Set.mem_univ _)
  refine ⟨fun K => X K + 1, fun K => Nat.le_add_left 1 (X K), ?_⟩
  intro T T' hT heq
  apply hxQ
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ (T, T'), hT⟩)
  rw [map_sub, hL, hL]
  have hx' : x = fun K => (Nat.castRingHom ℝ) (X K + 1) := by
    funext K; exact (hX K).symm
  rw [hx', ← D.lead_map (Nat.castRingHom ℝ) T, ← D.lead_map (Nat.castRingHom ℝ) T', heq, sub_self]

end Target

end Separation
/-! ### Choice of the parameters and conclusion -/

section Final

namespace Host

variable {n : ℕ} {F : Digraph (Fin (n + 3))} {Z : Host F}

/-- All vertices of the host have different embedding counts, if the parameters satisfy the
listed inequalities. -/
theorem tH_inj (hX : ∀ K, 1 ≤ Z.X K) {L c : ℕ} (hL0 : 0 < L)
    (hL : (n + 3) * L ≤ (Z.P - 2) * (Z.b - 2)) (hLM : L ≤ Z.V.card)
    (hQ : Z.P * Z.P * Z.Q ≤ Z.b)
    (hS : Z.P * Z.P * ((n + 3) ^ 2 * Z.V.card ^ (n + 1)) < Z.Q * L ^ (n + 1))
    (h4 : (n + 3) ^ 4 * Z.V.card ^ n < L ^ (n + 1))
    (h3 : ∀ K, (3 * (Z.X K * Z.b) + Z.P * Z.P * (Z.P * Z.P * Z.Q)) *
      ((n + 3) ^ 3 * Z.V.card ^ n) < L ^ (n + 1))
    (hc : 1 ≤ c) (hc1 : Z.Spec.card ≤ c) (hc2 : ∀ u, (Z.Miss u).card ≤ c)
    (hE : 2 * (2 * (n + 3) ^ 3 * c * Z.V.card ^ (n + 1)) < (Z.P * Z.b) ^ (n + 2))
    (hlead : ∀ T T' : Z.D.Lb, T ≠ T' → Z.D.lead T Z.X ≠ Z.D.lead T' Z.X)
    {u u' : U Z.D.I} (hu : u ∈ Z.V) (hu' : u' ∈ Z.V) (h : Z.tH u = Z.tH u') : u = u' := by
  by_cases hlab : Z.lab u = Z.lab u'
  · have i := Z.mem_V.1 hu
    have i' := Z.mem_V.1 hu'
    cases u with
    | x K p v =>
      cases u' with
      | x K' p' v' =>
        obtain rfl : K = K' := congrArg Prod.fst hlab
        rcases lt_trichotomy p p' with hp | rfl | hp
        · exact absurd h (ordL hX hL K (h3 K) i.2 p' hp i'.1 v' i'.2).ne'
        · rcases lt_trichotomy v v' with hv | rfl | hv
          · exact absurd h (ordX hX hL hLM h4 K i.1 hv i'.2).ne'
          · rfl
          · exact absurd h (ordX hX hL hLM h4 K i.1 hv i.2).ne
        · exact absurd h (ordL hX hL K (h3 K) i'.2 p hp i.1 v i.2).ne
      | s => simp [lab] at hlab
      | a => simp [lab] at hlab
      | e => simp [lab] at hlab
    | s K p t =>
      cases u' with
      | s K' p' t' =>
        obtain rfl : K = K' := congrArg Prod.fst hlab
        rcases lt_trichotomy (Z.P * p + t) (Z.P * p' + t') with hp | hp | hp
        · exact absurd h (ordS hX hL hQ hS K i'.1 i'.2 i.1 i.2 hp).ne
        · have q1 := i.1
          have q2 := i.2
          have q3 := i'.1
          have q4 := i'.2
          have : p = p' := by
            rcases lt_trichotomy p p' with hh | hh | hh
            · have : Z.P * (p + 1) ≤ Z.P * p' := Nat.mul_le_mul_left _ hh
              rw [Nat.mul_add] at this; omega
            · exact hh
            · have : Z.P * (p' + 1) ≤ Z.P * p := Nat.mul_le_mul_left _ hh
              rw [Nat.mul_add] at this; omega
          subst this
          have : t = t' := by omega
          rw [this]
        · exact absurd h (ordS hX hL hQ hS K i.1 i.2 i'.1 i'.2 hp).ne'
      | x => simp [lab] at hlab
      | a => simp [lab] at hlab
      | e => simp [lab] at hlab
    | a K v =>
      cases u' with
      | a K' v' =>
        obtain rfl : K = K' := congrArg Prod.fst hlab
        rcases lt_trichotomy v v' with hv | rfl | hv
        · exact absurd h (ordA hX hL0 hL K hv i').ne
        · rfl
        · exact absurd h (ordA hX hL0 hL K hv i).ne'
      | s => simp [lab] at hlab
      | x => simp [lab] at hlab
      | e => simp [lab] at hlab
    | e K v =>
      cases u' with
      | e K' v' =>
        obtain rfl : K = K' := congrArg Prod.fst hlab
        rcases lt_trichotomy v v' with hv | rfl | hv
        · exact absurd h (ordE hX hL0 hL K hv i').ne'
        · rfl
        · exact absurd h (ordE hX hL0 hL K hv i).ne
      | s => simp [lab] at hlab
      | x => simp [lab] at hlab
      | a => simp [lab] at hlab
  · exfalso
    have key : ∀ u u' : U Z.D.I, u ∈ Z.V → u' ∈ Z.V → Z.tH u = Z.tH u' →
        ¬ Z.D.lead (Z.lab u) Z.X < Z.D.lead (Z.lab u') Z.X := by
      intro u u' hu hu' h hlt
      have e1 := (lead_estimate u hu c hc hc1 (hc2 u)).1
      have e2 := (lead_estimate u' hu' c hc hc1 (hc2 u')).2
      have e3 : (Z.D.lead (Z.lab u) Z.X + 1) * (Z.P * Z.b) ^ (n + 2) ≤
          Z.D.lead (Z.lab u') Z.X * (Z.P * Z.b) ^ (n + 2) := Nat.mul_le_mul_right _ hlt
      rw [add_mul, one_mul] at e3
      rw [h] at e1
      omega
    rcases lt_or_gt_of_ne (hlead _ _ hlab) with h5 | h5
    · exact key u u' hu hu' h h5
    · exact key u' u hu' hu h.symm h5

end Host

theorem exists_params {n : ℕ} {F : Digraph (Fin (n + 3))} (hF : IsOriented F)
    (hc : WeaklyConnected F) (m : ℕ) : ∃ Z : Host F, m ≤ Z.V.card ∧
      ∀ u ∈ Z.V, ∀ u' ∈ Z.V, Z.tH u = Z.tH u' → u = u' := by
  obtain ⟨D⟩ := exists_target F hF (by omega) hc
  obtain ⟨X, hX, hlead⟩ := D.exists_sizes (by omega) hc
  obtain ⟨C, hCdef⟩ : ∃ C, C = ∑ K, (3 * X K + 1) := ⟨_, rfl⟩
  have hCK : ∀ K, 3 * X K + 1 ≤ C := fun K => by
    rw [hCdef]
    exact Finset.single_le_sum (f := fun K => 3 * X K + 1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ K)
  let K0 : D.I := (⟨0, D.pos⟩, 0)
  have hC1 : 1 ≤ C := le_trans (by omega) (hCK K0)
  obtain ⟨k, hk⟩ : ∃ k, k = n + 3 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 4 * k * C := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by omega
  have hB1 : 1 ≤ B := by rw [hB]; exact Nat.mul_pos (by omega) hC1
  have hCB : C ≤ B := by rw [hB]; exact Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * k ^ 4 * B ^ (n + 2) + m + 1 := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by omega
  have hR0 : 4 * k ^ 4 * B ^ (n + 2) < R := by omega
  obtain ⟨P, hP⟩ : ∃ P, P = 4 * k * R := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = P ^ 7 := ⟨_, rfl⟩
  have hRP : R ≤ P := by rw [hP]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hP4 : 4 ≤ P := by
    rw [hP, mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hk1 hR1)
  have hP1 : 1 ≤ P := by omega
  have hPb : P ≤ b := by rw [hb]; exact Nat.le_self_pow (by norm_num) P
  have hPPb : P * P ≤ b := by
    rw [hb, ← pow_two]; exact Nat.pow_le_pow_right hP1 (by norm_num)
  have hb1 : 1 ≤ b := by omega
  let Z : Host F := ⟨D, X, P, P ^ 3, b⟩
  obtain ⟨L, hLdef⟩ : ∃ L, L = R * b := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hLdef]; exact Nat.mul_pos hR1 hb1
  have hRL : R ≤ L := by rw [hLdef]; exact Nat.le_mul_of_pos_right _ hb1
  have hN : P * b = 4 * k * L := by rw [hP, hLdef]; ring
  obtain ⟨M, hM⟩ : ∃ M, M = Z.V.card := ⟨_, rfl⟩
  have hMN : M ≤ C * (P * b) := by
    rw [hM, hCdef, Finset.sum_mul]
    refine Host.card_V.trans (Finset.sum_le_sum fun K _ => ?_)
    change X K * (P * b) + (P * P + 2 * (X K * b)) ≤ (3 * X K + 1) * (P * b)
    have e1 : X K * b ≤ X K * (P * b) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hP1)
    have e2 : P * P ≤ P * b := Nat.mul_le_mul_left _ hPb
    have e3 : (3 * X K + 1) * (P * b) = 3 * (X K * (P * b)) + P * b := by ring
    omega
  have hML : M ≤ B * L := by
    calc M ≤ C * (P * b) := hMN
      _ = B * L := by rw [hN, hB]; ring
  have hNM : P * b ≤ M := by
    have h1 : (Z.mainS K0).card ≤ M := by
      classical
      rw [hM]
      apply Finset.card_le_card
      intro z hz
      exact Finset.mem_biUnion.2 ⟨K0, Finset.mem_univ _, Finset.mem_union_left _ hz⟩
    rw [Host.card_main] at h1
    exact le_trans (Nat.le_mul_of_pos_left _ (hX K0)) h1
  have hLM : L ≤ M := le_trans (by rw [hN]; exact Nat.le_mul_of_pos_left _ (by omega)) hNM
  have hpow : ∀ j, M ^ j ≤ B ^ j * L ^ j := fun j => by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hML j
  have kpow : ∀ i j, i ≤ j → k ^ i ≤ k ^ j := fun i j h => Nat.pow_le_pow_right hk1 h
  have Bpow : ∀ i j, i ≤ j → B ^ i ≤ B ^ j := fun i j h => Nat.pow_le_pow_right hB1 h
  have big : ∀ x, x ≤ 4 * (k ^ 4 * B ^ (n + 2)) → x < R := fun x hx => by
    refine lt_of_le_of_lt hx ?_
    rw [← mul_assoc]; exact hR0
  refine ⟨Z, ?_, ?_⟩
  · rw [← hM]
    exact le_trans (by omega) (hRL.trans hLM)
  · intro u hu u' hu' h
    refine Host.tH_inj (Z := Z) (L := L) (c := C * b) hX hL0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hlead
      hu hu' h
    · change (n + 3) * L ≤ (P - 2) * (b - 2)
      rw [← hk]
      have e1 : 2 * (P - 2) ≥ P := by omega
      have e2 : 2 * (b - 2) ≥ b := by omega
      have e3 := Nat.mul_le_mul e1 e2
      have e4 : 2 * (P - 2) * (2 * (b - 2)) = 4 * ((P - 2) * (b - 2)) := by ring
      have e5 : 4 * k * L = 4 * (k * L) := by ring
      omega
    · rw [← hM]; exact hLM
    · change P * P * P ^ 3 ≤ b
      calc P * P * P ^ 3 = P ^ 5 := by ring
        _ ≤ P ^ 7 := Nat.pow_le_pow_right hP1 (by norm_num)
        _ = b := hb.symm
    · change P * P * ((n + 3) ^ 2 * Z.V.card ^ (n + 1)) < P ^ 3 * L ^ (n + 1)
      rw [← hM, ← hk]
      have e1 : k ^ 2 * B ^ (n + 1) < P := lt_of_lt_of_le (big _ (by
        have := Nat.mul_le_mul (kpow 2 4 (by norm_num)) (Bpow (n + 1) (n + 2) (by omega))
        omega)) hRP
      calc P * P * (k ^ 2 * M ^ (n + 1)) ≤ P * P * (k ^ 2 * (B ^ (n + 1) * L ^ (n + 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hpow _))
        _ = P * P * L ^ (n + 1) * (k ^ 2 * B ^ (n + 1)) := by ring
        _ < P * P * L ^ (n + 1) * P := Nat.mul_lt_mul_of_pos_left e1
            (Nat.mul_pos (Nat.mul_pos hP1 hP1) (pow_pos hL0 _))
        _ = P ^ 3 * L ^ (n + 1) := by ring
    · rw [← hM, ← hk]
      have e1 : k ^ 4 * B ^ n < L := lt_of_lt_of_le (big _ (by
        have := Nat.mul_le_mul (le_refl (k ^ 4)) (Bpow n (n + 2) (by omega))
        omega)) hRL
      calc k ^ 4 * M ^ n ≤ k ^ 4 * (B ^ n * L ^ n) := Nat.mul_le_mul_left _ (hpow _)
        _ = L ^ n * (k ^ 4 * B ^ n) := by ring
        _ < L ^ n * L := Nat.mul_lt_mul_of_pos_left e1 (pow_pos hL0 _)
        _ = L ^ (n + 1) := by ring
    · intro K
      change (3 * (X K * b) + P * P * (P * P * P ^ 3)) * ((n + 3) ^ 3 * Z.V.card ^ n) < L ^ (n + 1)
      rw [← hM, ← hk]
      have e0 : P * P * (P * P * P ^ 3) = b := by rw [hb]; ring
      have e1 : C * (k ^ 3 * B ^ n) < R := big _ (by
        have h1 := Nat.mul_le_mul (kpow 3 4 (by norm_num)) (Bpow (n + 1) (n + 2) (by omega))
        have h2 : C * (k ^ 3 * B ^ n) ≤ B * (k ^ 3 * B ^ n) := Nat.mul_le_mul_right _ hCB
        have h3 : B * (k ^ 3 * B ^ n) = k ^ 3 * B ^ (n + 1) := by ring
        omega)
      calc (3 * (X K * b) + P * P * (P * P * P ^ 3)) * (k ^ 3 * M ^ n)
          = (3 * X K + 1) * b * (k ^ 3 * M ^ n) := by rw [e0]; ring
        _ ≤ C * b * (k ^ 3 * (B ^ n * L ^ n)) := Nat.mul_le_mul
            (Nat.mul_le_mul_right _ (hCK K)) (Nat.mul_le_mul_left _ (hpow _))
        _ = b * L ^ n * (C * (k ^ 3 * B ^ n)) := by ring
        _ < b * L ^ n * R := Nat.mul_lt_mul_of_pos_left e1 (Nat.mul_pos hb1 (pow_pos hL0 _))
        _ = L ^ (n + 1) := by rw [pow_succ]; nth_rewrite 3 [hLdef]; ring
    · exact Nat.mul_pos hC1 hb1
    · refine Host.card_Spec.trans ?_
      rw [hCdef, Finset.sum_mul]
      refine Finset.sum_le_sum fun K _ => ?_
      change P * P + 2 * (X K * b) ≤ (3 * X K + 1) * b
      have e3 : (3 * X K + 1) * b = 3 * (X K * b) + b := by ring
      omega
    · intro u
      refine (Host.card_Miss u).trans ?_
      change X (Z.lab u).1 * b + P ≤ C * b
      refine le_trans ?_ (Nat.mul_le_mul_right _ (hCK (Z.lab u).1))
      have e3 : (3 * X (Z.lab u).1 + 1) * b = 3 * (X (Z.lab u).1 * b) + b := by ring
      omega
    · change 2 * (2 * (n + 3) ^ 3 * (C * b) * Z.V.card ^ (n + 1)) < (P * b) ^ (n + 2)
      rw [← hM, ← hk]
      have e1 : 4 * (k ^ 3 * C ^ (n + 2)) < P := lt_of_lt_of_le (big _ (by
        have := Nat.mul_le_mul (kpow 3 4 (by norm_num)) (Nat.pow_le_pow_left hCB (n + 2))
        omega)) hRP
      calc 2 * (2 * k ^ 3 * (C * b) * M ^ (n + 1))
          ≤ 2 * (2 * k ^ 3 * (C * b) * (C * (P * b)) ^ (n + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hMN _))
        _ = b * (P * b) ^ (n + 1) * (4 * (k ^ 3 * C ^ (n + 2))) := by
            rw [mul_pow C (P * b)]; ring
        _ < b * (P * b) ^ (n + 1) * P := Nat.mul_lt_mul_of_pos_left e1
            (Nat.mul_pos hb1 (pow_pos (Nat.mul_pos hP1 hb1) _))
        _ = (P * b) ^ (n + 2) := by ring

/-- Embedding counts do not depend on the names of the vertices. -/
theorem embDegree_transfer {k n : ℕ} {U : Type} (F : Digraph (Fin k)) (A : U → U → Prop)
    (V : Finset U) (f : Fin n → U) (hf : Function.Injective f) (hV : ∀ u, u ∈ V ↔ ∃ i, f i = u)
    (i : Fin n) : embDegree F (⟨fun a c => A (f a) (f c)⟩ : Digraph (Fin n)) i
      = tc F A V (f i) := by
  classical
  let G : Digraph (Fin n) := ⟨fun a c => A (f a) (f c)⟩
  let W := (EmbS F A V).filter (fun φ => ∃ w, φ w = f i)
  have hmem : ∀ φ : {φ : Emb F G // i ∈ Set.range φ.1}, (fun w => f (φ.1.1 w)) ∈ W := by
    rintro ⟨⟨φ, h1, h2⟩, ⟨w, hw⟩⟩
    refine Finset.mem_filter.2 ⟨mem_EmbS.2 ⟨fun w => (hV _).2 ⟨_, rfl⟩, hf.comp h1, h2⟩, w, ?_⟩
    exact congrArg f hw
  have hbij : Function.Bijective
      (fun φ : {φ : Emb F G // i ∈ Set.range φ.1} => (⟨_, hmem φ⟩ : {x // x ∈ W})) := by
    constructor
    · intro φ ψ h
      apply Subtype.ext; apply Subtype.ext
      funext w
      exact hf (congrFun (congrArg Subtype.val h) w)
    · rintro ⟨ψ, hψ⟩
      obtain ⟨h1, w0, h2⟩ := Finset.mem_filter.1 hψ
      obtain ⟨h3, h4, h5⟩ := mem_EmbS.1 h1
      choose φ hφ using fun w => (hV _).1 (h3 w)
      refine ⟨⟨⟨φ, ?_, ?_⟩, ⟨w0, hf (by rw [hφ, h2])⟩⟩, ?_⟩
      · intro a c hac
        apply h4; rw [← hφ, ← hφ, hac]
      · intro a c hac
        change A (f (φ a)) (f (φ c))
        rw [hφ, hφ]; exact h5 a c hac
      · apply Subtype.ext; funext w; exact hφ w
  change Nat.card {φ : Emb F G // i ∈ Set.range φ.1} = W.card
  rw [Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The host graph on a set `Fin n`. -/
theorem exists_host (k : ℕ) (F : Digraph (Fin k)) (hk : 3 ≤ k) (hF : IsOriented F)
    (hc : WeaklyConnected F) (m : ℕ) :
    ∃ n ≥ m, ∃ G : Digraph (Fin n), IsOriented G ∧ Function.Injective (embDegree F G) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  obtain ⟨Z, hm, hinj⟩ := exists_params hF hc m
  let f : Fin Z.V.card → U Z.D.I := fun i => (Z.V.equivFin.symm i).1
  have hf : Function.Injective f := fun a c h => Z.V.equivFin.symm.injective (Subtype.ext h)
  have hV : ∀ u, u ∈ Z.V ↔ ∃ i, f i = u := by
    intro u
    constructor
    · intro hu; exact ⟨Z.V.equivFin ⟨u, hu⟩, by simp [f]⟩
    · rintro ⟨i, rfl⟩; exact (Z.V.equivFin.symm i).2
  refine ⟨Z.V.card, hm, ⟨fun a c => Z.A (f a) (f c)⟩, fun a c h => Z.A_oriented _ _ h, ?_⟩
  intro a c h
  rw [embDegree_transfer F Z.A Z.V f hf hV, embDegree_transfer F Z.A Z.V f hf hV] at h
  exact hf (hinj _ ((hV _).2 ⟨a, rfl⟩) _ ((hV _).2 ⟨c, rfl⟩) h)

end Final

theorem solution : Statement := by
  intro k F hk hF hc m
  obtain ⟨n, hn, G, hG, hi⟩ := exists_host k F hk hF hc m
  exact ⟨n, hn, G, hG, fIrregular_of_embDegree F G hi⟩

end Swarm
