import Mathlib

namespace Swarm

open Set

/-- The edge set of the copy of the complete graph with vertex set `S`: all unordered pairs of
distinct vertices of `S`. -/
def cliqueEdges {V : Type*} (S : Finset V) : Set (Sym2 V) :=
  {e | ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ S}

/-- An abstract `d`-rigidity matroid on the complete graph with (finite) vertex set `V`, where
`n = |V| ≥ d ≥ 1`: a matroid whose ground set is the edge set of the complete graph, whose rank is
`d * n - (d + 1).choose 2`, and in which (the edge set of) every copy of `K_{d+2}` is a circuit.
(Since `n ≥ d`, the subtraction of natural numbers is an honest one.) -/
structure IsAbstractRigidityMatroid {V : Type*} [Fintype V] (d : ℕ) (M : Matroid (Sym2 V)) :
    Prop where
  pos : 1 ≤ d
  le_card : d ≤ Fintype.card V
  ground_eq : M.E = (⊤ : SimpleGraph V).edgeSet
  eRank_eq : M.eRank = ((d * Fintype.card V - (d + 1).choose 2 : ℕ) : ℕ∞)
  isCircuit_clique : ∀ S : Finset V, S.card = d + 2 → M.IsCircuit (cliqueEdges S)

/-- A matroid on the edges of the complete graph on `V` is symmetric if, for isomorphic graphs
`G` and `G'` on the vertex set `V`, the edge set of `G` is independent if and only if the edge set
of `G'` is. -/
def IsSymmetricMatroid {V : Type*} (M : Matroid (Sym2 V)) : Prop :=
  ∀ G G' : SimpleGraph V, Nonempty (G ≃g G') → (M.Indep G.edgeSet ↔ M.Indep G'.edgeSet)

/-- Isomorphism of matroids: a bijection between the ground sets which preserves independence in
both directions. -/
def MatroidIsomorphic {α β : Type*} (M : Matroid α) (N : Matroid β) : Prop :=
  ∃ φ : M.E ≃ N.E, ∀ I : Set M.E,
    M.Indep ((↑) '' I) ↔ N.Indep ((↑) '' (φ '' I))

/-- An abstract `d`-rigidity matroid family: a sequence `(M n)_{n ≥ N}` of symmetric abstract
`d`-rigidity matroids, `M n` being a matroid on the edges of the complete graph on `n` vertices,
such that for `n > N` the restriction of `M n` to any copy of `K_{n-1}` is isomorphic to
`M (n-1)`. (The values `M n` with `n < N` are irrelevant. The second condition is written with
`n + 1` in place of `n`.) -/
def IsRigidityFamily (d N : ℕ) (M : ∀ n : ℕ, Matroid (Sym2 (Fin n))) : Prop :=
  (∀ n, N ≤ n → IsAbstractRigidityMatroid d (M n) ∧ IsSymmetricMatroid (M n)) ∧
  ∀ n, N ≤ n → ∀ S : Finset (Fin (n + 1)), S.card = n →
    MatroidIsomorphic ((M (n + 1)).restrict (cliqueEdges S)) (M n)

/-- Conjecture 4.1 of S. Dewar and J. Vermant, "Constructing pathological symmetric abstract
rigidity matroids", arXiv:2610.12036: for each `d ≥ 2`, there are infinitely many positive integers
`n` for which there exists a symmetric abstract `d`-dimensional rigidity matroid on `K_n` that is
not contained in any abstract `d`-rigidity matroid family (that is, it is not a member of any such
family). -/
def Statement : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    {n : ℕ | 0 < n ∧ ∃ M : Matroid (Sym2 (Fin n)),
      IsAbstractRigidityMatroid d M ∧ IsSymmetricMatroid M ∧
      ¬ ∃ (N : ℕ) (F : ∀ m : ℕ, Matroid (Sym2 (Fin m))),
        IsRigidityFamily d N F ∧ N ≤ n ∧ F n = M}.Infinite

/-! ### Abstract rigidity matroids: spanning sets and 0-extensions -/

section Abstract

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

/-- The star with centre `x` and leaves `T`. -/
def star (x : V) (T : Finset V) : Finset (Sym2 V) := T.image (fun y => s(x, y))

lemma mem_star {x : V} {T : Finset V} {e : Sym2 V} : e ∈ star x T ↔ ∃ y ∈ T, s(x, y) = e := by
  simp [star]

lemma card_star (x : V) (T : Finset V) : (star x T).card = T.card := by
  apply Finset.card_image_of_injective
  intro a b h
  exact Sym2.congr_right.1 h

lemma mk_mem_star {x u : V} {T : Finset V} : s(x, u) ∈ star x T ↔ u ∈ T := by
  rw [mem_star]
  constructor
  · rintro ⟨y, hy, h⟩
    rwa [← Sym2.congr_right.1 h]
  · exact fun h => ⟨u, h, rfl⟩

lemma mem_clique {S : Finset V} {a b : V} :
    s(a, b) ∈ cliqueEdges S ↔ a ≠ b ∧ a ∈ S ∧ b ∈ S := by
  simp [cliqueEdges]

lemma clique_mono {S T : Finset V} (h : S ⊆ T) : cliqueEdges S ⊆ cliqueEdges T :=
  fun _ he => ⟨he.1, fun v hv => h (he.2 v hv)⟩

/-- finset version of the edge set of a clique -/
def cliqueFin (S : Finset V) : Finset (Sym2 V) := S.offDiag.image (fun p => s(p.1, p.2))

lemma coe_cliqueFin (S : Finset V) : (cliqueFin S : Set (Sym2 V)) = cliqueEdges S := by
  ext e
  induction e with | _ a b =>
  rw [mem_clique]
  simp only [cliqueFin, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_offDiag,
    Prod.exists, Sym2.eq_iff]
  constructor
  · rintro ⟨x, y, ⟨h1, h2, h3⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact ⟨h3, h1, h2⟩
    · exact ⟨h3.symm, h2, h1⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨a, b, ⟨h2, h3, h1⟩, Or.inl ⟨rfl, rfl⟩⟩

lemma mem_cliqueFin {S : Finset V} {e : Sym2 V} : e ∈ cliqueFin S ↔ e ∈ cliqueEdges S := by
  rw [← coe_cliqueFin]; simp

lemma card_cliqueFin (S : Finset V) : (cliqueFin S).card = S.card.choose 2 :=
  Sym2.card_image_offDiag S

lemma edgeSet_top_eq [Fintype V] :
    (⊤ : SimpleGraph V).edgeSet = cliqueEdges (Finset.univ : Finset V) := by
  ext e
  induction e with | _ a b =>
  rw [mem_clique]; simp

/-- the closure step -/
lemma closure_step (d : ℕ) {M : Matroid (Sym2 V)}
    (hC : ∀ S : Finset V, S.card = d + 2 → M.IsCircuit (cliqueEdges S))
    {X T : Finset V} {x : V} (hx : x ∉ X) (hT : T ⊆ X) (hTd : T.card = d)
    {J : Set (Sym2 V)} (hJE : J ⊆ M.E) (hstar : (star x T : Set (Sym2 V)) ⊆ M.E)
    (hJ : cliqueEdges X ⊆ M.closure J) :
    cliqueEdges (insert x X) ⊆ M.closure (J ∪ star x T) := by
  have h1 : M.closure J ⊆ M.closure (J ∪ star x T) :=
    M.closure_subset_closure subset_union_left
  have h2 : (star x T : Set (Sym2 V)) ⊆ M.closure (J ∪ star x T) :=
    subset_union_right.trans (M.subset_closure _ (union_subset hJE hstar))
  have key : ∀ u ∈ X, s(x, u) ∈ M.closure (J ∪ star x T) := by
    intro u hu
    by_cases huT : u ∈ T
    · exact h2 (mk_mem_star.2 huT)
    have hxu : x ≠ u := by rintro rfl; exact hx hu
    have hxT : x ∉ T := fun h => hx (hT h)
    have hcard : (insert x (insert u T)).card = d + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hxu, hxT]), Finset.card_insert_of_notMem huT, hTd]
    have hc := hC _ hcard
    have := hc.mem_closure_sdiff_singleton_of_mem (e := s(x, u)) (by simp [mem_clique, hxu])
    refine M.closure_subset_closure_of_subset_closure ?_ this
    rintro f ⟨hf, hfe⟩
    have aux : ∀ z ∈ insert x (insert u T), z ≠ x → s(x, z) ≠ s(x, u) →
        s(x, z) ∈ M.closure (J ∪ star x T) := by
      intro z hz hzx hzu
      apply h2
      have : z ∈ T := by
        simp only [Finset.mem_insert] at hz
        rcases hz with h | h | h
        · exact absurd h hzx
        · subst h; exact absurd rfl hzu
        · exact h
      exact mk_mem_star.2 this
    induction f with | _ a b =>
    rw [mem_clique] at hf
    obtain ⟨hab, ha, hb⟩ := hf
    by_cases hax : a = x
    · subst hax; exact aux b hb hab.symm hfe
    by_cases hbx : b = x
    · subst hbx; rw [Sym2.eq_swap]; exact aux a ha hab (fun h => hfe (Sym2.eq_swap.trans h))
    apply h1; apply hJ
    rw [mem_clique]
    have hh : ∀ z ∈ insert x (insert u T), z ≠ x → z ∈ X := by
      intro z hz hzx
      simp only [Finset.mem_insert] at hz
      rcases hz with h | h | h
      · exact absurd h hzx
      · exact h ▸ hu
      · exact hT h
    exact ⟨hab, hh a ha hax, hh b hb hbx⟩
  intro f hf
  induction f with | _ a b =>
  rw [mem_clique] at hf
  obtain ⟨hab, ha, hb⟩ := hf
  rw [Finset.mem_insert] at ha hb
  rcases ha with rfl | ha
  · rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact key b hb
  · rcases hb with rfl | hb
    · rw [Sym2.eq_swap]; exact key a ha
    · exact h1 (hJ (mem_clique.2 ⟨hab, ha, hb⟩))

lemma star_subset_clique {x : V} {T X : Finset V} (hx : x ∉ T) (hxX : x ∈ X) (hT : T ⊆ X) :
    (star x T : Set (Sym2 V)) ⊆ cliqueEdges X := by
  intro e he
  obtain ⟨y, hy, rfl⟩ := mem_star.1 he
  exact mem_clique.2 ⟨by rintro rfl; exact hx hy, hxX, hT hy⟩

lemma choose_aux (d : ℕ) : d.choose 2 + (d + 1).choose 2 = d * d := by
  have h := Nat.choose_succ_succ d 1
  have h2 := Nat.triangle_succ d
  rw [Nat.choose_two_right, Nat.choose_two_right]
  have h3 : d + 1 - 1 = d := rfl
  rw [h3] at *
  have h4 : (d+1) * d / 2 = d * (d-1) / 2 + d := h2
  have h5 : 2 ∣ d * (d - 1) := (Nat.even_mul_pred_self d).two_dvd
  obtain ⟨k, hk⟩ := h5
  rw [h4, hk]
  have : 2 * k / 2 = k := by omega
  rw [this]
  have : d * (d-1) + d = d * d := by
    cases d with
    | zero => rfl
    | succ n => simp; ring
  omega

lemma spanning_bound (d : ℕ) {M : Matroid (Sym2 V)}
    (hC : ∀ S : Finset V, S.card = d + 2 → M.IsCircuit (cliqueEdges S))
    (hE : ∀ S : Finset V, cliqueEdges S ⊆ M.E) :
    ∀ k, d ≤ k → ∀ X : Finset V, X.card = k → ∃ J : Finset (Sym2 V),
      (J : Set (Sym2 V)) ⊆ cliqueEdges X ∧ cliqueEdges X ⊆ M.closure J ∧
      J.card + (d + 1).choose 2 ≤ d * X.card := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro X hX
    refine ⟨cliqueFin X, (coe_cliqueFin X).subset, ?_, ?_⟩
    · rw [coe_cliqueFin]; exact M.subset_closure _ (hE X)
    · rw [card_cliqueFin, hX, choose_aux]
  | succ k hk ih =>
    intro X hX
    obtain ⟨x, hx⟩ : X.Nonempty := by rw [← Finset.card_pos]; omega
    have hc : (X.erase x).card = k := by rw [Finset.card_erase_of_mem hx, hX]; rfl
    obtain ⟨J, hJ1, hJ2, hJ3⟩ := ih _ hc
    obtain ⟨T, hT, hTd⟩ := Finset.exists_subset_card_eq (hk.trans hc.ge)
    have hxT : x ∉ T := fun h => by simpa using hT h
    have hs : (star x T : Set (Sym2 V)) ⊆ cliqueEdges X :=
      star_subset_clique hxT hx (hT.trans (Finset.erase_subset _ _))
    refine ⟨J ∪ star x T, ?_, ?_, ?_⟩
    · rw [Finset.coe_union]
      exact union_subset (hJ1.trans (clique_mono (Finset.erase_subset _ _))) hs
    · have := closure_step d hC (Finset.notMem_erase x X) hT hTd (hJ1.trans (hE _))
        (hs.trans (hE _)) hJ2
      rwa [Finset.insert_erase hx, ← Finset.coe_union] at this
    · have := Finset.card_union_le J (star x T)
      rw [card_star, hTd] at this
      rw [hX]; rw [hc] at hJ3
      nlinarith

lemma choose_le {d n : ℕ} (h : d ≤ n) : (d + 1).choose 2 ≤ d * n := by
  have := choose_aux d
  nlinarith

variable [Fintype V]

lemma IsAbstractRigidityMatroid.clique_subset {d : ℕ} {M : Matroid (Sym2 V)}
    (hM : IsAbstractRigidityMatroid d M) (S : Finset V) : cliqueEdges S ⊆ M.E := by
  rw [hM.ground_eq, edgeSet_top_eq]; exact clique_mono (Finset.subset_univ _)

/-- 0-extensions preserve independence in every abstract `d`-rigidity matroid. -/
lemma IsAbstractRigidityMatroid.zero_ext {d : ℕ} {M : Matroid (Sym2 V)}
    (hM : IsAbstractRigidityMatroid d M) (hn : d + 1 ≤ Fintype.card V) {x : V}
    {I : Set (Sym2 V)} (hI : M.Indep I) (hIx : I ⊆ cliqueEdges (Finset.univ.erase x))
    {T : Finset V} (hxT : x ∉ T) (hT : T.card ≤ d) : M.Indep (I ∪ star x T) := by
  classical
  have hc : (Finset.univ.erase x : Finset V).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl
  obtain ⟨T', hTT', hT'X, hT'd⟩ := Finset.exists_subsuperset_card_eq
    (s := T) (t := Finset.univ.erase x) (n := d)
    (fun y hy => by simp; rintro rfl; exact hxT hy) hT (by omega)
  have hxT' : x ∉ T' := fun h => by simpa using hT'X h
  obtain ⟨J, hJ1, hJ2, hJ3⟩ := spanning_bound d hM.isCircuit_clique hM.clique_subset
    (Fintype.card V - 1) (by omega) _ hc
  obtain ⟨B, hB, hIB⟩ := hI.subset_isBasis_of_subset hIx (hM.clique_subset _)
  have hs : (star x T' : Set (Sym2 V)) ⊆ M.E :=
    (star_subset_clique hxT' (Finset.mem_univ x) (Finset.subset_univ _)).trans (hM.clique_subset _)
  have hcl := closure_step d hM.isCircuit_clique (Finset.notMem_erase x Finset.univ) hT'X hT'd
    hB.indep.subset_ground hs hB.subset_closure
  rw [Finset.insert_erase (Finset.mem_univ x), ← edgeSet_top_eq, ← hM.ground_eq] at hcl
  have hsp : M.Spanning (B ∪ star x T') :=
    (Matroid.spanning_iff_ground_subset_closure (union_subset hB.indep.subset_ground hs)).2 hcl
  obtain ⟨B', hB', hBB'⟩ := hsp.exists_isBase_subset
  have hfin : (B ∪ (star x T' : Set (Sym2 V))).Finite := Set.toFinite _
  have h1 : B.encard ≤ J.card := by
    rw [hB.encard_eq_eRk]
    calc M.eRk (cliqueEdges (Finset.univ.erase x)) ≤ M.eRk (M.closure J) := M.eRk_mono hJ2
      _ = M.eRk J := M.eRk_closure_eq _
      _ ≤ _ := M.eRk_le_encard _
      _ = J.card := Set.encard_coe_eq_coe_finsetCard J
  have h2 : (B ∪ (star x T' : Set (Sym2 V))).encard ≤ B'.encard := by
    rw [hB'.encard_eq_eRank, hM.eRank_eq]
    refine (Set.encard_union_le _ _).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard, card_star, hT'd]
    refine (add_le_add_left h1 _).trans ?_
    norm_cast
    rw [hc] at hJ3
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 := ⟨Fintype.card V - 1, by omega⟩
    rw [hm] at hJ3 ⊢
    simp only [Nat.add_sub_cancel] at hJ3
    have : d * (m + 1) = d * m + d := by ring
    omega
  have h3 : B' = B ∪ star x T' := Set.Finite.eq_of_subset_of_encard_le (Set.toFinite _) hBB' h2
  refine (h3 ▸ hB'.indep).subset ?_
  refine union_subset_union hIB ?_
  intro e he
  obtain ⟨y, hy, rfl⟩ := mem_star.1 he
  exact mem_star.2 ⟨y, hTT' hy, rfl⟩

end Abstract

/-! ### Symmetry, small circuits, and the obstruction to extending by one vertex -/

section Symm

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V] [Fintype V]

lemma IsSymmetricMatroid.map_iff {M : Matroid (Sym2 V)} (hM : IsSymmetricMatroid M)
    (σ : Equiv.Perm V) {F : Set (Sym2 V)} (hF : F ⊆ cliqueEdges Finset.univ) :
    M.Indep (Sym2.map σ '' F) ↔ M.Indep F := by
  have hF' : ∀ e ∈ F, ¬ e.IsDiag := fun e he => (hF he).1
  have h1 : (SimpleGraph.fromEdgeSet F).edgeSet = F := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_sdiff]
    exact ⟨fun h => h.1, fun h => ⟨h, fun h' => hF' e h (by simpa using h')⟩⟩
  have h2 : (SimpleGraph.fromEdgeSet (Sym2.map σ '' F)).edgeSet = Sym2.map σ '' F := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_sdiff]
    refine ⟨fun h => h.1, fun h => ⟨h, fun h' => ?_⟩⟩
    obtain ⟨g, hg, rfl⟩ := h
    apply hF' g hg
    induction g with | _ a b =>
    simpa using h'
  have h3 : Nonempty (SimpleGraph.fromEdgeSet F ≃g
      SimpleGraph.fromEdgeSet (Sym2.map σ '' F)) := by
    refine ⟨⟨σ, ?_⟩⟩
    intro a b
    simp only [SimpleGraph.fromEdgeSet_adj]
    have : s(σ a, σ b) ∈ Sym2.map σ '' F ↔ s(a, b) ∈ F := by
      rw [← Sym2.map_mk]
      exact (Sym2.map.injective σ.injective).mem_set_image
    rw [this]; simp
  have := hM _ _ h3
  rw [h1, h2] at this
  exact this.symm

/-- neighbours of `x` with respect to the edge set `F` -/
def nb (F : Finset (Sym2 V)) (x : V) : Finset V := Finset.univ.filter (fun y => s(x, y) ∈ F)

lemma mem_nb {F : Finset (Sym2 V)} {x y : V} : y ∈ nb F x ↔ s(x, y) ∈ F := by simp [nb]

lemma handshake (F : Finset (Sym2 V)) (hF : (F : Set (Sym2 V)) ⊆ cliqueEdges Finset.univ) :
    ∑ x, (nb F x).card = 2 * F.card := by
  classical
  have h := SimpleGraph.sum_degrees_eq_twice_card_edges
    (SimpleGraph.fromEdgeSet (F : Set (Sym2 V)))
  replace h := h.trans (c := 2 * F.card) (by
    congr 2
    ext e
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff]
    exact ⟨fun h => h.1, fun h => ⟨h, fun h' => (hF h).1 (by simpa using h')⟩⟩)
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp only [mem_nb, SimpleGraph.mem_neighborFinset, SimpleGraph.fromEdgeSet_adj]
  exact ⟨fun h => ⟨h, (mem_clique.1 (hF h)).1⟩, fun h => h.1⟩

/-- In a circuit every vertex which is touched has degree at least `d + 1`. -/
lemma IsAbstractRigidityMatroid.circuit_degree {d : ℕ} {M : Matroid (Sym2 V)}
    (hM : IsAbstractRigidityMatroid d M) (hn : d + 1 ≤ Fintype.card V)
    {C : Finset (Sym2 V)} (hC : M.IsCircuit C) {x : V} (hx : (nb C x).Nonempty) :
    d + 1 ≤ (nb C x).card := by
  by_contra hlt
  have hCE : (C : Set (Sym2 V)) ⊆ cliqueEdges Finset.univ := by
    rw [← edgeSet_top_eq, ← hM.ground_eq]; exact hC.subset_ground
  obtain ⟨y, hy⟩ := hx
  have hss : {e ∈ (C : Set (Sym2 V)) | x ∉ e} ⊂ (C : Set (Sym2 V)) :=
    ⟨fun e he => he.1, fun h => (h (mem_nb.1 hy : s(x, y) ∈ (C : Set _))).2 (by simp)⟩
  have hI := hC.ssubset_indep hss
  have h := hM.zero_ext hn hI (x := x) (T := nb C x) (by
      rintro ⟨a, b⟩ he
      obtain ⟨he1, he2⟩ := he
      obtain ⟨hab, -, -⟩ := mem_clique.1 (hCE he1)
      refine mem_clique.2 ⟨hab, ?_, ?_⟩
      · simp; rintro rfl; exact he2 (by simp)
      · simp; rintro rfl; exact he2 (by simp))
    (fun h => (mem_clique.1 (hCE (mem_nb.1 h))).1 rfl) (by omega)
  apply hC.not_indep
  refine h.subset fun e he => ?_
  by_cases hxe : x ∈ e
  · right
    obtain ⟨z, rfl⟩ := hxe
    exact mk_mem_star.2 (mem_nb.2 he)
  · exact Or.inl ⟨he, hxe⟩

/-- A circuit with as many edges as `K_{d+2}` is a copy of `K_{d+2}`. -/
lemma IsAbstractRigidityMatroid.small_circuit {d : ℕ} {M : Matroid (Sym2 V)}
    (hM : IsAbstractRigidityMatroid d M) (hn : d + 1 ≤ Fintype.card V)
    {C : Finset (Sym2 V)} (hC : M.IsCircuit C) (hcard : C.card = (d + 2).choose 2) :
    ∃ T : Finset V, T.card = d + 2 ∧ (C : Set (Sym2 V)) = cliqueEdges T := by
  have hCE : (C : Set (Sym2 V)) ⊆ cliqueEdges Finset.univ := by
    rw [← edgeSet_top_eq, ← hM.ground_eq]; exact hC.subset_ground
  let T : Finset V := Finset.univ.filter (fun x => (nb C x).Nonempty)
  have hCT : C ⊆ cliqueFin T := by
    rintro ⟨a, b⟩ he
    have he' : s(a, b) ∈ C := he
    refine mem_cliqueFin.2 (mem_clique.2 ⟨(mem_clique.1 (hCE he')).1, ?_, ?_⟩)
    · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨b, mem_nb.2 he'⟩
    · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨a, mem_nb.2 (by rw [Sym2.eq_swap]; exact he')⟩
  have hsum : T.card * (d + 1) ≤ 2 * C.card := by
    rw [← handshake C hCE, ← smul_eq_mul]
    calc T.card • (d + 1) ≤ ∑ x ∈ T, (nb C x).card :=
          Finset.card_nsmul_le_sum _ _ _ fun x hx => hM.circuit_degree hn hC (by
            simpa [T] using hx)
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h2 : 2 * (d + 2).choose 2 = (d + 2) * (d + 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (d + 2)).two_dvd
  rw [hcard, h2] at hsum
  have hT1 : T.card ≤ d + 2 := Nat.le_of_mul_le_mul_right hsum (Nat.succ_pos d)
  have hle := Finset.card_le_card hCT
  rw [card_cliqueFin, hcard] at hle
  have hT2 : d + 2 ≤ T.card := by
    by_contra hlt
    have h3 : T.card ≤ d + 1 := by omega
    have h4 := Nat.choose_le_choose 2 h3
    have h5 : (d + 2).choose 2 = (d + 1).choose 1 + (d + 1).choose 2 := Nat.choose_succ_succ _ _
    rw [Nat.choose_one_right] at h5
    omega
  have hT : T.card = d + 2 := le_antisymm hT1 hT2
  refine ⟨T, hT, ?_⟩
  rw [← coe_cliqueFin, Finset.coe_inj]
  exact Finset.eq_of_subset_of_card_le hCT (by rw [card_cliqueFin, hT, hcard])

/-- **The obstruction.** Let `D` be a circuit of a symmetric abstract `d`-rigidity matroid, `v'` a
vertex which `D` does not touch, `v` and `w` non-adjacent vertices of `D`, `w` of degree at most
`d + 1`. Delete `w` from `D` and add `v'` as a twin of `v`: the result is dependent. -/
lemma twin_dependent {d : ℕ} {M : Matroid (Sym2 V)}
    (hM : IsAbstractRigidityMatroid d M) (hsym : IsSymmetricMatroid M)
    (hn : d + 1 ≤ Fintype.card V) {D : Finset (Sym2 V)} (hD : M.IsCircuit D) {v v' w : V}
    (hv' : ∀ e ∈ D, v' ∉ e) (hvw : v ≠ w) (hadj : s(v, w) ∉ D)
    (hv : (nb D v).Nonempty) (hw : (nb D w).Nonempty) (hwd : (nb D w).card ≤ d + 1) :
    ¬ M.Indep ({e ∈ (D : Set (Sym2 V)) | w ∉ e} ∪ star v' (nb D v)) := by
  intro hI
  have hDE : (D : Set (Sym2 V)) ⊆ cliqueEdges Finset.univ := by
    rw [← edgeSet_top_eq, ← hM.ground_eq]; exact hD.subset_ground
  obtain ⟨u, hu⟩ := hv
  obtain ⟨z, hz⟩ := hw
  rw [mem_nb] at hu hz
  have hvv' : v ≠ v' := by rintro rfl; exact hv' _ hu (by simp)
  have hwv' : w ≠ v' := by rintro rfl; exact hv' _ hz (by simp)
  have hzv : z ≠ v := by rintro rfl; rw [Sym2.eq_swap] at hz; exact hadj hz
  have hzv' : z ≠ v' := by rintro rfl; exact hv' _ hz (by simp)
  have hloop : ∀ a, s(a, a) ∉ D := fun a h => (mem_clique.1 (hDE h)).1 rfl
  -- the big independent set
  have hJ := hM.zero_ext hn hI (x := w) (T := (nb D w).erase z) (by
      rintro ⟨a, b⟩ he
      have : s(a, b) ∈ cliqueEdges (Finset.univ : Finset V) ∧ w ∉ s(a, b) := by
        rcases he with he | he
        · exact ⟨hDE he.1, he.2⟩
        · obtain ⟨y, hy, hye⟩ := mem_star.1 he
          have hye : s(v', y) = s(a, b) := hye
          rw [← hye]
          rw [mem_nb] at hy
          refine ⟨mem_clique.2 ⟨?_, by simp, by simp⟩, ?_⟩
          · rintro rfl; exact hv' _ hy (by simp)
          · simp only [Sym2.mem_iff, not_or]
            refine ⟨hwv', ?_⟩
            rintro rfl; exact hadj hy
      obtain ⟨h1, h2⟩ := this
      simp only [Sym2.mem_iff, not_or] at h2
      exact mem_clique.2 ⟨(mem_clique.1 h1).1, by simpa using fun h => h2.1 h.symm,
        by simpa using fun h => h2.2 h.symm⟩)
    (fun h => hloop w (mem_nb.1 (Finset.mem_of_mem_erase h)))
    (by rw [Finset.card_erase_of_mem (mem_nb.2 hz)]; omega)
  set I' := ({e ∈ (D : Set (Sym2 V)) | w ∉ e} ∪ star v' (nb D v)) ∪
    (star w ((nb D w).erase z) : Set (Sym2 V)) with hI'
  have hDI : (D : Set (Sym2 V)) ⊆ insert s(w, z) I' := by
    intro e he
    by_cases hwe : w ∈ e
    · obtain ⟨y, rfl⟩ := hwe
      by_cases hyz : y = z
      · subst hyz; exact Or.inl rfl
      · right; right
        exact mk_mem_star.2 (Finset.mem_erase.2 ⟨hyz, mem_nb.2 he⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨he, hwe⟩))
  -- the image of `D`
  let σ : Equiv.Perm V := Equiv.swap v v'
  have hσD : ¬ M.Indep (Sym2.map σ '' (D : Set (Sym2 V))) := by
    rw [hsym.map_iff σ hDE]; exact hD.not_indep
  have hσI : Sym2.map σ '' (D : Set (Sym2 V)) ⊆ insert s(w, z) I' := by
    rintro _ ⟨e, he, rfl⟩
    by_cases hve : v ∈ e
    · obtain ⟨y, rfl⟩ := hve
      have hyv : y ≠ v := by rintro rfl; exact hloop _ he
      have hyv' : y ≠ v' := by rintro rfl; exact hv' _ he (by simp)
      right; left; right
      rw [Sym2.map_mk]
      simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hyv hyv']
      exact mk_mem_star.2 (mem_nb.2 he)
    · have : Sym2.map σ e = e := by
        have h2 := hv' e he
        induction e with | _ a b =>
        simp only [Sym2.mem_iff, not_or] at hve h2
        rw [Sym2.map_mk]
        simp only [σ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hve.1) (Ne.symm h2.1),
          Equiv.swap_apply_of_ne_of_ne (Ne.symm hve.2) (Ne.symm h2.2)]
      rw [this]; exact hDI he
  have hσE : Sym2.map σ '' (D : Set (Sym2 V)) ⊆ M.E := by
    refine hσI.trans (insert_subset ?_ hJ.subset_ground)
    exact hD.subset_ground hz
  obtain ⟨C, hCσ, hC⟩ := (Matroid.Dep.exists_isCircuit_subset ⟨hσD, hσE⟩)
  have e1 := hC.eq_fundCircuit_of_subset hJ (hCσ.trans hσI)
  have e2 := hD.eq_fundCircuit_of_subset hJ hDI
  have : s(v, u) ∈ Sym2.map σ '' (D : Set (Sym2 V)) := hCσ (by rw [e1, ← e2]; exact hu)
  obtain ⟨g, hg, hgu⟩ := this
  apply hv' g hg
  have : v ∈ Sym2.map σ g := by rw [hgu]; simp
  rw [Sym2.mem_map] at this
  obtain ⟨a, ha, hav⟩ := this
  have : a = v' := by
    apply σ.injective
    rw [hav]; simp [σ]
  exact this ▸ ha

end Symm

/-! ### The generic rigidity matroid, in terms of equilibrium stresses -/

section Generic

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Fintype V] {κ : Type} [DecidableEq κ] [Fintype κ]

/-- `c` is an equilibrium stress of the points `p` (homogeneous coordinates, indexed by `κ`),
supported on `F` (and on loops). -/
def IsStress (p : V → κ → ℚ) (F : Set (Sym2 V)) (c : Sym2 V → ℚ) : Prop :=
  (∀ e, c e ≠ 0 → e ∈ F ∨ e.IsDiag) ∧ ∀ x k, ∑ y, c s(x, y) * p y k = 0

/-- `F` is stress-free (independent) at `p`. -/
def PI (p : V → κ → ℚ) (F : Set (Sym2 V)) : Prop := ∀ c, IsStress p F c → c = 0

lemma PI.mono {p : V → κ → ℚ} {F G : Set (Sym2 V)} (h : PI p G) (hFG : F ⊆ G) : PI p F :=
  fun c hc => h c ⟨fun e he => (hc.1 e he).imp_left (fun h => hFG h), hc.2⟩

/-- The row vector of an edge (or loop). -/
def vec (p : V → κ → ℚ) (e : Sym2 V) : V × κ → ℚ :=
  fun xk => ∑ y, if s(xk.1, y) = e then p y xk.2 else 0

lemma sum_vec (p : V → κ → ℚ) (c : Sym2 V → ℚ) (x : V) (k : κ) :
    ∑ e, c e * vec p e (x, k) = ∑ y, c s(x, y) * p y k := by
  simp only [vec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp

lemma PI_iff_linearIndepOn (p : V → κ → ℚ) (F : Set (Sym2 V)) :
    PI p F ↔ LinearIndepOn ℚ (vec p) (F ∪ {e | e.IsDiag}) := by
  rw [linearIndepOn_iff]
  have key : ∀ l : Sym2 V →₀ ℚ, Finsupp.linearCombination ℚ (vec p) l = 0 ↔
      ∀ x k, ∑ y, l s(x, y) * p y k = 0 := by
    intro l
    rw [funext_iff, Prod.forall]
    refine forall_congr' fun x => forall_congr' fun k => ?_
    rw [← sum_vec p l x k, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  constructor
  · intro h l hl h0
    have := h l ⟨fun e he => (Finsupp.mem_supported ℚ l).1 hl (by simpa using he), (key l).1 h0⟩
    ext e; simp [this]
  · intro h c hc
    have := h (Finsupp.equivFunOnFinite.symm c)
      ((Finsupp.mem_supported ℚ _).2 fun e he => hc.1 e (by simpa using he))
      ((key _).2 (by simpa using hc.2))
    ext e
    have := DFunLike.congr_fun this e
    simpa using this

/-- augmentation -/
lemma PI.aug {p : V → κ → ℚ} {I J : Set (Sym2 V)} (hI : PI p I) (hJ : PI p J)
    (hId : ∀ e ∈ I, ¬ e.IsDiag) (hJd : ∀ e ∈ J, ¬ e.IsDiag) (hlt : I.ncard < J.ncard) :
    ∃ e ∈ J, e ∉ I ∧ PI p (insert e I) := by
  classical
  by_contra hcon
  push Not at hcon
  rw [PI_iff_linearIndepOn] at hI hJ
  have h1 : (vec p '' (J ∪ {e | e.IsDiag})) ⊆
      (Submodule.span ℚ (vec p '' (I ∪ {e | e.IsDiag})) : Set _) := by
    rintro _ ⟨e, he, rfl⟩
    by_cases heI : e ∈ I ∪ {e | e.IsDiag}
    · exact Submodule.subset_span ⟨e, heI, rfl⟩
    · have heJ : e ∈ J := he.resolve_right fun h => heI (Or.inr h)
      have h2 := hcon e heJ fun h => heI (Or.inl h)
      rw [PI_iff_linearIndepOn, Set.insert_union, linearIndepOn_insert heI] at h2
      push Not at h2
      exact h2 hI
  have h2 : ∀ s : Set (Sym2 V), LinearIndepOn ℚ (vec p) s →
      Module.finrank ℚ (Submodule.span ℚ (vec p '' s)) = s.ncard := by
    intro s hs
    have := finrank_span_eq_card (R := ℚ) (b := fun e : s => vec p e) hs
    rw [Set.image_eq_range, this, ← Nat.card_eq_fintype_card]
    rfl
  have h3 := Submodule.finrank_mono (Submodule.span_le.2 h1)
  rw [h2 _ hI, h2 _ hJ] at h3
  rw [Set.ncard_union_eq (Set.disjoint_left.2 fun e he => hId e he), Set.ncard_union_eq (Set.disjoint_left.2 fun e he => hJd e he)]
    at h3
  omega

/-- Generic independence: independent for some position of the points. -/
def GI (κ : Type) [Fintype κ] (F : Set (Sym2 V)) : Prop := ∃ p : V → κ → ℚ, PI p F

lemma GI.mono {F G : Set (Sym2 V)} (h : GI κ G) (hFG : F ⊆ G) : GI κ F := by
  obtain ⟨p, hp⟩ := h; exact ⟨p, hp.mono hFG⟩

open Matrix in
/-- There is one position of the points at which everything generically independent is
independent. -/
lemma exists_generic : ∃ p : V → κ → ℚ, ∀ F : Set (Sym2 V), GI κ F → PI p F := by
  classical
  -- a Gram matrix over any commutative ring
  let A : ∀ (R : Type) [CommRing R], (V × κ → R) → Set (Sym2 V) →
      Matrix (Sym2 V) (V × κ) R := fun R _ X F e xk =>
    if e ∈ F ∪ {e | e.IsDiag} then ∑ y, if s(xk.1, y) = e then X (y, xk.2) else 0 else 0
  let G : ∀ (R : Type) [CommRing R], (V × κ → R) → Set (Sym2 V) →
      Matrix (Sym2 V) (Sym2 V) R := fun R _ X F =>
    A R X F * (A R X F)ᵀ + Matrix.diagonal fun e => if e ∈ F ∪ {e | e.IsDiag} then 0 else 1
  have hA : ∀ (p : V → κ → ℚ) F e xk, A ℚ (fun yk => p yk.1 yk.2) F e xk =
      if e ∈ F ∪ {e | e.IsDiag} then vec p e xk else 0 := fun p F e xk => rfl
  have h1 : ∀ (p : V → κ → ℚ) F, PI p F ↔ (G ℚ (fun yk => p yk.1 yk.2) F).det ≠ 0 := by
    intro p F
    have hvA : ∀ c : Sym2 V → ℚ, (∀ e, c e ≠ 0 → e ∈ F ∨ e.IsDiag) → ∀ x k,
        (c ᵥ* A ℚ (fun yk => p yk.1 yk.2) F) (x, k) = ∑ y, c s(x, y) * p y k := by
      intro c hc x k
      rw [← sum_vec]
      simp only [Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hA]
      by_cases he : c e = 0
      · simp [he]
      · rw [ite_eq_left (show e ∈ F ∪ {e | e.IsDiag} from hc e he)]
    rw [Ne, ← Matrix.exists_vecMul_eq_zero_iff, not_exists]
    constructor
    · rintro h c ⟨hc0, hc⟩
      apply hc0
      set B := A ℚ (fun yk => p yk.1 yk.2) F with hB
      have e1 : (c ᵥ* B) ⬝ᵥ (c ᵥ* B) +
          ∑ e, (if e ∈ F ∪ {e | e.IsDiag} then 0 else 1) * (c e * c e) = 0 := by
        have : (c ᵥ* G ℚ (fun yk => p yk.1 yk.2) F) ⬝ᵥ c = (c ᵥ* B) ⬝ᵥ (c ᵥ* B) +
            ∑ e, (if e ∈ F ∪ {e | e.IsDiag} then 0 else 1) * (c e * c e) := by
          simp only [G, ← hB, Matrix.vecMul_add, add_dotProduct]
          congr 1
          · rw [← Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
          · simp only [Matrix.vecMul_diagonal, dotProduct]
            refine Finset.sum_congr rfl fun e _ => ?_
            ring
        rw [← this, hc]; simp
      have n1 : 0 ≤ (c ᵥ* B) ⬝ᵥ (c ᵥ* B) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have n2 : ∀ e ∈ Finset.univ, 0 ≤
          (if e ∈ F ∪ {e | e.IsDiag} then (0 : ℚ) else 1) * (c e * c e) := by
        intro e _
        split_ifs
        · simp
        · simpa using mul_self_nonneg (c e)
      have n3 := Finset.sum_nonneg n2
      have z1 : (c ᵥ* B) ⬝ᵥ (c ᵥ* B) = 0 := by linarith
      have z2 : ∑ e, (if e ∈ F ∪ {e | e.IsDiag} then (0 : ℚ) else 1) * (c e * c e) = 0 := by
        linarith
      rw [dotProduct_self_eq_zero] at z1
      rw [Finset.sum_eq_zero_iff_of_nonneg n2] at z2
      have hs : ∀ e, c e ≠ 0 → e ∈ F ∨ e.IsDiag := by
        intro e he
        by_contra hcon
        have := z2 e (Finset.mem_univ e)
        rw [ite_eq_right (show ¬ e ∈ F ∪ {e | e.IsDiag} from hcon)] at this
        apply he; simpa using this
      apply h c ⟨hs, fun x k => ?_⟩
      rw [← hvA c hs, z1]; rfl
    · intro h c hc
      by_contra hc0
      apply h c ⟨hc0, ?_⟩
      have z1 : c ᵥ* A ℚ (fun yk => p yk.1 yk.2) F = 0 := by
        ext ⟨x, k⟩; rw [hvA c hc.1, hc.2]; rfl
      simp only [G, Matrix.vecMul_add]
      rw [← Matrix.vecMul_vecMul, z1]
      ext e
      simp only [Matrix.zero_vecMul, Pi.add_apply, Pi.zero_apply, Matrix.vecMul_diagonal, zero_add]
      by_cases he : c e = 0
      · simp [he]
      · rw [ite_eq_left (show e ∈ F ∪ {e | e.IsDiag} from hc.1 e he)]; simp
  -- the polynomial
  let P : Set (Sym2 V) → MvPolynomial (V × κ) ℚ := fun F =>
    (G (MvPolynomial (V × κ) ℚ) MvPolynomial.X F).det
  have hP : ∀ (p : V → κ → ℚ) F, MvPolynomial.eval (fun yk => p yk.1 yk.2) (P F) =
      (G ℚ (fun yk => p yk.1 yk.2) F).det := by
    intro p F
    have hAA : (A (MvPolynomial (V × κ) ℚ) MvPolynomial.X F).map
        (MvPolynomial.eval (fun yk : V × κ => p yk.1 yk.2)) = A ℚ (fun yk => p yk.1 yk.2) F := by
      ext e xk
      rw [Matrix.map_apply]
      change (MvPolynomial.eval _) (if _ then _ else _) = if _ then _ else _
      split_ifs
      · rw [map_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> simp
      · exact map_zero _
    simp only [P, RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    simp only [G]
    rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.transpose_map, hAA]
    congr 1
    ext e f
    simp only [Matrix.map_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  let S : Finset (Set (Sym2 V)) := Finset.univ.filter fun F => GI κ F
  have hS : ∏ F ∈ S, P F ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun F hF h0 => ?_
    obtain ⟨p, hp⟩ := (Finset.mem_filter.1 hF).2
    apply (h1 p F).1 hp
    rw [← hP, h0, map_zero]
  obtain ⟨q, hq⟩ : ∃ q : V × κ → ℚ, MvPolynomial.eval q (∏ F ∈ S, P F) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hS (MvPolynomial.funext fun q => by rw [hcon q, map_zero])
  refine ⟨fun y k => q (y, k), fun F hF => ?_⟩
  rw [h1]
  refine (hP (fun y k => q (y, k)) F) ▸ ?_
  rw [map_prod, Finset.prod_ne_zero_iff] at hq
  exact hq F (Finset.mem_filter.2 ⟨Finset.mem_univ _, hF⟩)



/-! ### Operations which preserve generic independence -/

/-- transport along a bijection of the vertex sets -/
lemma GI.map {V' : Type} [DecidableEq V'] [Fintype V'] {F : Set (Sym2 V)} (h : GI κ F)
    (φ : V ≃ V') : GI κ (Sym2.map φ '' F) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨fun x => p (φ.symm x), fun c hc => ?_⟩
  have := hp (fun e => c (Sym2.map φ e)) ⟨?_, ?_⟩
  · ext e
    have h1 := congrFun this (Sym2.map φ.symm e)
    simp only [Sym2.map_map] at h1
    have h2 : (φ ∘ φ.symm : V' → V') = id := by ext; simp
    rw [h2, Sym2.map_id] at h1
    exact h1
  · intro e he
    rcases hc.1 _ he with ⟨g, hg, hge⟩ | h
    · left
      rwa [← Sym2.map.injective φ.injective hge]
    · right
      induction e with | _ a b =>
      simpa using h
  · intro x k
    have := hc.2 (φ x) k
    rw [← Equiv.sum_comp φ] at this
    simpa using this

/-- Any at most `|κ|` vertices carry a generically independent complete graph. -/
lemma GI_clique {T : Finset V} (hT : T.card ≤ Fintype.card κ) (hκ : 0 < Fintype.card κ) :
    GI κ (cliqueEdges T) := by
  classical
  obtain ⟨g⟩ : Nonempty (T ↪ κ) := Function.Embedding.nonempty_of_card_le (by simpa using hT)
  obtain ⟨k0⟩ : Nonempty κ := Fintype.card_pos_iff.1 hκ
  refine ⟨fun i k => if h : i ∈ T then (if g ⟨i, h⟩ = k then 1 else 0) else 1, fun c hc => ?_⟩
  have hzero : ∀ x y, (x ∈ T → y ∉ T) → x ≠ y → c s(x, y) = 0 := by
    intro x y hxy hne
    by_contra h
    rcases hc.1 _ h with h | h
    · exact hxy (mem_clique.1 h).2.1 (mem_clique.1 h).2.2
    · exact hne (by simpa using h)
  ext e
  induction e with | _ x y =>
  change c s(x, y) = 0
  by_cases hx : x ∈ T
  · by_cases hy : y ∈ T
    · have := hc.2 x (g ⟨y, hy⟩)
      rw [Finset.sum_eq_single y] at this
      · simpa [hy] using this
      · intro z _ hzy
        by_cases hz : z ∈ T
        · have : g ⟨z, hz⟩ ≠ g ⟨y, hy⟩ := fun h => hzy (by simpa using g.injective h)
          simp [hz, this]
        · rw [hzero x z (fun _ => hz) (by rintro rfl; exact hz hx)]; simp
      · simp
    · exact hzero x y (fun _ => hy) (by rintro rfl; exact hy hx)
  · by_cases hxy : x = y
    · subst hxy
      have := hc.2 x k0
      rw [Finset.sum_eq_single x] at this
      · simpa [hx] using this
      · intro z _ hz
        rw [hzero x z (fun h => absurd h hx) hz.symm]; simp
      · simp
    · exact hzero x y (fun h => absurd h hx) hxy

/-- the rank-one stress `(x, y) ↦ l x * l y` -/
def sq (l : V → ℚ) : Sym2 V → ℚ := Sym2.lift ⟨fun x y => l x * l y, fun x y => mul_comm _ _⟩

lemma sq_mk (l : V → ℚ) (x y : V) : sq l s(x, y) = l x * l y := rfl

lemma sq_stress {p : V → κ → ℚ} {T : Finset V} {l : V → ℚ} (hl : ∀ x, x ∉ T → l x = 0)
    (h : ∀ k, ∑ y, l y * p y k = 0) : IsStress p (cliqueEdges T) (sq l) := by
  constructor
  · intro e he
    induction e with | _ x y =>
    rw [sq_mk] at he
    by_cases hxy : x = y
    · right; simp [hxy]
    · left
      refine mem_clique.2 ⟨hxy, ?_, ?_⟩
      · by_contra hx; exact he (by simp [hl x hx])
      · by_contra hx; exact he (by simp [hl y hx])
  · intro x k
    simp only [sq_mk, mul_assoc]
    rw [← Finset.mul_sum, h k, mul_zero]

/-- independence of the clique on `T` forces linear independence of the points in `T` -/
lemma PI.linInd {p : V → κ → ℚ} {T : Finset V} (h : PI p (cliqueEdges T)) {l : V → ℚ}
    (hl : ∀ x, x ∉ T → l x = 0) (h0 : ∀ k, ∑ y, l y * p y k = 0) : l = 0 := by
  have := h _ (sq_stress hl h0)
  ext x
  have := congrFun this s(x, x)
  rw [sq_mk] at this
  simpa using this

/-- cliques with `|κ| + 1` vertices are dependent -/
lemma not_GI_clique {T : Finset V} (hT : Fintype.card κ < T.card) : ¬ GI κ (cliqueEdges T) := by
  rintro ⟨p, hp⟩
  have hli : ¬ LinearIndependent ℚ (fun i : T => p i) := by
    intro h
    have := h.fintype_card_le_finrank
    simp at this
    omega
  rw [Fintype.not_linearIndependent_iff] at hli
  obtain ⟨g, hg, i, hi⟩ := hli
  have := hp.linInd (l := fun x => if h : x ∈ T then g ⟨x, h⟩ else 0)
    (fun x hx => by simp [hx]) (fun k => by
      have h1 := congrFun hg k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
      refine Eq.trans ?_ h1
      rw [← Finset.sum_subset (Finset.subset_univ T) (fun x _ hx => by simp [hx]),
        ← Finset.sum_attach T]
      exact Finset.sum_congr rfl fun x _ => by simp)
  have := congrFun this i
  simp at this
  exact hi this

/-- 0-extension -/
lemma GI.zero_ext {F : Set (Sym2 V)} (h : GI κ F) {x : V}
    (hFx : ∀ e ∈ F, x ∉ e) {T : Finset V} (hxT : x ∉ T) (hT : T.card + 1 ≤ Fintype.card κ) :
    GI κ (F ∪ star x T) := by
  classical
  obtain ⟨p, hp⟩ := exists_generic (V := V) (κ := κ)
  refine ⟨p, fun c hc => ?_⟩
  have hK := hp _ (GI_clique (κ := κ) (T := insert x T)
    (by rwa [Finset.card_insert_of_notMem hxT]) (by omega))
  have h1 : (fun y => c s(x, y)) = 0 := by
    refine hK.linInd (fun y hy => ?_) (hc.2 x)
    simp only [Finset.mem_insert, not_or] at hy
    by_contra hne
    rcases hc.1 _ hne with (h | h) | h
    · exact hFx _ h (by simp)
    · exact hy.2 (mk_mem_star.1 h)
    · exact hy.1 (by simpa using Eq.symm (by simpa using h))
  refine hp F h c ⟨fun e he => ?_, hc.2⟩
  rcases hc.1 e he with (h | h) | h
  · exact Or.inl h
  · obtain ⟨y, -, rfl⟩ := mem_star.1 h
    exact absurd (congrFun h1 y) he
  · exact Or.inr h

/-- 1-extension (in the plane) -/
lemma GI.one_ext {F : Set (Sym2 V)} {x a b z : V}
    (hκ : Fintype.card κ = 3) (hFx : ∀ e ∈ F, x ∉ e) (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxz : x ≠ z) (habF : s(a, b) ∉ F)
    (h : GI κ (insert s(a, b) F)) : GI κ (F ∪ star x {a, b, z}) := by
  classical
  obtain ⟨p, hp⟩ := exists_generic (V := V) (κ := κ)
  have hK := hp _ (GI_clique (κ := κ) (T := {a, b, z})
    (by rw [Finset.card_eq_three.2 ⟨a, b, z, hab, haz, hbz, rfl⟩, hκ]) (by omega))
  let q : V → κ → ℚ := fun y k => if y = x then p a k + p b k else p y k
  refine ⟨q, fun c hc => ?_⟩
  have hqx : ∀ k, q x k = p a k + p b k := fun k => by simp [q]
  have hq : ∀ y, y ≠ x → ∀ k, q y k = p y k := fun y hy k => by simp [q, hy]
  have hcx : ∀ y, y ≠ x → y ≠ a → y ≠ b → y ≠ z → c s(x, y) = 0 := by
    intro y h1 h2 h3 h4
    by_contra hne
    rcases hc.1 _ hne with (h | h) | h
    · exact hFx _ h (by simp)
    · have := mk_mem_star.1 h
      simp [h2, h3, h4] at this
    · exact h1 (by simpa using Eq.symm (by simpa using h))
  -- split off the term of `x`
  have split : ∀ (f : V → ℚ) (k : κ), ∑ y, f y * q y k =
      f x * (p a k + p b k) + ∑ y ∈ Finset.univ.erase x, f y * p y k := by
    intro f k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), hqx]
    congr 1
    exact Finset.sum_congr rfl fun y hy => by rw [hq y (Finset.ne_of_mem_erase hy)]
  have hpt : ∀ (t : ℚ) (w : V) (hw : w ≠ x) (k : κ),
      ∑ y ∈ Finset.univ.erase x, (if y = w then t else 0) * p y k = t * p w k := by
    intro t w hw k
    rw [Finset.sum_eq_single w]
    · simp
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_erase.2 ⟨hw, Finset.mem_univ _⟩) h
  have hrow := hK.linInd (l := fun y => (if y = x then 0 else c s(x, y)) +
      (if y = a then c s(x, x) else 0) + (if y = b then c s(x, x) else 0)) (by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      by_cases hyx : y = x
      · simp [hyx, hxa, hxb]
      · simp [hyx, hy, hcx y hyx hy.1 hy.2.1 hy.2.2]) (by
      intro k
      have h1 := hc.2 x k
      rw [split] at h1
      refine Eq.trans ?_ h1
      simp only [add_mul, Finset.sum_add_distrib]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
        ← Finset.add_sum_erase _ (fun y => (if y = a then c s(x, x) else 0) * p y k)
          (Finset.mem_univ x),
        ← Finset.add_sum_erase _ (fun y => (if y = b then c s(x, x) else 0) * p y k)
          (Finset.mem_univ x), hpt _ a hxa.symm, hpt _ b hxb.symm]
      have : ∑ y ∈ Finset.univ.erase x, (if y = x then 0 else c s(x, y)) * p y k =
          ∑ y ∈ Finset.univ.erase x, c s(x, y) * p y k :=
        Finset.sum_congr rfl fun y hy => by simp [Finset.ne_of_mem_erase hy]
      rw [this]
      simp [hxa, hxb]
      ring)
  have ha := congrFun hrow a
  have hb := congrFun hrow b
  have hz := congrFun hrow z
  simp [hxa.symm, hab] at ha
  simp [hxb.symm, hab.symm] at hb
  simp [hxz.symm, haz.symm, hbz.symm] at hz
  set s := c s(x, a) with hs
  have hsx : c s(x, x) = - s := by linarith
  have hsb : c s(x, b) = s := by linarith
  let c' : Sym2 V → ℚ := fun e => if x ∈ e then 0 else
    c e + if e = s(a, b) ∨ e = s(a, a) ∨ e = s(b, b) then s else 0
  have hc' : c' = 0 := by
    refine hp _ h c' ⟨?_, ?_⟩
    · intro e he
      simp only [c'] at he
      split_ifs at he with h1 h2
      · exact absurd rfl he
      · rcases h2 with h2 | h2 | h2
        · exact Or.inl (Or.inl h2)
        · right; simp [h2]
        · right; simp [h2]
      · rw [add_zero] at he
        rcases hc.1 e he with (h | h) | h
        · exact Or.inl (Or.inr h)
        · obtain ⟨y, -, rfl⟩ := mem_star.1 h
          exact absurd (by simp) h1
        · exact Or.inr h
    · intro i k
      by_cases hi : i = x
      · subst hi; simp [c']
      · have h1 := hc.2 i k
        rw [split] at h1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
        have h2 : c' s(i, x) = 0 := by simp [c']
        rw [h2, zero_mul, zero_add]
        have h3 : ∀ y ∈ Finset.univ.erase x, c' s(i, y) * p y k = c s(i, y) * p y k +
            ((if y = a then (if i = a ∨ i = b then s else 0) else 0) * p y k +
             (if y = b then (if i = a ∨ i = b then s else 0) else 0) * p y k) := by
          intro y hy
          have hyx := Finset.ne_of_mem_erase hy
          have : x ∉ s(i, y) := by simp [Ne.symm hi, Ne.symm hyx]
          simp only [c', this, ite_false]
          by_cases hya : y = a
          · subst hya
            by_cases hia : i = y
            · subst hia; simp [hab]; ring
            · by_cases hib : i = b
              · subst hib; simp [hab, hab.symm]; ring
              · simp [hia, hib, hab]
          · by_cases hyb : y = b
            · subst hyb
              by_cases hia : i = a
              · subst hia; simp [hab, hab.symm]; ring
              · by_cases hib : i = y
                · subst hib; simp [hab, hab.symm]; ring
                · simp [hia, hib, hab, hab.symm]
            · simp [hya, hyb]
        refine Eq.trans ?_ h1
        rw [Finset.sum_congr rfl h3, Finset.sum_add_distrib, Finset.sum_add_distrib,
          hpt _ a hxa.symm, hpt _ b hxb.symm]
        have h4 : c s(i, x) = if i = a ∨ i = b then s else 0 := by
          rw [Sym2.eq_swap]
          by_cases hia : i = a
          · simp [hia, hs]
          · by_cases hib : i = b
            · simp [hib, hsb]
            · by_cases hiz : i = z
              · simp [hiz, haz.symm, hbz.symm, hz]
              · simp [hia, hib, hcx i hi hia hib hiz]
        rw [h4]; ring
  have hs0 : s = 0 := by
    have h1 := congrFun hc' s(a, b)
    have h2 : x ∉ s(a, b) := by simp [hxa, hxb]
    have h3 : c s(a, b) = 0 := by
      by_contra hne
      rcases hc.1 _ hne with (h | h) | h
      · exact habF h
      · obtain ⟨y, -, h⟩ := mem_star.1 h
        exact h2 (h ▸ by simp)
      · exact hab (by simpa using h)
    simp only [c', h2, ite_false, h3, true_or, ite_true, zero_add] at h1
    exact h1
  ext e
  by_cases hxe : x ∈ e
  · obtain ⟨y, rfl⟩ := hxe
    change c s(x, y) = 0
    by_cases h1 : y = x
    · rw [h1, hsx, hs0, neg_zero]
    by_cases h2 : y = a
    · rw [h2, ← hs, hs0]
    by_cases h3 : y = b
    · rw [h3, hsb, hs0]
    by_cases h4 : y = z
    · rw [h4, hz]
    · exact hcx y h1 h2 h3 h4
  · have := congrFun hc' e
    simpa [c', hxe, hs0] using this

end Generic

end Swarm
