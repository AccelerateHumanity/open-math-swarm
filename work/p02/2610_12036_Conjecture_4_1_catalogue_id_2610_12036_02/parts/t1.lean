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
    · subst hbx; rw [Sym2.eq_swap] at hfe ⊢; exact aux a ha hab hfe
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
    simp only [Set.mem_diff]
    exact ⟨fun h => h.1, fun h => ⟨h, fun h' => hF' e h (by simpa using h')⟩⟩
  have h2 : (SimpleGraph.fromEdgeSet (Sym2.map σ '' F)).edgeSet = Sym2.map σ '' F := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_diff]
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
  have h1 : (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).edgeFinset = F := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_diff]
    exact ⟨fun h => h.1, fun h => ⟨h, fun h' => (hF h).1 (by simpa using h')⟩⟩
  rw [h1] at h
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
    rw [← Equiv.symm_apply_eq] at hav
    rw [← hav]; simp [σ]
  exact this ▸ ha

end Symm

end Swarm
