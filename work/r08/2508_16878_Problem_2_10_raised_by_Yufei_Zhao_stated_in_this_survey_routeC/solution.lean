import Mathlib

namespace Swarm

open Classical

/-- The number of edges `e(H)` of a simple graph `H` (on a finite vertex type). -/
noncomputable def numEdges {V : Type*} (H : SimpleGraph V) : ℕ := H.edgeSet.ncard

/-- The number of edges of `H` crossing the bipartition `(A, Aᶜ)` of its vertex set. -/
noncomputable def cutSize {V : Type*} (H : SimpleGraph V) (A : Set V) : ℕ :=
  {e | e ∈ H.edgeSet ∧ ∃ u v, e = s(u, v) ∧ u ∈ A ∧ v ∉ A}.ncard

/-- `maxcut(H)`: the maximum number of edges of `H` crossing a bipartition of its vertices. -/
noncomputable def maxCut {V : Type*} (H : SimpleGraph V) : ℕ := ⨆ A : Set V, cutSize H A

/-- The max-cut density `maxcut(H) / e(H)` (equal to `0` when `H` has no edges). -/
noncomputable def cutDensity {V : Type*} (H : SimpleGraph V) : ℝ :=
  (maxCut H : ℝ) / (numEdges H : ℝ)

/-- Problem 2.10 of the survey "Polynomial Property Testing" (arXiv:2508.16878), raised by
Yufei Zhao: for every `ε > 0` there is `M = M(ε) > 0` such that, if `G` is an `n`-vertex graph
with `e(G) ≥ M n` and `S` is a random subset of `V(G)` containing each vertex independently with
probability `1/2`, then with high probability (i.e. with probability tending to `1` as `n → ∞`)
`|maxcut(G[S])/e(G[S]) - maxcut(G)/e(G)| ≤ ε`.
Including each vertex independently with probability `1/2` is the uniform distribution on the
`2^n` subsets, so the probability of the failure event is (number of bad `S`) / `2^n`. -/
def Statement : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), N ≤ Fintype.card V →
      M * (Fintype.card V : ℝ) ≤ (numEdges G : ℝ) →
      ((Finset.univ.filter (fun S : Finset V =>
          ε < |cutDensity (G.induce (S : Set V)) - cutDensity G|)).card : ℝ)
        / 2 ^ Fintype.card V ≤ δ

/-! ## The counterexample: `K_{k,m}` plus a disjoint triangle.
With probability `2^{-(k+3)}` (independent of `m`), `S` misses all `k` hubs and contains the
triangle, so `G[S]` is a triangle plus isolated vertices (density `2/3`), whereas `G` has
density `≥ 11/12`. -/

/-- vertex type: `k` hubs, `m` leaves, `3` triangle vertices -/
abbrev VT (k m : ℕ) := Fin k ⊕ (Fin m ⊕ Fin 3)

/-- hub predicate -/
def isHub {k m : ℕ} : VT k m → Prop
  | Sum.inl _ => True
  | _ => False

/-- leaf predicate -/
def isLeaf {k m : ℕ} : VT k m → Prop
  | Sum.inr (Sum.inl _) => True
  | _ => False

/-- triangle predicate -/
def isTri {k m : ℕ} : VT k m → Prop
  | Sum.inr (Sum.inr _) => True
  | _ => False

/-- the graph `K_{k,m} ⊔ K_3` -/
def GG (k m : ℕ) : SimpleGraph (VT k m) :=
  SimpleGraph.fromRel (fun a b => (isHub a ∧ isLeaf b) ∨ (isTri a ∧ isTri b))

lemma card_VT (k m : ℕ) : Fintype.card (VT k m) = k + m + 3 := by
  simp [Fintype.card_sum]; ring

lemma numEdges_GG_ge (k m : ℕ) : k * m ≤ numEdges (GG k m) := by
  let f : Fin k × Fin m → Sym2 (VT k m) := fun p => s(Sum.inl p.1, Sum.inr (Sum.inl p.2))
  have hf : f.Injective := by
    intro p q h
    simp only [f, Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp at h1 h2; exact Prod.ext h1 h2
    · simp at h1
  have hsub : f '' Set.univ ⊆ (GG k m).edgeSet := by
    rintro _ ⟨p, -, rfl⟩
    simp [f, GG, SimpleGraph.fromRel_adj, isHub, isLeaf]
  have h1 : (f '' Set.univ).ncard = k * m := by
    rw [Set.ncard_image_of_injective _ hf, Set.ncard_univ]; simp
  unfold numEdges
  rw [← h1]
  exact Set.ncard_le_ncard hsub

lemma maxCut_ge_cut {V : Type*} [Finite V] (H : SimpleGraph V) (A : Set V) :
    cutSize H A ≤ maxCut H :=
  le_ciSup (Set.finite_range _).bddAbove A

lemma maxCut_GG (k m : ℕ) : numEdges (GG k m) ≤ maxCut (GG k m) + 1 := by
  let A : Set (VT k m) := {v | isHub v} ∪ {Sum.inr (Sum.inr 0)}
  let x : Sym2 (VT k m) := s(Sum.inr (Sum.inr 1), Sum.inr (Sum.inr 2))
  have hx : x ∈ (GG k m).edgeSet := by
    simp [x, GG, SimpleGraph.fromRel_adj, isTri]
  have hsub : (GG k m).edgeSet \ {x} ⊆
      {e | e ∈ (GG k m).edgeSet ∧ ∃ u v, e = s(u, v) ∧ u ∈ A ∧ v ∉ A} := by
    intro e he
    obtain ⟨he1, he2⟩ := he
    refine ⟨he1, ?_⟩
    induction e using Sym2.ind with
    | h a b =>
      have hab : (GG k m).Adj a b := he1
      simp only [GG, SimpleGraph.fromRel_adj] at hab
      obtain ⟨hne, hr⟩ := hab
      rcases a with a | a | a <;> rcases b with b | b | b <;>
        simp [isHub, isLeaf, isTri] at hr
      · exact ⟨Sum.inl a, Sum.inr (Sum.inl b), rfl, by simp [A, isHub], by simp [A, isHub]⟩
      · exact ⟨Sum.inl b, Sum.inr (Sum.inl a), Sym2.eq_swap, by simp [A, isHub],
          by simp [A, isHub]⟩
      · simp only [Set.mem_singleton_iff, x] at he2
        fin_cases a <;> fin_cases b <;> simp at hne he2
        all_goals first
          | exact ⟨Sum.inr (Sum.inr 0), Sum.inr (Sum.inr 1), rfl, by simp [A], by simp [A, isHub]⟩
          | exact ⟨Sum.inr (Sum.inr 0), Sum.inr (Sum.inr 2), rfl, by simp [A], by simp [A, isHub]⟩
          | exact ⟨Sum.inr (Sum.inr 0), Sum.inr (Sum.inr 1), Sym2.eq_swap, by simp [A],
              by simp [A, isHub]⟩
          | exact ⟨Sum.inr (Sum.inr 0), Sum.inr (Sum.inr 2), Sym2.eq_swap, by simp [A],
              by simp [A, isHub]⟩
  have h1 := Set.ncard_sdiff_singleton_add_one hx
  have h2 := Set.ncard_le_ncard hsub
  have h3 := maxCut_ge_cut (GG k m) A
  unfold numEdges
  unfold cutSize at h3
  omega

/-- an edge between two vertices on the same side is not cut -/
lemma not_cut {V : Type*} (H : SimpleGraph V) (A : Set V) (p q : V) (hpq : p ∈ A ↔ q ∈ A) :
    s(p, q) ∉ {e | e ∈ H.edgeSet ∧ ∃ u v, e = s(u, v) ∧ u ∈ A ∧ v ∉ A} := by
  rintro ⟨-, u, v, he, hu, hv⟩
  rw [Sym2.eq_iff] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hv (hpq.mp hu)
  · exact hv (hpq.mpr hu)

lemma induced_bounds (k m : ℕ) (S : Finset (VT k m))
    (hhub : ∀ i : Fin k, Sum.inl i ∉ S) (htri : ∀ i : Fin 3, Sum.inr (Sum.inr i) ∈ S) :
    numEdges ((GG k m).induce (S : Set (VT k m))) = 3 ∧
      maxCut ((GG k m).induce (S : Set (VT k m))) ≤ 2 := by
  set H := (GG k m).induce (S : Set (VT k m))
  let t : Fin 3 → (S : Set (VT k m)) := fun i => ⟨Sum.inr (Sum.inr i), htri i⟩
  have ht : ∀ i j, t i = t j ↔ i = j := by
    intro i j; constructor
    · intro h; have := congrArg Subtype.val h; simpa [t] using this
    · rintro rfl; rfl
  have hE : H.edgeSet = {s(t 0, t 1), s(t 0, t 2), s(t 1, t 2)} := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeSet]
      change (GG k m).Adj a.1 b.1 ↔ _
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := b
      simp only [GG, SimpleGraph.fromRel_adj]
      rcases a with a | a | a
      · exact absurd ha (hhub a)
      rcases b with b | b | b
      · exact absurd hb (hhub b)
      · simp [isHub, isLeaf, isTri, Sym2.eq_iff, t]
      · simp [isHub, isLeaf, isTri, Sym2.eq_iff, t]
      rcases b with b | b | b
      · exact absurd hb (hhub b)
      · simp [isHub, isLeaf, isTri, Sym2.eq_iff, t]
      · simp only [isHub, isLeaf, isTri, Set.mem_insert_iff, Set.mem_singleton_iff,
          Sym2.eq_iff, t, Subtype.mk.injEq, Sum.inr.injEq, ne_eq]
        fin_cases a <;> fin_cases b <;> simp
  have hd01 : s(t 0, t 1) ≠ s(t 0, t 2) := by simp [Sym2.eq_iff, ht]
  have hd02 : s(t 0, t 1) ≠ s(t 1, t 2) := by simp [Sym2.eq_iff, ht]
  have hd12 : s(t 0, t 2) ≠ s(t 1, t 2) := by simp [Sym2.eq_iff, ht]
  have h3 : H.edgeSet.ncard = 3 := by
    rw [hE]; exact Set.ncard_eq_three.mpr ⟨_, _, _, hd01, hd02, hd12, rfl⟩
  refine ⟨h3, ?_⟩
  unfold maxCut
  apply ciSup_le
  intro A
  unfold cutSize
  set C := {e | e ∈ H.edgeSet ∧ ∃ u v, e = s(u, v) ∧ u ∈ A ∧ v ∉ A}
  have hCE : C ⊆ H.edgeSet := fun e he => he.1
  -- some triangle edge is not cut
  obtain ⟨w, hwE, hwC⟩ : ∃ w ∈ H.edgeSet, w ∉ C := by
    by_cases h0 : t 0 ∈ A <;> by_cases h1 : t 1 ∈ A <;> by_cases h2 : t 2 ∈ A
    all_goals first
      | exact ⟨_, by rw [hE]; simp, not_cut H A (t 0) (t 1) (by tauto)⟩
      | exact ⟨_, by rw [hE]; simp, not_cut H A (t 0) (t 2) (by tauto)⟩
      | exact ⟨_, by rw [hE]; simp, not_cut H A (t 1) (t 2) (by tauto)⟩
  have hsub : C ⊆ H.edgeSet \ {w} := fun e he =>
    ⟨hCE he, fun h => hwC (by rw [Set.mem_singleton_iff] at h; rw [← h]; exact he)⟩
  have e1 := Set.ncard_sdiff_singleton_add_one hwE
  have e2 := Set.ncard_le_ncard hsub
  omega

/-- leaf embedding -/
def leafEmb (k m : ℕ) : Fin m ↪ VT k m :=
  ⟨fun j => Sum.inr (Sum.inl j), fun a b h => by simpa using h⟩

/-- triangle embedding -/
def triEmb (k m : ℕ) : Fin 3 ↪ VT k m :=
  ⟨fun j => Sum.inr (Sum.inr j), fun a b h => by simpa using h⟩

@[simp] lemma leafEmb_apply (k m : ℕ) (j : Fin m) :
    leafEmb k m j = Sum.inr (Sum.inl j) := rfl

@[simp] lemma triEmb_apply (k m : ℕ) (j : Fin 3) :
    triEmb k m j = Sum.inr (Sum.inr j) := rfl

/-- the bad sets: no hub, all of the triangle, any set of leaves -/
def badSet (k m : ℕ) (T : Finset (Fin m)) : Finset (VT k m) :=
  T.map (leafEmb k m) ∪ Finset.univ.map (triEmb k m)

lemma badSet_inj (k m : ℕ) : Function.Injective (badSet k m) := by
  intro T T' h
  ext j
  have := congrArg (fun S => Sum.inr (Sum.inl j) ∈ S) h
  simpa [badSet] using this

lemma density_GG (k m : ℕ) (hk : 1 ≤ k) (hm : 12 ≤ m) :
    (11 : ℝ) / 12 ≤ cutDensity (GG k m) := by
  have h1 := numEdges_GG_ge k m
  have h2 := maxCut_GG k m
  have hkm : 12 ≤ k * m := le_trans (by omega) (Nat.mul_le_mul_right m hk)
  have he : (12 : ℝ) ≤ numEdges (GG k m) := by exact_mod_cast le_trans hkm h1
  have hc : (numEdges (GG k m) : ℝ) ≤ maxCut (GG k m) + 1 := by exact_mod_cast h2
  unfold cutDensity
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem solution : ¬ Statement := by
  intro h
  obtain ⟨M, hM, hδ⟩ := h (1 / 5) (by norm_num)
  set k := ⌈M⌉₊ + 1 with hk
  obtain ⟨N, hN⟩ := hδ (1 / 2 ^ (k + 4)) (by positivity)
  set m := N + 12 + ⌈M⌉₊ * (k + 3) with hm
  have hcard := card_VT k m
  have key := hN (VT k m) (GG k m) (by rw [hcard]; omega) (by
    rw [hcard]
    have h1 : ((k * m : ℕ) : ℝ) ≤ numEdges (GG k m) := by exact_mod_cast numEdges_GG_ge k m
    have hMc : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
    have hkR : (k : ℝ) = ⌈M⌉₊ + 1 := by rw [hk]; push_cast; ring
    have hmR : (m : ℝ) = N + 12 + ⌈M⌉₊ * (k + 3) := by rw [hm]; push_cast; ring
    push_cast at h1 ⊢
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hc0 : (0 : ℝ) ≤ ⌈M⌉₊ := Nat.cast_nonneg _
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have : M * (k + 3) ≤ ⌈M⌉₊ * (k + 3) := mul_le_mul_of_nonneg_right hMc (by linarith)
    nlinarith)
  -- lower bound on the number of bad sets
  have hdG := density_GG k m (by omega) (by omega)
  have hsub : (Finset.univ : Finset (Finset (Fin m))).image (badSet k m) ⊆
      Finset.univ.filter (fun S : Finset (VT k m) =>
        (1 / 5 : ℝ) < |cutDensity ((GG k m).induce (S : Set (VT k m))) - cutDensity (GG k m)|) := by
    intro S hS
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hS
    obtain ⟨T, rfl⟩ := hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨hE, hC⟩ := induced_bounds k m (badSet k m T)
      (by intro i; simp [badSet])
      (by intro i; simp [badSet])
    have hdS : cutDensity ((GG k m).induce ((badSet k m T : Finset (VT k m)) : Set (VT k m)))
        ≤ 2 / 3 := by
      unfold cutDensity
      rw [hE]
      have : (maxCut ((GG k m).induce ((badSet k m T : Finset (VT k m)) : Set (VT k m))) : ℝ)
          ≤ 2 := by exact_mod_cast hC
      push_cast
      linarith
    rw [abs_sub_comm]
    calc (1 / 5 : ℝ) < cutDensity (GG k m) -
          cutDensity ((GG k m).induce ((badSet k m T : Finset (VT k m)) : Set (VT k m))) := by
            linarith
      _ ≤ _ := le_abs_self _
  have hcardF : ((Finset.univ : Finset (Finset (Fin m))).image (badSet k m)).card = 2 ^ m := by
    rw [Finset.card_image_of_injective _ (badSet_inj k m), Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin]
  have hle := Finset.card_le_card hsub
  rw [hcardF] at hle
  have hleR := (Nat.cast_le (α := ℝ)).mpr hle
  push_cast at hleR
  rw [hcard] at key
  have hpos : (0 : ℝ) < 2 ^ (k + m + 3) := by positivity
  rw [div_le_iff₀ hpos] at key
  have : (2 : ℝ) ^ (k + m + 3) = 2 ^ m * 2 ^ (k + 3) := by rw [← pow_add]; ring_nf
  rw [this] at key
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have : (1 : ℝ) / 2 ^ (k + 4) * (2 ^ m * 2 ^ (k + 3)) = 2 ^ m / 2 := by
    rw [pow_succ]; field_simp
  rw [this] at key
  linarith

end Swarm
