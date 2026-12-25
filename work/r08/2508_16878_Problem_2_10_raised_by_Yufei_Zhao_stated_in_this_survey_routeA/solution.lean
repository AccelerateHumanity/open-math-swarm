import Mathlib

namespace Swarm

open SimpleGraph

/-- The number of edges `e(H)` of a graph `H`. -/
noncomputable def numEdges {V : Type*} (H : SimpleGraph V) : ℕ := H.edgeSet.ncard

/-- The set of edges of `H` crossing the bipartition `(T, Tᶜ)` of the vertex set. -/
def cutEdges {V : Type*} (H : SimpleGraph V) (T : Set V) : Set (Sym2 V) :=
  {e | e ∈ H.edgeSet ∧ ∃ a ∈ T, ∃ b ∉ T, e = s(a, b)}

/-- The number of edges of `H` crossing the bipartition `(T, Tᶜ)`. -/
noncomputable def cutSize {V : Type*} (H : SimpleGraph V) (T : Set V) : ℕ :=
  (cutEdges H T).ncard

/-- `maxcut(H)`: the maximum number of edges of `H` crossing a bipartition of its vertex set. -/
noncomputable def maxCut {V : Type*} (H : SimpleGraph V) : ℕ := ⨆ T : Set V, cutSize H T

/-- The max-cut density `maxcut(H) / e(H)`, as a real number. -/
noncomputable def maxCutDensity {V : Type*} (H : SimpleGraph V) : ℝ :=
  (maxCut H : ℝ) / (numEdges H : ℝ)

open Classical in
/-- Problem 2.10 of the survey "Polynomial Property Testing" (arXiv:2508.16878),
raised by Yufei Zhao, read literally: for every `ε > 0` there is `M > 0` such that, for an
`n`-vertex graph `G` with `e(G) ≥ M n` and a uniformly random subset `S ⊆ V(G)` (each vertex kept
independently with probability `1/2`, i.e. `S` uniform among the `2^n` subsets), with high
probability (probability `→ 1` as `n → ∞`, uniformly in `G`),
`|maxcut(G[S])/e(G[S]) - maxcut(G)/e(G)| ≤ ε`.
To be generous to the conjecture, a sample `S` only counts as bad if `G[S]` has at least one edge
(so the undefined ratio `0/0` is never counted against it). -/
def Statement : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ G : SimpleGraph (Fin n), M * n ≤ (numEdges G : ℝ) →
      ((Finset.univ.filter (fun S : Finset (Fin n) =>
          0 < numEdges (G.induce (S : Set (Fin n))) ∧
          ε < |maxCutDensity (G.induce (S : Set (Fin n))) - maxCutDensity G|)).card : ℝ)
        ≤ δ * 2 ^ n

section general

variable {V : Type*}

lemma cutSize_le [Finite V] (H : SimpleGraph V) (T : Set V) : cutSize H T ≤ numEdges H :=
  Set.ncard_le_ncard (fun _ he => he.1) (Set.toFinite _)

lemma le_maxCut [Finite V] (H : SimpleGraph V) (T : Set V) : cutSize H T ≤ maxCut H :=
  le_ciSup (f := fun T => cutSize H T)
    ⟨numEdges H, by rintro _ ⟨T', rfl⟩; exact cutSize_le H T'⟩ T

lemma maxCut_le (H : SimpleGraph V) (c : ℕ) (h : ∀ T, cutSize H T ≤ c) : maxCut H ≤ c :=
  ciSup_le h

lemma not_mem_cut (H : SimpleGraph V) (T : Set V) (x y : V) (hxy : x ∈ T ↔ y ∈ T) :
    s(x, y) ∉ cutEdges H T := by
  rintro ⟨_, a, ha, b, hb, h⟩
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hb (hxy.1 ha)
  · exact hb (hxy.2 ha)

/-- A graph containing a triangle has `maxcut(H) + 1 ≤ e(H)`. -/
lemma maxCut_triangle [Finite V] (H : SimpleGraph V) (x y z : V) (hxy : H.Adj x y)
    (hxz : H.Adj x z) (hyz : H.Adj y z) : maxCut H + 1 ≤ numEdges H := by
  have key : ∀ T, ∃ f ∈ H.edgeSet, f ∉ cutEdges H T := by
    intro T
    by_cases h1 : (x ∈ T ↔ y ∈ T)
    · exact ⟨s(x, y), hxy, not_mem_cut H T x y h1⟩
    by_cases h2 : (x ∈ T ↔ z ∈ T)
    · exact ⟨s(x, z), hxz, not_mem_cut H T x z h2⟩
    · exact ⟨s(y, z), hyz, not_mem_cut H T y z (by tauto)⟩
  have hpos : 0 < numEdges H := (Set.ncard_pos (Set.toFinite _)).2 ⟨s(x, y), hxy⟩
  have : maxCut H ≤ numEdges H - 1 := by
    apply maxCut_le
    intro T
    obtain ⟨f, hf, hfc⟩ := key T
    have hsub : cutEdges H T ⊆ H.edgeSet \ {f} := fun e he =>
      ⟨he.1, fun h => hfc (by rw [Set.mem_singleton_iff.1 h] at he; exact he)⟩
    calc cutSize H T ≤ (H.edgeSet \ {f}).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = numEdges H - 1 := Set.ncard_sdiff_singleton_of_mem hf
  omega

end general

/-- Adjacency of the counterexample on `Fin N`: vertices `< k` are hubs, `k, k+1, k+2` form a
triangle, vertices `≥ k+3` are leaves; every hub is joined to every leaf. -/
def hubAdj (k : ℕ) {N : ℕ} (u v : Fin N) : Prop :=
  (u.val < k ∧ k + 3 ≤ v.val) ∨ (v.val < k ∧ k + 3 ≤ u.val) ∨
  (u ≠ v ∧ k ≤ u.val ∧ u.val < k + 3 ∧ k ≤ v.val ∧ v.val < k + 3)

/-- The counterexample graph: `K_{k, N-k-3}` plus a disjoint triangle. -/
def hubGraph (k N : ℕ) : SimpleGraph (Fin N) where
  Adj u v := hubAdj k u v
  symm := ⟨fun u v h => by
    rcases h with h | h | ⟨h1, h2, h3, h4, h5⟩
    exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr ⟨h1.symm, h4, h5, h2, h3⟩)]⟩
  loopless := ⟨fun u h => by
    rcases h with h | h | h
    · omega
    · omega
    · exact h.1 rfl⟩

/-- The three triangle edges. -/
def triSet (k L : ℕ) : Set (Sym2 (Fin (L + k + 3))) :=
  {s(⟨k, by omega⟩, ⟨k + 1, by omega⟩), s(⟨k, by omega⟩, ⟨k + 2, by omega⟩),
    s(⟨k + 1, by omega⟩, ⟨k + 2, by omega⟩)}

lemma triSet_ncard (k L : ℕ) : (triSet k L).ncard ≤ 3 := by
  unfold triSet
  refine (Set.ncard_insert_le _ _).trans ?_
  have := Set.ncard_insert_le (s(⟨k, by omega⟩, ⟨k + 2, by omega⟩) : Sym2 (Fin (L + k + 3)))
    {s(⟨k + 1, by omega⟩, ⟨k + 2, by omega⟩)}
  rw [Set.ncard_singleton] at this
  omega

lemma tri_mem (k L : ℕ) (u v : Fin (L + k + 3)) (huv : u ≠ v) (hu1 : k ≤ u.val)
    (hu2 : u.val < k + 3) (hv1 : k ≤ v.val) (hv2 : v.val < k + 3) : s(u, v) ∈ triSet k L := by
  have hu : u = ⟨k, by omega⟩ ∨ u = ⟨k + 1, by omega⟩ ∨ u = ⟨k + 2, by omega⟩ := by
    rcases (by omega : u.val = k ∨ u.val = k + 1 ∨ u.val = k + 2) with h | h | h
    exacts [Or.inl (Fin.ext h), Or.inr (Or.inl (Fin.ext h)), Or.inr (Or.inr (Fin.ext h))]
  have hv : v = ⟨k, by omega⟩ ∨ v = ⟨k + 1, by omega⟩ ∨ v = ⟨k + 2, by omega⟩ := by
    rcases (by omega : v.val = k ∨ v.val = k + 1 ∨ v.val = k + 2) with h | h | h
    exacts [Or.inl (Fin.ext h), Or.inr (Or.inl (Fin.ext h)), Or.inr (Or.inr (Fin.ext h))]
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> rw [hu, hv] at huv ⊢ <;>
    simp [triSet, Sym2.eq_swap] at huv ⊢

/-- The set of hubs. -/
def hubs (k N : ℕ) : Set (Fin N) := {v | v.val < k}

lemma edges_le (k L : ℕ) :
    numEdges (hubGraph k (L + k + 3)) ≤ cutSize (hubGraph k (L + k + 3)) (hubs k _) + 3 := by
  have hsub : (hubGraph k (L + k + 3)).edgeSet ⊆
      cutEdges (hubGraph k (L + k + 3)) (hubs k _) ∪ triSet k L := by
    intro e he
    induction e using Sym2.ind with
    | h u v =>
      have he' := he
      rw [SimpleGraph.mem_edgeSet] at he'
      rcases he' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h0, h1, h2, h3, h4⟩
      · exact Or.inl ⟨he, u, h1, v, by show ¬ (v.val < k); omega, rfl⟩
      · exact Or.inl ⟨he, v, h1, u, by show ¬ (u.val < k); omega, Sym2.eq_swap⟩
      · exact Or.inr (tri_mem k L u v h0 h1 h2 h3 h4)
  calc numEdges (hubGraph k (L + k + 3))
      ≤ (cutEdges (hubGraph k (L + k + 3)) (hubs k _) ∪ triSet k L).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ cutSize (hubGraph k (L + k + 3)) (hubs k _) + (triSet k L).ncard := Set.ncard_union_le _ _
    _ ≤ _ := by have := triSet_ncard k L; unfold cutSize; omega

lemma cut_ge (k L : ℕ) : k * L ≤ cutSize (hubGraph k (L + k + 3)) (hubs k _) := by
  let f : Fin k × Fin L → Sym2 (Fin (L + k + 3)) := fun p =>
    s(⟨p.1.val, by omega⟩, ⟨p.2.val + k + 3, by omega⟩)
  have hf : Function.Injective f := by
    intro p q hpq
    simp only [f, Sym2.eq_iff, Fin.mk.injEq] at hpq
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))
    · omega
  have hrange : Set.range f ⊆ cutEdges (hubGraph k (L + k + 3)) (hubs k _) := by
    rintro _ ⟨p, rfl⟩
    refine ⟨?_, ⟨p.1.val, by omega⟩, ?_, ⟨p.2.val + k + 3, by omega⟩, ?_, rfl⟩
    · rw [SimpleGraph.mem_edgeSet]
      exact Or.inl ⟨p.1.isLt, by simp⟩
    · show p.1.val < k
      exact p.1.isLt
    · show ¬ (p.2.val + k + 3 < k)
      omega
  have := Set.ncard_le_ncard hrange (Set.toFinite _)
  rw [Set.ncard_range_of_injective hf] at this
  simpa [cutSize, Nat.card_prod] using this

/-- In the induced subgraph on a set `S` with no hub containing the triangle,
`maxcut + 1 ≤ e ≤ 3`. -/
lemma induced_facts (k L : ℕ) (S : Finset (Fin (L + k + 3))) (hS : ∀ v ∈ S, k ≤ v.val)
    (h0 : (⟨k, by omega⟩ : Fin (L + k + 3)) ∈ S) (h1 : (⟨k + 1, by omega⟩ : Fin (L + k + 3)) ∈ S)
    (h2 : (⟨k + 2, by omega⟩ : Fin (L + k + 3)) ∈ S) :
    maxCut ((hubGraph k (L + k + 3)).induce (S : Set (Fin (L + k + 3)))) + 1 ≤
      numEdges ((hubGraph k (L + k + 3)).induce (S : Set (Fin (L + k + 3)))) ∧
    numEdges ((hubGraph k (L + k + 3)).induce (S : Set (Fin (L + k + 3)))) ≤ 3 := by
  set H := (hubGraph k (L + k + 3)).induce (S : Set (Fin (L + k + 3))) with hH
  constructor
  · have a01 : H.Adj ⟨_, h0⟩ ⟨_, h1⟩ := by
      show hubAdj k _ _
      refine Or.inr (Or.inr ⟨?_, ?_, ?_, ?_, ?_⟩) <;> simp [Fin.ext_iff]
    have a02 : H.Adj ⟨_, h0⟩ ⟨_, h2⟩ := by
      show hubAdj k _ _
      refine Or.inr (Or.inr ⟨?_, ?_, ?_, ?_, ?_⟩) <;> simp [Fin.ext_iff]
    have a12 : H.Adj ⟨_, h1⟩ ⟨_, h2⟩ := by
      show hubAdj k _ _
      refine Or.inr (Or.inr ⟨?_, ?_, ?_, ?_, ?_⟩) <;> simp [Fin.ext_iff]
    exact maxCut_triangle H _ _ _ a01 a02 a12
  · have hinj : Function.Injective
        (Sym2.map (fun x : (S : Set (Fin (L + k + 3))) => (x : Fin (L + k + 3)))) :=
      Sym2.map.injective Subtype.val_injective
    have himg : Sym2.map (fun x : (S : Set (Fin (L + k + 3))) => (x : Fin (L + k + 3))) ''
        H.edgeSet ⊆ triSet k L := by
      rintro _ ⟨e, he, rfl⟩
      induction e using Sym2.ind with
      | h u v =>
        rw [SimpleGraph.mem_edgeSet] at he
        have he' : hubAdj k u.1 v.1 := he
        have hu := hS u.1 u.2
        have hv := hS v.1 v.2
        rw [Sym2.map_mk]
        rcases he' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h0, h1, h2, h3, h4⟩
        · omega
        · omega
        · exact tri_mem k L u.1 v.1 h0 h1 h2 h3 h4
    have := Set.ncard_le_ncard himg (Set.toFinite _)
    rw [Set.ncard_image_of_injective _ hinj] at this
    exact this.trans (triSet_ncard k L)

lemma count_bad (k L : ℕ) (P : Finset (Fin (L + k + 3)) → Prop) [DecidablePred P]
    (hP : ∀ S : Finset (Fin (L + k + 3)), (∀ v ∈ S, k ≤ v.val) →
      (⟨k, by omega⟩ : Fin (L + k + 3)) ∈ S → (⟨k + 1, by omega⟩ : Fin (L + k + 3)) ∈ S →
      (⟨k + 2, by omega⟩ : Fin (L + k + 3)) ∈ S → P S) :
    2 ^ L ≤ (Finset.univ.filter P).card := by
  let e : Fin L ↪ Fin (L + k + 3) :=
    ⟨fun j => ⟨j.val + k + 3, by omega⟩, fun a b h => by
      simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)⟩
  let tri : Finset (Fin (L + k + 3)) := {⟨k, by omega⟩, ⟨k + 1, by omega⟩, ⟨k + 2, by omega⟩}
  have htri : ∀ x ∈ tri, k ≤ x.val ∧ x.val < k + 3 := by
    intro x hx
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp
  have hU : ∀ (U : Finset (Fin L)), ∀ x ∈ U.map e, k + 3 ≤ x.val := by
    intro U x hx
    rw [Finset.mem_map] at hx
    obtain ⟨j, _, rfl⟩ := hx
    show k + 3 ≤ j.val + k + 3
    omega
  have hcard : (Finset.univ : Finset (Finset (Fin L))).card = 2 ^ L := by
    simp [Finset.card_univ, Fintype.card_finset]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun U => U.map e ∪ tri)
  · intro U _
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    apply hP
    · intro v hv
      rcases Finset.mem_union.1 hv with hv | hv
      · have := hU U v hv; omega
      · exact (htri v hv).1
    all_goals simp [tri]
  · intro U _ U' _ hUU
    have hUU' : U.map e ∪ tri = U'.map e ∪ tri := hUU
    have : U.map e = U'.map e := by
      ext x
      constructor
      · intro hx
        have hx' : x ∈ U'.map e ∪ tri := hUU' ▸ Finset.mem_union_left _ hx
        rcases Finset.mem_union.1 hx' with h | h
        · exact h
        · have := hU U x hx; have := htri x h; omega
      · intro hx
        have hx' : x ∈ U.map e ∪ tri := hUU' ▸ Finset.mem_union_left _ hx
        rcases Finset.mem_union.1 hx' with h | h
        · exact h
        · have := hU U' x hx; have := htri x h; omega
    exact Finset.map_inj.1 this

/-- The literal statement is false: `K_{k, n-k-3}` plus a disjoint triangle, with `k = ⌈M⌉ + 1`,
has `e(G) ≥ M n` and max-cut density close to `1`, but with probability at least `2^{-(k+3)}`
(no hub and all three triangle vertices are sampled) `G[S]` is a triangle plus isolated vertices,
of max-cut density `2/3`. -/
theorem solution : ¬ Statement := by
  classical
  intro h
  obtain ⟨M, hM, hM'⟩ := h (1 / 5) (by norm_num)
  set k := ⌈M⌉₊ + 1 with hk
  obtain ⟨n₀, hn₀⟩ := hM' (1 / 2 ^ (k + 4)) (by positivity)
  set L := n₀ + (k + 3) * (k + 3) + 40 with hL
  have hcut := cut_ge k L
  have hedge := edges_le k L
  set G := hubGraph k (L + k + 3) with hG
  have hcutle := cutSize_le G (hubs k _)
  have hmc := le_maxCut G (hubs k _)
  have hk1 : 1 ≤ k := by omega
  have hkL : 40 ≤ k * L := by nlinarith
  have hMk : M ≤ (k : ℝ) - 1 := by
    have := Nat.le_ceil M
    rw [hk]; push_cast; linarith
  have hkk : ((k : ℝ)) * (k + 3) ≤ L := by
    have : k * (k + 3) ≤ L := by rw [hL]; nlinarith
    exact_mod_cast this
  have hEdges : M * ((L + k + 3 : ℕ) : ℝ) ≤ (numEdges G : ℝ) := by
    have h1 : (k : ℝ) * L ≤ numEdges G := by exact_mod_cast hcut.trans hcutle
    have h2 : M * ((L + k + 3 : ℕ) : ℝ) ≤ ((k : ℝ) - 1) * ((L + k + 3 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hMk (by positivity)
    push_cast at h2 ⊢
    nlinarith
  have hbound := hn₀ (L + k + 3) (by omega) G hEdges
  -- density of G is at least 11/12
  have hdG : (11 : ℝ) / 12 ≤ maxCutDensity G := by
    unfold maxCutDensity
    have he : (40 : ℝ) ≤ numEdges G := by exact_mod_cast hkL.trans (hcut.trans hcutle)
    have hc : (numEdges G : ℝ) ≤ maxCut G + 3 := by exact_mod_cast hedge.trans (by omega)
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcount := count_bad k L (fun S : Finset (Fin (L + k + 3)) =>
      0 < numEdges (G.induce (S : Set (Fin (L + k + 3)))) ∧
      1 / 5 < |maxCutDensity (G.induce (S : Set (Fin (L + k + 3)))) - maxCutDensity G|)
    (by
      intro S hS h0 h1 h2
      obtain ⟨hA, hB⟩ := induced_facts k L S hS h0 h1 h2
      rw [← hG] at hA hB
      refine ⟨by omega, ?_⟩
      have hdS : maxCutDensity (G.induce (S : Set (Fin (L + k + 3)))) ≤ 2 / 3 := by
        unfold maxCutDensity
        have hA' : (maxCut (G.induce (S : Set (Fin (L + k + 3)))) : ℝ) + 1 ≤
            numEdges (G.induce (S : Set (Fin (L + k + 3)))) := by exact_mod_cast hA
        have hB' : (numEdges (G.induce (S : Set (Fin (L + k + 3)))) : ℝ) ≤ 3 := by
          exact_mod_cast hB
        have hpos : (0 : ℝ) < numEdges (G.induce (S : Set (Fin (L + k + 3)))) := by
          have : (0 : ℝ) ≤ maxCut (G.induce (S : Set (Fin (L + k + 3)))) := by positivity
          linarith
        rw [div_le_iff₀ hpos]
        linarith
      have := neg_le_abs (maxCutDensity (G.induce (S : Set (Fin (L + k + 3)))) - maxCutDensity G)
      linarith)
  have hcount' : (2 : ℝ) ^ L ≤ ((Finset.univ.filter (fun S : Finset (Fin (L + k + 3)) =>
      0 < numEdges (G.induce (S : Set (Fin (L + k + 3)))) ∧
      1 / 5 < |maxCutDensity (G.induce (S : Set (Fin (L + k + 3)))) - maxCutDensity G|)).card : ℝ) := by
    exact_mod_cast hcount
  have heq : (1 : ℝ) / 2 ^ (k + 4) * 2 ^ (L + k + 3) = 2 ^ L / 2 := by
    rw [show L + k + 3 = L + (k + 4) - 1 by omega]
    field_simp
    rw [← pow_add, ← pow_succ]
    congr 1
    omega
  have hpos : (0 : ℝ) < 2 ^ L := by positivity
  have := hcount'.trans hbound
  rw [heq] at this
  linarith

end Swarm
