import Mathlib

namespace Swarm

/-- `H` contains a Berge copy of `F`: the vertices of `F` are embedded in the vertex set of `H`, and distinct
edges of `F` are assigned distinct hyperedges of `H`, each containing the image of its edge. -/
def ContainsBerge {m n : ℕ} (F : SimpleGraph (Fin m)) (H : Finset (Finset (Fin n))) : Prop :=
  ∃ (f : Fin m ↪ Fin n) (φ : F.edgeSet → Finset (Fin n)), Function.Injective φ ∧
    ∀ e : F.edgeSet, φ e ∈ H ∧ ∀ v ∈ (e : Sym2 (Fin m)), f v ∈ φ e

/-- `ex_k(n, Berge-F)`: the largest number of hyperedges in a `k`-uniform hypergraph on `n` vertices that
contains no Berge copy of `F`. -/
noncomputable def exBerge {m : ℕ} (F : SimpleGraph (Fin m)) (k n : ℕ) : ℕ :=
  sSup {t | ∃ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = k) ∧ ¬ ContainsBerge F H ∧ H.card = t}

/-- `ex(n, K_k, F)`: the largest number of copies of `K_k` in an `F`-free graph on `n` vertices. -/
noncomputable def exClique {m : ℕ} (F : SimpleGraph (Fin m)) (k n : ℕ) : ℕ :=
  sSup {t | ∃ G : SimpleGraph (Fin n), F.Free G ∧ {s : Finset (Fin n) | G.IsNClique k s}.ncard = t}

/-- Conjecture 1.2 of D. Gerbner, On non-degenerate Berge-Turan problems, arXiv:2301.01137: if `k ≥ 3`,
`χ(F) > k` and `n` is sufficiently large, then `ex_k(n, Berge-F) = ex(n, K_k, F)`. -/
def Statement : Prop :=
  ∀ (m : ℕ) (F : SimpleGraph (Fin m)) (k : ℕ), 3 ≤ k → (k : ℕ∞) < F.chromaticNumber →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → exBerge F k n = exClique F k n

/-- Section 6 of the write-up: an `F`-free graph and one more `k`-set `h`, not a clique, such that adding any
single pair inside `h` creates no `F`, give a Berge-`F`-free hypergraph with one more hyperedge. -/
theorem lt_exBerge {m n k : ℕ} (F : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) (hG : F.Free G)
    (h : Finset (Fin n)) (hk : h.card = k) (hh : ¬ G.IsNClique k h)
    (hadd : ∀ x ∈ h, ∀ y ∈ h, x ≠ y → F.Free (G ⊔ SimpleGraph.edge x y)) :
    {s : Finset (Fin n) | G.IsNClique k s}.ncard + 1 ≤ exBerge F k n := by
  classical
  have hfin : {s : Finset (Fin n) | G.IsNClique k s}.Finite := Set.toFinite _
  set K : Finset (Finset (Fin n)) := hfin.toFinset with hK
  have hnot : h ∉ K := by simpa [hK] using hh
  apply le_csSup
  · refine ⟨2 ^ (2 ^ n), ?_⟩
    rintro t ⟨H, -, -, rfl⟩
    simpa using Finset.card_le_univ H
  · refine ⟨insert h K, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.1 he with rfl | he
      · exact hk
      · exact ((hfin.mem_toFinset).1 he).card_eq
    · rintro ⟨f, φ, hφ, hmem⟩
      -- every edge not assigned to `h` is an edge of `G`
      have key : ∀ a b (hab : F.Adj a b), φ ⟨s(a, b), hab⟩ ≠ h → G.Adj (f a) (f b) := by
        intro a b hab hne
        have h1 := hmem ⟨s(a, b), hab⟩
        have h2 : φ ⟨s(a, b), hab⟩ ∈ K := (Finset.mem_insert.1 h1.1).resolve_left hne
        have h3 := (hfin.mem_toFinset).1 h2
        exact h3.isClique (h1.2 a (by simp)) (h1.2 b (by simp)) (fun q => hab.ne (f.injective q))
      by_cases hex : ∃ a b, ∃ hab : F.Adj a b, φ ⟨s(a, b), hab⟩ = h
      · obtain ⟨a, b, hab, hab'⟩ := hex
        have h1 := (hmem ⟨s(a, b), hab⟩).2
        rw [hab'] at h1
        have hne : f a ≠ f b := fun q => hab.ne (f.injective q)
        refine hadd (f a) (h1 a (by simp)) (f b) (h1 b (by simp)) hne ?_
        refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
        intro c d hcd
        by_cases hc : φ ⟨s(c, d), hcd⟩ = h
        · have h2 := hφ (hc.trans hab'.symm)
          have h3 : s(c, d) = s(a, b) := congrArg Subtype.val h2
          right
          rw [SimpleGraph.edge_adj]
          rcases Sym2.eq_iff.1 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
          · exact ⟨Or.inr ⟨rfl, rfl⟩, hne.symm⟩
        · exact Or.inl (key c d hcd hc)
      · push_neg at hex
        exact hG ⟨⟨⟨f, fun {c d} hcd => key c d hcd (hex c d hcd)⟩, f.injective⟩⟩
    · rw [Finset.card_insert_of_notMem hnot, Set.ncard_eq_toFinset_card _ hfin]

/-- MISSING PART (Sections 1-5 of the write-up): the graph `F`, the lower bound construction and the exact
structure of the extremal graphs. -/
theorem structure_of_extremal : ∃ (m : ℕ) (F : SimpleGraph (Fin m)) (k : ℕ), 3 ≤ k ∧
    (k : ℕ∞) < F.chromaticNumber ∧ ∀ n₀ : ℕ, ∃ n, n₀ ≤ n ∧ ∃ (G : SimpleGraph (Fin n)) (h : Finset (Fin n)),
      F.Free G ∧ {s : Finset (Fin n) | G.IsNClique k s}.ncard = exClique F k n ∧ h.card = k ∧
      ¬ G.IsNClique k h ∧ ∀ x ∈ h, ∀ y ∈ h, x ≠ y → F.Free (G ⊔ SimpleGraph.edge x y) := by
  sorry

theorem solution : ¬ Statement := by
  intro hS
  obtain ⟨m, F, k, hk, hchi, hn⟩ := structure_of_extremal
  obtain ⟨n₀, h₀⟩ := hS m F k hk hchi
  obtain ⟨n, hle, G, h, hG, hmax, hcard, hcl, hadd⟩ := hn n₀
  have h1 := lt_exBerge F G hG h hcard hcl hadd
  have h2 := h₀ n hle
  omega

end Swarm
