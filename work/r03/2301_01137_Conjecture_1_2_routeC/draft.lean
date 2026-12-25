import Mathlib

namespace Swarm

open Classical

/-- `H` contains a Berge copy of `F`: an injection `f` of the vertices of `F` and an injection `φ`
from the edges of `F` to the hyperedges of `H` such that every edge is contained in its image. -/
def ContainsBerge {m n : ℕ} (F : SimpleGraph (Fin m)) (H : Finset (Finset (Fin n))) : Prop :=
  ∃ f : Fin m ↪ Fin n, ∃ φ : F.edgeSet → Finset (Fin n), Function.Injective φ ∧
    (∀ e, φ e ∈ H) ∧ ∀ e : F.edgeSet, ∀ v ∈ (e : Sym2 (Fin m)), f v ∈ φ e

/-- `ex_k(n, Berge-F)`: the largest number of hyperedges of a `k`-uniform hypergraph on `n`
vertices that contains no Berge copy of `F`. -/
noncomputable def exBerge {m : ℕ} (F : SimpleGraph (Fin m)) (k n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Finset (Fin n)))).filter
    (fun H => (∀ e ∈ H, e.card = k) ∧ ¬ ContainsBerge F H)).sup Finset.card

/-- `ex(n, K_k, F)`: the largest number of copies of `K_k` in an `F`-free graph on `n` vertices. -/
noncomputable def exClique {m : ℕ} (F : SimpleGraph (Fin m)) (k n : ℕ) : ℕ :=
  ((Finset.univ : Finset (SimpleGraph (Fin n))).filter (fun G => F.Free G)).sup
    (fun G => (G.cliqueFinset k).card)

/-- Conjecture 1.2 of D. Gerbner, On non-degenerate Berge-Turan problems, arXiv:2301.01137:
if `χ(F) > k` (with `k ≥ 3`) and `n` is sufficiently large, then
`ex_k(n, Berge-F) = ex(n, K_k, F)`. -/
def Statement : Prop :=
  ∀ (m : ℕ) (F : SimpleGraph (Fin m)) (k : ℕ), 3 ≤ k → (k : ℕ∞) < F.chromaticNumber →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, exBerge F k n = exClique F k n

/-- If every edge of `F` lies in a `K_k`, `G` is `F`-free, and `e` is a `k`-set, not a clique of `G`,
such that no non-adjacent pair of `e` lies in a `K_k` of `G` plus that pair, then the `k`-cliques of
`G` together with `e` form a hypergraph without a Berge copy of `F`. -/
lemma add_hyperedge {m n k : ℕ} (F : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n))
    (hF : ∀ a b, F.Adj a b → ∃ s : Finset (Fin m), F.IsNClique k s ∧ a ∈ s ∧ b ∈ s)
    (hG : F.Free G) (e : Finset (Fin n)) (hek : e.card = k) (hec : ¬ G.IsNClique k e)
    (hpair : ∀ u ∈ e, ∀ v ∈ e, u ≠ v → ¬ G.Adj u v →
      ¬ ∃ s : Finset (Fin n), (G ⊔ SimpleGraph.edge u v).IsNClique k s ∧ u ∈ s ∧ v ∈ s) :
    (G.cliqueFinset k).card + 1 ≤ exBerge F k n := by
  have hnot : e ∉ G.cliqueFinset k := by simpa [SimpleGraph.mem_cliqueFinset_iff] using hec
  rw [← Finset.card_insert_of_notMem hnot]
  unfold exBerge
  refine Finset.le_sup (f := Finset.card) ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · intro s hs
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact hek
    · exact ((SimpleGraph.mem_cliqueFinset_iff).1 hs).card_eq
  · rintro ⟨f, φ, hinj, hmem, hcont⟩
    -- an edge whose image is a clique is mapped to an edge of `G`
    have good : ∀ (a b : Fin m) (h : F.Adj a b), φ ⟨s(a, b), h⟩ ≠ e → G.Adj (f a) (f b) := by
      intro a b h hne
      have h1 := (Finset.mem_insert.1 (hmem ⟨s(a, b), h⟩)).resolve_left hne
      have h2 := ((SimpleGraph.mem_cliqueFinset_iff).1 h1).isClique
      exact h2 (hcont ⟨s(a, b), h⟩ a (by simp)) (hcont ⟨s(a, b), h⟩ b (by simp))
        (fun h3 => h.ne (f.injective h3))
    apply hG
    by_cases hall : ∀ a b, F.Adj a b → G.Adj (f a) (f b)
    · exact ⟨⟨⟨f, fun {a b} h => hall a b h⟩, f.injective⟩⟩
    · exfalso
      push Not at hall
      obtain ⟨a, b, hab, hnab⟩ := hall
      have he : φ ⟨s(a, b), hab⟩ = e := by
        by_contra hne
        exact hnab (good a b hab hne)
      have hae : f a ∈ e := he ▸ hcont ⟨s(a, b), hab⟩ a (by simp)
      have hbe : f b ∈ e := he ▸ hcont ⟨s(a, b), hab⟩ b (by simp)
      have hne : f a ≠ f b := fun h3 => hab.ne (f.injective h3)
      refine hpair (f a) hae (f b) hbe hne hnab ?_
      obtain ⟨s, hs, has, hbs⟩ := hF a b hab
      refine ⟨s.map f, ⟨?_, by rw [Finset.card_map]; exact hs.card_eq⟩,
        Finset.mem_map_of_mem f has, Finset.mem_map_of_mem f hbs⟩
      intro x hx y hy hxy
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
      obtain ⟨c, hc, rfl⟩ := hx
      obtain ⟨d, hd, rfl⟩ := hy
      have hcd : F.Adj c d := hs.isClique hc hd (fun h => hxy (by rw [h]))
      rw [SimpleGraph.sup_adj]
      by_cases hc2 : φ ⟨s(c, d), hcd⟩ = e
      · right
        have h4 : (⟨s(c, d), hcd⟩ : F.edgeSet) = ⟨s(a, b), hab⟩ := hinj (hc2.trans he.symm)
        have h5 : s(c, d) = s(a, b) := congrArg Subtype.val h4
        rw [SimpleGraph.edge_adj]
        refine ⟨?_, hxy⟩
        rcases Sym2.eq_iff.1 h5 with ⟨h6, h7⟩ | ⟨h6, h7⟩
        · left; exact ⟨by rw [h6], by rw [h7]⟩
        · right; exact ⟨by rw [h6], by rw [h7]⟩
      · left; exact good c d hcd hc2

/-- The remaining (asymptotic) part of the counterexample, sections 2-6 of the write-up, with
`k = 122`: a graph `F` of chromatic number 123 all of whose edges lie in a `K_122`, such that for all
large `n` some extremal graph for `ex(n, K_122, F)` admits an additional hyperedge `e`. -/
lemma structural : ∃ (m : ℕ) (F : SimpleGraph (Fin m)), ((122 : ℕ) : ℕ∞) < F.chromaticNumber ∧
    (∀ a b, F.Adj a b → ∃ s : Finset (Fin m), F.IsNClique 122 s ∧ a ∈ s ∧ b ∈ s) ∧
    ∃ n₁ : ℕ, ∀ n ≥ n₁, ∃ G : SimpleGraph (Fin n), F.Free G ∧
      (G.cliqueFinset 122).card = exClique F 122 n ∧
      ∃ e : Finset (Fin n), e.card = 122 ∧ ¬ G.IsNClique 122 e ∧
        ∀ u ∈ e, ∀ v ∈ e, u ≠ v → ¬ G.Adj u v →
          ¬ ∃ s : Finset (Fin n), (G ⊔ SimpleGraph.edge u v).IsNClique 122 s ∧ u ∈ s ∧ v ∈ s := by
  sorry

theorem solution : ¬ Statement := by
  intro h
  obtain ⟨m, F, hchi, hF, n₁, hn⟩ := structural
  obtain ⟨n₀, hn₀⟩ := h m F 122 (by norm_num) hchi
  obtain ⟨G, hG, hcard, e, he, hec, hp⟩ := hn (max n₀ n₁) (le_max_right _ _)
  have h1 := add_hyperedge F G hF hG e he hec hp
  have h2 := hn₀ (max n₀ n₁) (le_max_left _ _)
  omega

end Swarm
