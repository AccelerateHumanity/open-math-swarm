import FormalConjectures.ErdosProblems.«761»
namespace Swarm
open Erdos761

/-- Restricting orientations: a subgraph copy inside `⊤` is no harder than `G`. -/
theorem dicolorable_top_coe {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : Dicolorable (⊤ : G.Subgraph).coe k) : Dicolorable G k := by
  intro D hD
  obtain ⟨c, hc⟩ := h ⟨fun a b => D.Adj a.1 b.1⟩
    ⟨fun u v huv => by simpa using hD.1 _ _ huv,
     fun u v huv => hD.2 _ _ (by simpa using huv)⟩
  refine ⟨fun v => c ⟨v, trivial⟩, fun i v hv => hc i ⟨v, trivial⟩ ?_⟩
  exact Relation.TransGen.lift (p := fun a b : (⊤ : G.Subgraph).verts =>
      a ∈ {v | c v = i} ∧ b ∈ {v | c v = i} ∧ D.Adj a.1 b.1)
    (fun v : V => (⟨v, trivial⟩ : (⊤ : G.Subgraph).verts)) (fun a b hab => hab) _ _ hv

theorem cochromatic_le_chromatic {V : Type*} (G : SimpleGraph V) :
    G.cochromaticNumber ≤ G.chromaticNumber := by
  refine le_iInf₂ fun n hn => iInf₂_le (α := ℕ∞) n ?_
  obtain ⟨C⟩ := hn
  refine ⟨C, fun i => Or.inl ?_⟩
  ext a b
  simp only [SimpleGraph.comap_adj, SimpleGraph.bot_adj, iff_false]
  intro hab
  exact C.valid hab (a.2.trans b.2.symm)

/-- A positive answer to the first question gives one to the second. -/
theorem parts_i_imp_ii
    (h : ∀ k : ℕ, ∃ m : ℕ, ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      (m : ℕ∞) ≤ G.chromaticNumber → (k : ℕ∞) ≤ dichromaticNumber G) :
    ∀ k : ℕ, ∃ m : ℕ, ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      (m : ℕ∞) ≤ G.cochromaticNumber →
        ∃ H : G.Subgraph, (k : ℕ∞) ≤ dichromaticNumber H.coe := by
  intro k
  obtain ⟨m, hm⟩ := h k
  refine ⟨m, fun V _ G hG => ⟨⊤, ?_⟩⟩
  refine (hm V G (hG.trans (cochromatic_le_chromatic G))).trans ?_
  exact le_iInf₂ fun n hn => dichromaticNumber_le (dicolorable_top_coe hn)

end Swarm
