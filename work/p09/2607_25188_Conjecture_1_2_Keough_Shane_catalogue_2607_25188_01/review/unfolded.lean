import Swarm.Cown_arXiv_2607_25188_Conjecture_1_2_0e705ba8
#print axioms Swarm.solution
open scoped Classical in
theorem unfolded : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (n : ℕ), Fintype.card V = n →
  (((Finset.univ.filter (fun S : Finset V => ∀ v : V, v ∈ S ∨ ∃ w ∈ S, G.Adj v w)).card : ℕ) : ℤ)
  + (((Finset.univ.filter (fun S : Finset V => ∀ v : V, v ∈ S ∨ ∃ w ∈ S, v ≠ w ∧ ¬ G.Adj v w)).card : ℕ) : ℤ)
  ≤ (2:ℤ) * ((2:ℤ) ^ ⌊(n:ℚ)/2⌋₊ - 1) * ((2:ℤ) ^ ⌈(n:ℚ)/2⌉₊ - 1) + 2 := by
  intro V _ G n hn
  have h1 : n / 2 = ⌊(n:ℚ)/2⌋₊ := by exact_mod_cast (Nat.floor_div_eq_div (K := ℚ) n 2).symm
  have h2 : (n+1)/2 = ⌈(n:ℚ)/2⌉₊ := by
    symm; rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have : (2*k+1)/2 = k := by omega
      rw [this]; push_cast; simp
    · have : (2*k+1+1)/2 = k+1 := by omega
      rw [this, Nat.ceil_eq_iff (by omega)]; push_cast; constructor <;> linarith
  rw [← h1, ← h2]
  have := Swarm.solution V G n hn
  simp only [Swarm.numDominatingSets, Swarm.IsDominatingSet, SimpleGraph.compl_adj] at this
  have e1 : ∀ (P : Finset V → Prop) (i j : DecidablePred P),
      (@Finset.filter _ P i Finset.univ).card = (@Finset.filter _ P j Finset.univ).card := by
    intro P i j; congr
  rw [e1 _ _ (Classical.decPred _), e1 (fun S : Finset V => ∀ v : V, v ∈ S ∨ ∃ w ∈ S, v ≠ w ∧ ¬ G.Adj v w) _ (Classical.decPred _)] at this ⊢
  exact this
#print axioms unfolded
-- every finite graph, in any universe, is isomorphic to one covered
example {W : Type*} [Fintype W] (H : SimpleGraph W) (n : ℕ) (h : Fintype.card W = n) :
    ∃ G : SimpleGraph (Fin n), Nonempty (G ≃g H) :=
  ⟨H.comap (Fintype.equivFinOfCardEq h).symm, ⟨SimpleGraph.Iso.comap _ H⟩⟩

set_option pp.explicit true in
#print Swarm.numDominatingSets
