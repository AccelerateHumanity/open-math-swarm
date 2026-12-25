/-! Sanity checks of the definitions in `Swarm.Statement` (to be appended to solution.lean). -/
namespace Swarm
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

-- every set of edges is measurable
example (n : ℕ) (A : Set (Finset (Fin n))) : MeasurableSet A := (Set.toFinite A).measurableSet

-- each member of F has probability 1/|F| in a single draw
example (n : ℕ) (F : Finset (Finset (Fin n))) (S : Finset (Fin n)) (hS : S ∈ F) :
    uniformOn (F : Set (Finset (Fin n))) {S} = (#F : ℝ≥0∞)⁻¹ := by
  rw [uniformOn, cond_apply F.measurableSet]
  have : (F : Set (Finset (Fin n))) ∩ {S} = {S} := by ext x; simp; rintro rfl; exact hS
  rw [this]; simp

-- the empty hypergraph vertex set, and ℓ > n, are vacuous
example (n ℓ : ℕ) (h : n < ℓ) (F : Finset (Finset (Fin n))) : ¬ IsUniformRegular n ℓ F := by
  intro hF
  obtain ⟨S, hS⟩ := hF.nonempty
  have h1 := hF.card_edge S hS
  have h2 := card_le_univ S
  simp at h2; omega

-- the common degree is positive, so the hypergraph is covering
example (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) (F : Finset (Finset (Fin n))) (hF : IsUniformRegular n ℓ F)
    (v : Fin n) : ∃ S ∈ F, v ∈ S := by
  obtain ⟨S, hS⟩ := hF.nonempty
  obtain ⟨d, hd⟩ := hF.regular
  have : S.Nonempty := card_pos.1 (by rw [hF.card_edge S hS]; omega)
  obtain ⟨w, hw⟩ := this
  have h1 : 0 < #{S ∈ F | w ∈ S} := card_pos.2 ⟨S, by simp [hS, hw]⟩
  rw [hd w, ← hd v] at h1
  obtain ⟨T, hT⟩ := card_pos.1 h1
  simp at hT; exact ⟨T, hT⟩

-- coverTime ω ≤ t iff the first t draws cover [n]
theorem coverTime_le_iff (n t : ℕ) (ω : ℕ → Finset (Fin n)) :
    coverTime ω ≤ t ↔ ω ∈ covered n t := by
  classical
  constructor
  · intro h
    by_contra hc
    have : ((t + 1 : ℕ) : ℕ∞) ≤ coverTime ω := by
      refine le_iInf₂ fun s hs => ?_
      have : t < s := by
        by_contra hst
        exact hc fun v => by
          obtain ⟨i, hi, hv⟩ := hs v
          exact ⟨i, by omega, hv⟩
      exact_mod_cast this
    have h3 : ((t + 1 : ℕ) : ℕ∞) ≤ (t : ℕ∞) := this.trans h
    have : t + 1 ≤ t := by exact_mod_cast h3
    omega
  · intro h
    exact iInf₂_le t h
end Swarm
#print axioms Swarm.coverTime_le_iff
