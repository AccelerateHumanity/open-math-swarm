import Mathlib

namespace Swarm

/-- `σ : Fin n → ℕ` contains `Box(2143)`: there are positions `i₁ < i₂ < i₃ < i₄` whose values are
in the relative order `2143`, and no other point of `σ` lies in the open bounding box, i.e. no
position `j` strictly between `i₁` and `i₄` has a value strictly between `σ i₂` and `σ i₃`. -/
def ContainsBox2143 {n : ℕ} (σ : Fin n → ℕ) : Prop :=
  ∃ i₁ i₂ i₃ i₄ : Fin n, i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ < i₄ ∧
    σ i₂ < σ i₁ ∧ σ i₁ < σ i₄ ∧ σ i₄ < σ i₃ ∧
    ∀ j : Fin n, i₁ < j → j < i₄ → ¬ (σ i₂ < σ j ∧ σ j < σ i₃)

/-- The strict interleaving `J_ρ(π) = (2π₁-1, 2ρ₁, 2π₂-1, …, 2ρ_{m-1}, 2π_m-1)`, here for
`m = k + 1`. With 0-based positions and 0-based values of `π`, `ρ`, the entry at position `2i` is
`2 (π i + 1) - 1 = 2 π i + 1` and the entry at position `2i + 1` is `2 (ρ i + 1)`. -/
def interleave {k : ℕ} (π : Equiv.Perm (Fin (k + 1))) (ρ : Equiv.Perm (Fin k)) :
    Fin (2 * k + 1) → ℕ := fun j =>
  if h : j.val % 2 = 0 then 2 * (π ⟨j.val / 2, by omega⟩).val + 1
  else 2 * ((ρ ⟨j.val / 2, by omega⟩).val + 1)

/-- Conjecture 7.4 of "Coincidences and Growth of Boxed Mesh Patterns" (arXiv:2609.13764): for
every `m ≥ 1` (here `m = k + 1`) and every `π ∈ S_m` there is `ρ ∈ S_{m-1}` such that `J_ρ(π)`
avoids `Box(2143)`. OPEN: this file is a statement only. -/
def Statement : Prop :=
  ∀ (k : ℕ) (π : Equiv.Perm (Fin (k + 1))), ∃ ρ : Equiv.Perm (Fin k),
    ¬ ContainsBox2143 (interleave π ρ)

end Swarm
