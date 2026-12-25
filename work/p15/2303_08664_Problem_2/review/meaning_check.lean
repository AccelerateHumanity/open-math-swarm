import Swarm.Cown_arXiv_2303_08664_Problem_2_5d1d8c89
open Swarm
#print axioms Swarm.solution
#print axioms Swarm.not_firstHalf
#print axioms Swarm.omegaInclusion_of_interpolation
#print axioms Swarm.secondHalf
#print axioms Swarm.uncountable_example
/-- What the file establishes about both halves together. -/
theorem both : ¬ FirstHalf.{0} ∧ SecondHalf.{0} := ⟨not_firstHalf, secondHalf⟩
#print axioms both
/-- Literal reading of (A), with zero allowed as lower bound: nothing is abstractive. -/
example {B : Type*} [BooleanAlgebra B] (A : Set B) : ¬ ¬ ∃ x : B, ∀ y ∈ A, x ≤ y :=
  fun h => h ⟨⊥, fun _ _ => bot_le⟩
