import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Swarm

/-- The state space of the continuum seed-bank `2`-coalescent, i.e. the marked partitions of
`{1, 2}` with flags in `[0, ∞)`. `Sum.inl (a, b)` is the partition `{1}{2}` with flag `a` on the
block `{1}` and flag `b` on the block `{2}`; `Sum.inr a` is the partition `{1, 2}` with flag `a`.
Flag `0` means active, flag `l > 0` means dormant with transition rate `l`. -/
abbrev State : Type := (ℝ≥0 × ℝ≥0) ⊕ ℝ≥0

/-- The rate at which the flag of one block changes: an active block (flag `0`) gets a flag in `B`
at rate `μ B`, a dormant block with flag `l > 0` becomes active at rate `l`. -/
noncomputable def flagRate (μ : Measure ℝ≥0) (a : ℝ≥0) : Measure ℝ≥0 :=
  if a = 0 then μ else (a : ℝ≥0∞) • Measure.dirac 0

/-- The transition rates of the continuum seed-bank `2`-coalescent (Definition 2.1 of the paper):
`rates μ x B` is the rate of jumping from `x` into `B`. The flag of each block changes at the rates
`flagRate`, and two active blocks merge into one active block at rate `1`. -/
noncomputable def rates (μ : Measure ℝ≥0) : State → Measure State
  | Sum.inl (a, b) =>
      (flagRate μ a).map (fun l => Sum.inl (l, b)) + (flagRate μ b).map (fun l => Sum.inl (a, l))
        + (if a = 0 ∧ b = 0 then Measure.dirac (Sum.inr 0) else 0)
  | Sum.inr a => (flagRate μ a).map Sum.inr

/-- The total jump rate in the state `x`. -/
noncomputable def totalRate (μ : Measure ℝ≥0) (x : State) : ℝ≥0∞ := rates μ x Set.univ

/-- The law of the state after a jump from `x`: the normalised jump rates (if no jump is possible
from `x`, the chain stays in `x`). -/
noncomputable def jumpLaw (μ : Measure ℝ≥0) (x : State) : Measure State :=
  if totalRate μ x = 0 then Measure.dirac x else (totalRate μ x)⁻¹ • rates μ x

lemma flagRate_univ (μ : Measure ℝ≥0) (a : ℝ≥0) :
    flagRate μ a Set.univ = if a = 0 then μ Set.univ else (a : ℝ≥0∞) := by
  unfold flagRate; split_ifs <;> simp

lemma measurable_flagRate (μ : Measure ℝ≥0) : Measurable (flagRate μ) := by
  unfold flagRate
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  fun_prop

/-- `flagRate` as a kernel. -/
noncomputable def flagKernel (μ : Measure ℝ≥0) : Kernel ℝ≥0 ℝ≥0 := ⟨flagRate μ, measurable_flagRate μ⟩

instance (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (a : ℝ≥0) : IsFiniteMeasure (flagRate μ a) := by
  constructor
  rw [flagRate_univ]
  split_ifs
  · exact measure_lt_top _ _
  · exact ENNReal.coe_lt_top

instance (μ : Measure ℝ≥0) [IsFiniteMeasure μ] : IsSFiniteKernel (flagKernel μ) := by
  sorry

lemma measurable_rates (μ : Measure ℝ≥0) [IsFiniteMeasure μ] : Measurable (rates μ) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  refine measurable_sum ?_ ?_
  · have h1 : Measurable fun p : ℝ≥0 × ℝ≥0 => flagKernel μ p.1 {l | (Sum.inl (l, p.2) : State) ∈ s} := by
      have := Kernel.measurable_kernel_prodMk_left' (κ := (flagKernel μ).comap Prod.fst measurable_fst)
        (s := {q : (ℝ≥0 × ℝ≥0) × ℝ≥0 | (Sum.inl (q.2, q.1.2) : State) ∈ s})
        (hs.preimage (by fun_prop))
      sorry
    sorry
  · sorry

end Swarm
