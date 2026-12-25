import Mathlib

namespace Swarm

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal

/-- Hypotheses on the profile `f`: real analytic, 1-periodic, centred on a period, and
(Assumption 1.1) the distribution function of `f(v)`, `v` uniform on `[0,1)`, is Hoelder continuous. -/
structure Admissible (f : ℝ → ℝ) : Prop where
  analytic : ∀ x, AnalyticAt ℝ f x
  periodic : Function.Periodic f 1
  centred : ∫ u in (0:ℝ)..1, f u = 0
  holder : ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ a b : ℝ, a ≤ b →
    (volume {u : ℝ | u ∈ Set.Ico (0:ℝ) 1 ∧ a < f u ∧ f u ≤ b}).toReal ≤ C * (b - a) ^ α

/-- `lam f th = log E exp(th f(v))`, `v` uniform on `[0,1)`. -/
noncomputable def lam (f : ℝ → ℝ) (th : ℝ) : ℝ :=
  Real.log (∫ u in (0:ℝ)..1, Real.exp (th * f u))

/-- `g = gamma(b)`: for independent Brownian motions (`B` on the space of `μ`, `W` on the space of
`ν`), almost surely in `W`,
`log P(B_s + 1 ≥ b W_s for all s ≤ t | W) / log t → -g`. -/
def IsGamma (b g : ℝ) : Prop :=
  ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂)
    (μ : Measure Ω₁) (ν : Measure Ω₂) (B : ℝ≥0 → Ω₁ → ℝ) (W : ℝ≥0 → Ω₂ → ℝ),
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ IsBrownianReal B μ ∧ IsBrownianReal W ν ∧
    ∀ᵐ w ∂ν, Tendsto (fun t : ℝ≥0 =>
      Real.log (μ {x | ∀ s ≤ t, b * W s w ≤ B s x + 1}).toReal / Real.log t) atTop (𝓝 (-g))

/-- Arrival times: `arrival E j` is the `(j+1)`-st arrival time, `E i` being the gaps. -/
def arrival {Ω : Type} (E : ℕ → Ω → ℝ) (j : ℕ) (x : Ω) : ℝ := ∑ i ∈ Finset.range (j + 1), E i x

/-- `Y_N(t)`: the sum of `f(e^{tau_j} t + v_j)` over the arrivals with `e^{tau_j} ≤ N`. -/
noncomputable def Y {Ω : Type} (f : ℝ → ℝ) (E v : ℕ → Ω → ℝ) (N t : ℝ) (x : Ω) : ℝ :=
  ∑ᶠ j ∈ {j : ℕ | Real.exp (arrival E j x) ≤ N}, f (Real.exp (arrival E j x) * t + v j x)

/-- `Z_N`: the number of arrivals with `e^{tau_j} ≤ N`. -/
noncomputable def Z {Ω : Type} (E : ℕ → Ω → ℝ) (N : ℝ) (x : Ω) : ℕ :=
  Set.ncard {j : ℕ | Real.exp (arrival E j x) ≤ N}

/-- Cook and Gu, arXiv:2611.17236, Conjecture 1.5 (the `log` in front of `Y_N` in (1.19) is a
misprint): with `th` the solution of `th lam'(th) - lam(th) = 1`,
`max_{|t| ≤ 1} Y_N(t) = c_1 Z_N + c_2 log N - (c_3 + o_P(1)) log log N`, where
`c_1 = lam(th)/th`, `c_2 = 1/th`, `c_3 = (1/2 + 2 gamma(1/(th sqrt(lam''(th)))))/th`. -/
def Statement : Prop :=
  ∀ (f : ℝ → ℝ), Admissible f →
  ∀ (th g : ℝ), 0 < th → th * deriv (lam f) th - lam f th = 1 →
    IsGamma (1 / (th * Real.sqrt (deriv (deriv (lam f)) th))) g →
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (E v : ℕ → Ω → ℝ),
    (∀ i, HasLaw (E i) (expMeasure 1) P) →
    (∀ i, HasLaw (v i) (volume.restrict (Set.Ico (0:ℝ) 1)) P) →
    iIndepFun (fun k : ℕ ⊕ ℕ => Sum.elim E v k) P →
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun N : ℝ => P {x | ε * Real.log (Real.log N) <
      |(⨆ t : Set.Icc (-1:ℝ) 1, Y f E v N t x) -
        (lam f th / th * (Z E N x : ℝ) + 1 / th * Real.log N
          - (1 / 2 + 2 * g) / th * Real.log (Real.log N))|}) atTop (𝓝 0)

/-- Not formalised: the proof in `writeup.md` rests on quenched barrier estimates, the KMT coupling
and a path decoupling, none of which is in Mathlib. -/
theorem solution : Statement := by
  sorry

end Swarm
