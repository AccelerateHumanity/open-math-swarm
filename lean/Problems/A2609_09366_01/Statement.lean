import Mathlib

open Filter Topology Asymptotics Set

namespace Problems.A2609_09366_01

/-- A recurrence-admissible profile (arXiv:2609.09366, §2.2): a real-valued function on `(0,1]`,
finite at every point (automatic for `ℝ`-valued functions), with `g 1 ≠ 0`. The profile is
modelled as `g : ℝ → ℝ`; only its values on `(0,1]` enter the definitions below (the value at
`0` only appears multiplied by the coefficient `a₀ = 0`, or as a single point of a Riemann
integral). -/
def RecurrenceAdmissible (g : ℝ → ℝ) : Prop := g 1 ≠ 0

/-- The coefficients `a_n` of the defining equation (2.2) with forcing `r(n) = n^{-β}`:
`∑_{k=1}^n a_k g(k/n) = n^{-β}` for `n ≥ 1`, solved by the triangular recursion
`a_n = (n^{-β} - ∑_{k<n} a_k g(k/n)) / g(1)`. We put `a_0 = 0`, so the `k = 0` term of the
sum below vanishes. -/
noncomputable def coef (g : ℝ → ℝ) (β : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (((n + 1 : ℕ) : ℝ) ^ (-β) -
      ∑ k : Fin (n + 1), coef g β k * g ((k : ℝ) / ((n + 1 : ℕ) : ℝ))) / g 1
termination_by n => n
decreasing_by exact k.isLt

/-- The partial sums `A(n) = ∑_{k=1}^n a_k`. -/
noncomputable def partialSum (g : ℝ → ℝ) (β : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, coef g β k

/-- Definition 2.4: `β` is transparent for `g` when `A(n) = Ξ n^{-β} + o(n^{-β})` for some
constant `Ξ`. -/
def Transparent (g : ℝ → ℝ) (β : ℝ) : Prop :=
  ∃ Ξ : ℝ, (fun n : ℕ => partialSum g β n - Ξ * (n : ℝ) ^ (-β)) =o[atTop]
    (fun n : ℕ => (n : ℝ) ^ (-β))

/-- Definition 2.5: the transparency threshold `τ(g) = sup {a : every β < a is transparent}`,
taken in the extended reals (it is `⊥ = -∞` when no exponent is transparent, and `⊤ = +∞`
when every exponent is). -/
noncomputable def tau (g : ℝ → ℝ) : EReal :=
  sSup {a : EReal | ∀ β : ℝ, (β : EReal) < a → Transparent g β}

/-- Definition 2.5: `g` is a function of good variation when `τ(g)` is finite and
`A(n) = O(n^{-τ(g)+ε})` for every `β ≥ τ(g)` and every `ε > 0`. -/
def GoodVariation (g : ℝ → ℝ) : Prop :=
  ∃ t : ℝ, tau g = (t : EReal) ∧
    ∀ β : ℝ, t ≤ β → ∀ ε : ℝ, 0 < ε →
      (fun n : ℕ => partialSum g β n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-t + ε))

/-- Riemann integrability of `f` on `[a, b]`, `a < b`, expressed with Mathlib's box integral
with the Riemann integration parameters on the one-dimensional box `(a, b]`
(tags range over the closed interval `[a, b]`). -/
def RiemannIntegrableOn (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ h : a < b, BoxIntegral.Integrable
    (⟨fun _ => a, fun _ => b, fun _ => h⟩ : BoxIntegral.Box (Fin 1))
    BoxIntegral.IntegrationParams.Riemann (fun x : Fin 1 → ℝ => f (x 0))
    BoxIntegral.BoxAdditiveMap.volume

/-- Karamata slow variation at infinity: `L(cu)/L(u) → 1` as `u → ∞`, for every `c > 0`. -/
def SlowlyVaryingAtTop (L : ℝ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → Tendsto (fun u => L (c * u) / L u) atTop (𝓝 1)

/-- Conjecture 2.12 of arXiv:2609.09366 (membership conjecture): let `g : (0,1] → (0,∞)` be a
nonconstant recurrence-admissible profile which is either (i) bounded and Riemann integrable on
`(0,1]`, or (ii) Riemann integrable on `[δ,1]` for every `δ > 0` and slowly varying at the origin
(`u ↦ g(1/u)` slowly varying at infinity). Then `g` is a function of good variation. -/
def statement : Prop :=
  ∀ g : ℝ → ℝ, RecurrenceAdmissible g →
    (∀ x ∈ Ioc (0 : ℝ) 1, 0 < g x) →
    (∃ x ∈ Ioc (0 : ℝ) 1, ∃ y ∈ Ioc (0 : ℝ) 1, g x ≠ g y) →
    (((∃ C : ℝ, ∀ x ∈ Ioc (0 : ℝ) 1, |g x| ≤ C) ∧ RiemannIntegrableOn g 0 1) ∨
      ((∀ δ : ℝ, 0 < δ → δ < 1 → RiemannIntegrableOn g δ 1) ∧
        SlowlyVaryingAtTop (fun u => g (1 / u)))) →
    GoodVariation g

end Problems.A2609_09366_01
