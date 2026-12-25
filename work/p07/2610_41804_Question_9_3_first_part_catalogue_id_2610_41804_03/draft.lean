import Mathlib

open MeasureTheory
open scoped ENNReal

namespace Swarm

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The classical curl of a differentiable field. -/
noncomputable def curl (φ : E3 → E3) (x : E3) : E3 :=
  let d : Fin 3 → Fin 3 → ℝ := fun i j => fderiv ℝ φ x (EuclideanSpace.single i 1) j
  !₂[d 1 2 - d 2 1, d 2 0 - d 0 2, d 0 1 - d 1 0]

/-- `g` is the distributional curl of `u`. -/
def IsWeakCurl (u g : E3 → E3) : Prop :=
  ∀ φ : E3 → E3, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    ∫ x, inner ℝ (u x) (curl φ x) = ∫ x, inner ℝ (g x) (φ x)

/-- Curl-free fields in `L^3`. -/
def IsGauge (w : E3 → E3) : Prop := MemLp w 3 volume ∧ IsWeakCurl w 0

/-- `v` is `Γ(u)`: the `L^3`-minimal representative of `u` modulo curl-free fields. -/
def IsGaugeMin (u v : E3 → E3) : Prop :=
  MemLp v 3 volume ∧ IsGauge (v - u) ∧
    ∀ w, IsGauge w → eLpNorm v 3 volume ≤ eLpNorm (u + w) 3 volume

/-- `v` is `I(u)`: the `L^3`-minimal field whose curl is `|Γ(u)| Γ(u)`. -/
def IsInverse (u v : E3 → E3) : Prop :=
  ∃ G, IsGaugeMin u G ∧ IsWeakCurl v (fun x => ‖G x‖ • G x) ∧ IsGaugeMin v v

/-- `q = Q(u)`, the critical Sobolev-curl quotient of a finite-energy field `u` with nonzero
curl `g`; the infimum in the denominator is attained at `Γ(u)`. -/
def IsQuotient (u : E3 → E3) (q : ℝ) : Prop :=
  ∃ g G, MemLp u 3 volume ∧ MemLp g (3 / 2) volume ∧ IsWeakCurl u g ∧ ¬ g =ᵐ[volume] 0 ∧
    IsGaugeMin u G ∧
    q = (∫ x, ‖g x‖ ^ (3 / 2 : ℝ)) / (∫ x, ‖G x‖ ^ (3 : ℝ)) ^ (1 / 2 : ℝ)

/-- The cylindrical radius. -/
noncomputable def rad (x : E3) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

/-- The toroidal field `a(ρ, z) e_θ`. -/
noncomputable def toroidal (a : ℝ → ℝ → ℝ) (x : E3) : E3 :=
  (a (rad x) (x 2) / rad x) • !₂[-x 1, x 0, 0]

/-- The toroidal sharp constant `S^T_{3/2,curl}`. -/
noncomputable def ST : ℝ :=
  sInf {q | ∃ u a, u =ᵐ[volume] toroidal a ∧ IsQuotient u q}

/-- `cosh` of the distance from `(r, z)` to `(r₀, z₀)` in the half-plane model. -/
noncomputable def coshDist (r₀ z₀ r z : ℝ) : ℝ := 1 + ((r - r₀) ^ 2 + (z - z₀) ^ 2) / (2 * r * r₀)

/-- The `L^3`-normalized field `u / ‖u‖_{L^3}`. -/
noncomputable def normalized (u : E3 → E3) (x : E3) : E3 :=
  (eLpNorm u 3 volume).toReal⁻¹ • u x

/-- Affirmative answer to the first part of Question 9.3 of J. Mederski, "Critical curl extremals
and the hyperbolic plane", arXiv:2610.41804. The start is `u 0 = A(ψ) = ρ⁻¹ ψ e_θ` with `ψ`
nonzero, of one sign and radial about a point `(r₀, z₀)` of the hyperbolic plane, of finite energy
(for `A(ψ)` this means `L^3` with curl in `L^{3/2}`, Proposition 4.1 of the paper), and
`u (n+1) = I(u n)`. The normalized even and odd iterates converge geometrically in `L^3`, and
so do the quotients to `S^T_{3/2,curl}`. -/
def Statement : Prop :=
  ∀ (f : ℝ → ℝ) (r₀ z₀ : ℝ) (u : ℕ → E3 → E3), 0 < r₀ →
    ((∀ s, 0 ≤ f s) ∨ (∀ s, f s ≤ 0)) →
    u 0 = toroidal (fun r z => f (coshDist r₀ z₀ r z) / r) →
    MemLp (u 0) 3 volume → (∃ g, MemLp g (3 / 2) volume ∧ IsWeakCurl (u 0) g) →
    ¬ u 0 =ᵐ[volume] 0 →
    (∀ n, IsInverse (u n) (u (n + 1))) →
    ∃ (v₀ v₁ : E3 → E3) (C lam : ℝ), MemLp v₀ 3 volume ∧ MemLp v₁ 3 volume ∧
      0 < C ∧ 0 < lam ∧ lam < 1 ∧
      ∀ n, eLpNorm (normalized (u n) - if Even n then v₀ else v₁) 3 volume
            ≤ ENNReal.ofReal (C * lam ^ n) ∧
        ∃ q, IsQuotient (u n) q ∧ q - ST ≤ C * lam ^ n

/-- Draft: the proof is in the write-up and has not been formalized. -/
theorem solution : Statement := by
  sorry

end Swarm
