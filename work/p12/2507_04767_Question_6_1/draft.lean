import Mathlib

namespace Swarm

open Set Filter Topology ComplexConjugate

/-- Euclidean inner product of two plane vectors, the plane being `ℂ`. -/
noncomputable def dot (u v : ℂ) : ℝ := (conj u * v).re

/-- Oriented area `u × v`. -/
noncomputable def cross (u v : ℂ) : ℝ := (conj u * v).im

/-- A marked billiard table (Definition 2.1): a smooth simple closed curve of length 1, parametrized
counterclockwise by arc length (as a 1-periodic function on `ℝ`), with positive curvature. The marked
point is `γ 0`. -/
structure IsTable (γ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) γ
  periodic : Function.Periodic γ 1
  simple : InjOn γ (Ico 0 1)
  unit_speed : ∀ t, ‖deriv γ t‖ = 1
  curvature_pos : ∀ t, 0 < cross (deriv γ t) (deriv (deriv γ) t)

/-- A marked convex polygon of perimeter 1 (Definition 4.1), as the counterclockwise arc-length
parametrization of its boundary, starting at the marked point `β 0` (which may be a corner). -/
structure IsPolygon (β : ℝ → ℂ) : Prop where
  continuous : Continuous β
  periodic : Function.Periodic β 1
  simple : InjOn β (Ico 0 1)
  polygon : ∃ V : Finset ℂ, (interior (convexHull ℝ (V : Set ℂ))).Nonempty ∧
    range β = frontier (convexHull ℝ (V : Set ℂ)) ∧
    ∃ F : Finset ℝ, ∀ t ∈ Ico (0 : ℝ) 1, t ∉ F → DifferentiableAt ℝ β t ∧ ‖deriv β t‖ = 1 ∧
      ∀ x ∈ convexHull ℝ (V : Set ℂ), 0 ≤ cross (deriv β t) (x - β t)

/-- Universal cover `ℝ × (-1,1)` of the open annulus. -/
def strip : Set (ℝ × ℝ) := univ ×ˢ Ioo (-1) 1

/-- Universal cover `ℝ × [-1,1]` of the closed annulus. -/
def closedStrip : Set (ℝ × ℝ) := univ ×ˢ Icc (-1) 1

/-- `ψ` is the billiard ball map of `γ` (Definition 2.4), lifted to the universal cover by `q < Q < q + 1`
and extended to the boundary by the lift of the identity. -/
def IsBilliardMap (γ : ℝ → ℂ) (ψ : ℝ × ℝ → ℝ × ℝ) : Prop :=
  (∀ x ∈ strip, ψ x ∈ strip ∧ x.1 < (ψ x).1 ∧ (ψ x).1 < x.1 + 1 ∧
    x.2 = dot (γ (ψ x).1 - γ x.1) (deriv γ x.1) / ‖γ (ψ x).1 - γ x.1‖ ∧
    (ψ x).2 = dot (γ (ψ x).1 - γ x.1) (deriv γ (ψ x).1) / ‖γ (ψ x).1 - γ x.1‖) ∧
  ∀ q, ψ (q, 1) = (q, 1) ∧ ψ (q, -1) = (q + 1, -1)

/-- `Φ` is a Hamiltonian path (Definition 2.5) from `f` to `g`, with Hamiltonian `H`, lifted to the
universal cover. The equation is `i_X ω = -dH` for `ω = dp ∧ dq`, i.e. `q' = ∂H/∂p`, `p' = -∂H/∂q`. -/
structure IsHamPath (Φ : ℝ → ℝ × ℝ → ℝ × ℝ) (H : ℝ → ℝ × ℝ → ℝ) (f g : ℝ × ℝ → ℝ × ℝ) : Prop where
  start : EqOn (Φ 0) f closedStrip
  finish : EqOn (Φ 1) g closedStrip
  bij : ∀ s ∈ Icc (0 : ℝ) 1, BijOn (Φ s) strip strip
  equivariant : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedStrip, Φ s (x + (1, 0)) = Φ s x + (1, 0)
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Φ) (Icc 0 1 ×ˢ strip)
  continuous : ContinuousOn (Function.uncurry Φ) (Icc 0 1 ×ˢ closedStrip)
  boundary : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedStrip \ strip, Φ s x = f x
  ham_periodic : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedStrip, H s (x + (1, 0)) = H s x
  ham_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry H) (Icc 0 1 ×ˢ strip)
  ham_continuous : ContinuousOn (Function.uncurry H) (Icc 0 1 ×ˢ closedStrip)
  ham_boundary : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedStrip \ strip, H s x = 0
  flow : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ strip, HasDerivWithinAt (fun r => Φ r x)
    (fderiv ℝ (H s) (Φ s x) (0, 1), -fderiv ℝ (H s) (Φ s x) (1, 0)) (Icc 0 1) s

/-- `d_H(f, g) < ε` (Definitions 2.7 and 2.8): some Hamiltonian path from `f` to `g` has Hofer length `< ε`. -/
def HoferLT (f g : ℝ × ℝ → ℝ × ℝ) (ε : ℝ) : Prop :=
  ∃ Φ H, IsHamPath Φ H f g ∧
    ∫ s in (0 : ℝ)..1, (sSup (H s '' closedStrip) - sInf (H s '' closedStrip)) < ε

/-- DRAFT. Positive answer to Question 6.1 of arXiv:2507.04767 ("Is the map AP → \overline{BM} injective?"),
in the form: if smooth tables `a n`, `b n` converge uniformly to marked polygons `β₁`, `β₂` and the Hofer
distance of their billiard maps tends to 0, then `β₁`, `β₂` differ by an orientation-preserving isometry.
By Theorem 4.2 of the paper the map is computed by such sequences, so this implies injectivity. That
reduction is not formalized here: the map itself and the completion are not defined in this file. -/
def Statement : Prop :=
  ∀ β₁ β₂ : ℝ → ℂ, IsPolygon β₁ → IsPolygon β₂ →
  ∀ (a b : ℕ → ℝ → ℂ) (f g : ℕ → ℝ × ℝ → ℝ × ℝ),
    (∀ n, IsTable (a n)) → (∀ n, IsTable (b n)) →
    (∀ n, IsBilliardMap (a n) (f n)) → (∀ n, IsBilliardMap (b n) (g n)) →
    TendstoUniformly a β₁ atTop → TendstoUniformly b β₂ atTop →
    (∀ ε > 0, ∀ᶠ n in atTop, HoferLT (f n) (g n) ε) →
    ∃ c d : ℂ, ‖c‖ = 1 ∧ ∀ t, β₁ t = c * β₂ t + d

/-- Not proved in Lean: needs positivity of displacement energy on the annulus, absent from Mathlib. -/
theorem solution : Statement := by
  sorry

end Swarm
