import Mathlib

namespace Swarm

open MeasureTheory

/-- The upper half-space model of hyperbolic 3-space. -/
abbrev H3 : Type := {p : ℝ × ℝ × ℝ // 0 < p.2.2}

/-- The hyperbolic cosine of the hyperbolic distance on `H3`. -/
noncomputable def coshDist (p q : H3) : ℝ :=
  1 + ((p.1.1 - q.1.1) ^ 2 + (p.1.2.1 - q.1.2.1) ^ 2 + (p.1.2.2 - q.1.2.2) ^ 2)
    / (2 * p.1.2.2 * q.1.2.2)

/-- The hyperbolic volume of a subset of `H3` (density `z⁻³`). -/
noncomputable def hypVol (F : Set H3) : ENNReal :=
  ∫⁻ p in (Subtype.val '' F : Set (ℝ × ℝ × ℝ)), ENNReal.ofReal (1 / p.2.2 ^ 3)

/-- The orbit relation of a group of permutations of `H3`. -/
def orbitSetoid (Γ : Subgroup (Equiv.Perm H3)) : Setoid H3 where
  r p q := ∃ g ∈ Γ, g p = q
  iseqv :=
    { refl := fun p => ⟨1, Γ.one_mem, rfl⟩
      symm := by
        rintro p q ⟨g, hg, rfl⟩
        exact ⟨g⁻¹, Γ.inv_mem hg, by simp⟩
      trans := by
        rintro p q r ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
        exact ⟨h * g, Γ.mul_mem hh hg, rfl⟩ }

/-- `X` is homeomorphic to a complete hyperbolic 3-manifold `H3 / Γ` of finite volume `v`: `Γ` is a
group of isometries acting freely and discontinuously, with a strict measurable fundamental domain
of volume `v`. -/
def HasHyperbolicVolume (X : Type) [TopologicalSpace X] (v : ℝ) : Prop :=
  0 < v ∧ ∃ Γ : Subgroup (Equiv.Perm H3),
    (∀ g ∈ Γ, ∀ p q, coshDist (g p) (g q) = coshDist p q) ∧
    (∀ p, ∃ r : ℝ, 1 < r ∧ ∀ g ∈ Γ, coshDist p (g p) < r → g = 1) ∧
    Nonempty (X ≃ₜ Quotient (orbitSetoid Γ)) ∧
    ∃ F : Set H3, MeasurableSet F ∧ (∀ p, ∃! g : Γ, g.1 p ∈ F) ∧ hypVol F = ENNReal.ofReal v

/-- The open thickened torus: course coordinate, wale coordinate, thickness. -/
abbrev ThickTorus : Type := AddCircle (1 : ℝ) × AddCircle (1 : ℝ) × Set.Ioo (0 : ℝ) 1

/-- A one-row motif cut open along its distinguished meridional annulus `x = 0`: a smooth embedded
arc from `(0, 0, 1/2)` to `(1, 0, 1/2)`, straight near its ends, with interior in `0 < x < 1`, whose
wale coordinate `y` (lifted to the reals) has total winding zero. Every `m × 1` swatch gives one. The
class is larger than that of swatches: the band-surgery construction is not encoded. -/
structure Motif where
  x : ℝ → ℝ
  y : ℝ → ℝ
  z : ℝ → ℝ
  smooth_x : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) x
  smooth_y : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) y
  smooth_z : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) z
  immersed : ∀ t ∈ Set.Icc (0 : ℝ) 1, (deriv x t, deriv y t, deriv z t) ≠ 0
  start : ∃ ε > 0, ∀ t, |t| < ε → x t = t ∧ y t = 0 ∧ z t = 1 / 2
  finish : ∃ ε > 0, ∀ t, |t - 1| < ε → x t = t ∧ y t = 0 ∧ z t = 1 / 2
  interior : ∀ t ∈ Set.Ioo (0 : ℝ) 1, x t ∈ Set.Ioo (0 : ℝ) 1
  thick : ∀ t ∈ Set.Icc (0 : ℝ) 1, z t ∈ Set.Ioo (0 : ℝ) 1
  embedded : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, x s = x t →
    (y s : AddCircle (1 : ℝ)) = (y t : AddCircle (1 : ℝ)) → z s = z t → s = t

/-- The knot in the thickened torus obtained by closing up a motif. -/
def Motif.knot (m : Motif) : Set ThickTorus :=
  {p | ∃ t ∈ Set.Icc (0 : ℝ) 1, p.1 = (m.x t : AddCircle (1 : ℝ)) ∧
    p.2.1 = (m.y t : AddCircle (1 : ℝ)) ∧ (p.2.2 : ℝ) = m.z t}

/-- The knot of the meridional annulus sum: the first motif occupies `0 ≤ x ≤ 1/2`, the second
`1/2 ≤ x ≤ 1`. -/
def sumKnot (m₁ m₂ : Motif) : Set ThickTorus :=
  {p | ∃ t ∈ Set.Icc (0 : ℝ) 1,
    (p.1 = ((m₁.x t / 2 : ℝ) : AddCircle (1 : ℝ)) ∧
      p.2.1 = (m₁.y t : AddCircle (1 : ℝ)) ∧ (p.2.2 : ℝ) = m₁.z t) ∨
    (p.1 = (((1 + m₂.x t) / 2 : ℝ) : AddCircle (1 : ℝ)) ∧
      p.2.1 = (m₂.y t : AddCircle (1 : ℝ)) ∧ (p.2.2 : ℝ) = m₂.z t)}

/-- arXiv:2510.08384, Conjecture 5.2, for the larger class of all one-row motifs: if the complements
of both knots and of their meridional annulus sum in the thickened torus (that is, the complements
in the 3-sphere of the 3-component links obtained by adding the Hopf link) are hyperbolic, then the
volume of the sum is the sum of the volumes. -/
def Statement : Prop :=
  ∀ (m₁ m₂ : Motif) (v₁ v₂ v : ℝ),
    HasHyperbolicVolume ↥(m₁.knotᶜ) v₁ → HasHyperbolicVolume ↥(m₂.knotᶜ) v₂ →
    HasHyperbolicVolume ↥((sumKnot m₁ m₂)ᶜ) v → v = v₁ + v₂

/- DRAFT. Missing from Mathlib: the loop theorem, Adams' theorem that an incompressible
thrice-punctured sphere is totally geodesic up to isotopy, cutting and gluing of hyperbolic
manifolds along geodesic boundary, and Mostow-Prasad rigidity. -/
theorem solution : Statement := by
  sorry

end Swarm
