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

/-- What a proof of `Statement` must contain: the volume of the complement of a sum of two
hyperbolic one-row motifs does not depend on the hyperbolic structure (Mostow-Prasad rigidity at
the level of volumes, for these cusped manifolds). -/
theorem Statement.volume_unique (h : Statement) (m₁ m₂ : Motif) {v₁ v₂ v v' : ℝ}
    (h₁ : HasHyperbolicVolume ↥(m₁.knotᶜ) v₁) (h₂ : HasHyperbolicVolume ↥(m₂.knotᶜ) v₂)
    (hv : HasHyperbolicVolume ↥((sumKnot m₁ m₂)ᶜ) v)
    (hv' : HasHyperbolicVolume ↥((sumKnot m₁ m₂)ᶜ) v') : v = v' :=
  (h m₁ m₂ v₁ v₂ v h₁ h₂ hv).trans (h m₁ m₂ v₁ v₂ v' h₁ h₂ hv').symm

/-- A unimodular 2 x 2 matrix of trace 2 fixes a nonzero vector (coordinates). -/
theorem exists_fixed (p q r m : ℂ) (hd : p * m - q * r = 1) (ht : p + m = 2) :
    ∃ x y : ℂ, ¬(x = 0 ∧ y = 0) ∧ p * x + q * y = x ∧ r * x + m * y = y := by
  by_cases hq : q = 0
  · subst hq
    have hp : p = 1 := by
      have : (p - 1) ^ 2 = 0 := by linear_combination p * ht - hd
      exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
    refine ⟨0, 1, by simp, by ring, ?_⟩
    linear_combination ht - hp
  · refine ⟨q, 1 - p, fun h => hq h.1, by ring, ?_⟩
    linear_combination ht - hd

open Matrix in
/-- The algebraic core of Adams' theorem: two unimodular matrices of trace 2 whose product has
trace 2 or -2, and which have no common nonzero fixed vector, are simultaneously conjugate to the
standard generators of the level-2 congruence group. So the holonomy of a thrice-punctured sphere is
unique up to conjugation, and conjugate into real matrices: it preserves a hyperbolic plane. -/
theorem thricePunctured_unique (a b : Matrix (Fin 2) (Fin 2) ℂ)
    (had : a.det = 1) (hbd : b.det = 1) (hat : a.trace = 2) (hbt : b.trace = 2)
    (habt : (a * b).trace = 2 ∨ (a * b).trace = -2)
    (hirr : ∀ u : Fin 2 → ℂ, a *ᵥ u = u → b *ᵥ u = u → u = 0) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℂ, P.det ≠ 0 ∧
      a * P = P * !![1, 1; 0, 1] ∧ b * P = P * !![1, 0; -4, 1] := by
  obtain ⟨p, q, r, m, rfl⟩ : ∃ p q r m, a = !![p, q; r, m] := ⟨_, _, _, _, eta_fin_two a⟩
  obtain ⟨e, f, g, h, rfl⟩ : ∃ e f g h, b = !![e, f; g, h] := ⟨_, _, _, _, eta_fin_two b⟩
  rw [det_fin_two_of] at had hbd
  rw [mul_fin_two] at habt
  rw [trace_fin_two_of] at hat hbt habt
  have irr : ∀ x y : ℂ, p * x + q * y = x → r * x + m * y = y → e * x + f * y = x →
      g * x + h * y = y → x = 0 ∧ y = 0 := by
    intro x y h1 h2 h3 h4
    have := hirr ![x, y] (by ext i; fin_cases i <;> simp [mulVec, dotProduct, h1, h2])
      (by ext i; fin_cases i <;> simp [mulVec, dotProduct, h3, h4])
    exact ⟨congrFun this 0, congrFun this 1⟩
  obtain ⟨x, y, hv, a0, a1⟩ := exists_fixed p q r m had hat
  obtain ⟨z, w, hw, b0, b1⟩ := exists_fixed e f g h hbd hbt
  obtain ⟨D, hDd⟩ : ∃ D, D = x * w - y * z := ⟨_, rfl⟩
  have hD : D ≠ 0 := by
    intro h0
    rw [hDd] at h0
    apply hv
    by_cases hz : z = 0
    · have hw' : w ≠ 0 := fun h' => hw ⟨hz, h'⟩
      refine irr x y a0 a1 (mul_left_cancel₀ hw' ?_) (mul_left_cancel₀ hw' ?_)
      · linear_combination y * b0 + (e - 1) * h0
      · linear_combination y * b1 + g * h0
    · refine irr x y a0 a1 (mul_left_cancel₀ hz ?_) (mul_left_cancel₀ hz ?_)
      · linear_combination x * b0 - f * h0
      · linear_combination x * b1 - (h - 1) * h0
  obtain ⟨s, hs⟩ : ∃ s, s = (p * z + q * w) * w - (r * z + m * w) * z := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = x * (g * x + h * y) - y * (e * x + f * y) := ⟨_, rfl⟩
  have A0 : D * (p * z + q * w) = D * z + s * x := by
    rw [hs, hDd]
    linear_combination -z * (z * (y * hat - a1) + w * (a0 - x * hat))
  have A1 : D * (r * z + m * w) = D * w + s * y := by
    rw [hs, hDd]
    linear_combination -w * (z * (y * hat - a1) + w * (a0 - x * hat))
  have B0 : D * (e * x + f * y) = D * x + t * z := by
    rw [ht, hDd]
    linear_combination x * (x * (w * hbt - b1) + y * (b0 - z * hbt))
  have B1 : D * (g * x + h * y) = D * y + t * w := by
    rw [ht, hDd]
    linear_combination y * (x * (w * hbt - b1) + y * (b0 - z * hbt))
  have hT : D ^ 2 * (p * e + q * g + (r * f + m * h)) = 2 * D ^ 2 + s * t := by
    linear_combination (p * w - r * z) * B0 + (q * w - m * z) * B1 + D * (x * r - y * p) * b0 +
      D * (x * m - y * q) * b1 + D * w * a0 - D * z * a1 + x * A1 - y * A0 - t * hs +
      (D * (p * e + q * g + (r * f + m * h)) - 2 * D) * hDd
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hw (irr z w (mul_left_cancel₀ hD (by linear_combination A0))
      (mul_left_cancel₀ hD (by linear_combination A1)) b0 b1)
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hv (irr x y a0 a1 (mul_left_cancel₀ hD (by linear_combination B0))
      (mul_left_cancel₀ hD (by linear_combination B1)))
  have hst : s * t = -4 * D ^ 2 := by
    rcases habt with h2 | h2
    · exact absurd (by linear_combination D ^ 2 * h2 - hT : s * t = 0) (mul_ne_zero hs0 ht0)
    · linear_combination D ^ 2 * h2 - hT
  have C0 : e * (s * x) + f * (s * y) = s * x - 4 * (D * z) :=
    mul_left_cancel₀ hD (by linear_combination s * B0 + z * hst)
  have C1 : g * (s * x) + h * (s * y) = s * y - 4 * (D * w) :=
    mul_left_cancel₀ hD (by linear_combination s * B1 + w * hst)
  refine ⟨!![s * x, D * z; s * y, D * w], ?_, ?_, ?_⟩
  · rw [det_fin_two_of]
    have : s * x * (D * w) - D * z * (s * y) = s * D * D := by rw [hDd]; ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero hs0 hD) hD
  · rw [mul_fin_two, mul_fin_two]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination s * a0
    · linear_combination A0
    · linear_combination s * a1
    · linear_combination A1
  · rw [mul_fin_two, mul_fin_two]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination C0
    · linear_combination D * b0
    · linear_combination C1
    · linear_combination D * b1

/- DRAFT, not a proof of the conjecture. Missing from Mathlib: the loop theorem, Adams' theorem
that an incompressible thrice-punctured sphere is totally geodesic up to isotopy, cutting and gluing
of hyperbolic manifolds along geodesic boundary, and Mostow-Prasad rigidity with cusps. -/
theorem solution : Statement := by
  sorry

end Swarm
