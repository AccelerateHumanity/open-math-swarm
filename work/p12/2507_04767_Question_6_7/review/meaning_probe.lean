import Mathlib

open Set Filter Topology MeasureTheory intervalIntegral
open scoped ContDiff ENNReal

namespace Swarm

/-- The oriented area `det (z, w)` of two vectors of the plane `ℝ² = ℂ`. -/
def cross (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

/-- `γ` is (the 1-periodic extension to `ℝ` of) a continuous simple closed plane curve
`ℝ/ℤ → ℝ²` of length `1`, parametrized counterclockwise by arc length, which bounds a convex set.
The plane is `ℂ` with its Euclidean norm.
* `unitSpeed`: arc-length parametrization (the variation of `γ` on `[x, y]` is `y - x`);
  with period `1` this contains that the length is `1`.
* `bounds`: the image of `γ` is the boundary of a convex body `K`, and `γ` is counterclockwise:
  `K` lies to the left of every tangent vector of `γ`, wherever a tangent vector exists. -/
structure IsConvexCurve (γ : ℝ → ℂ) : Prop where
  continuous : Continuous γ
  periodic : Function.Periodic γ 1
  simple : InjOn γ (Ico 0 1)
  unitSpeed : HasUnitSpeedOn γ univ
  bounds : ∃ K : Set ℂ, Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty ∧
    frontier K = range γ ∧ ∀ q v, HasDerivAt γ v q → ∀ x ∈ K, 0 ≤ cross v (x - γ q)

/-- A billiard table (an element of the set `B` of the paper): a smooth counterclockwise
arc-length parametrization `γ : ℝ/ℤ → ℝ²` of the boundary of a convex body, of length `1` and of
everywhere positive curvature. -/
structure IsBilliardTable (γ : ℝ → ℂ) : Prop where
  convexCurve : IsConvexCurve γ
  smooth : ContDiff ℝ ∞ γ
  curvature_pos : ∀ q, 0 < cross (deriv γ q) (deriv (deriv γ) q)

/-- `Γ` is a smooth homotopy `Γ s`, `s ∈ [0,1]`, from `α` to `β` through billiard tables. -/
structure IsTableHomotopy (Γ : ℝ → ℝ → ℂ) (α β : ℝ → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ (Function.uncurry Γ) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
  table : ∀ s ∈ Icc (0 : ℝ) 1, IsBilliardTable (Γ s)
  start : Γ 0 = α
  finish : Γ 1 = β

/-- The length `∫₀¹ max_q ‖∂Γ_s/∂s (q)‖ ds` of a homotopy. -/
noncomputable def homotopyLength (Γ : ℝ → ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ s in Icc (0 : ℝ) 1, ⨆ q : ℝ, ‖derivWithin (fun t => Γ t q) (Icc (0 : ℝ) 1) s‖ₑ

/-- The geometric distance `d_B` (Definition 2.2 of the paper): the infimum of the lengths of the
smooth homotopies through billiard tables. -/
noncomputable def dB (α β : ℝ → ℂ) : ℝ≥0∞ :=
  ⨅ (Γ : ℝ → ℝ → ℂ) (_ : IsTableHomotopy Γ α β), homotopyLength Γ

/-- Question 6.7 of M. Berezovik, K. Kliakhandler, Y. Ostrover, L. Polterovich, "Billiards and
Hofer's Geometry", arXiv:2507.04767, answered affirmatively: for every continuous simple closed
plane counterclockwise arc-length parametrized curve `C` of length `1` bounding a convex set there
is a sequence of billiard tables `α i` which is Cauchy in the `d_B`-distance and which
`C⁰`-converges to `C`. -/
def Statement : Prop :=
  ∀ C : ℝ → ℂ, IsConvexCurve C →
    ∃ α : ℕ → ℝ → ℂ, (∀ i, IsBilliardTable (α i)) ∧
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, dB (α m) (α n) < ε) ∧
      TendstoUniformly α C atTop

-- 1. which infinity is used, and what unit speed says
example : (∞ : WithTop ℕ∞) = ((⊤ : ℕ∞) : WithTop ℕ∞) := rfl
example (γ : ℝ → ℂ) (h : IsBilliardTable γ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ := h.smooth
example (Γ α β) (h : IsTableHomotopy Γ α β) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry Γ) (Icc (0 : ℝ) 1 ×ˢ univ) := h.smooth
example (γ : ℝ → ℂ) (h : IsConvexCurve γ) (x y : ℝ) (hxy : x ≤ y) :
    eVariationOn γ (Icc x y) = ENNReal.ofReal (y - x) := by
  have := h.unitSpeed (mem_univ x) (mem_univ y)
  simpa using this

-- 2. a reversed (clockwise) table is not a table
example (γ : ℝ → ℂ) (h : IsBilliardTable γ) : ¬ IsBilliardTable (fun q => γ (-q)) := by
  intro h'
  have a := h.curvature_pos 0
  have b := h'.curvature_pos 0
  have e1 : deriv (fun q => γ (-q)) = fun q => -deriv γ (-q) := by
    ext1 q; exact deriv_comp_neg γ q
  rw [e1] at b
  have e2 : deriv (fun q => -deriv γ (-q)) 0 = deriv (deriv γ) 0 := by
    have := deriv_comp_neg (deriv γ) 0
    rw [deriv.fun_neg, this]; simp
  rw [e2] at b
  simp [cross] at a b
  linarith

-- 3. Lemma 5.1 of the paper holds for this dB, so dB is not degenerate
theorem lemma51 (α β : ℝ → ℂ) (q : ℝ) : ‖β q - α q‖ₑ ≤ dB α β := by
  unfold dB
  refine le_iInf₂ fun Γ h => ?_
  have hs : ContDiffOn ℝ 1 (fun t => Γ t q) (Icc 0 1) := by
    have h1 : ContDiffOn ℝ 1 (Function.uncurry Γ) (Icc (0 : ℝ) 1 ×ˢ univ) :=
      h.smooth.of_le (by exact_mod_cast le_top)
    exact h1.comp (f := fun t : ℝ => (t, q)) (by fun_prop) (fun t ht => ⟨ht, mem_univ _⟩)
  have hd : ContinuousOn (derivWithin (fun t => Γ t q) (Icc 0 1)) (Icc 0 1) :=
    hs.continuousOn_derivWithin (uniqueDiffOn_Icc one_pos) le_rfl
  have hi : IntervalIntegrable (derivWithin (fun t => Γ t q) (Icc 0 1)) volume 0 1 :=
    (hd.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have hf : ∫ t in (0:ℝ)..1, derivWithin (fun t => Γ t q) (Icc 0 1) t = Γ 1 q - Γ 0 q := by
    apply integral_eq_sub_of_hasDerivAt_of_le zero_le_one hs.continuousOn _ hi
    intro t ht
    exact ((hs.differentiableOn one_ne_zero t ⟨ht.1.le, ht.2.le⟩).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  rw [← h.start, ← h.finish, ← hf, integral_of_le zero_le_one]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  unfold homotopyLength
  refine (lintegral_mono_set Ioc_subset_Icc_self).trans ?_
  exact lintegral_mono fun s => le_iSup (fun q => ‖derivWithin (fun t => Γ t q) (Icc (0:ℝ) 1) s‖ₑ) q

#print axioms lemma51
end Swarm
