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

/-- The unit vector with angle `x`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

lemma e_re (x : ℝ) : (e x).re = Real.cos x := by simp [e, Complex.exp_ofReal_mul_I_re]
lemma e_im (x : ℝ) : (e x).im = Real.sin x := by simp [e, Complex.exp_ofReal_mul_I_im]
lemma norm_e (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I x
lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp [e, add_mul, Complex.exp_add]
lemma e_two_pi (x : ℝ) : e (x + 2 * Real.pi) = e x := by
  apply Complex.ext <;> simp [e_re, e_im]
lemma e_contDiff : ContDiff ℝ ∞ e := by
  unfold e
  exact ((Complex.ofRealCLM.contDiff).mul contDiff_const).cexp
lemma e_cont : Continuous e := e_contDiff.continuous
lemma e_hasDeriv (x : ℝ) : HasDerivAt e (Complex.I * e x) x := by
  have h : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) (1 * Complex.I) x :=
    (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const _
  have := h.cexp
  unfold e
  convert this using 1
  ring

lemma cross_sub_right (z a b : ℂ) : cross z (a - b) = cross z a - cross z b := by
  simp [cross]; ring
lemma cross_e_e (a b : ℝ) : cross (e a) (e b) = Real.sin (b - a) := by
  simp [cross, e_re, e_im, Real.sin_sub]; ring
lemma cross_cont : Continuous (fun p : ℂ × ℂ => cross p.1 p.2) := by
  unfold cross; fun_prop

lemma abs_cross_le (z w : ℂ) : |cross z w| ≤ ‖z‖ * ‖w‖ := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  unfold cross
  nlinarith [sq_nonneg (z.re * w.re + z.im * w.im)]

lemma cross_hasDeriv {f g : ℝ → ℂ} {f' g' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => cross (f t) (g t)) (cross f' (g x) + cross (f x) g') x := by
  have r1 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf)
  have r2 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf)
  have r3 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hg)
  have r4 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hg)
  have := (r1.mul r4).sub (r2.mul r3)
  exact this.congr_deriv (by simp [cross]; ring)

attribute [irreducible] e
