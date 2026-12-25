import Mathlib

open scoped ENNReal InnerProductSpace
open Filter Topology

namespace Swarm

/-- The Bishop-Phelps-Bollobas property (BPBp) for operators, for the pair `(X, Y)` of normed
spaces over `𝕜` (Acosta, Aron, Garcia, Maestre 2008; Section 1 of arXiv:2512.10442): for every
`ε > 0` there is `0 < η < ε` such that whenever `T ∈ L(X, Y)` has norm one and `x ∈ S_X` satisfies
`‖T x‖ > 1 - η`, there are `S ∈ L(X, Y)` and `x₀ ∈ S_X` with `‖S‖ = ‖S x₀‖ = 1`,
`‖S - T‖ < ε` and `‖x - x₀‖ < ε`. -/
def HasBPBp (𝕜 : Type*) [RCLike 𝕜] (X Y : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η < ε ∧ ∀ T : X →L[𝕜] Y, ‖T‖ = 1 → ∀ x : X, ‖x‖ = 1 →
    1 - η < ‖T x‖ → ∃ (S : X →L[𝕜] Y) (x₀ : X), ‖x₀‖ = 1 ∧ ‖S‖ = 1 ∧ ‖S x₀‖ = 1 ∧
      ‖S - T‖ < ε ∧ ‖x - x₀‖ < ε

/-- `S` is range strongly exposing (Definition 1.2 of arXiv:2512.10442): there is `x₀ ∈ S_X` such
that every sequence `(x_n)` in `B_X` with `‖S x_n‖ → ‖S‖` has a subsequence along which
`S x_n → λ S x₀` for some scalar `λ` of modulus one. -/
def IsRSE (𝕜 : Type*) [RCLike 𝕜] {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (S : X →L[𝕜] Y) : Prop :=
  ∃ x₀ : X, ‖x₀‖ = 1 ∧ ∀ x : ℕ → X, (∀ n, ‖x n‖ ≤ 1) →
    Tendsto (fun n => ‖S (x n)‖) atTop (𝓝 ‖S‖) →
    ∃ (σ : ℕ → ℕ) (c : 𝕜), StrictMono σ ∧ ‖c‖ = 1 ∧
      Tendsto (fun n => S (x (σ n))) atTop (𝓝 (c • S x₀))

/-- The Bishop-Phelps-Bollobas property for range strongly exposing operators
(BPBp-RSE, Definition 1.5 of arXiv:2512.10442): as the BPBp, with `S` range strongly exposing. -/
def HasBPBpRSE (𝕜 : Type*) [RCLike 𝕜] (X Y : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η < ε ∧ ∀ T : X →L[𝕜] Y, ‖T‖ = 1 → ∀ x : X, ‖x‖ = 1 →
    1 - η < ‖T x‖ → ∃ (S : X →L[𝕜] Y) (x₀ : X), IsRSE 𝕜 S ∧ ‖x₀‖ = 1 ∧ ‖S‖ = 1 ∧ ‖S x₀‖ = 1 ∧
      ‖S - T‖ < ε ∧ ‖x - x₀‖ < ε

/-- The positive answer to Question 5.11 of arXiv:2512.10442 over the scalar field `𝕜`
(`ℝ` or `ℂ`), for the classical BPBp: every pair `(X, Y)` of Banach spaces with `X`
finite-dimensional and `Y` uniformly convex has the BPBp. -/
def StatementOver (𝕜 : Type) [RCLike 𝕜] : Prop :=
  ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] [UniformConvexSpace Y],
    HasBPBp 𝕜 X Y

/-! ### Arithmetic and inner product lemmas -/

section inner
variable {𝕜 : Type} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

lemma norm_add_real_smul_sq (z w : H) (t : ℝ) :
    ‖z + (t : 𝕜) • w‖ ^ 2 = ‖z‖ ^ 2 + 2 * t * RCLike.re (inner 𝕜 z w) + t ^ 2 * ‖w‖ ^ 2 := by
  rw [@norm_add_sq 𝕜, inner_smul_right, norm_smul, RCLike.norm_ofReal, RCLike.re_ofReal_mul,
    mul_pow, sq_abs]
  ring

/-- Exact three-point identity for the fourth power of a Hilbert norm. -/
lemma three_point (z w : H) (t₁ t₂ : ℝ) :
    t₂ * ‖z + (t₁ : 𝕜) • w‖ ^ 4 + t₁ * ‖z + ((-t₂ : ℝ) : 𝕜) • w‖ ^ 4 - (t₁ + t₂) * ‖z‖ ^ 4 =
      t₁ * t₂ * (t₁ + t₂) * (4 * (RCLike.re (inner 𝕜 z w)) ^ 2 + 2 * ‖z‖ ^ 2 * ‖w‖ ^ 2
        + 4 * RCLike.re (inner 𝕜 z w) * ‖w‖ ^ 2 * (t₁ - t₂)
        + ‖w‖ ^ 4 * (t₁ ^ 2 - t₁ * t₂ + t₂ ^ 2)) := by
  have h1 := norm_add_real_smul_sq (𝕜 := 𝕜) z w t₁
  have h2 := norm_add_real_smul_sq (𝕜 := 𝕜) z w (-t₂)
  have e1 : ‖z + (t₁ : 𝕜) • w‖ ^ 4 = (‖z + (t₁ : 𝕜) • w‖ ^ 2) ^ 2 := by ring
  have e2 : ‖z + ((-t₂ : ℝ) : 𝕜) • w‖ ^ 4 = (‖z + ((-t₂ : ℝ) : 𝕜) • w‖ ^ 2) ^ 2 := by ring
  rw [e1, e2, h1, h2]
  ring

lemma three_point_ge (z w : H) {t₁ t₂ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) :
    t₁ * t₂ * (t₁ + t₂) * (2 * ‖z‖ ^ 2 * ‖w‖ ^ 2) ≤
    t₂ * ‖z + (t₁ : 𝕜) • w‖ ^ 4 + t₁ * ‖z + ((-t₂ : ℝ) : 𝕜) • w‖ ^ 4 - (t₁ + t₂) * ‖z‖ ^ 4 := by
  rw [three_point]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith [sq_nonneg (2 * RCLike.re (inner 𝕜 z w) + ‖w‖ ^ 2 * (t₁ - t₂)),
    mul_nonneg (mul_nonneg h₁.le h₂.le) (pow_nonneg (norm_nonneg w) 4)]

variable (𝕜) in
include 𝕜 in
lemma clarkson4 (z w : H) : ‖z + w‖ ^ 4 + ‖z - w‖ ^ 4 ≤ 8 * (‖z‖ ^ 4 + ‖w‖ ^ 4) := by
  have h := parallelogram_law_with_norm 𝕜 z w
  have h' : ‖z + w‖ ^ 2 + ‖z - w‖ ^ 2 = 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by nlinarith
  have e : ‖z + w‖ ^ 4 + ‖z - w‖ ^ 4 ≤ (‖z + w‖ ^ 2 + ‖z - w‖ ^ 2) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg ‖z + w‖) (sq_nonneg ‖z - w‖)]
  rw [h'] at e
  nlinarith [sq_nonneg (‖z‖ ^ 2 - ‖w‖ ^ 2)]
end inner

/-! ### The range space -/

section range
variable (𝕜 : Type) [RCLike 𝕜]

/-- The ambient `ℓ₄`-sum of two-dimensional Hilbert spaces. -/
noncomputable abbrev Amb := lp (fun _ : ℕ × Bool => EuclideanSpace 𝕜 (Fin 2)) 4

/-- The parameters `η_n = 1/(n+1)`. -/
noncomputable def eta (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma eta_pos (n : ℕ) : 0 < eta n := by unfold eta; positivity
lemma eta_le (n : ℕ) : eta n ≤ 1 := by
  unfold eta; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]

instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The range space `Y`: the `ℓ₄`-sum over `n` of the planes `𝕜²` with the norms
`N_n(a, b)⁴ = (|a|² + η_n² |b|²)² + |b|⁴`, realised as a closed subspace of `Amb 𝕜`. -/
def Cod : Submodule 𝕜 (Amb 𝕜) where
  carrier := {f | ∀ n, f (n, false) 1 = (eta n : 𝕜) * f (n, true) 0 ∧ f (n, true) 1 = 0}
  zero_mem' := fun n => by simp
  add_mem' := fun {f g} hf hg n => by
    simp [(hf n).1, (hf n).2, (hg n).1, (hg n).2, mul_add]
  smul_mem' := fun c f hf n => by
    simp [(hf n).1, (hf n).2]; ring

variable {𝕜}

lemma lp_hasSum (f : Amb 𝕜) : HasSum (fun i => ‖f i‖ ^ 4) (‖f‖ ^ 4) := by
  have h := lp.hasSum_norm (p := 4) (by norm_num) f
  have e : (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) := by norm_num
  simpa only [e, Real.rpow_natCast] using h

lemma coord_continuous (i : ℕ × Bool) (j : Fin 2) : Continuous (fun f : Amb 𝕜 => f i j) := by
  have : LipschitzWith 1 (fun f : Amb 𝕜 => f i) := by
    refine LipschitzWith.of_dist_le_mul fun f g => ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← Pi.sub_apply, ← lp.coeFn_sub]
    exact lp.norm_apply_le_norm (by norm_num) (f - g) i
  exact (EuclideanSpace.proj (𝕜 := 𝕜) j).continuous.comp this.continuous

lemma cod_closed : IsClosed (Cod 𝕜 : Set (Amb 𝕜)) := by
  have : (Cod 𝕜 : Set (Amb 𝕜)) =
    ⋂ n, {f | f (n, false) 1 = (eta n : 𝕜) * f (n, true) 0 ∧ f (n, true) 1 = 0} := by
    ext f; simp [Cod]
  rw [this]
  exact isClosed_iInter fun n =>
    (isClosed_eq (coord_continuous _ _) (continuous_const.mul (coord_continuous _ _))).inter
      (isClosed_eq (coord_continuous _ _) continuous_const)

instance : CompleteSpace (Cod 𝕜) := cod_closed.completeSpace_coe

instance : UniformConvexSpace (Cod 𝕜) where
  uniform_convex := fun ε hε => by
    refine ⟨min 1 (ε ^ 4 / 32), by positivity, fun x hx y hy hxy => ?_⟩
    have key : ‖(x : Amb 𝕜) + (y : Amb 𝕜)‖ ^ 4 + ‖(x : Amb 𝕜) - (y : Amb 𝕜)‖ ^ 4 ≤
        8 * (‖(x : Amb 𝕜)‖ ^ 4 + ‖(y : Amb 𝕜)‖ ^ 4) :=
      hasSum_le (fun i => clarkson4 𝕜 ((x : Amb 𝕜) i) ((y : Amb 𝕜) i))
        ((lp_hasSum ((x : Amb 𝕜) + (y : Amb 𝕜))).add (lp_hasSum ((x : Amb 𝕜) - (y : Amb 𝕜))))
        (((lp_hasSum (x : Amb 𝕜)).add (lp_hasSum (y : Amb 𝕜))).mul_left 8)
    have hx' : ‖(x : Amb 𝕜)‖ = 1 := hx
    have hy' : ‖(y : Amb 𝕜)‖ = 1 := hy
    have hxy' : ε ≤ ‖(x : Amb 𝕜) - (y : Amb 𝕜)‖ := hxy
    change ‖(x : Amb 𝕜) + (y : Amb 𝕜)‖ ≤ _
    rw [hx', hy'] at key
    have h4 : ε ^ 4 ≤ ‖(x : Amb 𝕜) - (y : Amb 𝕜)‖ ^ 4 := pow_le_pow_left₀ hε.le hxy' 4
    set N := ‖(x : Amb 𝕜) + (y : Amb 𝕜)‖
    set d := min 1 (ε ^ 4 / 32)
    have hd1 : d ≤ 1 := min_le_left _ _
    have hd2 : d ≤ ε ^ 4 / 32 := min_le_right _ _
    have hd0 : 0 < d := by positivity
    by_contra hcon
    push Not at hcon
    have : (2 - d) ^ 4 < N ^ 4 := pow_lt_pow_left₀ hcon (by linarith) (by norm_num)
    have h5 : 16 - 32 * d ≤ (2 - d) ^ 4 := by
      have : (2 - d) ^ 4 = 16 - 32 * d + d ^ 2 * (8 * (1 - d) + 16 + d ^ 2) := by ring
      rw [this]
      have : 0 ≤ d ^ 2 * (8 * (1 - d) + 16 + d ^ 2) := by
        have : 0 ≤ 1 - d := by linarith
        positivity
      linarith
    linarith

/-- First coordinate of the `n`-th plane. -/
def ca (n : ℕ) (y : Cod 𝕜) : 𝕜 := (y : Amb 𝕜) (n, false) 0
/-- Second coordinate of the `n`-th plane. -/
def cb (n : ℕ) (y : Cod 𝕜) : 𝕜 := (y : Amb 𝕜) (n, true) 0

lemma ca_add (n) (y z : Cod 𝕜) : ca n (y + z) = ca n y + ca n z := by simp [ca]
lemma cb_add (n) (y z : Cod 𝕜) : cb n (y + z) = cb n y + cb n z := by simp [cb]
lemma ca_sub (n) (y z : Cod 𝕜) : ca n (y - z) = ca n y - ca n z := by simp [ca]
lemma cb_sub (n) (y z : Cod 𝕜) : cb n (y - z) = cb n y - cb n z := by simp [cb]
lemma ca_smul (n) (c : 𝕜) (y : Cod 𝕜) : ca n (c • y) = c * ca n y := by simp [ca]
lemma cb_smul (n) (c : 𝕜) (y : Cod 𝕜) : cb n (c • y) = c * cb n y := by simp [cb]
lemma ca_le (n) (y : Cod 𝕜) : ‖ca n y‖ ≤ ‖y‖ :=
  (PiLp.norm_apply_le _ _).trans (lp.norm_apply_le_norm (by norm_num) (y : Amb 𝕜) _)
lemma cb_le (n) (y : Cod 𝕜) : ‖cb n y‖ ≤ ‖y‖ :=
  (PiLp.norm_apply_le _ _).trans (lp.norm_apply_le_norm (by norm_num) (y : Amb 𝕜) _)

lemma cod_norm_sq_a (n) (y : Cod 𝕜) :
    ‖(y : Amb 𝕜) (n, false)‖ ^ 2 = ‖ca n y‖ ^ 2 + eta n ^ 2 * ‖cb n y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, (y.2 n).1, norm_mul, RCLike.norm_ofReal,
    mul_pow, sq_abs]; rfl

lemma cod_eq_b (n) (y : Cod 𝕜) :
    (y : Amb 𝕜) (n, true) = EuclideanSpace.single (0 : Fin 2) (cb n y) := by
  ext j; fin_cases j
  · simp [cb]
  · simpa using (y.2 n).2

/-- Main convexity estimate in `Y`. -/
lemma cod_three (n : ℕ) (v w : Cod 𝕜) {t₁ t₂ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) :
    t₁ * t₂ * (t₁ + t₂) * (4 * (RCLike.re (inner 𝕜 (cb n v) (cb n w))) ^ 2
        + 2 * ‖cb n v‖ ^ 2 * ‖cb n w‖ ^ 2
        + 4 * RCLike.re (inner 𝕜 (cb n v) (cb n w)) * ‖cb n w‖ ^ 2 * (t₁ - t₂)
        + ‖cb n w‖ ^ 4 * (t₁ ^ 2 - t₁ * t₂ + t₂ ^ 2)
        + 2 * ‖ca n v‖ ^ 2 * (eta n ^ 2 * ‖cb n w‖ ^ 2)) ≤
    t₂ * ‖v + (t₁ : 𝕜) • w‖ ^ 4 + t₁ * ‖v + ((-t₂ : ℝ) : 𝕜) • w‖ ^ 4 - (t₁ + t₂) * ‖v‖ ^ 4 := by
  let F : ℕ × Bool → ℝ := fun i =>
    t₂ * ‖(v : Amb 𝕜) i + (t₁ : 𝕜) • (w : Amb 𝕜) i‖ ^ 4
      + t₁ * ‖(v : Amb 𝕜) i + ((-t₂ : ℝ) : 𝕜) • (w : Amb 𝕜) i‖ ^ 4
      - (t₁ + t₂) * ‖(v : Amb 𝕜) i‖ ^ 4
  have hs : HasSum F (t₂ * ‖v + (t₁ : 𝕜) • w‖ ^ 4 + t₁ * ‖v + ((-t₂ : ℝ) : 𝕜) • w‖ ^ 4
      - (t₁ + t₂) * ‖v‖ ^ 4) :=
    (((lp_hasSum ((v : Amb 𝕜) + (t₁ : 𝕜) • (w : Amb 𝕜))).mul_left t₂).add
      ((lp_hasSum ((v : Amb 𝕜) + ((-t₂ : ℝ) : 𝕜) • (w : Amb 𝕜))).mul_left t₁)).sub
      ((lp_hasSum (v : Amb 𝕜)).mul_left (t₁ + t₂))
  have hF : ∀ i, 0 ≤ F i := fun i =>
    le_trans (by positivity) (three_point_ge (𝕜 := 𝕜) ((v : Amb 𝕜) i) ((w : Amb 𝕜) i) h₁ h₂)
  have h2 := sum_le_hasSum {(n, false), (n, true)} (fun i _ => hF i) hs
  rw [Finset.sum_pair (by simp)] at h2
  refine le_trans ?_ h2
  have ha : t₁ * t₂ * (t₁ + t₂) * (2 * ‖ca n v‖ ^ 2 * (eta n ^ 2 * ‖cb n w‖ ^ 2)) ≤
      F (n, false) := by
    refine le_trans ?_ (three_point_ge (𝕜 := 𝕜) ((v : Amb 𝕜) (n, false)) ((w : Amb 𝕜) (n, false)) h₁ h₂)
    rw [cod_norm_sq_a, cod_norm_sq_a]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := mul_le_mul (a := ‖ca n v‖ ^ 2) (b := ‖ca n v‖ ^ 2 + eta n ^ 2 * ‖cb n v‖ ^ 2)
      (c := eta n ^ 2 * ‖cb n w‖ ^ 2) (d := ‖ca n w‖ ^ 2 + eta n ^ 2 * ‖cb n w‖ ^ 2)
      (by nlinarith [mul_nonneg (sq_nonneg (eta n)) (sq_nonneg ‖cb n v‖)])
      (by nlinarith [sq_nonneg ‖ca n w‖]) (by positivity) (by positivity)
    linarith
  have hb : F (n, true) = t₁ * t₂ * (t₁ + t₂) * (4 * (RCLike.re (inner 𝕜 (cb n v) (cb n w))) ^ 2
        + 2 * ‖cb n v‖ ^ 2 * ‖cb n w‖ ^ 2
        + 4 * RCLike.re (inner 𝕜 (cb n v) (cb n w)) * ‖cb n w‖ ^ 2 * (t₁ - t₂)
        + ‖cb n w‖ ^ 4 * (t₁ ^ 2 - t₁ * t₂ + t₂ ^ 2)) := by
    have hin : ∀ a b : 𝕜, inner 𝕜 (EuclideanSpace.single (0 : Fin 2) a)
        (EuclideanSpace.single (0 : Fin 2) b) = inner 𝕜 a b := fun a b => by
      rw [EuclideanSpace.inner_single_left]; simp [RCLike.inner_apply, mul_comm]
    have hno : ∀ a : 𝕜, ‖EuclideanSpace.single (0 : Fin 2) a‖ = ‖a‖ := fun a => by simp
    simp only [F]
    rw [three_point, cod_eq_b, cod_eq_b, hin, hno, hno]
  rw [hb]
  linarith
end range

/-! ### Contact points -/

/-- The parameter sets `{0} ∪ {± c 4^{-k}}`. -/
def ASet (c : ℝ) : Set ℝ := {s | s = 0 ∨ ∃ k : ℕ, s = c * (1 / 4) ^ k ∨ s = -(c * (1 / 4) ^ k)}

lemma aset_scale {c q : ℝ} (hc : 1 ≤ c) (hq : q ∈ ASet c) (h4 : |q| < 1 / 4) :
    4 * q ∈ ASet c ∧ -16 * q ∈ ASet c := by
  rcases hq with rfl | ⟨k, hk⟩
  · exact ⟨Or.inl (by ring), Or.inl (by ring)⟩
  have habs : |q| = c * (1 / 4) ^ k := by
    rcases hk with rfl | rfl
    · exact abs_of_pos (by positivity)
    · rw [abs_neg]; exact abs_of_pos (by positivity)
  match k, hk, habs with
  | 0, _, h => rw [h] at h4; norm_num at h4; linarith
  | 1, _, h => rw [h] at h4; norm_num at h4; linarith
  | k + 2, hk, _ =>
    constructor
    · refine Or.inr ⟨k + 1, ?_⟩
      rcases hk with h | h
      · left; rw [h]; ring
      · right; rw [h]; ring
    · refine Or.inr ⟨k, ?_⟩
      rcases hk with h | h
      · right; rw [h]; ring
      · left; rw [h]; ring

lemma contact_arith {f g x : ℝ} (hx1 : 0.998 ≤ x) (hx2 : x ≤ 1.002) (hf : g ^ 2 ≤ f)
    (h1 : 4 * g ^ 2 + 2 * f + 8 * g * x + 7 * x ^ 2 ≤ 21)
    (h2 : 4 * g ^ 2 + 2 * f - 56 * g * x + 247 * x ^ 2 ≤ 197) :
    0.9 ≤ g ∧ g ≤ 1.05 ∧ f ≤ 2 := by
  have hx3 : 0.996 ≤ x ^ 2 := by nlinarith
  have hgx : 49 + 6 * g ^ 2 ≤ 56 * (g * x) := by nlinarith
  have hg0 : 0 < g := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (neg_nonneg.2 h) (by linarith : (0:ℝ) ≤ x)]
  have hgu : g ≤ 1.05 := by
    by_contra h
    push Not at h
    nlinarith [mul_pos hg0 (by linarith : (0:ℝ) < x)]
  have hg8 : 0.87 ≤ g := by nlinarith
  have hgl : 0.9 ≤ g := by nlinarith
  refine ⟨hgl, hgu, ?_⟩
  nlinarith

section contact
variable {𝕜 : Type} [RCLike 𝕜]

set_option maxHeartbeats 2000000 in
lemma contact (n : ℕ) {c : ℝ} (hc : 1 ≤ c) (v₀ w : Cod 𝕜)
    (hle : ∀ s ∈ ASet c, ‖v₀ + (s : 𝕜) • w‖ ^ 4 ≤ 1 + s ^ 4) {q : ℝ} (hq : q ∈ ASet c)
    (h4 : |q| < 1 / 4) (heq : ‖v₀ + (q : 𝕜) • w‖ ^ 4 = 1 + q ^ 4)
    (ha : ca n (v₀ + (q : 𝕜) • w) ≠ 0)
    (hx1 : 0.998 ≤ ‖cb n w‖ ^ 2) (hx2 : ‖cb n w‖ ^ 2 ≤ 1.002) :
    q ≠ 0 ∧ ∃ g : ℝ, RCLike.re (inner 𝕜 (cb n (v₀ + (q : 𝕜) • w)) (cb n w)) = g * q ∧
      0.9 ≤ g ∧ g ≤ 1.05 ∧ ‖cb n (v₀ + (q : 𝕜) • w)‖ ^ 2 ≤ 2.1 * q ^ 2 := by
  have hshift : ∀ t : ℝ, v₀ + (q : 𝕜) • w + (t : 𝕜) • ((q : 𝕜) • w) =
      v₀ + (((1 + t) * q : ℝ) : 𝕜) • w := fun t => by
    push_cast; module
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp only [RCLike.ofReal_zero, zero_smul, add_zero] at heq ha
    set D := 2 * ‖ca n v₀‖ ^ 2 * (eta n ^ 2 * ‖cb n w‖ ^ 2) with hD
    have hD0 : 0 < D := by
      have := norm_pos_iff.2 ha
      have := eta_pos n
      positivity
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < D / c ^ 2 by positivity)
      (show (1 / 16 : ℝ) < 1 by norm_num)
    set s := c * (1 / 4 : ℝ) ^ k with hs
    have hs0 : 0 < s := by positivity
    have hs2 : s ^ 2 < D := by
      rw [lt_div_iff₀ (by positivity)] at hk
      have : s ^ 2 = (1 / 16) ^ k * c ^ 2 := by
        rw [hs, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num; ring
      linarith
    have h1 := hle s (Or.inr ⟨k, Or.inl rfl⟩)
    have h2 := hle (-s) (Or.inr ⟨k, Or.inr rfl⟩)
    have h3 := cod_three n v₀ w hs0 hs0
    rw [heq] at h3
    have h5 : s * s * (s + s) * (D + ‖cb n w‖ ^ 4 * s ^ 2) ≤ s * s * (s + s) * s ^ 2 := by
      have e1 := mul_le_mul_of_nonneg_left h1 hs0.le
      have e2 := mul_le_mul_of_nonneg_left h2 hs0.le
      have : s * s * (s + s) * (D + ‖cb n w‖ ^ 4 * s ^ 2) ≤ s * s * (s + s) *
        (4 * (RCLike.re (inner 𝕜 (cb n v₀) (cb n w))) ^ 2
        + 2 * ‖cb n v₀‖ ^ 2 * ‖cb n w‖ ^ 2
        + 4 * RCLike.re (inner 𝕜 (cb n v₀) (cb n w)) * ‖cb n w‖ ^ 2 * (s - s)
        + ‖cb n w‖ ^ 4 * (s ^ 2 - s * s + s ^ 2)
        + 2 * ‖ca n v₀‖ ^ 2 * (eta n ^ 2 * ‖cb n w‖ ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : 0 ≤ 4 * (RCLike.re (inner 𝕜 (cb n v₀) (cb n w))) ^ 2
          + 2 * ‖cb n v₀‖ ^ 2 * ‖cb n w‖ ^ 2 := by positivity
        rw [← hD]
        nlinarith
      nlinarith
    have h6 := le_of_mul_le_mul_left h5 (by positivity)
    have : 0 ≤ ‖cb n w‖ ^ 4 * s ^ 2 := by positivity
    linarith
  refine ⟨hq0, ?_⟩
  have hq2 : 0 < q ^ 2 := by positivity
  set B := cb n (v₀ + (q : 𝕜) • w) with hB
  set ρ := RCLike.re (inner 𝕜 B (cb n w)) with hρ
  set x := ‖cb n w‖ ^ 2 with hx
  have hx4 : ‖cb n w‖ ^ 4 = x ^ 2 := by rw [hx]; ring
  have hinner : RCLike.re (inner 𝕜 B (cb n ((q : 𝕜) • w))) = q * ρ := by
    rw [cb_smul, ← smul_eq_mul, inner_smul_right, RCLike.re_ofReal_mul]
  have hnorm : ‖cb n ((q : 𝕜) • w)‖ ^ 2 = q ^ 2 * x := by
    rw [cb_smul, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs]
  have hnorm4 : ‖cb n ((q : 𝕜) • w)‖ ^ 4 = q ^ 4 * x ^ 2 := by
    have : ‖cb n ((q : 𝕜) • w)‖ ^ 4 = (‖cb n ((q : 𝕜) • w)‖ ^ 2) ^ 2 := by ring
    rw [this, hnorm]; ring
  obtain ⟨m1, m2⟩ := aset_scale hc hq h4
  have m0 := hle 0 (Or.inl rfl)
  have l1 := hle _ m1
  have l2 := hle _ m2
  have key : ∀ t₁ t₂ : ℝ, 0 < t₁ → 0 < t₂ → (1 + t₁) * q ∈ ASet c → (1 + -t₂) * q ∈ ASet c →
      4 * (q * ρ) ^ 2 + 2 * ‖B‖ ^ 2 * (q ^ 2 * x) + 4 * (q * ρ) * (q ^ 2 * x) * (t₁ - t₂)
        + q ^ 4 * x ^ 2 * (t₁ ^ 2 - t₁ * t₂ + t₂ ^ 2) ≤
      q ^ 4 * (6 + 4 * (t₁ - t₂) + (t₁ ^ 2 - t₁ * t₂ + t₂ ^ 2)) := by
    intro t₁ t₂ h₁ h₂ k₁ k₂
    have h := cod_three n (v₀ + (q : 𝕜) • w) ((q : 𝕜) • w) h₁ h₂
    rw [hshift, hshift, heq, ← hB, hinner, hnorm, hnorm4] at h
    have g1 := mul_le_mul_of_nonneg_left (hle _ k₁) h₂.le
    have g2 := mul_le_mul_of_nonneg_left (hle _ k₂) h₁.le
    refine le_of_mul_le_mul_left (a := t₁ * t₂ * (t₁ + t₂)) ?_ (by positivity)
    have g3 : 0 ≤ t₁ * t₂ * (t₁ + t₂) *
      (2 * ‖ca n (v₀ + (q : 𝕜) • w)‖ ^ 2 * (eta n ^ 2 * (q ^ 2 * x))) := by positivity
    nlinarith
  have k1 := key 3 1 (by norm_num) (by norm_num) (by convert m1 using 1; ring)
    (Or.inl (by ring))
  have k2 := key 3 17 (by norm_num) (by norm_num) (by convert m1 using 1; ring)
    (by convert m2 using 1; ring)
  have hcs : ρ ^ 2 ≤ ‖B‖ ^ 2 * x := by
    have h := (RCLike.abs_re_le_norm (inner 𝕜 B (cb n w))).trans (norm_inner_le_norm B (cb n w))
    rw [hx, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hg : ρ = ρ / q * q := by field_simp
  set g := ρ / q
  have hf : ‖B‖ ^ 2 * x = (‖B‖ ^ 2 * x / q ^ 2) * q ^ 2 := by field_simp
  set f := ‖B‖ ^ 2 * x / q ^ 2
  have hq4 : 0 < q ^ 4 := by positivity
  have r1 : g ^ 2 ≤ f := by
    rw [hf, hg, mul_pow] at hcs
    exact le_of_mul_le_mul_right hcs hq2
  have e1 : 2 * ‖B‖ ^ 2 * (q ^ 2 * x) = q ^ 4 * (2 * f) := by
    have : 2 * ‖B‖ ^ 2 * (q ^ 2 * x) = 2 * q ^ 2 * (‖B‖ ^ 2 * x) := by ring
    rw [this, hf]; ring
  rw [e1, hg] at k1 k2
  have r2 : 4 * g ^ 2 + 2 * f + 8 * g * x + 7 * x ^ 2 ≤ 21 := by
    refine le_of_mul_le_mul_left (a := q ^ 4) ?_ hq4
    linarith
  have r3 : 4 * g ^ 2 + 2 * f - 56 * g * x + 247 * x ^ 2 ≤ 197 := by
    refine le_of_mul_le_mul_left (a := q ^ 4) ?_ hq4
    linarith
  obtain ⟨a1, a2, a3⟩ := contact_arith hx1 hx2 r1 r2 r3
  refine ⟨g, hg, a1, a2, ?_⟩
  have : ‖B‖ ^ 2 * x ≤ 2 * q ^ 2 := by rw [hf]; exact mul_le_mul_of_nonneg_right a3 hq2.le
  nlinarith [sq_nonneg ‖B‖]
end contact

/-! ### The domain space -/

section domain
variable (𝕜 : Type) [RCLike 𝕜]

/-- The normalising factor `(1 + s⁴)^{-1/4}`. -/
noncomputable def rr (s : ℝ) : ℝ := (√(√(1 + s ^ 4)))⁻¹

lemma rr_pos (s : ℝ) : 0 < rr s := by unfold rr; positivity
lemma rr_pow (s : ℝ) : rr s ^ 4 * (1 + s ^ 4) = 1 := by
  have h : √(√(1 + s ^ 4)) ^ 4 = 1 + s ^ 4 := by
    have : √(√(1 + s ^ 4)) ^ 4 = (√(√(1 + s ^ 4)) ^ 2) ^ 2 := by ring
    rw [this, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  unfold rr
  rw [inv_pow, h, inv_mul_cancel₀ (by positivity)]
lemma rr_le (s : ℝ) : rr s ≤ 1 := by
  have h := rr_pow s
  have h2 := rr_pos s
  by_contra hc
  push Not at hc
  have : 1 < rr s ^ 4 := one_lt_pow₀ hc (by norm_num)
  nlinarith [show 0 ≤ s ^ 4 by positivity]
lemma rr_zero : rr 0 = 1 := by simp [rr]
lemma rr_cont : Continuous rr := by
  unfold rr
  exact Continuous.inv₀ (by fun_prop) (fun s => by positivity)

/-- The vector `(1, s, σ)`. -/
def vec (s σ : ℝ) : Fin 3 → 𝕜 := ![1, (s : 𝕜), (σ : 𝕜)]

/-- The points `θ (1 + s⁴)^{-1/4} (1, s, σ)`. -/
noncomputable def kpt (θ : 𝕜) (s σ : ℝ) : Fin 3 → 𝕜 := (θ * (rr s : 𝕜)) • vec 𝕜 s σ

/-- One half of the generating set of the unit ball of `X`. -/
noncomputable def Ks (c σ : ℝ) : Set (Fin 3 → 𝕜) :=
  (fun p : 𝕜 × ℝ => kpt 𝕜 p.1 p.2 σ) '' (Metric.sphere (0 : 𝕜) 1 ×ˢ ASet c)

/-- The generating set of the unit ball of `X`: all `θ (1 + s⁴)^{-1/4} (1, s, 1)` with
`s ∈ {0} ∪ {± 4^{-k}}` and all `θ (1 + s⁴)^{-1/4} (1, s, -1)` with `s ∈ {0} ∪ {± 2 · 4^{-k}}`,
where `|θ| = 1`. -/
noncomputable def KK : Set (Fin 3 → 𝕜) := Ks 𝕜 1 1 ∪ Ks 𝕜 2 (-1)

lemma aset_compact (c : ℝ) : IsCompact (ASet c) := by
  have h : Tendsto (fun k : ℕ => c * (1 / 4 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
      (by norm_num)).const_mul c
  have h' : Tendsto (fun k : ℕ => -(c * (1 / 4 : ℝ) ^ k)) atTop (𝓝 0) := by simpa using h.neg
  convert h.isCompact_insert_range.union h'.isCompact_insert_range using 1
  ext s
  simp only [ASet, Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff, Set.mem_range]
  constructor
  · rintro (h | ⟨k, h | h⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨k, h.symm⟩)
    · exact Or.inr (Or.inr ⟨k, h.symm⟩)
  · rintro ((h | ⟨k, h⟩) | (h | ⟨k, h⟩))
    · exact Or.inl h
    · exact Or.inr ⟨k, Or.inl h.symm⟩
    · exact Or.inl h
    · exact Or.inr ⟨k, Or.inr h.symm⟩

lemma ks_compact (c σ : ℝ) : IsCompact (Ks 𝕜 c σ) := by
  apply ((isCompact_sphere (0 : 𝕜) 1).prod (aset_compact c)).image
  unfold kpt vec
  refine Continuous.smul (continuous_fst.mul (RCLike.continuous_ofReal.comp
    (rr_cont.comp continuous_snd))) ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const
  · exact RCLike.continuous_ofReal.comp continuous_snd
  · exact continuous_const

lemma kk_compact : IsCompact (KK 𝕜) := (ks_compact 𝕜 _ _).union (ks_compact 𝕜 _ _)

/-- The convex hull of the generating set. -/
noncomputable def CC : Set (Fin 3 → 𝕜) := convexHull ℝ (KK 𝕜)

variable {𝕜}

lemma ks_mem {c σ s : ℝ} {θ : 𝕜} (hθ : ‖θ‖ = 1) (hs : s ∈ ASet c) : kpt 𝕜 θ s σ ∈ Ks 𝕜 c σ :=
  ⟨(θ, s), ⟨by simpa using hθ, hs⟩, rfl⟩

lemma ks_smul {c σ : ℝ} {θ : 𝕜} (hθ : ‖θ‖ = 1) {x} (hx : x ∈ Ks 𝕜 c σ) : θ • x ∈ Ks 𝕜 c σ := by
  obtain ⟨⟨a, s⟩, ⟨ha, hs⟩, rfl⟩ := hx
  have : θ • kpt 𝕜 a s σ = kpt 𝕜 (θ * a) s σ := by simp only [kpt, smul_smul, mul_assoc]
  change θ • kpt 𝕜 a s σ ∈ _
  rw [this]
  exact ks_mem (by rw [norm_mul, hθ, one_mul]; simpa using ha) hs

lemma kk_smul {θ : 𝕜} (hθ : ‖θ‖ = 1) {x} (hx : x ∈ KK 𝕜) : θ • x ∈ KK 𝕜 :=
  hx.imp (ks_smul hθ) (ks_smul hθ)

lemma cc_convex : Convex ℝ (CC 𝕜) := convex_convexHull _ _
lemma kk_sub : KK 𝕜 ⊆ CC 𝕜 := subset_convexHull _ _

lemma kp_mem (s : ℝ) (hs : s ∈ ASet 1) : kpt 𝕜 1 s 1 ∈ KK 𝕜 := Or.inl (ks_mem (by simp) hs)
lemma km_mem (s : ℝ) (hs : s ∈ ASet 2) : kpt 𝕜 1 s (-1) ∈ KK 𝕜 := Or.inr (ks_mem (by simp) hs)

lemma cc_neg {x} (hx : x ∈ KK 𝕜) : -x ∈ KK 𝕜 := by
  have := kk_smul (𝕜 := 𝕜) (θ := -1) (by simp) hx
  simpa using this

lemma cc_mid {x y} (hx : x ∈ CC 𝕜) (hy : y ∈ CC 𝕜) : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ CC 𝕜 :=
  cc_convex hx hy (by norm_num) (by norm_num) (by norm_num)

lemma cc_mid' {x y : Fin 3 → 𝕜} (hx : x ∈ CC 𝕜) (hy : y ∈ CC 𝕜) :
    (2⁻¹ : 𝕜) • (x + y) ∈ CC 𝕜 := by
  convert cc_mid hx hy using 1
  have h2 : (algebraMap ℝ 𝕜) 2 = 2 := map_ofNat _ 2
  ext i
  simp [RCLike.real_smul_eq_coe_mul, mul_add, h2]

lemma cc_zero : (0 : Fin 3 → 𝕜) ∈ CC 𝕜 := by
  have h := kp_mem (𝕜 := 𝕜) 0 (Or.inl rfl)
  have := cc_mid (kk_sub h) (kk_sub (cc_neg h))
  simpa using this

lemma cc_balanced : Balanced 𝕜 (CC 𝕜) := by
  rintro a ha _ ⟨x, hx, rfl⟩
  have hsub : CC 𝕜 ⊆ {x | a • x ∈ CC 𝕜} := by
    refine convexHull_min (fun k hk => ?_) ?_
    · change a • k ∈ CC 𝕜
      rcases eq_or_ne a 0 with rfl | h0
      · rw [zero_smul]; exact cc_zero
      · have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 h0
        have h1 : (a / (‖a‖ : 𝕜)) • k ∈ CC 𝕜 := kk_sub (kk_smul (by
          rw [norm_div, RCLike.norm_ofReal, abs_norm, div_self hn]) hk)
        have h2 := cc_convex.smul_mem_of_zero_mem cc_zero h1 ⟨norm_nonneg a, ha⟩
        convert h2 using 1
        ext i
        have hn' : (‖a‖ : 𝕜) ≠ 0 := by exact_mod_cast hn
        simp only [Pi.smul_apply, smul_eq_mul, RCLike.real_smul_eq_coe_mul]
        rw [← mul_assoc, mul_div_cancel₀ _ hn']
    · intro x hx y hy s t hs ht hst
      change a • (s • x + t • y) ∈ CC 𝕜
      rw [smul_add, smul_comm a s, smul_comm a t]
      exact cc_convex hx hy hs ht hst
  exact hsub hx

lemma e0_mem : (![1, 0, 0] : Fin 3 → 𝕜) ∈ CC 𝕜 := by
  convert cc_mid' (kk_sub (kp_mem (𝕜 := 𝕜) 0 (Or.inl rfl)))
    (kk_sub (km_mem (𝕜 := 𝕜) 0 (Or.inl rfl))) using 1
  ext i; fin_cases i <;> simp [kpt, vec, rr_zero]
  norm_num

lemma e2_mem : (![0, 0, 1] : Fin 3 → 𝕜) ∈ CC 𝕜 := by
  convert cc_mid' (kk_sub (kp_mem (𝕜 := 𝕜) 0 (Or.inl rfl)))
    (kk_sub (cc_neg (km_mem (𝕜 := 𝕜) 0 (Or.inl rfl)))) using 1
  ext i; fin_cases i <;> simp [kpt, vec, rr_zero]
  norm_num

lemma rr_one : 1 / 2 ≤ rr 1 := by
  have h := rr_pow 1
  by_contra hc
  push Not at hc
  have := pow_lt_pow_left₀ hc (rr_pos 1).le (n := 4) (by norm_num)
  norm_num at *
  linarith

lemma e1_mem : (![0, (1 / 2 : 𝕜), 0] : Fin 3 → 𝕜) ∈ CC 𝕜 := by
  have h : (![0, (rr 1 : 𝕜), 0] : Fin 3 → 𝕜) ∈ CC 𝕜 := by
    have h1 : (1 : ℝ) ∈ ASet 1 := Or.inr ⟨0, Or.inl (by norm_num)⟩
    have h2 : (-1 : ℝ) ∈ ASet 1 := Or.inr ⟨0, Or.inr (by norm_num)⟩
    convert cc_mid' (kk_sub (kp_mem (𝕜 := 𝕜) 1 h1))
      (kk_sub (cc_neg (kp_mem (𝕜 := 𝕜) (-1) h2))) using 1
    have : rr (-1) = rr 1 := by unfold rr; norm_num
    ext i; fin_cases i <;> simp [kpt, vec, this]
    rw [← two_mul, inv_mul_cancel_left₀ two_ne_zero, RCLike.real_smul_eq_coe_mul, mul_one]
  have h3 := rr_one
  have h0 : (rr 1 : 𝕜) ≠ 0 := by exact_mod_cast (rr_pos 1).ne'
  have hb := cc_balanced (𝕜 := 𝕜) ((2 * (rr 1 : 𝕜))⁻¹) (by
    rw [norm_inv, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofNat, abs_of_pos (rr_pos 1)]
    exact inv_le_one_of_one_le₀ (by linarith)) (Set.smul_mem_smul_set h)
  convert hb using 1
  ext i; fin_cases i <;> simp
  field_simp

lemma cc_nhds : CC 𝕜 ∈ 𝓝 (0 : Fin 3 → 𝕜) := by
  refine Metric.mem_nhds_iff.2 ⟨1 / 8, by norm_num, fun x hx => ?_⟩
  rw [mem_ball_zero_iff] at hx
  have hi : ∀ i, ‖(8 : 𝕜) * x i‖ ≤ 1 := fun i => by
    have := norm_le_pi_norm x i
    rw [norm_mul, RCLike.norm_ofNat]; linarith
  have hi' : ∀ i, ‖(4 : 𝕜) * x i‖ ≤ 1 := fun i => by
    have := norm_le_pi_norm x i
    rw [norm_mul, RCLike.norm_ofNat]; linarith [norm_nonneg (x i)]
  have m0 := cc_balanced (𝕜 := 𝕜) _ (hi' 0) (Set.smul_mem_smul_set (e0_mem (𝕜 := 𝕜)))
  have m1 := cc_balanced (𝕜 := 𝕜) _ (hi 1) (Set.smul_mem_smul_set (e1_mem (𝕜 := 𝕜)))
  have m2 := cc_balanced (𝕜 := 𝕜) _ (hi' 2) (Set.smul_mem_smul_set (e2_mem (𝕜 := 𝕜)))
  convert cc_mid' (cc_mid' m0 m1) (cc_mid' m2 cc_zero) using 1
  ext i; fin_cases i <;> simp <;> ring

lemma cc_absorbent : Absorbent ℝ (CC 𝕜) := absorbent_nhds_zero cc_nhds

lemma cc_bounded : Bornology.IsVonNBounded ℝ (CC 𝕜) :=
  (NormedSpace.isVonNBounded_iff ℝ).2 ((isBounded_convexHull).2 (kk_compact 𝕜).isBounded)

variable (𝕜) in
/-- The domain `X`: the space `𝕜³` whose norm is the gauge of the convex hull `CC 𝕜`. -/
def Dom : Type := Fin 3 → 𝕜

instance domAdd : AddCommGroup (Dom 𝕜) := inferInstanceAs (AddCommGroup (Fin 3 → 𝕜))
instance domMod : Module 𝕜 (Dom 𝕜) := inferInstanceAs (Module 𝕜 (Fin 3 → 𝕜))

lemma cc_gauge_neg (x : Fin 3 → 𝕜) : gauge (CC 𝕜) (-x) = gauge (CC 𝕜) x :=
  gauge_neg (fun y hy => by
    have := cc_balanced (𝕜 := 𝕜) (-1) (by simp) (Set.smul_mem_smul_set hy)
    simpa using this) x

variable (𝕜) in
/-- The norm of `X`. -/
noncomputable def domNorm : AddGroupNorm (Dom 𝕜) where
  toFun := fun x => gauge (E := Fin 3 → 𝕜) (CC 𝕜) x
  map_zero' := gauge_zero (E := Fin 3 → 𝕜)
  add_le' := gauge_add_le (E := Fin 3 → 𝕜) cc_convex cc_absorbent
  neg' := cc_gauge_neg
  eq_zero_of_map_eq_zero' := fun _ hx =>
    (gauge_eq_zero (E := Fin 3 → 𝕜) cc_absorbent cc_bounded).1 hx

noncomputable instance : NormedAddCommGroup (Dom 𝕜) :=
  AddGroupNorm.toNormedAddCommGroup (domNorm 𝕜)

lemma dom_norm (x : Dom 𝕜) : ‖x‖ = gauge (E := Fin 3 → 𝕜) (CC 𝕜) x := rfl

noncomputable instance : NormedSpace 𝕜 (Dom 𝕜) where
  norm_smul_le := fun c x => (gauge_smul (E := Fin 3 → 𝕜) cc_balanced c x).le

attribute [-instance] domAdd domMod

instance : FiniteDimensional 𝕜 (Dom 𝕜) := inferInstanceAs (FiniteDimensional 𝕜 (Fin 3 → 𝕜))

lemma dom_le_one {x : Dom 𝕜} (hx : (show Fin 3 → 𝕜 from x) ∈ CC 𝕜) : ‖x‖ ≤ 1 :=
  gauge_le_one_of_mem (E := Fin 3 → 𝕜) hx

lemma dom_closure {x : Dom 𝕜} (hx : ‖x‖ ≤ 1) : (show Fin 3 → 𝕜 from x) ∈ closure (CC 𝕜) :=
  (gauge_le_one_iff_mem_closure (E := Fin 3 → 𝕜) cc_convex cc_nhds).1 hx

/-- A linear map bounded by `M` on the generating set is bounded by `M`. -/
lemma dom_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] (g : Dom 𝕜 →ₗ[𝕜] F) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ k ∈ KK 𝕜, ‖g k‖ ≤ M) (z : Dom 𝕜) : ‖g z‖ ≤ M * ‖z‖ := by
  have hgr : ∀ (t : ℝ) (y : Fin 3 → 𝕜), g (t • y : Fin 3 → 𝕜) = (t : 𝕜) • g y := fun t y => by
    have : (t • y : Fin 3 → 𝕜) = (t : 𝕜) • y := by
      ext i; simp [RCLike.real_smul_eq_coe_mul]
    rw [this]; exact g.map_smul _ _
  have hC : CC 𝕜 ⊆ {x : Fin 3 → 𝕜 | ‖g x‖ ≤ M} := by
    refine convexHull_min h ?_
    intro x hx y hy s t hs ht hst
    change ‖g (s • x + t • y : Fin 3 → 𝕜)‖ ≤ M
    have : g (s • x + t • y : Fin 3 → 𝕜) = (s : 𝕜) • g x + (t : 𝕜) • g y := by
      rw [← hgr, ← hgr]; exact g.map_add _ _
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg hs,
      abs_of_nonneg ht]
    have hx' : ‖g x‖ ≤ M := hx
    have hy' : ‖g y‖ ≤ M := hy
    calc s * ‖g x‖ + t * ‖g y‖ ≤ s * M + t * M := by gcongr
      _ = M := by rw [← add_mul, hst, one_mul]
  have hr : ∀ r, ‖z‖ < r → ‖g z‖ ≤ M * r := by
    intro r hr
    obtain ⟨b, hb0, hbr, y, hy, hyz⟩ := exists_lt_of_gauge_lt (E := Fin 3 → 𝕜) cc_absorbent hr
    have hyz' : (b • y : Fin 3 → 𝕜) = z := hyz
    rw [← hyz', hgr, norm_smul, RCLike.norm_ofReal, abs_of_pos hb0, mul_comm]
    have : ‖g y‖ ≤ M := hC hy
    exact mul_le_mul this hbr.le hb0.le hM
  have hcont : Tendsto (fun r => M * r) (𝓝[>] ‖z‖) (𝓝 (M * ‖z‖)) :=
    ((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun r h => hr r h)
end domain

/-- Selecting a generator: if `u` is in the closed convex hull of the compact set `K` and the
functional `f ≤ 1` attains the value `1` at `u`, then for every functional `p` there is `k ∈ K`
with `f k = 1` and `p u ≤ p k`. -/
lemma extract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) (f p : E →ₗ[ℝ] ℝ) (hf : ∀ k ∈ K, f k ≤ 1) {u : E}
    (hu : u ∈ closure (convexHull ℝ K)) (hfu : f u = 1) : ∃ k ∈ K, f k = 1 ∧ p u ≤ p k := by
  have cf : Continuous f := f.continuous_of_finiteDimensional
  have cp : Continuous p := p.continuous_of_finiteDimensional
  let F : ℕ → Set E := fun N => K ∩ {k | p u + N * (1 - f k) ≤ p k}
  have hF : ∀ N, IsClosed {k | p u + N * (1 - f k) ≤ p k} := fun N =>
    isClosed_le (by fun_prop) cp
  have hne : ∀ N, (F N).Nonempty := by
    intro N
    have hKne : K.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      simp [h] at hu
    obtain ⟨k, hk, hmax⟩ := hK.exists_isMaxOn hKne
      (show Continuous (fun x => p x + N * f x) by fun_prop).continuousOn
    refine ⟨k, hk, ?_⟩
    have hsub : closure (convexHull ℝ K) ⊆ {x | (p + (N : ℝ) • f) x ≤ p k + N * f k} := by
      refine closure_minimal (convexHull_min (fun x hx => ?_) ?_) (isClosed_le ?_ continuous_const)
      · simpa using hmax hx
      · exact convex_halfSpace_le (p + (N : ℝ) • f).isLinear _
      · exact (p + (N : ℝ) • f).continuous_of_finiteDimensional
    have := hsub hu
    simp only [Set.mem_ofPred_eq, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hfu] at this ⊢
    linarith
  obtain ⟨k, hk⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
    (fun N x hx => ⟨hx.1, by
      have h1 := hf x hx.1
      have h2 := hx.2
      simp only [Set.mem_ofPred_eq] at h2 ⊢
      push_cast at h2
      nlinarith⟩) hne (hK.inter_right (hF 0)) (fun N => hK.isClosed.inter (hF N))
  rw [Set.mem_iInter] at hk
  have hkK := (hk 0).1
  have h1 := hf k hkK
  have hall : ∀ N : ℕ, p u + N * (1 - f k) ≤ p k := fun N => (hk N).2
  refine ⟨k, hkK, ?_, by simpa using hall 0⟩
  by_contra hne1
  have hpos : 0 < 1 - f k := sub_pos.2 (lt_of_le_of_ne h1 hne1)
  obtain ⟨N, hN⟩ := exists_nat_gt ((p k - p u) / (1 - f k))
  rw [div_lt_iff₀ hpos] at hN
  linarith [hall N]

/-! ### The operators -/

section operators
variable {𝕜 : Type} [RCLike 𝕜]

/-- First basis vector of the `n`-th plane of `Y`. -/
noncomputable def ya (n : ℕ) : Cod 𝕜 :=
  ⟨lp.single 4 (n, false) (EuclideanSpace.single (0 : Fin 2) (1 : 𝕜)), fun m => by
    by_cases h : m = n
    · subst h; simp [lp.single_apply]
    · simp [lp.single_apply, h]⟩

/-- Second basis vector of the `n`-th plane of `Y`. -/
noncomputable def yb (n : ℕ) : Cod 𝕜 :=
  ⟨lp.single 4 (n, false) (EuclideanSpace.single (1 : Fin 2) (eta n : 𝕜))
    + lp.single 4 (n, true) (EuclideanSpace.single (0 : Fin 2) (1 : 𝕜)), fun m => by
    by_cases h : m = n
    · subst h; simp [lp.single_apply]
    · simp [lp.single_apply, h]⟩

lemma ca_ya (n) : ca n (ya (𝕜 := 𝕜) n) = 1 := by simp [ca, ya, lp.single_apply]
lemma cb_ya (n) : cb n (ya (𝕜 := 𝕜) n) = 0 := by simp [cb, ya, lp.single_apply]
lemma ca_yb (n) : ca n (yb (𝕜 := 𝕜) n) = 0 := by simp [ca, yb, lp.single_apply]
lemma cb_yb (n) : cb n (yb (𝕜 := 𝕜) n) = 1 := by simp [cb, yb, lp.single_apply]

lemma plane_norm (n) (a b : 𝕜) :
    ‖a • ya (𝕜 := 𝕜) n + b • yb (𝕜 := 𝕜) n‖ ^ 4 = (‖a‖ ^ 2 + eta n ^ 2 * ‖b‖ ^ 2) ^ 2 + ‖b‖ ^ 4 := by
  set y : Cod 𝕜 := a • ya (𝕜 := 𝕜) n + b • yb (𝕜 := 𝕜) n with hy
  have h1 : ca n y = a := by simp [hy, ca_add, ca_smul, ca_ya, ca_yb]
  have h2 : cb n y = b := by simp [hy, cb_add, cb_smul, cb_ya, cb_yb]
  have h := lp_hasSum (y : Amb 𝕜)
  have h' : HasSum (fun i => ‖(y : Amb 𝕜) i‖ ^ 4)
      (∑ i ∈ {(n, false), (n, true)}, ‖(y : Amb 𝕜) i‖ ^ 4) := by
    apply hasSum_sum_of_ne_finset_zero
    rintro ⟨m, t⟩ hm
    have hmn : m ≠ n := by
      rintro rfl
      apply hm
      cases t <;> simp
    have : (y : Amb 𝕜) (m, t) = 0 := by
      have e : (y : Amb 𝕜) (m, t) = a • ((ya (𝕜 := 𝕜) n : Cod 𝕜) : Amb 𝕜) (m, t)
        + b • ((yb (𝕜 := 𝕜) n : Cod 𝕜) : Amb 𝕜) (m, t) := rfl
      rw [e]
      simp [ya, yb, lp.single_apply, hmn]
    rw [this]; simp
  have e := h.unique h'
  rw [Finset.sum_pair (by simp)] at e
  have e2 : ‖(y : Amb 𝕜) (n, true)‖ = ‖b‖ := by rw [cod_eq_b, h2]; simp
  have e1 := cod_norm_sq_a n y
  rw [h1, h2] at e1
  have e3 : ‖(y : Amb 𝕜) (n, false)‖ ^ 4 = (‖(y : Amb 𝕜) (n, false)‖ ^ 2) ^ 2 := by ring
  rw [e2, e3, e1] at e
  exact e

variable (𝕜) in
/-- Coordinates on `X`. -/
def crd (i : Fin 3) : Dom 𝕜 →ₗ[𝕜] 𝕜 := LinearMap.proj (φ := fun _ : Fin 3 => 𝕜) i

/-- The operator `X → Y`, `(x₀, x₁, x₂) ↦ (x₀, x₁)` in the `n`-th plane, before normalisation. -/
noncomputable def opL (n : ℕ) : Dom 𝕜 →L[𝕜] Cod 𝕜 :=
  LinearMap.toContinuousLinearMap ((crd 𝕜 0).smulRight (ya n) + (crd 𝕜 1).smulRight (yb n))

lemma opL_apply (n : ℕ) (x : Dom 𝕜) : opL n x = crd 𝕜 0 x • ya n + crd 𝕜 1 x • yb n := rfl

lemma crd_kpt (θ : 𝕜) (s σ : ℝ) : crd 𝕜 0 (kpt 𝕜 θ s σ) = θ * (rr s : 𝕜) ∧
    crd 𝕜 1 (kpt 𝕜 θ s σ) = θ * (rr s : 𝕜) * (s : 𝕜) ∧
    crd 𝕜 2 (kpt 𝕜 θ s σ) = θ * (rr s : 𝕜) * (σ : 𝕜) := by
  refine ⟨?_, ?_, ?_⟩
  · change kpt 𝕜 θ s σ 0 = _; simp [kpt, vec]
  · change kpt 𝕜 θ s σ 1 = _; simp [kpt, vec]
  · change kpt 𝕜 θ s σ 2 = _; simp [kpt, vec]



lemma kk_cases {k : Fin 3 → 𝕜} (hk : k ∈ KK 𝕜) : ∃ (θ : 𝕜) (s σ : ℝ), ‖θ‖ = 1 ∧
    ((σ = 1 ∧ s ∈ ASet 1) ∨ (σ = -1 ∧ s ∈ ASet 2)) ∧ k = kpt 𝕜 θ s σ := by
  rcases hk with ⟨⟨a, s⟩, ⟨ha, hs⟩, rfl⟩ | ⟨⟨a, s⟩, ⟨ha, hs⟩, rfl⟩
  · exact ⟨a, s, 1, by simpa using ha, Or.inl ⟨rfl, hs⟩, rfl⟩
  · exact ⟨a, s, -1, by simpa using ha, Or.inr ⟨rfl, hs⟩, rfl⟩

lemma opL_bound (n : ℕ) (x : Dom 𝕜) : ‖opL n x‖ ≤ (1 + eta n ^ 2) * ‖x‖ := by
  refine dom_bound (opL n).toLinearMap (M := 1 + eta n ^ 2) (by positivity) (fun k hk => ?_) x
  obtain ⟨θ, s, σ, hθ, -, rfl⟩ := kk_cases hk
  change ‖opL n (kpt 𝕜 θ s σ)‖ ≤ _
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  refine (plane_norm n (crd 𝕜 0 (kpt 𝕜 θ s σ)) (crd 𝕜 1 (kpt 𝕜 θ s σ))).trans_le ?_
  rw [(crd_kpt θ s σ).1, (crd_kpt θ s σ).2.1]
  simp only [norm_mul, hθ, RCLike.norm_ofReal, one_mul, abs_of_pos (rr_pos s)]
  have h := rr_pow s
  have e : (rr s ^ 2 + eta n ^ 2 * (rr s * |s|) ^ 2) ^ 2 + (rr s * |s|) ^ 4 =
      rr s ^ 4 * ((1 + eta n ^ 2 * s ^ 2) ^ 2 + s ^ 4) := by
    have h2 : |s| ^ 2 = s ^ 2 := sq_abs s
    have h4 : |s| ^ 4 = s ^ 4 := by
      have : |s| ^ 4 = (|s| ^ 2) ^ 2 := by ring
      rw [this, h2]; ring
    rw [mul_pow, mul_pow, h2, h4]; ring
  rw [e]
  have h5 : (1 + eta n ^ 2 * s ^ 2) ^ 2 + s ^ 4 ≤ (1 + eta n ^ 2) ^ 4 * (1 + s ^ 4) := by
    set t := eta n ^ 2
    have ht : 0 ≤ t := by positivity
    have h6 : (1 + t * s ^ 2) ^ 2 + s ^ 4 ≤ (1 + t) ^ 2 * (1 + s ^ 4) := by
      nlinarith [mul_nonneg ht (sq_nonneg (s ^ 2 - 1)), mul_nonneg ht (sq_nonneg s),
        mul_nonneg ht (sq_nonneg (s ^ 2)), sq_nonneg t]
    have h7 : (1 + t) ^ 2 ≤ (1 + t) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact h6.trans (mul_le_mul_of_nonneg_right h7 (by positivity))
  calc rr s ^ 4 * ((1 + eta n ^ 2 * s ^ 2) ^ 2 + s ^ 4)
      ≤ rr s ^ 4 * ((1 + eta n ^ 2) ^ 4 * (1 + s ^ 4)) :=
        mul_le_mul_of_nonneg_left h5 (by have := rr_pos s; positivity)
    _ = (1 + eta n ^ 2) ^ 4 * (rr s ^ 4 * (1 + s ^ 4)) := by ring
    _ = _ := by rw [h, mul_one]

lemma crd_bound (i : Fin 3) (hi : i = 0 ∨ i = 2) (z : Dom 𝕜) : ‖crd 𝕜 i z‖ ≤ ‖z‖ := by
  have := dom_bound (crd 𝕜 i) (M := 1) zero_le_one (fun k hk => ?_) z
  · simpa using this
  obtain ⟨θ, s, σ, hθ, hσ, rfl⟩ := kk_cases hk
  have h1 := rr_le s
  have h2 := rr_pos s
  rcases hi with rfl | rfl
  · rw [(crd_kpt θ s σ).1, norm_mul, hθ, RCLike.norm_ofReal, abs_of_pos h2]; linarith
  · rw [(crd_kpt θ s σ).2.2, norm_mul, norm_mul, hθ, RCLike.norm_ofReal, RCLike.norm_ofReal,
      abs_of_pos h2]
    have : |σ| = 1 := by rcases hσ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    rw [this]; linarith

/-- The point `x = (1, 0, 0)`. -/
def xx : Dom 𝕜 := (![1, 0, 0] : Fin 3 → 𝕜)

lemma crd_xx0 : crd 𝕜 0 xx = 1 := rfl
lemma crd_xx1 : crd 𝕜 1 xx = 0 := rfl
lemma crd_xx2 : crd 𝕜 2 xx = 0 := rfl

lemma xx_norm : ‖(xx : Dom 𝕜)‖ = 1 := by
  apply le_antisymm (dom_le_one e0_mem)
  have := crd_bound 0 (Or.inl rfl) (xx : Dom 𝕜)
  rwa [crd_xx0, norm_one] at this

lemma opL_xx (n : ℕ) : ‖opL n (xx : Dom 𝕜)‖ = 1 := by
  have h : opL n (xx : Dom 𝕜) = (1 : 𝕜) • ya n + (0 : 𝕜) • yb n := by
    rw [opL_apply, crd_xx0, crd_xx1]
  have h2 := plane_norm n (1 : 𝕜) 0
  rw [← h] at h2
  have h3 : ‖opL n (xx : Dom 𝕜)‖ ^ 4 = 1 := by rw [h2]; simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h3

/-- The vector `(1, s, σ)` as an element of `X`. -/
def dvec (s σ : ℝ) : Dom 𝕜 := vec 𝕜 s σ
/-- The vector `(0, 1, 0)` of `X`. -/
def dtwo : Dom 𝕜 := (![0, 1, 0] : Fin 3 → 𝕜)

lemma dvec_eq (s σ : ℝ) : (dvec s σ : Dom 𝕜) = dvec 0 σ + (s : 𝕜) • dtwo := by
  change vec 𝕜 s σ = vec 𝕜 0 σ + (s : 𝕜) • (![0, 1, 0] : Fin 3 → 𝕜)
  ext i; fin_cases i <;> simp [vec]
  rw [RCLike.real_smul_eq_coe_mul, mul_one]

lemma dtwo_norm : ‖(dtwo : Dom 𝕜)‖ ≤ 2 := by
  have h := dom_le_one (𝕜 := 𝕜) (x := (![0, (1 / 2 : 𝕜), 0] : Fin 3 → 𝕜)) e1_mem
  have e : (dtwo : Dom 𝕜) = (2 : 𝕜) • (show Dom 𝕜 from (![0, (1 / 2 : 𝕜), 0] : Fin 3 → 𝕜)) := by
    change (![0, 1, 0] : Fin 3 → 𝕜) = (2 : 𝕜) • (![0, (1 / 2 : 𝕜), 0] : Fin 3 → 𝕜)
    ext i; fin_cases i <;> simp
  rw [e, norm_smul, RCLike.norm_ofNat]
  linarith

/-- Existence of a norming generator of each of the two types. -/
lemma exists_gen (S : Dom 𝕜 →L[𝕜] Cod 𝕜) (hS : ‖S‖ = 1) {u : Dom 𝕜} (hu : ‖u‖ = 1)
    (hux : ‖xx - u‖ < 1 / 5000) (ψ : StrongDual 𝕜 (Cod 𝕜)) (hψ : ‖ψ‖ = 1) (hψu : ψ (S u) = 1)
    {σ c : ℝ} (hσ : (σ = 1 ∧ c = 1) ∨ (σ = -1 ∧ c = 2)) :
    ∃ (θ : 𝕜) (s : ℝ), ‖θ‖ = 1 ∧ s ∈ ASet c ∧ RCLike.re (ψ (S (kpt 𝕜 θ s σ))) = 1 ∧
      0.9995 ≤ RCLike.re (θ * (rr s : 𝕜)) := by
  have hreal : ∀ (g : Dom 𝕜 →ₗ[𝕜] 𝕜) (t : ℝ) (y : Fin 3 → 𝕜),
      RCLike.re (g (t • y : Fin 3 → 𝕜)) = t * RCLike.re (g y) := fun g t y => by
    have : (t • y : Fin 3 → 𝕜) = (t : 𝕜) • y := by
      ext i; simp [RCLike.real_smul_eq_coe_mul]
    have h2 : g ((t : 𝕜) • y : Fin 3 → 𝕜) = (t : 𝕜) • g y := g.map_smul _ _
    rw [this, h2, smul_eq_mul, RCLike.re_ofReal_mul]
  have hadd : ∀ (g : Dom 𝕜 →ₗ[𝕜] 𝕜) (y z : Fin 3 → 𝕜),
      RCLike.re (g (y + z : Fin 3 → 𝕜)) = RCLike.re (g y) + RCLike.re (g z) := fun g y z => by
    have h2 : g (y + z : Fin 3 → 𝕜) = g y + g z := g.map_add _ _
    rw [h2, map_add]
  let R : (Dom 𝕜 →ₗ[𝕜] 𝕜) → ((Fin 3 → 𝕜) →ₗ[ℝ] ℝ) := fun g =>
    { toFun := fun y => RCLike.re (g y)
      map_add' := hadd g
      map_smul' := hreal g }
  let G : Dom 𝕜 →ₗ[𝕜] 𝕜 := (ψ.comp S).toLinearMap
  have hG : ∀ y : Dom 𝕜, G y = ψ (S y) := fun _ => rfl
  let P : Dom 𝕜 →ₗ[𝕜] 𝕜 := crd 𝕜 0 + ((σ / 4000 : ℝ) : 𝕜) • crd 𝕜 2
  have hP : ∀ y : Dom 𝕜, P y = crd 𝕜 0 y + ((σ / 4000 : ℝ) : 𝕜) * crd 𝕜 2 y := fun _ => rfl
  have hσ1 : |σ| = 1 := by rcases hσ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  obtain ⟨k, hk, hk1, hk2⟩ := extract (kk_compact 𝕜) (R G) (R P) (fun k hk => by
    change RCLike.re (ψ (S (k : Dom 𝕜))) ≤ 1
    have h1 : ‖(show Dom 𝕜 from k)‖ ≤ 1 := dom_le_one (kk_sub hk)
    calc RCLike.re (ψ (S (k : Dom 𝕜))) ≤ ‖ψ (S (k : Dom 𝕜))‖ := RCLike.re_le_norm _
      _ ≤ ‖ψ‖ * ‖S (k : Dom 𝕜)‖ := ψ.le_opNorm _
      _ ≤ ‖ψ‖ * (‖S‖ * ‖(show Dom 𝕜 from k)‖) := by gcongr; exact S.le_opNorm _
      _ ≤ 1 := by rw [hψ, hS]; linarith) (dom_closure hu.le) (by
    change RCLike.re (ψ (S u)) = 1
    rw [hψu]; simp)
  change RCLike.re (ψ (S (k : Dom 𝕜))) = 1 at hk1
  change RCLike.re (P u) ≤ RCLike.re (P (k : Dom 𝕜)) at hk2
  have hPu : 1 - (1 + 1 / 4000) * (1 / 5000) ≤ RCLike.re (P u) := by
    have h1 : P xx = 1 := by rw [hP, crd_xx0, crd_xx2, mul_zero, add_zero]
    have h2 : ‖P (xx - u)‖ ≤ (1 + 1 / 4000) * ‖(xx : Dom 𝕜) - u‖ := by
      rw [hP]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, RCLike.norm_ofReal, abs_div, hσ1]
      have a1 := crd_bound 0 (Or.inl rfl) ((xx : Dom 𝕜) - u)
      have a2 := crd_bound 2 (Or.inr rfl) ((xx : Dom 𝕜) - u)
      rw [abs_of_pos (by norm_num : (0:ℝ) < 4000)]
      linarith
    have h3 := RCLike.re_le_norm (P (xx - u))
    rw [map_sub, h1, map_sub, RCLike.one_re] at h3
    rw [map_sub, h1] at h2
    linarith
  obtain ⟨θ, s, σ', hθ, hσ', rfl⟩ := kk_cases hk
  have hr1 := rr_le s
  have hr2 := rr_pos s
  have hre : RCLike.re (θ * (rr s : 𝕜)) ≤ 1 := by
    refine (RCLike.re_le_norm _).trans ?_
    rw [norm_mul, hθ, RCLike.norm_ofReal, abs_of_pos hr2]; linarith
  have hPk : RCLike.re (P (kpt 𝕜 θ s σ')) = RCLike.re (θ * (rr s : 𝕜)) * (1 + σ * σ' / 4000) := by
    change RCLike.re (crd 𝕜 0 (kpt 𝕜 θ s σ') +
      ((σ / 4000 : ℝ) : 𝕜) * crd 𝕜 2 (kpt 𝕜 θ s σ')) = _
    rw [(crd_kpt θ s σ').1, (crd_kpt θ s σ').2.2]
    have : θ * (rr s : 𝕜) + ((σ / 4000 : ℝ) : 𝕜) * (θ * (rr s : 𝕜) * (σ' : 𝕜)) =
      ((1 + σ * σ' / 4000 : ℝ) : 𝕜) * (θ * (rr s : 𝕜)) := by push_cast; ring
    rw [this, RCLike.re_ofReal_mul, mul_comm]
  rw [hPk] at hk2
  refine ⟨θ, s, hθ, ?_⟩
  rcases hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hσ' with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
  · exact ⟨hs, hk1, by linarith⟩
  · exfalso; linarith
  · exfalso; linarith
  · exact ⟨hs, hk1, by linarith⟩

/-- Geometry at a norming generator. -/
lemma gen_contact (n : ℕ) (S : Dom 𝕜 →L[𝕜] Cod 𝕜) (hS : ‖S‖ = 1) {τ : ℝ} (hτ1 : 0.9999 ≤ τ)
    (hτ2 : τ ≤ 1)
    (hca : ∀ z : Dom 𝕜, ‖ca n (S z) - (τ : 𝕜) * crd 𝕜 0 z‖ ≤ 1 / 5000 * ‖z‖)
    (hcb : ∀ z : Dom 𝕜, ‖cb n (S z) - (τ : 𝕜) * crd 𝕜 1 z‖ ≤ 1 / 5000 * ‖z‖)
    {σ c : ℝ} (hσ : (σ = 1 ∧ c = 1) ∨ (σ = -1 ∧ c = 2)) {θ : 𝕜} {s : ℝ} (hθ : ‖θ‖ = 1)
    (hs : s ∈ ASet c) (hk : 1 ≤ ‖S (kpt 𝕜 θ s σ)‖) (hre : 0.9995 ≤ RCLike.re (θ * (rr s : 𝕜))) :
    s ≠ 0 ∧ ∃ g : ℝ, RCLike.re (inner 𝕜 (cb n (S (dvec s σ))) (cb n (S dtwo))) = g * s ∧
      0.9 ≤ g ∧ g ≤ 1.05 ∧ ‖cb n (S (dvec s σ))‖ ^ 2 ≤ 2.1 * s ^ 2 := by
  have hmem : ∀ t ∈ ASet c, kpt 𝕜 1 t σ ∈ KK 𝕜 := by
    intro t ht
    rcases hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact kp_mem t ht
    · exact km_mem t ht
  have hker : ∀ (θ : 𝕜) (t : ℝ), S (kpt 𝕜 θ t σ) = (θ * (rr t : 𝕜)) • S (dvec t σ) := fun θ t =>
    S.map_smul _ _
  have hnk : ∀ (θ : 𝕜) (t : ℝ), ‖θ‖ = 1 → ‖S (kpt 𝕜 θ t σ)‖ = rr t * ‖S (dvec t σ)‖ := by
    intro θ t h
    rw [hker, norm_smul, norm_mul, h, RCLike.norm_ofReal, abs_of_pos (rr_pos t), one_mul]
  have hle0 : ∀ t ∈ ASet c, rr t * ‖S (dvec t σ)‖ ≤ 1 := by
    intro t ht
    rw [← hnk 1 t (by simp)]
    refine (S.le_opNorm _).trans ?_
    rw [hS, one_mul]
    exact dom_le_one (kk_sub (hmem t ht))
  have hS2 : ∀ t : ℝ, S (dvec t σ) = S (dvec 0 σ) + (t : 𝕜) • S dtwo := fun t => by
    rw [dvec_eq, map_add, map_smul]
  have hle : ∀ t ∈ ASet c, ‖S (dvec 0 σ) + (t : 𝕜) • S dtwo‖ ^ 4 ≤ 1 + t ^ 4 := by
    intro t ht
    rw [← hS2]
    have h := pow_le_one₀ (n := 4) (by have := rr_pos t; positivity) (hle0 t ht)
    rw [mul_pow] at h
    have h2 := rr_pow t
    have h3 : 0 < rr t ^ 4 := by have := rr_pos t; positivity
    refine le_of_mul_le_mul_left ?_ h3
    linarith
  have heq : ‖S (dvec 0 σ) + (s : 𝕜) • S dtwo‖ ^ 4 = 1 + s ^ 4 := by
    apply le_antisymm (hle s hs)
    rw [← hS2]
    rw [hnk θ s hθ] at hk
    have h := one_le_pow₀ hk (n := 4)
    rw [mul_pow] at h
    have h2 := rr_pow s
    have h3 : 0 < rr s ^ 4 := by have := rr_pos s; positivity
    refine le_of_mul_le_mul_left ?_ h3
    linarith
  have hr : 0.9995 ≤ rr s := by
    refine hre.trans ((RCLike.re_le_norm _).trans ?_)
    rw [norm_mul, hθ, RCLike.norm_ofReal, abs_of_pos (rr_pos s), one_mul]
  have hs4 : |s| < 1 / 4 := by
    by_contra h
    push Not at h
    have h1 : (1 / 4 : ℝ) ^ 4 ≤ |s| ^ 4 := pow_le_pow_left₀ (by norm_num) h 4
    have h2 : |s| ^ 4 = s ^ 4 := by
      have : |s| ^ 4 = (|s| ^ 2) ^ 2 := by ring
      rw [this, sq_abs]; ring
    have h3 : (0.9995 : ℝ) ^ 4 ≤ rr s ^ 4 := pow_le_pow_left₀ (by norm_num) hr 4
    have h4 := rr_pow s
    rw [h2] at h1
    norm_num at h1 h3
    nlinarith
  have hc : 1 ≤ c := by rcases hσ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
  have hnd : ‖(dvec s σ : Dom 𝕜)‖ ≤ 2 := by
    have h1 : ‖(show Dom 𝕜 from kpt 𝕜 1 s σ)‖ ≤ 1 := dom_le_one (kk_sub (hmem s hs))
    have h2 : (show Dom 𝕜 from kpt 𝕜 1 s σ) = ((1 : 𝕜) * (rr s : 𝕜)) • (dvec s σ : Dom 𝕜) := rfl
    rw [h2, norm_smul, norm_mul, norm_one, one_mul, RCLike.norm_ofReal, abs_of_pos (rr_pos s)] at h1
    nlinarith [norm_nonneg (dvec s σ : Dom 𝕜)]
  have ha : ca n (S (dvec 0 σ) + (s : 𝕜) • S dtwo) ≠ 0 := by
    rw [← hS2]
    intro h0
    have h := hca (dvec s σ)
    have h1 : crd 𝕜 0 (dvec s σ) = 1 := rfl
    rw [h0, h1, zero_sub, norm_neg, mul_one, RCLike.norm_ofReal, abs_of_pos (by linarith)] at h
    linarith
  have hb : ‖cb n (S dtwo) - (τ : 𝕜)‖ ≤ 1 / 5000 * 2 := by
    have h := hcb dtwo
    have h1 : crd 𝕜 1 dtwo = 1 := rfl
    rw [h1, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left dtwo_norm (by norm_num))
  have hτn : ‖(τ : 𝕜)‖ = τ := by rw [RCLike.norm_ofReal, abs_of_pos (by linarith)]
  have hb1 := norm_sub_norm_le (cb n (S dtwo)) (τ : 𝕜)
  have hb2 := norm_sub_norm_le (τ : 𝕜) (cb n (S dtwo))
  rw [norm_sub_rev] at hb2
  rw [hτn] at hb1 hb2
  have hlow : 0.9995 ≤ ‖cb n (S dtwo)‖ := by linarith
  have hupp : ‖cb n (S dtwo)‖ ≤ 1.0004 := by linarith
  have := contact n hc (S (dvec 0 σ)) (S dtwo) hle hs hs4 heq ha (by nlinarith) (by nlinarith)
  rw [← hS2] at this
  exact this

lemma ratio_gap {p q : ℝ} (hp : p ∈ ASet 1) (hq : q ∈ ASet 2) (hp0 : p ≠ 0) (hq0 : q ≠ 0)
    (h1 : 0.6 * |p| ≤ |q|) (h2 : |q| ≤ 1.5 * |p|) : False := by
  obtain ⟨i, hi⟩ := hp.resolve_left hp0
  obtain ⟨j, hj⟩ := hq.resolve_left hq0
  have ep : |p| = (1 / 4) ^ i := by
    rcases hi with rfl | rfl
    · rw [abs_of_pos (by positivity), one_mul]
    · rw [abs_neg, abs_of_pos (by positivity), one_mul]
  have eq : |q| = 2 * (1 / 4) ^ j := by
    rcases hj with rfl | rfl
    · rw [abs_of_pos (by positivity)]
    · rw [abs_neg, abs_of_pos (by positivity)]
  rw [ep, eq] at h1 h2
  have hi0 : (0 : ℝ) < (1 / 4) ^ i := by positivity
  rcases le_or_gt j i with h | h
  · have := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1 / 4) (by norm_num) h
    linarith
  · have := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1 / 4) (by norm_num) (Nat.succ_le_of_lt h)
    rw [Nat.succ_eq_add_one, pow_succ] at this
    linarith

set_option maxHeartbeats 2000000 in
/-- No norm-one operator near the normalised `opL n` attains its norm near `xx`. -/
lemma no_approx (n : ℕ) {τ : ℝ} (hτ1 : 0.9999 ≤ τ) (hτ2 : τ ≤ 1) (S : Dom 𝕜 →L[𝕜] Cod 𝕜)
    (hS : ‖S‖ = 1) (hST : ‖S - (τ : 𝕜) • opL n‖ < 1 / 5000) {u : Dom 𝕜} (hu : ‖u‖ = 1)
    (hSu : ‖S u‖ = 1) (hux : ‖xx - u‖ < 1 / 5000) : False := by
  obtain ⟨ψ, hψ, hψu⟩ := exists_dual_vector 𝕜 (S u) (by rw [hSu]; norm_num)
  rw [hSu, RCLike.ofReal_one] at hψu
  have hdiff : ∀ z : Dom 𝕜, ‖S z - (τ : 𝕜) • opL n z‖ ≤ 1 / 5000 * ‖z‖ := fun z =>
    ((S - (τ : 𝕜) • opL n).le_opNorm z).trans (mul_le_mul_of_nonneg_right hST.le (norm_nonneg _))
  have hca : ∀ z : Dom 𝕜, ‖ca n (S z) - (τ : 𝕜) * crd 𝕜 0 z‖ ≤ 1 / 5000 * ‖z‖ := fun z => by
    refine le_trans ?_ (hdiff z)
    have := ca_le n (S z - (τ : 𝕜) • opL n z)
    rwa [ca_sub, ca_smul, opL_apply, ca_add, ca_smul, ca_smul, ca_ya, ca_yb, mul_one, mul_zero,
      add_zero] at this
  have hcb : ∀ z : Dom 𝕜, ‖cb n (S z) - (τ : 𝕜) * crd 𝕜 1 z‖ ≤ 1 / 5000 * ‖z‖ := fun z => by
    refine le_trans ?_ (hdiff z)
    have := cb_le n (S z - (τ : 𝕜) • opL n z)
    rwa [cb_sub, cb_smul, opL_apply, cb_add, cb_smul, cb_smul, cb_ya, cb_yb, mul_one, mul_zero,
      zero_add] at this
  obtain ⟨θ₁, p, hθ₁, hp, hf₁, hr₁⟩ := exists_gen S hS hu hux ψ hψ hψu (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨θ₂, q, hθ₂, hq, hf₂, hr₂⟩ := exists_gen S hS hu hux ψ hψ hψu (Or.inr ⟨rfl, rfl⟩)
  have hψle : ∀ y : Cod 𝕜, RCLike.re (ψ y) ≤ ‖y‖ := fun y => by
    refine (RCLike.re_le_norm _).trans ((ψ.le_opNorm y).trans ?_)
    rw [hψ, one_mul]
  have hSle : ∀ k ∈ KK 𝕜, ‖S (show Dom 𝕜 from k)‖ ≤ 1 := fun k hk => by
    refine (S.le_opNorm _).trans ?_
    rw [hS, one_mul]
    exact dom_le_one (kk_sub hk)
  set k₁ : Dom 𝕜 := kpt 𝕜 θ₁ p 1 with hk₁
  set k₂ : Dom 𝕜 := kpt 𝕜 θ₂ q (-1) with hk₂
  have n1 : 1 ≤ ‖S k₁‖ := by rw [← hf₁]; exact hψle _
  have n2 : 1 ≤ ‖S k₂‖ := by rw [← hf₂]; exact hψle _
  have n1' : ‖S k₁‖ = 1 := le_antisymm (hSle _ (Or.inl (ks_mem hθ₁ hp))) n1
  have n2' : ‖S k₂‖ = 1 := le_antisymm (hSle _ (Or.inr (ks_mem hθ₂ hq))) n2
  have heq : S k₁ = S k₂ := by
    by_contra hne
    obtain ⟨δ, hδ, h⟩ := exists_forall_sphere_dist_add_le_two_sub (Cod 𝕜)
      (norm_pos_iff.2 (sub_ne_zero.2 hne))
    have h1 := h n1' n2' le_rfl
    have h2 := hψle (S k₁ + S k₂)
    rw [map_add, map_add, hf₁, hf₂] at h2
    linarith
  obtain ⟨hp0, g₁, e₁, a₁, b₁, c₁⟩ :=
    gen_contact n S hS hτ1 hτ2 hca hcb (Or.inl ⟨rfl, rfl⟩) hθ₁ hp n1 hr₁
  obtain ⟨hq0, g₂, e₂, a₂, b₂, c₂⟩ :=
    gen_contact n S hS hτ1 hτ2 hca hcb (Or.inr ⟨rfl, rfl⟩) hθ₂ hq n2 hr₂
  have s1 : S k₁ = (θ₁ * (rr p : 𝕜)) • S (dvec p 1) := S.map_smul _ _
  have s2 : S k₂ = (θ₂ * (rr q : 𝕜)) • S (dvec q (-1)) := S.map_smul _ _
  have hB : θ₁ * (rr p : 𝕜) * cb n (S (dvec p 1)) = θ₂ * (rr q : 𝕜) * cb n (S (dvec q (-1))) := by
    rw [← cb_smul, ← cb_smul, ← s1, ← s2, heq]
  set B₁ := cb n (S (dvec p 1))
  set B₂ := cb n (S (dvec q (-1)))
  set β := cb n (S dtwo) with hβ
  have near : ∀ (θ : 𝕜) (s : ℝ), ‖θ‖ = 1 → 0.9995 ≤ RCLike.re (θ * (rr s : 𝕜)) →
      ‖θ * (rr s : 𝕜) - 1‖ ≤ 0.032 := by
    intro θ s h1 h2
    set z := θ * (rr s : 𝕜)
    have hz : ‖z‖ ≤ 1 := by
      rw [norm_mul, h1, one_mul, RCLike.norm_ofReal, abs_of_pos (rr_pos s)]; exact rr_le s
    have h3 : ‖z - 1‖ ^ 2 = ‖z‖ ^ 2 - 2 * RCLike.re z + 1 := by
      rw [@norm_sub_sq 𝕜]; simp [RCLike.inner_apply]
    have h4 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by norm_num) ?_
    rw [h3]; linarith
  have w1 := near θ₁ p hθ₁ hr₁
  have w2 := near θ₂ q hθ₂ hr₂
  set c₁' := θ₁ * (rr p : 𝕜)
  set c₂' := θ₂ * (rr q : 𝕜)
  have hc2 : 0.9995 ≤ ‖c₂'‖ := hr₂.trans (RCLike.re_le_norm _)
  have hd : ‖B₂ - B₁‖ ≤ 0.065 * ‖B₁‖ := by
    have h1 : c₂' * (B₂ - B₁) = ((c₁' - 1) - (c₂' - 1)) * B₁ := by
      rw [mul_sub, ← hB]; ring
    have h2 : ‖c₂'‖ * ‖B₂ - B₁‖ ≤ 0.064 * ‖B₁‖ := by
      rw [← norm_mul, h1, norm_mul]
      refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
      linarith
    have h3 : 0.9995 * ‖B₂ - B₁‖ ≤ ‖c₂'‖ * ‖B₂ - B₁‖ :=
      mul_le_mul_of_nonneg_right hc2 (norm_nonneg _)
    have := norm_nonneg B₁
    linarith
  have hB1 : ‖B₁‖ ≤ 1.45 * |p| := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) (c₁.trans ?_)
    rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg p]
  have hSd : ‖β‖ ≤ 2 := by
    refine (cb_le n _).trans ((S.le_opNorm _).trans ?_)
    rw [hS, one_mul]; exact dtwo_norm
  have hsub : |g₂ * q - g₁ * p| ≤ 0.2 * |p| := by
    rw [← e₁, ← e₂, ← map_sub, ← inner_sub_left]
    refine (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    calc ‖B₂ - B₁‖ * ‖β‖ ≤ (0.065 * (1.45 * |p|)) * 2 := by
          refine mul_le_mul (hd.trans ?_) hSd (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hB1 (by norm_num)
      _ ≤ 0.2 * |p| := by nlinarith [abs_nonneg p]
  have t1 := abs_sub_abs_le_abs_sub (g₂ * q) (g₁ * p)
  have t2 := abs_sub_abs_le_abs_sub (g₁ * p) (g₂ * q)
  rw [abs_sub_comm] at t2
  rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < g₁), abs_of_pos (by linarith : 0 < g₂)]
    at t1 t2
  have ap : 0 < |p| := abs_pos.2 hp0
  have aq : 0 < |q| := abs_pos.2 hq0
  have v1 := mul_le_mul_of_nonneg_right a₁ ap.le
  have v2 := mul_le_mul_of_nonneg_right b₁ ap.le
  have v3 := mul_le_mul_of_nonneg_right a₂ aq.le
  have v4 := mul_le_mul_of_nonneg_right b₂ aq.le
  have u1 : |q| ≤ 1.5 * |p| := by linarith
  have u2 : 0.6 * |p| ≤ |q| := by linarith
  exact ratio_gap hp hq hp0 hq0 u2 u1

end operators

lemma norm_normalize {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (L : X →L[𝕜] Y) (h : 0 < ‖L‖) :
    ‖((‖L‖⁻¹ : ℝ) : 𝕜) • L‖ = 1 := by
  rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (by positivity), inv_mul_cancel₀ h.ne']

/-- Question 5.11 has a negative answer over `ℝ` and over `ℂ`. -/
theorem not_statementOver (𝕜 : Type) [RCLike 𝕜] : ¬ StatementOver 𝕜 := by
  intro H
  obtain ⟨η, hη, -, h⟩ := H (Dom 𝕜) (Cod 𝕜) (1 / 5000) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < min η (1 / 10000) by positivity)
  have hn' : eta n < min η (1 / 10000) := hn
  have h0 := eta_pos n
  have h1 : eta n < η := hn'.trans_le (min_le_left _ _)
  have h2 : eta n < 1 / 10000 := hn'.trans_le (min_le_right _ _)
  have h3 : eta n ^ 2 ≤ eta n := by nlinarith [eta_le n]
  set N := ‖(opL n : Dom 𝕜 →L[𝕜] Cod 𝕜)‖ with hN
  have hN2 : N ≤ 1 + eta n ^ 2 :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) (opL_bound n)
  have hN1 : 1 ≤ N := by
    have := (opL n : Dom 𝕜 →L[𝕜] Cod 𝕜).le_opNorm xx
    rwa [opL_xx, xx_norm, mul_one] at this
  have hτ2 : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
  have hτ1 : 1 - eta n ≤ N⁻¹ := by
    rw [← one_div, le_div_iff₀ (by linarith)]
    nlinarith
  have hT : ‖((N⁻¹ : ℝ) : 𝕜) • (opL n : Dom 𝕜 →L[𝕜] Cod 𝕜)‖ = 1 :=
    norm_normalize _ (by rw [← hN]; linarith)
  obtain ⟨S, u, hu, hS, hSu, hST, hxu⟩ := h _ hT xx xx_norm (by
    rw [smul_apply, norm_smul, opL_xx, RCLike.norm_ofReal,
      abs_of_pos (by positivity)]
    linarith)
  exact no_approx n (by linarith) hτ2 S hS hST hu hSu hxu

/-- Question 5.11 of arXiv:2512.10442 (H. del Rio, "Bollobas-type theorems for range strongly
exposing operators"), answered affirmatively: "Suppose that X has finite dimension and Y is
uniformly convex. Does the pair (X, Y) have the BPBp(-RSE)?" Here `X` and `Y` are Banach spaces
over `𝕜`, which is `ℝ` or `ℂ`. The question is stated for the classical BPBp, the weaker of the
two properties; `not_rse` below refutes the BPBp-RSE as well, and `not_statementOver` refutes the
statement over each of the two fields separately. -/
def Statement : Prop := ∀ (𝕜 : Type) [RCLike 𝕜], StatementOver 𝕜

/-- The BPBp-RSE implies the BPBp. -/
lemma HasBPBpRSE.hasBPBp {𝕜 : Type*} [RCLike 𝕜] {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (h : HasBPBpRSE 𝕜 X Y) :
    HasBPBp 𝕜 X Y := by
  intro ε hε
  obtain ⟨η, h1, h2, h3⟩ := h ε hε
  refine ⟨η, h1, h2, fun T hT x hx hTx => ?_⟩
  obtain ⟨S, x₀, -, h4⟩ := h3 T hT x hx hTx
  exact ⟨S, x₀, h4⟩

/-- Over each of the fields `ℝ`, `ℂ` there is a pair with `X` finite-dimensional and `Y` uniformly
convex that fails the BPBp-RSE. -/
theorem not_rse (𝕜 : Type) [RCLike 𝕜] : ¬ ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [FiniteDimensional 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [UniformConvexSpace Y], HasBPBpRSE 𝕜 X Y := fun h =>
  not_statementOver 𝕜 fun X Y => by
    intros
    exact (h X Y).hasBPBp

/-- The answer to Question 5.11 is negative. -/
theorem solution : ¬ Statement := fun h => not_statementOver ℝ (h ℝ)

end Swarm
