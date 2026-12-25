import Mathlib

namespace Swarm

open Filter Topology Asymptotics
open scoped Matrix.Norms.Frobenius

/-- The space `S^n` of real symmetric `n × n` matrices, as a subspace of all real matrices.
It carries the Frobenius norm. -/
def SymMat (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {A | A.IsSymm}
  add_mem' := fun ha hb => Matrix.IsSymm.add ha hb
  zero_mem' := Matrix.isSymm_zero
  smul_mem' := fun c _ ha => Matrix.IsSymm.smul ha c

theorem SymMat.isHermitian {n : ℕ} (X : SymMat n) :
    (X : Matrix (Fin n) (Fin n) ℝ).IsHermitian := by
  have h : (X : Matrix (Fin n) (Fin n) ℝ).IsSymm := X.2
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact h

/-- The vector `λ(X)` of the eigenvalues, with multiplicity, of a real symmetric matrix `X`.
(It is only composed with permutation-invariant functions and sets, so the order in which the
eigenvalues are listed is irrelevant.) -/
noncomputable def eig {n : ℕ} (X : SymMat n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 X.isHermitian.eigenvalues

/-- `f : Q → ℝ` is a `ϑ`-self-concordant barrier on the open convex set `Q`:
`f` is convex and three times continuously differentiable on `Q`,
`|D³f(x)[h,h,h]| ≤ 2 (D²f(x)[h,h])^{3/2}`, `|Df(x)[h]| ≤ √ϑ (D²f(x)[h,h])^{1/2}`,
and `f(y) → +∞` when `y ∈ Q` tends to a boundary point of `Q`. -/
structure IsSCBarrier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ϑ : ℝ) (Q : Set E) (f : E → ℝ) : Prop where
  convexOn : ConvexOn ℝ Q f
  contDiffOn : ContDiffOn ℝ 3 f Q
  third : ∀ x ∈ Q, ∀ h : E, |iteratedFDeriv ℝ 3 f x (fun _ => h)|
    ≤ 2 * (iteratedFDeriv ℝ 2 f x (fun _ => h)) ^ (3 / 2 : ℝ)
  first : ∀ x ∈ Q, ∀ h : E, |fderiv ℝ f x h|
    ≤ Real.sqrt ϑ * (iteratedFDeriv ℝ 2 f x (fun _ => h)) ^ (1 / 2 : ℝ)
  boundary : ∀ x ∈ frontier Q, Tendsto f (𝓝[Q] x) atTop

/-- Permutation of the coordinates of a vector of `ℝ^n`. -/
def permute {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => x (σ i))

/-- Tunçel's conjecture (1995), in its exact form, as stated in J. Peña and H. Sendov,
"Spectral self-concordant barriers: a proof of a conjecture by Tunçel", arXiv:2610.17442:
a symmetric function `f` on an open convex symmetric set `Q ⊆ ℝ^n` is a self-concordant barrier
if and only if the corresponding spectral function `F = f ∘ λ` is one on `{X ∈ S^n : λ(X) ∈ Q}`.
As everywhere in that paper, `f` is assumed non-degenerate
(`D²f(x)[h,h] = 0` only for `h = 0`). The self-concordance constant is the same (`2`) on both
sides, while the barrier parameters are not even required to agree. (The paper proves the
statement after multiplying `F` by a constant that depends on `ϑ`.) -/
def Statement : Prop :=
  ∀ (n : ℕ) (Q : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ),
    Q.Nonempty → IsOpen Q → Convex ℝ Q →
    (∀ σ : Equiv.Perm (Fin n), ∀ x ∈ Q, permute σ x ∈ Q) →
    (∀ σ : Equiv.Perm (Fin n), ∀ x ∈ Q, f (permute σ x) = f x) →
    (∀ x ∈ Q, ∀ h, iteratedFDeriv ℝ 2 f x (fun _ => h) = 0 → h = 0) →
    ((∃ ϑ : ℝ, 0 ≤ ϑ ∧ IsSCBarrier ϑ Q f) ↔
      (∃ ϑ : ℝ, 0 ≤ ϑ ∧ IsSCBarrier ϑ {X : SymMat n | eig X ∈ Q} (fun X => f (eig X))))

/-! ### Derivatives along lines -/

section Lines
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem line_step {Q : Set E} (hQ : IsOpen Q) {f : E → ℝ} (hf : ContDiffOn ℝ 3 f Q)
    {x : E} (h : E) {t : ℝ} (hx : x + t • h ∈ Q) (k : ℕ) (hk : k < 3) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ k f (x + s • h) (fun _ => h))
      (iteratedFDeriv ℝ (k + 1) f (x + t • h) (fun _ => h)) t := by
  have h1 : ContDiffAt ℝ 3 f (x + t • h) := hf.contDiffAt (hQ.mem_nhds hx)
  have h2 : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) (x + t • h) :=
    h1.differentiableAt_iteratedFDeriv (by exact_mod_cast hk)
  have h3 : HasDerivAt (fun s : ℝ => x + s • h) h t := by
    simpa using ((hasDerivAt_id t).smul_const h).const_add x
  have h4 := h2.hasFDerivAt.comp_hasDerivAt t h3
  have h5 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ
    (fun _ => h)).hasFDerivAt).comp_hasDerivAt t h4
  rw [iteratedFDeriv_succ_apply_left]
  exact h5

/-- The derivatives along a line, computed from explicit successive derivatives. -/
theorem line_derivs {Q : Set E} (hQ : IsOpen Q) {f : E → ℝ} (hf : ContDiffOn ℝ 3 f Q)
    {x : E} (hx : x ∈ Q) (h : E) (g0 g1 g2 g3 : ℝ → ℝ)
    (e0 : ∀ t : ℝ, x + t • h ∈ Q → f (x + t • h) = g0 t)
    (e1 : ∀ t : ℝ, x + t • h ∈ Q → HasDerivAt g0 (g1 t) t)
    (e2 : ∀ t : ℝ, x + t • h ∈ Q → HasDerivAt g1 (g2 t) t)
    (e3 : ∀ t : ℝ, x + t • h ∈ Q → HasDerivAt g2 (g3 t) t) :
    iteratedFDeriv ℝ 1 f x (fun _ => h) = g1 0 ∧
    iteratedFDeriv ℝ 2 f x (fun _ => h) = g2 0 ∧
    iteratedFDeriv ℝ 3 f x (fun _ => h) = g3 0 := by
  have hop : IsOpen {t : ℝ | x + t • h ∈ Q} := hQ.preimage (by fun_prop)
  have key : ∀ k < 3, ∀ a b : ℝ → ℝ,
      (∀ t : ℝ, x + t • h ∈ Q → iteratedFDeriv ℝ k f (x + t • h) (fun _ => h) = a t) →
      (∀ t : ℝ, x + t • h ∈ Q → HasDerivAt a (b t) t) →
      (∀ t : ℝ, x + t • h ∈ Q → iteratedFDeriv ℝ (k+1) f (x + t • h) (fun _ => h) = b t) := by
    intro k hk a b ha hb t ht
    have h1 := line_step hQ hf h ht k hk
    have h2 : (fun s : ℝ => iteratedFDeriv ℝ k f (x + s • h) (fun _ => h)) =ᶠ[𝓝 t] a := by
      filter_upwards [hop.mem_nhds ht] with s hs using ha s hs
    exact (h1.congr_of_eventuallyEq h2.symm).unique (hb t ht)
  have k0 : ∀ t : ℝ, x + t • h ∈ Q → iteratedFDeriv ℝ 0 f (x + t • h) (fun _ => h) = g0 t := by
    intro t ht; rw [iteratedFDeriv_zero_apply]; exact e0 t ht
  have k1 := key 0 (by norm_num) g0 g1 k0 e1
  have k2 := key 1 (by norm_num) g1 g2 k1 e2
  have k3 := key 2 (by norm_num) g2 g3 k2 e3
  have hx0 : x + (0:ℝ) • h ∈ Q := by simpa using hx
  have a1 := k1 0 hx0
  have a2 := k2 0 hx0
  have a3 := k3 0 hx0
  simp only [zero_smul, add_zero] at a1 a2 a3
  exact ⟨a1, a2, a3⟩

/-- Integrating a little-o. -/
theorem littleO_integrate {R R1 : ℝ → ℝ} (h0 : R 0 = 0)
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt R (R1 t) t) (n : ℕ)
    (ho : R1 =o[𝓝 0] (fun t : ℝ => t ^ n)) : R =o[𝓝 0] (fun t : ℝ => t ^ (n+1)) := by
  rw [isLittleO_iff] at ho ⊢
  intro c hc
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (hd.and (ho hc))
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have hsub : ∀ y ∈ Set.uIcc (0:ℝ) t, |y| ≤ |t| := by
    intro y hy
    have := Set.abs_sub_left_of_mem_uIcc hy
    simpa using this
  have hm := (convex_uIcc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := R) (f' := R1) (C := c * |t| ^ n) (x := 0) (y := t) ?_ ?_ Set.left_mem_uIcc
    Set.right_mem_uIcc
  · rw [h0, sub_zero, sub_zero] at hm
    simpa [pow_succ, mul_assoc] using hm
  · intro y hy
    refine (hb ?_).1.hasDerivWithinAt
    rw [Real.dist_eq, sub_zero] at ht ⊢
    exact (hsub y hy).trans_lt ht
  · intro y hy
    have hy' : dist y 0 < δ := by
      rw [Real.dist_eq, sub_zero] at ht ⊢
      exact (hsub y hy).trans_lt ht
    refine (hb hy').2.trans ?_
    rw [norm_pow, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) (hsub y hy) n) hc.le

/-- Taylor expansion of order three (Peano remainder). -/
theorem taylor3 {g0 g1 g2 : ℝ → ℝ} {c : ℝ}
    (e1 : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt g0 (g1 t) t)
    (e2 : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt g1 (g2 t) t)
    (e3 : HasDerivAt g2 c 0) :
    (fun t => g0 t - (g0 0 + g1 0 * t + g2 0 / 2 * t ^ 2 + c / 6 * t ^ 3))
      =o[𝓝 0] (fun t : ℝ => t ^ 3) := by
  have s2 : (fun t => g2 t - (g2 0 + c * t)) =o[𝓝 0] (fun t : ℝ => t ^ 1) := by
    have := e3.isLittleO
    refine (this.congr (fun t => ?_) (fun t => ?_))
    · simp; ring
    · simp
  have s1 : (fun t => g1 t - (g1 0 + g2 0 * t + c / 2 * t ^ 2)) =o[𝓝 0] (fun t : ℝ => t ^ 2) := by
    refine littleO_integrate (by simp) ?_ 1 s2
    filter_upwards [e2] with t ht
    have h1 : HasDerivAt (fun t : ℝ => g1 0 + g2 0 * t + c / 2 * t ^ 2) (g2 0 + c * t) t := by
      have := (((hasDerivAt_id t).const_mul (g2 0)).const_add (g1 0)).add
        ((hasDerivAt_pow 2 t).const_mul (c/2))
      convert! this using 1
      simp; ring
    exact ht.sub h1
  refine littleO_integrate (by simp) ?_ 2 s1
  filter_upwards [e1] with t ht
  have h1 : HasDerivAt (fun t : ℝ => g0 0 + g1 0 * t + g2 0 / 2 * t ^ 2 + c / 6 * t ^ 3)
      (g1 0 + g2 0 * t + c / 2 * t ^ 2) t := by
    have := ((((hasDerivAt_id t).const_mul (g1 0)).const_add (g0 0)).add
      ((hasDerivAt_pow 2 t).const_mul (g2 0 /2))).add ((hasDerivAt_pow 3 t).const_mul (c/6))
    convert! this using 1
    simp; ring
  exact ht.sub h1

/-- Uniqueness of expansions of order three. -/
theorem expansion_unique {a0 a1 a2 a3 : ℝ}
    (h : (fun t : ℝ => a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3) =o[𝓝 0] (fun t : ℝ => t ^ 3)) :
    a2 = 0 ∧ a3 = 0 := by
  have hne : (𝓝[≠] (0:ℝ)).NeBot := inferInstance
  have step : ∀ (n : ℕ) (p : ℝ → ℝ), Continuous p →
      (fun t : ℝ => t ^ n * p t) =o[𝓝 0] (fun t : ℝ => t ^ n) → p 0 = 0 := by
    intro n p hp ho
    have h1 := (ho.mono (nhdsWithin_le_nhds (s := {0}ᶜ))).tendsto_div_nhds_zero
    have h2 : Tendsto p (𝓝[≠] 0) (𝓝 0) := by
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have : t ≠ 0 := ht
      field_simp
    exact tendsto_nhds_unique (hp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h2
  have mono : ∀ m : ℕ, m ≤ 3 → (fun t : ℝ => t ^ 3) =O[𝓝 0] (fun t : ℝ => t ^ m) := by
    intro m hm
    exact IsBigO.pow_of_le_right_zero hm
  have h0 : a0 = 0 := by
    have := step 0 (fun t : ℝ => a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3) (by fun_prop)
      (by simpa using h.trans_isBigO (mono 0 (by norm_num)))
    simpa using this
  have h1 : a1 = 0 := by
    have := step 1 (fun t : ℝ => a1 + a2 * t + a3 * t ^ 2) (by fun_prop)
      ((h.trans_isBigO (mono 1 (by norm_num))).congr_left (fun t => by rw [h0]; ring))
    simpa using this
  have h2 : a2 = 0 := by
    have := step 2 (fun t : ℝ => a2 + a3 * t) (by fun_prop)
      ((h.trans_isBigO (mono 2 (by norm_num))).congr_left (fun t => by rw [h0, h1]; ring))
    simpa using this
  refine ⟨h2, ?_⟩
  have := step 3 (fun _ : ℝ => a3) (by fun_prop) (h.congr_left (fun t => by rw [h0, h1, h2]; ring))
  simpa using this

end Lines

/-! ### The function -/

/-- The frequency. -/
noncomputable def w : ℝ := 2000 * Real.pi

theorem w_ge : 6000 ≤ w := by unfold w; nlinarith [Real.pi_gt_three]

theorem w_pos : 0 < w := by linarith [w_ge]

/-- The phase `ω (p log a + q log b)`. -/
noncomputable def ph (p q a b : ℝ) : ℝ := w * (p * Real.log a + q * Real.log b)

noncomputable def m0 (p q a b : ℝ) : ℝ := Real.sin (ph p q a b) / w ^ 3
noncomputable def m1 (p q a b h k : ℝ) : ℝ :=
  Real.cos (ph p q a b) * (p * (h / a) + q * (k / b)) / w ^ 2
noncomputable def m2 (p q a b h k : ℝ) : ℝ :=
  -(Real.cos (ph p q a b) * (p * (h / a) ^ 2 + q * (k / b) ^ 2)) / w ^ 2
    - Real.sin (ph p q a b) * (p * (h / a) + q * (k / b)) ^ 2 / w
noncomputable def m3 (p q a b h k : ℝ) : ℝ :=
  2 * (Real.cos (ph p q a b) * (p * (h / a) ^ 3 + q * (k / b) ^ 3)) / w ^ 2
    + 3 * (Real.sin (ph p q a b) * (p * (h / a) + q * (k / b)) *
        (p * (h / a) ^ 2 + q * (k / b) ^ 2)) / w
    - Real.cos (ph p q a b) * (p * (h / a) + q * (k / b)) ^ 3

/-- The symmetric function of two positive variables giving the counterexample. -/
noncomputable def f0 (a b : ℝ) : ℝ :=
  -(10028 / 10000) * (Real.log a + Real.log b) + 1 / 10000 *
    (-15 * m0 1 0 a b - 15 * m0 0 1 a b + 20 * m0 1 1 a b + 2 * m0 2 1 a b + 2 * m0 1 2 a b)
noncomputable def f1 (a b h k : ℝ) : ℝ :=
  -(10028 / 10000) * (h / a + k / b) + 1 / 10000 *
    (-15 * m1 1 0 a b h k - 15 * m1 0 1 a b h k + 20 * m1 1 1 a b h k + 2 * m1 2 1 a b h k
      + 2 * m1 1 2 a b h k)
noncomputable def f2 (a b h k : ℝ) : ℝ :=
  (10028 / 10000) * ((h / a) ^ 2 + (k / b) ^ 2) + 1 / 10000 *
    (-15 * m2 1 0 a b h k - 15 * m2 0 1 a b h k + 20 * m2 1 1 a b h k + 2 * m2 2 1 a b h k
      + 2 * m2 1 2 a b h k)
noncomputable def f3 (a b h k : ℝ) : ℝ :=
  -(2 * (10028 / 10000)) * ((h / a) ^ 3 + (k / b) ^ 3) + 1 / 10000 *
    (-15 * m3 1 0 a b h k - 15 * m3 0 1 a b h k + 20 * m3 1 1 a b h k + 2 * m3 2 1 a b h k
      + 2 * m3 1 2 a b h k)

section Deriv
variable {a b h k t : ℝ}

theorem lin_deriv (a h t : ℝ) : HasDerivAt (fun s : ℝ => a + s * h) h t := by
  simpa using ((hasDerivAt_id t).mul_const h).const_add a

theorem log_deriv (ha : 0 < a + t * h) :
    HasDerivAt (fun s : ℝ => Real.log (a + s * h)) (h / (a + t * h)) t :=
  (lin_deriv a h t).log ha.ne'

theorem div_deriv (ha : 0 < a + t * h) :
    HasDerivAt (fun s : ℝ => h / (a + s * h)) (-(h / (a + t * h)) ^ 2) t := by
  have := (hasDerivAt_const t h).div (lin_deriv a h t) ha.ne'
  convert! this using 1
  field_simp
  ring

theorem ph_deriv (p q : ℝ) (ha : 0 < a + t * h) (hb : 0 < b + t * k) :
    HasDerivAt (fun s : ℝ => ph p q (a + s * h) (b + s * k))
      (w * (p * (h / (a + t * h)) + q * (k / (b + t * k)))) t :=
  (((log_deriv ha).const_mul p).add ((log_deriv hb).const_mul q)).const_mul w

theorem m0_deriv (p q : ℝ) (ha : 0 < a + t * h) (hb : 0 < b + t * k) :
    HasDerivAt (fun s : ℝ => m0 p q (a + s * h) (b + s * k))
      (m1 p q (a + t * h) (b + t * k) h k) t := by
  have := ((ph_deriv p q ha hb).sin).div_const (w ^ 3)
  have hw := w_pos.ne'
  convert! this using 1
  unfold m1; field_simp

theorem m1_deriv (p q : ℝ) (ha : 0 < a + t * h) (hb : 0 < b + t * k) :
    HasDerivAt (fun s : ℝ => m1 p q (a + s * h) (b + s * k) h k)
      (m2 p q (a + t * h) (b + t * k) h k) t := by
  have := (((ph_deriv p q ha hb).cos).mul
    (((div_deriv ha).const_mul p).add ((div_deriv hb).const_mul q))).div_const (w ^ 2)
  have hw := w_pos.ne'
  convert! this using 1
  unfold m2
  simp only [Pi.add_apply]
  generalize h / (a + t * h) = u
  generalize k / (b + t * k) = v
  field_simp
  ring

theorem m2_deriv (p q : ℝ) (ha : 0 < a + t * h) (hb : 0 < b + t * k) :
    HasDerivAt (fun s : ℝ => m2 p q (a + s * h) (b + s * k) h k)
      (m3 p q (a + t * h) (b + t * k) h k) t := by
  have h1 := ((((ph_deriv p q ha hb).cos).mul
    ((((div_deriv ha).pow 2).const_mul p).add (((div_deriv hb).pow 2).const_mul q))).neg).div_const
      (w ^ 2)
  have h2 := (((ph_deriv p q ha hb).sin).mul
    ((((div_deriv ha).const_mul p).add ((div_deriv hb).const_mul q)).pow 2)).div_const w
  have := h1.sub h2
  have hw := w_pos.ne'
  convert! this using 1
  unfold m3
  simp only [Pi.add_apply, Pi.pow_apply]
  generalize h / (a + t * h) = u
  generalize k / (b + t * k) = v
  field_simp
  ring

theorem f0_deriv (ha : 0 < a + t * h) (hb : 0 < b + t * k) :
    HasDerivAt (fun s : ℝ => f0 (a + s * h) (b + s * k)) (f1 (a + t * h) (b + t * k) h k) t :=
  (((log_deriv ha).add (log_deriv hb)).const_mul _).add
    ((((((((m0_deriv 1 0 ha hb).const_mul (-15)).sub ((m0_deriv 0 1 ha hb).const_mul 15))).add
      ((m0_deriv 1 1 ha hb).const_mul 20)).add ((m0_deriv 2 1 ha hb).const_mul 2)).add
      ((m0_deriv 1 2 ha hb).const_mul 2)).const_mul _)

theorem f1_deriv (ha : 0 < a + t * h) (hb : 0 < b + t * k) :
    HasDerivAt (fun s : ℝ => f1 (a + s * h) (b + s * k) h k)
      (f2 (a + t * h) (b + t * k) h k) t := by
  have := (((div_deriv ha).add (div_deriv hb)).const_mul (-(10028 / 10000 : ℝ))).add
    ((((((((m1_deriv 1 0 ha hb).const_mul (-15)).sub ((m1_deriv 0 1 ha hb).const_mul 15))).add
      ((m1_deriv 1 1 ha hb).const_mul 20)).add ((m1_deriv 2 1 ha hb).const_mul 2)).add
      ((m1_deriv 1 2 ha hb).const_mul 2)).const_mul (1 / 10000 : ℝ))
  convert! this using 1
  unfold f2; ring

theorem f2_deriv (ha : 0 < a + t * h) (hb : 0 < b + t * k) :
    HasDerivAt (fun s : ℝ => f2 (a + s * h) (b + s * k) h k)
      (f3 (a + t * h) (b + t * k) h k) t := by
  have := ((((div_deriv ha).pow 2).add ((div_deriv hb).pow 2)).const_mul (10028 / 10000 : ℝ)).add
    ((((((((m2_deriv 1 0 ha hb).const_mul (-15)).sub ((m2_deriv 0 1 ha hb).const_mul 15))).add
      ((m2_deriv 1 1 ha hb).const_mul 20)).add ((m2_deriv 2 1 ha hb).const_mul 2)).add
      ((m2_deriv 1 2 ha hb).const_mul 2)).const_mul (1 / 10000 : ℝ))
  convert! this using 1
  unfold f3; push_cast; ring

end Deriv

/-! ### The inequalities for `f` -/

theorem trig_bound (x y : ℝ) :
    -15 * Real.cos x + 20 * Real.cos (x + y) + 16 * Real.cos (2 * x + y)
      + 2 * Real.cos (x + 2 * y) ≤ 25 := by
  obtain ⟨s, rfl⟩ : ∃ s, y = s - x := ⟨x + y, by ring⟩
  have e1 : x + (s - x) = s := by ring
  have e2 : 2 * x + (s - x) = x + s := by ring
  have e3 : x + 2 * (s - x) = 2 * s - x := by ring
  rw [e1, e2, e3, Real.cos_add, Real.cos_sub, Real.cos_two_mul, Real.sin_two_mul]
  have h1 := Real.sin_sq_add_cos_sq s
  have h2 := Real.sin_sq_add_cos_sq x
  have hc1 := Real.cos_le_one s
  have hc2 := Real.neg_one_le_cos s
  set c := Real.cos s
  set S := Real.sin s
  set C := Real.cos x
  set Z := Real.sin x
  have hS : S ^ 2 = 1 - c ^ 2 := by linarith
  have key : (C * (-17 + 16 * c + 4 * c ^ 2) + Z * (S * (4 * c - 16))) ^ 2 ≤ (25 - 20 * c) ^ 2 := by
    have cs : (C * (-17 + 16 * c + 4 * c ^ 2) + Z * (S * (4 * c - 16))) ^ 2
        ≤ (-17 + 16 * c + 4 * c ^ 2) ^ 2 + (S * (4 * c - 16)) ^ 2 := by
      have hid : (-17 + 16 * c + 4 * c ^ 2) ^ 2 + (S * (4 * c - 16)) ^ 2
          = (Z ^ 2 + C ^ 2) * ((-17 + 16 * c + 4 * c ^ 2) ^ 2 + (S * (4 * c - 16)) ^ 2) := by
        rw [h2, one_mul]
      rw [hid]
      nlinarith [sq_nonneg (C * (S * (4 * c - 16)) - Z * (-17 + 16 * c + 4 * c ^ 2))]
    refine cs.trans ?_
    rw [mul_pow, hS]
    nlinarith [mul_nonneg (sub_nonneg.2 hc1) (sq_nonneg (c - 1/2)), sq_nonneg (c - 1/2),
      mul_nonneg (sub_nonneg.2 hc1) (sq_nonneg (c - 3/5)), sq_nonneg (c - 3/5)]
  have := abs_le_of_sq_le_sq key (by linarith)
  nlinarith [this.2]

theorem trig_lower (x y : ℝ) :
    -53 ≤ -15 * Real.cos x + 20 * Real.cos (x + y) + 16 * Real.cos (2 * x + y)
      + 2 * Real.cos (x + 2 * y) := by
  linarith [Real.cos_le_one x, Real.neg_one_le_cos (x+y), Real.neg_one_le_cos (2*x+y),
    Real.neg_one_le_cos (x+2*y)]

/-- The two-variable inequality behind self-concordance. -/
theorem core_ineq {r p q : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : r ^ 2 = p ^ 2 + q ^ 2) :
    20081 / 10000 * (p ^ 3 + q ^ 3) + 96 / 10000 * (p * q * (p + q)) + 1 / 50000 * r ^ 3
      ≤ 20083 / 10000 * r ^ 3 := by
  rcases hr.eq_or_lt with h0 | hr
  · have hp0 : p = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    have hq0 : q = 0 := by nlinarith [sq_nonneg p, sq_nonneg q]
    rw [← h0, hp0, hq0]; norm_num
  have hpr : p ≤ r := by nlinarith [sq_nonneg q]
  have hqr : q ≤ r := by nlinarith [sq_nonneg p]
  have hs : p + q ≤ 3 / 2 * r := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [sq_nonneg (p - q)]
  have e : r * (r ^ 3 - p ^ 3 - q ^ 3) ≥ p ^ 2 * q ^ 2 := by
    have h1 : 0 ≤ p ^ 2 * (r - p) ^ 2 := by positivity
    have h2 : 0 ≤ q ^ 2 * (r - q) ^ 2 := by positivity
    have h4 : r ^ 4 = r ^ 2 * (p ^ 2 + q ^ 2) := by rw [← h]; ring
    have h5 : r ^ 4 = (p ^ 2 + q ^ 2) ^ 2 := by rw [← h]; ring
    nlinarith
  have h3 : p * q * (p + q) ≤ p * q * (3 / 2 * r) :=
    mul_le_mul_of_nonneg_left hs (mul_nonneg hp hq)
  have : 0 ≤ r * (20083 / 10000 * r ^ 3 - (20081 / 10000 * (p ^ 3 + q ^ 3)
      + 96 / 10000 * (p * q * (p + q)) + 1 / 50000 * r ^ 3)) := by
    nlinarith [mul_le_mul_of_nonneg_left h3 hr.le, sq_nonneg (p * q - 1 / 200 * r ^ 2)]
  have := nonneg_of_mul_nonneg_right this hr
  linarith

end Swarm
