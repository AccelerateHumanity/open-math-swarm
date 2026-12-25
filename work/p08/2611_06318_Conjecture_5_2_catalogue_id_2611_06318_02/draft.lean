import Mathlib

open MeasureTheory Filter Topology Set

namespace Swarm

/-- Euclidean space `ℝ^N`. -/
abbrev E (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- The critical decay `α_c = (σ+2)/(p-m)`. -/
noncomputable def alphaC (m σ p : ℝ) : ℝ := (σ + 2) / (p - m)

/-- The amplitude `A = [α_c m (N-2-α_c m)]^{1/(p-m)}` of the singular steady state. -/
noncomputable def amp (N : ℕ) (m σ p : ℝ) : ℝ :=
  (alphaC m σ p * m * (N - 2 - alphaC m σ p * m)) ^ (1 / (p - m))

/-- The Joseph-Lundgren condition (5.1): `p > p_**` and
`(N-2-2a)^2 ≥ 4(σ+2)(N-2-a)` with `a = α_c m`. -/
def JosephLundgren (N : ℕ) (m σ p : ℝ) : Prop :=
  m * (N + 2 * σ + 2) / (N - 2) < p ∧
    4 * (σ + 2) * (N - 2 - alphaC m σ p * m) ≤ (N - 2 - 2 * (alphaC m σ p * m)) ^ 2

/-- The class `A_r`: nonnegative functions in `L^{r+1} ∩ L^∞`. -/
def ClassA (N : ℕ) (r : ℝ) (u₀ : E N → ℝ) : Prop :=
  (∀ᵐ x, 0 ≤ u₀ x) ∧ MemLp u₀ (ENNReal.ofReal (r + 1)) ∧ MemLp u₀ ⊤

/-- The regularised reaction `(|x|²+η²)^{σ/2} s^p / (1+η s^{p-1})` of the problem `(R_η)`. -/
noncomputable def reac {N : ℕ} (σ p η : ℝ) (x : E N) (s : ℝ) : ℝ :=
  (‖x‖ ^ 2 + η ^ 2) ^ (σ / 2) * (s ^ p / (1 + η * s ^ (p - 1)))

/-- `G` is the weak gradient of `f` on `ℝ^N`. -/
def IsWeakGradient {N : ℕ} (f : E N → ℝ) (G : E N → E N) : Prop :=
  LocallyIntegrable f ∧ LocallyIntegrable G ∧
    ∀ (φ : E N → ℝ) (i : Fin N), ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, f x * fderiv ℝ φ x (EuclideanSpace.single i 1) = -∫ x, G x i * φ x

/-- `u` is a global weak solution of `(R_η)` with the truncated datum `u₀ 1_{B(0,1/η)}`, in the
class `C([0,∞), L¹) ∩ L^∞_loc([0,∞), L^∞)`, with `∇u^m ∈ L²_loc([0,∞), L²)`. -/
structure IsRegularised {N : ℕ} (m σ p η : ℝ) (u₀ : E N → ℝ) (u : ℝ → E N → ℝ) : Prop where
  meas : AEStronglyMeasurable (Function.uncurry u)
    ((volume.restrict (Ici (0 : ℝ))).prod volume)
  nonneg : ∀ t, 0 ≤ t → ∀ᵐ x, 0 ≤ u t x
  memL1 : ∀ t, 0 ≤ t → MemLp (u t) 1
  contL1 : ∀ t, 0 ≤ t →
    Tendsto (fun s => eLpNorm (u s - u t) 1 volume) (𝓝[Ici 0] t) (𝓝 0)
  initial : u 0 =ᵐ[volume] (Metric.ball (0 : E N) (1 / η)).indicator u₀
  bounded : ∀ T : ℝ, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ᵐ x, u t x ≤ M
  energy : ∃ G : ℝ → E N → E N,
    (∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), IsWeakGradient (fun x => u t x ^ m) (G t)) ∧
    ∀ T : ℝ, MemLp (Function.uncurry G) 2 ((volume.restrict (Icc (0 : ℝ) T)).prod volume)
  weak : ∀ φ : ℝ × E N → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    ∫ t in Ici (0 : ℝ), ∫ x,
      ((Metric.ball (0 : E N) (1 / η)).indicator u₀ x - u t x) * deriv (fun s => φ (s, x)) t
        - u t x ^ m * Laplacian.laplacian (fun y => φ (t, y)) x
        - reac σ p η x (u t x) * φ (t, x) = 0

/-- `u(t)` is the limit `sup_η u_η(t)` of the regularised solutions, as a supremum of classes
modulo null sets (Assumption 2.1 (C)). -/
def IsMonotoneLimit {N : ℕ} (U : ℝ → ℝ → E N → ℝ) (u : ℝ → E N → ℝ) : Prop :=
  ∀ t, 0 ≤ t → (∀ η ∈ Ioo (0 : ℝ) 1, U η t ≤ᵐ[volume] u t) ∧
    ∀ w : E N → ℝ, (∀ η ∈ Ioo (0 : ℝ) 1, U η t ≤ᵐ[volume] w) → u t ≤ᵐ[volume] w

/-- `T_max = ∞`: the regularised solutions are bounded on `(0,T)` uniformly in `η`,
for every `T`. -/
def IsGlobal {N : ℕ} (U : ℝ → ℝ → E N → ℝ) : Prop :=
  ∀ T : ℝ, ∃ M : ℝ, ∀ η ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ᵐ x, U η t x ≤ M

/-- Conjecture 5.2 of arXiv:2611.06318 (attraction to the singular steady state). Let `N ≥ 3`,
`m > 1`, `σ ∈ (-2,0)`, let `p` satisfy (5.1), and let `u₀ ∈ A_r`, `r > r_c`, satisfy `u₀ ≤ S` and
`|x|^{α_c} u₀(x) → A` as `|x| → ∞`. Then the solution of `u_t = Δu^m + |x|^σ u^p` with datum `u₀`
(the monotone limit of the regularised problems) is global, and `|x|^{α_c} u(t,x) → A` as
`t → ∞`, locally uniformly in `ℝ^N \ {0}`. -/
def Statement : Prop :=
  ∀ (N : ℕ) (m σ p r : ℝ) (u₀ : E N → ℝ), 3 ≤ N → 1 < m → -2 < σ → σ < 0 →
    JosephLundgren N m σ p → max (N * (p - m) / (σ + 2) - 1) 0 < r → ClassA N r u₀ →
    (∀ᵐ x, u₀ x ≤ amp N m σ p * ‖x‖ ^ (-alphaC m σ p)) →
    Tendsto (fun x => ‖x‖ ^ alphaC m σ p * u₀ x) (cocompact (E N) ⊓ ae volume)
      (𝓝 (amp N m σ p)) →
    ∃ (U : ℝ → ℝ → E N → ℝ) (u : ℝ → E N → ℝ),
      (∀ η ∈ Ioo (0 : ℝ) 1, IsRegularised m σ p η u₀ (U η)) ∧ IsMonotoneLimit U u ∧
      IsGlobal U ∧
      ∀ K : Set (E N), IsCompact K → (0 : E N) ∉ K → ∀ ε > 0, ∃ T : ℝ, ∀ t ≥ T,
        ∀ᵐ x, x ∈ K → |‖x‖ ^ alphaC m σ p * u t x - amp N m σ p| < ε

/-! ### The counterexample: `N = 8, m = 2, σ = -1, p = 6`, so `α_c = 1/4`, `A^4 = 11/4`,
and `u₀(x) = A (1+|x|)^{-1/4}`, a bounded stationary supersolution lying strictly below `S`. -/

/-- The amplitude `(11/4)^{1/4}`. -/
noncomputable def A₀ : ℝ := (11 / 4 : ℝ) ^ (1 / 4 : ℝ)

/-- The datum and barrier `A (1+|x|)^{-1/4}`. -/
noncomputable def v (x : E 8) : ℝ := A₀ * (1 + ‖x‖) ^ (-(1 / 4) : ℝ)

lemma A₀_pos : 0 < A₀ := by unfold A₀; positivity

lemma alphaC_eq : alphaC 2 (-1) 6 = 1 / 4 := by norm_num [alphaC]

lemma amp_eq : amp 8 2 (-1) 6 = A₀ := by
  unfold amp A₀; rw [alphaC_eq]; norm_num

lemma jl : JosephLundgren 8 2 (-1) 6 := by
  unfold JosephLundgren; rw [alphaC_eq]; norm_num

/-- Radial form of the supersolution identity, `V = v²`, `V^3 = v^6`, `K = A²`, `K² = 11/4`:
`V'' + (7/r) V' + r^{-1} V^3 = -(3/4) K r^{-1} (1+r)^{-5/2} < 0`. -/
lemma barrier_radial (K r : ℝ) (hK : K ^ 2 = 11 / 4) (hr : 0 < r) :
    ∃ V' : ℝ → ℝ, (∀ s, 0 < s →
      HasDerivAt (fun s => K * (1 + s) ^ (-(1 / 2) : ℝ)) (V' s) s) ∧
    ∃ V'' : ℝ, HasDerivAt V' V'' r ∧
      V'' + 7 / r * V' r + r⁻¹ * (K * (1 + r) ^ (-(1 / 2) : ℝ)) ^ 3
        = -(3 / 4) * K * r⁻¹ * (1 + r) ^ (-(5 / 2) : ℝ) := by
  have key : ∀ (c e s : ℝ), 0 < s →
      HasDerivAt (fun s : ℝ => c * (1 + s) ^ e) (c * (e * (1 + s) ^ (e - 1))) s := by
    intro c e s hs
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 s := by
      simpa using (hasDerivAt_id s).const_add 1
    have h2 := (h1.rpow_const (p := e) (Or.inl (by positivity))).const_mul c
    convert h2 using 1; ring
  refine ⟨fun s => (K * (-(1 / 2))) * (1 + s) ^ (-(3 / 2) : ℝ), ?_, _, key _ _ r hr, ?_⟩
  · intro s hs
    convert key K (-(1 / 2)) s hs using 1
    norm_num; ring
  · have hp : (0 : ℝ) < 1 + r := by positivity
    have e1 : (1 + r) ^ (-(3 / 2) : ℝ) = (1 + r) * (1 + r) ^ (-(5 / 2) : ℝ) := by
      rw [← Real.rpow_one_add' hp.le (by norm_num)]; norm_num
    have e2 : ((1 + r) ^ (-(1 / 2) : ℝ)) ^ 3 = (1 + r) * (1 + r) ^ (-(5 / 2) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le,
        ← Real.rpow_one_add' hp.le (by norm_num)]; norm_num
    have e3 : (-(3 / 2) : ℝ) - 1 = -(5 / 2) := by norm_num
    have hK3 : K ^ 3 = 11 / 4 * K := by rw [pow_succ, hK]
    rw [mul_pow, e2, hK3, e3]
    beta_reduce
    rw [e1]
    field_simp
    ring

lemma v_nonneg (x : E 8) : 0 ≤ v x := by
  unfold v; have := A₀_pos; positivity

lemma v_le (x : E 8) : v x ≤ A₀ := by
  unfold v
  have : (1 + ‖x‖) ^ (-(1 / 4) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by norm_num)
  nlinarith [A₀_pos]

lemma v_cont : Continuous v := by
  unfold v
  refine continuous_const.mul ((continuous_const.add continuous_norm).rpow_const ?_)
  intro x; left; change 1 + ‖x‖ ≠ 0; exact ne_of_gt (by have := norm_nonneg x; linarith)

lemma v_le_S (x : E 8) (hx : x ≠ 0) : v x ≤ A₀ * ‖x‖ ^ (-(1 / 4) : ℝ) := by
  unfold v
  have h : 0 < ‖x‖ := norm_pos_iff.2 hx
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos h (by linarith) (by norm_num)) A₀_pos.le

lemma v_memLp : MemLp v (ENNReal.ofReal (32 + 1)) := by
  have hne : ENNReal.ofReal (32 + 1) ≠ 0 := by simp; norm_num
  rw [← integrable_norm_rpow_iff v_cont.aestronglyMeasurable hne ENNReal.ofReal_ne_top]
  have h := (integrable_one_add_norm (E := E 8) (μ := volume) (r := 33 / 4)
    (by simp; norm_num)).const_mul (A₀ ^ (33 : ℝ))
  refine h.congr (Eventually.of_forall fun x => ?_)
  have hp : (0 : ℝ) ≤ 1 + ‖x‖ := by positivity
  beta_reduce
  rw [ENNReal.toReal_ofReal (by norm_num), Real.norm_of_nonneg (v_nonneg x)]
  unfold v
  rw [show (32 + 1 : ℝ) = 33 by norm_num,
    Real.mul_rpow A₀_pos.le (Real.rpow_nonneg hp _), ← Real.rpow_mul hp]
  norm_num

lemma v_class : ClassA 8 32 v :=
  ⟨Eventually.of_forall v_nonneg, v_memLp,
    memLp_top_of_bound v_cont.aestronglyMeasurable A₀ (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (v_nonneg x)]; exact v_le x)⟩

lemma v_tail : Tendsto (fun x : E 8 => ‖x‖ ^ (1 / 4 : ℝ) * v x) (cocompact (E 8)) (𝓝 A₀) := by
  have h1 : Tendsto (fun s : ℝ => 1 - (1 + s)⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_id))
  have h2 := (h1.rpow_const (p := (1 / 4 : ℝ)) (Or.inr (by norm_num))).const_mul A₀
  have h3 := h2.comp (tendsto_norm_cocompact_atTop (E := E 8))
  simp only [sub_zero, Real.one_rpow, mul_one] at h3
  refine h3.congr fun x => ?_
  have hn := norm_nonneg x
  have hp : (0 : ℝ) < 1 + ‖x‖ := by positivity
  have : 1 - (1 + ‖x‖)⁻¹ = ‖x‖ / (1 + ‖x‖) := by field_simp; ring
  simp only [Function.comp, v, this]
  rw [Real.div_rpow hn hp.le, Real.rpow_neg hp.le]
  ring

/-- TO DO (the only gap). Lemma 2.4 of the paper for this barrier: a weak solution of `(R_η)`
whose datum is the truncation of `v` stays below `v`. Proof on paper: `v²` is a weak
supersolution (by `barrier_radial`, and the flux `r^7 V'` vanishes at the origin); then
Kato's inequality with the Alt-Luckhaus/Otto chain rule, the Lipschitz bound of `reac`,
and Gronwall. -/
lemma comparison (η : ℝ) (hη : η ∈ Ioo (0 : ℝ) 1) (u : ℝ → E 8 → ℝ)
    (hu : IsRegularised 2 (-1) 6 η v u) (t : ℝ) (ht : 0 ≤ t) : u t ≤ᵐ[volume] v := by
  sorry

theorem solution : ¬ Statement := by
  intro H
  obtain ⟨U, u, hU, hlim, -, hconv⟩ := H 8 2 (-1) 6 32 v (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) jl (by norm_num) v_class
    (by
      have h0 : ∀ᵐ x : E 8, x ≠ 0 := by simp [ae_iff]
      filter_upwards [h0] with x hx
      rw [amp_eq, alphaC_eq]; exact v_le_S x hx)
    (by rw [amp_eq, alphaC_eq]; exact v_tail.mono_left inf_le_left)
  rw [amp_eq, alphaC_eq] at hconv
  -- compare on the closed unit ball centred at a point of norm 2, where `1 ≤ |x| ≤ 3`
  set e : E 8 := EuclideanSpace.single 0 2 with he
  have hen : ‖e‖ = 2 := by simp [he]
  set K := Metric.closedBall e 1
  have hK0 : (0 : E 8) ∉ K := by simp [K, Metric.mem_closedBall, dist_eq_norm, hen]
  set ρ : ℝ := (3 / 4 : ℝ) ^ (1 / 4 : ℝ)
  have hρ : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨T, hT⟩ := hconv K (isCompact_closedBall _ _) hK0 (A₀ * (1 - ρ))
    (mul_pos A₀_pos (by linarith))
  have h1 := hT (max T 0) (le_max_left _ _)
  have h2 : u (max T 0) ≤ᵐ[volume] v :=
    (hlim _ (le_max_right _ _)).2 v fun η hη => comparison η hη _ (hU η hη) _ (le_max_right _ _)
  have hbad : ∀ᵐ x : E 8, x ∉ K := by
    filter_upwards [h1, h2] with x hx1 hx2 hxK
    have h3 := (abs_lt.1 (hx1 hxK)).1
    have hn : ‖x‖ ≤ 3 := by
      have h5 : dist x e ≤ 1 := hxK
      rw [dist_eq_norm] at h5
      have := norm_sub_norm_le x e
      linarith
    have hx0 := norm_nonneg x
    have hp : (0 : ℝ) < 1 + ‖x‖ := by positivity
    have h4 : ‖x‖ ^ (1 / 4 : ℝ) * v x ≤ A₀ * ρ := by
      have : ‖x‖ ^ (1 / 4 : ℝ) * v x = A₀ * (‖x‖ / (1 + ‖x‖)) ^ (1 / 4 : ℝ) := by
        unfold v; rw [Real.div_rpow hx0 hp.le, Real.rpow_neg hp.le]; ring
      rw [this]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)) A₀_pos.le
      rw [div_le_div_iff₀ hp (by norm_num)]; linarith
    have h6 := mul_le_mul_of_nonneg_left hx2 (Real.rpow_nonneg hx0 (1 / 4 : ℝ))
    nlinarith
  have hz : volume K = 0 := by
    simpa [ae_iff] using hbad
  exact (Metric.measure_closedBall_pos volume e one_pos).ne' hz

end Swarm
