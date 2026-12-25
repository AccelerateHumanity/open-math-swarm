import Mathlib

namespace Swarm

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal ContDiff

/-- Hypotheses on the profile `f`: smooth, 1-periodic, centred on a period, and
(Assumption 1.1) the distribution function of `f(v)`, `v` uniform on `[0,1)`, is Hoelder continuous. -/
structure Admissible (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  periodic : Function.Periodic f 1
  centred : ∫ u in (0:ℝ)..1, f u = 0
  holder : ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ a b : ℝ, a ≤ b →
    (volume {u : ℝ | u ∈ Set.Ico (0:ℝ) 1 ∧ a < f u ∧ f u ≤ b}).toReal ≤ C * (b - a) ^ α

/-- `lam f th = log E exp(th f(v))`, `v` uniform on `[0,1)`. -/
noncomputable def lam (f : ℝ → ℝ) (th : ℝ) : ℝ :=
  Real.log (∫ u in (0:ℝ)..1, Real.exp (th * f u))

/-- `g = gamma(b)`: for independent Brownian motions (`B` on the space of `μ`, `W` on the space of
`ν`), almost surely in `W`,
`log P(B_s + 1 ≥ b W_s for all s ≤ t | W) / log t → -g`. -/
def IsGamma (b g : ℝ) : Prop :=
  ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂)
    (μ : Measure Ω₁) (ν : Measure Ω₂) (B : ℝ≥0 → Ω₁ → ℝ) (W : ℝ≥0 → Ω₂ → ℝ),
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ IsBrownianReal B μ ∧ IsBrownianReal W ν ∧
    ∀ᵐ w ∂ν, Tendsto (fun t : ℝ≥0 =>
      Real.log (μ {x | ∀ s ≤ t, b * W s w ≤ B s x + 1}).toReal / Real.log t) atTop (𝓝 (-g))

/-- Arrival times: `arrival E j` is the `(j+1)`-st arrival time, `E i` being the gaps. -/
def arrival {Ω : Type} (E : ℕ → Ω → ℝ) (j : ℕ) (x : Ω) : ℝ := ∑ i ∈ Finset.range (j + 1), E i x

/-- `Y_N(t)`: the sum of `f(e^{tau_j} t + v_j)` over the arrivals with `e^{tau_j} ≤ N`. -/
noncomputable def Y {Ω : Type} (f : ℝ → ℝ) (E v : ℕ → Ω → ℝ) (N t : ℝ) (x : Ω) : ℝ :=
  ∑ᶠ j ∈ {j : ℕ | Real.exp (arrival E j x) ≤ N}, f (Real.exp (arrival E j x) * t + v j x)

/-- `Z_N`: the number of arrivals with `e^{tau_j} ≤ N`. -/
noncomputable def Z {Ω : Type} (E : ℕ → Ω → ℝ) (N : ℝ) (x : Ω) : ℕ :=
  Set.ncard {j : ℕ | Real.exp (arrival E j x) ≤ N}

/-- Cook and Gu, arXiv:2611.17236, Conjecture 1.5 (the `log` in front of `Y_N` in (1.19) is a
misprint): with `th` the solution of `th lam'(th) - lam(th) = 1`,
`max_{|t| ≤ 1} Y_N(t) = c_1 Z_N + c_2 log N - (c_3 + o_P(1)) log log N`, where
`c_1 = lam(th)/th`, `c_2 = 1/th`, `c_3 = (1/2 + 2 gamma(1/(th sqrt(lam''(th)))))/th`. -/
def Statement : Prop :=
  ∀ (f : ℝ → ℝ), Admissible f →
  ∀ (th g : ℝ), 0 < th → th * deriv (lam f) th - lam f th = 1 →
    IsGamma (1 / (th * Real.sqrt (deriv (deriv (lam f)) th))) g →
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (E v : ℕ → Ω → ℝ),
    (∀ i, HasLaw (E i) (expMeasure 1) P) →
    (∀ i, HasLaw (v i) (volume.restrict (Set.Ico (0:ℝ) 1)) P) →
    iIndepFun (fun k : ℕ ⊕ ℕ => Sum.elim E v k) P →
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun N : ℝ => P {x | ε * Real.log (Real.log N) <
      |(⨆ t : Set.Icc (-1:ℝ) 1, Y f E v N t x) -
        (lam f th / th * (Z E N x : ℝ) + 1 / th * Real.log N
          - (1 / 2 + 2 * g) / th * Real.log (Real.log N))|}) atTop (𝓝 0)

/-! ### Deterministic steps of the written argument

The lemmas below are proved. They do not prove `Statement`. -/

/-- Section 2: with `t' = θ t`, `W = t - j`, `κ = θ - 1`, the conditioned environment is
`W + κ j + κ W`. -/
lemma scaled_env (θ t j : ℝ) : θ * t - j = (t - j) + (θ - 1) * j + (θ - 1) * (t - j) := by ring

/-- Lemma 1, curved part: `|κ| ≤ K/√n`, `|w| ≤ K s^(2/3)`, `s ≤ n` give `|κ w| ≤ K² s^(1/6)`. -/
lemma curve_bound {K n s κ w : ℝ} (hK : 0 ≤ K) (hs : 0 < s) (hsn : s ≤ n)
    (hκ : |κ| ≤ K / Real.sqrt n) (hw : |w| ≤ K * s ^ (2 / 3 : ℝ)) :
    |κ * w| ≤ K ^ 2 * s ^ (1 / 6 : ℝ) := by
  have hn : 0 < n := hs.trans_le hsn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
  have h1 : s ^ (2 / 3 : ℝ) = s ^ (1 / 6 : ℝ) * Real.sqrt s := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs]; norm_num
  have h2 : Real.sqrt s ≤ Real.sqrt n := Real.sqrt_le_sqrt hsn
  have h3 : 0 ≤ s ^ (1 / 6 : ℝ) := by positivity
  calc |κ * w| = |κ| * |w| := abs_mul _ _
    _ ≤ (K / Real.sqrt n) * (K * s ^ (2 / 3 : ℝ)) := by gcongr
    _ = K ^ 2 * s ^ (1 / 6 : ℝ) * (Real.sqrt s / Real.sqrt n) := by rw [h1]; ring
    _ ≤ K ^ 2 * s ^ (1 / 6 : ℝ) * 1 := by
        gcongr
        exact (div_le_one hsq).2 h2
    _ = _ := mul_one _

/-- Increments of `x ^ (1/6)`. -/
lemma rpow_sixth_incr {m s : ℝ} (hm : 0 ≤ m) (hs : 0 ≤ s) :
    |(m + s) ^ (1 / 6 : ℝ) - m ^ (1 / 6 : ℝ)| ≤ s ^ (1 / 6 : ℝ) := by
  have h1 := Real.rpow_add_le_add_rpow hm hs (p := 1 / 6) (by norm_num) (by norm_num)
  have h2 : m ^ (1 / 6 : ℝ) ≤ (m + s) ^ (1 / 6 : ℝ) :=
    Real.rpow_le_rpow hm (by linarith) (by norm_num)
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- Lemma 1: from an anchor, the curve `h - κ j - κ W - e` minus its linear part is
`≤ (K² + 3) s^(1/6)`, where `|Δh| ≤ s^(1/6)` is the increment of the concave correction. -/
lemma admissible_curve {K n s κ dW dμ e₁ e₂ : ℝ} (hK : 0 ≤ K) (hs : 1 ≤ s) (hsn : s ≤ n)
    (hκ : |κ| ≤ K / Real.sqrt n) (hW : |dW| ≤ K * s ^ (2 / 3 : ℝ))
    (hμ : |dμ| ≤ s ^ (1 / 6 : ℝ)) (h₁ : |e₁| ≤ 1) (h₂ : |e₂| ≤ 1) :
    |dμ - κ * dW - (e₁ - e₂)| ≤ (K ^ 2 + 3) * s ^ (1 / 6 : ℝ) := by
  have h := curve_bound hK (by linarith) hsn hκ hW
  have h1 : 1 ≤ s ^ (1 / 6 : ℝ) := Real.one_le_rpow hs (by norm_num)
  rw [abs_le] at *
  constructor <;> nlinarith [h.1, h.2, hμ.1, hμ.2, h₁.1, h₁.2, h₂.1, h₂.2]

/-- Lemma 1: `s^(1/6)` is at most a constant times the gauge `(1+s)^(1/6) - 1` for `s ≥ 1`. -/
lemma gauge {s : ℝ} (hs : 1 ≤ s) :
    ((2 : ℝ) ^ (1 / 6 : ℝ) - 1) * s ^ (1 / 6 : ℝ) ≤ (1 + s) ^ (1 / 6 : ℝ) - 1 := by
  have hs0 : 0 < s := by linarith
  -- `x ↦ x^(1/6)` on `[1/s, 1 + 1/s]` has a larger increment than on `[1, 2]`
  have hconc : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ => x ^ (1 / 6 : ℝ)) :=
    Real.concaveOn_rpow (by norm_num) (by norm_num)
  set u : ℝ := 1 / s with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := by rw [hu, div_le_one hs0]; exact hs
  have hd : (0 : ℝ) < 2 - u := by linarith
  -- both `1` and `1 + u` are convex combinations of `u` and `2`, with complementary weights
  have mu : u ∈ Set.Ici (0 : ℝ) := hu0.le
  have mt : (2 : ℝ) ∈ Set.Ici (0 : ℝ) := by simp
  have a0 : 0 ≤ 1 / (2 - u) := by positivity
  have b0 : 0 ≤ (1 - u) / (2 - u) := div_nonneg (by linarith) hd.le
  have w : 1 / (2 - u) + (1 - u) / (2 - u) = 1 := by field_simp; ring
  have e1 := hconc.2 mu mt a0 b0 w
  have e2 := hconc.2 mu mt b0 a0 (by rw [add_comm]; exact w)
  have p1 : (1 / (2 - u)) • u + ((1 - u) / (2 - u)) • (2 : ℝ) = 1 := by
    simp only [smul_eq_mul]; field_simp; ring
  have p2 : ((1 - u) / (2 - u)) • u + (1 / (2 - u)) • (2 : ℝ) = 1 + u := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [p1] at e1
  rw [p2] at e2
  simp only [smul_eq_mul, Real.one_rpow] at e1 e2
  have key : (2 : ℝ) ^ (1 / 6 : ℝ) + u ^ (1 / 6 : ℝ) ≤ (1 + u) ^ (1 / 6 : ℝ) + 1 := by
    calc (2 : ℝ) ^ (1 / 6 : ℝ) + u ^ (1 / 6 : ℝ)
        = (1 / (2 - u) + (1 - u) / (2 - u)) * (u ^ (1 / 6 : ℝ) + 2 ^ (1 / 6 : ℝ)) := by
          rw [w]; ring
      _ ≤ _ := by linarith
  have m1 : u ^ (1 / 6 : ℝ) * s ^ (1 / 6 : ℝ) = 1 := by
    rw [← Real.mul_rpow hu0.le hs0.le, hu, one_div_mul_cancel hs0.ne', Real.one_rpow]
  have m2 : (1 + u) ^ (1 / 6 : ℝ) * s ^ (1 / 6 : ℝ) = (1 + s) ^ (1 / 6 : ℝ) := by
    rw [← Real.mul_rpow (by linarith) hs0.le]
    congr 1; rw [hu]; field_simp; ring
  have hp : 0 ≤ s ^ (1 / 6 : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right key hp]

/-- Section 5, choice of the window (5.2): among `m` consecutive ratios with product at most
`exp c`, one is at most `exp (c/m)`. -/
lemma window (a : ℕ → ℝ) (m : ℕ) (hm : 0 < m) (c : ℝ)
    (h : a m ≤ Real.exp c * a 0) : ∃ k < m, a (k + 1) ≤ Real.exp (c / m) * a k := by
  by_contra hcon
  push Not at hcon
  have key : ∀ k ≤ m, 0 < k → Real.exp (c / m * k) * a 0 < a k := by
    intro k
    induction k with
    | zero => intro _ h; omega
    | succ k ih =>
      intro hk _
      have h2 := hcon k (by omega)
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simpa using h2
      · have h3 := ih (by omega) hpos
        have h4 : Real.exp (c / m * ((k + 1 : ℕ) : ℝ)) * a 0
            = Real.exp (c / m) * (Real.exp (c / m * k) * a 0) := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
        rw [h4]
        exact (mul_lt_mul_of_pos_left h3 (Real.exp_pos _)).trans h2
  have h5 := key m le_rfl hm
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [div_mul_cancel₀ c hm'] at h5
  linarith

/-- Section 5, change of measure after time `ℓ`: `Z_j = θV_j - (λ j + τ_j) + μ_j - j D / n`. -/
lemma increment_identity (θV₁ θV₀ lam₀ τ₁ τ₀ μ₀ D n l : ℝ) (hn : n ≠ 0) :
    (θV₁ - θV₀) - lam₀ * (n - l) =
      ((θV₁ - (lam₀ * n + τ₁) + (0 - n * D / n)) - (θV₀ - (lam₀ * l + τ₀) + (μ₀ - l * D / n)))
        + (τ₁ - τ₀) + (1 - l / n) * D + μ₀ := by
  field_simp
  ring

/-- Section 5, exponents in (5.4): number of pairs, `F(3)` and the factor after time `ℓ`
multiply to `exp (τ_{n₀} + (c₁+c₂+c₃) + q - R)`. -/
lemma pair_exponent (τn τl τ0 c₁ c₂ c₃ q R : ℝ) :
    Real.exp (2 * τn - τl + c₁) * Real.exp (-(τn - τ0) + c₂) * Real.exp (q + c₃ - (τn - τl) - R)
      = Real.exp (τ0 + (c₁ + c₂ + c₃)) * Real.exp (-R) * Real.exp q := by
  simp only [← Real.exp_add]
  congr 1; ring

/-- Section 5, last step: a second moment close to the squared mean forces positivity. -/
lemma second_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : MemLp X 2 P) (hpos : 0 < ∫ x, X x ∂P) (δ : ℝ)
    (h : ∫ x, X x ^ 2 ∂P ≤ (1 + δ) * (∫ x, X x ∂P) ^ 2) :
    P {x | X x ≤ 0} ≤ ENNReal.ofReal δ := by
  have hc := meas_ge_le_variance_div_sq hX hpos
  have hv : variance X P ≤ δ * (∫ x, X x ∂P) ^ 2 := by
    rw [variance_eq_sub hX]
    simp only [Pi.pow_apply]
    linarith
  refine (measure_mono ?_).trans (hc.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  · rw [div_le_iff₀ (by positivity)]; exact hv

/-- NOT PROVED. The proof in `writeup.md` rests on quenched barrier estimates, the KMT coupling
and a path decoupling, none of which is in Mathlib. -/
theorem solution : Statement := by
  sorry

end Swarm
