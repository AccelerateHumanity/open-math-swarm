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

/-- The datum `φ_{α_c}(x) = min{1, |x|^{-α_c}}`. -/
noncomputable def phi (N : ℕ) (m σ p : ℝ) (x : E N) : ℝ := min 1 (‖x‖ ^ (-alphaC m σ p))

/-- `T_max(u₀) = ∞`, `T_max` being defined as in Assumption 2.1 through the solutions `u_η`
of the regularised problems. -/
def GlobalDatum {N : ℕ} (m σ p : ℝ) (u₀ : E N → ℝ) : Prop :=
  ∃ U : ℝ → ℝ → E N → ℝ, (∀ η ∈ Ioo (0 : ℝ) 1, IsRegularised m σ p η u₀ (U η)) ∧ IsGlobal U

/-- The threshold `L_*(α_c) = sup {L > 0 : T_max(L φ_{α_c}) = ∞}`. -/
noncomputable def Lstar (N : ℕ) (m σ p : ℝ) : ℝ :=
  sSup {L : ℝ | 0 < L ∧ GlobalDatum (N := N) m σ p fun x => L * phi N m σ p x}

/-- Conjecture 5.1 of arXiv:2611.06318. Let `N ≥ 3`, `m > 1`, `σ ∈ (-2,0)`. If `p` satisfies
(5.1), then `L_*(α_c) = A`, and the solution with datum `L φ_{α_c}` blows up in finite time for
every `L > A`. If `p > p_c = m(σ+N)/(N-2)` does not satisfy (5.1), then `L_*(α_c) > A`. -/
def Statement : Prop :=
  ∀ (N : ℕ) (m σ p : ℝ), 3 ≤ N → 1 < m → -2 < σ → σ < 0 →
    (JosephLundgren N m σ p → Lstar N m σ p = amp N m σ p ∧
      ∀ L, amp N m σ p < L → ¬ GlobalDatum (N := N) m σ p fun x => L * phi N m σ p x) ∧
    (m * (σ + N) / (N - 2) < p → ¬ JosephLundgren N m σ p → amp N m σ p < Lstar N m σ p)

/-- The inequality behind the explicit subsolution `A (1+|x|^s)^{-α_c/s}`, `s = d/2`,
`d = N-2-2a`, `M = N-2-a`, `θ = σ+2`, `R = 1+t`, `t = |x|^s`. The Joseph-Lundgren condition
enters only through `hJL`. -/
lemma key_inequality (a M d θ t : ℝ) (ha : 0 < a) (hd : d = M - a) (hd0 : 0 < d) (hθ : 0 < θ)
    (hJL : 4 * θ * M ≤ d ^ 2) (ht : 0 < t) :
    t ^ (1 - θ / (d / 2)) * (M * (1 + t) + (a + d / 2)) ≤
      M * (1 + t) ^ (2 - θ / (d / 2)) := by
  have hM : 0 < M := by linarith
  have hR : 0 < 1 + t := by linarith
  set γ := 1 - θ / (d / 2) with hγ
  have h1 : a + d / 2 ≤ γ * M := by
    have h2 : θ / (d / 2) * M ≤ d / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    have : γ * M = M - θ / (d / 2) * M := by rw [hγ]; ring
    rw [this]; linarith
  have hγ0 : 0 ≤ γ := by
    by_contra h
    push Not at h
    nlinarith
  have hγ1 : γ ≤ 1 := by
    have : 0 < θ / (d / 2) := by positivity
    linarith
  -- Bernoulli: `(t/(1+t))^γ ≤ 1 - γ/(1+t)`
  have hB : (t / (1 + t)) ^ γ ≤ 1 - γ / (1 + t) := by
    have h3 : t / (1 + t) = 1 + (-(1 / (1 + t))) := by field_simp; ring
    rw [h3]
    have h4 : (1 : ℝ) / (1 + t) ≤ 1 := by rw [div_le_one hR]; linarith
    refine (rpow_one_add_le_one_add_mul_self (by linarith) hγ0 hγ1).trans (le_of_eq ?_)
    ring
  have hG : 0 < (1 + t) ^ γ := Real.rpow_pos_of_pos hR _
  have hT : t ^ γ ≤ (1 + t) ^ γ * (1 - γ / (1 + t)) := by
    rw [Real.div_rpow ht.le hR.le, div_le_iff₀ hG] at hB; linarith
  have e : (1 + t) ^ (2 - θ / (d / 2)) = (1 + t) ^ γ * (1 + t) := by
    rw [show 2 - θ / (d / 2) = γ + 1 by rw [hγ]; ring, Real.rpow_add hR, Real.rpow_one]
  rw [e]
  have hpos : 0 ≤ M * (1 + t) + (a + d / 2) := by positivity
  refine (mul_le_mul_of_nonneg_right hT hpos).trans ?_
  have h5 : (1 - γ / (1 + t)) * (M * (1 + t) + (a + d / 2)) ≤ M * (1 + t) := by
    have h6 : (1 - γ / (1 + t)) * (M * (1 + t) + (a + d / 2))
        ≤ (1 - γ / (1 + t)) * (M * (1 + t) + γ * M) := by
      refine mul_le_mul_of_nonneg_left (by linarith) ?_
      exact (Real.rpow_nonneg (by positivity) _).trans hB
    have h7 : (1 - γ / (1 + t)) * (M * (1 + t) + γ * M) = M * (1 + t) - γ ^ 2 * M / (1 + t) := by
      field_simp; ring
    have h8 : 0 ≤ γ ^ 2 * M / (1 + t) := by positivity
    linarith
  calc (1 + t) ^ γ * (1 - γ / (1 + t)) * (M * (1 + t) + (a + d / 2))
      = (1 + t) ^ γ * ((1 - γ / (1 + t)) * (M * (1 + t) + (a + d / 2))) := by ring
    _ ≤ (1 + t) ^ γ * (M * (1 + t)) := mul_le_mul_of_nonneg_left h5 hG.le
    _ = M * ((1 + t) ^ γ * (1 + t)) := by ring

/-- TO DO: writeup, Part I (explicit subsolution, comparison from below in weighted `L¹`, time
averages and Jensen, distributional Emden inequality). -/
lemma blow_up (N : ℕ) (m σ p L : ℝ) (hN : 3 ≤ N) (hm : 1 < m) (hσ : -2 < σ) (hσ' : σ < 0)
    (h : JosephLundgren N m σ p) (hL : amp N m σ p < L) :
    ¬ GlobalDatum (N := N) m σ p fun x => L * phi N m σ p x := by
  sorry

/-- TO DO: Theorem 1.9 of the paper (global solutions for `L < A`). -/
lemma global_below (N : ℕ) (m σ p L : ℝ) (hN : 3 ≤ N) (hm : 1 < m) (hσ : -2 < σ) (hσ' : σ < 0)
    (h : JosephLundgren N m σ p) (hL0 : 0 < L) (hL : L < amp N m σ p) :
    GlobalDatum (N := N) m σ p fun x => L * phi N m σ p x := by
  sorry

/-- TO DO: writeup, Part II (forward self-similar supersolution with tail constant above `A`),
with the bound `L_* < ∞` from Theorem 1.7. -/
lemma above_threshold (N : ℕ) (m σ p : ℝ) (hN : 3 ≤ N) (hm : 1 < m) (hσ : -2 < σ) (hσ' : σ < 0)
    (hp : m * (σ + N) / (N - 2) < p) (h : ¬ JosephLundgren N m σ p) :
    amp N m σ p < Lstar N m σ p := by
  sorry

lemma amp_pos (N : ℕ) (m σ p : ℝ) (hN : 3 ≤ N) (hm : 1 < m) (hσ : -2 < σ)
    (h : JosephLundgren N m σ p) : 0 < amp N m σ p := by
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 := h.1
  rw [div_lt_iff₀ (by linarith)] at h1
  have hpm : 0 < p - m := by nlinarith
  have ha : 0 < alphaC m σ p * m := by unfold alphaC; have : 0 < σ + 2 := by linarith
                                       positivity
  have h2 : alphaC m σ p * m < N - 2 := by
    unfold alphaC
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpm]; nlinarith
  unfold amp
  exact Real.rpow_pos_of_pos (mul_pos ha (by linarith)) _

theorem solution : Statement := by
  intro N m σ p hN hm hσ hσ'
  refine ⟨fun h => ⟨?_, fun L hL => blow_up N m σ p L hN hm hσ hσ' h hL⟩,
    fun hp h => above_threshold N m σ p hN hm hσ hσ' hp h⟩
  have hA := amp_pos N m σ p hN hm hσ h
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨amp N m σ p / 2, by positivity,
      global_below N m σ p _ hN hm hσ hσ' h (by positivity) (by linarith)⟩ ?_ ?_
  · rintro L ⟨-, hL⟩
    by_contra hc
    exact blow_up N m σ p L hN hm hσ hσ' h (not_le.1 hc) hL
  · intro w hw
    have h1 : max w 0 < amp N m σ p := max_lt hw hA
    have h2 := le_max_left w 0
    have h3 := le_max_right w 0
    exact ⟨(max w 0 + amp N m σ p) / 2, ⟨by linarith,
      global_below N m σ p _ hN hm hσ hσ' h (by linarith) (by linarith)⟩, by linarith⟩

end Swarm
