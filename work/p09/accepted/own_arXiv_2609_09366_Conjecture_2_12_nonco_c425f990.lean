import Mathlib

open Filter Topology Asymptotics Set

namespace Swarm

/-- A recurrence-admissible profile (arXiv:2609.09366, §2.2): a real-valued function on `(0,1]`,
finite at every point (automatic for `ℝ`-valued functions), with `g 1 ≠ 0`. The profile is
modelled as `g : ℝ → ℝ`; only its values on `(0,1]` enter the definitions below (the value at
`0` only appears multiplied by the coefficient `a₀ = 0`, or as a single point of a Riemann
integral). -/
def RecurrenceAdmissible (g : ℝ → ℝ) : Prop := g 1 ≠ 0

/-- The coefficients `a_n` of the defining equation (2.2) with forcing `r(n) = n^{-β}`:
`∑_{k=1}^n a_k g(k/n) = n^{-β}` for `n ≥ 1`, solved by the triangular recursion
`a_n = (n^{-β} - ∑_{k<n} a_k g(k/n)) / g(1)`. We put `a_0 = 0`, so the `k = 0` term of the
sum below vanishes. -/
noncomputable def coef (g : ℝ → ℝ) (β : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (((n + 1 : ℕ) : ℝ) ^ (-β) -
      ∑ k : Fin (n + 1), coef g β k * g ((k : ℝ) / ((n + 1 : ℕ) : ℝ))) / g 1
termination_by n => n
decreasing_by exact k.isLt

/-- The partial sums `A(n) = ∑_{k=1}^n a_k`. -/
noncomputable def partialSum (g : ℝ → ℝ) (β : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, coef g β k

/-- Definition 2.4: `β` is transparent for `g` when `A(n) = Ξ n^{-β} + o(n^{-β})` for some
constant `Ξ`. -/
def Transparent (g : ℝ → ℝ) (β : ℝ) : Prop :=
  ∃ Ξ : ℝ, (fun n : ℕ => partialSum g β n - Ξ * (n : ℝ) ^ (-β)) =o[atTop]
    (fun n : ℕ => (n : ℝ) ^ (-β))

/-- Definition 2.5: the transparency threshold `τ(g) = sup {a : every β < a is transparent}`,
taken in the extended reals (it is `⊥ = -∞` when no exponent is transparent, and `⊤ = +∞`
when every exponent is). -/
noncomputable def tau (g : ℝ → ℝ) : EReal :=
  sSup {a : EReal | ∀ β : ℝ, (β : EReal) < a → Transparent g β}

/-- Definition 2.5: `g` is a function of good variation when `τ(g)` is finite and
`A(n) = O(n^{-τ(g)+ε})` for every `β ≥ τ(g)` and every `ε > 0`. -/
def GoodVariation (g : ℝ → ℝ) : Prop :=
  ∃ t : ℝ, tau g = (t : EReal) ∧
    ∀ β : ℝ, t ≤ β → ∀ ε : ℝ, 0 < ε →
      (fun n : ℕ => partialSum g β n) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-t + ε))

/-- Riemann integrability of `f` on `[a, b]`, `a < b`, expressed with Mathlib's box integral
with the Riemann integration parameters on the one-dimensional box `(a, b]`
(tags range over the closed interval `[a, b]`). -/
def RiemannIntegrableOn (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ h : a < b, BoxIntegral.Integrable
    (⟨fun _ => a, fun _ => b, fun _ => h⟩ : BoxIntegral.Box (Fin 1))
    BoxIntegral.IntegrationParams.Riemann (fun x : Fin 1 → ℝ => f (x 0))
    BoxIntegral.BoxAdditiveMap.volume

/-- Karamata slow variation at infinity: `L(cu)/L(u) → 1` as `u → ∞`, for every `c > 0`. -/
def SlowlyVaryingAtTop (L : ℝ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → Tendsto (fun u => L (c * u) / L u) atTop (𝓝 1)

/-- Conjecture 2.12 of arXiv:2609.09366 (membership conjecture) with its hypothesis "nonconstant"
strengthened to "not almost everywhere constant on `(0,1]`": let `g : (0,1] → (0,∞)` be a
recurrence-admissible profile that is not almost everywhere equal to a constant and which is either
(i) bounded and Riemann integrable on `(0,1]`, or (ii) Riemann integrable on `[δ,1]` for every
`δ > 0` and slowly varying at the origin (`u ↦ g(1/u)` slowly varying at infinity). Then `g` is a
function of good variation. The conjecture as printed only asks that `g` be nonconstant, so it
implies this statement. -/
def Statement : Prop :=
  ∀ g : ℝ → ℝ, RecurrenceAdmissible g →
    (∀ x ∈ Ioc (0 : ℝ) 1, 0 < g x) →
    (¬ ∃ c : ℝ, ∀ᵐ x ∂(MeasureTheory.volume.restrict (Ioc (0 : ℝ) 1)), g x = c) →
    (((∃ C : ℝ, ∀ x ∈ Ioc (0 : ℝ) 1, |g x| ≤ C) ∧ RiemannIntegrableOn g 0 1) ∨
      ((∀ δ : ℝ, 0 < δ → δ < 1 → RiemannIntegrableOn g δ 1) ∧
        SlowlyVaryingAtTop (fun u => g (1 / u)))) →
    GoodVariation g

/-! ## The counterexample: `g(x) = 1 + x` on `(0,1)`, `g(1) = 1/4`. -/

/-- The counterexample profile. -/
noncomputable def hc : ℝ → ℝ := fun x => if x = 1 then 1 / 4 else 1 + x

lemma hc_one : hc 1 = 1 / 4 := by simp [hc]

/-- `∑_{k ≤ n} k a_k`. -/
noncomputable def S (β : ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * coef hc β k

lemma A_succ (β : ℝ) (n : ℕ) :
    partialSum hc β (n + 1) = partialSum hc β n + coef hc β (n + 1) := by
  unfold partialSum
  rw [Finset.sum_Icc_succ_top (by omega)]

lemma S_succ (β : ℝ) (n : ℕ) :
    S β (n + 1) = S β n + ((n + 1 : ℕ) : ℝ) * coef hc β (n + 1) := by
  unfold S
  rw [Finset.sum_Icc_succ_top (by omega)]

lemma sum_range_eq (f : ℕ → ℝ) (h0 : f 0 = 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), f k = ∑ k ∈ Finset.Icc 1 n, f k := by
  induction n with
  | zero => simp [h0]
  | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

/-- The defining equation at `m = n + 1`, multiplied by `m`. -/
lemma eq_mul (β : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * partialSum hc β n + S β n
      + ((n + 1 : ℕ) : ℝ) / 4 * coef hc β (n + 1) = ((n + 1 : ℕ) : ℝ) ^ (1 - β) := by
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hfin : ∀ k : Fin (n + 1), coef hc β k * hc ((k : ℝ) / ((n + 1 : ℕ) : ℝ))
      = coef hc β k + (k : ℝ) * coef hc β k / ((n + 1 : ℕ) : ℝ) := by
    intro k
    have hk : (k : ℝ) / ((n + 1 : ℕ) : ℝ) ≠ 1 := by
      rw [Ne, div_eq_one_iff_eq hpos.ne']
      exact_mod_cast k.isLt.ne
    rw [show hc ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) = 1 + (k : ℝ) / ((n + 1 : ℕ) : ℝ) from ite_eq_right hk]
    ring
  have hc0 : coef hc β 0 = 0 := by rw [coef]
  have hsum : ∑ k : Fin (n + 1), coef hc β k * hc ((k : ℝ) / ((n + 1 : ℕ) : ℝ))
      = partialSum hc β n + S β n / ((n + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl (fun k _ => hfin k),
      Fin.sum_univ_eq_sum_range (fun k => coef hc β k + (k : ℝ) * coef hc β k / ((n + 1 : ℕ) : ℝ)),
      sum_range_eq _ (by simp [hc0]), Finset.sum_add_distrib, ← Finset.sum_div]
    rfl
  have hco : coef hc β (n + 1) = (((n + 1 : ℕ) : ℝ) ^ (-β)
      - (partialSum hc β n + S β n / ((n + 1 : ℕ) : ℝ))) / (1 / 4) := by
    rw [← hsum, coef, hc_one]
  have hpow : ((n + 1 : ℕ) : ℝ) ^ (1 - β) = ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-β) := by
    rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_one]
  rw [hpow, hco]
  field_simp
  ring

/-- Difference of two consecutive equations. -/
lemma rec_step (β : ℝ) (n : ℕ) :
    ((n : ℝ) + 2) / 4 * coef hc β (n + 2) =
      ((n + 2 : ℕ) : ℝ) ^ (1 - β) - ((n + 1 : ℕ) : ℝ) ^ (1 - β) - partialSum hc β n
        - (7 * ((n : ℝ) + 1) / 4 + 1) * coef hc β (n + 1) := by
  have h1 := eq_mul β n
  have h2 := eq_mul β (n + 1)
  rw [A_succ, S_succ] at h2
  rw [show n + 1 + 1 = n + 2 by ring] at h2
  push_cast at h1 h2 ⊢
  linear_combination h2 - h1

lemma pow_mem {β : ℝ} (hβ : 1 ≤ β) (n : ℕ) :
    0 ≤ ((n + 1 : ℕ) : ℝ) ^ (1 - β) ∧ ((n + 1 : ℕ) : ℝ) ^ (1 - β) ≤ 1 :=
  ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos (by push_cast; linarith [n.cast_nonneg (α := ℝ)])
    (by linarith)⟩

lemma growth {β : ℝ} (hβ : 1 ≤ β) (n : ℕ) :
    (4 : ℝ) ^ (n + 1) ≤ |coef hc β (n + 1)| ∧ |partialSum hc β n| ≤ |coef hc β (n + 1)| / 2 := by
  induction n with
  | zero =>
    have h := eq_mul β 0
    simp [partialSum, S] at h
    have h' : coef hc β 1 = 4 := by linarith
    simp only [zero_add, h']
    norm_num [partialSum]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have h := rec_step β n
    obtain ⟨p0, p1⟩ := pow_mem hβ n
    obtain ⟨q0, q1⟩ := pow_mem hβ (n + 1)
    rw [show n + 1 + 1 = n + 2 by ring] at *
    set x := coef hc β (n + 1)
    set y := coef hc β (n + 2)
    set A := partialSum hc β n with hA
    set p := ((n + 1 : ℕ) : ℝ) ^ (1 - β)
    set q := ((n + 2 : ℕ) : ℝ) ^ (1 - β)
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have h4 : (4 : ℝ) ≤ |x| := by
      have : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
      rw [pow_succ] at ih1; linarith
    have hd : |q - p| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have e1 : (7 * ((n : ℝ) + 1) / 4 + 1) * |x| ≤ ((n : ℝ) + 2) / 4 * |y| + |q - p| + |A| := by
      have c1 : (0 : ℝ) ≤ 7 * ((n : ℝ) + 1) / 4 + 1 := by positivity
      have c2 : (0 : ℝ) ≤ ((n : ℝ) + 2) / 4 := by positivity
      have m1 := abs_mul (7 * ((n : ℝ) + 1) / 4 + 1) x
      have m2 := abs_mul (((n : ℝ) + 2) / 4) y
      rw [abs_of_nonneg c1] at m1
      rw [abs_of_nonneg c2] at m2
      rw [← m1, ← m2, show (7 * ((n : ℝ) + 1) / 4 + 1) * x
          = -(((n : ℝ) + 2) / 4 * y) + (q - p) + -A by linarith]
      have t1 := abs_add_le (-(((n : ℝ) + 2) / 4 * y) + (q - p)) (-A)
      have t2 := abs_add_le (-(((n : ℝ) + 2) / 4 * y)) (q - p)
      rw [abs_neg] at t1 t2
      linarith
    have hxy : 4 * |x| ≤ |y| := by
      have : ((n : ℝ) + 2) * (4 * |x|) ≤ ((n : ℝ) + 2) * |y| := by
        nlinarith [mul_nonneg hn (abs_nonneg x)]
      exact le_of_mul_le_mul_left this (by linarith)
    refine ⟨by rw [pow_succ]; linarith, ?_⟩
    rw [A_succ]
    have := abs_add_le A x
    linarith

lemma partialSum_lower {β : ℝ} (hβ : 1 ≤ β) (n : ℕ) :
    (4 : ℝ) ^ n ≤ |partialSum hc β (n + 1)| := by
  obtain ⟨h1, h2⟩ := growth hβ n
  rw [A_succ]
  have := abs_sub_abs_le_abs_sub (coef hc β (n + 1)) (-partialSum hc β n)
  rw [abs_neg, sub_neg_eq_add, add_comm (coef hc β (n + 1))] at this
  rw [pow_succ] at h1
  have : (0 : ℝ) < 4 ^ n := by positivity
  linarith

lemma hc_not_good : ¬ GoodVariation hc := by
  rintro ⟨t, _, h⟩
  have hO := h (max t 1) (le_max_left _ _) 1 one_pos
  have hexp : (fun n : ℕ => (n : ℝ) ^ (-t + 1)) =o[atTop] fun n : ℕ => Real.exp (Real.log 4 * n) :=
    (isLittleO_rpow_exp_pos_mul_atTop (-t + 1) (Real.log_pos (by norm_num : (1 : ℝ) < 4))).comp_tendsto
      tendsto_natCast_atTop_atTop
  have hlo := hO.trans_isLittleO hexp
  have hb := hlo.bound (show (0 : ℝ) < 1 / 8 by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hb
  have h1 := hN (N + 1) (by omega)
  have h2 := partialSum_lower (le_max_right t 1) N
  have h3 : Real.exp (Real.log 4 * ((N + 1 : ℕ) : ℝ)) = 4 ^ (N + 1) := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h3, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), pow_succ] at h1
  have : (0 : ℝ) < 4 ^ N := by positivity
  linarith

lemma hc_not_ae_const :
    ¬ ∃ c : ℝ, ∀ᵐ x ∂(MeasureTheory.volume.restrict (Ioc (0 : ℝ) 1)), hc x = c := by
  rintro ⟨c, h⟩
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc, MeasureTheory.ae_iff] at h
  have hsub : Ioo (0 : ℝ) 1 \ {c - 1} ⊆ {x | ¬ (x ∈ Ioc (0 : ℝ) 1 → hc x = c)} := by
    rintro x ⟨⟨h0, h1⟩, hx⟩ H
    have := H ⟨h0, h1.le⟩
    rw [show hc x = 1 + x from ite_eq_right h1.ne] at this
    exact hx (by simp only [mem_singleton_iff]; linarith)
  have h0 := MeasureTheory.measure_mono_null hsub h
  rw [MeasureTheory.measure_sdiff_null (by simp)] at h0
  simp at h0

lemma hc_riemann : RiemannIntegrableOn hc 0 1 := by
  refine ⟨zero_lt_one, ?_⟩
  apply BoxIntegral.integrable_of_bounded_and_ae_continuousWithinAt
  · refine ⟨2, fun x hx => ?_⟩
    have h0 : (0 : ℝ) ≤ x 0 := hx.1 0
    have h1 : x 0 ≤ (1 : ℝ) := hx.2 0
    simp only [hc]
    split_ifs
    · norm_num
    · rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  · -- the only discontinuity is the hyperplane `x 0 = 1`, a null set
    have hnull : (MeasureTheory.volume : MeasureTheory.Measure (Fin 1 → ℝ))
        {x | x 0 = 1} = 0 := by
      have : {x : Fin 1 → ℝ | x 0 = 1} = Set.pi Set.univ (fun _ => {(1 : ℝ)}) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_singleton_iff,
          forall_const]
        constructor
        · intro h i; rw [Fin.fin_one_eq_zero i]; exact h
        · intro h; exact h 0
      rw [this, MeasureTheory.volume_pi_pi]
      simp
    have hae : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure (Fin 1 → ℝ)), x 0 ≠ 1 := by
      rw [MeasureTheory.ae_iff]
      simpa using hnull
    filter_upwards [MeasureTheory.ae_restrict_of_ae hae] with x hx
    apply ContinuousAt.continuousWithinAt
    have hopen : IsOpen {y : Fin 1 → ℝ | y 0 ≠ 1} :=
      isOpen_ne_fun (continuous_apply 0) continuous_const
    have : (fun y : Fin 1 → ℝ => hc (y 0)) =ᶠ[𝓝 x] fun y => 1 + y 0 := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact ite_eq_right hy
    exact ((continuous_const.add (continuous_apply 0)).continuousAt.congr this.symm)

theorem solution : ¬ Statement := by
  intro h
  have hb : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < hc x ∧ |hc x| ≤ 2 := by
    rintro x ⟨h0, h1⟩
    have : 0 < hc x ∧ hc x ≤ 2 := by
      simp only [hc]
      split_ifs <;> constructor <;> linarith
    exact ⟨this.1, by rw [abs_of_pos this.1]; exact this.2⟩
  exact hc_not_good (h hc (by rw [RecurrenceAdmissible, hc_one]; norm_num)
    (fun x hx => (hb x hx).1) hc_not_ae_const
    (Or.inl ⟨⟨2, fun x hx => (hb x hx).2⟩, hc_riemann⟩))

end Swarm
