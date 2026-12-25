import Mathlib

namespace Swarm

open Finset

/-- The formal power series `log(1+x)/x = ∑ (-1)^n x^n/(n+1)`. -/
noncomputable def logDivX : PowerSeries ℚ := PowerSeries.mk fun n => (-1 : ℚ) ^ n / (n + 1)

/-- The formal power series `log(1+x) = ∑_{n ≥ 1} (-1)^(n+1) x^n/n`
(the coefficient at `n = 0` is `0`). -/
noncomputable def logSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (-1 : ℚ) ^ (n + 1) / n

/-- `logDivX` really is `log(1+x)/x`. -/
theorem X_mul_logDivX : PowerSeries.X * logDivX = logSeries := by
  ext n
  cases n with
  | zero => simp [logSeries]
  | succ n => simp [logSeries, logDivX, PowerSeries.coeff_succ_X_mul, pow_succ]

/-- The Gregory coefficient `G_n^{(l)}` of order `l`:
the coefficient of `x^n` in `(x/log(1+x))^l`. -/
noncomputable def gregory (l n : ℕ) : ℚ := PowerSeries.coeff n (logDivX⁻¹ ^ l)

/-- `g` is the number `Gr(l)`: the least positive integer `N` such that
`(-1)^(n-1) G_n^{(l)} > 0` for all `n ≥ N`. -/
def IsGr (l g : ℕ) : Prop :=
  IsLeast {N : ℕ | 0 < N ∧ ∀ n : ℕ, N ≤ n → 0 < (-1 : ℚ) ^ (n - 1) * gregory l n} g

/-- Conjecture 6.1 of C. Xu and J. Zhao, "Rational Approximations for Reciprocals of Multiple
Zeta Values and Trivariate Cauchy Numbers", arXiv:2609.11072:
for all `l ≥ 5` we have `0.47 * 3^l < Gr(l) < 0.477 * 3^l`. -/
def Statement : Prop :=
  ∀ l : ℕ, 5 ≤ l → ∀ g : ℕ, IsGr l g →
    (0.47 : ℝ) * 3 ^ l < (g : ℝ) ∧ (g : ℝ) < 0.477 * 3 ^ l

/-! ### Averages over the cube `[0,1]^l` -/

/-- `E l f` is the integral of `f(x_1 + ... + x_l)` over the cube `[0,1]^l`. -/
noncomputable def E : ℕ → (ℝ → ℝ) → ℝ
  | 0, f => f 0
  | l + 1, f => ∫ x in (0 : ℝ)..1, E l (fun s => f (s + x))

theorem E_cont (l : ℕ) : ∀ {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] (F : X → ℝ → ℝ), Continuous (fun p : X × ℝ => F p.1 p.2) →
    Continuous fun p => E l (F p) := by
  induction l with
  | zero => intro X _ _ _ F hF; simp only [E]; exact hF.comp (by fun_prop : Continuous fun p : X => (p, (0:ℝ)))
  | succ l ih =>
    intro X _ _ _ F hF
    simp only [E]
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact ih (X := X × ℝ) (fun q s => F q.1 (s + q.2))
      (hF.comp (by fun_prop : Continuous fun q : (X × ℝ) × ℝ => (q.1.1, q.2 + q.1.2)))

theorem E_shift_cont (l : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun x : ℝ => E l (fun s => f (s + x)) :=
  E_cont l (fun x s => f (s + x)) (by fun_prop)

theorem E_shift_int (l : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun x : ℝ => E l (fun s => f (s + x))) MeasureTheory.volume 0 1 :=
  (E_shift_cont l hf).intervalIntegrable _ _

theorem E_add (l : ℕ) : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g →
    E l (fun s => f s + g s) = E l f + E l g := by
  induction l with
  | zero => intro f g _ _; simp [E]
  | succ l ih =>
    intro f g hf hg
    simp only [E]
    rw [← intervalIntegral.integral_add (E_shift_int l hf) (E_shift_int l hg)]
    congr 1; ext x
    exact ih (f := fun s => f (s + x)) (g := fun s => g (s + x)) (by fun_prop) (by fun_prop)

theorem E_smul (l : ℕ) (c : ℝ) : ∀ (f : ℝ → ℝ), E l (fun s => c * f s) = c * E l f := by
  induction l with
  | zero => intro f; simp [E]
  | succ l ih =>
    intro f
    simp only [E]
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext x
    exact ih (fun s => f (s + x))

theorem E_sum (l : ℕ) {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) :
    E l (fun s => ∑ i ∈ S, f i s) = ∑ i ∈ S, E l (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using E_smul l 0 (fun _ => 0)
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    rw [E_add l (hf a) (continuous_finset_sum _ fun i _ => hf i), ih]

theorem E_mono (l : ℕ) : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g →
    (∀ s, 0 ≤ s → s ≤ l → f s ≤ g s) → E l f ≤ E l g := by
  induction l with
  | zero => intro f g _ _ h; simpa [E] using h 0 le_rfl (by simp)
  | succ l ih =>
    intro f g hf hg h
    simp only [E]
    apply intervalIntegral.integral_mono_on zero_le_one (E_shift_int l hf) (E_shift_int l hg)
    intro x hx
    refine ih (f := fun s => f (s + x)) (g := fun s => g (s + x)) (by fun_prop) (by fun_prop) ?_
    intro s h0 h1
    exact h _ (by linarith [hx.1]) (by push_cast; linarith [hx.2])

/-! ### Binomial polynomials and the coefficient formula -/

/-- The binomial polynomial `s(s-1)...(s-n+1)/n!`. -/
noncomputable def bs (n : ℕ) (s : ℝ) : ℝ := ∏ i ∈ range n, (s - i) / (i + 1)

theorem bs_cont (n : ℕ) : Continuous (bs n) := by unfold bs; fun_prop

theorem bs_eq_choose (n : ℕ) (s : ℝ) : bs n s = Ring.choose s n := by
  rw [Ring.choose_eq_smul]
  induction n with
  | zero => simp [bs]
  | succ n ih =>
    rw [bs, prod_range_succ, ← bs, ih, descPochhammer_succ_right, Polynomial.smeval_mul,
      Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast, Nat.factorial_succ]
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    simp only [smul_eq_mul, pow_one, pow_zero, nsmul_eq_mul, mul_one]
    field_simp

theorem bs_add (n : ℕ) (r s : ℝ) :
    bs n (r + s) = ∑ ij ∈ antidiagonal n, bs ij.1 r * bs ij.2 s := by
  simp only [bs_eq_choose]
  exact Ring.add_choose_eq n (Commute.all r s)

/-- coefficients of `log(1+x)` over the reals -/
noncomputable def lc (n : ℕ) : ℝ := if n = 0 then 0 else (-1 : ℝ) ^ (n + 1) / n

theorem bs_succ (n : ℕ) (s : ℝ) :
    bs (n + 1) s = s * (1 / (n + 1) * ∏ i ∈ range n, (s - (i + 1)) / (i + 1)) := by
  induction n with
  | zero => simp [bs]
  | succ n ih =>
    rw [bs, prod_range_succ, ← bs, ih, prod_range_succ]
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
    push_cast
    field_simp

theorem bs_deriv_zero (n : ℕ) : HasDerivAt (bs n) (lc n) 0 := by
  cases n with
  | zero =>
    have : bs 0 = fun _ => 1 := by ext; simp [bs]
    rw [this]; simpa [lc] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | succ n =>
    have h : bs (n + 1) =
        fun s => s * (1 / (n + 1) * ∏ i ∈ range n, (s - (i + 1)) / (i + 1)) := by
      ext s; exact bs_succ n s
    have hd : DifferentiableAt ℝ
        (fun s : ℝ => (1 / ((n : ℝ) + 1) * ∏ i ∈ range n, (s - (i + 1)) / (i + 1))) 0 := by
      fun_prop
    have h2 := (hasDerivAt_id (0 : ℝ)).mul hd.hasDerivAt
    rw [h]
    refine h2.congr_deriv ?_
    have h3 : ∏ i ∈ range n, ((0 : ℝ) - (i + 1)) / (i + 1) = (-1) ^ n := by
      rw [← card_range n, ← prod_const, card_range]
      apply prod_congr rfl
      intro i _
      have : ((i : ℝ) + 1) ≠ 0 := by positivity
      field_simp; ring
    simp only [id, h3, lc]
    simp [pow_succ]
    ring

theorem bs_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (bs n) (∑ ij ∈ antidiagonal n, bs ij.1 x * lc ij.2) x := by
  have h : HasDerivAt (fun h => ∑ ij ∈ antidiagonal n, bs ij.1 x * bs ij.2 h)
      (∑ ij ∈ antidiagonal n, bs ij.1 x * lc ij.2) (x - x) := by
    rw [sub_self]
    exact HasDerivAt.fun_sum fun ij _ => (bs_deriv_zero ij.2).const_mul _
  have h2 := h.comp x ((hasDerivAt_id x).sub_const x)
  rw [mul_one] at h2
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  have := bs_add n x (y - x)
  simp only [Function.comp, id]
  rw [← this]; congr 1; ring

/-- `∫_0^1 binom(x,n) dx` -/
noncomputable def ga (n : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, bs n x

theorem ga_conv (n : ℕ) :
    ∑ ij ∈ antidiagonal n, ga ij.1 * lc ij.2 = if n = 1 then 1 else 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun x _ => bs_deriv n x)
    ((continuous_finset_sum _ fun ij _ => (bs_cont ij.1).mul continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_finset_sum
    (fun ij _ => ((bs_cont ij.1).mul continuous_const).intervalIntegrable _ _)] at h
  simp only [intervalIntegral.integral_mul_const] at h
  unfold ga
  rw [h]
  rcases n with _ | _ | n
  · simp [bs]
  · simp [bs]
  · have h1 : bs (n + 1 + 1) 1 = 0 := by
      unfold bs; exact prod_eq_zero (i := 1) (by simp) (by simp)
    have h0 : bs (n + 1 + 1) 0 = 0 := by
      unfold bs; exact prod_eq_zero (i := 0) (by simp) (by simp)
    simp [h1, h0]

theorem ga_series : PowerSeries.mk ga = PowerSeries.map (algebraMap ℚ ℝ) (logDivX⁻¹) := by
  have hlc : PowerSeries.mk lc = PowerSeries.map (algebraMap ℚ ℝ) logSeries := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_map, logSeries, lc]
    split_ifs <;> simp
  have h1 : PowerSeries.mk ga * PowerSeries.mk lc = PowerSeries.X := by
    ext n
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_X]
    simpa using ga_conv n
  rw [hlc, ← X_mul_logDivX, map_mul, PowerSeries.map_X, mul_left_comm] at h1
  have h2 : PowerSeries.mk ga * PowerSeries.map (algebraMap ℚ ℝ) logDivX = 1 := by
    apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℝ))
    rw [h1, mul_one]
  have h3 : logDivX * logDivX⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    simp [logDivX, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h4 := congrArg (PowerSeries.map (algebraMap ℚ ℝ)) h3
  rw [map_mul, map_one] at h4
  calc PowerSeries.mk ga = PowerSeries.mk ga * (PowerSeries.map (algebraMap ℚ ℝ) logDivX *
        PowerSeries.map (algebraMap ℚ ℝ) logDivX⁻¹) := by rw [h4, mul_one]
    _ = _ := by rw [← mul_assoc, h2, one_mul]

theorem E_bs (l : ℕ) : ∀ n, E l (bs n) = PowerSeries.coeff n (PowerSeries.mk ga ^ l) := by
  induction l with
  | zero =>
    intro n
    rw [pow_zero, PowerSeries.coeff_one]
    simp only [E]
    cases n with
    | zero => simp [bs]
    | succ n => simp [bs_succ]
  | succ l ih =>
    intro n
    rw [pow_succ, PowerSeries.coeff_mul]
    simp only [E, bs_add]
    have : ∀ x : ℝ, E l (fun s => ∑ ij ∈ antidiagonal n, bs ij.1 s * bs ij.2 x) =
        ∑ ij ∈ antidiagonal n, E l (bs ij.1) * bs ij.2 x := by
      intro x
      rw [E_sum l _ (fun (ij : ℕ × ℕ) s => bs ij.1 s * bs ij.2 x)
        (fun ij => (bs_cont ij.1).mul continuous_const)]
      refine sum_congr rfl fun ij _ => ?_
      have := E_smul l (bs ij.2 x) (bs ij.1)
      rw [mul_comm, ← this]; congr 1; ext s; ring
    simp only [this]
    rw [intervalIntegral.integral_finset_sum
      (fun ij _ => (continuous_const.mul (bs_cont ij.2)).intervalIntegrable _ _)]
    refine sum_congr rfl fun ij _ => ?_
    rw [intervalIntegral.integral_const_mul, ih, PowerSeries.coeff_mk, ga]

/-- `G_n^{(l)}` is the average of `binom(x_1+...+x_l, n)` over the unit cube. -/
theorem gregory_eq (l n : ℕ) : (gregory l n : ℝ) = E l (bs n) := by
  rw [E_bs, ga_series, ← map_pow, PowerSeries.coeff_map]; rfl

/-! ### Pointwise bounds -/

/-- `∏_{i=1}^{N} (1 - s/i)` -/
noncomputable def R (N : ℕ) (s : ℝ) : ℝ := ∏ i ∈ range N, (1 - s / (i + 1))

theorem R_succ (N : ℕ) (s : ℝ) : R (N + 1) s = R N s * (1 - s / (N + 1)) := by
  rw [R, prod_range_succ, ← R]

theorem R_cont (N : ℕ) : Continuous (R N) := by unfold R; fun_prop

theorem bs_R (N : ℕ) (s : ℝ) : (-1) ^ N * bs (N + 1) s = 1 / (N + 1) * (s * R N s) := by
  have : ∏ i ∈ range N, (s - ((i : ℝ) + 1)) / (i + 1) = (-1) ^ N * R N s := by
    induction N with
    | zero => simp [R]
    | succ N ih =>
      rw [prod_range_succ, ih, R_succ, pow_succ]
      have : ((N : ℝ) + 1) ≠ 0 := by positivity
      field_simp; ring
  rw [bs_succ, this]
  have h : ((-1 : ℝ) ^ N) * (-1) ^ N = 1 := by rw [← mul_pow]; simp
  linear_combination (s * (1 / ((N : ℝ) + 1)) * R N s) * h

theorem ratio (k N : ℕ) (s : ℝ) :
    ((k : ℝ) / (N + 1 : ℕ)) ^ s = (k / N : ℝ) ^ s * ((N : ℝ) / (N + 1 : ℕ)) ^ s ∨ N = 0 := by
  rcases Nat.eq_zero_or_pos N with h | h
  · exact Or.inr h
  · left
    have : (0 : ℝ) < N := by exact_mod_cast h
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; field_simp

theorem fac_eq (N : ℕ) : (N : ℝ) / (N + 1 : ℕ) = 1 + (-1 / ((N : ℝ) + 1)) := by
  have : ((N : ℝ) + 1) ≠ 0 := by positivity
  push_cast; field_simp; ring

theorem fac_neg (N : ℕ) : -1 ≤ -1 / ((N : ℝ) + 1) := by
  rw [le_div_iff₀ (by positivity)]
  have : (0 : ℝ) ≤ N := by positivity
  linarith

theorem fac_lower (N : ℕ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ((N : ℝ) / (N + 1 : ℕ)) ^ s ≤ 1 - s / (N + 1) := by
  rw [fac_eq]
  refine (Real.rpow_one_add_le_one_add_mul_self (fac_neg N) h0 h1).trans (le_of_eq ?_)
  ring

theorem fac_upper (N : ℕ) {s : ℝ} (h1 : 1 ≤ s) :
    1 - s / (N + 1) ≤ ((N : ℝ) / (N + 1 : ℕ)) ^ s := by
  rw [fac_eq]
  refine (le_of_eq ?_).trans (one_add_mul_self_le_rpow_one_add (fac_neg N) h1)
  ring

theorem fac_nonneg (N : ℕ) {s : ℝ} (h : s ≤ N + 1) : 0 ≤ 1 - s / (N + 1) := by
  rw [sub_nonneg, div_le_one (by positivity)]; exact h

theorem R_low1 {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (N : ℕ) (hN : 1 ≤ N) :
    (1 - s) * (((1 : ℕ) : ℝ) / N) ^ s ≤ R N s := by
  induction N, hN using Nat.le_induction with
  | base => simp [R]
  | succ N hN ih =>
    rw [(ratio 1 N s).resolve_right (by omega), R_succ, ← mul_assoc]
    exact mul_le_mul ih (fac_lower N h0 h1) (by positivity)
      (le_trans (mul_nonneg (by linarith) (by positivity)) ih)

theorem R_low2 {s : ℝ} (h0 : 1 ≤ s) (h1 : s ≤ 2) (N : ℕ) (hN : 1 ≤ N) :
    (1 - s) * (((1 : ℕ) : ℝ) / N) ^ s ≤ R N s := by
  induction N, hN using Nat.le_induction with
  | base => simp [R]
  | succ N hN ih =>
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hf := fac_nonneg N (s := s) (by linarith)
    have hu := fac_upper N h0
    rw [(ratio 1 N s).resolve_right (by omega), R_succ, ← mul_assoc]
    have ha : (1 - s) * (((1 : ℕ) : ℝ) / N) ^ s ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    calc _ ≤ (1 - s) * (((1 : ℕ) : ℝ) / N) ^ s * (1 - s / (N + 1)) :=
          mul_le_mul_of_nonpos_left hu ha
      _ ≤ _ := mul_le_mul_of_nonneg_right ih hf

theorem R_nonneg {s : ℝ} (h0 : 2 ≤ s) (h1 : s ≤ 3) (N : ℕ) (hN : 2 ≤ N) : 0 ≤ R N s := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [R, prod_range_succ, prod_range_zero]
    norm_num
    nlinarith
  | succ N hN ih =>
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    rw [R_succ]
    exact mul_nonneg ih (fac_nonneg N (by linarith))

theorem R_shift (N : ℕ) (s : ℝ) : R (N + 1) s = (1 - s) / (N + 1) * R N (s - 1) := by
  induction N with
  | zero => simp [R]
  | succ N ih =>
    rw [R_succ, ih, R_succ]
    have h1 : ((N : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((N : ℝ) + 1 + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem R_abs_le_one (l : ℕ) : ∀ s : ℝ, 0 ≤ s → s ≤ l → |R l s| ≤ 1 := by
  induction l with
  | zero => intro s _ _; simp [R]
  | succ l ih =>
    intro s h0 h1
    push_cast at h1
    have hl : (0 : ℝ) ≤ l := by positivity
    rcases le_total s l with h | h
    · rw [R_succ, abs_mul, abs_of_nonneg (fac_nonneg l h1)]
      have : 0 ≤ s / (l + 1) := by positivity
      exact mul_le_one₀ (ih s h0 h) (fac_nonneg l h1) (by linarith)
    · rcases le_total 1 s with h' | h'
      · rw [R_shift, abs_mul]
        refine mul_le_one₀ ?_ (abs_nonneg _) (ih (s - 1) (by linarith) (by linarith))
        rw [abs_div, abs_of_nonpos (by linarith : 1 - s ≤ 0),
          abs_of_pos (by positivity : (0 : ℝ) < l + 1), div_le_one (by positivity)]
        linarith
      · -- here every factor lies in 
        unfold R
        rw [abs_prod]
        refine prod_le_one (fun i _ => abs_nonneg _) fun i _ => ?_
        have hi : (0 : ℝ) ≤ i := by positivity
        rw [abs_of_nonneg (fac_nonneg i (by linarith))]
        have : 0 ≤ s / (i + 1) := by positivity
        linarith

theorem R_abs {l : ℕ} (hl : 1 ≤ l) {s : ℝ} (h0 : 1 ≤ s) (h1 : s ≤ l) (N : ℕ) (hN : l ≤ N) :
    |R N s| ≤ ((l : ℝ) / N) ^ s := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  induction N, hN using Nat.le_induction with
  | base => rw [div_self hl'.ne', Real.one_rpow]; exact R_abs_le_one l s (by linarith) h1
  | succ N hN ih =>
    have hN' : (l : ℝ) ≤ N := by exact_mod_cast hN
    have hf := fac_nonneg N (s := s) (by linarith)
    rw [(ratio l N s).resolve_right (by omega), R_succ, abs_mul, abs_of_nonneg hf]
    exact mul_le_mul ih (fac_upper N h0) hf (by positivity)

end Swarm
