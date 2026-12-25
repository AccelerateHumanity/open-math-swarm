import Mathlib

namespace Swarm

open Finset

/-- The formal power series `log(1+x)/x`: the coefficient of `x^n` is the coefficient of
`x^(n+1)` in Mathlib's formal power series `PowerSeries.log ℚ = log(1+x)`. -/
noncomputable def logDivX : PowerSeries ℚ :=
  PowerSeries.mk fun n => PowerSeries.coeff (n + 1) (PowerSeries.log ℚ)

/-- `logDivX` really is `log(1+x)/x`. -/
theorem X_mul_logDivX : PowerSeries.X * logDivX = PowerSeries.log ℚ := by
  ext n
  cases n with
  | zero => simp
  | succ n => rw [PowerSeries.coeff_succ_X_mul, logDivX, PowerSeries.coeff_mk]

/-- The Gregory coefficient `G_n^{(l)}` of order `l`:
the coefficient of `x^n` in `(x/log(1+x))^l`. -/
noncomputable def gregory (l n : ℕ) : ℚ := PowerSeries.coeff n (logDivX⁻¹ ^ l)

/-- `g` is the number `Gr(l)`: the least positive integer `N` such that
`(-1)^(n-1) G_n^{(l)} > 0` for all `n ≥ N`. -/
def IsGr (l g : ℕ) : Prop :=
  IsLeast {N : ℕ | 0 < N ∧ ∀ n : ℕ, N ≤ n → 0 < (-1 : ℚ) ^ (n - 1) * gregory l n} g

/-- Conjecture 6.1 of C. Xu and J. Zhao, "Rational Approximations for Reciprocals of Multiple
Zeta Values and Trivariate Cauchy Numbers", arXiv:2609.11072:
for all `l ≥ 5` we have `0.47 * 3^l < Gr(l) < 0.477 * 3^l`.
`Gr(l)` exists by Theorem 5.1 of the paper; the disproof below does not use this, it proves the
existence of `Gr(l)` for the `l` it uses (`lower_bound_fails`). -/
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
    rw [E_add l (hf a) (continuous_finsetSum _ fun i _ => hf i), ih]

theorem E_mono (l : ℕ) : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g →
    (∀ s : ℝ, 0 ≤ s → s ≤ (l : ℝ) → f s ≤ g s) → E l f ≤ E l g := by
  induction l with
  | zero => intro f g _ _ h; simpa [E] using h 0 le_rfl (by simp)
  | succ l ih =>
    intro f g hf hg h
    simp only [E]
    apply intervalIntegral.integral_mono_on zero_le_one (E_shift_int l hf) (E_shift_int l hg)
    intro x hx
    refine ih (f := fun s => f (s + x)) (g := fun s => g (s + x)) (by fun_prop) (by fun_prop) ?_
    intro s h0 h1
    exact h (s + x) (by linarith [hx.1]) (by push_cast; linarith [hx.2])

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
        fun s : ℝ => s * (1 / ((n : ℝ) + 1) * ∏ i ∈ range n, (s - (i + 1)) / (i + 1)) := by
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
  have h2 := HasDerivAt.comp_sub_const x x h
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  have := bs_add n x (y - x)
  simp only
  rw [← this]; congr 1; ring

/-- `∫_0^1 binom(x,n) dx` -/
noncomputable def ga (n : ℕ) : ℝ := ∫ x in (0 : ℝ)..1, bs n x

theorem ga_conv (n : ℕ) :
    ∑ ij ∈ antidiagonal n, ga ij.1 * lc ij.2 = if n = 1 then 1 else 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun x _ => bs_deriv n x)
    ((continuous_finsetSum _ fun ij _ => (bs_cont ij.1).mul continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_finsetSum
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
  have hlc : PowerSeries.mk lc = PowerSeries.map (algebraMap ℚ ℝ) (PowerSeries.log ℚ) := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_map, PowerSeries.coeff_log, lc]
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
    rw [intervalIntegral.integral_finsetSum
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
  refine (rpow_one_add_le_one_add_mul_self (fac_neg N) h0 h1).trans (le_of_eq ?_)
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
        refine prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => ?_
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


/-! ### Exponential averages -/

/-- `∫_0^1 e^{-ax} dx` -/
noncomputable def A0 (a : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, Real.exp (-(a * x))
/-- `∫_0^1 x e^{-ax} dx` -/
noncomputable def A1 (a : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, x * Real.exp (-(a * x))
/-- `∫_0^1 x^2 e^{-ax} dx` -/
noncomputable def A2 (a : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, x ^ 2 * Real.exp (-(a * x))

theorem exp_deriv (a x : ℝ) :
    HasDerivAt (fun x => Real.exp (-(a * x))) (-a * Real.exp (-(a * x))) x := by
  have h := (((hasDerivAt_id x).const_mul a).neg).exp
  refine h.congr_deriv ?_
  simp; ring

theorem A0_eq {a : ℝ} (ha : 0 < a) : A0 a = (1 - Real.exp (-a)) / a := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun x => -(1 / a) * Real.exp (-(a * x))) (f' := fun x => Real.exp (-(a * x)))
    (fun x _ => ((exp_deriv a x).const_mul (-(1 / a))).congr_deriv (by field_simp))
    ((by fun_prop : Continuous fun x : ℝ => Real.exp (-(a * x))).intervalIntegrable _ _)
  rw [A0, h]; simp; field_simp; ring

theorem A1_eq {a : ℝ} (ha : 0 < a) : A1 a = (1 - (1 + a) * Real.exp (-a)) / a ^ 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun x => (-(1 / a) * x - 1 / a ^ 2) * Real.exp (-(a * x)))
    (f' := fun x => x * Real.exp (-(a * x)))
    (fun x _ => ((((hasDerivAt_id x).const_mul (-(1 / a))).sub_const (1 / a ^ 2)).mul
      (exp_deriv a x)).congr_deriv (by simp only [id]; field_simp; ring))
    ((by fun_prop : Continuous fun x : ℝ => x * Real.exp (-(a * x))).intervalIntegrable _ _)
  rw [A1, h]; simp; field_simp; ring

theorem A2_eq {a : ℝ} (ha : 0 < a) :
    A2 a = (2 - (2 + 2 * a + a ^ 2) * Real.exp (-a)) / a ^ 3 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun x => (-(1 / a) * x ^ 2 - 2 / a ^ 2 * x - 2 / a ^ 3) * Real.exp (-(a * x)))
    (f' := fun x => x ^ 2 * Real.exp (-(a * x)))
    (fun x _ => (((((hasDerivAt_pow 2 x).const_mul (-(1 / a))).sub
      ((hasDerivAt_id x).const_mul (2 / a ^ 2))).sub_const (2 / a ^ 3)).mul
      (exp_deriv a x)).congr_deriv (by simp; field_simp; ring))
    ((by fun_prop : Continuous fun x : ℝ => x ^ 2 * Real.exp (-(a * x))).intervalIntegrable _ _)
  rw [A2, h]; simp; field_simp; ring

theorem A0_le {a : ℝ} (ha : 0 < a) : A0 a ≤ 1 / a := by
  rw [A0_eq ha]
  exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-a)]) ha.le

theorem A1_le {a : ℝ} (ha : 0 < a) : A1 a ≤ A0 a / a := by
  rw [A0_eq ha, A1_eq ha, div_div, ← pow_two]
  exact div_le_div_of_nonneg_right (by nlinarith [Real.exp_pos (-a)]) (by positivity)

theorem A2_le {a : ℝ} (ha : 0 < a) : A2 a ≤ 2 * A1 a / a := by
  rw [A1_eq ha, A2_eq ha, ← mul_div_assoc, div_div, ← pow_succ]
  have h : 0 ≤ a ^ 2 * Real.exp (-a) := by positivity
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem A0_nonneg (a : ℝ) : 0 ≤ A0 a :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => (Real.exp_pos _).le

theorem A1_nonneg (a : ℝ) : 0 ≤ A1 a :=
  intervalIntegral.integral_nonneg zero_le_one fun _ hx => mul_nonneg hx.1 (Real.exp_pos _).le

/-- average of `e^{-aS}` -/
noncomputable def e0 (l : ℕ) (a : ℝ) : ℝ := E l fun s => Real.exp (-(a * s))
/-- average of `S e^{-aS}` -/
noncomputable def e1 (l : ℕ) (a : ℝ) : ℝ := E l fun s => s * Real.exp (-(a * s))
/-- average of `S^2 e^{-aS}` -/
noncomputable def e2 (l : ℕ) (a : ℝ) : ℝ := E l fun s => s ^ 2 * Real.exp (-(a * s))

theorem e0_succ (l : ℕ) (a : ℝ) : e0 (l + 1) a = A0 a * e0 l a := by
  simp only [e0, E, A0]
  rw [← intervalIntegral.integral_mul_const]
  congr 1; ext x
  rw [← E_smul]; congr 1; ext s
  rw [← Real.exp_add]; congr 1; ring

theorem e1_succ (l : ℕ) (a : ℝ) : e1 (l + 1) a = A0 a * e1 l a + A1 a * e0 l a := by
  simp only [e0, e1, E, A0, A1]
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  congr 1; ext x
  rw [← E_smul, ← E_smul, ← E_add l (by fun_prop) (by fun_prop)]
  congr 1; ext s
  rw [show -(a * (s + x)) = -(a * x) + -(a * s) by ring, Real.exp_add]; ring

theorem e2_succ (l : ℕ) (a : ℝ) :
    e2 (l + 1) a = A0 a * e2 l a + 2 * A1 a * e1 l a + A2 a * e0 l a := by
  simp only [e0, e1, e2, E, A0, A1, A2]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    ← intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  congr 1; ext x
  rw [← E_smul, ← E_smul, ← E_smul, ← E_add l (by fun_prop) (by fun_prop),
    ← E_add l (by fun_prop) (by fun_prop)]
  congr 1; ext s
  rw [show -(a * (s + x)) = -(a * x) + -(a * s) by ring, Real.exp_add]; ring

theorem e0_nonneg (l : ℕ) (a : ℝ) : 0 ≤ e0 l a := by
  induction l with
  | zero => simp [e0, E]
  | succ l ih => rw [e0_succ]; exact mul_nonneg (A0_nonneg a) ih

theorem e1_nonneg (l : ℕ) (a : ℝ) : 0 ≤ e1 l a := by
  induction l with
  | zero => simp [e1, E]
  | succ l ih =>
    rw [e1_succ]
    exact add_nonneg (mul_nonneg (A0_nonneg a) ih) (mul_nonneg (A1_nonneg a) (e0_nonneg l a))

theorem e0_le {a : ℝ} (ha : 0 < a) (l : ℕ) : e0 l a ≤ (1 / a) ^ l := by
  induction l with
  | zero => simp [e0, E]
  | succ l ih =>
    rw [e0_succ, pow_succ, mul_comm]
    exact mul_le_mul ih (A0_le ha) (A0_nonneg a) (by positivity)

theorem e1_le {a : ℝ} (ha : 0 < a) (l : ℕ) : e1 l a ≤ l / a * e0 l a := by
  induction l with
  | zero => simp [e1, E]
  | succ l ih =>
    rw [e1_succ, e0_succ]
    have h1 := mul_le_mul_of_nonneg_left ih (A0_nonneg a)
    have h2 := mul_le_mul_of_nonneg_right (A1_le ha) (e0_nonneg l a)
    push_cast
    calc _ ≤ A0 a * (l / a * e0 l a) + A0 a / a * e0 l a := add_le_add h1 h2
      _ = _ := by ring

theorem e2_le {a : ℝ} (ha : 0 < a) (l : ℕ) : e2 l a ≤ (l + 1) / a * e1 l a := by
  induction l with
  | zero => simp [e1, e2, E]
  | succ l ih =>
    rw [e2_succ, e1_succ]
    have h1 := mul_le_mul_of_nonneg_left ih (A0_nonneg a)
    have h2 := mul_le_mul_of_nonneg_right (A2_le ha) (e0_nonneg l a)
    have h3 := mul_le_mul_of_nonneg_right (A1_le ha) (e1_nonneg l a)
    have h4 := mul_le_mul_of_nonneg_left (e1_le ha l) (A1_nonneg a)
    push_cast
    calc _ ≤ A0 a * ((l + 1) / a * e1 l a) + (A0 a / a * e1 l a + A1 a * (l / a * e0 l a)) +
          2 * A1 a / a * e0 l a := by linarith
      _ = _ := by ring

theorem e_lower {a v : ℝ} (ha : 0 < a) (hv : 0 ≤ v) (hv1 : v ≤ 1 - (1 + a) * Real.exp (-a))
    (l : ℕ) : (v / a) ^ l ≤ e0 l a ∧ l / a * (v / a) ^ l ≤ e1 l a := by
  have h0 : v / a ≤ A0 a := by
    rw [A0_eq ha]
    exact div_le_div_of_nonneg_right (by nlinarith [Real.exp_pos (-a)]) ha.le
  have h1 : v / a / a ≤ A1 a := by
    rw [A1_eq ha, div_div, ← pow_two]
    exact div_le_div_of_nonneg_right hv1 (by positivity)
  have hva : 0 ≤ v / a := by positivity
  induction l with
  | zero => simp [e0, e1, E]
  | succ l ih =>
    constructor
    · rw [e0_succ, pow_succ, mul_comm]
      exact mul_le_mul h0 ih.1 (by positivity) (A0_nonneg a)
    · rw [e1_succ]
      have h2 := mul_le_mul h0 ih.2 (by positivity) (A0_nonneg a)
      have h3 := mul_le_mul h1 ih.1 (by positivity) (A1_nonneg a)
      push_cast
      calc _ = v / a * (l / a * (v / a) ^ l) + v / a / a * (v / a) ^ l := by ring
        _ ≤ _ := add_le_add h2 h3

/-! ### The sign for large `n` -/

/-- Pointwise lower bound on `[0,l]`. -/
theorem pointwise {l N : ℕ} (hl : 3 ≤ l) (hN : l ≤ N) {ν : ℝ}
    (hν : ν ≤ Real.log N - Real.log l) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ l) :
    s * Real.exp (-(Real.log N * s)) + (-1) * (s ^ 2 * Real.exp (-(Real.log N * s))) +
      (-Real.exp (-(3 * (Real.log N - Real.log l - ν)))) * (s * Real.exp (-(ν * s)))
      ≤ s * R N s := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hpow : (((1 : ℕ) : ℝ) / N) ^ s = Real.exp (-(Real.log N * s)) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_div (by simp) hN0.ne']
    simp
  have hpos : 0 ≤ Real.exp (-(3 * (Real.log N - Real.log l - ν))) *
      (s * Real.exp (-(ν * s))) := by positivity
  rcases le_total s 3 with h3 | h3
  · have key : (1 - s) * Real.exp (-(Real.log N * s)) ≤ R N s := by
      rcases le_total s 1 with h | h
      · rw [← hpow]; exact R_low1 h0 h N (by omega)
      · rcases le_total s 2 with h' | h'
        · rw [← hpow]; exact R_low2 h h' N (by omega)
        · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le).trans
            (R_nonneg h' h3 N (by omega))
    have := mul_le_mul_of_nonneg_left key h0
    nlinarith
  · have h := (abs_le.mp (R_abs (by omega) (by linarith) h1 N hN)).1
    have hp : ((l : ℝ) / N) ^ s ≤ Real.exp (-(3 * (Real.log N - Real.log l - ν))) *
        Real.exp (-(ν * s)) := by
      rw [Real.rpow_def_of_pos (by positivity), Real.log_div hl0.ne' hN0.ne', ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hν) (sub_nonneg.mpr h3)]
    have h4 := mul_le_mul_of_nonneg_left (by linarith : -(Real.exp (-(3 * (Real.log N - Real.log l - ν))) *
        Real.exp (-(ν * s))) ≤ R N s) h0
    have h5 : s * Real.exp (-(Real.log N * s)) ≤ s ^ 2 * Real.exp (-(Real.log N * s)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
    linarith

theorem seven_lt_exp_two : (7 : ℝ) < Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith

theorem num_ineq (l : ℕ) (hl : 28 ≤ l) :
    2 * ((l : ℝ) + 2) * (l : ℝ) ^ 3 * 3 ^ (l + 1) < 7 ^ (l + 2) := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    have hl' : (28 : ℝ) ≤ l := by exact_mod_cast hl
    have h1 : 3 * (((l + 1 : ℕ) : ℝ) + 2) * ((l + 1 : ℕ) : ℝ) ^ 3 ≤
        7 * (((l : ℝ) + 2) * (l : ℝ) ^ 3) := by
      push_cast
      have h2 : ((l : ℝ) + 1) ^ 3 ≤ 3 / 2 * (l : ℝ) ^ 3 := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ l) (sub_nonneg.mpr hl'), mul_nonneg (sq_nonneg (l:ℝ)) (sub_nonneg.mpr hl')]
      have h3 : 3 * ((l : ℝ) + 1 + 2) ≤ 14 / 3 * (l + 2) := by linarith
      calc _ ≤ 14 / 3 * ((l : ℝ) + 2) * (3 / 2 * (l : ℝ) ^ 3) :=
            mul_le_mul h3 h2 (by positivity) (by positivity)
        _ = _ := by ring
    calc _ = 2 * (3 * (((l + 1 : ℕ) : ℝ) + 2) * ((l + 1 : ℕ) : ℝ) ^ 3) * 3 ^ (l + 1) := by ring
      _ ≤ 2 * (7 * (((l : ℝ) + 2) * (l : ℝ) ^ 3)) * 3 ^ (l + 1) := by gcongr
      _ = 7 * (2 * ((l : ℝ) + 2) * (l : ℝ) ^ 3 * 3 ^ (l + 1)) := by ring
      _ < 7 * 7 ^ (l + 2) := by linarith
      _ = _ := by ring

theorem avg_pos {l N : ℕ} (hl : 28 ≤ l) (hN : l ≤ N) (hlog : (l : ℝ) + 2 ≤ Real.log N) :
    0 < E l (fun s => s * R N s) := by
  have hl' : (28 : ℝ) ≤ l := by exact_mod_cast hl
  set a := Real.log N with ha
  set ν : ℝ := ((l : ℝ) + 1) / 3 with hν
  have ha0 : 0 < a := by linarith
  have hν0 : 0 < ν := by positivity
  have hlogl : Real.log l ≤ l / 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < l / 2)
    rw [Real.log_div (by positivity) (by norm_num)] at h1
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hνle : ν ≤ a - Real.log l := by rw [hν]; linarith
  set K := Real.exp (-(3 * (a - Real.log l - ν))) with hK
  have hKeq : K = (l : ℝ) ^ 3 * Real.exp (l + 1) * Real.exp (-(3 * a)) := by
    rw [hK, show -(3 * (a - Real.log l - ν)) = Real.log l + Real.log l + Real.log l +
      ((l : ℝ) + 1) + -(3 * a) by rw [hν]; ring]
    simp only [Real.exp_add, Real.exp_log (by linarith : (0 : ℝ) < l)]
    ring
  -- lower bound by exponential averages
  have hE : e1 l a + (-1) * e2 l a + (-K) * e1 l ν ≤ E l (fun s => s * R N s) := by
    rw [e1, e2, e1, ← E_smul, ← E_smul, ← E_add l (by fun_prop) (by fun_prop),
      ← E_add l (by fun_prop) (by fun_prop)]
    exact E_mono l (by fun_prop) (continuous_id.mul (R_cont N))
      fun s h0 h1 => pointwise (by omega) hN hνle h0 h1
  refine lt_of_lt_of_le ?_ hE
  -- the exponential correction in `A1 a` is tiny
  set ε := (1 + a) * Real.exp (-a) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hlε : l * ε ≤ 1 / 2 := by
    have h1 := Real.pow_div_factorial_le_exp a ha0.le 3
    have h2 : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
    have h3 : 2 * l * (1 + a) ≤ Real.exp a := by
      refine le_trans ?_ h1
      simp only [Nat.factorial]
      push_cast
      have h30 : 30 ≤ a := by linarith
      have : 2 * l * (1 + a) ≤ 2 * a * (1 + a) := by nlinarith
      refine this.trans ?_
      rw [le_div_iff₀ (by norm_num)]
      nlinarith [mul_nonneg ha0.le (sub_nonneg.mpr h30), mul_nonneg (sq_nonneg a) (sub_nonneg.mpr h30)]
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-a)).le
    rw [h2] at h4
    rw [hε]; linarith
  have hε1 : ε ≤ 1 := by nlinarith
  have hB : (1 : ℝ) / 2 ≤ (1 - ε) ^ l := by
    have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -ε) l
    rw [← sub_eq_add_neg] at this
    linarith
  have hlow : (l : ℝ) / a * (1 / 2 * (1 / a) ^ l) ≤ e1 l a := by
    refine le_trans ?_ (e_lower ha0 (by linarith : 0 ≤ 1 - ε) le_rfl l).2
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_pow, div_pow, one_pow, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right hB (by positivity)
  have hup : e1 l ν ≤ l / ν * (1 / ν) ^ l :=
    (e1_le hν0 l).trans (mul_le_mul_of_nonneg_left (e0_le hν0 l) (by positivity))
  have h2 := e2_le ha0 l
  have hgap : 1 / ((l : ℝ) + 2) ≤ 1 - (l + 1) / a := by
    have : ((l : ℝ) + 1) / a ≤ (l + 1) / (l + 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlog
    have h3 : 1 / ((l : ℝ) + 2) = 1 - (l + 1) / (l + 2) := by field_simp; ring
    linarith
  have hmain : K * (l / ν * (1 / ν) ^ l) <
      1 / ((l : ℝ) + 2) * (l / a * (1 / 2 * (1 / a) ^ l)) := by
    -- `(a/ν)^(l+1) ≤ 3^(l+1) e^{a-(l+1)}`
    have h5 : (a / (l + 1)) ^ (l + 1) ≤ Real.exp (a - (l + 1)) := by
      have h6 : a / (l + 1) ≤ Real.exp (a / (l + 1) - 1) := by
        have := Real.add_one_le_exp (a / ((l : ℝ) + 1) - 1); linarith
      refine (pow_le_pow_left₀ (by positivity) h6 (l + 1)).trans (le_of_eq ?_)
      rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
    have h7 : (7 : ℝ) ^ (l + 2) ≤ Real.exp (2 * a) := by
      refine (pow_le_pow_left₀ (by norm_num) seven_lt_exp_two.le (l + 2)).trans ?_
      rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; push_cast; linarith
    have h8 := (num_ineq l hl).trans_le h7
    have h9 : Real.exp (l + 1) * Real.exp (-(3 * a)) * Real.exp (a - (l + 1)) *
        Real.exp (2 * a) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; simp; ring
    have h10 : (1 / ν) ^ (l + 1) = 3 ^ (l + 1) * (a / (l + 1)) ^ (l + 1) * (1 / a) ^ (l + 1) := by
      rw [← mul_pow, ← mul_pow]; congr 1; rw [hν]; field_simp
    have h11 : K * (1 / ν) ^ (l + 1) * (2 * ((l : ℝ) + 2)) < (1 / a) ^ (l + 1) := by
      have hP : 0 < (1 / a) ^ (l + 1) := by positivity
      set X := Real.exp ((l : ℝ) + 1) * Real.exp (-(3 * a)) * Real.exp (a - (l + 1)) with hX
      have hX0 : 0 < X := by positivity
      calc K * (1 / ν) ^ (l + 1) * (2 * ((l : ℝ) + 2))
          = (2 * ((l : ℝ) + 2) * (l : ℝ) ^ 3 * 3 ^ (l + 1)) *
            (Real.exp (l + 1) * Real.exp (-(3 * a)) * (a / (l + 1)) ^ (l + 1)) *
              (1 / a) ^ (l + 1) := by rw [hKeq, h10]; ring
        _ ≤ (2 * ((l : ℝ) + 2) * (l : ℝ) ^ 3 * 3 ^ (l + 1)) * X * (1 / a) ^ (l + 1) := by
            rw [hX]; gcongr
        _ < Real.exp (2 * a) * X * (1 / a) ^ (l + 1) := by gcongr
        _ = (1 / a) ^ (l + 1) := by rw [mul_comm (Real.exp (2 * a)), h9, one_mul]
    have hlp : (0 : ℝ) < l / (2 * (l + 2)) := by positivity
    have e1' : (1 / ν) ^ l = ν * (1 / ν) ^ (l + 1) := by
      rw [pow_succ]; field_simp
    calc K * (l / ν * (1 / ν) ^ l)
        = l / (2 * (l + 2)) * (K * (1 / ν) ^ (l + 1) * (2 * ((l : ℝ) + 2))) := by
          rw [e1']; field_simp
      _ < l / (2 * (l + 2)) * (1 / a) ^ (l + 1) := mul_lt_mul_of_pos_left h11 hlp
      _ = _ := by rw [pow_succ]; field_simp
  have hK0 : 0 < K := Real.exp_pos _
  have h12 := mul_le_mul_of_nonneg_left hup hK0.le
  have h13 := mul_le_mul hgap hlow (by positivity) (le_trans (by positivity) hgap)
  have h14 : (1 - ((l : ℝ) + 1) / a) * e1 l a = e1 l a - (l + 1) / a * e1 l a := by ring
  linarith

/-- For `l ≥ 28` and `n ≥ e^{l+2} + 1` the sign of `G_n^{(l)}` is `(-1)^(n-1)`. -/
theorem sign_large {l n : ℕ} (hl : 28 ≤ l) (hn : Real.exp (l + 2) + 1 ≤ n) :
    0 < (-1 : ℚ) ^ (n - 1) * gregory l n := by
  have he : (l : ℝ) + 2 + 1 ≤ Real.exp (l + 2) := Real.add_one_le_exp _
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := by
    refine ⟨n - 1, ?_⟩
    have : (0 : ℝ) < n := by linarith [Real.exp_pos ((l : ℝ) + 2)]
    have : 0 < n := by exact_mod_cast this
    omega
  push_cast at hn
  have hN : Real.exp (l + 2) ≤ N := by linarith
  have hlN : l ≤ N := by
    have : (l : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hlog : (l : ℝ) + 2 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hN)]; exact hN
  have hpos := avg_pos hl hlN hlog
  have h : (0 : ℝ) < (-1) ^ N * E l (bs (N + 1)) := by
    rw [← E_smul]
    simp only [bs_R]
    rw [E_smul]
    positivity
  rw [← gregory_eq] at h
  rw [Nat.add_sub_cancel]
  exact_mod_cast h

/-- `Gr(l)` exists for `l ≥ 28` and is smaller than `0.47 * 3^l`:
the lower bound of the conjecture fails for every `l ≥ 28`. -/
theorem lower_bound_fails (l : ℕ) (hl : 28 ≤ l) :
    ∃ g : ℕ, IsGr l g ∧ (g : ℝ) < 0.47 * 3 ^ l := by
  classical
  set M : ℕ := (47 * 3 ^ l - 1) / 100 with hM
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  have h3k : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have hp : 3 ^ (28 + k) = 22876792454961 * 3 ^ k := by rw [pow_add]; norm_num
  have hM1 : 100 * M < 47 * 3 ^ (28 + k) := by omega
  have hM2 : 47 * 3 ^ (28 + k) ≤ 100 * M + 100 := by omega
  have hM1' : 100 * (M : ℝ) < 47 * 3 ^ (28 + k) := by exact_mod_cast hM1
  have hM2' : 47 * (3 : ℝ) ^ (28 + k) ≤ 100 * M + 100 := by exact_mod_cast hM2
  have hexp : Real.exp (((28 + k : ℕ) : ℝ) + 2) ≤ 10700000000000 * 3 ^ k := by
    rw [show ((28 + k : ℕ) : ℝ) + 2 = ((30 : ℕ) : ℝ) * 1 + (k : ℝ) * 1 by push_cast; ring,
      Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
    have he := Real.exp_one_lt_d9.le
    have h30 : Real.exp 1 ^ 30 ≤ 10700000000000 :=
      (pow_le_pow_left₀ (Real.exp_pos 1).le he 30).trans (by norm_num)
    have hk : Real.exp 1 ^ k ≤ 3 ^ k :=
      pow_le_pow_left₀ (Real.exp_pos 1).le (he.trans (by norm_num)) k
    exact mul_le_mul h30 hk (by positivity) (by positivity)
  have h3k' : (1 : ℝ) ≤ 3 ^ k := by exact_mod_cast h3k
  have hp' : (3 : ℝ) ^ (28 + k) = 22876792454961 * 3 ^ k := by exact_mod_cast hp
  have hMe : Real.exp (((28 + k : ℕ) : ℝ) + 2) + 1 ≤ M := by
    rw [hp'] at hM2'
    linarith
  have hmem : 0 < M ∧ ∀ n : ℕ, M ≤ n → 0 < (-1 : ℚ) ^ (n - 1) * gregory (28 + k) n := by
    refine ⟨by omega, fun n hn => sign_large hl (hMe.trans ?_)⟩
    exact_mod_cast hn
  have hex : ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → 0 < (-1 : ℚ) ^ (n - 1) * gregory (28 + k) n :=
    ⟨M, hmem⟩
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun N hN => Nat.find_min' hex hN⟩, ?_⟩
  have hle : ((Nat.find hex : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.find_min' hex hmem
  linarith

/-- Conjecture 6.1 is false. -/
theorem solution : ¬ Statement := by
  intro h
  obtain ⟨g, hg, hlt⟩ := lower_bound_fails 28 le_rfl
  exact lt_asymm hlt (h 28 (by norm_num) g hg).1

end Swarm
