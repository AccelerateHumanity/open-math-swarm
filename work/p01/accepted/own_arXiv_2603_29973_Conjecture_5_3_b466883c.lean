import Mathlib

namespace Swarm
open Real Filter Topology Finset

/-- The function `g₃(x) = (27x²+18x+2) Γ(3x+1)² / ((2x+1) 729^x Γ(x+1)⁴ Γ(2x+1))` of
Conjecture 5.3. The paper defines it for real `x > -1/3`; only derivatives at the natural numbers
are used, and these depend only on the values for `x > -1/3`. -/
noncomputable def g3 (x : ℝ) : ℝ :=
  (27 * x ^ 2 + 18 * x + 2) * Gamma (3 * x + 1) ^ 2 /
    ((2 * x + 1) * (729 : ℝ) ^ x * Gamma (x + 1) ^ 4 * Gamma (2 * x + 1))

/-- `L_{-3}(2) = ∑_{n ≥ 1} (-3/n) / n²`. The Kronecker symbol `(-3/n)` equals the Jacobi symbol
`(n/3)`, that is `1, -1, 0` for `n ≡ 1, 2, 0 (mod 3)`. The term `n = 0` is `0`. -/
noncomputable def L3 : ℝ := ∑' n : ℕ, (jacobiSym (n : ℤ) 3 : ℝ) / (n : ℝ) ^ 2

/-- Conjecture 5.3 of Zhi-Wei Sun, "Various conjectural series identities", arXiv:2603.29973v3,
equation (5.3), exactly as printed:
`∑_{k≥0} g₃'(k) = 0`, `∑_{k≥0} g₃''(k) = -12√3 π` and `∑_{k≥0} g₃'''(k) = 1456 L_{-3}(2)`.
The sum of a series is the limit of its partial sums. -/
def Statement : Prop :=
  Tendsto (fun N : ℕ => ∑ k ∈ range N, deriv g3 (k : ℝ)) atTop (𝓝 0) ∧
  Tendsto (fun N : ℕ => ∑ k ∈ range N, iteratedDeriv 2 g3 (k : ℝ)) atTop (𝓝 (-12 * √3 * π)) ∧
  Tendsto (fun N : ℕ => ∑ k ∈ range N, iteratedDeriv 3 g3 (k : ℝ)) atTop (𝓝 (1456 * L3))

/-! ### Series for `log Γ` near `1` and its derivatives -/

noncomputable def P0 (x : ℝ) : ℝ := ∑' n : ℕ, (x / ((n:ℝ) + 1) - log (1 + x / ((n:ℝ) + 1)))
noncomputable def P1 (x : ℝ) : ℝ := ∑' n : ℕ, (1 / ((n:ℝ) + 1) - 1 / ((n:ℝ) + 1 + x))
noncomputable def P2 (x : ℝ) : ℝ := ∑' n : ℕ, 1 / ((n:ℝ) + 1 + x) ^ 2
noncomputable def P3 (x : ℝ) : ℝ := ∑' n : ℕ, (-2) / ((n:ℝ) + 1 + x) ^ 3

lemma summable_sq (C : ℝ) : Summable (fun n : ℕ => C * (1 / ((n:ℝ) + 1) ^ 2)) := by
  apply Summable.mul_left
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
  simpa using this

lemma den_pos {x : ℝ} (hx : -(1/2) < x) (n : ℕ) : ((n:ℝ) + 1) / 2 < (n:ℝ) + 1 + x := by
  have : (0:ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma inv_sq_le {x : ℝ} (hx : -(1/2) < x) (n : ℕ) :
    1 / ((n:ℝ) + 1 + x) ^ 2 ≤ 4 * (1 / ((n:ℝ) + 1) ^ 2) := by
  have h0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have h := den_pos hx n
  have : (((n:ℝ) + 1) / 2) ^ 2 ≤ ((n:ℝ) + 1 + x) ^ 2 := by gcongr
  calc _ ≤ 1 / (((n:ℝ) + 1) / 2) ^ 2 := by gcongr
    _ = _ := by field_simp; norm_num

lemma hasDeriv_P0 {x : ℝ} (hx : -(1/2) < x) : HasDerivAt P0 (P1 x) x := by
  set R := |x| + 1 with hR
  have hxR : x < R := by have := le_abs_self x; linarith
  have hR1 : 1 ≤ R := by have := abs_nonneg x; linarith
  refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-(1/2)) R) (y₀ := 0)
    (g := fun (n : ℕ) x => (x / ((n:ℝ) + 1) - log (1 + x / ((n:ℝ) + 1))))
    (g' := fun (n : ℕ) x => (1 / ((n:ℝ) + 1) - 1 / ((n:ℝ) + 1 + x)))
    (summable_sq (2 * R)) isOpen_Ioo isPreconnected_Ioo ?_ ?_ (by constructor <;> linarith) ?_ ⟨hx, hxR⟩
  · intro n y hy
    have h0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have h := den_pos hy.1 n
    have h1 : (0:ℝ) < n + 1 := by linarith
    have h2 : (n:ℝ) + 1 + y ≠ 0 := by linarith
    have h3 : 1 + y / ((n:ℝ)+1) ≠ 0 := by
      have : 1 + y / ((n:ℝ)+1) = ((n:ℝ) + 1 + y) / (n+1) := by field_simp
      rw [this]; positivity
    have := ((hasDerivAt_id y).div_const ((n:ℝ)+1)).sub
      ((((hasDerivAt_id y).div_const ((n:ℝ)+1)).const_add 1).log h3)
    refine this.congr_deriv ?_
    have e : 1 + y / ((n:ℝ)+1) = ((n:ℝ) + 1 + y) / (n+1) := by field_simp
    simp only [id]
    rw [e]
    field_simp
  · intro n y hy
    have h0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have h := den_pos hy.1 n
    have h1 : (0:ℝ) < n + 1 := by linarith
    have h2 : 0 < (n:ℝ) + 1 + y := by linarith
    have e : 1 / ((n:ℝ) + 1) - 1 / ((n:ℝ) + 1 + y) = y / (((n:ℝ)+1) * ((n:ℝ) + 1 + y)) := by
      field_simp; ring
    have hy' : |y| ≤ R := abs_le.2 ⟨by linarith [hy.1], hy.2.le⟩
    rw [e, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos h1 h2)]
    calc _ ≤ R / (((n:ℝ)+1) * (((n:ℝ) + 1)/2)) := by gcongr
      _ = _ := by field_simp
  · simp

lemma hasDeriv_P1 {x : ℝ} (hx : -(1/2) < x) : HasDerivAt P1 (P2 x) x := by
  refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioi (-(1/2))) (y₀ := 0)
    (g := fun (n : ℕ) x => (1 / ((n:ℝ) + 1) - 1 / ((n:ℝ) + 1 + x)))
    (g' := fun (n : ℕ) x => 1 / ((n:ℝ) + 1 + x) ^ 2)
    (summable_sq 4) isOpen_Ioi isPreconnected_Ioi ?_ ?_ (by simp) ?_ hx
  · intro n y hy
    have h0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have h := den_pos hy n
    have h2 : (n:ℝ) + 1 + y ≠ 0 := by linarith
    have := (((hasDerivAt_id y).const_add ((n:ℝ)+1)).inv h2).const_sub (1 / ((n:ℝ)+1))
    convert this using 1
    · ext z; simp
    · simp [neg_div]
  · intro n y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_sq_le hy n
  · simp

lemma hasDeriv_P2 {x : ℝ} (hx : -(1/2) < x) : HasDerivAt P2 (P3 x) x := by
  refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioi (-(1/2))) (y₀ := 0)
    (g := fun (n : ℕ) x => 1 / ((n:ℝ) + 1 + x) ^ 2)
    (g' := fun (n : ℕ) x => (-2) / ((n:ℝ) + 1 + x) ^ 3)
    (summable_sq 16) isOpen_Ioi isPreconnected_Ioi ?_ ?_ (by simp) ?_ hx
  · intro n y hy
    have h0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have h := den_pos hy n
    have h2 : (n:ℝ) + 1 + y ≠ 0 := by linarith
    have := (((hasDerivAt_id y).const_add ((n:ℝ)+1)).pow 2).inv (pow_ne_zero 2 h2)
    convert this using 1
    · ext z; simp
    · simp only [id]; simp; field_simp
  · intro n y hy
    have h0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have h := den_pos hy n
    have h2 : 0 < (n:ℝ) + 1 + y := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos h2 3)]
    have := inv_sq_le hy n
    calc |(-2:ℝ)| / ((n:ℝ) + 1 + y) ^ 3
        = (2 / ((n:ℝ) + 1 + y)) * (1 / ((n:ℝ) + 1 + y) ^ 2) := by
          rw [abs_neg, abs_two]; field_simp
      _ ≤ 4 * (4 * (1 / ((n:ℝ) + 1) ^ 2)) := by
          gcongr
          rw [div_le_iff₀ h2]; linarith
      _ = _ := by ring
  · simpa using summable_sq 1

lemma P0_summable {x : ℝ} (hx : -(1/2) < x) :
    Summable (fun n : ℕ => (x / ((n:ℝ) + 1) - log (1 + x / ((n:ℝ) + 1)))) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (summable_sq (2 * x^2))
  · have h0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have h := den_pos hx n
    have e : 1 + x / ((n:ℝ)+1) = ((n:ℝ) + 1 + x) / (n+1) := by field_simp
    have : 0 < 1 + x / ((n:ℝ)+1) := by rw [e]; exact div_pos (by linarith) (by linarith)
    have := Real.log_le_sub_one_of_pos this
    linarith
  · have h0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have h := den_pos hx n
    have h1 : (0:ℝ) < n + 1 := by linarith
    have h2 : 0 < (n:ℝ) + 1 + x := by linarith
    have e : 1 + x / ((n:ℝ)+1) = ((n:ℝ) + 1 + x) / (n+1) := by field_simp
    have hp : 0 < 1 + x / ((n:ℝ)+1) := by rw [e]; exact div_pos (by linarith) (by linarith)
    have := Real.one_sub_inv_le_log_of_pos hp
    have e2 : x / ((n:ℝ)+1) - (1 - (1 + x / ((n:ℝ)+1))⁻¹) = x^2 / (((n:ℝ)+1) * ((n:ℝ) + 1 + x)) := by
      rw [e]; field_simp; ring
    calc _ ≤ x^2 / (((n:ℝ)+1) * ((n:ℝ) + 1 + x)) := by linarith
      _ ≤ x^2 / (((n:ℝ)+1) * (((n:ℝ) + 1)/2)) := by gcongr
      _ = _ := by field_simp

lemma sum_log (x : ℝ) (hx : -(1/2) < x) (n : ℕ) :
    ∑ m ∈ range n, log (1 + x + m) =
      log (n.factorial) + ∑ m ∈ range n, log (1 + x / ((m:ℝ) + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have h := den_pos hx n
    have h1 : (0:ℝ) < n + 1 := by linarith
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    have e : 1 + x / ((n:ℝ)+1) = ((n:ℝ) + 1 + x) / (n+1) := by field_simp
    rw [sum_range_succ, sum_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      log_mul h1.ne' hf, e, log_div (by linarith) h1.ne']
    have : 1 + x + (n:ℝ) = (n:ℝ) + 1 + x := by ring
    rw [this]; ring

lemma sum_inv (x : ℝ) (n : ℕ) :
    ∑ m ∈ range n, x / ((m:ℝ) + 1) = x * (harmonic n : ℝ) := by
  rw [harmonic, Rat.cast_sum, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  push_cast; ring

lemma logGamma_eq {x : ℝ} (hx : -(1/2) < x) :
    log (Gamma (1 + x)) = - eulerMascheroniConstant * x + P0 x := by
  have h1 : Tendsto (Real.BohrMollerup.logGammaSeq (1 + x)) atTop (𝓝 (log (Gamma (1 + x)))) :=
    Real.BohrMollerup.tendsto_log_gamma (by linarith)
  refine tendsto_nhds_unique h1 ?_
  have h2 := (P0_summable hx).hasSum.tendsto_sum_nat
  have h2' := (tendsto_add_atTop_iff_nat 1).2 h2
  have h3 := (tendsto_add_atTop_iff_nat 1).2 Real.tendsto_harmonic_sub_log
  have h4 := tendsto_log_nat_add_one_sub_log
  have h5 := ((h3.const_mul (-x)).add h2').sub (h4.const_mul (1 + x))
  have e : -x * eulerMascheroniConstant + (∑' n : ℕ, (x / ((n:ℝ) + 1) - log (1 + x / ((n:ℝ) + 1))))
      - (1 + x) * 0 = - eulerMascheroniConstant * x + P0 x := by
    rw [P0]; ring
  rw [e] at h5
  refine h5.congr fun n => ?_
  rw [Real.BohrMollerup.logGammaSeq, sum_log x hx, sum_sub_distrib, sum_inv, Nat.factorial_succ,
    Nat.cast_mul, log_mul (by positivity) (by positivity)]
  push_cast
  ring

/-! ### The function `h` with `g₃ = q h`, and its derivatives -/

noncomputable def H (x : ℝ) : ℝ := 2 * P0 (3 * x) - 4 * P0 x - P0 (2 * x) - 6 * log 3 * x
noncomputable def A (x : ℝ) : ℝ := 6 * P1 (3 * x) - 4 * P1 x - 2 * P1 (2 * x) - 6 * log 3
noncomputable def B (x : ℝ) : ℝ := 18 * P2 (3 * x) - 4 * P2 x - 4 * P2 (2 * x)
noncomputable def C (x : ℝ) : ℝ := 54 * P3 (3 * x) - 4 * P3 x - 8 * P3 (2 * x)
noncomputable def h0 (x : ℝ) : ℝ := exp (H x)
noncomputable def h1 (x : ℝ) : ℝ := h0 x * A x
noncomputable def h2 (x : ℝ) : ℝ := h1 x * A x + h0 x * B x
noncomputable def h3 (x : ℝ) : ℝ := h2 x * A x + 2 * (h1 x * B x) + h0 x * C x

lemma scale {f f' : ℝ → ℝ} (hf : ∀ x, -(1/2) < x → HasDerivAt f (f' x) x) (c : ℝ) {x : ℝ}
    (hx : -(1/2) < c * x) : HasDerivAt (fun y => f (c * y)) (c * f' (c * x)) x := by
  have := (hf _ hx).comp x ((hasDerivAt_id x).const_mul c)
  exact this.congr_deriv (by simp; ring)

lemma dH {x : ℝ} (hx : -(1/6) < x) : HasDerivAt H (A x) x := by
  have a3 := scale (fun _ => hasDeriv_P0) 3 (x := x) (by linarith)
  have a2 := scale (fun _ => hasDeriv_P0) 2 (x := x) (by linarith)
  have a1 := hasDeriv_P0 (x := x) (by linarith)
  have := (((a3.const_mul 2).sub (a1.const_mul 4)).sub a2).sub
    ((hasDerivAt_id x).const_mul (6 * log 3))
  exact this.congr_deriv (by simp only [A]; ring)

lemma dA {x : ℝ} (hx : -(1/6) < x) : HasDerivAt A (B x) x := by
  have a3 := scale (fun _ => hasDeriv_P1) 3 (x := x) (by linarith)
  have a2 := scale (fun _ => hasDeriv_P1) 2 (x := x) (by linarith)
  have a1 := hasDeriv_P1 (x := x) (by linarith)
  have := (((a3.const_mul 6).sub (a1.const_mul 4)).sub (a2.const_mul 2)).sub_const (6 * log 3)
  exact this.congr_deriv (by simp only [B]; ring)

lemma dB {x : ℝ} (hx : -(1/6) < x) : HasDerivAt B (C x) x := by
  have a3 := scale (fun _ => hasDeriv_P2) 3 (x := x) (by linarith)
  have a2 := scale (fun _ => hasDeriv_P2) 2 (x := x) (by linarith)
  have a1 := hasDeriv_P2 (x := x) (by linarith)
  have := (((a3.const_mul 18).sub (a1.const_mul 4)).sub (a2.const_mul 4))
  exact this.congr_deriv (by simp only [C]; ring)

lemma dh0 {x : ℝ} (hx : -(1/6) < x) : HasDerivAt h0 (h1 x) x := (dH hx).exp

lemma dh1 {x : ℝ} (hx : -(1/6) < x) : HasDerivAt h1 (h2 x) x := (dh0 hx).mul (dA hx)

lemma dh2 {x : ℝ} (hx : -(1/6) < x) : HasDerivAt h2 (h3 x) x := by
  have := ((dh1 hx).mul (dA hx)).add ((dh0 hx).mul (dB hx))
  exact this.congr_deriv (by simp only [h3]; ring)

lemma h0_eq {x : ℝ} (hx : -(1/6) < x) :
    h0 x = Gamma (3 * x + 1) ^ 2 / ((729 : ℝ) ^ x * Gamma (x + 1) ^ 4 * Gamma (2 * x + 1)) := by
  have g3p : 0 < Gamma (1 + 3 * x) := Gamma_pos_of_pos (by linarith)
  have g2p : 0 < Gamma (1 + 2 * x) := Gamma_pos_of_pos (by linarith)
  have g1p : 0 < Gamma (1 + x) := Gamma_pos_of_pos (by linarith)
  have e3 := logGamma_eq (x := 3 * x) (by linarith)
  have e2 := logGamma_eq (x := 2 * x) (by linarith)
  have e1 := logGamma_eq (x := x) (by linarith)
  have h729 : log 729 = 6 * log 3 := by
    rw [show (729:ℝ) = 3 ^ 6 by norm_num, log_pow]; norm_num
  have p : (0:ℝ) < (729:ℝ) ^ x := by positivity
  rw [add_comm (3 * x), add_comm x, add_comm (2 * x)]
  rw [h0, ← exp_log (show 0 < Gamma (1 + 3 * x) ^ 2 /
    ((729 : ℝ) ^ x * Gamma (1 + x) ^ 4 * Gamma (1 + 2 * x)) by positivity)]
  congr 1
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_rpow (by norm_num), h729,
    e1, e2, e3, H]
  push_cast; ring

noncomputable def r0 (x : ℝ) : ℝ := 1/4 + 1/324 * (2*x+1)⁻¹ - 61/162 * (x+1)⁻¹
  + 14/81 * (x+1)⁻¹^2 - 2/81 * (x+1)⁻¹^3
noncomputable def r1 (x : ℝ) : ℝ := -2/324 * (2*x+1)⁻¹^2 + 61/162 * (x+1)⁻¹^2
  - 28/81 * (x+1)⁻¹^3 + 6/81 * (x+1)⁻¹^4
noncomputable def r2 (x : ℝ) : ℝ := 8/324 * (2*x+1)⁻¹^3 - 122/162 * (x+1)⁻¹^3
  + 84/81 * (x+1)⁻¹^4 - 24/81 * (x+1)⁻¹^5
noncomputable def r3 (x : ℝ) : ℝ := -48/324 * (2*x+1)⁻¹^4 + 366/162 * (x+1)⁻¹^4
  - 336/81 * (x+1)⁻¹^5 + 120/81 * (x+1)⁻¹^6

lemma dw {x : ℝ} (hx : -(1/6) < x) :
    HasDerivAt (fun y : ℝ => (2*y+1)⁻¹) (-2 * (2*x+1)⁻¹^2) x := by
  have : 2 * x + 1 ≠ 0 := by linarith
  have := (((hasDerivAt_id x).const_mul 2).add_const 1).inv this
  exact this.congr_deriv (by simp only [id]; field_simp)

lemma du {x : ℝ} (hx : -(1/6) < x) :
    HasDerivAt (fun y : ℝ => (y+1)⁻¹) (-1 * (x+1)⁻¹^2) x := by
  have : x + 1 ≠ 0 := by linarith
  have := ((hasDerivAt_id x).add_const 1).inv this
  exact this.congr_deriv (by simp only [id]; field_simp)

lemma dr0 {x : ℝ} (hx : -(1/6) < x) : HasDerivAt r0 (r1 x) x := by
  have := ((((dw hx).const_mul (1/324)).const_add (1/4)).sub ((du hx).const_mul (61/162))).add
    (((du hx).pow 2).const_mul (14/81)) |>.sub (((du hx).pow 3).const_mul (2/81))
  exact this.congr_deriv (by simp only [r1]; push_cast; ring)

lemma dr1 {x : ℝ} (hx : -(1/6) < x) : HasDerivAt r1 (r2 x) x := by
  have := (((((dw hx).pow 2).const_mul (-2/324)).add (((du hx).pow 2).const_mul (61/162))).sub
    (((du hx).pow 3).const_mul (28/81))).add (((du hx).pow 4).const_mul (6/81))
  exact this.congr_deriv (by simp only [r2]; push_cast; ring)

lemma dr2 {x : ℝ} (hx : -(1/6) < x) : HasDerivAt r2 (r3 x) x := by
  have := (((((dw hx).pow 3).const_mul (8/324)).sub (((du hx).pow 3).const_mul (122/162))).add
    (((du hx).pow 4).const_mul (84/81))).sub (((du hx).pow 5).const_mul (24/81))
  exact this.congr_deriv (by simp only [r3]; push_cast; ring)

lemma r0_eq {x : ℝ} (hx : -(1/6) < x) :
    r0 x = (3 * x + 1) ^ 2 * (3 * x + 2) ^ 2 / (162 * (x + 1) ^ 3 * (2 * x + 1)) := by
  have a1 : x + 1 ≠ 0 := by linarith
  have a2 : 2 * x + 1 ≠ 0 := by linarith
  rw [r0]; field_simp; ring

lemma rec0 {x : ℝ} (hx : -(1/6) < x) : h0 (x + 1) = r0 x * h0 x := by
  rw [h0_eq hx, h0_eq (by linarith : -(1/6) < x + 1)]
  have g3p : 0 < Gamma (3 * x + 1) := Gamma_pos_of_pos (by linarith)
  have g2p : 0 < Gamma (2 * x + 1) := Gamma_pos_of_pos (by linarith)
  have g1p : 0 < Gamma (x + 1) := Gamma_pos_of_pos (by linarith)
  have p : (0:ℝ) < (729:ℝ) ^ x := by positivity
  have a1 : x + 1 ≠ 0 := by linarith
  have a2 : 2 * x + 1 ≠ 0 := by linarith
  have a2' : 2 * x + 1 + 1 ≠ 0 := by linarith
  have a3 : 3 * x + 1 ≠ 0 := by linarith
  have a3' : 3 * x + 1 + 1 ≠ 0 := by linarith
  have a3'' : 3 * x + 1 + 1 + 1 ≠ 0 := by linarith
  have e3 : Gamma (3 * (x + 1) + 1) =
      (3 * x + 1 + 1 + 1) * ((3 * x + 1 + 1) * ((3 * x + 1) * Gamma (3 * x + 1))) := by
    rw [← Gamma_add_one a3, ← Gamma_add_one a3', ← Gamma_add_one a3'']; ring_nf
  have e2 : Gamma (2 * (x + 1) + 1) = (2 * x + 1 + 1) * ((2 * x + 1) * Gamma (2 * x + 1)) := by
    rw [← Gamma_add_one a2, ← Gamma_add_one a2']; ring_nf
  have e1 : Gamma (x + 1 + 1) = (x + 1) * Gamma (x + 1) := Gamma_add_one a1
  rw [e3, e2, e1, rpow_add (by norm_num), rpow_one, r0_eq hx]
  generalize Gamma (3 * x + 1) = G3 at *
  generalize Gamma (2 * x + 1) = G2 at *
  generalize Gamma (x + 1) = G1 at *
  generalize (729:ℝ) ^ x = p at *
  have a4 : 2 * x + 1 + 1 = 2 * (x + 1) := by ring
  have a5 : 3 * x + 1 + 1 + 1 = 3 * (x + 1) := by ring
  rw [a4, a5]
  field_simp
  ring

/-- Two functions that agree to the right of `-1/6` have the same derivatives there. -/
lemma deriv_unique {F G F' G' : ℝ → ℝ} (hFG : ∀ x, -(1/6) < x → F x = G x)
    (hF : ∀ x, -(1/6) < x → HasDerivAt F (F' x) x) (hG : ∀ x, -(1/6) < x → HasDerivAt G (G' x) x) :
    ∀ x, -(1/6) < x → F' x = G' x := by
  intro x hx
  refine (hF x hx).unique ((hG x hx).congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds hx] with y hy using hFG y hy

lemma shift {f f' : ℝ → ℝ} (hf : ∀ x, -(1/6) < x → HasDerivAt f (f' x) x) :
    ∀ x, -(1/6) < x → HasDerivAt (fun y => f (y + 1)) (f' (x + 1)) x := by
  intro x hx
  exact (hf (x + 1) (by linarith)).comp_add_const x 1

lemma rec1 : ∀ x, -(1/6) < x → h1 (x + 1) = r1 x * h0 x + r0 x * h1 x :=
  deriv_unique (fun _ hx => rec0 hx) (shift fun _ => dh0) (fun _ hx => (dr0 hx).mul (dh0 hx))

lemma rec2 : ∀ x, -(1/6) < x →
    h2 (x + 1) = (r2 x * h0 x + r1 x * h1 x) + (r1 x * h1 x + r0 x * h2 x) :=
  deriv_unique rec1 (shift fun _ => dh1)
    (fun _ hx => ((dr1 hx).mul (dh0 hx)).add ((dr0 hx).mul (dh1 hx)))

lemma rec3 : ∀ x, -(1/6) < x →
    h3 (x + 1) = ((r3 x * h0 x + r2 x * h1 x) + (r2 x * h1 x + r1 x * h2 x)) +
      ((r2 x * h1 x + r1 x * h2 x) + (r1 x * h2 x + r0 x * h3 x)) :=
  deriv_unique rec2 (shift fun _ => dh2)
    (fun _ hx => (((dr2 hx).mul (dh0 hx)).add ((dr1 hx).mul (dh1 hx))).add
      (((dr1 hx).mul (dh1 hx)).add ((dr0 hx).mul (dh2 hx))))

/-! ### The third derivative of `g₃` -/

noncomputable def q0 (x : ℝ) : ℝ := 27/2 * x + 9/4 - 1/4 * (2*x+1)⁻¹
noncomputable def q1 (x : ℝ) : ℝ := 27/2 + 1/2 * (2*x+1)⁻¹^2
noncomputable def q2 (x : ℝ) : ℝ := -2 * (2*x+1)⁻¹^3
noncomputable def q3 (x : ℝ) : ℝ := 12 * (2*x+1)⁻¹^4

lemma dq0 {x : ℝ} (hx : -(1/6) < x) : HasDerivAt q0 (q1 x) x := by
  have := (((hasDerivAt_id x).const_mul (27/2)).add_const (9/4)).sub ((dw hx).const_mul (1/4))
  exact this.congr_deriv (by simp only [q1]; ring)

lemma dq1 {x : ℝ} (hx : -(1/6) < x) : HasDerivAt q1 (q2 x) x := by
  have := (((dw hx).pow 2).const_mul (1/2)).const_add (27/2)
  exact this.congr_deriv (by simp only [q2]; push_cast; ring)

lemma dq2 {x : ℝ} (hx : -(1/6) < x) : HasDerivAt q2 (q3 x) x := by
  have := ((dw hx).pow 3).const_mul (-2)
  exact this.congr_deriv (by simp only [q3]; push_cast; ring)

lemma g3_eq {x : ℝ} (hx : -(1/6) < x) : g3 x = q0 x * h0 x := by
  have a2 : 2 * x + 1 ≠ 0 := by linarith
  have e : q0 x = (27 * x ^ 2 + 18 * x + 2) / (2 * x + 1) := by
    rw [q0]; field_simp; ring
  rw [h0_eq hx, e, g3, div_mul_div_comm]
  congr 1; ring

noncomputable def T (x : ℝ) : ℝ := q0 x * h3 x + 3 * (q1 x * h2 x) + 3 * (q2 x * h1 x) + q3 x * h0 x

lemma deriv_eq {F F' G : ℝ → ℝ} (hFG : ∀ x, -(1/6) < x → F x = G x)
    (hG : ∀ x, -(1/6) < x → HasDerivAt G (F' x) x) : ∀ x, -(1/6) < x → deriv F x = F' x := by
  intro x hx
  refine ((hG x hx).congr_of_eventuallyEq ?_).deriv
  filter_upwards [lt_mem_nhds hx] with y hy using hFG y hy

lemma iter3 : ∀ x, -(1/6) < x → iteratedDeriv 3 g3 x = T x := by
  have e1 := deriv_eq (fun _ hx => g3_eq hx) (fun _ hx => (dq0 hx).mul (dh0 hx))
  have e2 := deriv_eq e1
    (fun _ hx => ((dq1 hx).mul (dh0 hx)).add ((dq0 hx).mul (dh1 hx)))
  have e3 := deriv_eq e2
    (fun _ hx => (((dq2 hx).mul (dh0 hx)).add ((dq1 hx).mul (dh1 hx))).add
      (((dq1 hx).mul (dh1 hx)).add ((dq0 hx).mul (dh2 hx))))
  intro x hx
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  rw [e3 x hx, T]; ring

/-! ### Values at `0` -/

lemma P_zero : P0 0 = 0 ∧ P1 0 = 0 := by constructor <;> simp [P0, P1]

lemma P2_zero : P2 0 = π ^ 2 / 6 := by
  have h := hasSum_zeta_two
  have h' := (hasSum_nat_add_iff' 1).2 h
  rw [P2, ← sub_zero (π ^ 2 / 6)]
  simpa using h'.tsum_eq

noncomputable def Z : ℝ := ∑' n : ℕ, 1 / ((n:ℝ) + 1) ^ 3

lemma P3_zero : P3 0 = -2 * Z := by
  rw [P3, Z, ← tsum_mul_left]
  congr 1; ext n; rw [add_zero]; ring

lemma summable_cube : Summable (fun n : ℕ => 1 / ((n:ℝ) + 1) ^ 3) := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 3))
  simpa using this

lemma Z_lt : Z ≤ 1.2022 := by
  have key : ∀ n : ℕ, ∑ i ∈ range (n + 10), 1 / ((i:ℝ) + 1) ^ 3 ≤
      1.2022 - 1 / (2 * ((n:ℝ) + 10) * (n + 11)) := by
    intro n
    induction n with
    | zero => norm_num [sum_range_succ]
    | succ n ih =>
      rw [show n + 1 + 10 = (n + 10) + 1 by ring, sum_range_succ]
      have h0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have : 1 / ((((n + 10 : ℕ):ℝ)) + 1) ^ 3 ≤
          1 / (2 * ((n:ℝ) + 10) * (n + 11)) - 1 / (2 * ((n:ℝ) + 11) * (n + 12)) := by
        have e : 1 / (2 * ((n:ℝ) + 10) * (n + 11)) - 1 / (2 * ((n:ℝ) + 11) * (n + 12)) =
          1 / (((n:ℝ) + 10) * (n + 11) * (n + 12)) := by field_simp; ring
        rw [e]; push_cast
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      push_cast at *
      have e1 : (n:ℝ) + 1 + 10 = n + 11 := by ring
      have e2 : (n:ℝ) + 1 + 11 = n + 12 := by ring
      rw [e1, e2]
      linarith
  have ht := (tendsto_add_atTop_iff_nat 10).2 summable_cube.hasSum.tendsto_sum_nat
  refine le_of_tendsto' ht fun n => (key n).trans ?_
  have : 0 ≤ 1 / (2 * ((n:ℝ) + 10) * (n + 11)) := by positivity
  linarith

lemma Z_gt : 1.197 ≤ Z := by
  have := summable_cube.sum_le_tsum (range 10) (fun i _ => by positivity)
  refine le_trans ?_ this
  norm_num [sum_range_succ]

/-! ### An upper bound for `L_{-3}(2)` -/

lemma L3_term_bound (n : ℕ) : ‖(jacobiSym (n : ℤ) 3 : ℝ) / (n : ℝ) ^ 2‖ ≤ 1 / (n:ℝ) ^ 2 := by
  rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (n:ℝ))]
  gcongr
  rcases jacobiSym.trichotomy (n:ℤ) 3 with h | h | h <;> rw [h] <;> norm_num

lemma L3_le : L3 ≤ 0.7815 := by
  have hs : Summable (fun n : ℕ => (jacobiSym (n : ℤ) 3 : ℝ) / (n : ℝ) ^ 2) :=
    Summable.of_norm_bounded (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2)) L3_term_bound
  have j0 : ∀ m : ℕ, jacobiSym ((3 * m : ℕ) : ℤ) 3 = 0 := by
    intro m
    rw [jacobiSym.mod_left, show (((3 * m : ℕ) : ℤ) % ((3:ℕ):ℤ)) = 0 by push_cast; omega]
    decide +kernel
  have j1 : ∀ m : ℕ, jacobiSym ((3 * m + 1 : ℕ) : ℤ) 3 = 1 := by
    intro m
    rw [jacobiSym.mod_left, show (((3 * m + 1 : ℕ) : ℤ) % ((3:ℕ):ℤ)) = 1 by push_cast; omega]
    decide +kernel
  have j2 : ∀ m : ℕ, jacobiSym ((3 * m + 2 : ℕ) : ℤ) 3 = -1 := by
    intro m
    rw [jacobiSym.mod_left, show (((3 * m + 2 : ℕ) : ℤ) % ((3:ℕ):ℤ)) = 2 by push_cast; omega]
    decide +kernel
  have step : ∀ m : ℕ, ∑ n ∈ range (3 * (m + 1)), (jacobiSym (n : ℤ) 3 : ℝ) / (n : ℝ) ^ 2 =
      ∑ n ∈ range (3 * m), (jacobiSym (n : ℤ) 3 : ℝ) / (n : ℝ) ^ 2 +
        (1 / (3 * (m:ℝ) + 1) ^ 2 - 1 / (3 * (m:ℝ) + 2) ^ 2) := by
    intro m
    rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ, show 3 * m + 1 + 1 = 3 * m + 2 by ring, j0, j1, j2]
    push_cast; ring
  have key : ∀ n : ℕ, ∑ i ∈ range (3 * (n + 6)), (jacobiSym (i : ℤ) 3 : ℝ) / (i : ℝ) ^ 2 ≤
      0.7815 - 1 / (27 * ((n:ℝ) + 6) ^ 2) := by
    intro n
    induction n with
    | zero =>
      rw [step, step, step, step, step, step]
      norm_num
    | succ n ih =>
      rw [show n + 1 + 6 = (n + 6) + 1 by ring, step]
      have h0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have : 1 / (3 * ((n + 6 : ℕ):ℝ) + 1) ^ 2 - 1 / (3 * ((n + 6 : ℕ):ℝ) + 2) ^ 2 ≤
          1 / (27 * ((n:ℝ) + 6) ^ 2) - 1 / (27 * ((n:ℝ) + 7) ^ 2) := by
        push_cast
        set y := (n:ℝ) + 6 with hy
        have hy0 : 0 < y := by linarith
        rw [show (n:ℝ) + 7 = y + 1 by rw [hy]; ring]
        have e1 : 1 / (3 * y + 1) ^ 2 - 1 / (3 * y + 2) ^ 2 =
          (2 * y + 1) * 3 / ((3 * y + 1) * (3 * y + 2)) ^ 2 := by field_simp; ring
        have e2 : 1 / (27 * y ^ 2) - 1 / (27 * (y + 1) ^ 2) =
          (2 * y + 1) * 3 / (9 * y * (y + 1)) ^ 2 := by field_simp; ring
        rw [e1, e2]
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        apply pow_le_pow_left₀ (by positivity)
        nlinarith
      push_cast at *
      have e1 : (n:ℝ) + 1 + 6 = n + 7 := by ring
      rw [e1]
      linarith
  have ht := hs.hasSum.tendsto_sum_nat
  have hm : Tendsto (fun n : ℕ => 3 * (n + 6)) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
  refine le_of_tendsto' (ht.comp hm) fun n => (key n).trans ?_
  have : 0 ≤ 1 / (27 * ((n:ℝ) + 6) ^ 2) := by positivity
  linarith

/-! ### Numerical bounds -/

lemma init : h0 0 = 1 ∧ h1 0 = -(6 * log 3) ∧ h2 0 = (6 * log 3) ^ 2 + 10 * (π ^ 2 / 6) ∧
    h3 0 = -((6 * log 3) ^ 3 + 3 * (6 * log 3) * (10 * (π ^ 2 / 6)) + 84 * Z) := by
  have eH : h0 0 = 1 := by simp [h0, H, P_zero.1]
  have eA : A 0 = -(6 * log 3) := by simp [A, P_zero.2]
  have eB : B 0 = 10 * (π ^ 2 / 6) := by simp only [B, mul_zero, P2_zero]; ring
  have eC : C 0 = -84 * Z := by simp only [C, mul_zero, P3_zero]; ring
  refine ⟨eH, ?_, ?_, ?_⟩
  · rw [h1, eH, eA]; ring
  · rw [h2, h1, eH, eA, eB]; ring
  · rw [h3, h2, h1, eH, eA, eB, eC]; ring

lemma init_bounds : h0 0 = 1 ∧ (-6.59168 ≤ h1 0 ∧ h1 0 ≤ -6.59167) ∧
    (59.899 ≤ h2 0 ∧ h2 0 ≤ 59.901) ∧ (-712.71 ≤ h3 0 ∧ h3 0 ≤ -712.2) := by
  obtain ⟨e0, e1, e2, e3⟩ := init
  have l1 := Real.log_three_gt_d9
  have l2 := Real.log_three_lt_d9
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have z1 := Z_gt
  have z2 := Z_lt
  set l := 6 * log 3 with hl
  have l1' : 6.59167 ≤ l := by linarith
  have l2' : l ≤ 6.591674 := by linarith
  have l3 : 6.591673 ≤ l := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = 10 * (π ^ 2 / 6) := ⟨_, rfl⟩
  have t1 : 16.4493 ≤ t := by rw [ht]; nlinarith
  have t2 : t ≤ 16.4494 := by rw [ht]; nlinarith
  rw [← ht] at e2 e3
  have s1 : 6.591673 ^ 2 ≤ l ^ 2 := by gcongr
  have s2 : l ^ 2 ≤ 6.591674 ^ 2 := by gcongr
  have c1 : 6.591673 ^ 3 ≤ l ^ 3 := by gcongr
  have c2 : l ^ 3 ≤ 6.591674 ^ 3 := by gcongr
  have m1 : 6.591673 * 16.4493 ≤ l * t := by gcongr
  have m2 : l * t ≤ 6.591674 * 16.4494 := by gcongr
  rw [e1, e2, e3]
  refine ⟨e0, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num at * <;> linarith

lemma rk (k : ℕ) : h0 ((k + 1 : ℕ) : ℝ) = r0 k * h0 k ∧
    h1 ((k + 1 : ℕ) : ℝ) = r1 k * h0 k + r0 k * h1 k ∧
    h2 ((k + 1 : ℕ) : ℝ) = r2 k * h0 k + 2 * (r1 k * h1 k) + r0 k * h2 k ∧
    h3 ((k + 1 : ℕ) : ℝ) =
      r3 k * h0 k + 3 * (r2 k * h1 k) + 3 * (r1 k * h2 k) + r0 k * h3 k := by
  have hk : -(1/6) < (k:ℝ) := by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith
  push_cast
  refine ⟨rec0 hk, rec1 _ hk, ?_, ?_⟩
  · rw [rec2 _ hk]; ring
  · rw [rec3 _ hk]; ring

lemma start : 1139 ≤ T 0 + T 1 + T 2 ∧
    |h0 3| ≤ 0.01 * (1/3) ^ 3 ∧ |h1 3| ≤ 0.02 * (1/3) ^ 3 ∧ |h2 3| ≤ 0.04 * (1/3) ^ 3 ∧
    |h3 3| ≤ 0.08 * (1/3) ^ 3 := by
  obtain ⟨a0, ⟨b0, b0'⟩, ⟨c0, c0'⟩, ⟨d0, d0'⟩⟩ := init_bounds
  obtain ⟨a1, b1, c1, d1⟩ := rk 0
  obtain ⟨a2, b2, c2, d2⟩ := rk 1
  obtain ⟨a3, b3, c3, d3⟩ := rk 2
  norm_num [r0, r1, r2, r3] at a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3
  rw [a0] at a1 b1 c1 d1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [T, q0, q1, q2, q3]
    linarith
  all_goals
    rw [abs_le]
    constructor <;> norm_num <;> linarith

lemma r_bounds (k : ℕ) (hk : 3 ≤ k) : |r0 k| ≤ 1/4 ∧ |r1 k| ≤ 0.03 ∧ |r2 k| ≤ 0.013 ∧
    |r3 k| ≤ 0.01 := by
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have u0 : 0 < ((k:ℝ) + 1)⁻¹ := by positivity
  have w0 : 0 < (2 * (k:ℝ) + 1)⁻¹ := by positivity
  have u1 : ((k:ℝ) + 1)⁻¹ ≤ 1/4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; linarith
  have w1 : (2 * (k:ℝ) + 1)⁻¹ ≤ 1/7 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; linarith
  have wu : (2 * (k:ℝ) + 1)⁻¹ ≤ ((k:ℝ) + 1)⁻¹ := by gcongr; linarith
  rw [r0, r1, r2, r3]
  generalize ((k:ℝ) + 1)⁻¹ = u at *
  generalize (2 * (k:ℝ) + 1)⁻¹ = w at *
  have pu : ∀ n : ℕ, 0 ≤ u ^ n ∧ u ^ n ≤ (1/4) ^ n := fun n => ⟨by positivity, by gcongr⟩
  have pw : ∀ n : ℕ, 0 ≤ w ^ n ∧ w ^ n ≤ (1/7) ^ n := fun n => ⟨by positivity, by gcongr⟩
  have hu2 : u ^ 2 ≤ 1/4 * u := by nlinarith
  obtain ⟨u2, u2'⟩ := pu 2
  obtain ⟨u3, u3'⟩ := pu 3
  obtain ⟨u4, u4'⟩ := pu 4
  obtain ⟨u5, u5'⟩ := pu 5
  obtain ⟨u6, u6'⟩ := pu 6
  obtain ⟨w2, w2'⟩ := pw 2
  obtain ⟨w3, w3'⟩ := pw 3
  obtain ⟨w4, w4'⟩ := pw 4
  norm_num at u2' u3' u4' u5' u6' w2' w3' w4'
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> norm_num <;> linarith

lemma decay (n : ℕ) : |h0 ((n + 3 : ℕ) : ℝ)| ≤ 0.01 * (1/3) ^ (n + 3) ∧
    |h1 ((n + 3 : ℕ) : ℝ)| ≤ 0.02 * (1/3) ^ (n + 3) ∧
    |h2 ((n + 3 : ℕ) : ℝ)| ≤ 0.04 * (1/3) ^ (n + 3) ∧
    |h3 ((n + 3 : ℕ) : ℝ)| ≤ 0.08 * (1/3) ^ (n + 3) := by
  induction n with
  | zero => simpa using start.2
  | succ n ih =>
    obtain ⟨a, b, c, d⟩ := ih
    obtain ⟨ra, rb, rc, rd⟩ := r_bounds (n + 3) (by omega)
    obtain ⟨ea, eb, ec, ed⟩ := rk (n + 3)
    rw [show n + 1 + 3 = n + 3 + 1 by ring, ea, eb, ec, ed, pow_succ]
    have hp : (0:ℝ) < (1/3) ^ (n + 3) := by positivity
    generalize ((1:ℝ)/3) ^ (n + 3) = p at *
    have mb : ∀ {x y X Y : ℝ}, |x| ≤ X → |y| ≤ Y → -(X * Y) ≤ x * y ∧ x * y ≤ X * Y := by
      intro x y X Y hx hy
      rw [← abs_le, abs_mul]
      exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
    have m00 := mb ra a
    have m10 := mb rb a
    have m20 := mb rc a
    have m30 := mb rd a
    have m01 := mb ra b
    have m11 := mb rb b
    have m21 := mb rc b
    have m02 := mb ra c
    have m12 := mb rb c
    have m03 := mb ra d
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> norm_num at * <;> linarith

lemma T_lower (n : ℕ) : -(1.08 * (n:ℝ) + 5.5) * (1/3) ^ (n + 3) ≤ T ((n + 3 : ℕ) : ℝ) := by
  obtain ⟨a, b, c, d⟩ := decay n
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have w0 : 0 < (2 * ((n + 3 : ℕ) : ℝ) + 1)⁻¹ := by positivity
  have w1 : (2 * ((n + 3 : ℕ) : ℝ) + 1)⁻¹ ≤ 1/7 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; push_cast; norm_num; linarith
  rw [T, q0, q1, q2, q3]
  have hp : (0:ℝ) < (1/3) ^ (n + 3) := by positivity
  generalize h0 ((n + 3 : ℕ) : ℝ) = a0 at *
  generalize h1 ((n + 3 : ℕ) : ℝ) = b0 at *
  generalize h2 ((n + 3 : ℕ) : ℝ) = c0 at *
  generalize h3 ((n + 3 : ℕ) : ℝ) = d0 at *
  generalize (2 * ((n + 3 : ℕ) : ℝ) + 1)⁻¹ = w at *
  generalize ((1:ℝ)/3) ^ (n + 3) = p at *
  push_cast
  have mb : ∀ {x y X Y : ℝ}, |x| ≤ X → |y| ≤ Y → -(X * Y) ≤ x * y := by
    intro x y X Y hx hy
    refine (abs_le.1 ?_).1
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have w2 : w ^ 2 ≤ (1/7) ^ 2 := by gcongr
  have w3 : w ^ 3 ≤ (1/7) ^ 3 := by gcongr
  have w4 : w ^ 4 ≤ (1/7) ^ 4 := by gcongr
  have w2' : 0 ≤ w ^ 2 := by positivity
  have w3' : 0 ≤ w ^ 3 := by positivity
  have w4' : 0 ≤ w ^ 4 := by positivity
  norm_num at w2 w3 w4
  have Q0 : |27/2 * ((n:ℝ) + 3) + 9/4 - 1/4 * w| ≤ 27/2 * n + 42.75 := by
    rw [abs_le]; constructor <;> norm_num <;> linarith
  have Q1 : |27/2 + 1/2 * w ^ 2| ≤ 13.6 := by
    rw [abs_le]; constructor <;> norm_num <;> linarith
  have Q2 : |-2 * w ^ 3| ≤ 0.01 := by
    rw [abs_le]; constructor <;> norm_num <;> linarith
  have Q3 : |12 * w ^ 4| ≤ 0.01 := by
    rw [abs_le]; constructor <;> norm_num <;> linarith
  have m0 := mb Q0 d
  have m1 := mb Q1 c
  have m2 := mb Q2 b
  have m3 := mb Q3 a
  have hnp : 0 ≤ (n:ℝ) * p := by positivity
  norm_num at *
  nlinarith

lemma partial_lower (n : ℕ) : 1138 + (2 * (n:ℝ) + 10) * (1/3) ^ (n + 3) ≤
    ∑ k ∈ range (n + 3), iteratedDeriv 3 g3 (k : ℝ) := by
  have hT : ∀ k : ℕ, iteratedDeriv 3 g3 (k : ℝ) = T k := fun k =>
    iter3 k (by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  simp only [hT]
  induction n with
  | zero =>
    have := start.1
    simp only [zero_add, sum_range_succ, sum_range_zero]
    norm_num
    linarith
  | succ n ih =>
    rw [show n + 1 + 3 = n + 3 + 1 by ring, sum_range_succ, pow_succ]
    have := T_lower n
    have hp : (0:ℝ) < (1/3) ^ (n + 3) := by positivity
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    generalize ((1:ℝ)/3) ^ (n + 3) = p at *
    have hnp : 0 ≤ (n:ℝ) * p := by positivity
    push_cast at *
    norm_num at *
    nlinarith

/-- The printed value `1456 L_{-3}(2)` of the third sum is too small: all partial sums with at
least three terms exceed `1138`, while `1456 L_{-3}(2) < 1137.9`. -/
theorem solution : ¬ Statement := by
  rintro ⟨-, -, h⟩
  have h' := (tendsto_add_atTop_iff_nat 3).2 h
  have := ge_of_tendsto' h' (b := 1138) fun n => by
    refine le_trans ?_ (partial_lower n)
    have : 0 ≤ (2 * (n:ℝ) + 10) * (1/3) ^ (n + 3) := by positivity
    linarith
  have := L3_le
  norm_num at *
  linarith

end Swarm
