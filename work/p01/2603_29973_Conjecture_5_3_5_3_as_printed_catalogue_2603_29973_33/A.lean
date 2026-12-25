import Mathlib

namespace Swarm
open Real Filter Topology Finset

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
    convert this using 1
    simp only [id]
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
  · simpa using (summable_zero : Summable (fun _ : ℕ => (0:ℝ)))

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
  · simpa using (summable_zero : Summable (fun _ : ℕ => (0:ℝ)))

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

end Swarm
