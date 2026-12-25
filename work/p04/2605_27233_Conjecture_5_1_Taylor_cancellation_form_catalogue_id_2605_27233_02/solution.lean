import Mathlib

namespace Swarm

open Polynomial Filter

/-- Conjecture 5.1 (Taylor-cancellation form) of arXiv:2605.27233 ("Inhomogeneous Approximation
by Sums of Roots"): for every `d ≥ 2` and `k ≥ 1` there exist positive integers `A i`, integers
`u i`, `v i` and a nonzero real `λ` such that, for infinitely many integers `M`,
`∑ A i ((M + u i)^d + v i)^(1/d) = L(M) + λ M^(-(dk-1)) + O(M^(-dk))`,
where `L(M) = α M + β` is an integer-valued linear polynomial.
The asymptotic expansion is in the regime `M → +∞`, so `M` ranges over natural numbers;
"`= ... + O(M^(-dk))` for infinitely many `M`" means: for some constant `C` the error is at most
`C / M^(dk)` for infinitely many `M`. -/
def Statement : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ k : ℕ, 1 ≤ k →
    ∃ (A : Fin k → ℕ) (u v : Fin k → ℤ) (lam : ℝ), (∀ i, 0 < A i) ∧ lam ≠ 0 ∧
      ∃ α β : ℝ, (∀ m : ℤ, ∃ n : ℤ, α * m + β = n) ∧
        ∃ C : ℝ, Set.Infinite {M : ℕ |
          |∑ i, (A i : ℝ) * (((M : ℝ) + u i) ^ d + v i) ^ (1 / (d : ℝ))
              - (α * M + β) - lam / (M : ℝ) ^ (d * k - 1)| ≤ C / (M : ℝ) ^ (d * k)}

/-- The truncated expansion of `((M+u)^3+v)^(1/3)` in powers of `1/M`, up to `M^(-5)`. -/
noncomputable def Pexp (u v M : ℝ) : ℝ :=
  M + u + v / 3 * (1 / M ^ 2 - 2 * u / M ^ 3 + 3 * u ^ 2 / M ^ 4 - 4 * u ^ 3 / M ^ 5)
    - v ^ 2 / 9 / M ^ 5

lemma abs_sub_le_add (a b : ℝ) : |a - b| ≤ |a| + |b| :=
  abs_le.mpr ⟨by linarith [neg_abs_le a, le_abs_self b], by linarith [le_abs_self a, neg_abs_le b]⟩

lemma cube_rpow (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / (3 : ℝ))) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

lemma rpow_cube (t : ℝ) (ht : 0 ≤ t) : (t ^ 3) ^ (1 / (3 : ℝ)) = t := by
  rw [← Real.rpow_natCast t 3, ← Real.rpow_mul ht]; norm_num

lemma abs_sub_le_cube (y q : ℝ) (hq : 2 ≤ q) : |y - q| ≤ |y ^ 3 - q ^ 3| := by
  have h1 : 1 ≤ y ^ 2 + y * q + q ^ 2 := by nlinarith [sq_nonneg (y + q / 2)]
  rw [show y ^ 3 - q ^ 3 = (y - q) * (y ^ 2 + y * q + q ^ 2) by ring, abs_mul,
    abs_of_pos (by linarith : (0 : ℝ) < y ^ 2 + y * q + q ^ 2)]
  nlinarith [abs_nonneg (y - q)]

lemma bound_a (t v B : ℝ) (hB : B = |v| / 3 + v ^ 2 / 9) (ht : 2 + B + |v| ≤ t) :
    |(t ^ 3 + v) ^ (1 / (3 : ℝ)) - (t + v / (3 * t ^ 2) - v ^ 2 / (9 * t ^ 5))|
      ≤ (2 * |v| ^ 3 / 9 + v ^ 4 / 27 + B ^ 3) / t ^ 6 := by
  have hBnn : 0 ≤ B := by rw [hB]; positivity
  have hv := abs_nonneg v
  have ht1 : 1 ≤ t := by linarith
  have htpos : 0 < t := by linarith
  have ht3 : t ≤ t ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left ht1 htpos.le, mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) ht1) htpos.le]
  have hx : 0 ≤ t ^ 3 + v := by linarith [neg_abs_le v]
  have hy := cube_rpow (t ^ 3 + v) hx
  have ht2' : (1 : ℝ) ≤ t ^ 2 := one_le_pow₀ ht1
  have ht3' : (1 : ℝ) ≤ t ^ 3 := one_le_pow₀ ht1
  have ht5' : (1 : ℝ) ≤ t ^ 5 := one_le_pow₀ ht1
  have hd1 : |v / (3 * t ^ 2)| ≤ |v| / 3 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * t ^ 2)]
    exact div_le_div_of_nonneg_left hv (by norm_num) (by linarith)
  have hd2 : |v ^ 2 / (9 * t ^ 5)| ≤ v ^ 2 / 9 := by
    rw [abs_div, abs_of_nonneg (sq_nonneg v), abs_of_pos (by positivity : (0 : ℝ) < 9 * t ^ 5)]
    exact div_le_div_of_nonneg_left (sq_nonneg v) (by norm_num) (by linarith)
  have hδ : |v / (3 * t ^ 2) - v ^ 2 / (9 * t ^ 5)| ≤ B := by
    rw [hB]; linarith [abs_sub_le_add (v / (3 * t ^ 2)) (v ^ 2 / (9 * t ^ 5))]
  have hq : 2 ≤ t + v / (3 * t ^ 2) - v ^ 2 / (9 * t ^ 5) := by
    have := neg_abs_le (v / (3 * t ^ 2) - v ^ 2 / (9 * t ^ 5)); linarith
  have hc1 : |v / 3| = |v| / 3 := by rw [abs_div]; norm_num
  have hc2 : |v ^ 2 / (9 * t ^ 3)| ≤ v ^ 2 / 9 := by
    rw [abs_div, abs_of_nonneg (sq_nonneg v), abs_of_pos (by positivity : (0 : ℝ) < 9 * t ^ 3)]
    exact div_le_div_of_nonneg_left (sq_nonneg v) (by norm_num) (by linarith)
  have hc : |v / 3 - v ^ 2 / (9 * t ^ 3)| ≤ B := by
    rw [hB]; linarith [abs_sub_le_add (v / 3) (v ^ 2 / (9 * t ^ 3))]
  have hn1 : |2 * v ^ 3 / 9| = 2 * |v| ^ 3 / 9 := by
    rw [abs_div, abs_mul, abs_pow]; norm_num
  have hn2 : |v ^ 4 / (27 * t ^ 3)| ≤ v ^ 4 / 27 := by
    rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ v ^ 4),
      abs_of_pos (by positivity : (0 : ℝ) < 27 * t ^ 3)]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have hn3 : |(v / 3 - v ^ 2 / (9 * t ^ 3)) ^ 3| ≤ B ^ 3 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hc 3
  have hnum : |2 * v ^ 3 / 9 - v ^ 4 / (27 * t ^ 3) - (v / 3 - v ^ 2 / (9 * t ^ 3)) ^ 3|
      ≤ 2 * |v| ^ 3 / 9 + v ^ 4 / 27 + B ^ 3 := by
    have e1 := abs_sub_le_add (2 * v ^ 3 / 9 - v ^ 4 / (27 * t ^ 3))
      ((v / 3 - v ^ 2 / (9 * t ^ 3)) ^ 3)
    have e2 := abs_sub_le_add (2 * v ^ 3 / 9) (v ^ 4 / (27 * t ^ 3))
    linarith
  have hid : (t ^ 3 + v) - (t + v / (3 * t ^ 2) - v ^ 2 / (9 * t ^ 5)) ^ 3
      = (2 * v ^ 3 / 9 - v ^ 4 / (27 * t ^ 3) - (v / 3 - v ^ 2 / (9 * t ^ 3)) ^ 3) / t ^ 6 := by
    field_simp; ring
  calc _ ≤ |((t ^ 3 + v) ^ (1 / (3 : ℝ))) ^ 3 - (t + v / (3 * t ^ 2) - v ^ 2 / (9 * t ^ 5)) ^ 3| :=
        abs_sub_le_cube _ _ hq
    _ = |2 * v ^ 3 / 9 - v ^ 4 / (27 * t ^ 3) - (v / 3 - v ^ 2 / (9 * t ^ 3)) ^ 3| / t ^ 6 := by
        rw [hy, hid, abs_div, abs_of_pos (by positivity : (0 : ℝ) < t ^ 6)]
    _ ≤ _ := by gcongr

lemma bound_b (u v M t : ℝ) (htdef : t = M + u) (hM : 1 ≤ M) (hu : 2 * |u| ≤ M) :
    |t + v / (3 * t ^ 2) - v ^ 2 / (9 * t ^ 5) - Pexp u v M|
      ≤ (|v| / 3 * (28 * u ^ 4) + v ^ 2 / 9 * (2560 * |u|)) / M ^ 6 := by
  have hMpos : 0 < M := by linarith
  have htM : M ≤ 2 * t := by rw [htdef]; linarith [neg_abs_le u]
  have htM' : t ≤ 2 * M := by rw [htdef]; linarith [le_abs_self u]
  have htpos : 0 < t := by linarith
  have ht0 : M + u ≠ 0 := by rw [← htdef]; exact htpos.ne'
  have hM0 : M ≠ 0 := hMpos.ne'
  have hD2 : 1 / t ^ 2 - (1 / M ^ 2 - 2 * u / M ^ 3 + 3 * u ^ 2 / M ^ 4 - 4 * u ^ 3 / M ^ 5)
      = u ^ 4 * (5 * M + 4 * u) / (M ^ 5 * t ^ 2) := by
    rw [htdef]; field_simp; ring
  have hD5 : 1 / t ^ 5 - 1 / M ^ 5
      = -u * (M ^ 4 + M ^ 3 * t + M ^ 2 * t ^ 2 + M * t ^ 3 + t ^ 4) / (M ^ 5 * t ^ 5) := by
    rw [htdef]; field_simp; ring
  have hsplit : t + v / (3 * t ^ 2) - v ^ 2 / (9 * t ^ 5) - Pexp u v M
      = v / 3 * (1 / t ^ 2 - (1 / M ^ 2 - 2 * u / M ^ 3 + 3 * u ^ 2 / M ^ 4 - 4 * u ^ 3 / M ^ 5))
        - v ^ 2 / 9 * (1 / t ^ 5 - 1 / M ^ 5) := by
    unfold Pexp
    have htMu : t - M - u = 0 := by rw [htdef]; ring
    linear_combination htMu
  have hB2 : |u ^ 4 * (5 * M + 4 * u) / (M ^ 5 * t ^ 2)| ≤ 28 * u ^ 4 / M ^ 6 := by
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ u ^ 4),
      abs_of_pos (by positivity : (0 : ℝ) < M ^ 5 * t ^ 2),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : |5 * M + 4 * u| ≤ 7 * M :=
      abs_le.mpr ⟨by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩
    have h2 : M ^ 2 ≤ 4 * t ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ u ^ 4 * M ^ 6),
      mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 7 * u ^ 4 * M ^ 5)]
  have hB5 : |-u * (M ^ 4 + M ^ 3 * t + M ^ 2 * t ^ 2 + M * t ^ 3 + t ^ 4) / (M ^ 5 * t ^ 5)|
      ≤ 2560 * |u| / M ^ 6 := by
    rw [abs_div, abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < M ^ 4 + M ^ 3 * t + M ^ 2 * t ^ 2 + M * t ^ 3 + t ^ 4),
      abs_of_pos (by positivity : (0 : ℝ) < M ^ 5 * t ^ 5),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have p2 := pow_le_pow_left₀ htpos.le htM' 2
    have p3 := pow_le_pow_left₀ htpos.le htM' 3
    have p4 := pow_le_pow_left₀ htpos.le htM' 4
    have hS : M ^ 4 + M ^ 3 * t + M ^ 2 * t ^ 2 + M * t ^ 3 + t ^ 4 ≤ 80 * M ^ 4 := by
      nlinarith [mul_le_mul_of_nonneg_left htM' (by positivity : (0 : ℝ) ≤ M ^ 3),
        mul_le_mul_of_nonneg_left p2 (by positivity : (0 : ℝ) ≤ M ^ 2),
        mul_le_mul_of_nonneg_left p3 (by positivity : (0 : ℝ) ≤ M)]
    have hM5 : M ^ 5 ≤ 32 * t ^ 5 := by
      have := pow_le_pow_left₀ hMpos.le htM 5
      linarith [show (2 * t) ^ 5 = 32 * t ^ 5 by ring]
    have hu0 := abs_nonneg u
    nlinarith [mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ |u| * M ^ 6),
      mul_le_mul_of_nonneg_left hM5 (by positivity : (0 : ℝ) ≤ 80 * |u| * M ^ 5)]
  rw [hsplit, hD2, hD5]
  calc _ ≤ |v / 3 * (u ^ 4 * (5 * M + 4 * u) / (M ^ 5 * t ^ 2))|
        + |v ^ 2 / 9 * (-u * (M ^ 4 + M ^ 3 * t + M ^ 2 * t ^ 2 + M * t ^ 3 + t ^ 4)
          / (M ^ 5 * t ^ 5))| := abs_sub_le_add _ _
    _ = |v| / 3 * |u ^ 4 * (5 * M + 4 * u) / (M ^ 5 * t ^ 2)|
        + v ^ 2 / 9 * |-u * (M ^ 4 + M ^ 3 * t + M ^ 2 * t ^ 2 + M * t ^ 3 + t ^ 4)
          / (M ^ 5 * t ^ 5)| := by
        have q1 : |v / 3| = |v| / 3 := by rw [abs_div]; norm_num
        have q2 : |v ^ 2 / 9| = v ^ 2 / 9 := abs_of_nonneg (by positivity)
        rw [abs_mul, abs_mul, q1, q2]
    _ ≤ |v| / 3 * (28 * u ^ 4 / M ^ 6) + v ^ 2 / 9 * (2560 * |u| / M ^ 6) := by
        gcongr
    _ = _ := by ring

lemma term_expansion (u v : ℝ) : ∃ K R : ℝ, 1 ≤ R ∧ ∀ M : ℝ, R ≤ M →
    2 * |u| ≤ M ∧ |((M + u) ^ 3 + v) ^ (1 / (3 : ℝ)) - Pexp u v M| ≤ K / M ^ 6 := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = |v| / 3 + v ^ 2 / 9 := ⟨_, rfl⟩
  have hBnn : 0 ≤ B := by rw [hB]; positivity
  have hu := abs_nonneg u
  have hv := abs_nonneg v
  refine ⟨64 * (2 * |v| ^ 3 / 9 + v ^ 4 / 27 + B ^ 3)
      + (|v| / 3 * (28 * u ^ 4) + v ^ 2 / 9 * (2560 * |u|)),
    2 * (2 + B + |v| + |u|), by linarith, ?_⟩
  intro M hM
  have hM1 : 1 ≤ M := by linarith
  have hMpos : 0 < M := by linarith
  have hu2 : 2 * |u| ≤ M := by linarith
  refine ⟨hu2, ?_⟩
  have ht1 : 2 + B + |v| ≤ M + u := by linarith [neg_abs_le u]
  have htM : M ≤ 2 * (M + u) := by linarith [neg_abs_le u]
  have htpos : 0 < M + u := by linarith
  have ha := bound_a (M + u) v B hB ht1
  have hK1 : 0 ≤ 2 * |v| ^ 3 / 9 + v ^ 4 / 27 + B ^ 3 := by positivity
  have ha' : (2 * |v| ^ 3 / 9 + v ^ 4 / 27 + B ^ 3) / (M + u) ^ 6
      ≤ 64 * (2 * |v| ^ 3 / 9 + v ^ 4 / 27 + B ^ 3) / M ^ 6 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : M ^ 6 ≤ (2 * (M + u)) ^ 6 := pow_le_pow_left₀ hMpos.le htM 6
    have h64 : (2 * (M + u)) ^ 6 = 64 * (M + u) ^ 6 := by ring
    nlinarith [mul_le_mul_of_nonneg_left this hK1]
  have hb := bound_b u v M (M + u) rfl hM1 hu2
  calc _ ≤ |((M + u) ^ 3 + v) ^ (1 / (3 : ℝ))
          - ((M + u) + v / (3 * (M + u) ^ 2) - v ^ 2 / (9 * (M + u) ^ 5))|
        + |(M + u) + v / (3 * (M + u) ^ 2) - v ^ 2 / (9 * (M + u) ^ 5) - Pexp u v M| :=
        abs_sub_le _ _ _
    _ ≤ 64 * (2 * |v| ^ 3 / 9 + v ^ 4 / 27 + B ^ 3) / M ^ 6
        + (|v| / 3 * (28 * u ^ 4) + v ^ 2 / 9 * (2560 * |u|)) / M ^ 6 := by
        linarith
    _ = _ := by ring

/-- A real polynomial with `|P(M)| ≤ K / M` for infinitely many natural numbers `M` is zero. -/
lemma poly_eq_zero_of_bound (P : ℝ[X]) (S : Set ℕ) (hS : S.Infinite) (K : ℝ)
    (h : ∀ M ∈ S, |P.eval (M : ℝ)| ≤ K / M) : P = 0 := by
  by_contra hP
  obtain ⟨c, hc, X, hX⟩ : ∃ c : ℝ, 0 < c ∧ ∃ X : ℝ, ∀ x ≥ X, c ≤ |P.eval x| := by
    by_cases hd : P.degree ≤ 0
    · have hPc := eq_C_of_degree_le_zero hd
      refine ⟨|P.coeff 0|, ?_, 0, fun x _ => ?_⟩
      · rw [abs_pos]; intro h0; apply hP; rw [hPc, h0, C_0]
      · rw [hPc, eval_C, coeff_C_zero]
    · have ht := P.abs_tendsto_atTop (not_le.mp hd)
      obtain ⟨X, hX⟩ := eventually_atTop.mp (tendsto_atTop.mp ht 1)
      exact ⟨1, one_pos, X, hX⟩
  obtain ⟨M, hMS, hMgt⟩ := hS.exists_gt (⌈max X (|K| / c)⌉₊ + 1)
  have hM1 : max X (|K| / c) < (M : ℝ) := by
    have h1 := Nat.le_ceil (max X (|K| / c))
    have h2 : ((⌈max X (|K| / c)⌉₊ + 1 : ℕ) : ℝ) < M := by exact_mod_cast hMgt
    push_cast at h2
    linarith
  have hMpos : (0 : ℝ) < M := by
    have := le_max_right X (|K| / c)
    have : 0 ≤ |K| / c := by positivity
    linarith
  have h1 := h M hMS
  have h2 := hX M (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hM1))
  have h3 : |K| / c < M := lt_of_le_of_lt (le_max_right _ _) hM1
  rw [div_lt_iff₀ hc] at h3
  have h4 : K / M ≤ |K| / M := by gcongr; exact le_abs_self K
  have h5 : |K| / M < c := by rw [div_lt_iff₀ hMpos]; linarith
  linarith

lemma coeffs_zero (c1 c0 e2 e3 e4 e5 K : ℝ) (S : Set ℕ) (hS : S.Infinite)
    (h : ∀ M ∈ S, 1 ≤ (M : ℝ) ∧
      |c1 * M + c0 + e2 / (M : ℝ) ^ 2 + e3 / (M : ℝ) ^ 3 + e4 / (M : ℝ) ^ 4 + e5 / (M : ℝ) ^ 5|
        ≤ K / (M : ℝ) ^ 6) :
    c1 = 0 ∧ c0 = 0 ∧ e2 = 0 ∧ e3 = 0 ∧ e4 = 0 ∧ e5 = 0 := by
  have hP : C c1 * X ^ 6 + C c0 * X ^ 5 + C e2 * X ^ 3 + C e3 * X ^ 2 + C e4 * X + C e5 = 0 := by
    apply poly_eq_zero_of_bound _ S hS K
    intro M hM
    obtain ⟨hM1, hb⟩ := h M hM
    have hMpos : (0 : ℝ) < M := by linarith
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    rw [show c1 * (M : ℝ) ^ 6 + c0 * (M : ℝ) ^ 5 + e2 * (M : ℝ) ^ 3 + e3 * (M : ℝ) ^ 2
        + e4 * (M : ℝ) + e5
        = (M : ℝ) ^ 5 * (c1 * M + c0 + e2 / (M : ℝ) ^ 2 + e3 / (M : ℝ) ^ 3 + e4 / (M : ℝ) ^ 4
          + e5 / (M : ℝ) ^ 5) by field_simp <;> ring,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (M : ℝ) ^ 5)]
    calc _ ≤ (M : ℝ) ^ 5 * (K / (M : ℝ) ^ 6) := by gcongr
      _ = K / M := by field_simp <;> ring
  have h6 := congrArg (fun (p : ℝ[X]) => p.coeff 6) hP
  have h5 := congrArg (fun (p : ℝ[X]) => p.coeff 5) hP
  have h3 := congrArg (fun (p : ℝ[X]) => p.coeff 3) hP
  have h2 := congrArg (fun (p : ℝ[X]) => p.coeff 2) hP
  have h1 := congrArg (fun (p : ℝ[X]) => p.coeff 1) hP
  have h0 := congrArg (fun (p : ℝ[X]) => p.coeff 0) hP
  simp [coeff_X_pow, coeff_X, coeff_C] at h6 h5 h3 h2 h1 h0
  exact ⟨h6, h5, h3, h2, h1, h0⟩

lemma main (a0 a1 a2 u0 u1 u2 v0 v1 v2 lam α β C : ℝ) (ha0 : 0 < a0) (ha1 : 0 < a1)
    (ha2 : 0 < a2) (hlam : lam ≠ 0) (S : Set ℕ) (hS : S.Infinite)
    (hb : ∀ M ∈ S, |a0 * (((M : ℝ) + u0) ^ 3 + v0) ^ (1 / (3 : ℝ))
      + a1 * (((M : ℝ) + u1) ^ 3 + v1) ^ (1 / (3 : ℝ))
      + a2 * (((M : ℝ) + u2) ^ 3 + v2) ^ (1 / (3 : ℝ))
      - (α * M + β) - lam / (M : ℝ) ^ 8| ≤ C / (M : ℝ) ^ 9) : False := by
  obtain ⟨K0, R0, hR0, hK0⟩ := term_expansion u0 v0
  obtain ⟨K1, R1, hR1, hK1⟩ := term_expansion u1 v1
  obtain ⟨K2, R2, hR2, hK2⟩ := term_expansion u2 v2
  set R := max (max R0 R1) R2 with hR
  have hRfin : {M : ℕ | (M : ℝ) < R}.Finite := by
    apply (Set.finite_lt_nat ⌈R⌉₊).subset
    intro M hM
    exact Nat.lt_ceil.mpr hM
  set S' := S \ {M : ℕ | (M : ℝ) < R} with hS'
  have hS'inf : S'.Infinite := hS.sdiff hRfin
  have hmem : ∀ M ∈ S', M ∈ S ∧ R ≤ (M : ℝ) := by
    intro M hM
    exact ⟨hM.1, not_lt.mp hM.2⟩
  have hR0' : R0 ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
  have hR1' : R1 ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
  have hR2' : R2 ≤ R := le_max_right _ _
  -- Step 1: the coefficients of the expansion vanish.
  have hcoef := coeffs_zero (a0 + a1 + a2 - α) (a0 * u0 + a1 * u1 + a2 * u2 - β)
    ((a0 * v0 + a1 * v1 + a2 * v2) / 3)
    (-2 * (a0 * v0 * u0 + a1 * v1 * u1 + a2 * v2 * u2) / 3)
    (a0 * v0 * u0 ^ 2 + a1 * v1 * u1 ^ 2 + a2 * v2 * u2 ^ 2)
    (-4 * (a0 * v0 * u0 ^ 3 + a1 * v1 * u1 ^ 3 + a2 * v2 * u2 ^ 3) / 3
      - (a0 * v0 ^ 2 + a1 * v1 ^ 2 + a2 * v2 ^ 2) / 9)
    (|lam| + |C| + a0 * K0 + a1 * K1 + a2 * K2) S' hS'inf (by
      intro M hM
      obtain ⟨hMS, hMR⟩ := hmem M hM
      have hM1 : (1 : ℝ) ≤ M := le_trans hR0 (le_trans hR0' hMR)
      have hMpos : (0 : ℝ) < M := by linarith
      refine ⟨hM1, ?_⟩
      have e0 := (hK0 M (le_trans hR0' hMR)).2
      have e1 := (hK1 M (le_trans hR1' hMR)).2
      have e2 := (hK2 M (le_trans hR2' hMR)).2
      have hB := hb M hMS
      set y0 := (((M : ℝ) + u0) ^ 3 + v0) ^ (1 / (3 : ℝ))
      set y1 := (((M : ℝ) + u1) ^ 3 + v1) ^ (1 / (3 : ℝ))
      set y2 := (((M : ℝ) + u2) ^ 3 + v2) ^ (1 / (3 : ℝ))
      have key : (a0 + a1 + a2 - α) * M + (a0 * u0 + a1 * u1 + a2 * u2 - β)
          + (a0 * v0 + a1 * v1 + a2 * v2) / 3 / (M : ℝ) ^ 2
          + -2 * (a0 * v0 * u0 + a1 * v1 * u1 + a2 * v2 * u2) / 3 / (M : ℝ) ^ 3
          + (a0 * v0 * u0 ^ 2 + a1 * v1 * u1 ^ 2 + a2 * v2 * u2 ^ 2) / (M : ℝ) ^ 4
          + (-4 * (a0 * v0 * u0 ^ 3 + a1 * v1 * u1 ^ 3 + a2 * v2 * u2 ^ 3) / 3
            - (a0 * v0 ^ 2 + a1 * v1 ^ 2 + a2 * v2 ^ 2) / 9) / (M : ℝ) ^ 5
          = (a0 * y0 + a1 * y1 + a2 * y2 - (α * M + β) - lam / (M : ℝ) ^ 8) + lam / (M : ℝ) ^ 8
            - (a0 * (y0 - Pexp u0 v0 M) + a1 * (y1 - Pexp u1 v1 M)
              + a2 * (y2 - Pexp u2 v2 M)) := by
        unfold Pexp; ring
      rw [key]
      have f0 : |a0 * (y0 - Pexp u0 v0 M)| ≤ a0 * (K0 / (M : ℝ) ^ 6) := by
        rw [abs_mul, abs_of_pos ha0]; exact mul_le_mul_of_nonneg_left e0 ha0.le
      have f1 : |a1 * (y1 - Pexp u1 v1 M)| ≤ a1 * (K1 / (M : ℝ) ^ 6) := by
        rw [abs_mul, abs_of_pos ha1]; exact mul_le_mul_of_nonneg_left e1 ha1.le
      have f2 : |a2 * (y2 - Pexp u2 v2 M)| ≤ a2 * (K2 / (M : ℝ) ^ 6) := by
        rw [abs_mul, abs_of_pos ha2]; exact mul_le_mul_of_nonneg_left e2 ha2.le
      have p69 : (M : ℝ) ^ 6 ≤ (M : ℝ) ^ 9 := pow_le_pow_right₀ hM1 (by norm_num)
      have p68 : (M : ℝ) ^ 6 ≤ (M : ℝ) ^ 8 := pow_le_pow_right₀ hM1 (by norm_num)
      have g1 : C / (M : ℝ) ^ 9 ≤ |C| / (M : ℝ) ^ 6 :=
        le_trans (by gcongr; exact le_abs_self C)
          (div_le_div_of_nonneg_left (abs_nonneg C) (by positivity) p69)
      have g2 : |lam / (M : ℝ) ^ 8| ≤ |lam| / (M : ℝ) ^ 6 := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (M : ℝ) ^ 8)]
        exact div_le_div_of_nonneg_left (abs_nonneg lam) (by positivity) p68
      have hsum : (|lam| + |C| + a0 * K0 + a1 * K1 + a2 * K2) / (M : ℝ) ^ 6
          = |lam| / (M : ℝ) ^ 6 + |C| / (M : ℝ) ^ 6 + a0 * (K0 / (M : ℝ) ^ 6)
            + a1 * (K1 / (M : ℝ) ^ 6) + a2 * (K2 / (M : ℝ) ^ 6) := by ring
      rw [hsum]
      have t1 := abs_sub_le_add
        ((a0 * y0 + a1 * y1 + a2 * y2 - (α * M + β) - lam / (M : ℝ) ^ 8) + lam / (M : ℝ) ^ 8)
        (a0 * (y0 - Pexp u0 v0 M) + a1 * (y1 - Pexp u1 v1 M) + a2 * (y2 - Pexp u2 v2 M))
      have t2 := abs_add_le
        (a0 * y0 + a1 * y1 + a2 * y2 - (α * M + β) - lam / (M : ℝ) ^ 8) (lam / (M : ℝ) ^ 8)
      have t3 := abs_add_le (a0 * (y0 - Pexp u0 v0 M) + a1 * (y1 - Pexp u1 v1 M))
        (a2 * (y2 - Pexp u2 v2 M))
      have t4 := abs_add_le (a0 * (y0 - Pexp u0 v0 M)) (a1 * (y1 - Pexp u1 v1 M))
      linarith)
  obtain ⟨hc1, hc0, he2, he3, he4, he5⟩ := hcoef
  -- Step 2: the cancellation forces all `v i = 0`.
  have W3 : a0 * v0 * u0 ^ 3 + a1 * v1 * u1 ^ 3 + a2 * v2 * u2 ^ 3 = 0 := by
    linear_combination (u0 + u1 + u2) * he4
      + (3 / 2 : ℝ) * (u0 * u1 + u0 * u2 + u1 * u2) * he3 + 3 * (u0 * u1 * u2) * he2
  have hQ : a0 * v0 ^ 2 + a1 * v1 ^ 2 + a2 * v2 ^ 2 = 0 := by
    linear_combination (-9 : ℝ) * he5 - 12 * W3
  have q0 := mul_nonneg ha0.le (sq_nonneg v0)
  have q1 := mul_nonneg ha1.le (sq_nonneg v1)
  have q2 := mul_nonneg ha2.le (sq_nonneg v2)
  have hv0 : v0 = 0 := by
    have : v0 ^ 2 ≤ 0 := by nlinarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg v0))
  have hv1 : v1 = 0 := by
    have : v1 ^ 2 ≤ 0 := by nlinarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg v1))
  have hv2 : v2 = 0 := by
    have : v2 ^ 2 ≤ 0 := by nlinarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg v2))
  -- Step 3: then the sum is exactly linear, so `lam = 0`.
  have hlam0 : Polynomial.C lam = 0 := by
    apply poly_eq_zero_of_bound _ S' hS'inf C
    intro M hM
    obtain ⟨hMS, hMR⟩ := hmem M hM
    have hM1 : (1 : ℝ) ≤ M := le_trans hR0 (le_trans hR0' hMR)
    have hMpos : (0 : ℝ) < M := by linarith
    have hu0 := (hK0 M (le_trans hR0' hMR)).1
    have hu1 := (hK1 M (le_trans hR1' hMR)).1
    have hu2 := (hK2 M (le_trans hR2' hMR)).1
    have hB := hb M hMS
    rw [hv0, hv1, hv2, add_zero, add_zero, add_zero,
      rpow_cube _ (by linarith [neg_abs_le u0]), rpow_cube _ (by linarith [neg_abs_le u1]),
      rpow_cube _ (by linarith [neg_abs_le u2])] at hB
    have hlin : a0 * ((M : ℝ) + u0) + a1 * ((M : ℝ) + u1) + a2 * ((M : ℝ) + u2) - (α * M + β)
        = (a0 + a1 + a2 - α) * M + (a0 * u0 + a1 * u1 + a2 * u2 - β) := by ring
    rw [hlin, hc1, hc0, zero_mul, zero_add, zero_sub, abs_neg, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < (M : ℝ) ^ 8),
      div_le_div_iff₀ (by positivity) (by positivity)] at hB
    rw [eval_C, le_div_iff₀ hMpos]
    have h98 : (M : ℝ) ^ 9 = (M : ℝ) ^ 8 * M := by ring
    rw [h98] at hB
    have hp : (0 : ℝ) < (M : ℝ) ^ 8 := by positivity
    by_contra hcon
    push Not at hcon
    have := mul_lt_mul_of_pos_left hcon hp
    nlinarith
  exact hlam (Polynomial.C_eq_zero.mp hlam0)

/-- The conjecture fails for `d = k = 3`. -/
theorem solution : ¬ Statement := by
  intro h
  obtain ⟨A, u, v, lam, hA, hlam, α, β, -, C, hS⟩ := h 3 (by norm_num) 3 (by norm_num)
  refine main (A 0) (A 1) (A 2) (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) lam α β C
    (by exact_mod_cast hA 0) (by exact_mod_cast hA 1) (by exact_mod_cast hA 2) hlam _ hS ?_
  intro M hM
  simp only [Set.mem_ofPred_eq, Fin.sum_univ_three, Nat.cast_ofNat,
    show (3 * 3 - 1 : ℕ) = 8 from rfl, show (3 * 3 : ℕ) = 9 from rfl] at hM
  exact hM

end Swarm
