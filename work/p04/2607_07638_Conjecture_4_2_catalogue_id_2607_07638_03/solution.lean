import Mathlib

set_option linter.unusedSimpArgs false

namespace Swarm

open Finset Filter Topology

/-- Sun's numbers `S_l^(m)(n)` of level `l` and height `m`: the sum of the `m`-th powers of the
multinomial coefficients `n! / (k_1! ⋯ k_l!)` over all `(k_1, …, k_l) ∈ ℕ^l` with
`k_1 + ⋯ + k_l = n` (arXiv:2607.07638, equation (1.5)). -/
def SunS (l m n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Nat.antidiagonalTuple l n, (Nat.multinomial Finset.univ k) ^ m

/-- Conjecture 4.2 of Z.-W. Sun, "A new kind of numbers and related congruences",
arXiv:2607.07638. The sequence `S_3^(3)(n+1) / S_3^(3)(n)`, `n ≥ 0`, is strictly increasing to the
limit `27`, and the sequence `S_3^(3)(n+1)^(1/(n+1)) / S_3^(3)(n)^(1/n)`, `n ≥ 1`, is strictly
decreasing to the limit `1`. -/
def Statement : Prop :=
  (StrictMono (fun n : ℕ => (SunS 3 3 (n + 1) : ℝ) / (SunS 3 3 n : ℝ)) ∧
    Tendsto (fun n : ℕ => (SunS 3 3 (n + 1) : ℝ) / (SunS 3 3 n : ℝ)) atTop (𝓝 27)) ∧
  (StrictAntiOn (fun n : ℕ => (SunS 3 3 (n + 1) : ℝ) ^ (1 / ((n : ℝ) + 1)) /
      (SunS 3 3 n : ℝ) ^ (1 / (n : ℝ))) (Set.Ici 1) ∧
    Tendsto (fun n : ℕ => (SunS 3 3 (n + 1) : ℝ) ^ (1 / ((n : ℝ) + 1)) /
      (SunS 3 3 n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 1))

/-! ### Reduction to a sum involving Franel numbers -/

lemma SunS_three (n : ℕ) : SunS 3 3 n =
    ∑ k ∈ range (n + 1), n.choose k ^ 3 * ∑ j ∈ range (k + 1), k.choose j ^ 3 := by
  unfold SunS
  simp_rw [mul_sum]
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij' (fun p _ => ![p.2, p.1 - p.2, n - p.1])
    (fun k _ => ⟨k 0 + k 1, k 0⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp only [mem_sigma, mem_range] at h
    simp only [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    omega
  · intro k h
    simp only [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at h
    simp only [mem_sigma, mem_range]
    omega
  · rintro ⟨a, b⟩ h
    simp only [mem_sigma, mem_range] at h
    have : b + (a - b) = a := by omega
    simp [this]
  · intro k h
    simp only [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at h
    funext i
    fin_cases i
    · simp
    · simp
    · simp; omega
  · rintro ⟨a, b⟩ h
    simp only [mem_sigma, mem_range] at h
    obtain ⟨c, rfl⟩ : ∃ c, a = b + c := ⟨a - b, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, n = b + c + d := ⟨n - (b + c), by omega⟩
    have h1 : b + c - b = c := by omega
    have h2 : b + c + d - (b + c) = d := by omega
    simp only [h1, h2]
    rw [← mul_pow]
    congr 1
    have hs := Nat.multinomial_spec (Finset.univ : Finset (Fin 3)) ![b, c, d]
    simp only [Fin.prod_univ_three, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hs
    have e1 := Nat.add_choose_mul_factorial_mul_factorial (b + c) d
    have e2 := Nat.add_choose_mul_factorial_mul_factorial b c
    have hp : 0 < b.factorial * c.factorial * d.factorial := by positivity
    apply Nat.eq_of_mul_eq_mul_left hp
    have f1 : (b + c + d).choose (b + c) = (b + c + d).choose d := by
      rw [← Nat.choose_symm_of_eq_add (show b + c + d = (b + c) + d by ring)]
    have f2 : (b + c).choose b = (b + c).choose c := by
      rw [← Nat.choose_symm_of_eq_add (show b + c = b + c by ring)]
    rw [hs, ← e1, ← e2, f1, f2]
    ring

/-- Franel numbers, as real numbers. -/
noncomputable def f (k : ℕ) : ℝ := ∑ j ∈ range (k + 1), (k.choose j : ℝ) ^ 3

/-- The numbers `S_3^(3)(n)`, as real numbers. -/
noncomputable def s (n : ℕ) : ℝ := (SunS 3 3 n : ℝ)

lemma s_eq (n : ℕ) : s n = ∑ k ∈ range (n + 1), (n.choose k : ℝ) ^ 3 * f k := by
  unfold s f; rw [SunS_three]; push_cast; rfl

lemma sum_ext (n M : ℕ) (h : n + 1 ≤ M) (g : ℕ → ℝ) :
    ∑ k ∈ range M, (n.choose k : ℝ) ^ 3 * g k = ∑ k ∈ range (n + 1), (n.choose k : ℝ) ^ 3 * g k := by
  symm
  apply Finset.sum_subset
  · intro a ha; simp only [mem_range] at *; omega
  · intro a _ ha
    simp only [mem_range] at ha
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma ch_right (n k : ℕ) :
    ((k : ℝ) + 1) * (n.choose (k + 1) : ℝ) = ((n : ℝ) - k) * (n.choose k : ℝ) := by
  rcases le_or_gt k n with h | h
  · have := Nat.choose_succ_right_eq n k
    have h2 : (n.choose (k + 1) : ℝ) * (k + 1) = (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) := by
      exact_mod_cast this
    rw [Nat.cast_sub h] at h2
    linarith
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma ch_up (n k : ℕ) :
    ((n : ℝ) + 1 - k) * ((n + 1).choose k : ℝ) = ((n : ℝ) + 1) * (n.choose k : ℝ) := by
  have h1 := ch_right (n + 1) k
  have h2 : ((n : ℝ) + 1) * (n.choose k : ℝ) = ((n + 1).choose (k + 1) : ℝ) * (k + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  push_cast at h1
  linarith

/-! ### The recurrence of the Franel numbers, by telescoping -/

/-- Certificate polynomial for the Franel recurrence. -/
def vv (n k : ℝ) : ℝ :=
  4*k^3 - 18*k^2*n - 30*k^2 + 27*k*n^2 + 93*k*n + 78*k - 14*n^3 - 74*n^2 - 128*n - 72

lemma franel_partial (n K : ℕ) :
    ∑ k ∈ range (K + 1), ((n + 2).choose k : ℝ) ^ 3 *
      (((n:ℝ)+2)^2 * (((n:ℝ)+2)*((n:ℝ)+1))^3 - (7*(n:ℝ)^2+21*n+16)*((n:ℝ)+1)^3*((n:ℝ)+2-k)^3
        - 8*((n:ℝ)+1)^2*(((n:ℝ)+2-k)*((n:ℝ)+1-k))^3)
    = ((n:ℝ)+2-K)^3 * ((n + 2).choose K : ℝ) ^ 3 * (((n:ℝ)+1)^2 * vv n (K+1)) := by
  induction K with
  | zero => simp [vv]; ring
  | succ K ih =>
    rw [sum_range_succ, ih]
    have h := ch_right (n + 2) K
    push_cast at h
    have h3 : ((n:ℝ)+2-K)^3 * ((n + 2).choose K : ℝ) ^ 3
        = ((K:ℝ)+1)^3 * ((n + 2).choose (K+1) : ℝ) ^ 3 := by
      rw [← mul_pow, ← mul_pow, h]
    rw [h3]
    push_cast
    unfold vv
    ring

lemma franel_rec (n : ℕ) :
    ((n:ℝ)+2)^2 * f (n+2) = (7*(n:ℝ)^2+21*n+16) * f (n+1) + 8*((n:ℝ)+1)^2 * f n := by
  have h := franel_partial n (n+2)
  have h0 : ((n:ℝ)+2-((n+2:ℕ):ℝ)) = 0 := by push_cast; ring
  rw [h0] at h
  have e0 : f n = ∑ k ∈ range (n+2+1), (n.choose k : ℝ) ^ 3 * 1 := by
    rw [sum_ext n (n+2+1) (by omega)]; simp [f]
  have e1 : f (n+1) = ∑ k ∈ range (n+2+1), ((n+1).choose k : ℝ) ^ 3 * 1 := by
    rw [sum_ext (n+1) (n+2+1) (by omega)]; simp [f]
  have e2 : f (n+2) = ∑ k ∈ range (n+2+1), ((n+2).choose k : ℝ) ^ 3 * 1 := by simp [f]
  have key : (((n:ℝ)+2)*((n:ℝ)+1))^3 * (((n:ℝ)+2)^2 * f (n+2)
      - (7*(n:ℝ)^2+21*n+16) * f (n+1) - 8*((n:ℝ)+1)^2 * f n) = 0 := by
    rw [e0, e1, e2]
    simp only [mul_sum, ← sum_sub_distrib]
    refine Eq.trans ?_ (h.trans (by ring))
    apply sum_congr rfl
    intro k _
    have a1 := ch_up (n+1) k
    have a2 := ch_up n k
    push_cast at a1
    have b1 : (((n:ℝ)+2)-k)^3 * ((n+2).choose k : ℝ)^3 = ((n:ℝ)+2)^3 * ((n+1).choose k : ℝ)^3 := by
      rw [← mul_pow, ← mul_pow]; congr 1; linear_combination a1
    have b2 : (((n:ℝ)+1)-k)^3 * ((n+1).choose k : ℝ)^3 = ((n:ℝ)+1)^3 * (n.choose k : ℝ)^3 := by
      rw [← mul_pow, ← mul_pow]; congr 1
    linear_combination ((7*(n:ℝ)^2+21*n+16)*((n:ℝ)+1)^3 + 8*((n:ℝ)+1)^2*((n:ℝ)+1-k)^3) * b1
      + 8*((n:ℝ)+1)^2*((n:ℝ)+2)^3 * b2
  have hne : (((n:ℝ)+2)*((n:ℝ)+1))^3 ≠ 0 := by positivity
  have := (mul_eq_zero.mp key).resolve_left hne
  linarith

/-! ### The recurrence of `S_3^(3)(n)`, by telescoping -/

/-- Coefficient of `a(n)` (up to sign) in the recurrence. -/
def pP (x : ℝ) : ℝ := x^4*(21*x^2-77*x+71)
/-- Coefficient of `a(n-1)` in the recurrence. -/
def pA (x : ℝ) : ℝ := 3*(189*x^6-1071*x^5+2361*x^4-2640*x^3+1656*x^2-560*x+80)
/-- Coefficient of `a(n-2)` (up to sign) in the recurrence. -/
def pB (x : ℝ) : ℝ := 3*(3*x-4)*(63*x^5-399*x^4+1039*x^3-1380*x^2+920*x-240)
/-- Coefficient of `a(n-3)` in the recurrence. -/
def pC (x : ℝ) : ℝ := 729*(x-2)^4*(21*x^2-35*x+15)

/-- Certificate polynomial for the main recurrence. -/
def ww (n k : ℝ) : ℝ := 567*k^4*n^2 + 2457*k^4*n + 2673*k^4 - 3024*k^3*n^3 - 20286*k^3*n^2 - 45378*k^3*n - 33858*k^3 + 6111*k^2*n^4 + 55860*k^2*n^3 + 190747*k^2*n^2 + 288560*k^2*n + 163251*k^2 - 5544*k*n^5 - 64533*k*n^4 - 298506*k*n^3 - 686156*k*n^2 - 784003*k*n - 356286*k + 1911*n^6 + 27139*n^5 + 159320*n^4 + 494895*n^3 + 857931*n^2 + 786924*n + 298296

/-- The summand multiplier in the main telescoping identity. -/
def tt (n k : ℝ) : ℝ :=
  -pP (n+3) * ((n+3)*(n+2)*(n+1))^3 + pA (n+3) * ((n+2)*(n+1))^3*(n+3-k)^3
    - pB (n+3) * (n+1)^3*((n+3-k)*(n+2-k))^3 + pC (n+3) * ((n+3-k)*(n+2-k)*(n+1-k))^3

lemma main_step (n k F0 F1 F2 : ℝ)
    (hF : (k+2)^2 * F2 = (7*k^2+21*k+16) * F1 + 8*(k+1)^2 * F0) :
    (k+1)^3 * ((n+1)^3 * ((k+1)^2*k*ww n (k+1) * F1 + 8*(n+2-k)^3*ww n (k+2)*F0)) + tt n (k+1) * F1
    = (n+2-k)^3 * ((n+1)^3 * ((k+2)^2*(k+1)*ww n (k+2) * F2 + 8*(n+1-k)^3*ww n (k+3)*F1)) := by
  have e : (n+2-k)^3 * ((n+1)^3 * ((k+2)^2*(k+1)*ww n (k+2) * F2 + 8*(n+1-k)^3*ww n (k+3)*F1))
    = (n+2-k)^3 * ((n+1)^3 * ((k+1)*ww n (k+2) * ((7*k^2+21*k+16) * F1 + 8*(k+1)^2 * F0)
        + 8*(n+1-k)^3*ww n (k+3)*F1)) := by
    rw [← hF]; ring
  rw [e]
  unfold tt ww pP pA pB pC
  ring

lemma main_partial (n K : ℕ) :
    ∑ k ∈ range (K + 1), ((n + 3).choose k : ℝ) ^ 3 * (tt n k * f k)
    = ((n:ℝ)+3-K)^3 * ((n + 3).choose K : ℝ) ^ 3 *
      (((n:ℝ)+1)^3 * (((K:ℝ)+1)^2*K*ww n (K+1) * f (K+1) + 8*((n:ℝ)+2-K)^3*ww n (K+2)*f K)) := by
  induction K with
  | zero => simp [tt, ww, pP, pA, pB, pC, f]; ring
  | succ K ih =>
    rw [sum_range_succ, ih]
    have h := ch_right (n + 3) K
    push_cast at h
    have h3 : ((n:ℝ)+3-K)^3 * ((n + 3).choose K : ℝ) ^ 3
        = ((K:ℝ)+1)^3 * ((n + 3).choose (K+1) : ℝ) ^ 3 := by
      rw [← mul_pow, ← mul_pow, h]
    rw [h3]
    have hs := main_step n K (f K) (f (K+1)) (f (K+2)) (franel_rec K)
    have c1 : (K:ℝ)+1+1 = K+2 := by ring
    have c2 : (K:ℝ)+1+2 = K+3 := by ring
    have c3 : (n:ℝ)+3-(K+1) = n+2-K := by ring
    have c4 : (n:ℝ)+2-(K+1) = n+1-K := by ring
    push_cast
    rw [c1, c2, c3, c4]
    linear_combination ((n + 3).choose (K+1) : ℝ) ^ 3 * hs

lemma s_rec (n : ℕ) :
    pP ((n:ℝ)+3) * s (n+3) = pA ((n:ℝ)+3) * s (n+2) - pB ((n:ℝ)+3) * s (n+1)
      + pC ((n:ℝ)+3) * s n := by
  have h := main_partial n (n+3)
  have h0 : ((n:ℝ)+3-((n+3:ℕ):ℝ)) = 0 := by push_cast; ring
  rw [h0] at h
  have e0 : s n = ∑ k ∈ range (n+3+1), (n.choose k : ℝ) ^ 3 * f k := by
    rw [sum_ext n (n+3+1) (by omega), s_eq]
  have e1 : s (n+1) = ∑ k ∈ range (n+3+1), ((n+1).choose k : ℝ) ^ 3 * f k := by
    rw [sum_ext (n+1) (n+3+1) (by omega), s_eq]
  have e2 : s (n+2) = ∑ k ∈ range (n+3+1), ((n+2).choose k : ℝ) ^ 3 * f k := by
    rw [sum_ext (n+2) (n+3+1) (by omega), s_eq]
  have e3 : s (n+3) = ∑ k ∈ range (n+3+1), ((n+3).choose k : ℝ) ^ 3 * f k := s_eq _
  have key : (((n:ℝ)+3)*((n:ℝ)+2)*((n:ℝ)+1))^3 * (-pP ((n:ℝ)+3) * s (n+3)
      + pA ((n:ℝ)+3) * s (n+2) - pB ((n:ℝ)+3) * s (n+1) + pC ((n:ℝ)+3) * s n) = 0 := by
    rw [e0, e1, e2, e3]
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine Eq.trans ?_ (h.trans (by ring))
    apply sum_congr rfl
    intro k _
    have a1 := ch_up (n+2) k
    have a2 := ch_up (n+1) k
    have a3 := ch_up n k
    push_cast at a1 a2
    have b1 : (((n:ℝ)+3)-k)^3 * ((n+3).choose k : ℝ)^3 = ((n:ℝ)+3)^3 * ((n+2).choose k : ℝ)^3 := by
      rw [← mul_pow, ← mul_pow]; congr 1; linear_combination a1
    have b2 : (((n:ℝ)+2)-k)^3 * ((n+2).choose k : ℝ)^3 = ((n:ℝ)+2)^3 * ((n+1).choose k : ℝ)^3 := by
      rw [← mul_pow, ← mul_pow]; congr 1; linear_combination a2
    have b3 : (((n:ℝ)+1)-k)^3 * ((n+1).choose k : ℝ)^3 = ((n:ℝ)+1)^3 * (n.choose k : ℝ)^3 := by
      rw [← mul_pow, ← mul_pow]; congr 1
    unfold tt
    generalize pP ((n:ℝ)+3) = P
    generalize pA ((n:ℝ)+3) = A
    generalize pB ((n:ℝ)+3) = B
    generalize pC ((n:ℝ)+3) = C
    linear_combination f k * ((-A*(((n:ℝ)+2)*((n:ℝ)+1))^3 + B*((n:ℝ)+1)^3*((n:ℝ)+2-k)^3
          - C*(((n:ℝ)+2-k)*((n:ℝ)+1-k))^3) * b1
      + ((n:ℝ)+3)^3 * (B*((n:ℝ)+1)^3 - C*((n:ℝ)+1-k)^3) * b2
      - ((n:ℝ)+3)^3*((n:ℝ)+2)^3 * C * b3)
  have hne : (((n:ℝ)+3)*((n:ℝ)+2)*((n:ℝ)+1))^3 ≠ 0 := by positivity
  have := (mul_eq_zero.mp key).resolve_left hne
  linarith

/-! ### Bounds on the ratios -/

/-- `x^4` times the lower bound for `a(x)/a(x-1)`. -/
def lo (x : ℝ) : ℝ := 27*x^4-54*x^3+48*x^2-18*x
/-- `x^4` times the upper bound for `a(x)/a(x-1)`. -/
def up (x : ℝ) : ℝ := lo x + 15

lemma pos_P (n : ℕ) : 0 < pP ((n:ℝ)+8) := by
  have e : pP ((n:ℝ)+8) = 21*(n:ℝ)^6 + 931*(n:ℝ)^5 + 17151*(n:ℝ)^4 + 168032*(n:ℝ)^3 + 923264*(n:ℝ)^2 + 2697216*(n:ℝ) + 3272704 := by
    simp only [pA, pB, pC, pP, lo, up]; ring
  rw [e]; positivity

lemma pos_lo (n : ℕ) : 0 < lo ((n:ℝ)+6) := by
  have e : lo ((n:ℝ)+6) = 27*(n:ℝ)^4 + 594*(n:ℝ)^3 + 4908*(n:ℝ)^2 + 18054*(n:ℝ) + 24948 := by
    simp only [pA, pB, pC, pP, lo, up]; ring
  rw [e]; positivity

lemma pos_cu (n : ℕ) : 0 < pC ((n:ℝ)+8) * ((n:ℝ)+6)^4 - pB ((n:ℝ)+8) * lo ((n:ℝ)+6) := by
  have e : pC ((n:ℝ)+8) * ((n:ℝ)+6)^4 - pB ((n:ℝ)+8) * lo ((n:ℝ)+6) = 8748*(n:ℝ)^7 + 374490*(n:ℝ)^6 + 6852042*(n:ℝ)^5 + 69463764*(n:ℝ)^4 + 421396848*(n:ℝ)^3 + 1529820864*(n:ℝ)^2 + 3077631936*(n:ℝ) + 2647074816 := by
    simp only [pA, pB, pC, pP, lo, up]; ring
  rw [e]; positivity

lemma pos_cl (n : ℕ) : 0 < pC ((n:ℝ)+8) * ((n:ℝ)+6)^4 - pB ((n:ℝ)+8) * up ((n:ℝ)+6) := by
  have e : pC ((n:ℝ)+8) * ((n:ℝ)+6)^4 - pB ((n:ℝ)+8) * up ((n:ℝ)+6) = 8748*(n:ℝ)^7 + 365985*(n:ℝ)^6 + 6509007*(n:ℝ)^5 + 63695079*(n:ℝ)^4 + 369623448*(n:ℝ)^3 + 1268269704*(n:ℝ)^2 + 2372443056*(n:ℝ) + 1854311616 := by
    simp only [pA, pB, pC, pP, lo, up]; ring
  rw [e]; positivity

lemma pos_K1 (n : ℕ) : 0 < up ((n:ℝ)+8) * (pP ((n:ℝ)+8) * (lo ((n:ℝ)+6) * lo ((n:ℝ)+7))) - ((n:ℝ)+8)^4 * (pA ((n:ℝ)+8) * (lo ((n:ℝ)+6) * lo ((n:ℝ)+7)) + (pC ((n:ℝ)+8) * ((n:ℝ)+6)^4 - pB ((n:ℝ)+8) * lo ((n:ℝ)+6)) * ((n:ℝ)+7)^4) := by
  have e : up ((n:ℝ)+8) * (pP ((n:ℝ)+8) * (lo ((n:ℝ)+6) * lo ((n:ℝ)+7))) - ((n:ℝ)+8)^4 * (pA ((n:ℝ)+8) * (lo ((n:ℝ)+6) * lo ((n:ℝ)+7)) + (pC ((n:ℝ)+8) * ((n:ℝ)+6)^4 - pB ((n:ℝ)+8) * lo ((n:ℝ)+6)) * ((n:ℝ)+7)^4) = 113211*(n:ℝ)^14 + 10314045*(n:ℝ)^13 + 435434805*(n:ℝ)^12 + 11291185530*(n:ℝ)^11 + 200914958277*(n:ℝ)^10 + 2595222594549*(n:ℝ)^9 + 25095735980595*(n:ℝ)^8 + 184560083403804*(n:ℝ)^7 + 1037323841045454*(n:ℝ)^6 + 4434306773169078*(n:ℝ)^5 + 14192031821160348*(n:ℝ)^4 + 32977640407800960*(n:ℝ)^3 + 52594370597509632*(n:ℝ)^2 + 51533662451023872*(n:ℝ) + 23405993794584576 := by
    simp only [pA, pB, pC, pP, lo, up]; ring
  rw [e]; positivity

lemma pos_K2 (n : ℕ) : 0 < ((n:ℝ)+8)^4 * (pA ((n:ℝ)+8) * (up ((n:ℝ)+6) * up ((n:ℝ)+7)) + (pC ((n:ℝ)+8) * ((n:ℝ)+6)^4 - pB ((n:ℝ)+8) * up ((n:ℝ)+6)) * ((n:ℝ)+7)^4) - lo ((n:ℝ)+8) * (pP ((n:ℝ)+8) * (up ((n:ℝ)+6) * up ((n:ℝ)+7))) := by
  have e : ((n:ℝ)+8)^4 * (pA ((n:ℝ)+8) * (up ((n:ℝ)+6) * up ((n:ℝ)+7)) + (pC ((n:ℝ)+8) * ((n:ℝ)+6)^4 - pB ((n:ℝ)+8) * up ((n:ℝ)+6)) * ((n:ℝ)+7)^4) - lo ((n:ℝ)+8) * (pP ((n:ℝ)+8) * (up ((n:ℝ)+6) * up ((n:ℝ)+7))) = 107919*(n:ℝ)^14 + 10035585*(n:ℝ)^13 + 432407025*(n:ℝ)^12 + 11441518110*(n:ℝ)^11 + 207688415013*(n:ℝ)^10 + 2735708834961*(n:ℝ)^9 + 26963873350515*(n:ℝ)^8 + 201997089418896*(n:ℝ)^7 + 1155641943085956*(n:ℝ)^6 + 5023922939699652*(n:ℝ)^5 + 16334158699308672*(n:ℝ)^4 + 38507151221982720*(n:ℝ)^3 + 62209836813017088*(n:ℝ)^2 + 61633052410134528*(n:ℝ) + 28243146534027264 := by
    simp only [pA, pB, pC, pP, lo, up]; ring
  rw [e]; positivity

lemma pos_mono (n : ℕ) : 0 < lo ((n:ℝ)+7) * ((n:ℝ)+6)^4 - up ((n:ℝ)+6) * ((n:ℝ)+7)^4 := by
  have e : lo ((n:ℝ)+7) * ((n:ℝ)+6)^4 - up ((n:ℝ)+6) * ((n:ℝ)+7)^4 = 54*(n:ℝ)^6 + 2010*(n:ℝ)^5 + 31101*(n:ℝ)^4 + 256014*(n:ℝ)^3 + 1182210*(n:ℝ)^2 + 2902854*(n:ℝ) + 2960013 := by
    simp only [pA, pB, pC, pP, lo, up]; ring
  rw [e]; positivity

lemma pos_lc (n : ℕ) : 0 < (lo ((n:ℝ)+7))^2 * (((n:ℝ)+6)^4 * ((n:ℝ)+8)^4) - up ((n:ℝ)+6) * up ((n:ℝ)+8) * (((n:ℝ)+7)^4)^2 := by
  have e : (lo ((n:ℝ)+7))^2 * (((n:ℝ)+6)^4 * ((n:ℝ)+8)^4) - up ((n:ℝ)+6) * up ((n:ℝ)+8) * (((n:ℝ)+7)^4)^2 = 2916*(n:ℝ)^13 + 253854*(n:ℝ)^12 + 10187856*(n:ℝ)^11 + 249563052*(n:ℝ)^10 + 4163008284*(n:ℝ)^9 + 49935348639*(n:ℝ)^8 + 443092692420*(n:ℝ)^7 + 2944674670428*(n:ℝ)^6 + 14655774516012*(n:ℝ)^5 + 53948939698260*(n:ℝ)^4 + 142754873483412*(n:ℝ)^3 + 257116033486188*(n:ℝ)^2 + 282490493993316*(n:ℝ) + 142971951273795 := by
    simp only [pA, pB, pC, pP, lo, up]; ring
  rw [e]; positivity

lemma val0 : s 0 = 1 := by
  have h : ∑ k ∈ Finset.range (0 + 1), (0).choose k ^ 3 * ∑ j ∈ Finset.range (k + 1), k.choose j ^ 3 = 1 := by decide +kernel
  unfold s; rw [SunS_three, h]; norm_num

lemma val1 : s 1 = 3 := by
  have h : ∑ k ∈ Finset.range (1 + 1), (1).choose k ^ 3 * ∑ j ∈ Finset.range (k + 1), k.choose j ^ 3 = 3 := by decide +kernel
  unfold s; rw [SunS_three, h]; norm_num

lemma val2 : s 2 = 27 := by
  have h : ∑ k ∈ Finset.range (2 + 1), (2).choose k ^ 3 * ∑ j ∈ Finset.range (k + 1), k.choose j ^ 3 = 27 := by decide +kernel
  unfold s; rw [SunS_three, h]; norm_num

lemma val3 : s 3 = 381 := by
  have h : ∑ k ∈ Finset.range (3 + 1), (3).choose k ^ 3 * ∑ j ∈ Finset.range (k + 1), k.choose j ^ 3 = 381 := by decide +kernel
  unfold s; rw [SunS_three, h]; norm_num

lemma val4 : s 4 = 6219 := by
  have h : ∑ k ∈ Finset.range (4 + 1), (4).choose k ^ 3 * ∑ j ∈ Finset.range (k + 1), k.choose j ^ 3 = 6219 := by decide +kernel
  unfold s; rw [SunS_three, h]; norm_num

lemma val5 : s 5 = 111753 := by
  have h : ∑ k ∈ Finset.range (5 + 1), (5).choose k ^ 3 * ∑ j ∈ Finset.range (k + 1), k.choose j ^ 3 = 111753 := by decide +kernel
  unfold s; rw [SunS_three, h]; norm_num

lemma val6 : s 6 = 2151549 := by
  have h : ∑ k ∈ Finset.range (6 + 1), (6).choose k ^ 3 * ∑ j ∈ Finset.range (k + 1), k.choose j ^ 3 = 2151549 := by decide +kernel
  unfold s; rw [SunS_three, h]; norm_num

lemma val7 : s 7 = 43497891 := by
  have h : ∑ k ∈ Finset.range (7 + 1), (7).choose k ^ 3 * ∑ j ∈ Finset.range (k + 1), k.choose j ^ 3 = 43497891 := by decide +kernel
  unfold s; rw [SunS_three, h]; norm_num

lemma val8 : s 8 = 912018123 := by
  have h : ∑ k ∈ Finset.range (8 + 1), (8).choose k ^ 3 * ∑ j ∈ Finset.range (k + 1), k.choose j ^ 3 = 912018123 := by decide +kernel
  unfold s; rw [SunS_three, h]; norm_num

lemma s_pos (n : ℕ) : 0 < s n := by
  rw [s_eq]
  have hf : ∀ k, 0 < f k := by
    intro k
    unfold f
    apply Finset.sum_pos
    · intro j hj
      have : 0 < k.choose j := Nat.choose_pos (by simp only [mem_range] at hj; omega)
      positivity
    · exact ⟨0, by simp⟩
  apply Finset.sum_pos
  · intro j hj
    have : 0 < n.choose j := Nat.choose_pos (by simp only [mem_range] at hj; omega)
    have := hf j
    positivity
  · exact ⟨0, by simp⟩

lemma up_step (P A B C l1 l2 X1 X2 x4 u s0 s1 s2 s3 : ℝ) (hP : 0 < P) (hC : 0 < C)
    (hl1 : 0 < l1) (hl2 : 0 < l2) (hx : 0 < x4) (hs1 : 0 < s1)
    (hc : 0 < C * X2 - B * l2) (hr : P * s0 = A * s1 - B * s2 + C * s3)
    (h2 : l2 * s3 < X2 * s2) (h1 : l1 * s2 < X1 * s1)
    (hK : 0 < u * (P * (l2 * l1)) - x4 * (A * (l2 * l1) + (C * X2 - B * l2) * X1)) :
    x4 * s0 < u * s1 := by
  have a : (l2 * l1) * (P * s0) < (A * (l2 * l1) + (C * X2 - B * l2) * X1) * s1 := by
    rw [hr]
    have i1 := mul_lt_mul_of_pos_left h2 (mul_pos hC hl1)
    have i2 := mul_lt_mul_of_pos_left h1 hc
    linarith
  have b := mul_lt_mul_of_pos_left a hx
  have c := mul_pos hK hs1
  have hQ : 0 < P * (l2 * l1) := by positivity
  apply lt_of_mul_lt_mul_left _ hQ.le
  linarith

lemma lo_step (P A B C l1 l2 X1 X2 x4 u s0 s1 s2 s3 : ℝ) (hP : 0 < P) (hC : 0 < C)
    (hl1 : 0 < l1) (hl2 : 0 < l2) (hx : 0 < x4) (hs1 : 0 < s1)
    (hc : 0 < C * X2 - B * l2) (hr : P * s0 = A * s1 - B * s2 + C * s3)
    (h2 : X2 * s2 < l2 * s3) (h1 : X1 * s1 < l1 * s2)
    (hK : 0 < x4 * (A * (l2 * l1) + (C * X2 - B * l2) * X1) - u * (P * (l2 * l1))) :
    u * s1 < x4 * s0 := by
  have a : (A * (l2 * l1) + (C * X2 - B * l2) * X1) * s1 < (l2 * l1) * (P * s0) := by
    rw [hr]
    have i1 := mul_lt_mul_of_pos_left h2 (mul_pos hC hl1)
    have i2 := mul_lt_mul_of_pos_left h1 hc
    linarith
  have b := mul_lt_mul_of_pos_left a hx
  have c := mul_pos hK hs1
  have hQ : 0 < P * (l2 * l1) := by positivity
  apply lt_of_mul_lt_mul_left _ hQ.le
  linarith

lemma bounds (n : ℕ) :
    (lo ((n:ℝ)+6) * s (n+5) < ((n:ℝ)+6)^4 * s (n+6) ∧
      ((n:ℝ)+6)^4 * s (n+6) < up ((n:ℝ)+6) * s (n+5)) ∧
    (lo ((n:ℝ)+7) * s (n+6) < ((n:ℝ)+7)^4 * s (n+7) ∧
      ((n:ℝ)+7)^4 * s (n+7) < up ((n:ℝ)+7) * s (n+6)) := by
  induction n with
  | zero => simp only [zero_add, val5, val6, val7, lo, up]; norm_num
  | succ n ih =>
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := ih
    have c1 : ((n+1:ℕ):ℝ)+6 = n+7 := by push_cast; ring
    have c2 : ((n+1:ℕ):ℝ)+7 = n+8 := by push_cast; ring
    have d1 : n+1+5 = n+6 := by ring
    have d2 : n+1+6 = n+7 := by ring
    have d3 : n+1+7 = n+8 := by ring
    rw [c1, c2, d1, d2, d3]
    have hr := s_rec (n+5)
    have c3 : ((n+5:ℕ):ℝ)+3 = n+8 := by push_cast; ring
    rw [c3] at hr
    have hC : 0 < pC ((n:ℝ)+8) := by
      have : pC ((n:ℝ)+8) = 729*((n:ℝ)+6)^4*(21*(n:ℝ)^2+301*n+1079) := by unfold pC; ring
      rw [this]; positivity
    have l6 := pos_lo n
    have l7 : 0 < lo ((n:ℝ)+7) := by
      have := pos_lo (n+1); rwa [c1] at this
    have u6 : 0 < up ((n:ℝ)+6) := by unfold up; linarith
    have u7 : 0 < up ((n:ℝ)+7) := by unfold up; linarith
    refine ⟨⟨b1, b2⟩, ?_, ?_⟩
    · exact lo_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ (pos_P n) hC u7 u6 (by positivity) (s_pos _)
        (pos_cl n) hr a2 b2 (pos_K2 n)
    · exact up_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ (pos_P n) hC l7 l6 (by positivity) (s_pos _)
        (pos_cu n) hr a1 b1 (pos_K1 n)

/-- The ratio `a(n+1)/a(n)`. -/
noncomputable def r (n : ℕ) : ℝ := s (n+1) / s n

lemma r_pos (n : ℕ) : 0 < r n := div_pos (s_pos _) (s_pos _)

lemma r_lo (n : ℕ) : lo ((n:ℝ)+6) / ((n:ℝ)+6)^4 < r (n+5) := by
  unfold r
  rw [div_lt_div_iff₀ (by positivity) (s_pos _)]
  have := (bounds n).1.1
  linarith

lemma r_up (n : ℕ) : r (n+5) < up ((n:ℝ)+6) / ((n:ℝ)+6)^4 := by
  unfold r
  rw [div_lt_div_iff₀ (s_pos _) (by positivity)]
  have := (bounds n).1.2
  linarith

lemma r_mono : StrictMono r := by
  apply strictMono_nat_of_lt_succ
  intro n
  rcases lt_or_ge n 5 with h | h
  · unfold r
    interval_cases n <;> simp only [Nat.reduceAdd, val0, val1, val2, val3, val4, val5, val6] <;>
      norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have h1 := r_up m
    have h2 := r_lo (m+1)
    have c1 : ((m+1:ℕ):ℝ)+6 = m+7 := by push_cast; ring
    rw [c1] at h2
    have e : m + 1 + 5 = m + 5 + 1 := by ring
    rw [e] at h2
    refine h1.trans (lt_trans ?_ h2)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have := pos_mono m
    linarith

lemma r_concave (n : ℕ) : r n * r (n+2) < r (n+1) ^ 2 := by
  rcases lt_or_ge n 5 with h | h
  · unfold r
    interval_cases n <;> simp only [Nat.reduceAdd, val0, val1, val2, val3, val4, val5, val6, val7] <;>
      norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have h1 := r_up m
    have h2 := r_lo (m+1)
    have h3 := r_up (m+2)
    have c1 : ((m+1:ℕ):ℝ)+6 = m+7 := by push_cast; ring
    have c2 : ((m+2:ℕ):ℝ)+6 = m+8 := by push_cast; ring
    rw [c1] at h2
    rw [c2] at h3
    have e : m + 1 + 5 = m + 5 + 1 := by ring
    have e' : m + 2 + 5 = m + 5 + 2 := by ring
    rw [e] at h2
    rw [e'] at h3
    have l7 : 0 < lo ((m:ℝ)+7) := by
      have := pos_lo (m+1); rwa [c1] at this
    have i1 : r (m+5) * r (m+5+2) < up ((m:ℝ)+6) / ((m:ℝ)+6)^4 * (up ((m:ℝ)+8) / ((m:ℝ)+8)^4) :=
      mul_lt_mul'' h1 h3 (r_pos _).le (r_pos _).le
    have i2 : (lo ((m:ℝ)+7) / ((m:ℝ)+7)^4)^2 < r (m+5+1)^2 :=
      pow_lt_pow_left₀ h2 (by positivity) (by norm_num)
    refine i1.trans (lt_trans ?_ i2)
    rw [div_mul_div_comm, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    have := pos_lc m
    linarith

lemma r_lim : Tendsto r atTop (𝓝 27) := by
  rw [← tendsto_add_atTop_iff_nat 5]
  have hl : Tendsto (fun n : ℕ => (27:ℝ) - 54 * (1 / ((n:ℝ) + 1))) atTop (𝓝 27) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 54
    simpa using this.const_sub 27
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
  · intro n
    refine le_trans ?_ (r_lo n).le
    have h1 : 1 / ((n:ℝ)+6) ≤ 1 / ((n:ℝ)+1) := by
      apply one_div_le_one_div_of_le (by positivity); linarith
    have h2 : 27 - 54 * (1 / ((n:ℝ)+6)) ≤ lo ((n:ℝ)+6) / ((n:ℝ)+6)^4 := by
      rw [le_div_iff₀ (by positivity)]
      have : (27 - 54 * (1 / ((n:ℝ)+6))) * ((n:ℝ)+6)^4 = 27*((n:ℝ)+6)^4 - 54*((n:ℝ)+6)^3 := by
        field_simp
      rw [this]
      unfold lo
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    linarith
  · intro n
    refine (r_up n).le.trans ?_
    rw [div_le_iff₀ (by positivity)]
    unfold up lo
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have : 27*((n:ℝ)+6)^4 - (27*((n:ℝ)+6)^4-54*((n:ℝ)+6)^3+48*((n:ℝ)+6)^2-18*((n:ℝ)+6)+15)
        = 54*(n:ℝ)^3 + 924*(n:ℝ)^2 + 5274*n + 10029 := by ring
    have h2 : (0:ℝ) ≤ 54*(n:ℝ)^3 + 924*(n:ℝ)^2 + 5274*n + 10029 := by positivity
    linarith

/-! ### The roots -/

/-- `log a(n)`. -/
noncomputable def L (n : ℕ) : ℝ := Real.log (s n)

lemma L_zero : L 0 = 0 := by unfold L; rw [val0]; simp

lemma L_succ (n : ℕ) : L (n+1) = L n + Real.log (r n) := by
  unfold L r
  rw [Real.log_div (s_pos _).ne' (s_pos _).ne']; ring

lemma rho_concave (n : ℕ) :
    Real.log (r n) + Real.log (r (n+2)) < 2 * Real.log (r (n+1)) := by
  rw [← Real.log_mul (r_pos _).ne' (r_pos _).ne']
  have := Real.log_lt_log (mul_pos (r_pos _) (r_pos _)) (r_concave n)
  rw [Real.log_pow] at this
  exact_mod_cast this

lemma D_neg (n : ℕ) : ((n+1:ℕ):ℝ) * (((n+1:ℕ):ℝ)+1) *
    (Real.log (r (n+2)) - Real.log (r (n+1))) + 2 * L (n+1)
      - 2 * ((n+1:ℕ):ℝ) * Real.log (r (n+1)) < 0 := by
  induction n with
  | zero =>
    have h := rho_concave 0
    have h1 := L_succ 0
    rw [L_zero] at h1
    simp only [zero_add] at *
    rw [h1]
    push_cast
    linarith
  | succ n ih =>
    have h := rho_concave (n+1)
    have h1 := L_succ (n+1)
    simp only [add_assoc, Nat.reduceAdd] at *
    rw [h1]
    push_cast at *
    have hp : (0:ℝ) < ((n:ℝ)+2)*(n+3) := by positivity
    have := mul_lt_mul_of_pos_left h hp
    linarith

/-- `log (a(n)^(1/n))`. -/
noncomputable def q (n : ℕ) : ℝ := L n / n

lemma root_eq (n : ℕ) : (s (n+1)) ^ (1 / ((n:ℝ)+1)) / (s n) ^ (1 / (n:ℝ))
    = Real.exp (q (n+1) - q n) := by
  rw [Real.exp_sub, Real.rpow_def_of_pos (s_pos _), Real.rpow_def_of_pos (s_pos _)]
  unfold q L
  push_cast
  simp only [mul_one_div]

lemma q_concave (n : ℕ) : q (n+3) - q (n+2) < q (n+2) - q (n+1) := by
  have h := D_neg n
  have h1 := L_succ (n+1)
  have h2 := L_succ (n+2)
  simp only [add_assoc, Nat.reduceAdd] at *
  have e : (q (n+3) - q (n+2)) - (q (n+2) - q (n+1)) =
      (((n+1:ℕ):ℝ) * (((n+1:ℕ):ℝ)+1) * (Real.log (r (n+2)) - Real.log (r (n+1))) + 2 * L (n+1)
      - 2 * ((n+1:ℕ):ℝ) * Real.log (r (n+1))) / (((n:ℝ)+1)*(n+2)*(n+3)) := by
    unfold q
    rw [h2, h1]
    push_cast
    field_simp
    ring
  have : (q (n+3) - q (n+2)) - (q (n+2) - q (n+1)) < 0 := by
    rw [e]
    exact div_neg_of_neg_of_pos h (by positivity)
  linarith

lemma q_lim : Tendsto q atTop (𝓝 (Real.log 27)) := by
  have h : Tendsto (fun n => Real.log (r n)) atTop (𝓝 (Real.log 27)) :=
    r_lim.log (by norm_num)
  have h2 := h.cesaro
  refine h2.congr ?_
  intro n
  have : ∑ i ∈ range n, Real.log (r i) = L n := by
    induction n with
    | zero => simp [L_zero]
    | succ n ih => rw [sum_range_succ, ih, L_succ]
  rw [this]
  unfold q
  ring

theorem solution : Statement := by
  refine ⟨⟨r_mono, r_lim⟩, ?_, ?_⟩
  · have hanti : StrictAnti (fun n : ℕ => Real.exp (q (n+2) - q (n+1))) := by
      apply strictAnti_nat_of_succ_lt
      intro n
      exact Real.exp_lt_exp.mpr (q_concave n)
    intro a ha b hb hab
    simp only [Set.mem_Ici] at ha hb
    obtain ⟨a, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
    have := hanti (show a < b by omega)
    have ea := root_eq (a+1)
    have eb := root_eq (b+1)
    unfold s at ea eb
    show (SunS 3 3 (b+1+1) : ℝ) ^ (1 / (((b+1:ℕ):ℝ)+1)) / (SunS 3 3 (b+1) : ℝ) ^ (1 / ((b+1:ℕ):ℝ))
      < (SunS 3 3 (a+1+1) : ℝ) ^ (1 / (((a+1:ℕ):ℝ)+1)) / (SunS 3 3 (a+1) : ℝ) ^ (1 / ((a+1:ℕ):ℝ))
    rw [ea, eb]
    exact this
  · have h : Tendsto (fun n : ℕ => Real.exp (q (n+1) - q n)) atTop (𝓝 1) := by
      have h1 := (q_lim.comp (tendsto_add_atTop_nat 1)).sub q_lim
      rw [sub_self] at h1
      have := (Real.continuous_exp.tendsto 0).comp h1
      rw [Real.exp_zero] at this
      exact this
    refine h.congr ?_
    intro n
    exact (root_eq n).symm

end Swarm
