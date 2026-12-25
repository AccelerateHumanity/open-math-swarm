import Mathlib
namespace Swarm
/-- the deviations of the two sides from an exact solution have product at most `279² / M` -/
theorem dev_up {W H u v M : ℝ} (hW : 0 < W) (hH : 0 < H) (hM : W * H = M)
    (hw : 0 < W + u) (hh : 0 < H + v) (h1 : (W + u) * (H + v) ≤ M + 279)
    (h2 : M - 279 ≤ (W + u) * (H + v)) : u * v * M ≤ 279 ^ 2 := by
  have hM0 : 0 < M := hM ▸ mul_pos hW hH
  rcases le_or_gt (u * v) 0 with h | h
  · nlinarith
  have e : u * H + v * W + u * v = (W + u) * (H + v) - M := by rw [← hM]; ring
  have e2 : (u * H) * (v * W) = u * v * M := by rw [← hM]; ring
  rcases lt_or_ge 0 u with hu | hu
  · have hv : 0 < v := by by_contra hv; nlinarith
    have p1 := mul_pos hu hH
    have p2 := mul_pos hv hW
    nlinarith
  · have hu : u < 0 := lt_of_le_of_ne hu (by rintro rfl; simp at h)
    have hv : v < 0 := by by_contra hv; nlinarith
    have p1 : 0 < (-u) * (H + v) := mul_pos (by linarith) hh
    have p2 : 0 < (-v) * (W + u) := mul_pos (by linarith) hw
    have p3 : 0 < -(u * H) := by nlinarith
    have p4 : 0 < -(v * W) := by nlinarith
    -- x = -uH, y = -vW satisfy uv < x, uv < y, x + y ≤ 279 + uv
    have q1 : u * v < -(u * H) := by nlinarith
    have q2 : u * v < -(v * W) := by nlinarith
    have q3 : -(u * H) - (v * W) ≤ 279 + u * v := by linarith
    have q4 : -(u * H) ≤ 279 := by linarith
    have q5 : -(v * W) ≤ 279 := by linarith
    nlinarith [mul_le_mul q4 q5 p4.le (by norm_num : (0:ℝ) ≤ 279)]

theorem dev_bd {W H u v M : ℝ} (hM : W * H = M) (hM1 : 10 ^ 6 ≤ M)
    (h1 : (W + u) * (H + v) ≤ M + 279) (h2 : M - 279 ≤ (W + u) * (H + v))
    (h3 : u * v * M ≤ 279 ^ 2) (h4 : -(6 * 279 ^ 2) ≤ u * v * M) :
    |u * H| ≤ 1000 ∧ |v * W| ≤ 1000 := by
  have e : u * H + v * W + u * v = (W + u) * (H + v) - M := by rw [← hM]; ring
  have e2 : (u * H) * (v * W) = u * v * M := by rw [← hM]; ring
  have b1 : u * v ≤ 1 := by nlinarith
  have b2 : -1 ≤ u * v := by nlinarith
  have s1 : u * H + v * W ≤ 280 := by linarith
  have s2 : -280 ≤ u * H + v * W := by linarith
  have s3 : (u * H - v * W) ^ 2 ≤ 1400 ^ 2 := by
    have : (u * H + v * W) ^ 2 ≤ 280 ^ 2 := sq_le_sq' (by linarith) s1
    nlinarith
  obtain ⟨t1, t2⟩ := abs_le_of_sq_le_sq' s3 (by norm_num)
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- divide by a side of length at least `n / 7` -/
theorem dev_small {n H u c : ℝ} (hn : 10 ^ 6 ≤ n) (hc : 1 / 7 ≤ c) (hH : H = c * n)
    (h : |u * H| ≤ 1000) : |u| < 1 / 100 := by
  have h0 : n / 7 ≤ H := by rw [hH]; nlinarith
  have hp : 0 < H := by linarith
  rw [abs_mul, abs_of_pos hp] at h
  by_contra hu
  push Not at hu
  nlinarith

theorem sq19 (x q : ℤ) (hq : 0 < q) : x ^ 2 ≠ 19 * q ^ 2 := by
  intro h
  have hi : Irrational (√((19 : ℕ) : ℝ)) := Nat.Prime.irrational_sqrt (by norm_num)
  apply hi
  refine ⟨|(x : ℚ) / q|, ?_⟩
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h' : (x : ℝ) ^ 2 = 19 * (q : ℝ) ^ 2 := by exact_mod_cast h
  push_cast
  rw [← Real.sqrt_sq_eq_abs]
  congr 1
  rw [div_pow, h']; field_simp

theorem int_zero (z : ℤ) (h : |(z : ℝ)| < 1) : z = 0 := by
  have : |z| < 1 := by exact_mod_cast h
  exact Int.abs_lt_one_iff.1 this

set_option maxHeartbeats 400000 in
theorem blaZ (n a b c d e f : ℤ) (hn : 10 ^ 6 ≤ n) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hcn : c < n) (hd : 0 < d) (hde : d < e) (hef : e < f) (hfn : f < n) (A : Fin 7 → ℤ)
    (hA0 : A 0 = (n - a) * d) (hA1 : A 1 = a * f) (hA2 : A 2 = c * (n - f))
    (hA3 : A 3 = (n - c) * (n - e)) (hA4 : A 4 = (n - b) * (e - d))
    (hA5 : A 5 = (b - a) * (f - d)) (hA6 : A 6 = (c - b) * (f - e))
    (hnear : ∀ i j, A i ≤ A j + 279) : False := by
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = 19 := ⟨√19, Real.sqrt_nonneg _, Real.sq_sqrt (by norm_num)⟩
  have s1 : 4.35 < s := by nlinarith
  have s2 : s < 4.36 := by nlinarith
  have hsum : A 0 + A 1 + A 2 + A 3 + A 4 + A 5 + A 6 = n ^ 2 := by
    rw [hA0, hA1, hA2, hA3, hA4, hA5, hA6]; ring
  have hup : ∀ i, 7 * A i ≤ n ^ 2 + 7 * 279 := fun i => by
    linarith [hnear i 0, hnear i 1, hnear i 2, hnear i 3, hnear i 4, hnear i 5, hnear i 6]
  have hlo : ∀ i, n ^ 2 - 7 * 279 ≤ 7 * A i := fun i => by
    linarith [hnear 0 i, hnear 1 i, hnear 2 i, hnear 3 i, hnear 4 i, hnear 5 i, hnear 6 i]
  have hup' : ∀ i, (A i : ℝ) ≤ (n : ℝ) ^ 2 / 7 + 279 := fun i => by
    have : (7 : ℝ) * A i ≤ (n : ℝ) ^ 2 + 7 * 279 := by exact_mod_cast hup i
    linarith
  have hlo' : ∀ i, (n : ℝ) ^ 2 / 7 - 279 ≤ (A i : ℝ) := fun i => by
    have : (n : ℝ) ^ 2 - 7 * 279 ≤ (7 : ℝ) * A i := by exact_mod_cast hlo i
    linarith
  have hnR : (10 : ℝ) ^ 6 ≤ n := by exact_mod_cast hn
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  have hbc' : (b : ℝ) < c := by exact_mod_cast hbc
  have hcn' : (c : ℝ) < n := by exact_mod_cast hcn
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hde' : (d : ℝ) < e := by exact_mod_cast hde
  have hef' : (e : ℝ) < f := by exact_mod_cast hef
  have hfn' : (f : ℝ) < n := by exact_mod_cast hfn
  have hA0' : (A 0 : ℝ) = (n - a) * d := by exact_mod_cast hA0
  have hA1' : (A 1 : ℝ) = a * f := by exact_mod_cast hA1
  have hA2' : (A 2 : ℝ) = c * (n - f) := by exact_mod_cast hA2
  have hA3' : (A 3 : ℝ) = (n - c) * (n - e) := by exact_mod_cast hA3
  have hA4' : (A 4 : ℝ) = (n - b) * (e - d) := by exact_mod_cast hA4
  have hA5' : (A 5 : ℝ) = (b - a) * (f - d) := by exact_mod_cast hA5
  have hA6' : (A 6 : ℝ) = (c - b) * (f - e) := by exact_mod_cast hA6
  clear hA0 hA1 hA2 hA3 hA4 hA6 hsum
  set N : ℝ := (n : ℝ) with hN
  have hN0 : 0 < N := by linarith
  obtain ⟨M, hM⟩ : ∃ M, M = N ^ 2 / 7 := ⟨_, rfl⟩
  have hM1 : 10 ^ 6 ≤ M := by rw [hM]; nlinarith
  rw [← hM] at hup' hlo'
  -- the exact solution
  have key : ∀ (i : Fin 7) (W H w h : ℝ), 0 < W → 0 < H → W * H = M → 0 < w → 0 < h →
      (A i : ℝ) = w * h → (w - W) * (h - H) * M ≤ 279 ^ 2 ∧
      (-(6 * 279 ^ 2) ≤ (w - W) * (h - H) * M → |(w - W) * H| ≤ 1000 ∧ |(h - H) * W| ≤ 1000) := by
    intro i W H w h hW hH hWH hw hh hAi
    have h1 : (W + (w - W)) * (H + (h - H)) ≤ M + 279 := by
      have := hup' i; rw [hAi] at this; linarith
    have h2 : M - 279 ≤ (W + (w - W)) * (H + (h - H)) := by
      have := hlo' i; rw [hAi] at this; linarith
    have h3 := dev_up hW hH hWH (by linarith) (by linarith) h1 h2
    exact ⟨h3, fun h4 => dev_bd hWH hM1 h1 h2 h3 h4⟩
  have P : ∀ x : ℝ, 0 < x → 0 < x * N := fun x hx => mul_pos hx hN0
  obtain ⟨u0, v0⟩ := key 0 ((8 + s) / 15 * N) ((8 - s) / 21 * N) _ _ (P _ (by linarith)) (P _ (by linarith))
    (by rw [hM]; linear_combination (-N ^ 2 / 315) * hs) (by linarith) hd' hA0'
  obtain ⟨u1, v1⟩ := key 1 ((7 - s) / 15 * N) ((7 + s) / 14 * N) _ _ (P _ (by linarith)) (P _ (by linarith))
    (by rw [hM]; linear_combination (-N ^ 2 / 210) * hs) ha' (by linarith) hA1'
  obtain ⟨u2, v2⟩ := key 2 ((7 + s) / 15 * N) ((7 - s) / 14 * N) _ _ (P _ (by linarith)) (P _ (by linarith))
    (by rw [hM]; linear_combination (-N ^ 2 / 210) * hs) (by linarith) (by linarith) hA2'
  obtain ⟨u3, v3⟩ := key 3 ((8 - s) / 15 * N) ((8 + s) / 21 * N) _ _ (P _ (by linarith)) (P _ (by linarith))
    (by rw [hM]; linear_combination (-N ^ 2 / 315) * hs) (by linarith) (by linarith) hA3'
  obtain ⟨u4, v4⟩ := key 4 (3 / 5 * N) (5 / 21 * N) _ _ (P _ (by norm_num)) (P _ (by norm_num))
    (by rw [hM]; ring) (by linarith) (by linarith) hA4'
  obtain ⟨u5, v5⟩ := key 5 ((s - 1) / 15 * N) ((5 + 5 * s) / 42 * N) _ _ (P _ (by linarith)) (P _ (by linarith))
    (by rw [hM]; linear_combination (N ^ 2 / 126) * hs) (by linarith) (by linarith) hA5'
  obtain ⟨u6, v6⟩ := key 6 ((1 + s) / 15 * N) ((5 * s - 5) / 42 * N) _ _ (P _ (by linarith)) (P _ (by linarith))
    (by rw [hM]; linear_combination (N ^ 2 / 126) * hs) (by linarith) (by linarith) hA6'
  -- the products of the deviations add up to zero
  have hz : ((N - a) - (8 + s) / 15 * N) * (d - (8 - s) / 21 * N) * M +
      (a - (7 - s) / 15 * N) * (f - (7 + s) / 14 * N) * M +
      (c - (7 + s) / 15 * N) * ((N - f) - (7 - s) / 14 * N) * M +
      ((N - c) - (8 - s) / 15 * N) * ((N - e) - (8 + s) / 21 * N) * M +
      ((N - b) - 3 / 5 * N) * ((e - d) - 5 / 21 * N) * M +
      ((b - a) - (s - 1) / 15 * N) * ((f - d) - (5 + 5 * s) / 42 * N) * M +
      ((c - b) - (1 + s) / 15 * N) * ((f - e) - (5 * s - 5) / 42 * N) * M = 0 := by ring
  obtain ⟨x0, y0⟩ := v0 (by linarith)
  obtain ⟨x1, y1⟩ := v1 (by linarith)
  obtain ⟨x2, y2⟩ := v2 (by linarith)
  obtain ⟨x4, y4⟩ := v4 (by linarith)
  have da := dev_small hnR (by linarith : (1:ℝ) / 7 ≤ (7 + s) / 14) rfl x1
  have df := dev_small hnR (by linarith : (1:ℝ) / 7 ≤ (7 - s) / 15) rfl y1
  have dc := dev_small hnR (by linarith : (1:ℝ) / 7 ≤ (7 - s) / 14) rfl x2
  have dd := dev_small hnR (by linarith : (1:ℝ) / 7 ≤ (8 + s) / 15) rfl y0
  have db := dev_small hnR (by norm_num : (1:ℝ) / 7 ≤ 5 / 21) rfl x4
  have de := dev_small hnR (by norm_num : (1:ℝ) / 7 ≤ 3 / 5) rfl y4
  rw [abs_lt] at da df dc dd db de
  have r1 : 5 * b - 2 * n = 0 := int_zero _ (by
    push_cast; rw [← hN, abs_lt]; constructor <;> linarith [db.1, db.2])
  have r2 : 21 * (e - d) - 5 * n = 0 := int_zero _ (by
    push_cast; rw [← hN, abs_lt]; constructor <;> linarith [de.1, de.2])
  have r3 : 21 * d - 15 * a - n = 0 := int_zero _ (by
    push_cast; rw [← hN, abs_lt]; constructor <;> linarith [da.1, da.2, dd.1, dd.2])
  have r4 : 14 * f + 15 * a - 14 * n = 0 := int_zero _ (by
    push_cast; rw [← hN, abs_lt]; constructor <;> linarith [da.1, da.2, df.1, df.2])
  -- the lattice of integer points
  obtain ⟨q, hq⟩ : ∃ q, n = 105 * q := ⟨n / 105, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, a = 14 * t := ⟨a / 14, by omega⟩
  have hb : b = 42 * q := by omega
  have hd2 : d = 10 * t + 5 * q := by omega
  have hf : f = 105 * q - 15 * t := by omega
  sorry
end Swarm
