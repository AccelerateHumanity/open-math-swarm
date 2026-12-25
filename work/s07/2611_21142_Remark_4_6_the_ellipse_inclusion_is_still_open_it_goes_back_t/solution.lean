import Mathlib

namespace Swarm

open Matrix

open scoped Classical in
/-- `f_n(z) = det(A(P_n) - z I)`, where `A(P_n)` is the adjacency matrix of the path graph on
`n` vertices. -/
noncomputable def pathChar (n : ℕ) (z : ℂ) : ℂ :=
  ((SimpleGraph.pathGraph n).adjMatrix ℂ - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det

/-- Ellipse inclusion for the solutions of `f_n(z) = F_{n+1}` (Davis-Farnsworth, arXiv:2510.02008;
Gullerud-Johnson-Mbirika, arXiv:2201.08490, Conjecture 5.5; stated as open in Oyengo,
arXiv:2611.21142, Remark 4.6): for every `n ≥ 1`, every complex solution `z` of
`det(A(P_n) - z I) = F_{n+1}` lies in the closed ellipse `x^2/5 + y^2 ≤ 1`. -/
def Statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, pathChar n z = (Nat.fib (n + 1) : ℂ) →
    z.re ^ 2 / 5 + z.im ^ 2 ≤ 1

/-- Explicit tridiagonal matrix. -/
noncomputable def tri (z : ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i = j then -z else
    if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

lemma pathChar_eq (n : ℕ) (z : ℂ) : pathChar n z = (tri z n).det := by
  unfold pathChar
  congr 1
  ext i j
  by_cases h : i = j
  · subst h; simp [tri]
  · simp [tri, h, SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj]

lemma tri_rec (z : ℂ) (n : ℕ) :
    (tri z (n + 2)).det = -z * (tri z (n + 1)).det - (tri z n).det := by
  have h1 : (tri z (n + 2)).submatrix Fin.succ (Fin.succAbove 0) = tri z (n + 1) := by
    ext i j
    simp [tri, Fin.ext_iff]
  have h2 : ((tri z (n + 2)).submatrix Fin.succ (Fin.succAbove 1)).det = (tri z n).det := by
    rw [det_succ_column_zero, Fin.sum_univ_succ]
    have h0 : ∀ i : Fin n, (tri z (n + 2)).submatrix Fin.succ (Fin.succAbove 1) i.succ 0 = 0 := by
      intro i
      simp [tri, Fin.ext_iff, Fin.succAbove]
    have h3 : ((tri z (n + 2)).submatrix Fin.succ (Fin.succAbove 1)).submatrix
        (Fin.succAbove 0) Fin.succ = tri z n := by
      ext i j
      simp [tri, Fin.ext_iff, Fin.succAbove, Fin.lt_def]
    have h4 : (tri z (n + 2)).submatrix Fin.succ (Fin.succAbove 1) 0 0 = 1 := by
      simp [tri, Fin.ext_iff, Fin.succAbove]
    simp only [h0, h3, h4]
    simp
  rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h5 : ∀ j : Fin n, tri z (n + 2) 0 j.succ.succ = 0 := by
    intro j
    simp [tri, Fin.ext_iff]
  have h6 : tri z (n + 2) 0 0 = -z := by simp [tri]
  have h7 : tri z (n + 2) 0 (Fin.succ 0) = 1 := by simp [tri, Fin.ext_iff]
  have h8 : (Fin.succ (0 : Fin (n + 1))) = 1 := rfl
  simp only [h5, h6, h7]
  rw [h1, h8, h2]
  simp
  ring

lemma tri_sin (θ : ℂ) : ∀ n : ℕ,
    (tri (-(2 * Complex.cos θ)) n).det * Complex.sin θ = Complex.sin ((n + 1 : ℕ) * θ) ∧
    (tri (-(2 * Complex.cos θ)) (n + 1)).det * Complex.sin θ
      = Complex.sin ((n + 2 : ℕ) * θ) := by
  intro n
  induction n with
  | zero =>
    constructor
    · simp
    · simp [tri, Complex.sin_two_mul]; ring
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [tri_rec]
    have e1 : Complex.sin ((n + 1 + 2 : ℕ) * θ) + Complex.sin ((n + 1 : ℕ) * θ)
        = 2 * Complex.cos θ * Complex.sin ((n + 2 : ℕ) * θ) := by
      have a1 : ((n + 1 + 2 : ℕ) : ℂ) * θ = (n + 2 : ℕ) * θ + θ := by push_cast; ring
      have a2 : ((n + 1 : ℕ) : ℂ) * θ = (n + 2 : ℕ) * θ - θ := by push_cast; ring
      rw [a1, a2, Complex.sin_add, Complex.sin_sub]; ring
    linear_combination 2 * Complex.cos θ * ih.2 - ih.1 - e1

/-- `cosh (N t) / cosh t` is strictly increasing on `t > 0`. -/
lemma cosh_ratio (N t u : ℝ) (hN : 1 < N) (hu : 0 < u) (h : u < t) :
    Real.cosh (N * u) * Real.cosh t < Real.cosh (N * t) * Real.cosh u := by
  have e1 := Real.cosh_add (N * u) t
  have e2 := Real.cosh_sub (N * u) t
  have e3 := Real.cosh_add (N * t) u
  have e4 := Real.cosh_sub (N * t) u
  have hp : 0 < (N - 1) * (t - u) := mul_pos (by linarith) (by linarith)
  have hq : 0 < (N + 1) * (t - u) := mul_pos (by linarith) (by linarith)
  have hr : 0 < (N - 1) * (t + u) := mul_pos (by linarith) (by linarith)
  have hNu : 0 < N * u := by positivity
  have k1 : Real.cosh (N * u + t) < Real.cosh (N * t + u) := by
    rw [Real.cosh_lt_cosh, abs_of_pos (by linarith), abs_of_pos (by nlinarith)]
    nlinarith
  have k2 : Real.cosh (N * u - t) < Real.cosh (N * t - u) := by
    rw [Real.cosh_lt_cosh, abs_of_pos (show 0 < N * t - u by nlinarith), abs_lt]
    constructor <;> nlinarith
  linarith

lemma cosh_log_phi : Real.cosh (Real.log Real.goldenRatio) = √5 / 2 := by
  rw [Real.cosh_log Real.goldenRatio_pos, Real.inv_goldenRatio, Real.goldenRatio,
    Real.goldenConj]
  ring

lemma sinh_log_phi : Real.sinh (Real.log Real.goldenRatio) = 1 / 2 := by
  rw [Real.sinh_log Real.goldenRatio_pos, Real.inv_goldenRatio, Real.goldenRatio,
    Real.goldenConj]
  ring

lemma fib_le (N : ℕ) : (Nat.fib N : ℝ) * (√5 / 2)
    ≤ Real.cosh (N * Real.log Real.goldenRatio) := by
  have h5 : (0 : ℝ) < √5 := by positivity
  have hφ := Real.goldenRatio_pos
  have e : Real.exp (N * Real.log Real.goldenRatio) = Real.goldenRatio ^ N := by
    rw [Real.exp_nat_mul, Real.exp_log hφ]
  have hψ : -(Real.goldenConj ^ N) ≤ (Real.goldenRatio ^ N)⁻¹ := by
    rw [← inv_pow, Real.inv_goldenRatio]
    calc -(Real.goldenConj ^ N) ≤ |Real.goldenConj ^ N| := neg_le_abs _
      _ = |(-Real.goldenConj) ^ N| := by rw [abs_pow, abs_pow, abs_neg]
      _ = (-Real.goldenConj) ^ N := abs_of_nonneg (pow_nonneg (by linarith [Real.goldenConj_neg]) _)
  rw [Real.coe_fib_eq, Real.cosh_eq, Real.exp_neg, e]
  have : (Real.goldenRatio ^ N - Real.goldenConj ^ N) / √5 * (√5 / 2)
      = (Real.goldenRatio ^ N - Real.goldenConj ^ N) / 2 := by
    field_simp
  rw [this]
  linarith

/-- Above the level `log φ`, both hyperbolic quotients exceed the Fibonacci number. -/
lemma key (N : ℕ) (hN : 2 ≤ N) (t : ℝ) (ht : Real.log Real.goldenRatio < t) :
    (Nat.fib N : ℝ) * Real.cosh t < Real.cosh (N * t) ∧
    (Nat.fib N : ℝ) * Real.sinh t < Real.sinh (N * t) := by
  have hu : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have h5 : (0 : ℝ) < √5 := by positivity
  have h1 := cosh_ratio N t _ hN1 hu ht
  rw [cosh_log_phi] at h1
  have h2 := fib_le N
  have hc := Real.cosh_pos t
  have hs : 0 < Real.sinh t := Real.sinh_pos_iff.2 (hu.trans ht)
  have h3 : (Nat.fib N : ℝ) * Real.cosh t < Real.cosh (N * t) := by
    have := mul_le_mul_of_nonneg_right h2 hc.le
    have h' : ((Nat.fib N : ℝ) * Real.cosh t) * (√5 / 2) < Real.cosh (N * t) * (√5 / 2) := by
      linarith
    exact lt_of_mul_lt_mul_right h' (by positivity)
  refine ⟨h3, ?_⟩
  have h4 : 0 < Real.sinh (N * t - t) := by
    apply Real.sinh_pos_iff.2
    nlinarith [hu.trans ht]
  rw [Real.sinh_sub] at h4
  have h6 := mul_lt_mul_of_pos_right h3 hs
  have h' : ((Nat.fib N : ℝ) * Real.sinh t) * Real.cosh t < Real.sinh (N * t) * Real.cosh t := by
    linarith
  exact lt_of_mul_lt_mul_right h' hc.le

lemma sin_re' (z : ℂ) : (Complex.sin z).re = Real.sin z.re * Real.cosh z.im := by
  rw [Complex.sin_eq, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh]
  simp [-Complex.ofReal_sin, -Complex.ofReal_cos, -Complex.ofReal_sinh, -Complex.ofReal_cosh]

lemma sin_im' (z : ℂ) : (Complex.sin z).im = Real.cos z.re * Real.sinh z.im := by
  rw [Complex.sin_eq, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh]
  simp [-Complex.ofReal_sin, -Complex.ofReal_cos, -Complex.ofReal_sinh, -Complex.ofReal_cosh]

lemma cos_re' (z : ℂ) : (Complex.cos z).re = Real.cos z.re * Real.cosh z.im := by
  rw [Complex.cos_eq, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh]
  simp [-Complex.ofReal_sin, -Complex.ofReal_cos, -Complex.ofReal_sinh, -Complex.ofReal_cosh]

lemma cos_im' (z : ℂ) : (Complex.cos z).im = -(Real.sin z.re * Real.sinh z.im) := by
  rw [Complex.cos_eq, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh]
  simp [-Complex.ofReal_sin, -Complex.ofReal_cos, -Complex.ofReal_sinh, -Complex.ofReal_cosh]

/-- The equation `sin (N θ) = F_N sin θ` has no solution with `Im θ > log φ`. -/
lemma no_sol (N : ℕ) (hN : 2 ≤ N) (θ : ℂ)
    (h : Complex.sin (N * θ) = (Nat.fib N : ℂ) * Complex.sin θ) :
    θ.im ≤ Real.log Real.goldenRatio := by
  by_contra hlt
  push Not at hlt
  obtain ⟨k1, k2⟩ := key N hN _ hlt
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  have a1 : ((N : ℂ) * θ).re = N * θ.re := by simp
  have a2 : ((N : ℂ) * θ).im = N * θ.im := by simp
  have b1 : ((Nat.fib N : ℂ) * Complex.sin θ).re = Nat.fib N * (Complex.sin θ).re := by simp
  have b2 : ((Nat.fib N : ℂ) * Complex.sin θ).im = Nat.fib N * (Complex.sin θ).im := by simp
  rw [b1, sin_re', sin_re', a1, a2] at hre
  rw [b2, sin_im', sin_im', a1, a2] at him
  have hF : (0 : ℝ) ≤ Nat.fib N := Nat.cast_nonneg _
  have hc := Real.cosh_pos θ.im
  have hs : 0 < Real.sinh θ.im := Real.sinh_pos_iff.2
    ((Real.log_pos Real.one_lt_goldenRatio).trans hlt)
  set t := θ.im
  set s := θ.re
  have aux : ∀ p q A B : ℝ, 0 ≤ B → B < A → p * A = q * B →
      p ^ 2 ≤ q ^ 2 ∧ (q ≠ 0 → p ^ 2 < q ^ 2) := by
    intro p q A B hB hBA e
    have hA : 0 < A := lt_of_le_of_lt hB hBA
    have e2 : p ^ 2 * A ^ 2 = q ^ 2 * B ^ 2 := by rw [← mul_pow, ← mul_pow, e]
    have hsq : B ^ 2 < A ^ 2 := by nlinarith
    have hA2 : 0 < A ^ 2 := by positivity
    constructor
    · nlinarith [sq_nonneg q, sq_nonneg p]
    · intro hq
      have hq2 : 0 < q ^ 2 := by positivity
      have := mul_lt_mul_of_pos_left hsq hq2
      exact lt_of_mul_lt_mul_right (by linarith : p ^ 2 * A ^ 2 < q ^ 2 * A ^ 2) hA2.le
  obtain ⟨u1, u2⟩ := aux (Real.sin (N * s)) (Real.sin s) _ _ (by positivity) k1
    (by linarith)
  obtain ⟨v1, v2⟩ := aux (Real.cos (N * s)) (Real.cos s) _ _ (by positivity) k2
    (by linarith)
  have p1 := Real.sin_sq_add_cos_sq (N * s)
  have p2 := Real.sin_sq_add_cos_sq s
  by_cases h0 : Real.sin s = 0
  · have : Real.cos s ≠ 0 := by
      intro h1; rw [h0, h1] at p2; norm_num at p2
    linarith [v2 this]
  · linarith [u2 h0]

theorem solution : Statement := by
  intro n hn z hz
  obtain ⟨θ, hθ⟩ := Complex.cos_surjective (-z / 2)
  have hz' : z = -(2 * Complex.cos θ) := by rw [hθ]; ring
  have hs := (tri_sin θ n).1
  rw [← hz', ← pathChar_eq, hz] at hs
  have h1 := no_sol (n + 1) (by omega) θ hs.symm
  have h2 := no_sol (n + 1) (by omega) (-θ) (by
    rw [mul_neg, Complex.sin_neg, Complex.sin_neg, ← hs]; ring)
  rw [Complex.neg_im] at h2
  have hu : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have habs : |θ.im| ≤ |Real.log Real.goldenRatio| := by
    rw [abs_of_pos hu, abs_le]; constructor <;> linarith
  have hcosh := Real.cosh_le_cosh.2 habs
  rw [cosh_log_phi] at hcosh
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hc2 : Real.cosh θ.im ^ 2 ≤ 5 / 4 := by
    have := pow_le_pow_left₀ (Real.cosh_pos θ.im).le hcosh 2
    rw [div_pow, h5] at this
    linarith
  have hsh := Real.cosh_sq θ.im
  have e1 : z.re = -(2 * (Real.cos θ.re * Real.cosh θ.im)) := by
    rw [hz']; simp [cos_re']
  have e2 : z.im = 2 * (Real.sin θ.re * Real.sinh θ.im) := by
    rw [hz']; simp [cos_im']
  have p := Real.sin_sq_add_cos_sq θ.re
  rw [e1, e2]
  have m1 := mul_le_mul_of_nonneg_left hc2 (sq_nonneg (Real.cos θ.re))
  have m2 := mul_le_mul_of_nonneg_left (show Real.sinh θ.im ^ 2 ≤ 1 / 4 by linarith)
    (sq_nonneg (Real.sin θ.re))
  nlinarith

end Swarm
