import Mathlib

namespace Swarm

open Finset ProbabilityTheory

/-- The success probability `1 / n`, as an element of the unit interval. -/
noncomputable def invProb (n : ℕ) : unitInterval :=
  ⟨1 / (n : ℝ), by positivity, by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast h⟩

/-- `q_n = inf_{t ≥ 1} P[Y_t < t]`, where `Y_t` has the binomial distribution with `t n - 1` trials
and success probability `1 / n`. The infimum runs over the positive integers `t`. -/
noncomputable def q (n : ℕ) : ℝ :=
  ⨅ t : ℕ+, (ProbabilityTheory.binomial ((t : ℕ) * n - 1) (invProb n)).real {y : ℕ | y < (t : ℕ)}

/-- Conjecture in Remark 2 of "Fair Division via Quantile Shares" (arXiv:2312.01874): for every
`n ≥ 2`, `q_n = (1 - 1/n)^(n-1)`, which is the value of `P[Y_t < t]` at `t = 1`. -/
def Statement : Prop :=
  ∀ n : ℕ, 2 ≤ n → q n = (1 - 1 / (n : ℝ)) ^ (n - 1)

/-- The sum of the first `t` binomial probabilities with `N` trials. -/
noncomputable def tail (N t : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ range t, (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)

/-- `1 + r + ... + r^(m-1)`. -/
noncomputable def T (m : ℕ) (r : ℝ) : ℝ := ∑ i ∈ range m, r ^ i

/-- `1 + 2 r + ... + m r^(m-1)`. -/
noncomputable def P (m : ℕ) (r : ℝ) : ℝ := ∑ i ∈ range m, ((i : ℝ) + 1) * r ^ i

lemma T_succ (m : ℕ) (r : ℝ) : T (m + 1) r = T m r + r ^ m := by
  simp [T, sum_range_succ]

lemma T_succ' (m : ℕ) (r : ℝ) : T (m + 1) r = 1 + r * T m r := by
  simp only [T, sum_range_succ', mul_sum, pow_zero]
  rw [add_comm]; congr 1
  exact sum_congr rfl fun i _ => by ring

lemma P_succ (m : ℕ) (r : ℝ) : P (m + 1) r = P m r + ((m : ℝ) + 1) * r ^ m := by
  simp [P, sum_range_succ]

lemma T_deriv (m : ℕ) (r : ℝ) : HasDerivAt (T (m + 1)) (P m r) r := by
  induction m with
  | zero =>
    have : T (0 + 1) = fun _ => (1 : ℝ) := by funext x; simp [T]
    rw [this]; simpa [P] using hasDerivAt_const r (1 : ℝ)
  | succ m ih =>
    have : T (m + 1 + 1) = fun x => T (m + 1) x + x ^ (m + 1) := by funext x; exact T_succ _ _
    rw [this, P_succ]
    have h := ih.add (hasDerivAt_pow (m + 1) r)
    convert h using 1
    push_cast; simp

lemma P_identity (m : ℕ) (r : ℝ) : (1 - r) * P m r = T m r - m * r ^ m := by
  induction m with
  | zero => simp [P, T]
  | succ m ih => rw [P_succ, T_succ, mul_add, ih]; push_cast; ring

lemma T_pos (m : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 < T (m + 1) r := by
  rw [T_succ']
  have : 0 ≤ T m r := sum_nonneg fun i _ => pow_nonneg hr i
  positivity

lemma pow_cross {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) {i j : ℕ} (hij : j ≤ i) :
    u ^ i * v ^ j ≤ v ^ i * u ^ j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  have h : u ^ d ≤ v ^ d := pow_le_pow_left₀ hu huv d
  have h2 : 0 ≤ u ^ j * v ^ j := mul_nonneg (pow_nonneg hu j) (pow_nonneg (hu.trans huv) j)
  calc u ^ (j + d) * v ^ j = (u ^ j * v ^ j) * u ^ d := by ring
    _ ≤ (u ^ j * v ^ j) * v ^ d := mul_le_mul_of_nonneg_left h h2
    _ = _ := by ring

/-- `P / T` is nondecreasing. -/
lemma P_T_cross (m : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    P m u * T m v ≤ P m v * T m u := by
  induction m with
  | zero => simp [P]
  | succ m ih =>
    have key : 0 ≤ ∑ j ∈ range m, ((m : ℝ) - j) * (v ^ m * u ^ j - u ^ m * v ^ j) := by
      refine sum_nonneg fun j hj => ?_
      have hj' := (mem_range.mp hj).le
      have h1 : (j : ℝ) ≤ m := by exact_mod_cast hj'
      exact mul_nonneg (by linarith) (by linarith [pow_cross hu huv hj'])
    have e : ∑ j ∈ range m, ((m : ℝ) - j) * (v ^ m * u ^ j - u ^ m * v ^ j)
        = ((m : ℝ) + 1) * v ^ m * T m u - v ^ m * P m u
          - ((m : ℝ) + 1) * u ^ m * T m v + u ^ m * P m v := by
      simp only [T, P, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [e] at key
    rw [P_succ, P_succ, T_succ, T_succ]
    nlinarith [ih, key]

/-- Derivative of the binomial tail in the success probability. -/
lemma tail_deriv (N k : ℕ) (hk : k + 1 ≤ N) (p : ℝ) :
    HasDerivAt (tail N (k + 1))
      (-(((N - k : ℕ) : ℝ) * (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k - 1))) p := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
    simpa using (hasDerivAt_id p).const_sub 1
  induction k with
  | zero =>
    have : tail N (0 + 1) = fun x => (1 - x) ^ N := by funext x; simp [tail]
    rw [this]
    convert h1.pow N using 1
    simp
  | succ k ih =>
    have e : tail N (k + 1 + 1) = fun x => tail N (k + 1) x +
        (N.choose (k + 1) : ℝ) * x ^ (k + 1) * (1 - x) ^ (N - (k + 1)) := by
      funext x; simp only [tail]; rw [sum_range_succ]
    rw [e]
    have h2 := (ih (by omega)).add
      (((hasDerivAt_pow (k + 1) p).const_mul (N.choose (k + 1) : ℝ)).mul (h1.pow (N - (k + 1))))
    refine h2.congr_deriv ?_
    have hc : (N.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = (N.choose k : ℝ) * ((N - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq N k
    have e1 : N - k - 1 = N - (k + 1) := by omega
    simp only [e1, Nat.add_sub_cancel, Pi.pow_apply]
    push_cast
    linear_combination (p ^ k * (1 - p) ^ (N - (k + 1))) * hc

/-- The lower branch `r^m / (1 + ... + r^m)`, with `m = l + 1`. -/
noncomputable def X (l : ℕ) (r : ℝ) : ℝ := r ^ (l + 1) / T (l + 2) r

/-- The upper branch `1 / (1 + ... + r^m)`, with `m = l + 1`. -/
noncomputable def Y (l : ℕ) (r : ℝ) : ℝ := 1 / T (l + 2) r

/-- The common value `x (1 - x)^m` at the two branches. -/
noncomputable def phi (l : ℕ) (r : ℝ) : ℝ := X l r * (1 - X l r) ^ (l + 1)

/-- The nonnegative weight in the derivative. -/
noncomputable def W (l : ℕ) (r : ℝ) : ℝ := (r * T (l + 1) r / T (l + 2) r) ^ l / T (l + 2) r ^ 2

lemma one_sub_X (l : ℕ) {r : ℝ} (hr : 0 ≤ r) : 1 - X l r = T (l + 1) r / T (l + 2) r := by
  have h := (T_pos (l + 1) hr).ne'
  rw [X, eq_div_iff h, sub_mul, div_mul_cancel₀ _ h, T_succ (l + 1)]; ring

lemma one_sub_Y (l : ℕ) {r : ℝ} (hr : 0 ≤ r) : 1 - Y l r = r * T (l + 1) r / T (l + 2) r := by
  have h := (T_pos (l + 1) hr).ne'
  rw [Y, eq_div_iff h, sub_mul, div_mul_cancel₀ _ h, T_succ' (l + 1)]; ring

lemma phi_eq_Y (l : ℕ) {r : ℝ} (hr : 0 ≤ r) : phi l r = Y l r * (1 - Y l r) ^ (l + 1) := by
  rw [phi, one_sub_X l hr, one_sub_Y l hr, X, Y, mul_div_assoc, mul_pow]; ring

lemma X_deriv (l : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (X l) (r ^ l * (((l : ℝ) + 2) * T (l + 1) r - P (l + 1) r) / T (l + 2) r ^ 2) r := by
  have h := (T_pos (l + 1) hr).ne'
  have h2 := (hasDerivAt_pow (l + 1) r).div (T_deriv (l + 1) r) h
  refine h2.congr_deriv ?_
  congr 1
  have hi := P_identity (l + 1) r
  have hs := T_succ (l + 1) r
  rw [show l + 1 + 1 = l + 2 from rfl] at *
  rw [hs]
  simp only [Nat.add_sub_cancel]
  push_cast at *
  linear_combination (r ^ l) * hi

lemma Y_deriv (l : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (Y l) (-(P (l + 1) r) / T (l + 2) r ^ 2) r := by
  have h := (T_pos (l + 1) hr).ne'
  have h2 := (hasDerivAt_const r (1 : ℝ)).div (T_deriv (l + 1) r) h
  exact h2.congr_deriv (by simp)

/-- The number of trials `t n - 1` with `t = k + 1`, `n = l + 2`. -/
def tr (l k : ℕ) : ℕ := k + (k * (l + 1) + l) + 1

/-- The normalising constant of the derivative. -/
noncomputable def D (l k : ℕ) : ℝ := ((tr l k - k : ℕ) : ℝ) * ((tr l k).choose k : ℝ)

lemma D_pos (l k : ℕ) : 0 < D l k := by
  have h1 : 0 < tr l k - k := by unfold tr; omega
  have h2 : 0 < (tr l k).choose k := Nat.choose_pos (by unfold tr; omega)
  unfold D; positivity

/-- The comparison function. -/
noncomputable def K (l k : ℕ) (a r : ℝ) : ℝ :=
  (1 - a) * tail (tr l k) (k + 1) (Y l r) - a * (1 - tail (tr l k) (k + 1) (X l r))

lemma K_deriv (l k : ℕ) (a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (K l k a)
      (D l k * phi l r ^ k * W l r * (P (l + 1) r - a * ((l : ℝ) + 2) * T (l + 1) r)) r := by
  have hN : k + 1 ≤ tr l k := by unfold tr; omega
  have hX := (tail_deriv (tr l k) k hN (X l r)).comp r (X_deriv l hr)
  have hY := (tail_deriv (tr l k) k hN (Y l r)).comp r (Y_deriv l hr)
  have h := (hY.const_mul (1 - a)).sub ((hX.const_sub 1).const_mul a)
  refine h.congr_deriv ?_
  have e : tr l k - k - 1 = (l + 1) * k + l := by unfold tr; ring_nf; omega
  have eX : X l r ^ k * (1 - X l r) ^ ((l + 1) * k + l)
      = phi l r ^ k * (T (l + 1) r / T (l + 2) r) ^ l := by
    rw [phi, pow_add, pow_mul, mul_pow, ← one_sub_X l hr]; ring
  have eY : Y l r ^ k * (1 - Y l r) ^ ((l + 1) * k + l)
      = phi l r ^ k * (r * T (l + 1) r / T (l + 2) r) ^ l := by
    rw [phi_eq_Y l hr, pow_add, pow_mul, mul_pow, ← one_sub_Y l hr]; ring
  rw [e, mul_assoc _ (X l r ^ k), mul_assoc _ (Y l r ^ k), eX, eY, W, D, mul_div_assoc r, mul_pow]
  ring

lemma X_mono (l : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : X l u ≤ X l v := by
  rw [X, X, div_le_div_iff₀ (T_pos _ hu) (T_pos _ (hu.trans huv))]
  simp only [T, mul_sum]
  exact sum_le_sum fun i hi => pow_cross hu huv (by have := mem_range.mp hi; omega)

lemma T_one (m : ℕ) : T m 1 = m := by simp [T]

lemma X_one (l : ℕ) : X l 1 = 1 / ((l : ℝ) + 2) := by
  rw [X, T_one]; push_cast; simp

lemma Y_one (l : ℕ) : Y l 1 = 1 / ((l : ℝ) + 2) := by
  rw [Y, T_one]; push_cast; simp

lemma T_zero (m : ℕ) : T (m + 1) 0 = 1 := by rw [T_succ']; simp

lemma psi_mono (l : ℕ) :
    MonotoneOn (fun x : ℝ => x * (1 - x) ^ (l + 1)) (Set.Icc 0 (1 / ((l : ℝ) + 2))) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x * (1 - x) ^ (l + 1))
      ((1 - x) ^ l * (1 - ((l : ℝ) + 2) * x)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    refine ((hasDerivAt_id x).mul (h1.pow (l + 1))).congr_deriv ?_
    simp only [Nat.add_sub_cancel, id, Pi.pow_apply]
    push_cast; ring
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hd x).deriv]
  have hl : (0 : ℝ) < (l : ℝ) + 2 := by positivity
  have h2 : ((l : ℝ) + 2) * x ≤ 1 := by
    have := hx.2.le
    rw [le_div_iff₀ hl] at this; linarith
  have h3 : x ≤ 1 := by nlinarith [hx.1, (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  exact mul_nonneg (pow_nonneg (by linarith) _) (by linarith)

lemma X_nonneg (l : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ X l r :=
  div_nonneg (pow_nonneg hr _) (T_pos _ hr).le

lemma phi_mono (l : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    phi l u ≤ phi l v := by
  have hv0 := hu.trans huv
  exact psi_mono l ⟨X_nonneg l hu, X_one l ▸ X_mono l hu (huv.trans hv)⟩
    ⟨X_nonneg l hv0, X_one l ▸ X_mono l hv0 hv⟩ (X_mono l hu huv)

lemma phi_nonneg (l : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ phi l r := by
  rw [phi, one_sub_X l hr]
  exact mul_nonneg (X_nonneg l hr) (pow_nonneg (div_nonneg (T_pos _ hr).le (T_pos _ hr).le) _)

lemma W_nonneg (l : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ W l r := by
  have h1 := (T_pos l hr).le
  have h2 := (T_pos (l + 1) hr).le
  unfold W; positivity

lemma tail_zero (N k : ℕ) : tail N (k + 1) 0 = 1 := by
  unfold tail; rw [sum_range_succ']; simp

lemma tail_at_one (N k : ℕ) (h : k ≤ N) : tail N k 1 = 0 := by
  unfold tail
  refine sum_eq_zero fun i hi => ?_
  have := mem_range.mp hi
  rw [sub_self, zero_pow (by omega), mul_zero]

lemma K_zero (l k : ℕ) (a : ℝ) : K l k a 0 = 0 := by
  have hX : X l 0 = 0 := by simp [X]
  have hY : Y l 0 = 1 := by rw [Y, T_zero]; simp
  rw [K, hX, hY, tail_zero, tail_at_one _ _ (by unfold tr; omega)]; ring

/-- `P[Bin(t n - 1, 1/n) < t]` with `t = k + 1`, `n = l + 2`. -/
noncomputable def A (l k : ℕ) : ℝ := tail (tr l k) (k + 1) (1 / ((l : ℝ) + 2))

lemma K_one (l k : ℕ) (a : ℝ) : K l k a 1 = A l k - a := by
  rw [K, X_one, Y_one, A]; ring

/-- The probabilities `P[Bin(t n - 1, 1/n) < t]` are nondecreasing in `t`. -/
theorem A_mono (l k d : ℕ) : A l k ≤ A l (k + d) := by
  set a := A l k with ha
  obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero (f := K l k a) (zero_lt_one' ℝ)
    (fun x hx => (K_deriv l k a hx.1).continuousAt.continuousWithinAt)
    (by rw [K_zero, K_one, ← ha, sub_self]) (fun x hx => K_deriv l k a hx.1.le)
  have hTc : 0 < T (l + 1) c := T_pos l hc.1.le
  have hTc2 : 0 < T (l + 2) c := T_pos (l + 1) hc.1.le
  have hXc : 0 < X l c := div_pos (pow_pos hc.1 _) hTc2
  have hphi : 0 < phi l c := by
    rw [phi, one_sub_X l hc.1.le]; exact mul_pos hXc (pow_pos (div_pos hTc hTc2) _)
  have hW : 0 < W l c := by
    have := hc.1
    unfold W; positivity
  have hP : P (l + 1) c = a * ((l : ℝ) + 2) * T (l + 1) c := by
    have hne : D l k * phi l c ^ k * W l c ≠ 0 :=
      (mul_pos (mul_pos (D_pos l k) (pow_pos hphi k)) hW).ne'
    have := (mul_eq_zero.mp hc0).resolve_left hne
    linarith
  let J : ℝ → ℝ := fun r => D l k * K l (k + d) a r - D l (k + d) * phi l c ^ d * K l k a r
  have hJ : ∀ r : ℝ, 0 ≤ r → HasDerivAt J (D l k * D l (k + d) * phi l r ^ k * W l r *
      ((phi l r ^ d - phi l c ^ d) * (P (l + 1) r - a * ((l : ℝ) + 2) * T (l + 1) r))) r := by
    intro r hr
    refine (((K_deriv l (k + d) a hr).const_mul (D l k)).sub
      ((K_deriv l k a hr).const_mul (D l (k + d) * phi l c ^ d))).congr_deriv ?_
    rw [pow_add]; ring
  have hmono : MonotoneOn J (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hJ x hx.1).continuousAt.continuousWithinAt) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hJ x hx.1.le).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hr0 := hr.1.le
      rw [(hJ r hr0).deriv]
      refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (D_pos _ _).le (D_pos _ _).le)
        (pow_nonneg (phi_nonneg l hr0) _)) (W_nonneg l hr0)) ?_
      rcases le_total c r with h | h
      · have h1 := pow_le_pow_left₀ hphi.le (phi_mono l hc.1.le h hr.2.le) d
        have h2 := P_T_cross (l + 1) hc.1.le h
        rw [hP] at h2
        have h3 : a * ((l : ℝ) + 2) * T (l + 1) r ≤ P (l + 1) r :=
          le_of_mul_le_mul_right (by linarith) hTc
        exact mul_nonneg (by linarith) (by linarith)
      · have h1 := pow_le_pow_left₀ (phi_nonneg l hr0) (phi_mono l hr0 h hc.2.le) d
        have h2 := P_T_cross (l + 1) hr0 h
        rw [hP] at h2
        have h3 : P (l + 1) r ≤ a * ((l : ℝ) + 2) * T (l + 1) r :=
          le_of_mul_le_mul_right (by linarith) hTc
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have h01 := hmono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  simp only [J, K_zero, K_one, ← ha, sub_self, mul_zero] at h01
  have h4 : 0 ≤ D l k * (A l (k + d) - a) := by linarith
  have h5 := nonneg_of_mul_nonneg_right (a := D l k) h4 (D_pos l k)
  linarith

/-- The binomial probability of `{y < t}` is the finite sum `tail`. -/
lemma binomial_eq_tail (N t : ℕ) (p : unitInterval) :
    (ProbabilityTheory.binomial N p).real {y : ℕ | y < t} = tail N t (p : ℝ) := by
  have : {y : ℕ | y < t} = ((range t : Finset ℕ) : Set ℕ) := by ext; simp
  rw [this, ← MeasureTheory.sum_measureReal_singleton]
  exact sum_congr rfl fun k _ => binomial_real_singleton N k p

lemma prob_eq_A (l : ℕ) (t : ℕ+) :
    (ProbabilityTheory.binomial ((t : ℕ) * (l + 2) - 1) (invProb (l + 2))).real
      {y : ℕ | y < (t : ℕ)} = A l ((t : ℕ) - 1) := by
  obtain ⟨k, hk⟩ : ∃ k, (t : ℕ) = k + 1 := ⟨(t : ℕ) - 1, by have := t.pos; omega⟩
  rw [binomial_eq_tail, hk, A, Nat.add_sub_cancel]
  have e : (k + 1) * (l + 2) - 1 = tr l k := by
    unfold tr
    have : (k + 1) * (l + 2) = k + (k * (l + 1) + l) + 1 + 1 := by ring
    omega
  rw [e]
  congr 1
  simp [invProb]

theorem solution : Statement := by
  intro n hn
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 2 := ⟨n - 2, by omega⟩
  have h0 : A l 0 = (1 - 1 / ((l + 2 : ℕ) : ℝ)) ^ (l + 2 - 1) := by
    simp [A, tail, tr]
  unfold q
  rw [← h0]
  simp only [prob_eq_A]
  refine le_antisymm ?_ ?_
  · refine (ciInf_le ⟨A l 0, ?_⟩ (1 : ℕ+)).trans (by simp)
    rintro _ ⟨t, rfl⟩
    simpa using A_mono l 0 ((t : ℕ) - 1)
  · exact le_ciInf fun t => by simpa using A_mono l 0 ((t : ℕ) - 1)

end Swarm
