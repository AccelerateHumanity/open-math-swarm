
/-! ### Integer arithmetic certificates -/

/-- scale -/
def N : ℕ := 17592186044416

def hL (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, i => N / (2*i+1) + w * hL w n (i+1) / N
def hU (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => N * N / (N - w) + 1
  | n+1, i => N / (2*i+1) + 1 + w * hU w n (i+1) / N + 1
/-- lower bound for `N * log (b/a)` -/
def logL (a b : ℕ) : ℕ := let z := (b - a) * N / (b + a); 2 * z * hL (z * z / N) 45 0 / N
/-- upper bound for `N * log (b/a)` -/
def logU (a b : ℕ) : ℕ := let z := (b - a) * N / (b + a) + 1; 2 * z * hU (z * z / N + 1) 45 0 / N + 1

/-- real counterpart of the Horner scheme -/
noncomputable def hr (y T : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => T
  | n+1, i => 1 / (2*i+1) + y * hr y T n (i+1)

lemma hr_eq (y T : ℝ) : ∀ n i, hr y T n i =
    (∑ k ∈ Finset.range n, y^k / (2*((i+k : ℕ):ℝ)+1)) + y^n * T
  | 0, i => by simp [hr]
  | n+1, i => by
      rw [hr, hr_eq y T n (i+1), Finset.sum_range_succ']
      have : ∀ k, y^(k+1) / (2*((i+(k+1) : ℕ):ℝ)+1) = y * (y^k / (2*((i+1+k : ℕ):ℝ)+1)) := by
        intro k; rw [show i+(k+1) = i+1+k by ring]; ring
      simp_rw [this, ← Finset.mul_sum]
      simp; ring

lemma N_pos : (0:ℝ) < (N:ℝ) := by unfold N; norm_num

lemma ndiv_le (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ a / b := Nat.cast_div_le
lemma le_ndiv (a b : ℕ) (hb : 0 < b) : (a:ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have := Nat.lt_div_mul_add (a := a) hb
  have h2 : a ≤ (a / b + 1) * b := by nlinarith
  exact_mod_cast h2

lemma hL_le {w : ℕ} {y : ℝ} (hy : (w:ℝ) / N ≤ y) : ∀ n i, (hL w n i : ℝ) / N ≤ hr y 0 n i
  | 0, i => by simp [hL, hr]
  | n+1, i => by
      have hN := N_pos
      have ih := hL_le hy n (i+1)
      have a1 := ndiv_le N (2*i+1)
      have a2 := ndiv_le (w * hL w n (i+1)) N
      push_cast at a1 a2
      have a3 : (w:ℝ) / N * ((hL w n (i+1) : ℝ) / N) ≤ y * hr y 0 n (i+1) :=
        mul_le_mul hy ih (by positivity) (le_trans (by positivity) hy)
      rw [hL, hr]; push_cast
      rw [add_div]
      refine add_le_add ?_ (le_trans ?_ a3)
      · rw [div_le_iff₀ hN]; convert a1 using 1; ring
      · rw [div_le_iff₀ hN]; convert a2 using 1; field_simp

lemma le_hU {w : ℕ} {y : ℝ} (h0 : 0 ≤ y) (hy : y ≤ (w:ℝ) / N) (hw : w < N) :
    ∀ n i, hr y (1 / (1 - y)) n i ≤ (hU w n i : ℝ) / N
  | 0, i => by
      have hN := N_pos
      have hwr : (w:ℝ) < N := by exact_mod_cast hw
      have a1 := le_ndiv (N * N) (N - w) (by omega)
      rw [Nat.cast_sub hw.le] at a1
      push_cast at a1
      rw [hr, hU]; push_cast
      have h1 : 0 < 1 - (w:ℝ)/N := by rw [sub_pos, div_lt_one hN]; exact hwr
      refine (one_div_le_one_div_of_le h1 (by linarith)).trans ?_
      rw [le_div_iff₀ hN]
      refine le_trans (le_of_eq ?_) a1
      have : (N:ℝ) - w ≠ 0 := by linarith
      field_simp
  | n+1, i => by
      have hN := N_pos
      have hwr : (w:ℝ) < N := by exact_mod_cast hw
      have ih := le_hU h0 hy hw n (i+1)
      have a1 := le_ndiv N (2*i+1) (by omega)
      have a2 := le_ndiv (w * hU w n (i+1)) N (by unfold N; norm_num)
      push_cast at a1 a2
      have h1 : 0 < 1 - y := by
        have : (w:ℝ)/N < 1 := (div_lt_one hN).2 hwr
        linarith
      have hT : 0 ≤ 1/(1-y) := (one_div_pos.2 h1).le
      have hpos : 0 ≤ hr y (1/(1-y)) n (i+1) := by
        rw [hr_eq]
        exact add_nonneg (Finset.sum_nonneg fun k _ => by positivity) (mul_nonneg (pow_nonneg h0 _) hT)
      have a3 : y * hr y (1/(1-y)) n (i+1) ≤ (w:ℝ) / N * ((hU w n (i+1) : ℝ) / N) :=
        mul_le_mul hy ih hpos (h0.trans hy)
      have b1 : (1:ℝ) / (2*i+1) ≤ (((N / (2*i+1) : ℕ):ℝ) + 1) / N := by
        rw [le_div_iff₀ hN]; refine le_trans (le_of_eq ?_) a1; ring
      have b2 : (w:ℝ) / N * ((hU w n (i+1) : ℝ) / N) ≤ (((w * hU w n (i+1) / N : ℕ):ℝ) + 1) / N := by
        rw [le_div_iff₀ hN]; refine le_trans (le_of_eq ?_) a2; field_simp
      rw [hr, hU]; push_cast
      calc _ ≤ _ := add_le_add b1 (a3.trans b2)
        _ = _ := by ring

lemma sum_hr (z T : ℝ) (n : ℕ) : (∑ i ∈ Finset.range n, z^(2*i+1)/(2*i+1)) + z^(2*n+1) * T
    = z * hr (z^2) T n 0 := by
  rw [hr_eq, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp; ring
  · ring

lemma ratio_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (1 + (b-a)/(b+a)) / (1 - (b-a)/(b+a)) = b / a := by
  have : b + a ≠ 0 := (show 0 < b + a by linarith).ne'
  have h2 : 1 - (b-a)/(b+a) = 2*a/(b+a) := by field_simp; ring
  have h3 : 1 + (b-a)/(b+a) = 2*b/(b+a) := by field_simp; ring
  rw [h2, h3]; field_simp

lemma ratio_mono {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) (h1 : y < 1) :
    log ((1+x)/(1-x)) ≤ log ((1+y)/(1-y)) := by
  have : 0 < 1 - y := by linarith
  have : 0 < 1 - x := by linarith
  refine log_le_log (by positivity) ?_
  exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)

lemma logL_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : (logL a b : ℝ) / N ≤ log ((b:ℝ) / a) := by
  have hN := N_pos
  have har : (0:ℝ) < a := by exact_mod_cast ha
  have hbr : (a:ℝ) ≤ b := by exact_mod_cast hab
  rw [← ratio_eq har hbr]
  set t := ((b:ℝ)-a)/(b+a) with ht
  have ht1 : t < 1 := by rw [ht, div_lt_one (by linarith)]; linarith
  unfold logL
  set z := (b - a) * N / (b + a) with hz
  have h1 : (z:ℝ) / N ≤ t := by
    have := ndiv_le ((b-a)*N) (b+a)
    rw [← hz] at this
    push_cast [Nat.cast_sub hab] at this
    rw [div_le_iff₀ hN]; refine this.trans (le_of_eq ?_); rw [ht]; ring
  have h0 : 0 ≤ (z:ℝ) / N := by positivity
  refine le_trans ?_ (ratio_mono h0 h1 ht1)
  have hs := sum_range_le_log_div h0 (h1.trans_lt ht1) 45
  have he := sum_hr ((z:ℝ)/N) 0 45
  rw [mul_zero, add_zero] at he
  rw [he] at hs
  have hw : ((z * z / N : ℕ) : ℝ) / N ≤ ((z:ℝ)/N)^2 := by
    have := ndiv_le (z*z) N
    push_cast at this
    rw [div_le_iff₀ hN]; refine this.trans (le_of_eq ?_); field_simp
  have hh := hL_le hw 45 0
  have hl := ndiv_le (2 * z * hL (z * z / N) 45 0) N
  push_cast at hl
  have := mul_le_mul_of_nonneg_left hh h0
  calc _ ≤ (2 * (z:ℝ) * hL (z * z / N) 45 0 / N) / N := by gcongr
    _ = 2 * ((z:ℝ)/N * ((hL (z * z / N) 45 0 : ℝ) / N)) := by ring
    _ ≤ _ := by linarith

/-- side condition for `logU` -/
def okU (a b : ℕ) : Bool :=
  let z := (b - a) * N / (b + a) + 1; decide (z < N) && decide (z * z / N + 1 < N)

lemma le_logU {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hok : okU a b = true) :
    log ((b:ℝ) / a) ≤ (logU a b : ℝ) / N := by
  have hN := N_pos
  have har : (0:ℝ) < a := by exact_mod_cast ha
  have hbr : (a:ℝ) ≤ b := by exact_mod_cast hab
  rw [← ratio_eq har hbr]
  set t := ((b:ℝ)-a)/(b+a) with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  unfold logU
  unfold okU at hok
  set z := (b - a) * N / (b + a) + 1 with hz
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have h1 : t ≤ (z:ℝ) / N := by
    have := le_ndiv ((b-a)*N) (b+a) (by omega)
    push_cast [Nat.cast_sub hab] at this
    rw [le_div_iff₀ hN, hz]; push_cast; refine le_trans (le_of_eq ?_) this; rw [ht]; ring
  have h0 : 0 ≤ (z:ℝ) / N := by positivity
  have hz1 : (z:ℝ) / N < 1 := by rw [div_lt_one hN]; exact_mod_cast hok.1
  refine (ratio_mono ht0 h1 hz1).trans ?_
  have hs := log_div_le_sum_range_add h0 hz1 45
  have he := sum_hr ((z:ℝ)/N) (1/(1-((z:ℝ)/N)^2)) 45
  rw [mul_one_div] at he
  rw [he] at hs
  have hw : ((z:ℝ)/N)^2 ≤ ((z * z / N + 1 : ℕ) : ℝ) / N := by
    have := le_ndiv (z*z) N (by unfold N; norm_num)
    push_cast at this ⊢
    rw [le_div_iff₀ hN]; refine le_trans (le_of_eq ?_) this; field_simp
  have hh := le_hU (sq_nonneg _) hw hok.2 45 0
  have hl := le_ndiv (2 * z * hU (z * z / N + 1) 45 0) N (by unfold N; norm_num)
  push_cast at hl
  have := mul_le_mul_of_nonneg_left hh h0
  calc _ ≤ 2 * ((z:ℝ)/N * ((hU (z * z / N + 1) 45 0 : ℝ) / N)) := by linarith
    _ = (2 * (z:ℝ) * hU (z * z / N + 1) 45 0 / N) / N := by ring
    _ ≤ _ := by push_cast; gcongr

def UP (m s t a b : ℕ) : Bool :=
  (decide (0 < a) || (a == 0 && s == 0)) && decide (a ≤ b) && decide (b < N) && (a == 0 || okU a b)
  && okU (N-b) (N-a) &&
  decide (N^3 + s*s*(if a = 0 then 0 else logU a b) + t*t*logU (N-b) (N-a) ≤ m*m*(b-a))

def LOW (m s t a b : ℕ) : Bool :=
  decide (a ≤ b) && decide (b < N) && decide (m*m*(a*b) ≤ s*s*N^2) &&
  decide (m*m*((N-a)*(N-b)) ≤ t*t*N^2) &&
  decide (m*m*(b-a)*N^2 ≤ N^5 + m*m*(a*b*(if a = 0 then 0 else logL a b) + (N-a)*(N-b)*logL (N-b) (N-a)))

def SH (s c e : ℕ) : Bool :=
  decide (c < e) && decide (c*e ≤ s*s) &&
  decide ((e*e-c*c)*N ≤ 2*N^3 + 2*(c*e*(if c = 0 then 0 else logL c e)))

/-- the real number represented by `m` -/
noncomputable def R (m : ℕ) : ℝ := (m:ℝ) / N

lemma R_nonneg (m : ℕ) : 0 ≤ R m := div_nonneg (Nat.cast_nonneg _) N_pos.le

lemma R_sub_ratio {a b : ℕ} (ha : a ≤ N) (hb : b < N) :
    (1 - R a) / (1 - R b) = ((N - a : ℕ):ℝ) / ((N - b : ℕ):ℝ) := by
  have hN := N_pos
  have hb' : (b:ℝ) < N := by exact_mod_cast hb
  have : (N:ℝ) - b ≠ 0 := by linarith
  rw [Nat.cast_sub ha, Nat.cast_sub hb.le]; unfold R; field_simp

lemma R_ratio (a b : ℕ) : R b / R a = (b:ℝ) / a := by
  have hN := N_pos
  unfold R; field_simp

lemma UP_sound {m s t a b : ℕ} (h : UP m s t a b = true) : P (R s) (R t) ≤ R m := by
  have hN := N_pos
  simp only [UP, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hab : R a ≤ R b := by unfold R; gcongr
  have hb1 : R b < 1 := by unfold R; rw [div_lt_one hN]; exact_mod_cast h3
  have l2 := le_logU (by omega) (by omega) h5
  rw [← R_sub_ratio (by omega) h3] at l2
  have h6' : (N:ℝ)^3 + s*s*((if a = 0 then 0 else logU a b : ℕ):ℝ) + t*t*(logU (N-b) (N-a) : ℝ)
      ≤ m*m*((b:ℝ)-a) := by
    rw [← Nat.cast_sub h2]; exact_mod_cast h6
  have fin : ∀ l1 : ℝ, R s ^2 * l1 ≤ R s^2 * (((if a = 0 then 0 else logU a b : ℕ):ℝ)/N) →
      1 ≤ R m^2*(R b - R a) - R s^2*l1 - R t^2 * log ((1 - R a)/(1 - R b)) := by
    intro l1 hl
    have := mul_le_mul_of_nonneg_left l2 (sq_nonneg (R t))
    have e : 1 + R s^2 * (((if a = 0 then 0 else logU a b : ℕ):ℝ)/N) + R t^2 * ((logU (N-b) (N-a) : ℝ)/N)
        ≤ R m^2*(R b - R a) := by
      have := div_le_div_of_nonneg_right h6' (pow_pos hN 3).le
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> unfold R <;> field_simp
    linarith
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · subst h0
    have hs : s = 0 := by omega
    subst hs
    have hR : R 0 = 0 := by simp [R]
    refine P_le_cert (a := R 0) (b := R b) (R_nonneg _) (Or.inr ⟨hR, hR⟩) hab hb1 (fin _ ?_)
    simp [hR]
  · have ha0 : 0 < R a := div_pos (by exact_mod_cast h0) hN
    refine P_le_cert (a := R a) (b := R b) (R_nonneg _) (Or.inl ha0) hab hb1 (fin _ ?_)
    have l1 := le_logU h0 h2 (by simpa [h0.ne'] using h4)
    rw [ite_eq_right h0.ne', R_ratio]
    exact mul_le_mul_of_nonneg_left l1 (sq_nonneg _)

lemma LOW_sound {m s t a b : ℕ} (h : LOW m s t a b = true) : R m ≤ P (R s) (R t) := by
  have hN := N_pos
  simp only [LOW, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hab : R a ≤ R b := by unfold R; gcongr
  have hb1 : R b < 1 := by unfold R; rw [div_lt_one hN]; exact_mod_cast h3
  have l2 := logL_le (a := N-b) (b := N-a) (by omega) (by omega)
  rw [← R_sub_ratio (by omega) h3] at l2
  have h4' : (m:ℝ)*m*(a*b) ≤ s*s*(N:ℝ)^2 := by exact_mod_cast h4
  have h5' : (m:ℝ)*m*((N-a)*(N-b)) ≤ t*t*(N:ℝ)^2 := by
    rw [← Nat.cast_sub h3.le, ← Nat.cast_sub (h2.trans h3.le)]; exact_mod_cast h5
  have h6' : (m:ℝ)*m*(b-a)*(N:ℝ)^2 ≤ (N:ℝ)^5 + m*m*(a*b*((if a = 0 then 0 else logL a b : ℕ):ℝ)
      + (N-a)*(N-b)*(logL (N-b) (N-a) : ℝ)) := by
    rw [← Nat.cast_sub h3.le, ← Nat.cast_sub (h2.trans h3.le), ← Nat.cast_sub h2]; exact_mod_cast h6
  have l1 : R a * R b * (((if a = 0 then 0 else logL a b : ℕ):ℝ)/N) ≤ R a * R b * log (R b / R a) := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0; simp [R]
    · rw [ite_eq_right h0.ne', R_ratio]
      exact mul_le_mul_of_nonneg_left (logL_le h0 h2) (mul_nonneg (R_nonneg _) (R_nonneg _))
  have l3 := mul_le_mul_of_nonneg_left l2
    (mul_nonneg (show 0 ≤ 1 - R a by linarith) (show 0 ≤ 1 - R b by linarith))
  refine le_P_cert (R_nonneg a) hab hb1 ?_ ?_ ?_
  · have := div_le_div_of_nonneg_right h4' (pow_pos hN 4).le
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> unfold R <;> field_simp
  · have := div_le_div_of_nonneg_right h5' (pow_pos hN 4).le
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> unfold R <;> field_simp
  · have e : R m^2*(R b - R a) ≤ 1 + R m^2*(R a * R b * (((if a = 0 then 0 else logL a b : ℕ):ℝ)/N)
        + (1 - R a) * (1 - R b) * ((logL (N-b) (N-a) : ℝ)/N)) := by
      have := div_le_div_of_nonneg_right h6' (pow_pos hN 5).le
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> unfold R <;> field_simp
    have := mul_le_mul_of_nonneg_left (add_le_add l1 l3) (sq_nonneg (R m))
    linarith

lemma SH_sound {s c e : ℕ} {t : ℝ} (ht : 0 ≤ t) (h : SH s c e = true) :
    t + (R c + R e) / 2 ≤ P (R s) t := by
  have hN := N_pos
  simp only [SH, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hce : R c < R e := by unfold R; gcongr
  have h2' : (c:ℝ)*e ≤ s*s := by exact_mod_cast h2
  have h3' : ((e:ℝ)*e-c*c)*N ≤ 2*(N:ℝ)^3 + 2*(c*e*((if c = 0 then 0 else logL c e : ℕ):ℝ)) := by
    have : c*c ≤ e*e := Nat.mul_le_mul h1.le h1.le
    have q : ((e*e-c*c : ℕ):ℝ) = (e:ℝ)*e-c*c := by rw [Nat.cast_sub this]; push_cast; ring
    rw [← q]; exact_mod_cast h3
  have l1 : R c * R e * (((if c = 0 then 0 else logL c e : ℕ):ℝ)/N) ≤ R c * R e * log (R e / R c) := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0; simp [R]
    · rw [ite_eq_right h0.ne', R_ratio]
      exact mul_le_mul_of_nonneg_left (logL_le h0 h1.le) (mul_nonneg (R_nonneg _) (R_nonneg _))
  refine P_ge_shift ht (R_nonneg _) hce ?_ ?_
  · have := div_le_div_of_nonneg_right h2' (pow_pos hN 2).le
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> unfold R <;> field_simp
  · have e' : (R e^2 - R c^2)/2 ≤ 1 + R c * R e * (((if c = 0 then 0 else logL c e : ℕ):ℝ)/N) := by
      have := div_le_div_of_nonneg_right h3' (mul_pos two_pos (pow_pos hN 3)).le
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> unfold R <;> field_simp
    linarith

