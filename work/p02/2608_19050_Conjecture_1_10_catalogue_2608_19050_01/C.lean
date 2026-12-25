
def lo (k : ℕ) : ℕ := (tab.getD k (0,0,0,0,0,0)).1
def hi (k : ℕ) : ℕ := (tab.getD k (0,0,0,0,0,0)).2.1

def recOK (k : ℕ) : Bool :=
  match tab.getD (k+2) (0,0,0,0,0,0) with
  | (l, u, a, b, a', b') =>
    if k = 0 then UP u 0 N a b && LOW l 0 N a' b' else UP u N (hi k) a b && LOW l N (lo k) a' b'

lemma rec_all : (List.range 175).all recOK = true := by decide +kernel

lemma R0 : R 0 = 0 := by simp [R]
lemma RN : R N = 1 := div_self N_pos.ne'

lemma bounds : ∀ k, k < 177 → R (lo k) ≤ S k ∧ S k ≤ R (hi k)
  | 0, _ => by
      have : lo 0 = 0 ∧ hi 0 = 0 := by decide +kernel
      rw [this.1, this.2, R0]; simp [S]
  | 1, _ => by
      have : lo 1 = N ∧ hi 1 = N := by decide +kernel
      rw [this.1, this.2, RN]; simp [S]
  | (k+2), hk => by
      have h := List.all_eq_true.1 rec_all k (List.mem_range.2 (by omega))
      have ih := bounds k (by omega)
      unfold recOK at h
      have e1 : lo (k+2) = (tab.getD (k+2) (0,0,0,0,0,0)).1 := rfl
      have e2 : hi (k+2) = (tab.getD (k+2) (0,0,0,0,0,0)).2.1 := rfl
      rw [e1, e2]
      generalize tab.getD (k+2) (0,0,0,0,0,0) = r at h ⊢
      obtain ⟨l, u, a, b, a', b'⟩ := r
      simp only at h ⊢
      by_cases h0 : k = 0
      · subst h0
        rw [ite_eq_left rfl, Bool.and_eq_true] at h
        have h1 := UP_sound h.1
        have h2 := LOW_sound h.2
        rw [R0, RN, P_symm] at h1 h2
        exact ⟨h2, h1⟩
      · rw [ite_eq_right h0, Bool.and_eq_true] at h
        have h1 := UP_sound h.1
        have h2 := LOW_sound h.2
        rw [RN] at h1 h2
        exact ⟨h2.trans (P_mono zero_le_one (R_nonneg _) le_rfl ih.1),
          (P_mono zero_le_one (S_nonneg _) le_rfl ih.2).trans h1⟩

def dir (j c e : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], n => decide (n + 1 + j + 1 < 177) && decide (2 * hi (n+j+1) ≤ 2 * lo n + (c + e)) &&
      decide (2 * hi (n+1+j+1) ≤ 2 * lo (n+1) + (c + e))
  | (a,b) :: l, n => decide (j+n+1 < 177) && LOW (hi (j+n+1)) (lo j) (lo n) a b && dir j c e l (n+1)

def rowOK (r : ℕ × ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  match r with
  | (j, c, e, cs) => SH (lo j) c e && dir j c e cs (if j = 0 then 2 else j)

lemma rows_all : rows.all rowOK = true := by decide +kernel
lemma rows_cover : ∀ j < 86, j ≠ 1 → ∃ r ∈ rows, r.1 = j := by decide +kernel

lemma dir_sound {j c e : ℕ} (hs : SH (lo j) c e = true) : ∀ (l : List (ℕ × ℕ)) (n : ℕ),
    dir j c e l n = true → ∀ i, S (j+(n+i)+1) ≤ P (S j) (S (n+i))
  | [], n, h, i => by
      simp only [dir, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h0, h1⟩, h2⟩ := h
      have hN := N_pos
      have cv : ∀ m, m + j + 1 < 177 → 2 * hi (m+j+1) ≤ 2 * lo m + (c + e) →
          S (m+j+1) - S m ≤ (R c + R e) / 2 := by
        intro m hm hh
        have a1 := (bounds _ hm).2
        have a2 := (bounds m (by omega)).1
        have : 2 * R (hi (m+j+1)) ≤ 2 * R (lo m) + (R c + R e) := by
          have h' : (2:ℝ) * hi (m+j+1) ≤ 2 * lo m + (c + e) := by exact_mod_cast hh
          have := div_le_div_of_nonneg_right h' hN.le
          refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> unfold R <;> ring
        linarith
      have t := tail_step j n _ (cv n (by omega) h1) (cv (n+1) (by omega) h2) i
      have s := SH_sound (S_nonneg (n+i)) hs
      have m := P_mono (R_nonneg _) (S_nonneg (n+i)) (bounds j (by omega)).1 le_rfl
      rw [show j+(n+i)+1 = n+i+j+1 by ring]
      linarith
  | (a,b) :: l, n, h, i => by
      simp only [dir, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h0, h1⟩, h2⟩ := h
      cases i with
      | zero =>
        have m := P_mono (R_nonneg _) (R_nonneg _) (bounds j (by omega)).1 (bounds n (by omega)).1
        exact ((bounds _ h0).2.trans (LOW_sound h1)).trans m
      | succ i =>
        have := dir_sound hs l (n+1) h2 i
        rwa [show n+1+i = n+(i+1) by ring] at this

lemma split_le {j n : ℕ} (hjn : j ≤ n) : S (j+n+1) ≤ P (S j) (S n) := by
  by_cases h1 : j = 1
  · subst h1; rw [show 1+n+1 = n+2 by ring]; exact le_rfl
  by_cases h2 : j < 86
  · obtain ⟨r, hr, hj⟩ := rows_cover j h2 h1
    have h := List.all_eq_true.1 rows_all r hr
    obtain ⟨j', c, e, cs⟩ := r
    simp only at hj; subst hj
    simp only [rowOK, Bool.and_eq_true] at h
    by_cases h0 : j' = 0
    · subst h0
      rcases n with _ | _ | n
      · simp [S, P00]
      · rw [P_symm]; exact le_rfl
      · have := dir_sound h.1 cs _ h.2 n
        rwa [ite_eq_left rfl, show 2 + n = n+1+1 by ring] at this
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjn
      have := dir_sound h.1 cs _ h.2 i
      rwa [ite_eq_right h0] at this
  · push Not at h2
    have ck : hi 173 ≤ 2 * lo 86 ∧ hi 175 ≤ 2 * lo 87 ∧ hi 174 ≤ lo 86 + lo 87 ∧ hi 176 ≤ lo 87 + lo 88 := by
      decide +kernel
    have cv : ∀ x y z : ℕ, x ≤ y + z → R x ≤ R y + R z := by
      intro x y z h
      unfold R; rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h) N_pos.le
    have b := fun k (hk : k < 177) => bounds k hk
    have L := large_j 86
      (by have := cv _ _ _ (ck.1.trans_eq (two_mul _)); linarith [(b 173 (by omega)).2, (b 86 (by omega)).1])
      (by have := cv _ _ _ (ck.2.1.trans_eq (two_mul _)); linarith [(b 175 (by omega)).2, (b 87 (by omega)).1])
      (by have := cv _ _ _ ck.2.2.1; linarith [(b 174 (by omega)).2, (b 86 (by omega)).1, (b 87 (by omega)).1])
      (by have := cv _ _ _ ck.2.2.2; linarith [(b 176 (by omega)).2, (b 87 (by omega)).1, (b 88 (by omega)).1])
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h2
    obtain ⟨L1, L2⟩ := L i
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hjn
    have t := tail_step (86+i) (86+i) (S (86+i))
      (by rw [show 86+i+(86+i)+1 = 2*(86+i)+1 by ring]; linarith)
      (by rw [show 86+i+1+(86+i)+1 = 2*(86+i)+2 by ring]; linarith) n'
    have := P_ge_add (S (86+i)) (S (86+i+n'))
    rw [show 86+i+(86+i+n')+1 = 86+i+n'+(86+i)+1 by ring]
    linarith

/-- the key inequality -/
theorem split_ineq (j n : ℕ) : S (j+n+1) ≤ P (S j) (S n) := by
  rcases le_total j n with h | h
  · exact split_le h
  · rw [P_symm, add_comm j n]; exact split_le h

/-! ### The limit -/

open Filter Topology

lemma g_strict : StrictMonoOn (fun u : ℝ => sinh (2*u) - 2*u) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) ?_
  intro x hx
  rw [interior_Ici] at hx
  have hd : HasDerivAt (fun u : ℝ => sinh (2*u) - 2*u) (cosh (2*x) * (2*1) - 2*1) x :=
    (((hasDerivAt_id x).const_mul 2).sinh).sub ((hasDerivAt_id x).const_mul 2)
  rw [hd.deriv]
  have : 1 < cosh (2*x) := one_lt_cosh.2 (by have : (0:ℝ) < x := hx; positivity)
  linarith

lemma ex_u : ∃ u : ℝ, 0 < u ∧ sinh (2*u) - 2*u = 1 := by
  have hc : ContinuousOn (fun u : ℝ => sinh (2*u) - 2*u) (Icc 0 1) := by fun_prop
  have h1 : (1:ℝ) ≤ sinh (2*1) - 2*1 := by
    have e2 : (7.38:ℝ) < exp 2 := by
      have := exp_one_gt_d9
      rw [show (2:ℝ) = 1 + 1 by norm_num, exp_add]; nlinarith
    have e3 : exp (-2:ℝ) < 1/7 := by
      rw [exp_neg, inv_eq_one_div]; exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    rw [mul_one, sinh_eq]; linarith
  obtain ⟨u, hu, h⟩ := intermediate_value_Icc zero_le_one hc
    (show (1:ℝ) ∈ Icc _ _ from ⟨by simp, h1⟩)
  refine ⟨u, hu.1.lt_of_ne ?_, h⟩
  rintro rfl; simp at h

lemma D_ge {u : ℝ} (hu : 0 < u) (h : sinh (2*u) - 2*u = 1) (k : ℕ) : cosh u ≤ S (k+2) - S k := by
  have hs : sinh (2*u) = (exp u ^ 2 - exp (-u) ^ 2) / 2 := by
    rw [sinh_eq, pow_two, pow_two, ← exp_add, ← exp_add]; ring_nf
  have he : exp (-u) * exp u = 1 := by rw [← exp_add]; simp
  have := P_ge_shift (s := 1) (c := exp (-u)) (e := exp u) (S_nonneg k) (exp_pos _).le
    (exp_lt_exp.2 (by linarith)) (by rw [he]; norm_num) (by
      rw [he, ← exp_sub, log_exp]; linarith)
  rw [cosh_eq]; simp only [S]; linarith

lemma S_ge {u : ℝ} (hu : 0 < u) (h : sinh (2*u) - 2*u = 1) : ∀ k : ℕ, (k:ℝ) / 2 - 1 ≤ S k
  | 0 => by simp [S]
  | 1 => by simp [S]; norm_num
  | (k+2) => by
      have := S_ge hu h k
      have := D_ge hu h k
      have := one_le_cosh u
      push_cast; linarith

/-- quantitative upper bound on the increment -/
lemma D_le {u d t : ℝ} (hu : 0 < u) (h : sinh (2*u) - 2*u = 1) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hP : t + d ≤ P 1 t) (hm : 2 * exp u ≤ t + d) :
    2 * (d - cosh u) * (exp u - exp (-u)) ≤
      (d^2 + 2 * exp u^2) / (t + d) * (exp u - exp (-u)) := by
  have hep := exp_pos u
  have hen := exp_pos (-u)
  have hlt : exp (-u) < exp u := exp_lt_exp.2 (by linarith)
  set m := t + d with hmd
  have hm0 : 0 < m := by linarith
  have hs : sinh (2*u) = (exp u ^ 2 - exp (-u) ^ 2) / 2 := by
    rw [sinh_eq, pow_two, pow_two, ← exp_add, ← exp_add]; ring_nf
  have he : exp (-u) * exp u = 1 := by rw [← exp_add]; simp
  have hF : F (m^2) (1^2) (t^2) ≤ 1 := by
    have := F_mono (sq_nonneg m) (pow_le_pow_left₀ hm0.le hP 2) (sq_nonneg (1:ℝ)) (sq_nonneg t) le_rfl le_rfl
    rw [P_sq] at this
    exact this.trans_eq (G_ex (sq_nonneg _) (sq_nonneg _)).2
  set a := exp (-u) with ha
  set b := exp u with hb
  set K := (d^2 + 2*b^2)/m with hK
  have hbm : b / m ≤ 1 := (div_le_one hm0).2 (by linarith)
  have h1 := F_ge (g := m^2) (p := 1^2) (q := t^2) (a := a/m) (b := b/m) (sq_nonneg _) (sq_nonneg _)
    (sq_nonneg _) (by positivity) (by gcongr) hbm
  have hcv := intervalIntegral.mul_integral_comp_mul_left (a := a/m) (b := b/m)
    (f := fun y => 2*d - 1/y - y - K) m
  rw [mul_div_cancel₀ _ hm0.ne', mul_div_cancel₀ _ hm0.ne'] at hcv
  have hi0 : IntervalIntegrable (fun y : ℝ => 1/y) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hlt.le]
    exact continuousOn_const.div continuousOn_id fun x hx => (hen.trans_le hx.1).ne'
  have hid : IntervalIntegrable (fun y : ℝ => y) volume a b := continuous_id.intervalIntegrable _ _
  have hi1 : IntervalIntegrable (fun y => 2*d - 1/y - y - K) volume a b :=
    ((intervalIntegrable_const.sub hi0).sub hid).sub intervalIntegrable_const
  have hval : ∫ y in a..b, (2*d - 1/y - y - K) = (2*d-K)*(b-a) - 2*u - (b^2-a^2)/2 := by
    rw [intervalIntegral.integral_sub ((intervalIntegrable_const.sub hi0).sub hid) intervalIntegrable_const,
      intervalIntegral.integral_sub (intervalIntegrable_const.sub hi0) hid,
      intervalIntegral.integral_sub intervalIntegrable_const hi0, integral_id,
      integral_one_div_of_pos hen hep]
    rw [ha, hb, ← exp_sub, log_exp]; simp; ring
  have hle : ∫ y in a..b, (2*d - 1/y - y - K) ≤ F (m^2) (1^2) (t^2) := by
    refine le_trans ?_ h1
    rw [← hcv, ← intervalIntegral.integral_const_mul]
    have hi2 : IntervalIntegrable (fun x => m * (2*d - 1/(m*x) - (m*x) - K)) volume (a/m) (b/m) := by
      refine IntervalIntegrable.const_mul ?_ _
      have := hi1.comp_mul_left (c := m)
      simpa [hm0.ne'] using this
    refine intervalIntegral.integral_mono_on (by gcongr) hi2
      (ph_int (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (by positivity) (by gcongr) hbm) ?_
    intro x hx
    refine le_max_of_le_left ?_
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    have hmx : m * x ≤ b := by have := hx.2; rw [le_div_iff₀ hm0] at this; linarith
    have hx2 : x ≤ 1/2 := by nlinarith
    have g1 : t^2/(1-x) ≤ t^2*(1+x+2*x^2) := by
      rw [div_le_iff₀ (by linarith), mul_assoc]
      refine le_mul_of_one_le_right (sq_nonneg t) ?_
      nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2*x by linarith)]
    have htm : t^2 ≤ m^2 := by apply pow_le_pow_left₀ ht; linarith
    have g2 : t^2*(1+x+2*x^2) ≤ t^2 + m^2*(x+2*x^2) := by nlinarith [mul_le_mul_of_nonneg_right htm (show 0 ≤ x+2*x^2 by positivity)]
    have g3 : m * K = d^2 + 2*b^2 := by rw [hK]; field_simp
    have g4 : m^2 - t^2 = 2*d*m - d^2 := by rw [hmd]; ring
    have g5 : m * (1/(m*x)) = 1^2/x := by field_simp
    have g6 : (m*x)^2 ≤ b^2 := pow_le_pow_left₀ (by positivity) hmx 2
    rw [mul_sub, mul_sub, mul_sub, g5, g3]
    nlinarith
  have hch : 2 * cosh u = a + b := by rw [cosh_eq]; ring
  have := hle.trans hF
  rw [hval] at this
  nlinarith

lemma tend_D {u : ℝ} (hu : 0 < u) (h : sinh (2*u) - 2*u = 1) :
    Tendsto (fun k => S (k+2) - S k) atTop (𝓝 (cosh u)) := by
  have hlt : 0 < exp u - exp (-u) := sub_pos.2 (exp_lt_exp.2 (by linarith))
  set M := S 2 - S 0 with hM
  have hST : Tendsto (fun k => S (k+2)) atTop atTop := by
    refine tendsto_atTop_mono (fun k => (S_ge hu h (k+2))) ?_
    refine tendsto_atTop_add_const_right _ _ (Tendsto.atTop_div_const two_pos ?_)
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)
  have hup : Tendsto (fun k => cosh u + (M^2 + 2*exp u^2)/2 / S (k+2)) atTop (𝓝 (cosh u + 0)) :=
    tendsto_const_nhds.add (hST.const_div_atTop _)
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall (D_ge hu h)) ?_
  filter_upwards [hST.eventually_ge_atTop (2*exp u)] with k hk
  have hd0 : 0 ≤ S (k+2) - S k := (one_pos.le.trans (one_le_cosh u)).trans (D_ge hu h k)
  have hdM : S (k+2) - S k ≤ M := D_anti (Nat.zero_le k)
  have := D_le (d := S (k+2) - S k) hu h (S_nonneg k) hd0 (by simp [S]) (by simpa using hk)
  rw [add_sub_cancel] at this
  have h2 := le_of_mul_le_mul_right this hlt
  have hSp : 0 < S (k+2) := lt_of_lt_of_le (by positivity) hk
  have h3 : ((S (k+2) - S k)^2 + 2*exp u^2)/S (k+2) ≤ (M^2 + 2*exp u^2)/S (k+2) := by gcongr
  have h4 : (M^2 + 2*exp u^2)/2/S (k+2) = (M^2 + 2*exp u^2)/S (k+2)/2 := by ring
  rw [h4]; linarith

lemma S_even (r : ℕ) : ∀ n, S (2*n+r) = S r + ∑ i ∈ Finset.range n, (S (2*i+r+2) - S (2*i+r))
  | 0 => by simp
  | n+1 => by
      rw [Finset.sum_range_succ, ← add_assoc, ← S_even r n, show 2*(n+1)+r = 2*n+r+2 by ring]; ring

lemma tend_S {u : ℝ} (hu : 0 < u) (h : sinh (2*u) - 2*u = 1) :
    Tendsto (fun k : ℕ => S k / k) atTop (𝓝 (cosh u / 2)) := by
  have key : ∀ r : ℕ, Tendsto (fun n : ℕ => S (2*n+r) / ((2*n+r : ℕ):ℝ)) atTop (𝓝 (cosh u / 2)) := by
    intro r
    have t1 : Tendsto (fun i => S (2*i+r+2) - S (2*i+r)) atTop (𝓝 (cosh u)) :=
      (tend_D hu h).comp (tendsto_atTop_mono (fun n => (by omega : n ≤ 2*n+r)) tendsto_id)
    have t2 := t1.cesaro
    have t3 : Tendsto (fun n : ℕ => S r / (n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have t4 : Tendsto (fun n : ℕ => (r:ℝ) / (n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have t5 := (t3.add t2).div (tendsto_const_nhds (x := (2:ℝ)) |>.add t4) (by norm_num)
    simp only [zero_add, add_zero] at t5
    refine t5.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    simp only [Pi.div_apply]
    rw [S_even r n]; push_cast; field_simp
  have k0 := key 0
  have k1 := key 1
  rw [tendsto_iff_forall_eventually_mem] at k0 k1 ⊢
  intro s hs
  obtain ⟨a, ha⟩ := eventually_atTop.1 (k0 s hs)
  obtain ⟨b, hb⟩ := eventually_atTop.1 (k1 s hs)
  refine eventually_atTop.2 ⟨2*a+2*b+1, fun k hk => ?_⟩
  rcases Nat.even_or_odd' k with ⟨c, rfl | rfl⟩
  · exact ha c (by omega)
  · exact hb c (by omega)

/-- the objective of the variational formula -/
noncomputable def obj (x : ℝ) : ℝ := (1 + x) * (1 - log x) / (8 * (1 - x))

lemma obj_min {u : ℝ} (hu : 0 < u) (h : sinh (2*u) - 2*u = 1) :
    IsLeast (obj '' Ioo 0 1) (cosh u ^ 2 / 4) := by
  have form : ∀ v : ℝ, 0 < v → obj (exp (-(2*v))) = (1 + 2*v) * cosh v / (8 * sinh v) := by
    intro v hv
    have hs : 0 < sinh v := sinh_pos_iff.2 hv
    have e1 : 1 + exp (-(2*v)) = 2 * exp (-v) * cosh v := by
      rw [cosh_eq]
      have : exp (-v) * exp v = 1 := by rw [← exp_add]; simp
      have e : exp (-(2*v)) = exp (-v) * exp (-v) := by rw [← exp_add]; ring_nf
      rw [e]; linear_combination -this
    have e2 : 1 - exp (-(2*v)) = 2 * exp (-v) * sinh v := by
      rw [sinh_eq]
      have : exp (-v) * exp v = 1 := by rw [← exp_add]; simp
      have e : exp (-(2*v)) = exp (-v) * exp (-v) := by rw [← exp_add]; ring_nf
      rw [e]; linear_combination -this
    unfold obj
    rw [log_exp, e1, e2]
    have := exp_pos (-v)
    field_simp; ring
  have hcs : ∀ v : ℝ, cosh v ^2 = 1 + sinh v ^2 := fun v => by rw [cosh_sq]; ring
  constructor
  · refine ⟨exp (-(2*u)), ⟨exp_pos _, by rw [← exp_zero]; exact exp_lt_exp.2 (by linarith)⟩, ?_⟩
    have hs : 0 < sinh u := sinh_pos_iff.2 hu
    rw [form u hu, show 1 + 2*u = sinh (2*u) by linarith, sinh_two_mul]
    field_simp; ring
  · rintro _ ⟨x, hx, rfl⟩
    have hv : 0 < -(log x)/2 := by have := log_neg hx.1 hx.2; linarith
    set v := -(log x)/2 with hvd
    have hxv : x = exp (-(2*v)) := by
      rw [hvd, show -(2*(-(log x)/2)) = log x by ring, exp_log hx.1]
    rw [hxv, form v hv]
    have hs : 0 < sinh v := sinh_pos_iff.2 hv
    have hcp := cosh_pos v
    let k : ℝ → ℝ := fun w => w - cosh u ^2 * (sinh w / cosh w)
    have hk : ∀ w, HasDerivAt k (1 - cosh u ^2 / cosh w ^2) w := by
      intro w
      have h1 := (((hasDerivAt_sinh w).div (hasDerivAt_cosh w) (cosh_pos w).ne').const_mul (cosh u ^2))
      have h2 := (hasDerivAt_id w).sub h1
      have e : cosh w * cosh w - sinh w * sinh w = 1 := by linear_combination hcs w
      rw [e, mul_one_div] at h2
      exact h2
    have hkc : Continuous k := continuous_iff_continuousAt.2 fun w => (hk w).continuousAt
    have hmin : k u ≤ k v := by
      rcases le_total u v with huv | huv
      · refine monotoneOn_of_deriv_nonneg (convex_Ici u) hkc.continuousOn
          (fun w _ => (hk w).differentiableAt.differentiableWithinAt) ?_ self_mem_Ici huv huv
        intro w hw
        rw [interior_Ici] at hw
        have hw' : u < w := hw
        rw [(hk w).deriv, sub_nonneg, div_le_one (pow_pos (cosh_pos w) 2)]
        exact pow_le_pow_left₀ (cosh_pos u).le
          (cosh_le_cosh.2 (by rw [abs_of_pos hu, abs_of_pos (hu.trans hw')]; exact hw'.le)) 2
      · refine antitoneOn_of_deriv_nonpos (convex_Icc 0 u) hkc.continuousOn
          (fun w _ => (hk w).differentiableAt.differentiableWithinAt) ?_ ⟨hv.le, huv⟩ ⟨hu.le, le_rfl⟩ huv
        intro w hw
        rw [interior_Icc] at hw
        rw [(hk w).deriv, sub_nonpos, one_le_div (pow_pos (cosh_pos w) 2)]
        exact pow_le_pow_left₀ (cosh_pos w).le
          (cosh_le_cosh.2 (by rw [abs_of_pos hu, abs_of_pos hw.1]; exact hw.2.le)) 2
    have hku : cosh u ^2 * (sinh u / cosh u) = sinh (2*u) / 2 := by
      have := (cosh_pos u).ne'
      rw [sinh_two_mul]; field_simp
    have h3 : 2 * cosh u ^2 * (sinh v / cosh v) ≤ 1 + 2*v := by
      simp only [k] at hmin
      rw [hku] at hmin; linarith
    rw [← mul_div_assoc, div_le_iff₀ hcp] at h3
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith

/-- numerical value of the constant -/
lemma obj_num {u : ℝ} (hu : 0 < u) (h : sinh (2*u) - 2*u = 1) :
    0.4883 < cosh u ^ 2 / 4 ∧ cosh u ^ 2 / 4 < 0.48835 := by
  have hF := g_strict
  have up : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → exp x ≤ (∑ m ∈ Finset.range 10, x ^ m / m.factorial) +
      x ^ 10 * (10 + 1) / ((10:ℕ).factorial * 10) := fun x h0 h1 => by
    have := Real.exp_bound' h0 h1 (n := 10) (by norm_num); exact_mod_cast this
  have dn : ∀ x : ℝ, 0 ≤ x → (∑ m ∈ Finset.range 10, x ^ m / m.factorial) ≤ exp x :=
    fun x h0 => Real.sum_le_exp_of_nonneg h0 10
  have sq : ∀ x : ℝ, sinh (2*x) = (exp x ^2 - 1/exp x ^2)/2 := fun x => by
    rw [sinh_eq, exp_neg, show 2*x = x + x by ring, exp_add]; ring
  have l1 : (0.86451:ℝ) < u := by
    refine (hF.lt_iff_lt (show (0.86451:ℝ) ∈ Ici 0 by norm_num [mem_Ici]) hu.le).1 ?_
    show sinh (2*0.86451) - 2*0.86451 < sinh (2*u) - 2*u
    rw [h, sq]
    have h1 := up 0.86451 (by norm_num) (by norm_num)
    have h1' : exp (0.86451:ℝ) ≤ 2.37385 := h1.trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have h2 : exp (0.86451:ℝ)^2 ≤ 2.37385^2 := pow_le_pow_left₀ (exp_pos _).le h1' 2
    have h3 : 1/(2.37385:ℝ)^2 ≤ 1/exp (0.86451:ℝ)^2 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at h2 h3 ⊢; linarith
  have l2 : u < (0.86462:ℝ) := by
    refine (hF.lt_iff_lt hu.le (show (0.86462:ℝ) ∈ Ici 0 by norm_num [mem_Ici])).1 ?_
    show sinh (2*u) - 2*u < sinh (2*0.86462) - 2*0.86462
    rw [h, sq]
    have h1 := dn 0.86462 (by norm_num)
    have h1' : (2.374100:ℝ) ≤ exp (0.86462:ℝ) := le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial]) h1
    have h2 : (2.374100:ℝ)^2 ≤ exp (0.86462:ℝ)^2 := pow_le_pow_left₀ (by norm_num) h1' 2
    have h3 : 1/exp (0.86462:ℝ)^2 ≤ 1/(2.374100:ℝ)^2 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at h2 h3 ⊢; linarith
  have e1 : cosh (2*u) = 2*cosh u^2 - 1 := by rw [cosh_two_mul, sinh_sq]; ring
  have e2 : cosh (2*u)^2 = 1 + (1+2*u)^2 := by
    rw [cosh_sq, show sinh (2*u) = 1+2*u by linarith]; ring
  have e3 := cosh_pos (2*u)
  have e4 : (1+2*(0.86451:ℝ))^2 < (1+2*u)^2 := pow_lt_pow_left₀ (by linarith) (by norm_num) two_ne_zero
  have e5 : (1+2*u)^2 < (1+2*(0.86462:ℝ))^2 := pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
  constructor
  · have : (2.9064:ℝ) < cosh (2*u) := by
      refine lt_of_pow_lt_pow_left₀ 2 e3.le ?_
      rw [e2]; norm_num at e4 ⊢; linarith
    linarith
  · have : cosh (2*u) < (2.9068:ℝ) := by
      refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
      rw [e2]; norm_num at e5 ⊢; linarith
    linarith

end Swarm
