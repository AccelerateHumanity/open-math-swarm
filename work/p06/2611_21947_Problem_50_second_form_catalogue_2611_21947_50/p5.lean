
/-- polar -/
def pol (K : Set V) : Set V := {y | ∀ x ∈ K, ip x y ≤ 1}

lemma pol_body {K : Set V} (hK : Body K) : Body (pol K) where
  conv := by
    intro x hx y hy a b ha hb hab z hz
    rw [ip_add, ip_smul, ip_smul]
    nlinarith [hx z hz, hy z hz]
  comp := by
    obtain ⟨s, hs, hsK⟩ := small_mem hK.int
    have hcl : IsClosed (pol K) := by
      have : pol K = ⋂ x ∈ K, {y | ip x y ≤ 1} := by ext; simp [pol]
      rw [this]
      exact isClosed_biInter fun x _ => isClosed_le (by unfold ip; fun_prop) continuous_const
    refine (isCompact_ip_le ((s ^ 2)⁻¹)).of_isClosed_subset hcl fun y hy => ?_
    simp only [mem_ofPred_eq]
    by_cases h0 : ip y y = 0
    · rw [h0]; positivity
    have hpos : 0 < ip y y := lt_of_le_of_ne (ip_self_nonneg y) (Ne.symm h0)
    set t := √(ip y y)
    have t0 : 0 < t := Real.sqrt_pos.2 hpos
    have tt : t ^ 2 = ip y y := Real.sq_sqrt hpos.le
    have := hy ((s * t⁻¹) • y) (hsK _ (by
      rw [ip_smul, smul_ip, ← tt]; apply le_of_eq; field_simp))
    rw [smul_ip, ← tt] at this
    have e : s * t⁻¹ * t ^ 2 = s * t := by field_simp
    rw [e] at this
    rw [← tt, ← one_div, le_div_iff₀ (by positivity)]
    have h2 : 0 < s * t := by positivity
    nlinarith
  symm := by
    intro y hy x hx
    have := hy (-x) (hK.symm x hx)
    rw [neg_ip] at this
    rwa [ip_neg]
  int := by
    obtain ⟨m, hm, hmax⟩ := hK.comp.exists_isMaxOn ⟨0, interior_subset hK.int⟩
      (show Continuous fun x : V => ip x x by unfold ip; fun_prop).continuousOn
    have h0 := ip_self_nonneg m
    have hsub : {y : V | ip y y < (ip m m + 1)⁻¹} ⊆ pol K := by
      intro y hy x hx
      simp only [mem_ofPred_eq] at hy
      have h1 : ip x x ≤ ip m m := hmax hx
      have h2 := ip_cs x y
      have h3 : ip x x * ip y y ≤ 1 := by
        have h4 := ip_self_nonneg y
        have h5 : ip y y * (ip m m + 1) < 1 := by rwa [← lt_div_iff₀ (by linarith), one_div]
        nlinarith
      exact (abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (h2.trans h3))).2
    refine interior_maximal hsub (isOpen_lt (by unfold ip; fun_prop) continuous_const) ?_
    simp only [mem_ofPred_eq, ip, Pi.zero_apply]
    simp only [ip] at h0
    simp only [mul_zero, add_zero]
    exact inv_pos.2 (by linarith)

lemma pol_pol {K : Set V} (hK : Body K) : pol (pol K) = K := by
  apply Subset.antisymm
  · intro x hx
    by_contra hcon
    obtain ⟨f, u, hu, hux⟩ := geometric_hahn_banach_closed_point hK.conv hK.comp.isClosed hcon
    obtain ⟨a, ha⟩ := dual_ip f
    simp only [ha] at hu hux
    have u0 : 0 < u := by simpa [ip] using hu 0 (interior_subset hK.int)
    have := hx (u⁻¹ • a) (fun y hy => by
      rw [ip_smul, ip_comm, inv_mul_le_iff₀ u0]; linarith [hu y hy])
    rw [smul_ip, inv_mul_le_iff₀ u0] at this
    linarith
  · intro x hx y hy
    rw [ip_comm]; exact hy x hx

lemma ip_e0 (x : V) : ip ![1,0,0] x = x 0 := by simp [ip]
lemma ip_e1 (x : V) : ip ![0,1,0] x = x 1 := by simp [ip]
lemma ip_e2 (x : V) : ip ![0,0,1] x = x 2 := by simp [ip]

lemma hold {x y : V} (hx : x ∈ Cub) (hy : y ∈ Oct) : ip x y ≤ 1 := by
  simp only [Oct, mem_ofPred_eq, n1] at hy
  have h : ∀ i, x i * y i ≤ |y i| := fun i => by
    have := hx i
    calc x i * y i ≤ |x i * y i| := le_abs_self _
      _ = |x i| * |y i| := abs_mul _ _
      _ ≤ 1 * |y i| := by gcongr
      _ = _ := one_mul _
  simp only [ip]; linarith [h 0, h 1, h 2]

lemma pol_oct : pol Oct = Cub := by
  apply Subset.antisymm
  · intro y hy i
    have a0 := hy _ oct_mem0.1
    have a1 := hy _ oct_mem0.2.1
    have a2 := hy _ oct_mem0.2.2
    have neg : ∀ x ∈ Oct, -x ∈ Oct := by intro x hx; simpa [Oct, n1] using hx
    have b0 := hy _ (neg _ oct_mem0.1)
    have b1 := hy _ (neg _ oct_mem0.2.1)
    have b2 := hy _ (neg _ oct_mem0.2.2)
    rw [neg_ip] at b0 b1 b2
    rw [ip_e0] at a0 b0
    rw [ip_e1] at a1 b1
    rw [ip_e2] at a2 b2
    rw [abs_le]
    fin_cases i <;> constructor <;> simp <;> linarith
  · intro y hy x hx
    rw [ip_comm]; exact hold hy hx

lemma pol_cub : pol Cub = Oct := by
  apply Subset.antisymm
  · intro y hy
    obtain ⟨s, hs, hs'⟩ : ∃ s : V, s ∈ Cub ∧ ip s y = n1 y := by
      refine ⟨fun i => if 0 ≤ y i then 1 else -1, fun i => ?_, ?_⟩
      · dsimp only; split_ifs <;> simp
      · have : ∀ i, (if 0 ≤ y i then (1:ℝ) else -1) * y i = |y i| := by
          intro i; split_ifs with h
          · rw [abs_of_nonneg h, one_mul]
          · rw [abs_of_neg (not_le.1 h)]; ring
        simp only [ip, n1, this]
    have := hy s hs
    rwa [hs'] at this
  · intro y hy x hx
    exact hold hx hy

lemma pol_ball : pol Ball = Ball := by
  apply Subset.antisymm
  · intro y hy
    by_contra h
    simp only [Ball, mem_ofPred_eq, not_le] at h
    set t := √(ip y y)
    have hpos : 0 < ip y y := by linarith
    have t0 : 0 < t := Real.sqrt_pos.2 hpos
    have tt : t ^ 2 = ip y y := Real.sq_sqrt hpos.le
    have := hy (t⁻¹ • y) (by simp only [Ball, mem_ofPred_eq]; rw [ip_smul, smul_ip, ← tt]; apply le_of_eq; field_simp)
    rw [smul_ip, ← tt] at this
    have e : t⁻¹ * t ^ 2 = t := by field_simp
    rw [e] at this
    nlinarith
  · intro y hy x hx
    simp only [Ball, mem_ofPred_eq] at hx hy
    have h2 := ip_cs x y
    have h3 : ip x x * ip y y ≤ 1 := by nlinarith [ip_self_nonneg x, ip_self_nonneg y]
    exact (abs_le.1 ((sq_le_one_iff_abs_le_one _).1 (h2.trans h3))).2

lemma adjoint (T : V ≃ₗ[ℝ] V) : ∃ S : V ≃ₗ[ℝ] V, ∀ x y, ip (T x) (S y) = ip x y := by
  let S0 := rows (T.symm ![1,0,0]) (T.symm ![0,1,0]) (T.symm ![0,0,1])
  have h : ∀ z y, ip z (S0 y) = ip (T.symm z) y := by
    intro z y
    have hz : z = z 0 • (![1,0,0] : V) + z 1 • (![0,1,0] : V) + z 2 • (![0,0,1] : V) := by
      ext i; fin_cases i <;> simp
    conv_rhs => rw [hz]
    simp only [map_add, map_smul, add_ip, smul_ip]
    simp [S0, rows, ip]
  have hi : Function.Injective S0 := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    apply ip_self_eq_zero
    have := h (T y) y
    rw [hy] at this
    simpa [ip] using this.symm
  refine ⟨LinearEquiv.ofBijective S0 ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩, fun x y => ?_⟩
  have h3 : ip (T x) (S0 y) = ip x y := by simpa using h (T x) y
  exact h3

lemma adm_pol {K D : Set V} {l : ℝ} (hl : 0 < l) (h : Adm K D l) : Adm (pol K) (pol D) l := by
  obtain ⟨T, h1, h2⟩ := h
  obtain ⟨S, hS⟩ := adjoint T
  refine ⟨S.trans (LinearEquiv.smulOfNeZero ℝ V l hl.ne'), fun w hw => ?_, fun y hy => ⟨S y, ?_, by simp⟩⟩
  · refine ⟨S.symm (l⁻¹ • w), fun k hk => ?_, by simp [smul_smul, hl.ne']⟩
    obtain ⟨d, hd, e⟩ := h2 k hk
    rw [← hS]
    simp only [LinearEquiv.apply_symm_apply, e]
    rw [ip_smul, smul_ip, ← mul_assoc, inv_mul_cancel₀ hl.ne', one_mul]
    exact hw d hd
  · intro d hd
    obtain ⟨k, hk, rfl⟩ := h1 d hd
    rw [hS]; exact hy k hk

/-! ### the local estimate -/

lemma quad2 {A B C u w : ℝ} (hC : 0 < C) (h : B ^ 2 ≤ A * C) : 0 ≤ A * u ^ 2 + 2 * B * u * w + C * w ^ 2 := by
  have : 0 ≤ C * (A * u ^ 2 + 2 * B * u * w + C * w ^ 2) := by
    nlinarith [sq_nonneg (C * w + B * u), mul_nonneg (sub_nonneg.2 h) (sq_nonneg u)]
  exact nonneg_of_mul_nonneg_right this hC

/-- the quadratic form -/
def Q (t x y z : ℝ) : ℝ := (1 + t) * (x ^ 2 + y ^ 2 + z ^ 2) - t * (x + y + z) ^ 2

lemma estA {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 800) (x y z : ℝ) :
    (x + y - z) ^ 2 ≤ (3 - 8 / 5 * t) * Q t x y z := by
  have k := quad2 (A := (3 - 8/5*t) * (1 - t) / 2 - 1) (B := 1 - (3 - 8/5*t) * t) (C := (3 - 8/5*t) - 1)
    (u := x + y) (w := z) (by linarith) (by nlinarith [mul_nonneg h0 h0, mul_nonneg h0 (mul_nonneg h0 h0), mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 (mul_nonneg h0 h0)) (sub_nonneg.2 h1)])
  have v : 0 ≤ (3 - 8/5*t) * (1 + t) / 2 * (x - y) ^ 2 := by
    have : 0 ≤ (3 - 8/5*t) := by linarith
    positivity
  have e : (3 - 8 / 5 * t) * Q t x y z - (x + y - z) ^ 2 = ((3 - 8/5*t) * (1 - t) / 2 - 1) * (x + y) ^ 2 +
      2 * (1 - (3 - 8/5*t) * t) * (x + y) * z + ((3 - 8/5*t) - 1) * z ^ 2 + (3 - 8/5*t) * (1 + t) / 2 * (x - y) ^ 2 := by
    simp only [Q]; ring
  linarith

lemma estB {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 800) (x y z : ℝ) :
    ((1 - 8 * t) * x + y + z) ^ 2 ≤ (3 - 8 / 5 * t) * Q t x y z := by
  have k := quad2 (A := (3 - 8/5*t) * (1 - t) / 2 - 1) (B := - (1 - 8 * t) - (3 - 8/5*t) * t)
    (C := (3 - 8/5*t) - (1 - 8 * t) ^ 2)
    (u := y + z) (w := x) (by nlinarith) (by nlinarith [mul_nonneg h0 h0, mul_nonneg h0 (mul_nonneg h0 h0), mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 (mul_nonneg h0 h0)) (sub_nonneg.2 h1)])
  have v : 0 ≤ (3 - 8/5*t) * (1 + t) / 2 * (y - z) ^ 2 := by
    have : 0 ≤ (3 - 8/5*t) := by linarith
    positivity
  have e : (3 - 8 / 5 * t) * Q t x y z - ((1 - 8 * t) * x + y + z) ^ 2 = ((3 - 8/5*t) * (1 - t) / 2 - 1) * (y + z) ^ 2 +
      2 * (- (1 - 8 * t) - (3 - 8/5*t) * t) * (y + z) * x + ((3 - 8/5*t) - (1 - 8 * t) ^ 2) * x ^ 2
      + (3 - 8/5*t) * (1 + t) / 2 * (y - z) ^ 2 := by
    simp only [Q]; ring
  linarith

lemma sum_sq_bound {a b c δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hc1 : c ≤ 1)
    (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 100) (hs : a + b + c ≤ 1 + δ) : a ^ 2 + b ^ 2 + c ^ 2 ≤ 1 + δ ^ 2 := by
  have key : ∀ m k l : ℝ, 0 ≤ m → 0 ≤ k → 0 ≤ l → m ≤ 1 → k ≤ m → l ≤ m → m + k + l ≤ 1 + δ →
      m ^ 2 + k ^ 2 + l ^ 2 ≤ 1 + δ ^ 2 := by
    intro m k l hm hk hl hm1 hkm hlm hs
    rcases le_total (m + k + l) 1 with h | h
    · nlinarith [mul_nonneg hm hk, mul_nonneg hm hl, mul_nonneg hk hl, sq_nonneg δ]
    · have e : 0 ≤ (1 - m) * (m + 1 - (m + k + l)) := mul_nonneg (by linarith) (by linarith)
      have e2 : (m + k + l - 1) ^ 2 ≤ δ ^ 2 := by
        apply pow_le_pow_left₀ <;> linarith
      nlinarith [mul_nonneg hk hl]
  rcases le_total a b with h | h <;> rcases le_total b c with h' | h' <;> rcases le_total a c with h'' | h''
  · linarith [key c a b hc ha hb hc1 h'' h' (by linarith)]
  · linarith [key c a b hc ha hb hc1 (by linarith) h' (by linarith)]
  · linarith [key b a c hb ha hc hb1 h h' (by linarith)]
  · linarith [key b a c hb ha hc hb1 h h' (by linarith)]
  · linarith [key c a b hc ha hb hc1 h'' h' (by linarith)]
  · linarith [key a b c ha hb hc ha1 h h'' (by linarith)]
  · linarith [key a b c ha hb hc ha1 h (by linarith) (by linarith)]
  · linarith [key a b c ha hb hc ha1 h h'' (by linarith)]

lemma Q_upper {x : V} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 100) (hc : x ∈ Cub) (hn : n1 x ≤ 1 + δ) :
    Q (δ / 8) (x 0) (x 1) (x 2) ≤ 1 + 5 / 4 * δ ^ 2 := by
  have hs := sum_sq_bound (abs_nonneg (x 0)) (abs_nonneg (x 1)) (abs_nonneg (x 2)) (hc 0) (hc 1) (hc 2) h0 h1 hn
  simp only [sq_abs] at hs
  have hn2 : n1 x ^ 2 ≤ (1 + δ) ^ 2 := pow_le_pow_left₀ (n1_nonneg x) hn 2
  have e : n1 x ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 2 * (|x 0 * x 1| + |x 0 * x 2| + |x 1 * x 2|) := by
    simp only [n1, abs_mul]
    linear_combination sq_abs (x 0) + sq_abs (x 1) + sq_abs (x 2)
  have a1 := neg_abs_le (x 0 * x 1)
  have a2 := neg_abs_le (x 0 * x 2)
  have a3 := neg_abs_le (x 1 * x 2)
  have k : (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) - (x 0 + x 1 + x 2) ^ 2 ≤ n1 x ^ 2 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
    rw [e]; nlinarith
  have k2 := mul_le_mul_of_nonneg_left (k.trans (by linarith : _ ≤ (1 + δ) ^ 2 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)))
    (by linarith : 0 ≤ δ / 8)
  have k3 := mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ 1 - δ / 8)
  simp only [Q]
  nlinarith

/-- a point with small quadratic form belongs to the body -/
lemma mem_of_Q {L : Set V} (hL : Body L) (hO : Oct ⊆ L) {a : V} (ha : a ∈ L) {δ : ℝ} (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1 / 100) (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) (hs : a 0 + a 1 + a 2 = 1 + δ) {x : V}
    (hx : (3 - δ / 5) * Q (δ / 8) (x 0) (x 1) (x 2) ≤ 1) : x ∈ L := by
  have t0 : 0 ≤ δ / 8 := by positivity
  have t1 : δ / 8 ≤ 1 / 800 := by linarith
  have A : ∀ x y z : ℝ, (3 - δ / 5) * Q (δ / 8) x y z ≤ 1 → x + y - z ≤ 1 ∧ -1 ≤ x + y - z := by
    intro x y z h
    have := estA t0 t1 x y z
    have h2 : (x + y - z) ^ 2 ≤ 1 := by
      have e : 3 - 8 / 5 * (δ / 8) = 3 - δ / 5 := by ring
      rw [e] at this; linarith
    have := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h2)
    exact ⟨this.2, this.1⟩
  have B : ∀ x y z : ℝ, (3 - δ / 5) * Q (δ / 8) x y z ≤ 1 → (1 - δ) * x + y + z ≤ 1 := by
    intro x y z h
    have := estB t0 t1 x y z
    have h2 : ((1 - δ) * x + y + z) ^ 2 ≤ 1 := by
      have e : 3 - 8 / 5 * (δ / 8) = 3 - δ / 5 := by ring
      have e' : 1 - 8 * (δ / 8) = 1 - δ := by ring
      rw [e, e'] at this; linarith
    exact (abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h2)).2
  have p1 : ∀ x y z, Q (δ / 8) x y z = Q (δ / 8) y x z := fun x y z => by simp only [Q]; ring
  have p2 : ∀ x y z, Q (δ / 8) x y z = Q (δ / 8) z y x := fun x y z => by simp only [Q]; ring
  have p3 : ∀ x y z, Q (δ / 8) x y z = Q (δ / 8) x z y := fun x y z => by simp only [Q]; ring
  have p4 : ∀ x y z, Q (δ / 8) x y z = Q (δ / 8) (-x) (-y) (-z) := fun x y z => by simp only [Q]; ring
  have pos : ∀ x : V, (3 - δ / 5) * Q (δ / 8) (x 0) (x 1) (x 2) ≤ 1 → (∀ i, 0 ≤ x i) → x ∈ L := by
    intro x hx hx0
    have b0 := B _ _ _ hx
    have b1 := B (x 1) (x 0) (x 2) (by rwa [p1])
    have b2 := B (x 2) (x 1) (x 0) (by rwa [p2])
    obtain ⟨m, hm0, hm, hm1⟩ : ∃ m, 0 ≤ m ∧ (∀ i, m ≤ x i) ∧ x 0 + x 1 + x 2 - δ * m ≤ 1 := by
      have x0 := hx0 0
      have x1 := hx0 1
      have x2 := hx0 2
      have c0 : x 0 ≤ x 1 → x 0 ≤ x 2 → ∀ i, x 0 ≤ x i := by
        intro h h' i; fin_cases i <;> simp <;> linarith
      have c1 : x 1 ≤ x 0 → x 1 ≤ x 2 → ∀ i, x 1 ≤ x i := by
        intro h h' i; fin_cases i <;> simp <;> linarith
      have c2 : x 2 ≤ x 0 → x 2 ≤ x 1 → ∀ i, x 2 ≤ x i := by
        intro h h' i; fin_cases i <;> simp <;> linarith
      rcases le_total (x 0) (x 1) with h | h
      · rcases le_total (x 0) (x 2) with h' | h'
        · exact ⟨x 0, x0, c0 h h', by linarith⟩
        · exact ⟨x 2, x2, c2 h' (h'.trans h), by linarith⟩
      · rcases le_total (x 1) (x 2) with h' | h'
        · exact ⟨x 1, x1, c1 h h', by linarith⟩
        · exact ⟨x 2, x2, c2 (h'.trans h) h', by linarith⟩
    have hz : (0 : V) ∈ L := interior_subset hL.int
    have hma : ∀ i, 0 ≤ x i - m * a i := fun i => by nlinarith [hm i, ha0 i, ha1 i]
    have hh0 := hma 0
    have hh1 := hma 1
    have hh2 := hma 2
    have : ∑ i : Fin 5, (![m, x 0 - m * a 0, x 1 - m * a 1, x 2 - m * a 2, 1 - (x 0 + x 1 + x 2 - δ * m)] i) •
        ((![a, ![1,0,0], ![0,1,0], ![0,0,1], 0] : Fin 5 → V) i) ∈ L := by
      apply hL.conv.sum_mem
      · intro i _; fin_cases i <;> simp <;> linarith
      · simp [Fin.sum_univ_five]; linear_combination (-m) * hs
      · intro i _
        fin_cases i
        · exact ha
        · exact hO oct_mem0.1
        · exact hO oct_mem0.2.1
        · exact hO oct_mem0.2.2
        · exact hz
    convert this using 1
    ext i; fin_cases i <;> simp [Fin.sum_univ_five]
  have hneg : (3 - δ / 5) * Q (δ / 8) ((-x) 0) ((-x) 1) ((-x) 2) ≤ 1 := by
    simp only [Pi.neg_apply]; rwa [← p4]
  have a0 := A _ _ _ hx
  have a1 := A (x 0) (x 2) (x 1) (by rwa [← p3])
  have a2 := A (x 2) (x 1) (x 0) (by rwa [← p2])
  rcases le_total 0 (x 0) with h | h <;> rcases le_total 0 (x 1) with h' | h' <;> rcases le_total 0 (x 2) with h'' | h''
  · exact pos x hx (by intro i; fin_cases i <;> simpa)
  all_goals try (apply hO; simp only [Oct, mem_ofPred_eq, n1]; simp only [abs_of_nonneg, abs_of_nonpos, h, h', h'']; linarith)
  have := hL.symm _ (pos (-x) hneg (by intro i; fin_cases i <;> simpa))
  simpa using this

lemma local_pos {L : Set V} (hL : Body L) (hO : Oct ⊆ L) (hC : L ⊆ Cub) {a : V} (ha : a ∈ L) {δ : ℝ} (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1 / 100) (ha0 : ∀ i, 0 ≤ a i) (hs : n1 a = 1 + δ) (hmax : ∀ x ∈ L, n1 x ≤ 1 + δ) :
    Adm L Ball (√(3 - δ / 10)) := by
  let H : Matrix (Fin 3) (Fin 3) ℝ := !![1, -(δ/8), -(δ/8); -(δ/8), 1, -(δ/8); -(δ/8), -(δ/8), 1]
  have hH : ∀ x : V, ip x (H.mulVec x) = Q (δ / 8) (x 0) (x 1) (x 2) := by
    intro x; simp [ip, H, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Q]; ring
  have hpd : H.PosDef := by
    refine posDef_mk _ ?_ fun x hx => ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [H]
    · rw [hH]
      have : 0 < ip x x := lt_of_le_of_ne (ip_self_nonneg x) fun h => hx (ip_self_eq_zero h.symm)
      simp only [ip] at this
      simp only [Q]
      nlinarith [mul_nonneg h0 (sq_nonneg (x 0 - x 1)), mul_nonneg h0 (sq_nonneg (x 0 - x 2)), mul_nonneg h0 (sq_nonneg (x 1 - x 2))]
  have hc : 0 < 3 - δ / 5 := by linarith
  have := adm_of_quad (K := L) H hpd (a := (3 - δ / 5)⁻¹) (b := 1 + 5 / 4 * δ ^ 2) (by positivity) (by positivity)
    (fun x hx => by
      rw [hH] at hx
      refine mem_of_Q hL hO ha h0 h1 ha0 (fun i => (abs_le.1 (hC ha i)).2) ?_ ?_
      · rw [← hs, n1, abs_of_nonneg (ha0 0), abs_of_nonneg (ha0 1), abs_of_nonneg (ha0 2)]
      · rwa [← one_div, le_div_iff₀ hc, mul_comm] at hx)
    (fun x hx => by rw [hH]; exact Q_upper h0 h1 (hC hx) (hmax x hx))
  refine Adm.mono Ball_star (Real.sqrt_nonneg _) ?_ (Real.sqrt_pos.2 (by linarith)) this
  apply Real.sqrt_le_sqrt
  rw [div_inv_eq_mul]
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 h0) h0]

/-- diagonal sign change -/
lemma sign_map (a : V) : ∃ S : V ≃ₗ[ℝ] V, (∀ i, 0 ≤ S a i) ∧ ∀ x i, |S x i| = |x i| := by
  let s : V := fun i => if 0 ≤ a i then 1 else -1
  have hs : ∀ i, s i * s i = 1 := fun i => by simp only [s]; split_ifs <;> norm_num
  have hs1 : ∀ i, |s i| = 1 := fun i => by simp only [s]; split_ifs <;> norm_num
  let f : V →ₗ[ℝ] V :=
    { toFun := fun x i => s i * x i
      map_add' := fun x y => by ext i; simp; ring
      map_smul' := fun c x => by ext i; simp; ring }
  have hff : f ∘ₗ f = LinearMap.id := by
    ext1 x; ext i; simp [f, ← mul_assoc, hs]
  refine ⟨LinearEquiv.ofLinearMap f f hff hff, fun i => ?_, fun x i => ?_⟩
  · change 0 ≤ s i * a i
    simp only [s]; split_ifs with h
    · linarith
    · push Not at h; linarith
  · change |s i * x i| = |x i|
    rw [abs_mul, hs1, one_mul]

lemma cont_n1 : Continuous n1 := by unfold n1; fun_prop

lemma local_norm {L : Set V} (hL : Body L) (hO : Oct ⊆ L) (hC : L ⊆ Cub) (hn : ∀ x ∈ L, n1 x ≤ 1 + 1 / 100) :
    ∃ δ, 0 ≤ δ ∧ δ ≤ 1 / 100 ∧ Adm L Oct (1 + δ) ∧ Adm L Ball (√(3 - δ / 10)) := by
  obtain ⟨a, ha, hmax⟩ := hL.comp.exists_isMaxOn ⟨0, interior_subset hL.int⟩ cont_n1.continuousOn
  have hmax : ∀ x ∈ L, n1 x ≤ n1 a := fun x hx => hmax hx
  have h1 : 1 ≤ n1 a := by
    have := hmax _ (hO oct_mem0.1); simpa [n1] using this
  refine ⟨n1 a - 1, by linarith, by linarith [hn a ha], ?_, ?_⟩
  · refine ⟨LinearEquiv.refl ℝ V, fun x hx => ⟨x, hO hx, rfl⟩, fun y hy => ⟨(n1 a)⁻¹ • y, ?_, ?_⟩⟩
    · simp only [Oct, mem_ofPred_eq, n1_smul]
      rw [abs_of_pos (by positivity), inv_mul_le_iff₀ (by linarith), mul_one]; exact hmax y hy
    · have : n1 a ≠ 0 := by linarith
      simp [smul_smul, this]
  · obtain ⟨S, hSa, hS⟩ := sign_map a
    have hSn : ∀ x, n1 (S x) = n1 x := fun x => by simp only [n1, hS]
    apply adm_image S
    refine local_pos (hL.image S) (a := S a) ?_ ?_ ⟨a, ha, rfl⟩ (by linarith) (by linarith [hn a ha]) hSa
      (by rw [hSn]; ring) ?_
    · intro x hx
      refine ⟨S.symm x, hO ?_, by simp⟩
      have := hSn (S.symm x)
      simp only [LinearEquiv.apply_symm_apply] at this
      simp only [Oct, mem_ofPred_eq] at *; rwa [← this]
    · rintro _ ⟨x, hx, rfl⟩ i; rw [hS]; exact hC hx i
    · rintro _ ⟨x, hx, rfl⟩; rw [hSn]; linarith [hmax x hx]
