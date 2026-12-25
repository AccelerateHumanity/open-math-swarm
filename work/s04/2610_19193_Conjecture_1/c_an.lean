
theorem certs_good : ∀ c ∈ certs, Good c := by decide +kernel

theorem certs_complete : ∀ τ ∈ types 7, Ok τ → ∃ c ∈ certs, c.τ = τ := by decide +kernel

theorem certs_identity : ∀ c ∈ certs, ∀ ξ η : ℕ → ℝ,
    (c.τ.map (fun i => (ξ i.r - ξ i.l) * (η i.t - η i.b))).sum = (ξ 1 - ξ 0) * (η 1 - η 0) := by
  simp only [certs, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, by simp⟩ <;>
  · intro ξ η
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring

/-- real value of `z.1 + z.2 √d`, in units of `1/420` -/
noncomputable def val (d : ℕ) (z : ℤ × ℤ) : ℝ := (z.1 + z.2 * √(d : ℝ)) / 420

theorem val_sub (d : ℕ) (z w : ℤ × ℤ) : val d (z - w) = val d z - val d w := by
  simp only [val, Prod.fst_sub, Prod.snd_sub]; push_cast; ring

theorem val_smul (d : ℕ) (m : ℤ) (z : ℤ × ℤ) : val d (m • z) = m * val d z := by
  simp only [val, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; push_cast; ring

theorem val_pos (d : ℕ) (z : ℤ × ℤ) (h : PosQ d z) : 0 < val d z := by
  have hs : √(d : ℝ) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  have h0 := Real.sqrt_nonneg (d : ℝ)
  unfold val
  apply div_pos _ (by norm_num)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1' : (0 : ℝ) < z.1 := by exact_mod_cast h1
    have h2' : (d : ℝ) * (z.2 : ℝ) ^ 2 < (z.1 : ℝ) ^ 2 := by exact_mod_cast h2
    have h3 : ((z.2 : ℝ) * √(d : ℝ)) ^ 2 < (z.1 : ℝ) ^ 2 := by rw [mul_pow, hs]; linarith
    have := abs_lt.1 (abs_lt_of_sq_lt_sq h3 h1'.le)
    linarith
  · have h1' : (0 : ℝ) < z.2 := by exact_mod_cast h1
    have h2' : (z.1 : ℝ) ^ 2 < (d : ℝ) * (z.2 : ℝ) ^ 2 := by exact_mod_cast h2
    have h3 : (z.1 : ℝ) ^ 2 < ((z.2 : ℝ) * √(d : ℝ)) ^ 2 := by rw [mul_pow, hs]; linarith
    have := abs_lt.1 (abs_lt_of_sq_lt_sq h3 (by positivity))
    linarith

theorem good1_real (d : ℕ) (w h : ℤ × ℤ) (hg : Good1 d w h) :
    0 < val d w ∧ 0 < val d h ∧ val d w ≤ 1 ∧ val d h ≤ 1 ∧ val d w * val d h = 1 / 7 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hg
  have e : val d (420, 0) = 1 := by simp [val]
  refine ⟨val_pos _ _ h1, val_pos _ _ h2, ?_, ?_, ?_⟩
  · rcases h3 with h3 | h3
    · rw [h3, e]
    · have := val_pos _ _ h3
      rw [val_sub, e] at this; linarith
  · rcases h4 with h4 | h4
    · rw [h4, e]
    · have := val_pos _ _ h4
      rw [val_sub, e] at this; linarith
  · have hs : √(d : ℝ) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
    have h5' : (w.1 : ℝ) * h.1 + d * (w.2 * h.2) = 25200 := by exact_mod_cast h5
    have h6' : (w.1 : ℝ) * h.2 + w.2 * h.1 = 0 := by exact_mod_cast h6
    unfold val
    linear_combination (1 / 176400) * h5' + (√(d : ℝ) / 176400) * h6' +
      ((w.2 : ℝ) * h.2 / 176400) * hs

/-- one rectangle: the product of the deviations is almost nonpositive -/
theorem single1 (n u v a b δ : ℝ) (hn : 0 < n) (hu : 0 < u) (hv : 0 < v) (huv : u * v = 1 / 7)
    (hw : 0 < n * u + a) (hh : 0 < n * v + b) (hδ : |δ| ≤ 280)
    (hA : (n * u + a) * (n * v + b) = n ^ 2 / 7 + δ) : a * b * n ^ 2 ≤ 548800 := by
  obtain ⟨d1, d2⟩ := abs_le.1 hδ
  have hs : n * (u * b + v * a) = δ - a * b := by
    linear_combination hA - n ^ 2 * huv
  have hsq : 4 / 7 * (a * b * n ^ 2) ≤ (δ - a * b) ^ 2 := by
    rw [← hs]
    have : (n * (u * b + v * a)) ^ 2 = (n * (u * b - v * a)) ^ 2 + 4 * (u * v) * (a * b * n ^ 2) := by
      ring
    rw [this, huv]
    nlinarith [sq_nonneg (n * (u * b - v * a))]
  rcases le_or_gt (a * b) 0 with h | h
  · nlinarith [sq_nonneg n]
  · rcases mul_pos_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have : 0 < n * (u * b + v * a) := by positivity
      have h1 : (δ - a * b) ^ 2 ≤ 560 ^ 2 := by
        apply sq_le_sq' <;> linarith
      linarith
    · have h1 : 0 < (n * u + a) * (-b) := mul_pos hw (by linarith)
      have h2 : 0 < (n * v + b) * (-a) := mul_pos hh (by linarith)
      have h3 : a * b < -δ := by nlinarith
      have h4 : (δ - a * b) ^ 2 ≤ 560 ^ 2 := by
        apply sq_le_sq' <;> linarith
      linarith

/-- one rectangle: the deviations are small -/
theorem single2 (n u v a b δ : ℝ) (hn : 1000000000 ≤ n) (hu : 0 < u) (hv : 0 < v) (hu1 : u ≤ 1)
    (huv : u * v = 1 / 7) (hδ : |δ| ≤ 280)
    (hA : (n * u + a) * (n * v + b) = n ^ 2 / 7 + δ)
    (hab : |a * b| * n ^ 2 ≤ 3841600) : |a| < 1 / 1000 := by
  obtain ⟨d1, d2⟩ := abs_le.1 hδ
  have hs : n * (u * b + v * a) = δ - a * b := by
    linear_combination hA - n ^ 2 * huv
  have hv1 : 1 / 7 ≤ v := by nlinarith
  have hc : |a * b| ≤ 1 / 100000000000 := by
    have h0 := abs_nonneg (a * b)
    have : (1000000000 : ℝ) ^ 2 ≤ n ^ 2 := by gcongr
    nlinarith
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  obtain ⟨s, hsd⟩ : ∃ s, s = u * b + v * a := ⟨_, rfl⟩
  rw [← hsd] at hs
  have hs1 : |s| ≤ 1 / 1000000 := by
    have h1 : |n * s| ≤ 281 := by rw [hs, abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < n)] at h1
    have h0 := abs_nonneg s
    nlinarith
  have h1 : v * a ^ 2 = a * s - u * (a * b) := by rw [hsd]; ring
  have h2 : a * s ≤ |a| * (1 / 1000000) := by
    calc a * s ≤ |a * s| := le_abs_self _
      _ = |a| * |s| := abs_mul _ _
      _ ≤ _ := by gcongr
  have h3 : -(u * (a * b)) ≤ 1 / 100000000000 := by nlinarith
  have h4 : 1 / 7 * |a| ^ 2 ≤ v * a ^ 2 := by rw [sq_abs]; gcongr
  by_contra hcon
  push Not at hcon
  nlinarith

theorem list_sum_le (L : List ℝ) (e : ℝ) (he : 0 ≤ e) (h : ∀ x ∈ L, x ≤ e) :
    L.sum ≤ L.length * e ∧ ∀ x ∈ L, L.sum ≤ x + L.length * e := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨h1, h2⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a List.mem_cons_self
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    refine ⟨by linarith, ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · linarith
    · linarith [h2 x hx]

theorem list_sum_bound (L : List ℝ) (m : ℝ) (h : ∀ x ∈ L, |x - m| ≤ 280) :
    |L.sum - L.length * m| ≤ L.length * 280 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have h1 := abs_le.1 (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
    have h2 := abs_le.1 (h a List.mem_cons_self)
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [abs_le]
    constructor <;> linarith

/-- all side lengths of a realization with small defect are close to the equal-area realization -/
theorem close (c : Cert) (hc : c ∈ certs) (n : ℝ) (hn : 1000000000 ≤ n) (x y : ℕ → ℝ)
    (x0 : x 0 = 0) (x1 : x 1 = n) (y0 : y 0 = 0) (y1 : y 1 = n)
    (hp : ∀ i ∈ c.τ, x i.l < x i.r ∧ y i.b < y i.t)
    (hd : ∀ i ∈ c.τ, ∀ j ∈ c.τ, |(ev x y i).area - (ev x y j).area| ≤ 280) :
    ∀ i ∈ c.τ, |(ev x y i).width - n * val c.d (dw c i)| < 1 / 1000 ∧
      |(ev x y i).height - n * val c.d (dh c i)| < 1 / 1000 := by
  obtain ⟨g1, g2, g3, g4, g5, g6, -⟩ := certs_good c hc
  have hn0 : 0 < n := by linarith
  -- areas
  have hsum := certs_identity c hc x y
  rw [x0, x1, y0, y1] at hsum
  have hB : ∀ i ∈ c.τ, |(ev x y i).area - n ^ 2 / 7| ≤ 280 := by
    intro i hi
    have h1 := list_sum_bound (c.τ.map (fun j => (x j.r - x j.l) * (y j.t - y j.b)))
      ((ev x y i).area) (by
        intro z hz
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
        exact hd j hj i hi)
    rw [hsum, List.length_map, g5] at h1
    have h2 := abs_le.1 h1
    push_cast at h2
    rw [abs_le]
    constructor <;> nlinarith
  -- deviations
  have hdev := certs_identity c hc (fun s => x s - n * val c.d (c.xs.getD s (0, 0)))
    (fun s => y s - n * val c.d (c.ys.getD s (0, 0)))
  have e1 : val c.d (420, 0) = 1 := by simp [val]
  have e0 : val c.d (0, 0) = 0 := by simp [val]
  simp only [g1, g2, g3, g4, e1, e0, x0, x1, y0, y1] at hdev
  have key : ∀ i ∈ c.τ, 0 < val c.d (dw c i) ∧ 0 < val c.d (dh c i) ∧ val c.d (dw c i) ≤ 1 ∧
      val c.d (dh c i) ≤ 1 ∧ val c.d (dw c i) * val c.d (dh c i) = 1 / 7 :=
    fun i hi => good1_real _ _ _ (g6 i hi)
  set a : Ix → ℝ := fun i => (ev x y i).width - n * val c.d (dw c i) with ha
  set b : Ix → ℝ := fun i => (ev x y i).height - n * val c.d (dh c i) with hb
  have hsum0 : (c.τ.map (fun i => a i * b i)).sum = 0 := by
    have : (fun i => a i * b i) = (fun i : Ix =>
        ((x i.r - n * val c.d (c.xs.getD i.r (0, 0))) - (x i.l - n * val c.d (c.xs.getD i.l (0, 0)))) *
        ((y i.t - n * val c.d (c.ys.getD i.t (0, 0))) -
          (y i.b - n * val c.d (c.ys.getD i.b (0, 0))))) := by
      funext i
      simp only [ha, hb, dw, dh, val_sub, ev, Rect.width, Rect.height]
      ring
    rw [this, hdev]; ring
  have hA : ∀ i, (n * val c.d (dw c i) + a i) * (n * val c.d (dh c i) + b i) =
      n ^ 2 / 7 + ((ev x y i).area - n ^ 2 / 7) := by
    intro i
    simp only [ha, hb, Rect.area]; ring
  have hle : ∀ i ∈ c.τ, a i * b i ≤ 548800 / n ^ 2 := by
    intro i hi
    obtain ⟨k1, k2, k3, k4, k5⟩ := key i hi
    have hpi := hp i hi
    rw [le_div_iff₀ (by positivity)]
    refine single1 n _ _ (a i) (b i) _ hn0 k1 k2 k5 ?_ ?_ (hB i hi) (hA i)
    · simp only [ha, ev, Rect.width]; linarith
    · simp only [hb, ev, Rect.height]; linarith
  have habs : ∀ i ∈ c.τ, |a i * b i| * n ^ 2 ≤ 3841600 := by
    intro i hi
    have h1 := (list_sum_le (c.τ.map (fun i => a i * b i)) (548800 / n ^ 2) (by positivity) (by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
      exact hle j hj)).2 _ (List.mem_map_of_mem hi)
    rw [hsum0, List.length_map, g5] at h1
    have h2 := hle i hi
    rw [← le_div_iff₀ (by positivity)]
    have h3 : (3841600 : ℝ) / n ^ 2 = 7 * (548800 / n ^ 2) := by ring
    have h4 : 0 ≤ 548800 / n ^ 2 := by positivity
    rw [h3, abs_le]
    push_cast at h1
    constructor <;> linarith
  intro i hi
  obtain ⟨k1, k2, k3, k4, k5⟩ := key i hi
  constructor
  · exact single2 n _ _ (a i) (b i) _ hn k1 k2 k3 k5 (hB i hi) (hA i) (habs i hi)
  · refine single2 n _ _ (b i) (a i) _ hn k2 k1 k4 (by rw [mul_comm]; exact k5) (hB i hi)
      (by rw [mul_comm]; exact hA i) (by rw [mul_comm (b i)]; exact habs i hi)

/-- the arithmetic of the `(p,q)`-family -/
theorem s19_end (w1 h4 w2 h2 w5 h5 w6 h6 : ℤ) (hpos : 0 < h5) (r1 : 25 * w5 = 63 * h5)
    (r2 : 5 * w1 = 7 * h4) (r3 : 10 * h2 = 15 * h4 - 3 * h5) (r4 : 5 * w2 = 21 * h5 - 5 * w1)
    (r5 : w6 = w1 - w5) (r6 : 2 * h6 = 5 * h4 - 7 * h5) : 280 ≤ |w6 * h6 - w2 * h2| := by
  obtain ⟨q, rfl⟩ : ∃ q, h5 = 25 * q := ⟨h5 / 25, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, h4 = 5 * k := ⟨h4 / 5, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = q + 2 * m := ⟨(k - q) / 2, by omega⟩
  have e1 : w1 = 7 * (q + 2 * m) := by omega
  have e5 : w5 = 63 * q := by omega
  have e2 : w2 = 105 * q - 7 * (q + 2 * m) := by omega
  have e3 : h2 = 15 * m := by omega
  have e6 : h6 = 25 * m - 75 * q := by omega
  subst r5 e1 e5 e2 e3 e6
  -- p = k - 8 q = 2 m - 7 q
  have h : (7 * (q + 2 * m) - 63 * q) * (25 * m - 75 * q) - (105 * q - 7 * (q + 2 * m)) * (15 * m) =
      140 * ((2 * m - 7 * q) ^ 2 - 19 * q ^ 2) := by ring
  rw [h, abs_mul]
  have hE : 2 ≤ |(2 * m - 7 * q) ^ 2 - 19 * q ^ 2| := by
    have hne : (2 * m - 7 * q) ^ 2 - 19 * q ^ 2 ≠ 0 := by
      intro h0
      have hirr : Irrational (√(19 : ℕ)) := Nat.Prime.irrational_sqrt (by norm_num)
      apply hirr
      refine ⟨|((2 * m - 7 * q : ℤ) : ℚ)| / (q : ℚ), ?_⟩
      have hq : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      have h1 : (((2 * m - 7 * q : ℤ) : ℝ)) ^ 2 = 19 * (q : ℝ) ^ 2 := by
        exact_mod_cast (by linarith : (2 * m - 7 * q) ^ 2 = 19 * q ^ 2)
      symm
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by push_cast; positivity)]
      push_cast at h1 ⊢
      rw [div_mul_div_comm, abs_mul_abs_self, eq_comm, div_eq_iff (by positivity)]
      linarith
    have heven : (2 : ℤ) ∣ (2 * m - 7 * q) ^ 2 - 19 * q ^ 2 :=
      ⟨2 * m ^ 2 - 14 * m * q + 15 * q ^ 2, by ring⟩
    have := Int.le_of_dvd (abs_pos.2 hne) ((dvd_abs _ _).2 heven)
    exact this
  norm_num
  linarith

/-- integers close to a vanishing linear combination vanish -/
theorem int_zero (z : ℤ) (h : |(z : ℝ)| < 1) : z = 0 := by
  have : |z| < 1 := by exact_mod_cast h
  exact Int.abs_lt_one_iff.1 this
