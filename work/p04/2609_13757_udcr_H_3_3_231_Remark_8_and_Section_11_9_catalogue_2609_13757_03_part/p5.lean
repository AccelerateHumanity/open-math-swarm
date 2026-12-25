
lemma D_gen (b c : Fin 3) (h : b ≠ c) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ k,
    ∀ m A, (star (W m) * (ph A * (W b - W c))).re = √3 * (σ * s3 (k - m) A) := by
  -- the pairs `(b, c)` are listed one by one
  fin_cases b <;> fin_cases c <;> first | exact absurd rfl h | skip
  · refine ⟨-1, Or.inr rfl, 2, fun m A => ?_⟩
    fin_cases m <;> simp [W, om, ph, s3, cs, sn] <;> ring_nf <;> simp <;> ring
  · refine ⟨1, Or.inl rfl, 1, fun m A => ?_⟩
    fin_cases m <;> simp [W, om, ph, s3, cs, sn] <;> ring_nf <;> simp <;> ring
  · refine ⟨1, Or.inl rfl, 2, fun m A => ?_⟩
    fin_cases m <;> simp [W, om, ph, s3, cs, sn] <;> ring_nf <;> simp <;> ring
  · refine ⟨-1, Or.inr rfl, 0, fun m A => ?_⟩
    fin_cases m <;> simp [W, om, ph, s3, cs, sn] <;> ring_nf <;> simp <;> ring
  · refine ⟨-1, Or.inr rfl, 1, fun m A => ?_⟩
    fin_cases m <;> simp [W, om, ph, s3, cs, sn] <;> ring_nf <;> simp <;> ring
  · refine ⟨1, Or.inl rfl, 0, fun m A => ?_⟩
    fin_cases m <;> simp [W, om, ph, s3, cs, sn] <;> ring_nf <;> simp <;> ring

lemma mem_seg_of {a b x : ℂ} (l : ℝ) (h0 : 0 ≤ l) (h1 : l ≤ 1) (h : x = (1 - l : ℝ) * a + (l : ℝ) * b) :
    x ∈ segment ℝ a b :=
  ⟨1 - l, l, by linarith, h0, by ring, by rw [h]; simp⟩

/-- A translate of a vertex of the triangle `W` that lies on a side: consequences. -/
lemma seg_fwd (a b c : Fin 3) (hab : a ≠ b) (τ : ℂ) (h : W c + τ ∈ segment ℝ (W a) (W b)) :
    (∀ m, |(star (W m) * τ).re| ≤ 3/2) ∧
      ∃ m, (star (W m) * τ).re = 0 ∨ (star (W m) * τ).re = -(3/2) := by
  obtain ⟨s, t, hs, ht, hst, e⟩ := h
  have eτ : τ = s • W a + t • W b - W c := by rw [e]; ring
  have es : s = 1 - t := by linarith
  have G : ∀ m x : Fin 3, (star (W m) * W x).re = if m = x then 1 else -1/2 := by
    intro m x
    fin_cases m <;> fin_cases x <;> simp [W, om] <;> nlinarith [sq3]
  have F : ∀ m, (star (W m) * τ).re = (1 - t) * (if m = a then 1 else -1/2)
      + t * (if m = b then 1 else -1/2) - (if m = c then 1 else -1/2) := by
    intro m
    rw [← G, ← G, ← G, eτ, es]
    simp only [Complex.real_smul, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have ht1 : t ≤ 1 := by linarith
  refine ⟨fun m => ?_, ?_⟩
  · rw [F, abs_le]
    split_ifs <;> constructor <;> linarith
  · obtain ⟨m, hma, hmb⟩ : ∃ m, m ≠ a ∧ m ≠ b :=
      (by decide : ∀ a b : Fin 3, ∃ m, m ≠ a ∧ m ≠ b) a b
    refine ⟨m, ?_⟩
    rw [F]
    simp only [hma, hmb, ite_false]
    split_ifs
    · right; ring
    · left; ring

/-- Conversely, small translations with such a coordinate give an incidence. -/
lemma seg_bwd (τ : ℂ) (hn : τ.re ^ 2 + τ.im ^ 2 < 3) (m : Fin 3)
    (h : (star (W m) * τ).re = 0 ∨ (star (W m) * τ).re = -(3/2)) :
    ∃ a b c, a ≠ b ∧ W c + τ ∈ segment ℝ (W a) (W b) := by
  set u : ℂ := star (W m) * τ with hu
  have nW : W m * star (W m) = 1 := by
    fin_cases m <;> simp [W, om, Complex.ext_iff] <;> constructor <;> nlinarith [sq3]
  have eτ : τ = W m * u := by rw [hu, ← mul_assoc, nW, one_mul]
  have nu : u.re ^ 2 + u.im ^ 2 < 3 := by
    have : u.re ^ 2 + u.im ^ 2 = τ.re ^ 2 + τ.im ^ 2 := by
      have h1 := congrArg Complex.normSq eτ
      have h2 : Complex.normSq (W m) = 1 := by
        have := Complex.mul_conj (W m)
        have h3 : (Complex.normSq (W m) : ℂ) = 1 := by rw [← this]; exact nW
        exact_mod_cast h3
      rw [Complex.normSq_mul, h2, one_mul, Complex.normSq_apply, Complex.normSq_apply] at h1
      nlinarith
    rw [this]; exact hn
  have h3 : 0 < √3 := by positivity
  have red : ∀ a b c, a ≠ b → W c + u ∈ segment ℝ (W a) (W b) →
      ∃ a b c, a ≠ b ∧ W c + τ ∈ segment ℝ (W a) (W b) := by
    intro a b c hab hs
    refine ⟨m + a, m + b, m + c, fun h => hab (add_left_cancel h), ?_⟩
    obtain ⟨s, t, hs, ht, hst, e⟩ := hs
    refine ⟨s, t, hs, ht, hst, ?_⟩
    rw [eτ, W_add, W_add, W_add, ← mul_add, ← e]
    simp only [Complex.real_smul]; ring
  have bd : -√3 < u.im ∧ u.im < √3 := by
    constructor <;> nlinarith [sq3, sq_nonneg u.re, sq_nonneg u.im]
  rcases h with h | h
  · rcases le_total u.im 0 with h0 | h0
    · refine red 1 2 1 (by decide) (mem_seg_of (-u.im / √3) (div_nonneg (by linarith) h3.le)
        ((div_le_one h3).2 (by linarith)) ?_)
      apply Complex.ext
      · simp [W, om, h]; ring
      · simp [W, om]; field_simp; ring
    · refine red 2 1 2 (by decide) (mem_seg_of (u.im / √3) (div_nonneg h0 h3.le)
        ((div_le_one h3).2 (by linarith)) ?_)
      apply Complex.ext
      · simp [W, om, h]; ring
      · simp [W, om]; field_simp; ring
  · have bd2 : -(√3/2) ≤ u.im ∧ u.im ≤ √3/2 := by
      rw [h] at nu
      constructor <;> nlinarith [sq3, sq_nonneg u.im]
    refine red 1 2 0 (by decide) (mem_seg_of ((√3/2 - u.im) / √3) (div_nonneg (by linarith) h3.le)
        ((div_le_one h3).2 (by linarith)) ?_)
    apply Complex.ext
    · simp [W, om, h]; ring
    · simp [W, om]; field_simp; ring

/-- Good pair of neighbouring gaps. -/
def PG (y z : ℝ) : Prop :=
  0 < y ∧ 0 < z ∧ y + z < Real.pi / 3 ∧ y ≠ z ∧ Real.sin y + Real.sin z ≠ √3 / 2

structure Facts (Y0 Y1 Z0 Z1 S : ℝ) : Prop where
  y0 : 0 < Y0
  y1 : 0 < Y1
  z0 : 0 < Z0
  z1 : 0 < Z1
  y0' : Y0 < S
  y1' : Y1 < S
  z0' : Z0 < S
  z1' : Z1 < S
  yz : Y0 < Z1
  zy : Z0 < Y1
  y2 : S < Y0 + Y1
  z2 : S < Z0 + Z1
  y2' : Y0 + Y1 ≤ 1
  z2' : Z0 + Z1 ≤ 1
  s1 : 1/2 < S
  ord : (Y0 < Z0 ∧ Z1 < Y1 ∧ Y0 + Y1 < Z0 + Z1) ∨ (Z0 < Y0 ∧ Y1 < Z1 ∧ Z0 + Z1 < Y0 + Y1)
  sm : Y0 + Z0 < S ∨ S < Y0 + Z0

lemma sin_sum (y : ℝ) : Real.sin y + Real.sin (Real.pi/3 - y) = Real.cos (Real.pi/6 - y) := by
  rw [Real.sin_sub, Real.cos_sub]; simp; ring

lemma sin_mono {a b : ℝ} (ha : 0 ≤ a) (h : a < b) (hb : b ≤ Real.pi/3) :
    Real.sin a < Real.sin b :=
  Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) h

lemma s1half : 1/2 < √3/2 := by nlinarith [sq3, Real.sqrt_nonneg 3]

lemma facts_ord {y z : ℝ} (hy : 0 < y) (hyz : y + z < Real.pi/3) (h : y < z) :
    Real.sin y < Real.sin z ∧ Real.sin (Real.pi/3 - z) < Real.sin (Real.pi/3 - y) ∧
    Real.sin y + Real.sin (Real.pi/3 - y) < Real.sin z + Real.sin (Real.pi/3 - z) := by
  refine ⟨sin_mono hy.le h (by linarith), sin_mono (by linarith) (by linarith) (by linarith), ?_⟩
  rw [sin_sum, sin_sum, ← Real.cos_abs (Real.pi/6 - z)]
  apply Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
  rw [abs_lt]; constructor <;> linarith

lemma facts_two {y : ℝ} (hy : 0 < y) (h : y < Real.pi/3) :
    √3/2 < Real.sin y + Real.sin (Real.pi/3 - y) := by
  rw [sin_sum, ← Real.cos_pi_div_six, ← Real.cos_abs (Real.pi/6 - y)]
  apply Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
  rw [abs_lt]; constructor <;> linarith

lemma facts {y z : ℝ} (h : PG y z) :
    Facts (Real.sin y) (Real.sin (Real.pi/3 - y)) (Real.sin z) (Real.sin (Real.pi/3 - z)) (√3/2) := by
  obtain ⟨hy, hz, hyz, hne, hs⟩ := h
  have hp := Real.pi_pos
  have pos : ∀ {a}, 0 < a → a < Real.pi/3 → 0 < Real.sin a := fun h1 h2 =>
    Real.sin_pos_of_pos_of_lt_pi h1 (by linarith)
  have lt : ∀ {a}, 0 < a → a < Real.pi/3 → Real.sin a < √3/2 := fun h1 h2 => by
    rw [← Real.sin_pi_div_three]; exact sin_mono h1.le h2 le_rfl
  refine ⟨pos hy (by linarith), pos (by linarith) (by linarith), pos hz (by linarith),
    pos (by linarith) (by linarith), lt hy (by linarith), lt (by linarith) (by linarith),
    lt hz (by linarith), lt (by linarith) (by linarith), sin_mono hy.le (by linarith) (by linarith),
    sin_mono hz.le (by linarith) (by linarith), facts_two hy (by linarith),
    facts_two hz (by linarith), ?_, ?_, s1half, ?_, lt_or_gt_of_ne hs⟩
  · rw [sin_sum]; exact Real.cos_le_one _
  · rw [sin_sum]; exact Real.cos_le_one _
  · rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl (facts_ord hy hyz h)
    · exact Or.inr (facts_ord hz (by linarith) h)

set_option maxHeartbeats 4000000 in
lemma core {Y0 Y1 Z0 Z1 S : ℝ} (f : Facts Y0 Y1 Z0 Z1 S) (σ σ' : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hσ' : σ' = 1 ∨ σ' = -1) (k k' : Fin 3)
    (h : ∀ m, |σ * (![Y0, Y1, -(Y0 + Y1)] : Fin 3 → ℝ) (k - m)
      + σ' * (![-Z0, Z0 + Z1, -Z1] : Fin 3 → ℝ) (k' - m)| ≤ S)
    (h' : ∃ m, σ * (![Y0, Y1, -(Y0 + Y1)] : Fin 3 → ℝ) (k - m)
      + σ' * (![-Z0, Z0 + Z1, -Z1] : Fin 3 → ℝ) (k' - m) = 0 ∨
      σ * (![Y0, Y1, -(Y0 + Y1)] : Fin 3 → ℝ) (k - m)
      + σ' * (![-Z0, Z0 + Z1, -Z1] : Fin 3 → ℝ) (k' - m) = -S) : False := by
  obtain ⟨y0, y1, z0, z1, y0', y1', z0', z1', yz, zy, y2, z2, y2', z2', s1, ord, sm⟩ := f
  have h0 := abs_le.1 (h 0)
  have h1 := abs_le.1 (h 1)
  have h2 := abs_le.1 (h 2)
  clear h
  obtain ⟨m, h'⟩ := h'
  rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> fin_cases k <;> fin_cases k' <;>
    simp at h0 h1 h2 <;> obtain ⟨a0, b0⟩ := h0 <;> obtain ⟨a1, b1⟩ := h1 <;>
    obtain ⟨a2, b2⟩ := h2 <;> first
    | (exfalso; linarith)
    | (fin_cases m <;> simp at h' <;> rcases h' with h' | h' <;>
        first
        | (exfalso; linarith)
        | (rcases ord with ⟨o1, o2, o3⟩ | ⟨o1, o2, o3⟩ <;> rcases sm with sm | sm <;>
            exfalso <;> linarith))
