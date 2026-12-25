
/-! ## The standard parameter region -/

noncomputable def std (x y : ℝ) : Fin 3 → ℝ := ![0, x, x + y]

lemma Nb0 (x y : ℝ) : Nb (std x y) 0 x (Real.pi/3 - x - y) := by
  refine ⟨⟨1, Or.inl rfl, 0, fun m => ?_⟩, ⟨-1, Or.inr rfl, 2, fun m => ?_⟩⟩
  · rw [← s3_y]; congr 1; simp [std]
  · rw [← s3_a]; congr 1; simp [std]; ring

lemma Nb1 (x y : ℝ) : Nb (std x y) 1 y x := by
  refine ⟨⟨1, Or.inl rfl, 0, fun m => ?_⟩, ⟨1, Or.inl rfl, 0, fun m => ?_⟩⟩
  · rw [← s3_y]; congr 1; simp [std]
  · rw [← s3_neg]; congr 1; simp [std]

lemma Nb2 (x y : ℝ) : Nb (std x y) 2 (Real.pi/3 - x - y) y := by
  refine ⟨⟨-1, Or.inr rfl, 1, fun m => ?_⟩, ⟨1, Or.inl rfl, 0, fun m => ?_⟩⟩
  · rw [← s3_b]; congr 1; simp [std]; ring
  · rw [← s3_neg]; congr 1; simp [std]

/-- The open region of parameters: `x` is the smallest gap, no two gaps are equal, and
`sin y + sin z ≠ sin (π/3)`. -/
def Gd (x y : ℝ) : Prop :=
  0 < x ∧ x < y ∧ x < Real.pi/3 - x - y ∧ y ≠ Real.pi/3 - x - y ∧
    Real.sin y + Real.sin (Real.pi/3 - x - y) ≠ √3/2

lemma small_sum {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ Real.pi/3 - a - b) :
    Real.sin a + Real.sin b < √3/2 := by
  have hp := Real.pi_pos
  have h1 : Real.sin b ≤ Real.sin (Real.pi/3 - 2 * a) := by
    rcases eq_or_lt_of_le (show b ≤ Real.pi/3 - 2 * a by linarith) with e | e
    · rw [e]
    · exact (sin_mono hb.le e (by linarith)).le
  have h2 : Real.sin (Real.pi/3) - Real.sin (Real.pi/3 - 2 * a)
      = 2 * Real.sin a * Real.cos (Real.pi/3 - a) := by
    rw [Real.sin_sub_sin, show (Real.pi/3 - (Real.pi/3 - 2 * a)) / 2 = a by ring,
      show (Real.pi/3 + (Real.pi/3 - 2 * a)) / 2 = Real.pi/3 - a by ring]
  have h3 : 1/2 < Real.cos (Real.pi/3 - a) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have h4 : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  rw [Real.sin_pi_div_three] at h2
  nlinarith

lemma adj_cases (a b : Vt) (h : H33.Adj a b) :
    ∃ i, a i ≠ b i ∧ a (i+1) = b (i+1) ∧ a (i+2) = b (i+2) := by
  have h : hammingDist a b = 1 := h
  unfold hammingDist at h
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h
  have m : ∀ j, a j ≠ b j ↔ j = i := fun j => by
    have := Finset.ext_iff.1 hi j
    simpa using this
  refine ⟨i, (m i).2 rfl, ?_, ?_⟩
  · by_contra hc; exact (by decide : ∀ i : Fin 3, i + 1 ≠ i) i ((m _).1 hc)
  · by_contra hc; exact (by decide : ∀ i : Fin 3, i + 2 ≠ i) i ((m _).1 hc)

lemma NI_of_Gd {x y : ℝ} (h : Gd x y) {ε : Fin 3 → ℝ} (hε : Sg ε) : NI (Q (std x y) ε) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  intro a b w hab hwa hwb
  obtain ⟨i, e0, e1, e2⟩ := adj_cases a b hab
  rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl | rfl | rfl
  · exact inc_fwd hε 0 ⟨h0, by linarith, by linarith, h2.ne,
      (small_sum h0 (by linarith) (by linarith)).ne⟩ (Nb0 x y) e0 e1 e2 hwa hwb
  · exact inc_fwd hε 1 ⟨by linarith, h0, by linarith, h1.ne',
      (by rw [add_comm]; exact (small_sum h0 (by linarith) h2.le).ne)⟩ (Nb1 x y) e0 e1 e2 hwa hwb
  · exact inc_fwd hε 2 ⟨by linarith, by linarith, by linarith, h3.symm,
      (by rw [add_comm]; exact h4)⟩ (Nb2 x y) e0 e1 e2 hwa hwb

/-- Equal or complementary neighbouring gaps force an incidence. -/
lemma NI_gaps {θ ε : Fin 3 → ℝ} (hε : Sg ε) (i : Fin 3) {y z : ℝ} (hN : Nb θ i y z)
    (hI : NI (Q θ ε)) (hy : 0 ≤ y) (hz : 0 ≤ z) (hyz : y + z ≤ Real.pi/3) :
    (0 < y → y ≠ z) ∧ y + z ≠ Real.pi/3 := by
  have hp := Real.pi_pos
  have bd : ∀ a, 0 ≤ a → a ≤ Real.pi/3 → 0 ≤ Real.sin a ∧ Real.sin a ≤ √3/2 := by
    intro a h1 h2
    refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi h1 (by linarith), ?_⟩
    rw [← Real.sin_pi_div_three]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h2
  have key := inc_bwd hε i hN hI 1 1 (Or.inl rfl) (Or.inl rfl) 0 2
    (fun m => 1 * fA y (0 - m) + 1 * fB z (2 - m)) (fun m => rfl)
  have e0 : fA y (0 - 0) = Real.sin y := rfl
  have e1 : fA y (0 - 1) = -(Real.sin y + Real.sin (Real.pi/3 - y)) := rfl
  have e2 : fA y (0 - 2) = Real.sin (Real.pi/3 - y) := rfl
  have g0 : fB z (2 - 0) = -Real.sin (Real.pi/3 - z) := rfl
  have g1 : fB z (2 - 1) = Real.sin z + Real.sin (Real.pi/3 - z) := rfl
  have g2 : fB z (2 - 2) = -Real.sin z := rfl
  simp only [e0, e1, e2, g0, g1, g2] at key
  constructor
  · rintro hy0 rfl
    have b2 := bd (Real.pi/3 - y) (by linarith) (by linarith)
    have hne : Real.sin y ≤ 1/2 := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have h0 : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy0 (by linarith)
    have hd : (Real.sin y - Real.sin (Real.pi/3 - y)) ^ 2 < 3/4 := by
      nlinarith [sq3, s1half, b2.1, b2.2]
    have k := (key (by linarith) 1).1
    rw [e1, g1] at k
    exact k (by ring)
  · intro h
    have h1 : Real.pi/3 - y = z := by linarith
    have h2 : Real.pi/3 - z = y := by linarith
    have k := (key (by rw [h1, h2]; ring_nf; norm_num) 0).1
    rw [e0, g0, h2] at k
    exact k (by ring)

lemma Gd_of_NI {x y : ℝ} {ε : Fin 3 → ℝ} (hε : Sg ε) (h0 : 0 ≤ x) (h1 : x ≤ y)
    (h2 : 2 * x + y ≤ Real.pi/3) (hI : NI (Q (std x y) ε)) : Gd x y := by
  have hp := Real.pi_pos
  have a2 := NI_gaps hε 2 (Nb2 x y) hI (by linarith) (by linarith) (by linarith)
  have hx : 0 < x := lt_of_le_of_ne h0 fun h => a2.2 (by rw [← h]; ring)
  have a1 := (NI_gaps hε 1 (Nb1 x y) hI (by linarith) h0 (by linarith)).1 (by linarith)
  have a0 := (NI_gaps hε 0 (Nb0 x y) hI h0 (by linarith) (by linarith)).1 hx
  refine ⟨hx, lt_of_le_of_ne h1 a1.symm, lt_of_le_of_ne (by linarith) a0,
    (a2.1 (by linarith)).symm, ?_⟩
  intro hs
  set z := Real.pi/3 - x - y with hz
  have key := inc_bwd hε 2 (Nb2 x y) hI (-1) 1 (Or.inr rfl) (Or.inl rfl) 0 0
    (fun m => -1 * fA z (0 - m) + 1 * fB y (0 - m)) (fun m => rfl)
  have e0 : fA z (0 - 0) = Real.sin z := rfl
  have e1 : fA z (0 - 1) = -(Real.sin z + Real.sin (Real.pi/3 - z)) := rfl
  have e2 : fA z (0 - 2) = Real.sin (Real.pi/3 - z) := rfl
  have g0 : fB y (0 - 0) = -Real.sin y := rfl
  have g1 : fB y (0 - 1) = -Real.sin (Real.pi/3 - y) := rfl
  have g2 : fB y (0 - 2) = Real.sin y + Real.sin (Real.pi/3 - y) := rfl
  simp only [e0, e1, e2, g0, g1, g2] at key
  have p1 : Real.sin y < Real.sin (Real.pi/3 - z) := sin_mono (by linarith) (by linarith) (by linarith)
  have p2 : Real.sin z < Real.sin (Real.pi/3 - y) := sin_mono (by linarith) (by linarith) (by linarith)
  have p3 : Real.sin (Real.pi/3 - z) < √3/2 := by
    rw [← Real.sin_pi_div_three]; exact sin_mono (by linarith) (by linarith) le_rfl
  have p4 : Real.sin (Real.pi/3 - y) < √3/2 := by
    rw [← Real.sin_pi_div_three]; exact sin_mono (by linarith) (by linarith) le_rfl
  have k := (key (by
    generalize Real.sin (Real.pi/3 - z) = Z1 at *
    generalize Real.sin (Real.pi/3 - y) = Y1 at *
    generalize Real.sin z = Z0 at *
    generalize Real.sin y = Y0 at *
    have q1 : 0 < Z0 + Z1 - Y1 := by linarith
    have q2 : 0 < Y0 + Y1 - Z1 := by linarith
    have q3 : (Z0 + Z1 - Y1) + (Y0 + Y1 - Z1) = √3/2 := by linarith
    have q4 := mul_pos q1 q2
    have q5 : (√3/2) ^ 2 = 3/4 := by linarith [sq3, show (√3/2)^2 = √3 * √3 / 4 by ring]
    have q6 : (Z0 + Z1 - Y1) ^ 2 + (Y0 + Y1 - Z1) ^ 2 < 3/4 := by
      rw [← q5, ← q3]; nlinarith
    have q7 : (Y0 + Z0) ^ 2 = 3/4 := by rw [hs, q5]
    nlinarith) 0).2
  rw [e0, g0] at k
  exact k (by linarith)
