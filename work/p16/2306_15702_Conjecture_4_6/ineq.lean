import Mathlib
namespace Swarm

lemma quadB (z s l e h : ℝ) (hz : 0 ≤ z) (hs : 0 ≤ s) (hl : 0 ≤ l) (he : 0 ≤ e) (hh : 0 ≤ h)
    (heh : e + h ≤ s) :
    4 * (l * (z - s - l) + e * (z - s) + h * (z - h)) ≤ (z + s) ^ 2 := by
  rcases le_total s z with h1 | h1
  · have h2 : e * (z - s) ≤ (s - h) * (z - s) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith [sq_nonneg (z - s - 2 * l), sq_nonneg (s - 2 * h), sq_nonneg s]
  · have h2 : e * (z - s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he (by linarith)
    have h3 : l * (z - s - l) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl (by linarith)
    nlinarith [sq_nonneg (z - 2 * h), mul_nonneg hz hs, sq_nonneg s]

/-- numerical core of the bound for far pairs -/
lemma quadA (a b c h f : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (hcb : c ≤ b)
    (hh : 0 ≤ h) (hhf : h ≤ f) (hfa : f ≤ a) :
    4 * (4 * b * c * (h * (a - h)) + f * (a * b * (2 * c - b))) ≤ 9 * a ^ 2 * c ^ 2 := by
  have ha : 0 ≤ a := by linarith
  rcases le_total (2 * c) b with h1 | h1
  · have h2 : f * (a * b * (2 * c - b)) ≤ h * (a * b * (2 * c - b)) :=
      mul_le_mul_of_nonpos_right hhf
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hb) (by linarith))
    suffices H : 4 * (4 * b * c * (h * (a - h)) + h * (a * b * (2 * c - b))) ≤ 9 * a ^ 2 * c ^ 2 by
      linarith
    rcases le_total (6 * c) b with h3 | h3
    · have : 4 * (4 * b * c * (h * (a - h)) + h * (a * b * (2 * c - b)))
          = 4 * (h * a * b * (6 * c - b)) - 16 * b * c * h ^ 2 := by ring
      have h4 : h * a * b * (6 * c - b) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      have : 0 ≤ 16 * b * c * h ^ 2 := by positivity
      nlinarith [sq_nonneg (a * c)]
    · have hc' : 0 ≤ c := hc
      rcases eq_or_lt_of_le hc with h0 | h0
      · have : b = 0 := by linarith
        subst this; subst h0; simp
      -- (6c-b)^2 b ≤ 36 c^3
      have key : (6 * c - b) ^ 2 * b ≤ 36 * c ^ 3 := by
        nlinarith [mul_nonneg (sq_nonneg (2 * c - b)) (by linarith : (0:ℝ) ≤ 8 * c - b),
          pow_pos h0 3]
      have h5 : 0 ≤ (8 * c * h - a * (6 * c - b)) ^ 2 * b := by positivity
      have h6 : a ^ 2 * ((6 * c - b) ^ 2 * b) ≤ a ^ 2 * (36 * c ^ 3) :=
        mul_le_mul_of_nonneg_left key (sq_nonneg a)
      have h7 : 0 ≤ 4 * c * (9 * a ^ 2 * c ^ 2
          - 4 * (4 * b * c * (h * (a - h)) + h * (a * b * (2 * c - b)))) := by nlinarith
      have := nonneg_of_mul_nonneg_right h7 (by linarith)
      linarith
  · have h2 : f * (a * b * (2 * c - b)) ≤ a * (a * b * (2 * c - b)) :=
      mul_le_mul_of_nonneg_right hfa (mul_nonneg (mul_nonneg ha hb) (by linarith))
    have h3 : 4 * b * c * (h * (a - h)) ≤ b * c * a ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg hb hc) (sq_nonneg (a - 2 * h))]
    nlinarith [sq_nonneg (a * (3 * c - 2 * b))]

lemma finalI (q s m : ℝ) (hq : 0 ≤ q) (hs : 4 * q ≤ s) :
    0 ≤ s ^ 2 / 8 - 2 * q ^ 2 * (1 - m) ^ 2 - s * q * m
      + q * m ^ 2 * (s - 9 / 16 * (s - 2 * q) - q / 2) := by
  obtain ⟨d, rfl⟩ : ∃ d, s = 4 * q + d := ⟨s - 4 * q, by ring⟩
  have hd : 0 ≤ d := by linarith
  -- quadratic in d
  nlinarith [mul_nonneg hq hd, sq_nonneg (q * m), sq_nonneg (d - 2 * q * m), sq_nonneg d,
    mul_nonneg (mul_nonneg hq hd) (sq_nonneg (m - 1)), mul_nonneg (mul_nonneg hq hd) (sq_nonneg m),
    sq_nonneg (d - q * m), mul_nonneg (mul_nonneg hq hd) (sq_nonneg (7 * m - 8))]

lemma finalII (a b m : ℝ) (hb : 0 ≤ b) (hab : 2 * b ≤ a) (hm : 0 ≤ m) (hm1 : m ≤ 1) :
    0 ≤ (a + b) ^ 4 / 8 - 2 * (a * b) ^ 2 * (1 - m) ^ 2 - (a + b) ^ 2 * (a * b) * m
      + a * b * m * ((a + b) * b - 9 / 16 * a ^ 2 - a * b / 4)
      + a * b * m ^ 2 * ((a + b) * a - 9 / 16 * b ^ 2 - a * b / 4) := by
  obtain ⟨d, rfl⟩ : ∃ d, a = 2 * b + d := ⟨a - 2 * b, by ring⟩
  have hd : 0 ≤ d := by linarith
  have h1 := sub_nonneg.2 hm1
  have e : (2 * b + d + b) ^ 4 / 8 - 2 * ((2 * b + d) * b) ^ 2 * (1 - m) ^ 2 - (2 * b + d + b) ^ 2 * ((2 * b + d) * b) * m
      + (2 * b + d) * b * m * ((2 * b + d + b) * b - 9 / 16 * (2 * b + d) ^ 2 - (2 * b + d) * b / 4)
      + (2 * b + d) * b * m ^ 2 * ((2 * b + d + b) * (2 * b + d) - 9 / 16 * b ^ 2 - (2 * b + d) * b / 4)
      = b ^ 4 * (17 / 8 - 3 / 2 * m + 15 / 8 * m ^ 2)
        + b ^ 3 * d * (11 / 2 - 31 / 4 * m + 103 / 16 * m ^ 2)
        + b ^ 2 * d ^ 2 * (19 / 4 - 53 / 8 * m + 19 / 4 * m ^ 2)
        + b * d ^ 3 * (3 / 2 - 25 / 16 * m + m ^ 2) + d ^ 4 / 8 := by ring
  rw [e]
  have p1 : 0 ≤ 17 / 8 - 3 / 2 * m + 15 / 8 * m ^ 2 := by nlinarith [sq_nonneg (m - 2/5)]
  have p2 : 0 ≤ 11 / 2 - 31 / 4 * m + 103 / 16 * m ^ 2 := by nlinarith [sq_nonneg (m - 3/5)]
  have p3 : 0 ≤ 19 / 4 - 53 / 8 * m + 19 / 4 * m ^ 2 := by nlinarith [sq_nonneg (m - 7/10)]
  have p4 : 0 ≤ 3 / 2 - 25 / 16 * m + m ^ 2 := by nlinarith [sq_nonneg (m - 25/32)]
  positivity

/-- the final inequality for `b ≤ a` in normalised variables -/
lemma finalWlog (a b m gA gB : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) (hm : 0 ≤ m) (hm1 : m ≤ 1)
    (hA : m ^ 2 ≤ gA) (hA' : gA ≤ m) (hB : m ^ 2 ≤ gB) :
    0 ≤ (a + b) ^ 4 / 8 - 2 * (a * b) ^ 2 * (1 - m) ^ 2 - (a + b) ^ 2 * (a * b) * m
      + a * b * gA * ((a + b) * b - 9 / 16 * a ^ 2 - a * b / 4)
      + a * b * gB * ((a + b) * a - 9 / 16 * b ^ 2 - a * b / 4) := by
  have ha : 0 ≤ a := hb.trans hab
  have hq : 0 ≤ a * b := mul_nonneg ha hb
  have cB : 0 ≤ (a + b) * a - 9 / 16 * b ^ 2 - a * b / 4 := by
    nlinarith [mul_nonneg ha (sub_nonneg.2 hab), mul_nonneg hb (sub_nonneg.2 hab)]
  have hB2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hq) cB
  rcases le_total 0 ((a + b) * b - 9 / 16 * a ^ 2 - a * b / 4) with h | h
  · have hA2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hq) h
    have := finalI (a * b) ((a + b) ^ 2) m hq (by nlinarith [sq_nonneg (a - b)])
    nlinarith
  · have hA2 := mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hA' hq) h
    have h2 : 2 * b ≤ a := by
      by_contra hc
      push Not at hc
      nlinarith [mul_nonneg ha (sub_nonneg.2 hab), mul_nonneg hb (sub_nonneg.2 hab),
        mul_nonneg ha (sub_nonneg.2 hc.le)]
    have := finalII a b m hb h2 hm hm1
    nlinarith

set_option maxHeartbeats 2000000 in
/-- the final inequality in the original variables. -/
lemma final (a b E DA DB PA PB : ℝ) (ha : 0 < a) (hb : 0 < b) (hE : 0 ≤ E) (hE' : E ≤ a * b)
    (hA : E ^ 2 ≤ a * DA) (hB : E ^ 2 ≤ b * DB)
    (hA' : a * b ^ 2 - 2 * b * E + DA ≤ b * (a * b - E))
    (hB' : b * a ^ 2 - 2 * a * E + DB ≤ a * (a * b - E))
    (hPA : 16 * b * PA ≤ (9 * a ^ 2 + 4 * a * b) * (a * b ^ 2 - 2 * b * E + DA))
    (hPB : 16 * a * PB ≤ (9 * b ^ 2 + 4 * a * b) * (b * a ^ 2 - 2 * a * E + DB)) :
    2 * E ^ 2 + (a + b) ^ 2 * E - (a + b) * (DA + DB) + PA + PB ≤ (a + b) ^ 4 / 8 := by
  have hab : 0 < a * b := mul_pos ha hb
  obtain ⟨m, hm⟩ : ∃ m, E = a * b * (1 - m) := ⟨1 - E / (a * b), by field_simp; ring⟩
  obtain ⟨gA, hgA⟩ : ∃ g, a * b ^ 2 - 2 * b * E + DA = a * b ^ 2 * g :=
    ⟨(a * b ^ 2 - 2 * b * E + DA) / (a * b ^ 2), by field_simp⟩
  obtain ⟨gB, hgB⟩ : ∃ g, b * a ^ 2 - 2 * a * E + DB = b * a ^ 2 * g :=
    ⟨(b * a ^ 2 - 2 * a * E + DB) / (b * a ^ 2), by field_simp⟩
  have hDA : DA = a * b ^ 2 * (gA + 1 - 2 * m) := by rw [hm] at hgA; linarith
  have hDB : DB = b * a ^ 2 * (gB + 1 - 2 * m) := by rw [hm] at hgB; linarith
  have m0 : 0 ≤ m := by
    by_contra h; push Not at h
    nlinarith [mul_pos_of_neg_of_neg h (neg_neg_of_pos hab)]
  have m1 : m ≤ 1 := by
    by_contra h; push Not at h
    nlinarith [mul_pos hab (sub_pos.2 h)]
  have p : 0 < a ^ 2 * b ^ 2 := by positivity
  have p1 : 0 < a * b ^ 2 := by positivity
  have p2 : 0 < b * a ^ 2 := by positivity
  have A1 : m ^ 2 ≤ gA := by
    rw [hDA, hm] at hA
    have : a ^ 2 * b ^ 2 * m ^ 2 ≤ a ^ 2 * b ^ 2 * gA := by nlinarith
    exact le_of_mul_le_mul_left this p
  have B1 : m ^ 2 ≤ gB := by
    rw [hDB, hm] at hB
    have : a ^ 2 * b ^ 2 * m ^ 2 ≤ a ^ 2 * b ^ 2 * gB := by nlinarith
    exact le_of_mul_le_mul_left this p
  have A2 : gA ≤ m := by
    rw [hgA, hm] at hA'
    exact le_of_mul_le_mul_left (by nlinarith : a * b ^ 2 * gA ≤ a * b ^ 2 * m) p1
  have B2 : gB ≤ m := by
    rw [hgB, hm] at hB'
    exact le_of_mul_le_mul_left (by nlinarith : b * a ^ 2 * gB ≤ b * a ^ 2 * m) p2
  rw [hgA] at hPA
  rw [hgB] at hPB
  have PA1 : PA ≤ a * b * gA * (9 / 16 * a ^ 2 + a * b / 4) :=
    le_of_mul_le_mul_left (by nlinarith : 16 * b * PA ≤ 16 * b * (a * b * gA * (9 / 16 * a ^ 2 + a * b / 4)))
      (by positivity)
  have PB1 : PB ≤ a * b * gB * (9 / 16 * b ^ 2 + a * b / 4) :=
    le_of_mul_le_mul_left (by nlinarith : 16 * a * PB ≤ 16 * a * (a * b * gB * (9 / 16 * b ^ 2 + a * b / 4)))
      (by positivity)
  have key : 0 ≤ (a + b) ^ 4 / 8 - 2 * (a * b) ^ 2 * (1 - m) ^ 2 - (a + b) ^ 2 * (a * b) * m
      + a * b * gA * ((a + b) * b - 9 / 16 * a ^ 2 - a * b / 4)
      + a * b * gB * ((a + b) * a - 9 / 16 * b ^ 2 - a * b / 4) := by
    rcases le_total b a with h | h
    · exact finalWlog a b m gA gB hb.le h m0 m1 A1 A2 B1
    · have := finalWlog b a m gB gA ha.le h m0 m1 B1 B2 A1
      nlinarith
  have e : 2 * E ^ 2 + (a + b) ^ 2 * E - (a + b) * (DA + DB)
      = 2 * (a * b) ^ 2 * (1 - m) ^ 2 + (a + b) ^ 2 * (a * b) * m
        - (a + b) * (a * b) * (b * gA + a * gB) := by
    rw [hDA, hDB, hm]; ring
  rw [e]
  nlinarith

end Swarm
