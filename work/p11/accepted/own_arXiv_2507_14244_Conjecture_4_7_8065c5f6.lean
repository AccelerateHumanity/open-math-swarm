import Mathlib

namespace Swarm

/-- The function `f_α(n) = ⌊α² n⌋ - ⌊α ⌊α n⌋⌋` of Bényi and Ćurgus, for a real parameter `α`
and a positive integer `n`. -/
noncomputable def f (α : ℝ) (n : ℕ+) : ℤ :=
  ⌊α ^ 2 * (n : ℝ)⌋ - ⌊α * (⌊α * (n : ℝ)⌋ : ℝ)⌋

/-- Conjecture 4.7 of A. Bényi and B. Ćurgus, "Floor, ceiling and the space between"
(arXiv:2507.14244): for all positive irrational `α`, the range of `f_α` (on the positive
integers) is `{1}` if and only if `α` is the golden ratio. -/
def Statement : Prop :=
  ∀ α : ℝ, 0 < α → Irrational α → (Set.range (f α) = {1} ↔ α = Real.goldenRatio)

/-- If `f_α(n) = 1`, `x` is the fractional part of `α n` and `y` that of `α² n`,
then `0 < α x - y ≤ 1`. -/
lemma key {α : ℝ} (h : ∀ n : ℕ+, f α n = 1) (n : ℕ) (hn : 0 < n) (a b : ℤ)
    (hx0 : 0 ≤ α * n - a) (hx1 : α * n - a < 1)
    (hy0 : 0 ≤ α ^ 2 * n - b) (hy1 : α ^ 2 * n - b < 1) :
    0 < α * (α * n - a) - (α ^ 2 * n - b) ∧ α * (α * n - a) - (α ^ 2 * n - b) ≤ 1 := by
  have h1 := h ⟨n, hn⟩
  have ha : ⌊α * (n : ℝ)⌋ = a := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  have hb : ⌊α ^ 2 * (n : ℝ)⌋ = b := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  simp only [f, PNat.mk_coe] at h1
  rw [ha, hb] at h1
  have h2 : ⌊α * (a : ℝ)⌋ = b - 1 := by omega
  rw [Int.floor_eq_iff] at h2
  push_cast at h2
  constructor <;> nlinarith [h2.1, h2.2]

/-- Multiples of an irrational number have arbitrarily small positive fractional part. -/
lemma small {α : ℝ} (hα : Irrational α) (e : ℝ) (he : 0 < e) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : ℤ, 0 < α * m - a ∧ α * m - a < e := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / e)
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := lt_trans (by positivity) hN
    exact_mod_cast this
  obtain ⟨j, k, hk0, _, hjk⟩ := Real.exists_int_int_abs_mul_sub_le α hNpos
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hb1 : (1 : ℝ) / (N + 1) < e := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ he] at hN
    nlinarith
  have hb2 : (1 : ℝ) / (N + 1) < 1 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  have hne : ∀ (p : ℕ) (q : ℤ), 0 < p → α * p - q ≠ 0 := by
    intro p q hp hq
    have h1 : Irrational (α * p) := hα.mul_natCast (by omega)
    exact h1 ⟨q, by push_cast; linarith⟩
  lift k to ℕ using hk0.le
  have hk : 0 < k := by exact_mod_cast hk0
  push_cast at hjk
  have hab := abs_le.1 hjk
  rcases lt_or_gt_of_ne (hne k j hk) with hneg | hpos
  · set η : ℝ := j - α * k with hη
    have hη0 : 0 < η := by linarith
    have hη1 : η < 1 := by linarith [hab.1]
    have hηe : η < e := by linarith [hab.1]
    have hi1 : (⌊1 / η⌋₊ : ℝ) ≤ 1 / η := Nat.floor_le (by positivity)
    have hi2 : 1 / η < (⌊1 / η⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hi0 : 0 < ⌊1 / η⌋₊ := Nat.floor_pos.2 (by rw [le_div_iff₀ hη0]; linarith)
    generalize ⌊1 / η⌋₊ = i at hi1 hi2 hi0
    rw [le_div_iff₀ hη0] at hi1
    rw [div_lt_iff₀ hη0] at hi2
    have hpos : 0 < i * k := Nat.mul_pos hi0 hk
    have hz := hne (i * k) (i * j - 1) hpos
    have heq : α * ((i * k : ℕ) : ℝ) - ((i * j - 1 : ℤ) : ℝ) = 1 - i * η := by
      rw [hη]; push_cast; ring
    refine ⟨i * k, hpos, i * j - 1, ?_, ?_⟩
    · rw [heq] at hz ⊢
      exact lt_of_le_of_ne (by linarith) (Ne.symm hz)
    · rw [heq]; linarith
  · exact ⟨k, hk, j, hpos, by linarith [hab.2]⟩

lemma one_lt {α : ℝ} (h0 : 0 < α) (hα : Irrational α) (h : ∀ n : ℕ+, f α n = 1) : 1 < α := by
  by_contra hc
  have hlt : α < 1 := lt_of_le_of_ne (not_lt.1 hc) hα.ne_one
  have := key h 1 one_pos 0 0 (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; nlinarith) (by push_cast; nlinarith)
  push_cast at this
  nlinarith [this.1]

lemma lt_two {α : ℝ} (h1 : 1 < α) (hα : Irrational α) (h : ∀ n : ℕ+, f α n = 1) : α < 2 := by
  by_contra hc
  have hgt : 2 < α := lt_of_le_of_ne (not_lt.1 hc) (Ne.symm (by simpa using hα.ne_nat 2))
  obtain ⟨m, hm, a, hd0, hd1⟩ := small hα (min (1 / 2) ((α - 2) / α))
    (lt_min (by norm_num) (div_pos (by linarith) (by linarith)))
  have hd2 := lt_of_lt_of_le hd1 (min_le_left _ _)
  have hd3 := lt_of_lt_of_le hd1 (min_le_right _ _)
  rw [lt_div_iff₀ (by linarith)] at hd3
  set δ : ℝ := α * m - a with hδ
  have hj1 : (1 : ℝ) / δ ≤ ⌈1 / δ⌉₊ := Nat.le_ceil _
  have hj2 : (⌈1 / δ⌉₊ : ℝ) < 1 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  generalize ⌈1 / δ⌉₊ = j at hj1 hj2
  rw [div_le_iff₀ hd0] at hj1
  have hj2' : (j : ℝ) * δ < 1 + δ := by
    have := mul_lt_mul_of_pos_right hj2 hd0
    rwa [add_mul, one_mul, div_mul_cancel₀ _ hd0.ne'] at this
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := by
    rcases j with _ | i
    · norm_num at hj1
    · exact ⟨i, rfl⟩
  push_cast at hj1 hj2'
  have hi0 : 0 < i := by
    rcases i with _ | i
    · norm_num at hj1; linarith
    · omega
  have heq : α * ((i * m : ℕ) : ℝ) - ((i * a : ℤ) : ℝ) = i * δ := by
    rw [hδ]; push_cast; ring
  have := key h (i * m) (Nat.mul_pos hi0 hm) (i * a) ⌊α ^ 2 * ((i * m : ℕ) : ℝ)⌋
    (by rw [heq]; positivity) (by rw [heq]; linarith)
    (by linarith [Int.floor_le (α ^ 2 * ((i * m : ℕ) : ℝ))])
    (by linarith [Int.lt_floor_add_one (α ^ 2 * ((i * m : ℕ) : ℝ))])
  have h3 := this.2
  have h4 := Int.lt_floor_add_one (α ^ 2 * ((i * m : ℕ) : ℝ))
  rw [heq] at h3
  nlinarith

/-- If `{α m} = δ` is small, then `{α² m} = ε` is so close to `δ` that this persists for all
multiples `i m` with `i δ ≤ 1`. -/
lemma close {α : ℝ} (h1 : 1 < α) (h2 : α < 2) (h : ∀ n : ℕ+, f α n = 1)
    (m : ℕ) (hm : 0 < m) (a b : ℤ) (δ ε : ℝ) (hδ : δ = α * m - a) (hε : ε = α ^ 2 * m - b)
    (hd0 : 0 < δ) (hd2 : 4 * δ < α - 1) (hd3 : 4 * δ < 2 - α)
    (he0 : 0 ≤ ε) (he1 : ε < 1) (i : ℕ) (hi : i * δ < 1) : |i * (ε - δ)| < 2 * δ := by
  have hεδ : ε < α * δ := by
    have := (key h m hm a b (by linarith) (by linarith) (by linarith) (by linarith)).1
    rw [← hδ, ← hε] at this
    linarith
  have hj1 : (1 : ℝ) / δ ≤ ⌈1 / δ⌉₊ := Nat.le_ceil _
  have hj2 : (⌈1 / δ⌉₊ : ℝ) < 1 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  generalize ⌈1 / δ⌉₊ = j at hj1 hj2
  rw [div_le_iff₀ hd0] at hj1
  have hj2' : (j : ℝ) * δ < 1 + δ := by
    have := mul_lt_mul_of_pos_right hj2 hd0
    rwa [add_mul, one_mul, div_mul_cancel₀ _ hd0.ne'] at this
  have hij : (i : ℝ) ≤ j := by nlinarith
  obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := by
    rcases j with _ | l
    · norm_num at hj1
    · exact ⟨l, rfl⟩
  push_cast at hj1 hj2' hij
  have hl0 : 0 < l := by
    rcases l with _ | l
    · norm_num at hj1; linarith
    · omega
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl0
  have hx : ∀ (p : ℕ) (c : ℤ), α * ((p * m : ℕ) : ℝ) - ((p * a + c : ℤ) : ℝ) = p * δ - c := by
    intro p c; rw [hδ]; push_cast; ring
  have hy : ∀ (p : ℕ) (c : ℤ),
      α ^ 2 * ((p * m : ℕ) : ℝ) - ((p * b + c : ℤ) : ℝ) = p * ε - c := by
    intro p c; rw [hε]; push_cast; ring
  have hjε : ((l : ℝ) + 1) * ε < 2 := by
    have : ((l : ℝ) + 1) * ε < (l + 1) * (α * δ) := mul_lt_mul_of_pos_left hεδ (by positivity)
    nlinarith
  have hjε0 : 0 ≤ ((l : ℝ) + 1) * ε := by positivity
  have hαδ : α * δ < 2 * δ := by nlinarith
  rcases lt_or_ge (((l : ℝ) + 1) * ε) 1 with hc | hc
  · exfalso
    have k1 := (key h ((l + 1) * m) (Nat.mul_pos (by omega) hm) (((l + 1 : ℕ) : ℤ) * a + 1)
      (((l + 1 : ℕ) : ℤ) * b + 0)
      (by rw [hx]; push_cast; linarith) (by rw [hx]; push_cast; linarith)
      (by rw [hy]; push_cast; linarith) (by rw [hy]; push_cast; linarith)).1
    rw [hx, hy] at k1
    push_cast at k1
    have k2 := (key h (l * m) (Nat.mul_pos hl0 hm) ((l : ℤ) * a + 0) ((l : ℤ) * b + 0)
      (by rw [hx]; push_cast; nlinarith) (by rw [hx]; push_cast; linarith)
      (by rw [hy]; push_cast; nlinarith) (by rw [hy]; push_cast; linarith)).2
    rw [hx, hy] at k2
    push_cast at k2
    nlinarith
  · have k1 := (key h ((l + 1) * m) (Nat.mul_pos (by omega) hm) (((l + 1 : ℕ) : ℤ) * a + 1)
      (((l + 1 : ℕ) : ℤ) * b + 1)
      (by rw [hx]; push_cast; linarith) (by rw [hx]; push_cast; linarith)
      (by rw [hy]; push_cast; linarith) (by rw [hy]; push_cast; linarith)).1
    rw [hx, hy] at k1
    push_cast at k1
    have hJ : |((l : ℝ) + 1) * (ε - δ)| < 2 * δ := by
      rw [abs_lt]; constructor <;> nlinarith
    refine lt_of_le_of_lt ?_ hJ
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ i),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (l : ℝ) + 1)]
    exact mul_le_mul_of_nonneg_right hij (abs_nonneg _)

/-- `α² - α` is within `5 e` of an integer for every small `e > 0`. -/
lemma near {α : ℝ} (hα : Irrational α) (h1 : 1 < α) (h2 : α < 2) (h : ∀ n : ℕ+, f α n = 1)
    (e : ℝ) (he : 0 < e) : ∃ N : ℤ, |α ^ 2 - α - N| ≤ 5 * e := by
  obtain ⟨m, hm, a, hd0, hd⟩ := small hα (min e (min (1 / 4) (min ((α - 1) / 4) ((2 - α) / 4))))
    (lt_min he (lt_min (by norm_num) (lt_min (by linarith) (by linarith))))
  obtain ⟨hde, hd⟩ := lt_min_iff.1 hd
  obtain ⟨hd1, hd⟩ := lt_min_iff.1 hd
  obtain ⟨hd2, hd3⟩ := lt_min_iff.1 hd
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = α * m - a := ⟨_, rfl⟩
  rw [← hδ] at hd0 hde hd1 hd2 hd3
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = ⌊α ^ 2 * (m : ℝ)⌋ := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = α ^ 2 * m - b := ⟨_, rfl⟩
  have he0 : 0 ≤ ε := by rw [hε, hb]; linarith [Int.floor_le (α ^ 2 * (m : ℝ))]
  have he1 : ε < 1 := by rw [hε, hb]; linarith [Int.lt_floor_add_one (α ^ 2 * (m : ℝ))]
  have hi1 : (2 - α) / δ ≤ ⌈(2 - α) / δ⌉₊ := Nat.le_ceil _
  have hi2 : (⌈(2 - α) / δ⌉₊ : ℝ) < (2 - α) / δ + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith) hd0.le)
  generalize ⌈(2 - α) / δ⌉₊ = i at hi1 hi2
  rw [div_le_iff₀ hd0] at hi1
  have hi2' : (i : ℝ) * δ < 2 - α + δ := by
    have := mul_lt_mul_of_pos_right hi2 hd0
    rwa [add_mul, one_mul, div_mul_cancel₀ _ hd0.ne'] at this
  have hc := abs_lt.1 (close h1 h2 h m hm a b δ ε hδ hε hd0 (by linarith) (by linarith)
    he0 he1 i (by linarith))
  obtain ⟨B, hB⟩ : ∃ B : ℤ, B = ⌊α ^ 2 * ((1 + i * m : ℕ) : ℝ)⌋ := ⟨_, rfl⟩
  have hB0 := Int.floor_le (α ^ 2 * ((1 + i * m : ℕ) : ℝ))
  have hB1 := Int.lt_floor_add_one (α ^ 2 * ((1 + i * m : ℕ) : ℝ))
  rw [← hB] at hB0 hB1
  have hx : α * ((1 + i * m : ℕ) : ℝ) - ((i * a + 2 : ℤ) : ℝ) = α + i * δ - 2 := by
    rw [hδ]; push_cast; ring
  have hy : α ^ 2 * ((1 + i * m : ℕ) : ℝ) - (B : ℝ) = α ^ 2 + i * ε + i * b - B := by
    rw [hε]; push_cast; ring
  have k := (key h (1 + i * m) (by omega) (i * a + 2) B
    (by rw [hx]; linarith) (by rw [hx]; linarith) (by linarith) (by linarith)).1
  rw [hx] at k
  have hy0 : 0 ≤ α ^ 2 * ((1 + i * m : ℕ) : ℝ) - (B : ℝ) := by linarith
  rw [hy] at k hy0
  have hαx : α * (α + i * δ - 2) ≤ 2 * δ := by nlinarith
  refine ⟨B - i * b - 2, ?_⟩
  push_cast
  rw [abs_le]
  constructor <;> nlinarith [hc.1, hc.2]

/-- Conjecture 4.7 holds. -/
theorem solution : Statement := by
  intro α h0 hα
  constructor
  · intro hr
    have h : ∀ n : ℕ+, f α n = 1 := by
      intro n
      have : f α n ∈ Set.range (f α) := ⟨n, rfl⟩
      rw [hr] at this
      simpa using this
    have h1 := one_lt h0 hα h
    have h2 := lt_two h1 hα h
    have hz : |α ^ 2 - α - round (α ^ 2 - α)| ≤ 0 := by
      refine le_of_forall_pos_le_add ?_
      intro e he
      obtain ⟨N, hN⟩ := near hα h1 h2 h (e / 5) (by positivity)
      have := round_le (α ^ 2 - α) N
      linarith
    have hz' := abs_nonpos_iff.1 hz
    generalize round (α ^ 2 - α) = N at hz'
    have hN0 : (0 : ℝ) < N := by nlinarith
    have hN2 : (N : ℝ) < 2 := by nlinarith
    have hN : N = 1 := by
      have a1 : 0 < N := by exact_mod_cast hN0
      have a2 : N < 2 := by exact_mod_cast hN2
      omega
    rw [hN] at hz'
    push_cast at hz'
    have hg := Real.goldenRatio_sq
    have hg0 := Real.one_lt_goldenRatio
    have hm : (α - Real.goldenRatio) * (α + Real.goldenRatio - 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 hm with h' | h' <;> linarith
  · rintro rfl
    have hg := Real.goldenRatio_sq
    have hg0 := Real.one_lt_goldenRatio
    have hg2 := Real.goldenRatio_lt_two
    have h : ∀ n : ℕ+, f Real.goldenRatio n = 1 := by
      intro n
      set φ := Real.goldenRatio
      have hn : (n : ℕ) ≠ 0 := n.pos.ne'
      have hirr : Irrational (φ * (n : ℝ)) := hα.mul_natCast hn
      obtain ⟨a, ha⟩ : ∃ a : ℤ, a = ⌊φ * (n : ℝ)⌋ := ⟨_, rfl⟩
      have ha0 := Int.floor_le (φ * (n : ℝ))
      have ha1 := Int.lt_floor_add_one (φ * (n : ℝ))
      rw [← ha] at ha0 ha1
      have ha0' : (a : ℝ) < φ * (n : ℝ) :=
        lt_of_le_of_ne ha0 (fun hh => hirr ⟨a, by push_cast; exact hh⟩)
      have hb : ⌊φ ^ 2 * (n : ℝ)⌋ = a + (n : ℕ) := by
        rw [Int.floor_eq_iff, hg]
        push_cast
        constructor <;> linarith
      have hc : ⌊φ * (a : ℝ)⌋ = a + (n : ℕ) - 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        have e1 : φ * a = a + n - (φ - 1) * (φ * n - a) := by
          linear_combination (n : ℝ) * hg
        rw [e1]
        constructor <;> nlinarith
      unfold f
      rw [← ha, hb, hc]
      ring
    ext z
    constructor
    · rintro ⟨n, rfl⟩
      simpa using h n
    · intro hz
      exact ⟨1, by rw [h 1]; exact (Set.mem_singleton_iff.1 hz).symm⟩

end Swarm
