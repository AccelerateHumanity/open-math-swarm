import Mathlib

namespace Swarm

/-- Auxiliary Lehmer-type sequence: `L q 0 = 1`, `L q 1 = 3q`,
`L q (m+2) = (3q-1) L q (m+1) - L q m`. -/
def L (q : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 3 * q
  | (m + 2) => (3 * q - 1) * L q (m + 1) - L q m

lemma L_two (q : ℤ) (m : ℕ) : L q (m + 2) = (3 * q - 1) * L q (m + 1) - L q m := rfl

lemma L_three (q : ℤ) (n : ℕ) : 3 * q ∣ L q (n + 3) - L q n := by
  refine ⟨(3 * q - 2) * L q (n + 1) - L q n, ?_⟩
  rw [show n + 3 = (n + 1) + 2 by ring, L_two, show n + 1 + 1 = n + 2 by ring, L_two]
  ring

lemma L_mod (q : ℤ) (n : ℕ) : 3 * q ∣ L q n - L q (n % 3) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 3 with h | h
    · rw [Nat.mod_eq_of_lt h, sub_self]; exact dvd_zero _
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
      have h1 := ih k (by omega)
      have h2 := L_three q k
      have : (k + 3) % 3 = k % 3 := by omega
      rw [this]
      have := dvd_add h2 h1
      simpa using this

lemma L_cases (q : ℤ) (n : ℕ) :
    3 * q ∣ L q n - 1 ∨ 3 * q ∣ L q n ∨ 3 * q ∣ L q n + 1 := by
  have h := L_mod q n
  have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hr with hr | hr | hr <;> rw [hr] at h
  · left; simpa [L] using h
  · right; left
    have : L q n = (L q n - L q 1) + 3 * q := by simp [L]
    rw [this]; exact dvd_add h (dvd_refl _)
  · right; right
    have : L q n + 1 = (L q n - L q 2) + 3 * q * (3 * q - 1) := by
      simp [L]; ring
    rw [this]; exact dvd_add h (dvd_mul_right _ _)

lemma L_mono (q : ℤ) (hq : 1 ≤ q) (n : ℕ) : 1 ≤ L q n ∧ L q n < L q (n + 1) := by
  induction n with
  | zero => simp [L]; omega
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by omega, ?_⟩
    rw [L_two]
    nlinarith

lemma L_gt_one (q : ℤ) (hq : 1 ≤ q) (n : ℕ) (hn : 1 ≤ n) : 1 < L q n := by
  have hs : StrictMono (L q) := strictMono_nat_of_lt_succ (fun k => (L_mono q hq k).2)
  have := hs (show 0 < n by omega)
  simpa [L] using this

/-- `L q n` is not a divisor of a power of 3 when `n ≥ 1`, `q ≥ 2`, `3 ∤ q`. -/
lemma L_not_dvd_pow3 (q : ℤ) (hq : 2 ≤ q) (hq3 : ¬ (3 : ℤ) ∣ q) (n : ℕ) (hn : 1 ≤ n) (e : ℕ)
    (hd : L q n ∣ 3 ^ e) : False := by
  have hpos : 0 < L q n := by have := (L_mono q (by omega) n).1; omega
  have hd' : (L q n).natAbs ∣ 3 ^ e := by
    have := Int.natAbs_dvd_natAbs.mpr hd
    simpa [Int.natAbs_pow] using this
  obtain ⟨f, -, hf⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd'
  have hLf : L q n = 3 ^ f := by
    have : ((L q n).natAbs : ℤ) = L q n := Int.natAbs_of_nonneg hpos.le
    rw [← this, hf]; push_cast; rfl
  have hgt := L_gt_one q (by omega) n hn
  rcases L_cases q n with h | h | h
  · have h3 : (3 : ℤ) ∣ L q n - 1 := (dvd_mul_right 3 q).trans h
    rcases f with _ | f
    · simp at hLf; omega
    · rw [hLf, pow_succ] at h3
      obtain ⟨k, hk⟩ := h3
      omega
  · have h3 : q ∣ L q n := (dvd_mul_left q 3).trans h
    rw [hLf] at h3
    have h3' : q.natAbs ∣ 3 ^ f := by
      have := Int.natAbs_dvd_natAbs.mpr h3
      simpa [Int.natAbs_pow] using this
    obtain ⟨g, -, hg⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp h3'
    rcases g with _ | g
    · simp at hg; omega
    · apply hq3
      have : (3 : ℕ) ∣ q.natAbs := by rw [hg, pow_succ]; exact dvd_mul_left _ _
      exact Int.natAbs_dvd_natAbs.mp (by simpa using this)
  · have h3 : (3 : ℤ) ∣ L q n + 1 := (dvd_mul_right 3 q).trans h
    rcases f with _ | f
    · simp at hLf; omega
    · rw [hLf, pow_succ] at h3
      obtain ⟨k, hk⟩ := h3
      omega


open Pell

lemma rep_mul (p : ℤ) (v w : Solution₁ (3 * p)) (a b : ℤ) (h : p * a ^ 2 - 3 * b ^ 2 = 1)
    (hx : w.x = p * a ^ 2 + 3 * b ^ 2) (hy : w.y = 2 * a * b) :
    (v ^ 2 * w).x = p * (v.x * a + 3 * v.y * b) ^ 2 + 3 * (v.x * b + p * v.y * a) ^ 2 ∧
    (v ^ 2 * w).y = 2 * (v.x * a + 3 * v.y * b) * (v.x * b + p * v.y * a) ∧
    p * (v.x * a + 3 * v.y * b) ^ 2 - 3 * (v.x * b + p * v.y * a) ^ 2 = 1 := by
  have hv := v.prop
  refine ⟨?_, ?_, ?_⟩
  · simp only [pow_two, Solution₁.x_mul, Solution₁.y_mul, hx, hy]; ring
  · simp only [pow_two, Solution₁.x_mul, Solution₁.y_mul, hx, hy]; ring
  · linear_combination (p * a ^ 2 - 3 * b ^ 2) * hv + h

lemma no_small (p a b : ℤ) (hp : 2 ≤ p) (h : p * a ^ 2 + 3 * b ^ 2 = 1) : False := by
  have hA : 0 ≤ a ^ 2 := sq_nonneg a
  have hB : 0 ≤ b ^ 2 := sq_nonneg b
  rcases eq_or_ne a 0 with ha | ha
  · subst ha; simp at h; omega
  · have : 1 ≤ a ^ 2 := by have := pow_pos (abs_pos.mpr ha) 2; rw [sq_abs] at this; omega
    nlinarith

lemma pow_rep (p : ℤ) (hp : 2 ≤ p) (u : Solution₁ (3 * p)) (hu : IsFundamental u) (a b : ℤ)
    (ha : 0 < a) (hb : 0 < b) (h : p * a ^ 2 - 3 * b ^ 2 = 1) :
    ∃ m : ℕ, (u ^ (2 * m + 1)).x = p * a ^ 2 + 3 * b ^ 2 ∧ (u ^ (2 * m + 1)).y = 2 * a * b := by
  let s : Solution₁ (3 * p) := Solution₁.mk (p * a ^ 2 + 3 * b ^ 2) (2 * a * b)
    (by linear_combination (p * a ^ 2 - 3 * b ^ 2 + 1) * h)
  have hp0 : 0 < p := by omega
  obtain ⟨n, hn⟩ := hu.eq_pow_of_nonneg (a := s) (by simp [s]; positivity) (by simp [s]; positivity)
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · exfalso
    obtain ⟨-, hy, hN⟩ := rep_mul p ((u ^ m)⁻¹) s a b h (by simp [s]) (by simp [s])
    have h1 : ((u ^ m)⁻¹) ^ 2 * s = 1 := by
      rw [hn, inv_pow, ← pow_mul, mul_comm m 2, inv_mul_cancel]
    obtain ⟨hx', -, -⟩ := rep_mul p ((u ^ m)⁻¹) s a b h (by simp [s]) (by simp [s])
    rw [h1, Solution₁.x_one] at hx'
    rw [h1, Solution₁.y_one] at hy
    set a' := (u ^ m)⁻¹.x * a + 3 * (u ^ m)⁻¹.y * b
    set b' := (u ^ m)⁻¹.x * b + p * (u ^ m)⁻¹.y * a
    have hb' : b' ^ 2 = 0 := by nlinarith
    exact no_small p a' 0 hp (by nlinarith)
  · exact ⟨m, by rw [← hn]; rfl, by rw [← hn]; rfl⟩

lemma pow_rec (d : ℤ) (u : Solution₁ d) (m : ℕ) :
    (u ^ (m + 2)).x = 2 * u.x * (u ^ (m + 1)).x - (u ^ m).x ∧
    (u ^ (m + 2)).y = 2 * u.x * (u ^ (m + 1)).y - (u ^ m).y := by
  have e2 : u ^ (m + 2) = u * (u * u ^ m) := by
    rw [show m + 2 = 1 + (1 + m) by ring, pow_add, pow_add, pow_one]
  have e1 : u ^ (m + 1) = u * u ^ m := by rw [pow_succ']
  have hu := u.prop
  rw [e2, e1]
  simp only [Solution₁.x_mul, Solution₁.y_mul]
  constructor
  · linear_combination (-(u ^ m).x) * hu
  · linear_combination (-(u ^ m).y) * hu

lemma seq_eq (p : ℤ) (u : Solution₁ (3 * p)) (a0 b0 : ℤ) (h0 : p * a0 ^ 2 - 3 * b0 ^ 2 = 1)
    (hx : u.x = p * a0 ^ 2 + 3 * b0 ^ 2) (hy : u.y = 2 * a0 * b0) (m : ℕ) :
    (u ^ m).x * b0 + p * (u ^ m).y * a0 = b0 * L (1 + 4 * b0 ^ 2) m ∧
    (u ^ (m + 1)).x * b0 + p * (u ^ (m + 1)).y * a0 = b0 * L (1 + 4 * b0 ^ 2) (m + 1) := by
  induction m with
  | zero =>
    refine ⟨by simp [L], ?_⟩
    simp only [zero_add, pow_one, hx, hy, L]
    linear_combination 3 * b0 * h0
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    obtain ⟨r1, r2⟩ := pow_rec (3 * p) u m
    rw [show m + 1 + 1 = m + 2 by ring, r1, r2, L_two]
    rw [hx] at *
    linear_combination (2 * (p * a0 ^ 2 + 3 * b0 ^ 2)) * ih.2 - ih.1
      + 2 * b0 * L (1 + 4 * b0 ^ 2) (m + 1) * h0


lemma not_three_dvd (b : ℤ) : ¬ (3 : ℤ) ∣ 1 + 4 * b ^ 2 := by
  rintro ⟨k, hk⟩
  have h := Int.emod_add_mul_ediv b 3
  set r := b % 3
  set t := b / 3
  have hr0 : 0 ≤ r := Int.emod_nonneg b (by norm_num)
  have hr3 : r < 3 := Int.emod_lt_of_pos b (by norm_num)
  have : 1 + 4 * r ^ 2 = 3 * (k - 12 * t ^ 2 - 8 * t * r) := by
    rw [← h] at hk; linear_combination hk
  interval_cases r <;> omega

/-- Core: for `p ≥ 2` with `3p` not a square, the equation `p a^2 - 3 b^2 = 1` has at most one
solution in positive integers with `b` a power of `3`. -/
theorem core (p : ℤ) (hp : 2 ≤ p) (hd : ¬ IsSquare (3 * p)) (a1 b1 a2 b2 : ℤ)
    (ha1 : 0 < a1) (hb1 : 0 < b1) (ha2 : 0 < a2) (hb2 : 0 < b2)
    (h1 : p * a1 ^ 2 - 3 * b1 ^ 2 = 1) (h2 : p * a2 ^ 2 - 3 * b2 ^ 2 = 1) (e1 e2 : ℕ)
    (he1 : b1 = 3 ^ e1) (he2 : b2 = 3 ^ e2) : b1 = b2 := by
  have hp0 : 0 < p := by omega
  obtain ⟨u, hu⟩ := IsFundamental.exists_of_not_isSquare (d := 3 * p) (by omega) hd
  -- the element ε0 = a0 √p + b0 √3 with ε0^2 = u
  obtain ⟨m1, hx1, hy1⟩ := pow_rep p hp u hu a1 b1 ha1 hb1 h1
  have hw1 := rep_mul p ((u ^ m1)⁻¹) (u ^ (2 * m1 + 1)) a1 b1 h1 hx1 hy1
  have hinv : ((u ^ m1)⁻¹) ^ 2 * u ^ (2 * m1 + 1) = u := by
    rw [inv_pow, ← pow_mul, pow_succ, mul_comm m1 2, inv_mul_cancel_left]
  rw [hinv] at hw1
  obtain ⟨hux, huy, hN⟩ := hw1
  set a' := (u ^ m1)⁻¹.x * a1 + 3 * (u ^ m1)⁻¹.y * b1
  set b' := (u ^ m1)⁻¹.x * b1 + p * (u ^ m1)⁻¹.y * a1
  have hab : 0 < a' * b' := by have := hu.2.1; nlinarith
  set a0 := |a'|
  set b0 := |b'|
  have hab0 : a0 * b0 = a' * b' := by rw [← abs_mul, abs_of_pos hab]
  have ha0 : 0 < a0 := abs_pos.mpr (by rintro h; rw [h] at hab; simp at hab)
  have hb0 : 0 < b0 := abs_pos.mpr (by rintro h; rw [h] at hab; simp at hab)
  have hN0 : p * a0 ^ 2 - 3 * b0 ^ 2 = 1 := by simp only [a0, b0, sq_abs]; exact hN
  have hux0 : u.x = p * a0 ^ 2 + 3 * b0 ^ 2 := by simp only [a0, b0, sq_abs]; exact hux
  have huy0 : u.y = 2 * a0 * b0 := by rw [mul_assoc, hab0, huy]; ring
  -- every positive solution has b = b0 * L q m
  have key : ∀ a b : ℤ, 0 < a → 0 < b → p * a ^ 2 - 3 * b ^ 2 = 1 →
      ∃ m : ℕ, b = b0 * L (1 + 4 * b0 ^ 2) m := by
    intro a b ha hb h
    obtain ⟨m, hx, -⟩ := pow_rep p hp u hu a b ha hb h
    obtain ⟨hx', -, hN'⟩ := rep_mul p (u ^ m) u a0 b0 hN0 hux0 huy0
    have e : (u ^ m) ^ 2 * u = u ^ (2 * m + 1) := by rw [← pow_mul, pow_succ, mul_comm m 2]
    rw [e, hx] at hx'
    refine ⟨m, ?_⟩
    rw [← (seq_eq p u a0 b0 hN0 hux0 huy0 m).1]
    have hX : 0 < (u ^ m).x := Solution₁.x_pow_pos hu.x_pos m
    have hY : 0 ≤ (u ^ m).y := by
      rcases m with _ | m
      · simp
      · exact (Solution₁.y_pow_succ_pos hu.x_pos hu.2.1 m).le
    have hpos : 0 ≤ (u ^ m).x * b0 + p * (u ^ m).y * a0 := by positivity
    have hsq : b ^ 2 = ((u ^ m).x * b0 + p * (u ^ m).y * a0) ^ 2 := by
      have h6 : (6 : ℤ) * b ^ 2 = 6 * ((u ^ m).x * b0 + p * (u ^ m).y * a0) ^ 2 := by
        linear_combination hx' - h + hN'
      exact mul_left_cancel₀ (by norm_num) h6
    have := (sq_eq_sq₀ hb.le hpos).mp hsq
    linarith
  have hq : 2 ≤ 1 + 4 * b0 ^ 2 := by nlinarith
  have finish : ∀ b : ℤ, ∀ e : ℕ, ∀ m : ℕ, b = 3 ^ e → b = b0 * L (1 + 4 * b0 ^ 2) m → b = b0 := by
    intro b e m he hm
    rcases m with _ | m
    · simpa [L] using hm
    · exfalso
      apply L_not_dvd_pow3 _ hq (not_three_dvd b0) (m + 1) (by omega) e
      exact ⟨b0, by rw [← he, hm]; ring⟩
  obtain ⟨n1, hn1⟩ := key a1 b1 ha1 hb1 h1
  obtain ⟨n2, hn2⟩ := key a2 b2 ha2 hb2 h2
  rw [finish b1 e1 n1 he1 hn1, finish b2 e2 n2 he2 hn2]


lemma not_square_3p (p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) : ¬ IsSquare (3 * (p : ℤ)) := by
  rintro ⟨r, hr⟩
  have h : 3 * p = r.natAbs * r.natAbs := by
    have := congrArg Int.natAbs hr
    rw [Int.natAbs_mul, Int.natAbs_mul] at this
    simpa using this
  have h1 : p ∣ r.natAbs * r.natAbs := ⟨3, by rw [← h]; ring⟩
  obtain ⟨k, hk⟩ := (hp.dvd_mul.mp h1).elim id id
  rw [hk] at h
  have h2 : 3 = p * (k * k) := by
    have : p * 3 = p * (p * (k * k)) := by rw [mul_comm p 3, h]; ring
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  have : p ∣ 3 := ⟨k * k, h2⟩
  exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp this)

lemma part_a (p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) (x y z : ℕ) (h : p * 3 ^ x + p ^ y = z ^ 2) :
    y = 0 ∨ y = 1 := by
  by_contra hy
  obtain ⟨k, rfl⟩ : ∃ k, y = k + 2 := ⟨y - 2, by omega⟩
  have hz : p ∣ z ^ 2 := ⟨3 ^ x + p ^ (k + 1), by rw [← h]; ring⟩
  obtain ⟨m, rfl⟩ := hp.dvd_of_dvd_pow hz
  have h2 : 3 ^ x + p ^ (k + 1) = p * m ^ 2 := by
    have : p * (3 ^ x + p ^ (k + 1)) = p * (p * m ^ 2) := by
      rw [show p * (p * m ^ 2) = (p * m) ^ 2 by ring, ← h]; ring
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  have h3 : p ∣ 3 ^ x := by
    have : p ∣ 3 ^ x + p ^ (k + 1) := ⟨m ^ 2, h2⟩
    exact (Nat.dvd_add_left (dvd_pow_self p (by omega))).mp this
  exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3))

lemma part_b (p : ℕ) (hp : p.Prime) (hp1 : p % 3 = 1) (x z : ℕ) :
    p * 3 ^ x + 1 = z ^ 2 ↔ (p + 2 = 3 ^ x ∧ z = p + 1) := by
  constructor
  · intro h
    have hp3 : p ≠ 3 := by omega
    have hp2 := hp.two_le
    obtain ⟨t, rfl⟩ : ∃ t, z = t + 1 := ⟨z - 1, by
      rcases z with _ | z
      · simp at h
      · omega⟩
    have h' : p * 3 ^ x = t * (t + 2) := by
      have : p * 3 ^ x + 1 = t * (t + 2) + 1 := by rw [h]; ring
      omega
    have hdvd : p ∣ t * (t + 2) := ⟨3 ^ x, h'.symm⟩
    rcases hp.dvd_mul.mp hdvd with ⟨r, rfl⟩ | ⟨r, hr⟩
    · have e : r * (p * r + 2) = 3 ^ x := by
        have : p * 3 ^ x = p * (r * (p * r + 2)) := by rw [h']; ring
        exact (Nat.eq_of_mul_eq_mul_left hp.pos this).symm
      obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (Dvd.intro _ e)
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (Dvd.intro_left _ e)
      rcases i with _ | i
      · simp at hi; subst hi; simp at e
        exact ⟨e, by ring⟩
      · rcases j with _ | j
        · omega
        · exfalso
          have h1 : 3 ∣ p * r := by
            rw [hi, pow_succ]; exact Dvd.dvd.mul_left (dvd_mul_left 3 _) p
          have h2 : 3 ∣ p * r + 2 := by rw [hj, pow_succ]; exact dvd_mul_left 3 _
          omega
    · have e : t * r = 3 ^ x := by
        have : p * 3 ^ x = p * (t * r) := by rw [h', hr]; ring
        exact (Nat.eq_of_mul_eq_mul_left hp.pos this).symm
      obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (Dvd.intro_left _ e)
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (Dvd.intro _ e)
      exfalso
      rcases i with _ | i
      · simp at hi; subst hi
        rw [mul_one] at hr e
        rcases x with _ | x
        · simp at e; omega
        · have : 3 ∣ t := by rw [e, pow_succ]; exact dvd_mul_left 3 _
          omega
      · rcases j with _ | j
        · simp at hj; subst hj
          exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp ⟨r, by omega⟩)
        · have h1 : 3 ∣ t := by rw [hj, pow_succ]; exact dvd_mul_left 3 _
          have h2 : 3 ∣ t + 2 := by
            rw [hr, hi, pow_succ]; exact Dvd.dvd.mul_left (dvd_mul_left 3 _) p
          omega
  · rintro ⟨h1, rfl⟩
    rw [← h1]; ring

/-- Reduction of the `y = 1` case: `p 3^x + p = z^2` iff `z = p w` with `3^x + 1 = p w^2`;
moreover `x` is then odd. -/
lemma reduce (p : ℕ) (hp : p.Prime) (hp1 : p % 3 = 1) (x z : ℕ) (h : p * 3 ^ x + p = z ^ 2) :
    ∃ w, z = p * w ∧ 3 ^ x + 1 = p * w ^ 2 ∧ Odd x := by
  have hz : p ∣ z ^ 2 := ⟨3 ^ x + 1, by rw [← h]; ring⟩
  obtain ⟨w, rfl⟩ := hp.dvd_of_dvd_pow hz
  have h2 : 3 ^ x + 1 = p * w ^ 2 := by
    have : p * (3 ^ x + 1) = p * (p * w ^ 2) := by
      rw [show p * (p * w ^ 2) = (p * w) ^ 2 by ring, ← h]; ring
    exact Nat.eq_of_mul_eq_mul_left hp.pos this
  refine ⟨w, rfl, h2, ?_⟩
  rcases Nat.even_or_odd x with ⟨k, rfl⟩ | hx
  · exfalso
    have h9 : (3 ^ (k + k) + 1) % 4 = 2 := by
      rw [← two_mul, pow_mul]; norm_num [Nat.add_mod, Nat.pow_mod]
    rw [h2] at h9
    have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
      rcases hp.eq_two_or_odd' with h | h
      · subst h; omega
      · obtain ⟨c, hc⟩ := h; omega
    have hw4 : w % 4 = 0 ∨ w % 4 = 1 ∨ w % 4 = 2 ∨ w % 4 = 3 := by omega
    rw [Nat.mul_mod, Nat.pow_mod] at h9
    rcases hp4 with h4 | h4 <;> rcases hw4 with h5 | h5 | h5 | h5 <;> simp [h4, h5] at h9
  · exact hx

lemma part_c (p : ℕ) (hp : p.Prime) (hp1 : p % 3 = 1) (x₁ z₁ x₂ z₂ : ℕ)
    (h₁ : p * 3 ^ x₁ + p = z₁ ^ 2) (h₂ : p * 3 ^ x₂ + p = z₂ ^ 2) : x₁ = x₂ ∧ z₁ = z₂ := by
  obtain ⟨w₁, -, e₁, ⟨m₁, rfl⟩⟩ := reduce p hp hp1 x₁ z₁ h₁
  obtain ⟨w₂, -, e₂, ⟨m₂, rfl⟩⟩ := reduce p hp hp1 x₂ z₂ h₂
  have hp3 : p ≠ 3 := by omega
  have hw₁ : 0 < w₁ := by
    rcases Nat.eq_zero_or_pos w₁ with h | h
    · rw [h] at e₁; simp at e₁
    · exact h
  have hw₂ : 0 < w₂ := by
    rcases Nat.eq_zero_or_pos w₂ with h | h
    · rw [h] at e₂; simp at e₂
    · exact h
  have c₁ : (p : ℤ) * (w₁ : ℤ) ^ 2 - 3 * ((3 : ℤ) ^ m₁) ^ 2 = 1 := by
    have : ((3 ^ (2 * m₁ + 1) + 1 : ℕ) : ℤ) = ((p * w₁ ^ 2 : ℕ) : ℤ) := by rw [e₁]
    push_cast at this
    rw [← this]; ring
  have c₂ : (p : ℤ) * (w₂ : ℤ) ^ 2 - 3 * ((3 : ℤ) ^ m₂) ^ 2 = 1 := by
    have : ((3 ^ (2 * m₂ + 1) + 1 : ℕ) : ℤ) = ((p * w₂ ^ 2 : ℕ) : ℤ) := by rw [e₂]
    push_cast at this
    rw [← this]; ring
  have key := core (p : ℤ) (by exact_mod_cast hp.two_le) (not_square_3p p hp hp3) _ _ _ _
    (by exact_mod_cast hw₁) (by positivity) (by exact_mod_cast hw₂) (by positivity) c₁ c₂ m₁ m₂ rfl rfl
  have hm : m₁ = m₂ := Nat.pow_right_injective (by norm_num : 2 ≤ 3) (by exact_mod_cast key)
  subst hm
  refine ⟨rfl, ?_⟩
  have : z₁ ^ 2 = z₂ ^ 2 := by rw [← h₁, ← h₂]
  exact Nat.pow_left_injective two_ne_zero this

/-- The conjecture (open questions at the end of Buosi–Ferreira–Porto, arXiv:2308.10043, made
precise): for a prime `p ≡ 1 (mod 3)`, every solution `(x, y, z) ∈ ℕ³` of `p * 3^x + p^y = z^2`
has `y ∈ {0, 1}`; the solutions with `y = 0` are exactly `(x, 0, p + 1)` with `p + 2 = 3^x`;
a solution with `y = 1` exists iff `3^x + 1 = p * w^2` for some odd `x` and some `w`; there is at
most one solution with `y = 1`; hence the solution set has at most two elements. -/
def Statement : Prop :=
  ∀ p : ℕ, p.Prime → p % 3 = 1 →
    (∀ x y z : ℕ, p * 3 ^ x + p ^ y = z ^ 2 → y = 0 ∨ y = 1) ∧
    (∀ x z : ℕ, p * 3 ^ x + 1 = z ^ 2 ↔ (p + 2 = 3 ^ x ∧ z = p + 1)) ∧
    ((∃ x z : ℕ, p * 3 ^ x + p = z ^ 2) ↔ ∃ x w : ℕ, Odd x ∧ 3 ^ x + 1 = p * w ^ 2) ∧
    (∀ x₁ z₁ x₂ z₂ : ℕ, p * 3 ^ x₁ + p = z₁ ^ 2 → p * 3 ^ x₂ + p = z₂ ^ 2 →
      x₁ = x₂ ∧ z₁ = z₂) ∧
    {s : ℕ × ℕ × ℕ | p * 3 ^ s.1 + p ^ s.2.1 = s.2.2 ^ 2}.encard ≤ 2

theorem solution : Statement := by
  intro p hp hp1
  have hp3 : p ≠ 3 := by omega
  refine ⟨part_a p hp hp3, part_b p hp hp1, ?_, part_c p hp hp1, ?_⟩
  · constructor
    · rintro ⟨x, z, h⟩
      obtain ⟨w, -, e, hx⟩ := reduce p hp hp1 x z h
      exact ⟨x, w, hx, e⟩
    · rintro ⟨x, w, -, e⟩
      exact ⟨x, p * w, by rw [mul_pow, pow_two p, mul_assoc, ← e]; ring⟩
  · set S := {s : ℕ × ℕ × ℕ | p * 3 ^ s.1 + p ^ s.2.1 = s.2.2 ^ 2}
    have hsub : S ⊆ {s ∈ S | s.2.1 = 0} ∪ {s ∈ S | s.2.1 = 1} := by
      intro s hs
      rcases part_a p hp hp3 _ _ _ hs with h | h
      · exact Or.inl ⟨hs, h⟩
      · exact Or.inr ⟨hs, h⟩
    have h0 : ({s ∈ S | s.2.1 = 0} : Set (ℕ × ℕ × ℕ)).encard ≤ 1 := by
      rw [Set.encard_le_one_iff]
      rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ ⟨ha, hy⟩ ⟨hb, hy'⟩
      simp only [S, Set.mem_ofPred_eq] at ha hb hy hy'
      subst hy hy'
      simp only [pow_zero] at ha hb
      obtain ⟨e1, rfl⟩ := (part_b p hp hp1 x z).mp ha
      obtain ⟨e2, rfl⟩ := (part_b p hp hp1 x' z').mp hb
      have : x = x' := Nat.pow_right_injective (by norm_num : 2 ≤ 3) (show 3 ^ x = 3 ^ x' by rw [← e1, ← e2])
      rw [this]
    have h1 : ({s ∈ S | s.2.1 = 1} : Set (ℕ × ℕ × ℕ)).encard ≤ 1 := by
      rw [Set.encard_le_one_iff]
      rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ ⟨ha, hy⟩ ⟨hb, hy'⟩
      simp only [S, Set.mem_ofPred_eq] at ha hb hy hy'
      subst hy hy'
      simp only [pow_one] at ha hb
      obtain ⟨rfl, rfl⟩ := part_c p hp hp1 x z x' z' ha hb
      rfl
    calc S.encard ≤ ({s ∈ S | s.2.1 = 0} ∪ {s ∈ S | s.2.1 = 1}).encard := Set.encard_le_encard hsub
      _ ≤ ({s ∈ S | s.2.1 = 0} : Set (ℕ × ℕ × ℕ)).encard + ({s ∈ S | s.2.1 = 1} : Set _).encard :=
          Set.encard_union_le _ _
      _ ≤ 1 + 1 := add_le_add h0 h1
      _ = 2 := by norm_num

end Swarm
