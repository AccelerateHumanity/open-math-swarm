import Mathlib

namespace Swarm

/-- `NonRep a b` is the set of integers `n` that can NOT be written as `n = a*x + b*y`
with `x, y` non-negative integers satisfying `gcd(x, y) = 1`. -/
def NonRep (a b : ℕ) : Set ℤ :=
  {n : ℤ | ¬ ∃ x y : ℕ, Nat.Coprime x y ∧ n = (a : ℤ) * x + (b : ℤ) * y}

/-- The Frobenius number `f(a,b) = ab - a - b` (as an integer). -/
def frob (a b : ℕ) : ℤ := (a : ℤ) * b - a - b

/-- `Good a b`: some integer `n ≥ 4 f(a,b)` is not representable as `a*x+b*y` with
`x, y ≥ 0`, `gcd(x,y) = 1`. -/
def Good (a b : ℕ) : Prop := ∃ n ∈ NonRep a b, 4 * frob a b ≤ n

/-- Conjecture 7.2 of G. N. Jaffe, "Denominators in the Farey Sequence, the Stern Sequence,
and the Frobenius Problem with Relatively Prime Multipliers" (arXiv:2610.17267):
for all relatively prime `a, b ≥ 2`, `g(a,b) ≥ 4 f(a,b)`, where `f(a,b) = ab - a - b` and
`g(a,b)` is the largest integer that cannot be expressed as `a*x + b*y` with `x, y`
relatively prime non-negative integers (the paper sets `g(a,b) = ∞` if there is no largest one,
i.e. `g(a,b) = sup (ℤ \ S)`). Since the non-representable integers form a set of integers,
`sup ≥ 4f` (in `ℤ ∪ {∞}`) is equivalent to the existence of a non-representable `n ≥ 4 f(a,b)`;
we state this, together with the consequence that any greatest non-representable integer
is `≥ 4 f(a,b)`. -/
def Statement : Prop :=
  ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → Nat.Coprime a b →
    (∃ n : ℤ, n ∈ NonRep a b ∧ 4 * frob a b ≤ n) ∧
    (∀ g : ℤ, IsGreatest (NonRep a b) g → 4 * frob a b ≤ g)

lemma gcd_ne_one_of_dvd {x y : ℕ} (d : ℕ) (hd : 2 ≤ d) (hx : d ∣ x) (hy : d ∣ y) :
    Nat.gcd x y ≠ 1 := by
  intro h
  have := Nat.dvd_gcd hx hy
  rw [h] at this
  have := Nat.le_of_dvd one_pos this
  omega

lemma key (a b m u v : ℕ) (hab : Nat.Coprime a b) (hu : u < b) (hv : v < a) (hm : 1 ≤ m)
    (h : ∀ k < m, Nat.gcd (u + k * b) (v + (m - 1 - k) * a) ≠ 1) :
    ∀ x y : ℕ, Nat.Coprime x y → a * x + b * y ≠ (m - 1) * a * b + a * u + b * v := by
  intro x y hxy heq
  have hb : 0 < b := by omega
  have hmod : a * x ≡ a * u [MOD b] := by
    have h1 : (a * x + b * y) % b = ((m - 1) * a * b + a * u + b * v) % b := by rw [heq]
    unfold Nat.ModEq
    have e1 : (a * x + b * y) % b = (a * x) % b := by
      rw [Nat.add_mul_mod_self_left]
    have e2 : ((m - 1) * a * b + a * u + b * v) % b = (a * u) % b := by
      rw [Nat.add_mul_mod_self_left, Nat.add_comm, Nat.mul_comm ((m-1)*a) b,
        Nat.add_mul_mod_self_left]
    rw [← e1, ← e2, h1]
  have hxu : x ≡ u [MOD b] := Nat.ModEq.cancel_left_of_coprime (by
    rw [Nat.gcd_comm]; exact hab) hmod
  have hr : x % b = u := by
    unfold Nat.ModEq at hxu; rw [hxu]; exact Nat.mod_eq_of_lt hu
  set k := x / b with hk
  have hx : x = u + b * k := by rw [← hr]; exact (Nat.mod_add_div x b).symm
  rw [hx] at heq hxy
  have h2 : b * (a * k + y) = b * ((m - 1) * a + v) := by
    have : a * (u + b * k) + b * y = a * u + b * (a * k + y) := by ring
    have h3 : (m - 1) * a * b + a * u + b * v = a * u + b * ((m - 1) * a + v) := by ring
    omega
  have h4 : a * k + y = (m - 1) * a + v := Nat.eq_of_mul_eq_mul_left hb h2
  have hkm : k < m := by
    by_contra hc'
    have hc : m ≤ k := by omega
    have : a * m ≤ a * k := Nat.mul_le_mul_left a hc
    have : a * m = (m - 1) * a + a := by
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      simp; ring
    omega
  obtain ⟨j, hj⟩ : ∃ j, m - 1 = k + j := ⟨m - 1 - k, by omega⟩
  have hy : y = v + j * a := by
    rw [hj] at h4
    have : (k + j) * a = a * k + j * a := by ring
    omega
  have := h k hkm
  rw [show m - 1 - k = j by omega, ← hy, Nat.mul_comm k b] at this
  exact this hxy

lemma wit (a b m u v : ℕ) (hab : Nat.Coprime a b) (hu : u < b) (hv : v < a) (hm : 1 ≤ m)
    (hbd : 4 * (a * b) ≤ 4 * a + 4 * b + ((m - 1) * a * b + a * u + b * v))
    (h : ∀ k < m, Nat.gcd (u + k * b) (v + (m - 1 - k) * a) ≠ 1) : Good a b := by
  refine ⟨(((m - 1) * a * b + a * u + b * v : ℕ) : ℤ), ?_, ?_⟩
  · rintro ⟨x, y, hxy, he⟩
    apply key a b m u v hab hu hv hm h x y hxy
    exact_mod_cast he.symm
  · unfold frob
    have : ((4 * (a * b) : ℕ) : ℤ) ≤ ((4 * a + 4 * b + ((m - 1) * a * b + a * u + b * v) : ℕ) : ℤ) :=
      by exact_mod_cast hbd
    push_cast at this ⊢
    linarith

lemma good_symm {a b : ℕ} (h : Good a b) : Good b a := by
  obtain ⟨n, hn, hf⟩ := h
  refine ⟨n, ?_, ?_⟩
  · rintro ⟨x, y, hxy, he⟩
    exact hn ⟨y, x, hxy.symm, by rw [he]; ring⟩
  · unfold frob at *; linarith

lemma case_two (b : ℕ) (hb : 3 ≤ b) (hc : Nat.Coprime 2 b) : Good 2 b := by
  have hodd : b % 2 = 1 := by
    rcases Nat.even_or_odd b with ⟨r, hr⟩ | ⟨r, hr⟩
    · exfalso; subst hr
      have := Nat.Coprime.coprime_dvd_right (show 2 ∣ r + r by omega) hc
      norm_num at this
    · omega
  apply wit 2 b 2 (b - 1) 0 hc (by omega) (by omega) (by omega) (by
    have : (2 - 1) * 2 * b + 2 * (b - 1) + b * 0 = 4 * b - 2 := by
      simp; omega
    rw [this]; omega)
  intro k hk
  interval_cases k
  · exact gcd_ne_one_of_dvd 2 le_rfl (by omega) (by norm_num)
  · simp
    omega

lemma case_big (a b : ℕ) (ha : 15 ≤ a) (hb : 25 ≤ b) (hc : Nat.Coprime a b) : Good a b := by
  apply wit a b 5 (24 * b % 30) (2 * a % 30) hc (by omega) (by omega) (by omega) (by
    have : 4 * (a * b) ≤ (5 - 1) * a * b := by simp; ring_nf; omega
    omega)
  intro k hk
  interval_cases k
  · exact gcd_ne_one_of_dvd 2 le_rfl (by omega) (by omega)
  · exact gcd_ne_one_of_dvd 5 (by norm_num) (by omega) (by omega)
  · exact gcd_ne_one_of_dvd 2 le_rfl (by omega) (by omega)
  · exact gcd_ne_one_of_dvd 3 (by norm_num) (by omega) (by omega)
  · exact gcd_ne_one_of_dvd 2 le_rfl (by omega) (by omega)


lemma caseA3 (b : ℕ) (hab : 3 < b) (hc : Nat.Coprime 3 b) : Good 3 b := by
  by_cases hb : 110 ≤ b
  · apply wit 3 b 4 (33 * b % 110) 2 hc (by omega) (by omega) (by omega) (by omega)
    intro k hk
    interval_cases k
    · exact gcd_ne_one_of_dvd 11 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 2 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 5 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 2 (by norm_num) (by omega) (by norm_num)
  · have hb' : b < 110 := by omega
    interval_cases b
    · exact wit 3 4 2 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 5 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 7 2 5 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 8 3 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 10 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 11 3 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 13 3 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 14 2 10 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 16 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 17 2 15 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 19 2 15 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 20 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 22 2 20 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 23 3 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 25 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 26 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 28 3 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 29 2 25 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 31 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 32 2 30 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 34 2 30 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 35 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 37 2 35 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 38 3 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 40 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 41 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 43 3 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 44 2 40 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 46 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 47 2 45 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 49 2 45 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 50 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 52 2 50 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 53 3 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 55 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 56 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 58 3 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 59 2 55 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 61 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 62 2 60 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 64 2 60 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 65 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 67 2 65 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 68 3 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 70 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 71 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 73 3 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 74 2 70 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 76 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 77 2 75 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 79 2 75 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 80 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 82 2 80 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 83 3 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 85 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 86 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 88 3 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 89 2 85 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 91 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 92 2 90 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 94 2 90 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 95 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 97 2 95 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 98 3 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 100 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 101 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 103 3 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 104 2 100 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 106 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 3 107 2 105 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 3 109 2 105 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma caseA4 (b : ℕ) (hab : 4 < b) (hc : Nat.Coprime 4 b) : Good 4 b := by
  by_cases hb : 42 ≤ b
  · apply wit 4 b 4 (7 * b % 42) 2 hc (by omega) (by omega) (by omega) (by omega)
    intro k hk
    interval_cases k
    · exact gcd_ne_one_of_dvd 7 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 2 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 3 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 2 (by norm_num) (by omega) (by norm_num)
  · have hb' : b < 42 := by omega
    interval_cases b
    · exact wit 4 5 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 4 7 3 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 4 9 3 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 4 11 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 4 13 3 8 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 4 15 3 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 4 17 3 10 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 4 19 3 8 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 4 21 3 12 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 4 23 3 10 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 4 25 3 14 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 4 27 3 12 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 4 29 3 16 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 4 31 3 14 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 4 33 3 18 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 4 35 3 16 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 4 37 3 20 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 4 39 3 18 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 4 41 3 22 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma caseA5 (b : ℕ) (hab : 5 < b) (hc : Nat.Coprime 5 b) : Good 5 b := by
  by_cases hb : 30 ≤ b
  · apply wit 5 b 5 (2 * b % 30) 0 hc (by omega) (by omega) (by omega) (by omega)
    intro k hk
    interval_cases k
    · exact gcd_ne_one_of_dvd 2 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 3 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 2 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 5 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 2 (by norm_num) (by omega) (by norm_num)
  · have hb' : b < 30 := by omega
    interval_cases b
    · exact wit 5 6 3 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 5 7 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 5 8 3 4 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 5 9 3 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 5 11 3 4 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 5 12 3 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 5 13 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 5 14 3 4 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 5 16 3 8 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 5 17 3 4 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 5 18 3 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 5 19 3 8 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 5 21 3 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 5 22 3 8 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 5 23 3 10 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 5 24 3 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 5 26 3 10 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 5 27 3 12 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 5 28 3 8 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 5 29 3 10 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma caseA6 (b : ℕ) (hab : 6 < b) (hc : Nat.Coprime 6 b) : Good 6 b := by
  by_cases hb : 110 ≤ b
  · apply wit 6 b 4 (33 * b % 110) 4 hc (by omega) (by omega) (by omega) (by omega)
    intro k hk
    interval_cases k
    · exact gcd_ne_one_of_dvd 11 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 2 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 5 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 2 (by norm_num) (by omega) (by norm_num)
  · have hb' : b < 110 := by omega
    interval_cases b
    · exact wit 6 7 4 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 11 3 4 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 13 3 12 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 17 3 8 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 19 3 16 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 23 3 12 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 25 3 20 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 29 3 16 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 31 3 24 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 35 3 20 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 37 3 28 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 41 3 24 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 43 3 32 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 47 3 28 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 49 3 36 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 53 3 32 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 55 3 40 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 59 3 36 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 61 3 44 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 65 3 40 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 67 3 48 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 71 3 44 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 73 3 52 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 77 3 48 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 79 3 56 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 83 3 52 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 85 3 60 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 89 3 56 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 91 3 64 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 95 3 60 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 97 3 68 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 101 3 64 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 103 3 72 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 107 3 68 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 6 109 3 76 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma caseA7 (b : ℕ) (hab : 7 < b) (hc : Nat.Coprime 7 b) : Good 7 b := by
  by_cases hb : 42 ≤ b
  · apply wit 7 b 5 (32 * b % 42) 0 hc (by omega) (by omega) (by omega) (by omega)
    intro k hk
    interval_cases k
    · exact gcd_ne_one_of_dvd 2 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 3 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 2 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 7 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 2 (by norm_num) (by omega) (by norm_num)
  · have hb' : b < 42 := by omega
    interval_cases b
    · exact wit 7 8 3 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 7 9 3 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 7 10 3 8 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 7 11 3 10 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 7 12 3 10 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 7 13 4 6 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 7 15 4 9 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 7 16 3 10 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 7 17 3 16 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 7 18 3 8 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 7 19 3 14 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 7 20 4 12 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 7 22 4 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 7 23 3 16 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 7 24 3 15 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 7 25 3 14 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 7 26 4 0 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 7 27 3 12 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 7 29 3 26 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 7 30 3 22 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 7 31 3 24 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 7 32 3 20 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 7 33 3 32 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 7 34 3 18 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 7 36 3 30 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 7 37 3 28 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 7 38 4 30 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 7 39 3 26 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 7 40 3 25 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 7 41 3 24 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma caseA8 (b : ℕ) (hab : 8 < b) (hc : Nat.Coprime 8 b) : Good 8 b := by
  by_cases hb : 42 ≤ b
  · apply wit 8 b 4 (7 * b % 42) 4 hc (by omega) (by omega) (by omega) (by omega)
    intro k hk
    interval_cases k
    · exact gcd_ne_one_of_dvd 7 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 2 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 3 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 2 (by norm_num) (by omega) (by norm_num)
  · have hb' : b < 42 := by omega
    interval_cases b
    · exact wit 8 9 3 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 8 11 3 10 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 8 13 3 8 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 8 15 3 12 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 8 17 3 11 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 8 19 3 16 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 8 21 3 14 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 8 23 3 22 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 8 25 3 24 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 8 27 3 22 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 8 29 3 20 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 8 31 4 7 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 8 33 3 30 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 8 35 3 28 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 8 37 3 26 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 8 39 3 33 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 8 41 3 36 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma caseA9 (b : ℕ) (hab : 9 < b) (hc : Nat.Coprime 9 b) : Good 9 b := by
  by_cases hb : 30 ≤ b
  · apply wit 9 b 4 (3 * b % 30) 6 hc (by omega) (by omega) (by omega) (by omega)
    intro k hk
    interval_cases k
    · exact gcd_ne_one_of_dvd 3 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 2 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 5 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 2 (by norm_num) (by omega) (by norm_num)
  · have hb' : b < 30 := by omega
    interval_cases b
    · exact wit 9 10 3 8 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 9 11 3 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 9 13 3 8 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 9 14 3 10 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 9 16 3 10 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 9 17 3 15 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 9 19 3 14 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 9 20 3 14 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 9 22 3 12 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 9 23 3 22 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 9 25 3 20 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 9 26 3 22 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 9 28 3 22 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 9 29 3 22 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma caseA10 (b : ℕ) (hab : 10 < b) (hc : Nat.Coprime 10 b) : Good 10 b := by
  by_cases hb : 30 ≤ b
  · apply wit 10 b 5 (2 * b % 30) 0 hc (by omega) (by omega) (by omega) (by omega)
    intro k hk
    interval_cases k
    · exact gcd_ne_one_of_dvd 2 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 3 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 2 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 5 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 2 (by norm_num) (by omega) (by norm_num)
  · have hb' : b < 30 := by omega
    interval_cases b
    · exact wit 10 11 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 10 13 3 8 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact wit 10 17 3 10 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 10 19 3 14 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 10 21 3 18 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 10 23 3 16 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact wit 10 27 3 18 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 10 29 3 22 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma caseA11 (b : ℕ) (hab : 11 < b) (hc : Nat.Coprime 11 b) : Good 11 b := by
  by_cases hb : 66 ≤ b
  · apply wit 11 b 5 (8 * b % 66) 0 hc (by omega) (by omega) (by omega) (by omega)
    intro k hk
    interval_cases k
    · exact gcd_ne_one_of_dvd 2 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 3 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 2 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 11 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 2 (by norm_num) (by omega) (by norm_num)
  · have hb' : b < 66 := by omega
    interval_cases b
    · exact wit 11 12 3 6 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 13 3 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 14 3 10 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 15 3 12 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 16 3 8 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 17 3 10 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 18 3 10 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 19 3 14 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 20 3 16 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 21 3 12 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 11 23 3 16 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 24 3 18 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 25 3 20 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 26 3 16 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 27 3 18 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 28 3 20 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 29 3 20 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 30 3 18 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 31 3 20 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 32 3 22 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 11 34 3 22 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 35 3 22 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 36 3 24 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 37 3 26 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 38 3 28 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 39 3 30 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 40 3 26 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 41 3 28 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 42 3 28 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 43 3 32 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 11 45 3 30 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 46 3 32 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 47 3 34 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 48 3 36 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 49 3 32 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 50 3 34 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 51 3 36 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 52 3 38 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 53 3 38 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 54 3 36 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 11 56 3 40 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 57 3 42 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 58 3 40 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 59 3 40 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 60 3 42 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 61 3 44 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 62 3 46 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 63 3 42 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 64 3 44 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 11 65 3 46 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma caseA12 (b : ℕ) (hab : 12 < b) (hc : Nat.Coprime 12 b) : Good 12 b := by
  by_cases hb : 42 ≤ b
  · apply wit 12 b 5 (6 * b % 42) 6 hc (by omega) (by omega) (by omega) (by omega)
    intro k hk
    interval_cases k
    · exact gcd_ne_one_of_dvd 2 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 7 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 2 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 3 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 2 (by norm_num) (by omega) (by norm_num)
  · have hb' : b < 42 := by omega
    interval_cases b
    · exact wit 12 13 3 12 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact wit 12 17 3 16 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 12 19 3 14 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact wit 12 23 3 22 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 12 25 4 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact wit 12 29 3 26 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 12 31 3 24 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact wit 12 35 4 22 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 12 37 4 7 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact wit 12 41 3 28 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma caseA13 (b : ℕ) (hab : 13 < b) (hc : Nat.Coprime 13 b) : Good 13 b := by
  by_cases hb : 30 ≤ b
  · apply wit 13 b 4 (24 * b % 30) 9 hc (by omega) (by omega) (by omega) (by omega)
    intro k hk
    interval_cases k
    · exact gcd_ne_one_of_dvd 2 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 5 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 2 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 3 (by norm_num) (by omega) (by norm_num)
  · have hb' : b < 30 := by omega
    interval_cases b
    · exact wit 13 14 4 0 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 13 15 3 10 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 13 16 3 14 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 13 17 3 16 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 13 18 3 12 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 13 19 3 16 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 13 20 4 0 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 13 21 3 14 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 13 22 3 18 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 13 23 3 22 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 13 24 3 16 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 13 25 3 20 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 13 27 3 18 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 13 28 3 22 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 13 29 3 26 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma caseA14 (b : ℕ) (hab : 14 < b) (hc : Nat.Coprime 14 b) : Good 14 b := by
  by_cases hb : 30 ≤ b
  · apply wit 14 b 4 (24 * b % 30) 12 hc (by omega) (by omega) (by omega) (by omega)
    intro k hk
    interval_cases k
    · exact gcd_ne_one_of_dvd 2 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 5 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 2 (by norm_num) (by omega) (by norm_num)
    · exact gcd_ne_one_of_dvd 3 (by norm_num) (by omega) (by norm_num)
  · have hb' : b < 30 := by omega
    interval_cases b
    · exact wit 14 15 3 12 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 14 17 3 16 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 14 19 4 6 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact wit 14 23 3 16 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 14 25 4 0 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 14 27 3 24 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 14 29 3 28 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma caseMid (a b : ℕ) (ha : 15 ≤ a) (hab : a < b) (hb : b < 25) (hc : Nat.Coprime a b) :
    Good a b := by
  have ha' : a < 24 := by omega
  interval_cases a
  · interval_cases b
    · exact wit 15 16 3 14 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 15 17 3 12 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 15 19 3 14 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact wit 15 22 3 20 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 15 23 3 22 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
  · interval_cases b
    · exact wit 16 17 3 16 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 16 19 3 14 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 16 21 3 18 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 16 23 3 22 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
  · interval_cases b
    · exact wit 17 18 3 12 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 17 19 3 14 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 17 20 3 14 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 17 21 3 18 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 17 22 3 20 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 17 23 3 16 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 17 24 3 18 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · interval_cases b
    · exact wit 18 19 3 17 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)
    · exact wit 18 23 3 22 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
  · interval_cases b
    · exact wit 19 20 4 0 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 19 21 3 16 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 19 22 3 18 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 19 23 3 22 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 19 24 3 20 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · interval_cases b
    · exact wit 20 21 3 18 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
    · exact wit 20 23 3 22 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
  · interval_cases b
    · exact wit 21 22 3 20 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact wit 21 23 3 18 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
  · interval_cases b
    · exact wit 22 23 3 20 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact absurd hc (by decide)
  · interval_cases b
    · exact wit 23 24 3 18 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma good_lt (a b : ℕ) (ha : 2 ≤ a) (hab : a < b) (hc : Nat.Coprime a b) : Good a b := by
  rcases Nat.lt_or_ge a 15 with h | h
  · have hb3 : 3 ≤ b := by omega
    interval_cases a
    · exact case_two b hb3 hc
    · exact caseA3 b hab hc
    · exact caseA4 b hab hc
    · exact caseA5 b hab hc
    · exact caseA6 b hab hc
    · exact caseA7 b hab hc
    · exact caseA8 b hab hc
    · exact caseA9 b hab hc
    · exact caseA10 b hab hc
    · exact caseA11 b hab hc
    · exact caseA12 b hab hc
    · exact caseA13 b hab hc
    · exact caseA14 b hab hc
  · rcases Nat.lt_or_ge b 25 with hb | hb
    · exact caseMid a b h hab hb hc
    · exact case_big a b h hb hc

theorem solution : Statement := by
  intro a b ha hb hc
  have hgood : Good a b := by
    rcases Nat.lt_trichotomy a b with h | h | h
    · exact good_lt a b ha h hc
    · subst h
      have : Nat.gcd a a = a := Nat.gcd_self a
      unfold Nat.Coprime at hc
      omega
    · exact good_symm (good_lt b a hb h hc.symm)
  obtain ⟨n, hn, hf⟩ := hgood
  refine ⟨⟨n, hn, hf⟩, ?_⟩
  intro g hg
  exact le_trans hf (hg.2 hn)

end Swarm
