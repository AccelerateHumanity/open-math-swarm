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

