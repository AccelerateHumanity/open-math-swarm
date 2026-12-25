import Mathlib

namespace Swarm

open Finset

/-- Conjecture 2 of A. Al Ghabra, K. Gopala Krishna, P. Labelle, V. Shramchenko,
"Enumeration of multi-rooted plane trees", arXiv:2301.09765:
for all integers `n, r, s` with `n ≥ 0`,
`∑_{k=0}^{n} C(2n-2k+s, n-k) C(2k+r, k) = ∑_{k=0}^{⌊n/2⌋} C(2n+2+r+s, n-2k)`.
The upper entries may be negative integers. `Ring.choose a k` is Mathlib's binomial coefficient
`a(a-1)⋯(a-k+1)/k!` for an integer `a` and a natural number `k`. In the ranges of summation the
natural-number subtractions `n - k` and `n - 2 * k` are exact. -/
def Statement : Prop :=
  ∀ (n : ℕ) (r s : ℤ),
    ∑ k ∈ Finset.range (n + 1),
        Ring.choose (2 * (n : ℤ) - 2 * (k : ℤ) + s) (n - k) * Ring.choose (2 * (k : ℤ) + r) k =
      ∑ k ∈ Finset.range (n / 2 + 1), Ring.choose (2 * (n : ℤ) + 2 + r + s) (n - 2 * k)

/-- The left side, as a sum over pairs `(i, j)` with `i + j = n`. -/
def L (n : ℕ) (r s : ℤ) : ℤ :=
  ∑ p ∈ antidiagonal n, Ring.choose (2 * (p.1 : ℤ) + s) p.1 * Ring.choose (2 * (p.2 : ℤ) + r) p.2

/-- The right side, with upper entry `a`. -/
def S (a : ℤ) (m : ℕ) : ℤ := ∑ k ∈ range (m / 2 + 1), Ring.choose a (m - 2 * k)

lemma S_zero (a : ℤ) : S a 0 = 1 := by simp [S]

lemma S_one (a : ℤ) : S a 1 = a := by simp [S]

lemma S_add_two (a : ℤ) (m : ℕ) : S a (m + 2) = Ring.choose a (m + 2) + S a m := by
  unfold S
  rw [show (m + 2) / 2 + 1 = (m / 2 + 1) + 1 by omega, sum_range_succ', add_comm]
  congr 1
  apply sum_congr rfl
  intro k _
  congr 1
  omega

lemma S_pascal (a : ℤ) : ∀ m : ℕ, S (a + 1) (m + 1) = S a (m + 1) + S a m
  | 0 => by simp [S_zero, S_one]
  | 1 => by
    rw [S_add_two, S_add_two, S_zero, S_zero, S_one, Ring.choose_succ_succ, Ring.choose_one_right]
    ring
  | m + 2 => by
    rw [S_add_two (a + 1) (m + 1), S_add_two a (m + 1), S_add_two a m, S_pascal a m,
      Ring.choose_succ_succ]
    ring

lemma S_top_zero : ∀ m : ℕ, S 0 m = if Even m then 1 else 0
  | 0 => by simp [S_zero]
  | 1 => by simp [S_one]
  | m + 2 => by
    rw [S_add_two, S_top_zero m, Ring.choose_zero_succ]
    simp [Nat.even_add]

lemma L_symm (n : ℕ) (r s : ℤ) : L n r s = L n s r := by
  unfold L
  rw [← Finset.Nat.sum_antidiagonal_swap]
  exact sum_congr rfl fun p _ => mul_comm _ _

lemma L_step (n : ℕ) (r s : ℤ) : L (n + 1) (r + 1) s = L (n + 1) r s + L n (r + 2) s := by
  unfold L
  rw [Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ', add_assoc,
    ← sum_add_distrib]
  congr 1
  · simp
  · apply sum_congr rfl
    intro p _
    have h : Ring.choose (2 * ((p.2 + 1 : ℕ) : ℤ) + (r + 1)) (p.2 + 1)
        = Ring.choose (2 * (p.2 : ℤ) + (r + 2)) p.2
          + Ring.choose (2 * ((p.2 + 1 : ℕ) : ℤ) + r) (p.2 + 1) := by
      rw [← add_assoc, Ring.choose_succ_succ]
      congr 2
      push_cast
      ring
    simp only [h]
    ring

lemma choose_vanish (i j : ℕ) (h : j < i) : Ring.choose ((i : ℤ) - j - 1) i = 0 := by
  rw [show ((i : ℤ) - j - 1) = ((i - j - 1 : ℕ) : ℤ) by omega, Ring.choose_natCast,
    Nat.choose_eq_zero_of_lt (by omega)]
  rfl

lemma choose_neg_one_sq : ∀ i : ℕ, Ring.choose (-1 : ℤ) i * Ring.choose (-1 : ℤ) i = 1
  | 0 => by simp
  | i + 1 => by
    have h := Ring.choose_succ_succ (-1 : ℤ) i
    rw [neg_add_cancel, Ring.choose_zero_succ] at h
    have h' : Ring.choose (-1 : ℤ) (i + 1) = - Ring.choose (-1 : ℤ) i := by linarith
    rw [h', neg_mul_neg, choose_neg_one_sq i]

lemma L_base (n : ℕ) : L n (-n - 1) (-n - 1) = if Even n then 1 else 0 := by
  have key : ∀ p ∈ antidiagonal n,
      Ring.choose (2 * (p.1 : ℤ) + (-n - 1)) p.1 * Ring.choose (2 * (p.2 : ℤ) + (-n - 1)) p.2
        = if p.1 = p.2 then 1 else 0 := by
    rintro ⟨i, j⟩ hp
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    simp only at hp ⊢
    subst hp
    rw [show 2 * (i : ℤ) + (-((i + j : ℕ) : ℤ) - 1) = (i : ℤ) - j - 1 by push_cast; ring,
      show 2 * (j : ℤ) + (-((i + j : ℕ) : ℤ) - 1) = (j : ℤ) - i - 1 by push_cast; ring]
    rcases lt_trichotomy i j with h | h | h
    · rw [choose_vanish j i h, if_neg h.ne, mul_zero]
    · subst h
      simp [choose_neg_one_sq]
    · rw [choose_vanish i j h, if_neg h.ne', zero_mul]
  unfold L
  rw [sum_congr rfl key]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    rw [sum_eq_single (m, m)]
    · simp
    · rintro ⟨i, j⟩ hp hne
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      simp only at hp
      rw [ite_eq_right]
      rintro (h : i = j)
      apply hne
      ext <;> simp <;> omega
    · simp
  · apply sum_eq_zero
    rintro ⟨i, j⟩ hp
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [ite_eq_right]
    rintro (h' : i = j)
    exact h ⟨i, by simp only at hp; omega⟩

lemma const_of_step (f : ℤ → ℤ) (h : ∀ x, f (x + 1) = f x) (x y : ℤ) : f x = f y := by
  have h0 : ∀ z, f z = f 0 := by
    intro z
    induction z using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [h, ih]
    | pred i ih => rw [← ih, ← h (-(i : ℤ) - 1), sub_add_cancel]
  rw [h0 x, h0 y]

lemma L_eq_S (n : ℕ) : ∀ r s : ℤ, L n r s = S (2 * n + 2 + r + s) n := by
  induction n with
  | zero => intro r s; simp [L, S]
  | succ n ih =>
    have hr : ∀ s r : ℤ, L (n + 1) (r + 1) s - S (2 * (n + 1 : ℕ) + 2 + (r + 1) + s) (n + 1)
        = L (n + 1) r s - S (2 * (n + 1 : ℕ) + 2 + r + s) (n + 1) := by
      intro s r
      rw [L_step, ih, show (2 * ((n + 1 : ℕ) : ℤ) + 2 + (r + 1) + s)
        = (2 * ((n + 1 : ℕ) : ℤ) + 2 + r + s) + 1 by ring, S_pascal,
        show (2 * (n : ℤ) + 2 + (r + 2) + s) = 2 * ((n + 1 : ℕ) : ℤ) + 2 + r + s by
          push_cast; ring]
      ring
    have hs : ∀ r s : ℤ, L (n + 1) r (s + 1) - S (2 * (n + 1 : ℕ) + 2 + r + (s + 1)) (n + 1)
        = L (n + 1) r s - S (2 * (n + 1 : ℕ) + 2 + r + s) (n + 1) := by
      intro r s
      have := hr r s
      rw [L_symm (n + 1) r (s + 1), L_symm (n + 1) r s, add_right_comm _ r (s + 1),
        add_right_comm _ r s]
      exact this
    intro r s
    set c : ℤ := -((n + 1 : ℕ) : ℤ) - 1 with hc
    have e1 := const_of_step
      (fun r => L (n + 1) r s - S (2 * (n + 1 : ℕ) + 2 + r + s) (n + 1)) (hr s) r c
    have e2 := const_of_step
      (fun s => L (n + 1) c s - S (2 * (n + 1 : ℕ) + 2 + c + s) (n + 1)) (hs c) s c
    have e3 : L (n + 1) c c - S (2 * (n + 1 : ℕ) + 2 + c + c) (n + 1) = 0 := by
      rw [show 2 * ((n + 1 : ℕ) : ℤ) + 2 + c + c = 0 by rw [hc]; ring, S_top_zero, hc, L_base,
        sub_self]
    beta_reduce at e1 e2
    linarith

theorem solution : Statement := by
  intro n r s
  have h := L_eq_S n r s
  rw [L_symm] at h
  unfold L S at h
  rw [← h, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by
    have := mem_range.mp hk
    omega
  simp only
  rw [Nat.cast_sub hk', mul_sub, mul_comm]

end Swarm
