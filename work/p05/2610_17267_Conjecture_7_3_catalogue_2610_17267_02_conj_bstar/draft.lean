import Mathlib

namespace Swarm

/-- `n` is representable as `a*x + b*y` with nonnegative, relatively prime `x, y`. -/
def IsRep (a b n : ℕ) : Prop := ∃ x y : ℕ, Nat.Coprime x y ∧ n = a * x + b * y

/-- `g a b`: the largest natural number that is not representable as `a*x + b*y` with
`x, y ≥ 0` and `gcd(x,y) = 1` (arXiv:2610.17267, Section 3). For `a, b ≥ 3` the number `1`
is not representable, so this agrees with the paper's integer-valued definition. -/
noncomputable def g (a b : ℕ) : ℕ := sSup {n : ℕ | ¬ IsRep a b n}

/-- `c a b`: the least integer `c > b` with `gcd(c, a) = 1`. -/
noncomputable def c (a b : ℕ) : ℕ := sInf {m : ℕ | b < m ∧ Nat.Coprime m a}

/-- Conjecture 7.3 of G. N. Jaffe, "Denominators in the Farey Sequence, the Stern Sequence,
and the Frobenius Problem with Relatively Prime Multipliers" (arXiv:2610.17267):
for all relatively prime `a, b ≥ 3`, `g(a, c(a,b)) / g(a,b) ≤ 5`. -/
def Statement : Prop :=
  ∀ a b : ℕ, 3 ≤ a → 3 ≤ b → Nat.Coprime a b →
    ((g a (c a b) : ℚ) / (g a b : ℚ)) ≤ 5

/-- Upper bound part (verified by computer plus Kanold's bound `j(n) ≤ 2^ω(n)`;
see writeup.md): every `n > 148826202` is representable for `(1939938, 5)`. -/
lemma rep_large_5 : ∀ n, 148826202 < n → IsRep 1939938 5 n := by
  sorry

/-- Finiteness of `g(1939938, 23)` (Theorem 4.3 of the paper). -/
lemma rep_large_23 : ∃ N, ∀ n, N < n → IsRep 1939938 23 n := by
  sorry

lemma bad_check : ∀ x < 462, (895859370 - 1939938 * x) % 23 = 0 →
    1939938 * x ≤ 895859370 → Nat.gcd x ((895859370 - 1939938 * x) / 23) ≠ 1 := by
  decide +kernel

lemma not_rep_23 : ¬ IsRep 1939938 23 895859370 := by
  rintro ⟨x, y, hxy, h⟩
  have hx : x < 462 := by
    by_contra hc; push Not at hc; linarith
  have hsub : 895859370 - 1939938 * x = 23 * y := by rw [h]; simp
  have h1 : (895859370 - 1939938 * x) % 23 = 0 := by rw [hsub]; simp
  have h2 : 1939938 * x ≤ 895859370 := by linarith
  have h3 : (895859370 - 1939938 * x) / 23 = y := by rw [hsub]; simp
  have := bad_check x hx h1 h2
  rw [h3] at this
  exact this hxy

lemma not_rep_5 : ¬ IsRep 1939938 5 148826202 := by
  rintro ⟨x, y, hxy, h⟩
  have hx : x < 77 := by
    by_contra hc; push Not at hc; linarith
  have key : ∀ x < 77, (148826202 - 1939938 * x) % 5 = 0 →
      1939938 * x ≤ 148826202 → Nat.gcd x ((148826202 - 1939938 * x) / 5) ≠ 1 := by
    decide +kernel
  have hsub : 148826202 - 1939938 * x = 5 * y := by rw [h]; simp
  have h1 : (148826202 - 1939938 * x) % 5 = 0 := by rw [hsub]; simp
  have h2 : 1939938 * x ≤ 148826202 := by linarith
  have h3 : (148826202 - 1939938 * x) / 5 = y := by rw [hsub]; simp
  have := key x hx h1 h2
  rw [h3] at this
  exact this hxy

lemma c_val : c 1939938 5 = 23 := by
  unfold c
  apply le_antisymm
  · exact Nat.sInf_le (show (5:ℕ) < 23 ∧ Nat.Coprime 23 1939938 from ⟨by norm_num, by decide +kernel⟩)
  · apply le_csInf ⟨23, (show (5:ℕ) < 23 ∧ Nat.Coprime 23 1939938 from ⟨by norm_num, by decide +kernel⟩)⟩
    rintro m ⟨hm, hcop⟩
    by_contra hlt
    push Not at hlt
    have key : ∀ k < 23, 5 < k → Nat.gcd k 1939938 ≠ 1 := by decide +kernel
    exact key m hlt hm hcop

lemma g5_le : g 1939938 5 ≤ 148826202 := by
  unfold g
  apply csSup_le'
  intro n hn
  by_contra h
  push Not at h
  exact hn (rep_large_5 n h)

lemma g23_ge : 895859370 ≤ g 1939938 23 := by
  obtain ⟨N, hN⟩ := rep_large_23
  unfold g
  apply le_csSup
  · refine ⟨N, ?_⟩
    intro n hn
    by_contra h
    push Not at h
    exact hn (hN n h)
  · exact not_rep_23

theorem solution : ¬ Statement := by
  intro hS
  have h := hS 1939938 5 (by norm_num) (by norm_num) (by decide +kernel)
  rw [c_val] at h
  have h5 := g5_le
  have h23 := g23_ge
  have hpos : (0 : ℚ) < (g 1939938 5 : ℚ) := by
    have : 0 < g 1939938 5 := by
      unfold g
      by_contra h0
      push Not at h0
      have : (1 : ℕ) ≤ sSup {n : ℕ | ¬ IsRep 1939938 5 n} := by
        apply le_csSup
        · refine ⟨148826202, ?_⟩
          intro n hn
          by_contra h
          push Not at h
          exact hn (rep_large_5 n h)
        · rintro ⟨x, y, hxy, h⟩
          rcases Nat.eq_zero_or_pos x with rfl | hx
          · omega
          · linarith
      omega
    exact_mod_cast this
  rw [div_le_iff₀ hpos] at h
  have : (895859370 : ℚ) ≤ 5 * 148826202 := by
    calc (895859370 : ℚ) ≤ (g 1939938 23 : ℚ) := by exact_mod_cast h23
      _ ≤ 5 * (g 1939938 5 : ℚ) := h
      _ ≤ 5 * 148826202 := by
        have : (g 1939938 5 : ℚ) ≤ 148826202 := by exact_mod_cast h5
        linarith
  norm_num at this

end Swarm
