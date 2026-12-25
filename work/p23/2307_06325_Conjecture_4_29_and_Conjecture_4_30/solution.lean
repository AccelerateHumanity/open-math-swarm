import Mathlib

namespace Swarm

/-- The `n`-th reversed Dickson polynomial of the second kind `E_n(1, x)`, evaluated at `x`,
given by the recurrence `E_0 = 1`, `E_1 = 1`, `E_n = E_{n-1} - x E_{n-2}` (arXiv:2307.06325, §4.1). -/
def E {R : Type*} [CommRing R] (x : R) : ℕ → R
  | 0 => 1
  | 1 => 1
  | n + 2 => E x (n + 1) - x * E x n

/-- Conjectures 4.29 and 4.30 of Fang–Fernando–Wu, "Reversed Dickson polynomials"
(arXiv:2307.06325): for `p = 5`, `x ↦ E_n(1, x)` is a permutation of `𝔽_5` iff
`n ≡ 2, 3, 15, 94 (mod 120)`; for `p = 7`, `x ↦ E_n(1, x)` is a permutation of `𝔽_7` iff
`n ≡ 2, 3, 170 (mod 336)`. -/
def Statement : Prop :=
  (∀ n : ℕ, Function.Bijective (fun x : ZMod 5 => E x n) ↔
      (n ≡ 2 [MOD 120] ∨ n ≡ 3 [MOD 120] ∨ n ≡ 15 [MOD 120] ∨ n ≡ 94 [MOD 120])) ∧
  (∀ n : ℕ, Function.Bijective (fun x : ZMod 7 => E x n) ↔
      (n ≡ 2 [MOD 336] ∨ n ≡ 3 [MOD 336] ∨ n ≡ 170 [MOD 336]))

/-- Pair iteration computing `(E x n, E x (n+1))` efficiently. -/
def F {R : Type*} [CommRing R] (x : R) : ℕ → R × R
  | 0 => (1, 1)
  | n + 1 => ((F x n).2, (F x n).2 - x * (F x n).1)

lemma F_eq {R : Type*} [CommRing R] (x : R) (n : ℕ) : F x n = (E x n, E x (n + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [F, ih, E]

lemma F_add_period {R : Type*} [CommRing R] (x : R) (M : ℕ) (h : F x M = (1, 1)) (n : ℕ) :
    F x (n + M) = F x n := by
  induction n with
  | zero => rw [Nat.zero_add, h]; rfl
  | succ n ih =>
    rw [show n + 1 + M = (n + M) + 1 by omega]
    simp only [F, ih]

lemma F_mod {R : Type*} [CommRing R] (x : R) (M : ℕ) (h : F x M = (1, 1)) (n : ℕ) :
    F x n = F x (n % M) := by
  conv_lhs => rw [← Nat.mod_add_div n M]
  generalize n / M = k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n % M + M * (k + 1) = (n % M + M * k) + M by ring, F_add_period x M h, ih]

lemma per5 : ∀ x : ZMod 5, F x 120 = (1, 1) := by decide +kernel

lemma per7 : ∀ x : ZMod 7, F x 336 = (1, 1) := by decide +kernel

lemma check5 : ∀ r < 120, (Function.Injective (fun x : ZMod 5 => (F x r).1) ↔
    (r = 2 ∨ r = 3 ∨ r = 15 ∨ r = 94)) := by
  decide +kernel

lemma check7 : ∀ r < 336, (Function.Injective (fun x : ZMod 7 => (F x r).1) ↔
    (r = 2 ∨ r = 3 ∨ r = 170)) := by
  decide +kernel

theorem solution : Statement := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · have hfun : (fun x : ZMod 5 => E x n) = (fun x : ZMod 5 => (F x (n % 120)).1) := by
      funext x
      rw [← F_mod x 120 (per5 x), F_eq]
    rw [hfun, ← Finite.injective_iff_bijective, check5 (n % 120) (Nat.mod_lt _ (by norm_num))]
    simp [Nat.ModEq]
  · have hfun : (fun x : ZMod 7 => E x n) = (fun x : ZMod 7 => (F x (n % 336)).1) := by
      funext x
      rw [← F_mod x 336 (per7 x), F_eq]
    rw [hfun, ← Finite.injective_iff_bijective, check7 (n % 336) (Nat.mod_lt _ (by norm_num))]
    simp [Nat.ModEq]

end Swarm
