import Swarm.Cown_arXiv_2309_05340_Conjecture_10_7_0538d709
open Swarm
-- the cycle convention: l -> l+1 -> ... -> w -> l, everything else fixed
example : ∀ l w : Fin 5, l ≤ w → ∀ x : Fin 5,
    ((Fin.cycleIcc l w x : Fin 5) : ℕ) = if x < l ∨ w < x then (x : ℕ) else if x = w then l else x + 1 := by
  intro l w h x
  rcases lt_or_ge x l with a | a
  · simp [a, Fin.cycleIcc_of_lt a]
  rcases lt_or_ge w x with b | b
  · simp [b, Fin.cycleIcc_of_gt b]
  rw [Fin.cycleIcc_of_le_of_le a b]
  simp only [not_lt.mpr a, not_lt.mpr b, or_self, if_false]
  split_ifs with c
  · rfl
  · have : x < w := lt_of_le_of_ne b c
    revert this c b a h; revert l w x; decide
-- T_id is the unit in every Hecke basis
example {k H : Type} [CommRing k] (q : k) {n : ℕ} [Ring H] [Algebra k H]
    (T : Module.Basis (Equiv.Perm (Fin n)) k H) (h : IsHeckeBasis q T) : T 1 = 1 := by
  have hz : inversions (1 : Equiv.Perm (Fin n)) = 0 := by
    simp only [inversions, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a, b⟩ - ⟨h1, h2⟩; exact absurd h1 (not_lt.mpr (le_of_lt h2))
  have : LinearMap.mulLeft k (T 1) = LinearMap.id := by
    refine T.ext fun v => ?_
    simpa using h.mul_of_length 1 v (by rw [one_mul, hz, zero_add])
  simpa using LinearMap.congr_fun this 1
-- both parts in the paper's 1-based indices, ceiling over ℝ
example (k : Type) [CommRing k] (q : k) (n : ℕ) (H : Type) [Ring H] [Algebra k H]
    (T : Module.Basis (Equiv.Perm (Fin n)) k H) (h : IsHeckeBasis q T) (i j : ℕ)
    (hi : 1 ≤ i ∧ i ≤ n) (hj : 1 ≤ j ∧ j ≤ n) :
    let a := shuffle T ⟨i-1, by omega⟩; let b := shuffle T ⟨j-1, by omega⟩
    (i ≤ j → (a * b - b * a) ^ (j - i + 1) = 0) ∧
    (a * b - b * a) ^ (⌈((n : ℝ) - j) / 2⌉₊ + 1) = 0 := by
  intro a b
  obtain ⟨h1, h2⟩ := solution k q n H T h
  constructor
  · intro hij
    have := h1 ⟨i-1, by omega⟩ ⟨j-1, by omega⟩ (by simp [Fin.le_def]; omega)
    rw [Ring.lie_def] at this
    convert this using 2
    simp only; omega
  · have := h2 ⟨i-1, by omega⟩ ⟨j-1, by omega⟩
    rw [Ring.lie_def] at this
    convert this using 3
    have e : (((j - 1 : ℕ) : ℚ) + 1) = j := by
      rw [Nat.cast_sub hj.1]; simp
    simp only [e]
    have : ((n : ℝ) - j) / 2 = (((n : ℚ) - j) / 2 : ℚ) := by push_cast; ring
    rw [this]
    refine eq_of_forall_ge_iff fun c => ?_
    rw [Nat.ceil_le, Nat.ceil_le]; exact_mod_cast Iff.rfl
#print axioms solution
#print IsHeckeBasis
