import Mathlib

namespace Swarm

open Polynomial

/-- The reversed Dickson polynomial of the second kind `E_n(1, x) ∈ 𝔽_p[x]`, defined by
`E_0 = 1`, `E_1 = 1`, `E_n = E_{n-1} - x E_{n-2}` (Fang–Fernando–Wu, arXiv:2307.06325, §4.1). -/
noncomputable def revDickson2 (p : ℕ) : ℕ → (ZMod p)[X]
  | 0 => 1
  | 1 => 1
  | (n + 2) => revDickson2 p (n + 1) - X * revDickson2 p n

/-- The sequence `E'_n(1, 1/4) mod p`: the derivative in `x` of `E_n(1,x)`, evaluated at `1/4`. -/
noncomputable def derivSeq (p : ℕ) (n : ℕ) : ZMod p :=
  (derivative (revDickson2 p n)).eval (4 : ZMod p)⁻¹

/-- `T` is a period of the sequence `(a_n)_{n ≥ 1}`. -/
def IsPeriod {α : Type*} (a : ℕ → α) (T : ℕ) : Prop :=
  0 < T ∧ ∀ n, 1 ≤ n → a (n + T) = a n

/-- The sequence `(a_n)_{n ≥ 1}` has (least) period `T`. -/
def HasPeriod {α : Type*} (a : ℕ → α) (T : ℕ) : Prop :=
  IsPeriod a T ∧ ∀ T', IsPeriod a T' → T ≤ T'

/-- Conjecture 4.15 of Fang–Fernando–Wu (arXiv:2307.06325): for a prime `p > 3` which is
not a Mersenne prime, the sequence `E'_n(1, 1/4)` (`n ≥ 1`) over `𝔽_p` has period `p(p-1)`. -/
def Conj415 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → (¬ ∃ k : ℕ, p = mersenne k) → HasPeriod (derivSeq p) (p * (p - 1))

/-- Conjecture 4.16 of Fang–Fernando–Wu (arXiv:2307.06325): for a Mersenne prime `p > 3`,
the sequence `E'_n(1, 1/4)` (`n ≥ 1`) over `𝔽_p` has period `p(p-1)/2`. -/
def Conj416 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → (∃ k : ℕ, p = mersenne k) → HasPeriod (derivSeq p) (p * (p - 1) / 2)

/-- Conjectures 4.15 and 4.16 of Fang–Fernando–Wu, "Reversed Dickson polynomials"
(arXiv:2307.06325): for primes `p > 3`, the sequence `E'_n(1,1/4) mod p` has period
`p(p-1)` if `p` is not a Mersenne prime, and `p(p-1)/2` if `p` is a Mersenne prime. -/
def Statement : Prop := Conj415 ∧ Conj416

/-- One step of the state `(E_n, E_{n+1}, E'_n, E'_{n+1})` evaluated at `x`. -/
def step {R : Type*} [CommRing R] (x : R) (s : R × R × R × R) : R × R × R × R :=
  (s.2.1, s.2.1 - x * s.1, s.2.2.2, s.2.2.2 - s.1 - x * s.2.2.1)

/-- Iterated state. -/
def st {R : Type*} [CommRing R] (x : R) : ℕ → R × R × R × R
  | 0 => (1, 1, 0, 0)
  | (n + 1) => step x (st x n)

lemma st_eq (p : ℕ) (x : ZMod p) (n : ℕ) :
    st x n = ((revDickson2 p n).eval x, (revDickson2 p (n+1)).eval x,
      (derivative (revDickson2 p n)).eval x, (derivative (revDickson2 p (n+1))).eval x) := by
  induction n with
  | zero => simp [st, revDickson2]
  | succ n ih =>
    rw [st, ih]
    simp only [step, Prod.mk.injEq]
    refine ⟨trivial, ?_, trivial, ?_⟩
    · rw [show n + 1 + 1 = n + 2 from rfl, revDickson2]; simp
    · rw [show n + 1 + 1 = n + 2 from rfl, revDickson2]
      simp [derivative_mul]; ring

lemma st_periodic {R : Type*} [CommRing R] (x : R) (T : ℕ) (h : st x T = st x 0) (n : ℕ) :
    st x (n + T) = st x n := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [show n + 1 + T = (n + T) + 1 by ring, st, ih, st]

lemma derivSeq_periodic (p : ℕ) (T : ℕ) (h : st (4 : ZMod p)⁻¹ T = st (4 : ZMod p)⁻¹ 0) (n : ℕ) :
    derivSeq p (n + T) = derivSeq p n := by
  have := congrArg (fun s => s.2.2.1) (st_periodic (4 : ZMod p)⁻¹ T h n)
  simpa [st_eq, derivSeq] using this

lemma inv4_17 : (4 : ZMod 17)⁻¹ = 13 := by
  have h : (13 : ZMod 17) * 4 = 1 := by decide
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  exact (eq_inv_of_mul_eq_one_left h).symm

lemma inv4_31 : (4 : ZMod 31)⁻¹ = 8 := by
  have h : (8 : ZMod 31) * 4 = 1 := by decide
  have : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  exact (eq_inv_of_mul_eq_one_left h).symm

lemma st17 : st (13 : ZMod 17) 136 = st (13 : ZMod 17) 0 := by decide +kernel

lemma st31 : st (8 : ZMod 31) 155 = st (8 : ZMod 31) 0 := by decide +kernel

lemma not_mersenne_17 : ¬ ∃ k : ℕ, 17 = mersenne k := by
  rintro ⟨k, hk⟩
  unfold mersenne at hk
  have hk' : 2 ^ k = 18 := by omega
  rcases Nat.lt_or_ge k 5 with h | h
  · interval_cases k <;> simp_all
  · have : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h
    omega

/-- Conjecture 4.15 fails at `p = 17`: the least period is `136 = 17 · ord_17(2)`, not `272`. -/
theorem not_conj415 : ¬ Conj415 := by
  intro h
  have h17 := h 17 (by norm_num) (by norm_num) not_mersenne_17
  have hp : IsPeriod (derivSeq 17) 136 :=
    ⟨by norm_num, fun n _ => derivSeq_periodic 17 136 (by rw [inv4_17]; exact st17) n⟩
  have := h17.2 136 hp
  norm_num at this

/-- Conjecture 4.16 fails at `p = 31 = 2^5 - 1`: the least period is `155`, not `465`. -/
theorem not_conj416 : ¬ Conj416 := by
  intro h
  have h31 := h 31 (by norm_num) (by norm_num) ⟨5, rfl⟩
  have hp : IsPeriod (derivSeq 31) 155 :=
    ⟨by norm_num, fun n _ => derivSeq_periodic 31 155 (by rw [inv4_31]; exact st31) n⟩
  have := h31.2 155 hp
  norm_num at this

theorem solution : ¬ Statement := fun h => not_conj415 h.1

end Swarm
