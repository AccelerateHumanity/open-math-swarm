import Mathlib
namespace Swarm
open Filter Asymptotics

/-- A crease is a mountain (`M`) or a valley (`V`). -/
inductive Crease | M | V
  deriving DecidableEq

/-- `p < q < r < s` or one of its circular rotations. -/
def CircLt (p q r s : ℕ) : Prop :=
  (p < q ∧ q < r ∧ r < s) ∨ (q < r ∧ r < s ∧ s < p) ∨
  (r < s ∧ s < p ∧ p < q) ∨ (s < p ∧ p < q ∧ q < r)

/-- Definition 2.1 of the paper. The strip has `n + 1` faces `0, …, n` and `n` creases, crease `i`
joining the faces `i` and `i + 1`; `σ i` is the position of face `i`. Even faces face right, odd
faces face left, and two creases `i`, `j` fold onto the same side iff `i ≡ j (mod 2)`. -/
def IsValid {n : ℕ} (μ : Fin n → Crease) (σ : Equiv.Perm (Fin (n + 1))) : Prop :=
  (∀ i : Fin n,
    if (μ i = Crease.M ∧ Even (i : ℕ)) ∨ (μ i = Crease.V ∧ Odd (i : ℕ))
      then σ i.succ < σ i.castSucc else σ i.castSucc < σ i.succ) ∧
  (∀ i j : Fin n, (i : ℕ) % 2 = (j : ℕ) % 2 →
    ¬ CircLt (σ i.castSucc) (σ j.castSucc) (σ i.succ) (σ j.succ))

/-- Definition 2.2: `c μ` is the number of valid layer orderings for the assignment `μ`. -/
noncomputable def c {n : ℕ} (μ : Fin n → Crease) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin (n + 1)) // IsValid μ σ}

/-- `S m k = M^k V^k M^k ⋯`: `m` alternating blocks, each of size `k`, the first one being `M`. -/
def S (m k : ℕ) : Fin (m * k) → Crease :=
  fun i => if Even ((i : ℕ) / k) then Crease.M else Crease.V

/-- Conjecture 4.1 of arXiv:2503.23661 (Hull, Ibrahim, Paltrowitz, Ter-Saakov, Wang): for every
fixed number `m ≥ 1` of blocks, `c (S m k) ∼ (e^m / √(2πm)) k^m` as `k → ∞`. -/
def Statement : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    (fun k : ℕ => (c (S m k) : ℝ)) ~[atTop]
      (fun k : ℕ => Real.exp m / √(2 * Real.pi * m) * (k : ℝ) ^ m)
example : 1 < Real.exp 1 / √(2 * Real.pi * 1) := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.pi_lt_d2
  rw [lt_div_iff₀ (by positivity), one_mul, Real.sqrt_lt' (by positivity)]
  nlinarith
end Swarm
