import Mathlib

open Complex

namespace Swarm

/-- The exponent `m(k)` of Kalinin's Conjecture 1: `4, 3, 2, 1` for `k ≡ 1, 2, 3, 0 (mod 4)`. -/
def mExp (k : ℕ) : ℕ :=
  if k % 4 = 1 then 4 else if k % 4 = 2 then 3 else if k % 4 = 3 then 2 else 1

/-- The index set `{(n, m) : 1 ≤ n, m ≤ p - 1, p ∤ n² + m²}`. -/
def idx (p : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 (p - 1)) ×ˢ (Finset.Icc 1 (p - 1))).filter (fun x => ¬ p ∣ x.1 ^ 2 + x.2 ^ 2)

/-- Kalinin's sum `S_p^{(k)} = ∑ 1/(m i + n)^k` over `1 ≤ n, m ≤ p-1` with `(p, n² + m²) = 1`,
an element of `ℚ(i) ⊆ ℂ`. Here `x = (n, m)`. -/
noncomputable def S (p k : ℕ) : ℂ :=
  ∑ x ∈ idx p, 1 / ((x.2 : ℂ) * I + x.1) ^ k

/-- `z ≡ 0 (mod p^e)` for an element `z` of `ℚ(i)`: `z = p^e (a + b i) / d` with `a, b, d ∈ ℤ`
and `p ∤ d`, i.e. `z / p^e` lies in the localisation of `ℤ[i]` at `p`. -/
def DivByPrimePow (z : ℂ) (p e : ℕ) : Prop :=
  ∃ d a b : ℤ, ¬ (p : ℤ) ∣ d ∧ (d : ℂ) * z = (p : ℂ) ^ e * (a + b * I)

/-- Kalinin, "Wolstenholme's theorem over Gaussian integers", arXiv:2504.07978, Conjecture 1:
for every integer `k ≥ 1` and every prime `p > 17`, `S_p^{(k)} ≡ 0 (mod p^{m(k)})`. -/
def Statement : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ p : ℕ, p.Prime → 17 < p → DivByPrimePow (S p k) p (mExp k)

/-- Integer coordinates of `(n - m i)^k`. -/
def gpow (n m : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => ((gpow n m k).1 * n + (gpow n m k).2 * m, (gpow n m k).2 * n - (gpow n m k).1 * m)

/-- weight: an inverse of `N^k` modulo `p`. -/
def wt (p k : ℕ) (x : ℕ × ℕ) : ℤ := ((((x.1 ^ 2 + x.2 ^ 2) % p) ^ (k * (p - 2)) % p : ℕ) : ℤ)

/-- real part of the reduced sum -/
def Tre (p k : ℕ) (s : Finset (ℕ × ℕ)) : ℤ :=
  ∑ x ∈ s, (gpow x.1 x.2 k).1 * wt p k x

/-- imaginary part of the reduced sum -/
def Tim (p k : ℕ) (s : Finset (ℕ × ℕ)) : ℤ :=
  ∑ x ∈ s, (gpow x.1 x.2 k).2 * wt p k x


lemma compute : ¬ ((19 : ℤ) ∣ Tre 19 36 (idx 19) ∧ (19 : ℤ) ∣ Tim 19 36 (idx 19)) := by
  decide +kernel

end Swarm
