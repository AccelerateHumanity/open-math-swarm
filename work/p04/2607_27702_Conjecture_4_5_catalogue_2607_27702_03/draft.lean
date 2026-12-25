import Mathlib

/-!
Draft (statement only, proof missing).  Source: H. Bachmann, J. Yu,
"Schur Eisenstein series and Schur MacMahon series", arXiv:2607.27702, Conjecture 4.5 and (4.16).

The statement below says that the explicit choice B(k) = ⌊k/2⌋ + ⌊k/6⌋ suggested in (4.16)
is NOT a valid bound in Conjecture 4.5: at k = 18 the integral lattice F_{≤18} M_Z is not
contained in the ℤ-span of the Schur MacMahon series g(λ), |λ| ≤ 12.

Since Mathlib has no Schur functions, the ℤ-span of {g(λ) : |λ| ≤ n} is written as the ℤ-span
of the products A_{μ₁} ⋯ A_{μ_ℓ}, |μ| ≤ n, of MacMahon series A_r = Φ_g(e_r).  The two spans
coincide because {s_λ : λ ⊢ d} and {e_μ : μ ⊢ d} are both ℤ-bases of the degree-d part of
the ring of symmetric functions over ℤ, and Φ_g is additive (paper, after (2.7)).

The proof is a finite computation (certificate cert_k18.json, checked by verify_cert.py) but
involves integers of about 60 digits in about 170 q-coefficients; it is not formalized.
-/

namespace Swarm

open PowerSeries ArithmeticFunction

/-- Normalised Eisenstein series `E₂ = 1 - 24 ∑ σ₁(n) qⁿ` as a formal power series over `ℚ`. -/
noncomputable def E2 : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 n : ℚ)

/-- `E₄ = 1 + 240 ∑ σ₃(n) qⁿ`. -/
noncomputable def E4 : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℚ)

/-- `E₆ = 1 - 504 ∑ σ₅(n) qⁿ`. -/
noncomputable def E6 : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 1 else -504 * (ArithmeticFunction.sigma 5 n : ℚ)

/-- `F_{≤k} M`: the `ℚ`-span of the monomials `E₂^a E₄^b E₆^c` of weight `2a+4b+6c ≤ k`. -/
noncomputable def FM (k : ℕ) : Submodule ℚ (PowerSeries ℚ) :=
  Submodule.span ℚ {f | ∃ a b c : ℕ, 2 * a + 4 * b + 6 * c ≤ k ∧ f = E2 ^ a * E4 ^ b * E6 ^ c}

/-- A power series over `ℚ` has integer coefficients. -/
def IsIntegralSeries (f : PowerSeries ℚ) : Prop :=
  ∀ n : ℕ, ∃ z : ℤ, coeff n f = z

/-- `x_m = q^m/(1-q^m)^2 = ∑_{j ≥ 1} j q^{jm}` (for `m ≥ 1`). -/
noncomputable def xm (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n ≠ 0 ∧ m ∣ n then ((n / m : ℕ) : ℚ) else 0

/-- MacMahon's series `A_r = e_r(x_1, x_2, …) = ∑_{0<m_1<⋯<m_r} ∏ x_{m_i}`; the coefficient of
`qⁿ` only involves `m_i ≤ n`, since `x_m` has `q`-adic valuation `m`. -/
noncomputable def A (r : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ∑ s ∈ (Finset.Icc 1 n).powersetCard r, coeff n (∏ m ∈ s, xm m)

/-- `∑_{|λ| ≤ n} ℤ g(λ)`, written as the `ℤ`-span of products `A_{μ₁}⋯A_{μ_ℓ}` with `|μ| ≤ n`. -/
noncomputable def L (n : ℕ) : Submodule ℤ (PowerSeries ℚ) :=
  Submodule.span ℤ {f | ∃ μ : Multiset ℕ, (∀ i ∈ μ, 0 < i) ∧ μ.sum ≤ n ∧ f = (μ.map A).prod}

/-- Conjecture 4.5 of arXiv:2607.27702 with the explicit choice (4.16), `B(k) = ⌊k/2⌋+⌊k/6⌋`:
for every `k`, every integral element of `F_{≤k} M` lies in `∑_{|λ| ≤ B(k)} ℤ g(λ)`. -/
def Statement : Prop :=
  ∀ k : ℕ, ∀ f ∈ FM k, IsIntegralSeries f → f ∈ L (k / 2 + k / 6)

/-- The explicit choice (4.16) fails (at `k = 18`). -/
theorem solution : ¬ Statement := by
  sorry

end Swarm
