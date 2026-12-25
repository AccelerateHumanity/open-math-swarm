/-- `B(n)`: the binary partitions of `n`, i.e. the partitions of `n` all of whose parts are
powers of 2. -/
noncomputable def B (n : ℕ) : Finset n.Partition :=
  open Classical in Finset.univ.filter fun la => ∀ i ∈ la.parts, ∃ k : ℕ, i = 2 ^ k

/-- The allowed parts `1, 2, 4, 8, ...` that are at most `n`. (For `i > n` the exponent `⌊n/i⌋`
is zero, so larger allowed parts contribute only factors 1 to the products below.) -/
noncomputable def allowed (n : ℕ) : Finset ℕ :=
  open Classical in (Finset.Icc 1 n).filter fun i => ∃ k : ℕ, i = 2 ^ k

/-- `h_{B,λ}(x) = ∏_i (1 + x^i)^(⌊n/i⌋ - m_λ(i))`, where `i` runs over the powers of 2 and
`m_λ(i)` is the multiplicity of `i` in `λ`. -/
noncomputable def hB (n : ℕ) (la : n.Partition) : ℤ[X] :=
  ∏ i ∈ allowed n, (1 + X ^ i) ^ (n / i - la.parts.count i)

/-- `G_B(n,x)`: the (normalized) greatest common divisor in `ℤ[x]` of the polynomials
`h_{B,λ}(x)`, `λ ∈ B(n)`. -/
noncomputable def GB (n : ℕ) : ℤ[X] :=
  letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid ℤ[X]
  (B n).gcd (hB n)

/-- The binary numerator `num_B(n,x) = (1 / G_B(n,x)) ∑_{λ ∈ B(n)} h_{B,λ}(x)`; the division is
exact division by the monic polynomial `G_B(n,x)`. -/
noncomputable def numB (n : ℕ) : ℤ[X] := (∑ la ∈ B n, hB n la) /ₘ GB n

/-- A polynomial is unimodal if its sequence of coefficients weakly increases up to some point
and then weakly decreases. -/
def Unimodal (f : ℤ[X]) : Prop :=
  ∃ p : ℕ, (∀ i j, i ≤ j → j ≤ p → f.coeff i ≤ f.coeff j) ∧
    (∀ i j, p ≤ i → i ≤ j → f.coeff j ≤ f.coeff i)

/-- Conjecture 6 of "Reciprocals of Partition Polynomials" (E. Chen, K. Ono, J. Zhang,
arXiv:2605.21718): for `n > 5`, the binary numerator `num_B(n,x)` is unimodal. -/
def Statement : Prop := ∀ n : ℕ, 5 < n → Unimodal (numB n)

