import Mathlib

namespace Swarm

open MvPolynomial

/-- The ring `ℤ[β][x₀, x₁, …]`; the variable `x_{i+1}` of the paper is `X i`. -/
abbrev R : Type := MvPolynomial ℕ (Polynomial ℤ)

/-- The connective-K parameter `β`, as a constant of `R`. -/
noncomputable def beta : R := C Polynomial.X

/-- The action of the simple transposition `s_i`, exchanging `x_i` and `x_{i+1}`. -/
noncomputable def sAct (i : ℕ) : R →ₐ[Polynomial ℤ] R := rename (Equiv.swap i (i + 1))

theorem dvd_sub_sAct (i : ℕ) (f : R) : (X i - X (i + 1) : R) ∣ f - sAct i f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [sAct]
  | add p q hp hq =>
    have : p + q - sAct i (p + q) = (p - sAct i p) + (q - sAct i q) := by rw [map_add]; ring
    rw [this]; exact dvd_add hp hq
  | mul_X p n hp =>
    have : p * X n - sAct i (p * X n)
        = (p - sAct i p) * X n + sAct i p * (X n - sAct i (X n)) := by rw [map_mul]; ring
    rw [this]
    refine dvd_add (Dvd.dvd.mul_right hp _) (Dvd.dvd.mul_left ?_ _)
    simp only [sAct, rename_X]
    rcases eq_or_ne n i with rfl | h1
    · simp
    · rcases eq_or_ne n (i + 1) with rfl | h2
      · rw [Equiv.swap_apply_right]; exact ⟨-1, by ring⟩
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp

/-- The divided difference `∂_i f = (f - s_i f) / (x_i - x_{i+1})`, an exact quotient. -/
noncomputable def divDiff (i : ℕ) (f : R) : R := (dvd_sub_sAct i f).choose

/-- The defining equation of the divided difference. -/
theorem divDiff_spec (i : ℕ) (f : R) :
    (X i - X (i + 1)) * divDiff i f = f - sAct i f := (dvd_sub_sAct i f).choose_spec.symm

theorem X_sub_ne (i : ℕ) : (X i - X (i + 1) : R) ≠ 0 := by
  rw [sub_ne_zero]; intro h
  have := X_injective (R := Polynomial ℤ) h
  omega

theorem divDiff_unique {i : ℕ} {f q : R} (h : (X i - X (i + 1)) * q = f - sAct i f) :
    divDiff i f = q :=
  mul_left_cancel₀ (X_sub_ne i) (by rw [divDiff_spec, h])

/-- The Grothendieck operator `f ↦ ∂_i ((1 + β x_{i+1}) f)`. -/
noncomputable def grothOp (i : ℕ) (f : R) : R := divDiff i ((1 + beta * X (i + 1)) * f)

/-- The Lascoux operator `f ↦ ∂_i (x_i (1 + β x_{i+1}) f)`. -/
noncomputable def lascouxOp (i : ℕ) (f : R) : R :=
  divDiff i (X i * (1 + beta * X (i + 1)) * f)

/-- Permutations in `S_∞ = ⋃ S_n`: all but finitely many points are fixed. -/
def IsFinitary (w : Equiv.Perm ℕ) : Prop := {k | w k ≠ k}.Finite

/-- The Lehmer code: `code w i` is the number of `j > i` with `w j < w i`. -/
noncomputable def code (w : Equiv.Perm ℕ) (i : ℕ) : ℕ := {j | i < j ∧ w j < w i}.ncard

/-- `w` is the longest element of `S_n`, acting on the points `0, …, n - 1`. -/
def IsLongest (n : ℕ) (w : Equiv.Perm ℕ) : Prop :=
  (∀ k < n, w k = n - 1 - k) ∧ ∀ k, n ≤ k → w k = k

/-- `G` is the family of connective-K Grothendieck polynomials: `G_{w₀} = x₁^{n-1} ⋯ x_{n-1}`
for the longest element of every `S_n`, and `G_{w s_i} = ∂_i ((1 + β x_{i+1}) G_w)` whenever
`w s_i` is shorter than `w`, that is, whenever `w` has a descent at `i`. -/
structure IsGrothendieckFamily (G : Equiv.Perm ℕ → R) : Prop where
  longest : ∀ n w, IsLongest n w → G w = ∏ k ∈ Finset.range n, X k ^ (n - 1 - k)
  step : ∀ w i, IsFinitary w → w (i + 1) < w i →
    G (w * Equiv.swap i (i + 1)) = grothOp i (G w)

/-- `L` is the family of connective-K Lascoux polynomials, indexed by weak compositions:
`L_a = x^a` if `a` is weakly decreasing, and `L_{s_i a} = ∂_i (x_i (1 + β x_{i+1}) L_a)` if
`a_i > a_{i+1}`. -/
structure IsLascouxFamily (L : (ℕ →₀ ℕ) → R) : Prop where
  dominant : ∀ a : ℕ →₀ ℕ, Antitone a → L a = monomial a 1
  step : ∀ (a : ℕ →₀ ℕ) (i : ℕ), a (i + 1) < a i →
    L (a.mapDomain (Equiv.swap i (i + 1))) = lascouxOp i (L a)

/-- Conjecture 6.5 of arXiv:2607.18746 (stable Grothendieck-Lascoux expansion). The Grothendieck
and Lascoux polynomials exist, and for every permutation `u` there are finitely many positive
integers `c_j`, nonnegative integers `e_j`, weak compositions `γ_j` and integer vectors `δ_j`
(of a common length `m`, extended by zeros), all independent of `N`, such that for all large `N`
the vectors `N γ_j + δ_j` are nonnegative, and, for the permutation `w = N * u` with Lehmer code
`N • code u`, `G_w = ∑_j c_j β^{e_j} L_{N γ_j + δ_j}`. -/
def Statement : Prop :=
  (∃ G, IsGrothendieckFamily G) ∧ (∃ L, IsLascouxFamily L) ∧
  ∀ G L, IsGrothendieckFamily G → IsLascouxFamily L →
  ∀ u : Equiv.Perm ℕ, IsFinitary u →
  ∃ (t m : ℕ) (c e : Fin t → ℕ) (γ : Fin t → ℕ →₀ ℕ) (δ : Fin t → ℕ →₀ ℤ),
    (∀ j, 0 < c j) ∧ (∀ j k, m ≤ k → γ j k = 0 ∧ δ j k = 0) ∧
    ∀ᶠ N : ℕ in Filter.atTop,
      (∀ j k, 0 ≤ (N : ℤ) * γ j k + δ j k) ∧
      ∃ w : Equiv.Perm ℕ, IsFinitary w ∧ (∀ i, code w i = N * code u i) ∧
        ∃ a : Fin t → ℕ →₀ ℕ, (∀ j k, (a j k : ℤ) = N * γ j k + δ j k) ∧
          G w = ∑ j, (c j : R) * beta ^ e j * L (a j)

/-! ### Operator calculus (steps 1 and 2 of the proof) -/

theorem sAct_X_left (i : ℕ) : sAct i (X i) = X (i + 1) := by simp [sAct]

theorem sAct_X_right (i : ℕ) : sAct i (X (i + 1)) = X i := by simp [sAct]

theorem sAct_beta (i : ℕ) : sAct i beta = beta := by simp [sAct, beta]

theorem sAct_sAct (i : ℕ) (f : R) : sAct i (sAct i f) = f := by
  simp only [sAct, rename_rename]
  have : (⇑(Equiv.swap i (i + 1)) ∘ ⇑(Equiv.swap i (i + 1))) = id := by
    funext x; simp
  rw [this, rename_id_apply]

/-- `(x_i - x_{i+1}) p_i f`, written out. -/
theorem lascouxOp_spec (i : ℕ) (f : R) : (X i - X (i + 1)) * lascouxOp i f =
    X i * (1 + beta * X (i + 1)) * f - X (i + 1) * (1 + beta * X i) * sAct i f := by
  rw [lascouxOp, divDiff_spec]
  simp only [map_mul, map_add, map_one, sAct_X_left, sAct_X_right, sAct_beta]

/-- `p_i f` is symmetric in `x_i, x_{i+1}`. -/
theorem sAct_lascouxOp (i : ℕ) (f : R) : sAct i (lascouxOp i f) = lascouxOp i f := by
  have h := congrArg (sAct i) (lascouxOp_spec i f)
  simp only [map_mul, map_add, map_sub, map_one, sAct_X_left, sAct_X_right, sAct_beta,
    sAct_sAct] at h
  refine mul_left_cancel₀ (X_sub_ne i) ?_
  linear_combination (-1 : R) * h - lascouxOp_spec i f

/-- `p_i` fixes polynomials symmetric in `x_i, x_{i+1}`. -/
theorem lascouxOp_of_symm {i : ℕ} {f : R} (h : sAct i f = f) : lascouxOp i f = f := by
  refine mul_left_cancel₀ (X_sub_ne i) ?_
  rw [lascouxOp_spec, h]; ring

theorem lascouxOp_idem (i : ℕ) (f : R) : lascouxOp i (lascouxOp i f) = lascouxOp i f :=
  lascouxOp_of_symm (sAct_lascouxOp i f)

/-- `p_i` is linear over the `s_i`-invariants. -/
theorem lascouxOp_symm_mul {i : ℕ} {g : R} (h : sAct i g = g) (f : R) :
    lascouxOp i (g * f) = g * lascouxOp i f := by
  refine mul_left_cancel₀ (X_sub_ne i) ?_
  rw [lascouxOp_spec, map_mul, h]
  linear_combination (-g) * lascouxOp_spec i f

/-- Moving a multiplier to the right of `p_i`. -/
theorem mul_lascouxOp (i : ℕ) (g f : R) : g * lascouxOp i f =
    lascouxOp i (sAct i g * f) + divDiff i g * (X i * (1 + beta * X (i + 1))) * f := by
  refine mul_left_cancel₀ (X_sub_ne i) ?_
  have h1 := lascouxOp_spec i f
  have h2 := lascouxOp_spec i (sAct i g * f)
  rw [map_mul, sAct_sAct] at h2
  linear_combination g * h1 - h2 - (X i * (1 + beta * X (i + 1)) * f) * divDiff_spec i g

/-- The Grothendieck operator through the Lascoux operator: `D_i (x_i f) = p_i f`. -/
theorem grothOp_X_mul (i : ℕ) (f : R) : grothOp i (X i * f) = lascouxOp i f := by
  rw [grothOp, lascouxOp]; congr 1; ring

/-- For `e` symmetric in `x_i, x_{i+1}` and `e = q x_i`: `e D_i f = p_i (q f)`. -/
theorem mul_grothOp {i : ℕ} {e q : R} (he : sAct i e = e) (hq : e = q * X i) (f : R) :
    e * grothOp i f = lascouxOp i (q * f) := by
  refine mul_left_cancel₀ (X_sub_ne i) ?_
  have h1 := divDiff_spec i ((1 + beta * X (i + 1)) * f)
  have h2 := lascouxOp_spec i (q * f)
  have h3 : e = sAct i q * X (i + 1) := by rw [← he, hq, map_mul, sAct_X_left]
  simp only [map_mul, map_add, map_one, sAct_X_right, sAct_beta] at h1 h2
  rw [grothOp]
  linear_combination e * h1 - h2 + ((1 + beta * X (i + 1)) * f) * hq
    - ((1 + beta * X i) * sAct i f) * h3

/-! ### Remaining gaps

Not formalized: the braid relations of `lascouxOp`; the existence of the two families; the affine
one-line notation of `N * u` and dominant sorting; the `ℤ[β]`-basis of Lascoux polynomials on
blocks; and the theorem of Shimozono and Yu (arXiv:2106.13922, Theorem 1.9) that a Grothendieck
polynomial is a nonnegative combination of Lascoux polynomials. -/

theorem solution : Statement := by
  sorry

end Swarm
