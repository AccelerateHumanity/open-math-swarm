import Mathlib

/-!
# Stable Grothendieck-Lascoux expansion (arXiv:2607.18746, Conjecture 6.5)

Variables are indexed from `0`: the variable `x_{i+1}` of the paper is `X i`.

Outline of the proof. Let `p_i` be the Lascoux operators and `ω_r = x_0 ⋯ x_{r-1}`.
* `Zop_Es`, `Zop_al_iter`: operators attached to words in two letters satisfy an exact recursion
  under insertion of a largest entry; repeated largest entries cancel in pairs (`al_el`).
* `ZPos`, `Sm_om`: hence `ω_r L_b` is a positive combination of Lascoux polynomials, with a
  formula that is uniform for affine families of indices `b`.
* `Gc`, `Gc_step`, `Gc_longest`: Grothendieck polynomials are obtained from monomials by the
  operators `p_i` and multiplications by `ω_r` only, by a recursion on the Lehmer code.
* `Sm_Gc`, `exists_perm`: applied to the family of codes `N • code u` this gives the conjecture.
No positivity theorem from the literature is assumed.
-/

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

/-- `w` is the permutation `N * u`: its Lehmer code is `N` times the Lehmer code of `u`. -/
def IsStretch (N : ℕ) (u w : Equiv.Perm ℕ) : Prop :=
  IsFinitary w ∧ ∀ i, code w i = N * code u i

/-- Conjecture 6.5 of arXiv:2607.18746 (stable Grothendieck-Lascoux expansion). The Grothendieck
and Lascoux polynomials exist, and for every permutation `u` there are finitely many positive
integers `c_j`, nonnegative integers `e_j`, weak compositions `γ_j` and integer vectors `δ_j`
(of a common length `m`, extended by zeros), all independent of `N`, such that for all large `N`
the vectors `N γ_j + δ_j` are nonnegative, there is exactly one permutation `w = N * u` with
Lehmer code `N • code u`, and `G_w = ∑_j c_j β^{e_j} L_{N γ_j + δ_j}`. -/
def Statement : Prop :=
  (∃ G, IsGrothendieckFamily G) ∧ (∃ L, IsLascouxFamily L) ∧
  ∀ G L, IsGrothendieckFamily G → IsLascouxFamily L →
  ∀ u : Equiv.Perm ℕ, IsFinitary u →
  ∃ (t m : ℕ) (c e : Fin t → ℕ) (γ : Fin t → ℕ →₀ ℕ) (δ : Fin t → ℕ →₀ ℤ),
    (∀ j, 0 < c j) ∧ (∀ j k, m ≤ k → γ j k = 0 ∧ δ j k = 0) ∧
    ∀ᶠ N : ℕ in Filter.atTop,
      (∀ j k, 0 ≤ (N : ℤ) * γ j k + δ j k) ∧
      ∃ w : Equiv.Perm ℕ, IsStretch N u w ∧ (∀ w', IsStretch N u w' → w' = w) ∧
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

/-! ### More operator identities -/

theorem sAct_X_of_ne {i j : ℕ} (h1 : j ≠ i) (h2 : j ≠ i + 1) : sAct i (X j) = X j := by
  simp [sAct, Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem lascouxOp_add (i : ℕ) (f g : R) :
    lascouxOp i (f + g) = lascouxOp i f + lascouxOp i g := by
  refine mul_left_cancel₀ (X_sub_ne i) ?_
  rw [mul_add, lascouxOp_spec, lascouxOp_spec, lascouxOp_spec, map_add]; ring

theorem lascouxOp_zero (i : ℕ) : lascouxOp i 0 = 0 := by
  have := lascouxOp_symm_mul (i := i) (g := 0) (by simp) 0
  simpa using this

theorem lascouxOp_beta (i : ℕ) (f : R) : lascouxOp i (beta * f) = beta * lascouxOp i f :=
  lascouxOp_symm_mul (sAct_beta i) f

theorem lascouxOp_beta_pow (i e : ℕ) (f : R) :
    lascouxOp i (beta ^ e * f) = beta ^ e * lascouxOp i f :=
  lascouxOp_symm_mul (by rw [map_pow, sAct_beta]) f

theorem lascouxOp_neg (i : ℕ) (f : R) : lascouxOp i (-f) = -lascouxOp i f := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← lascouxOp_add, neg_add_cancel, lascouxOp_zero]

/-- `x_i p_i f = p_i (x_{i+1} f) + x_i (1 + β x_{i+1}) f`. -/
theorem X_mul_lascouxOp (i : ℕ) (f : R) : X i * lascouxOp i f =
    lascouxOp i (X (i + 1) * f) + X i * (1 + beta * X (i + 1)) * f := by
  refine mul_left_cancel₀ (X_sub_ne i) ?_
  have h1 := lascouxOp_spec i f
  have h2 := lascouxOp_spec i (X (i + 1) * f)
  rw [map_mul, sAct_X_right] at h2
  linear_combination X i * h1 - h2

/-- `(1 + β x_i) p_i f = p_i ((1 + β x_{i+1}) f) + β x_i (1 + β x_{i+1}) f`. -/
theorem T_mul_lascouxOp (i : ℕ) (f : R) : (1 + beta * X i) * lascouxOp i f =
    lascouxOp i ((1 + beta * X (i + 1)) * f) + beta * (X i * ((1 + beta * X (i + 1)) * f)) := by
  have h := X_mul_lascouxOp i f
  have e : (1 + beta * X (i + 1)) * f = f + beta * (X (i + 1) * f) := by ring
  rw [e, lascouxOp_add, lascouxOp_beta]
  linear_combination beta * h

/-- `x_{i+1}(1 + β x_i) p_i f = p_i (x_i (1 + β x_{i+1}) f) - x_i (1 + β x_{i+1}) f`. -/
theorem M_mul_lascouxOp (i : ℕ) (f : R) : (1 + beta * X i) * (X (i + 1) * lascouxOp i f) =
    lascouxOp i (X i * (1 + beta * X (i + 1)) * f) - X i * (1 + beta * X (i + 1)) * f := by
  refine mul_left_cancel₀ (X_sub_ne i) ?_
  have h1 := lascouxOp_spec i f
  have h2 := lascouxOp_spec i (X i * (1 + beta * X (i + 1)) * f)
  simp only [map_mul, map_add, map_one, sAct_X_right, sAct_X_left, sAct_beta] at h2
  linear_combination (1 + beta * X i) * X (i + 1) * h1 - h2

theorem lascouxOp_X_of_ne {i j : ℕ} (h1 : j ≠ i) (h2 : j ≠ i + 1) (f : R) :
    lascouxOp i (X j * f) = X j * lascouxOp i f :=
  lascouxOp_symm_mul (sAct_X_of_ne h1 h2) f

theorem lascouxOp_T_of_ne {i j : ℕ} (h1 : j ≠ i) (h2 : j ≠ i + 1) (f : R) :
    lascouxOp i ((1 + beta * X j) * f) = (1 + beta * X j) * lascouxOp i f :=
  lascouxOp_symm_mul (by rw [map_add, map_one, map_mul, sAct_beta, sAct_X_of_ne h1 h2]) f

theorem lascouxOp_XX (i : ℕ) (f : R) :
    lascouxOp i (X i * (X (i + 1) * f)) = X i * (X (i + 1) * lascouxOp i f) := by
  have := lascouxOp_symm_mul (i := i) (g := X i * X (i + 1))
    (by rw [map_mul, sAct_X_left, sAct_X_right, mul_comm]) f
  rw [← mul_assoc, this, mul_assoc]

/-- The key cancellation: `p_i (x_{i+1} f) = - β x_i x_{i+1} f` for `f` symmetric. -/
theorem lascouxOp_X_symm {i : ℕ} {f : R} (h : sAct i f = f) :
    lascouxOp i (X (i + 1) * f) = -(beta * (X i * (X (i + 1) * f))) := by
  have := X_mul_lascouxOp i f
  rw [lascouxOp_of_symm h] at this
  linear_combination -this

theorem lascouxOp_M_symm {i : ℕ} {f : R} (h : sAct i f = f) :
    lascouxOp i ((1 + beta * X i) * (X (i + 1) * f)) = 0 := by
  have h2 := lascouxOp_symm_mul (i := i) (g := X i * X (i + 1))
    (by rw [map_mul, sAct_X_left, sAct_X_right, mul_comm]) f
  have e : (1 + beta * X i) * (X (i + 1) * f)
      = X (i + 1) * f + beta * (X i * X (i + 1) * f) := by ring
  rw [e, lascouxOp_add, lascouxOp_beta, h2, lascouxOp_X_symm h, lascouxOp_of_symm h]; ring

theorem sAct_comm {i j : ℕ} (h : i + 2 ≤ j) (f : R) :
    sAct i (sAct j f) = sAct j (sAct i f) := by
  simp only [sAct, rename_rename]
  congr 1
  congr 1
  funext x
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs <;> omega

theorem sAct_lascouxOp_comm {i j : ℕ} (h : i + 2 ≤ j) (f : R) :
    sAct i (lascouxOp j f) = lascouxOp j (sAct i f) := by
  refine mul_left_cancel₀ (X_sub_ne j) ?_
  have h1 := congrArg (sAct i) (lascouxOp_spec j f)
  simp only [map_mul, map_add, map_sub, map_one, sAct_beta,
    sAct_X_of_ne (i := i) (j := j) (by omega) (by omega),
    sAct_X_of_ne (i := i) (j := j + 1) (by omega) (by omega)] at h1
  rw [h1, lascouxOp_spec, sAct_comm h]

theorem sAct_lascouxOp_comm' {i j : ℕ} (h : i + 2 ≤ j) (f : R) :
    sAct j (lascouxOp i f) = lascouxOp i (sAct j f) := by
  refine mul_left_cancel₀ (X_sub_ne i) ?_
  have h1 := congrArg (sAct j) (lascouxOp_spec i f)
  simp only [map_mul, map_add, map_sub, map_one, sAct_beta,
    sAct_X_of_ne (i := j) (j := i) (by omega) (by omega),
    sAct_X_of_ne (i := j) (j := i + 1) (by omega) (by omega)] at h1
  rw [h1, lascouxOp_spec, sAct_comm h]

theorem lascouxOp_comm {i j : ℕ} (h : i + 2 ≤ j) (f : R) :
    lascouxOp i (lascouxOp j f) = lascouxOp j (lascouxOp i f) := by
  refine mul_left_cancel₀ (X_sub_ne i) ?_
  have e : (X i - X (i + 1)) * lascouxOp j (lascouxOp i f)
      = lascouxOp j ((X i - X (i + 1)) * lascouxOp i f) := by
    rw [lascouxOp_symm_mul]
    rw [map_sub, sAct_X_of_ne (by omega) (by omega), sAct_X_of_ne (by omega) (by omega)]
  rw [e, lascouxOp_spec, lascouxOp_spec, sAct_lascouxOp_comm h, sub_eq_add_neg, sub_eq_add_neg,
    lascouxOp_add, lascouxOp_neg, lascouxOp_symm_mul, lascouxOp_symm_mul]
  all_goals
    simp only [map_mul, map_add, map_one, sAct_beta,
      sAct_X_of_ne (i := j) (j := i) (by omega) (by omega),
      sAct_X_of_ne (i := j) (j := i + 1) (by omega) (by omega)]

theorem sAct_braid (i : ℕ) (f : R) :
    sAct i (sAct (i + 1) (sAct i f)) = sAct (i + 1) (sAct i (sAct (i + 1) f)) := by
  simp only [sAct, rename_rename]
  congr 1
  congr 1
  funext x
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs <;> omega

theorem X_sub_ne' {i j : ℕ} (h : i ≠ j) : (X i - X j : R) ≠ 0 := by
  rw [sub_ne_zero]; intro e
  exact h (X_injective (R := Polynomial ℤ) e)

theorem lascouxOp_braid (i : ℕ) (f : R) :
    lascouxOp i (lascouxOp (i + 1) (lascouxOp i f)) =
      lascouxOp (i + 1) (lascouxOp i (lascouxOp (i + 1) f)) := by
  have n1 : sAct i (X (i + 1 + 1)) = X (i + 1 + 1) := sAct_X_of_ne (by omega) (by omega)
  have n2 : sAct (i + 1) (X i) = X i := sAct_X_of_ne (by omega) (by omega)
  have a1 := lascouxOp_spec i f
  have a2 := lascouxOp_spec (i + 1) (lascouxOp i f)
  have a3 := lascouxOp_spec i (lascouxOp (i + 1) (lascouxOp i f))
  have a2' := congrArg (sAct i) a2
  have a1' := congrArg (sAct (i + 1)) a1
  have a1'' := congrArg (sAct i) a1'
  have b1 := lascouxOp_spec (i + 1) f
  have b2 := lascouxOp_spec i (lascouxOp (i + 1) f)
  have b3 := lascouxOp_spec (i + 1) (lascouxOp i (lascouxOp (i + 1) f))
  have b2' := congrArg (sAct (i + 1)) b2
  have b1' := congrArg (sAct i) b1
  have b1'' := congrArg (sAct (i + 1)) b1'
  simp only [map_mul, map_add, map_sub, map_one, sAct_X_left, sAct_X_right, sAct_beta, n1, n2,
    sAct_lascouxOp] at a2' a1' a1'' b2' b1' b1''
  rw [sAct_braid] at a1''
  have hD : ((X i - X (i + 1)) * (X (i + 1) - X (i + 1 + 1)) * (X i - X (i + 1 + 1)) *
      ((X i - X (i + 1)) * (X (i + 1) - X (i + 1 + 1))) : R) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (X_sub_ne' (by omega)) (X_sub_ne' (by omega)))
      (X_sub_ne' (by omega))) (mul_ne_zero (X_sub_ne' (by omega)) (X_sub_ne' (by omega)))
  refine mul_left_cancel₀ hD ?_
  generalize lascouxOp i (lascouxOp (i + 1) (lascouxOp i f)) = c at *
  generalize lascouxOp (i + 1) (lascouxOp i (lascouxOp (i + 1) f)) = c' at *
  generalize sAct i (lascouxOp (i + 1) (lascouxOp i f)) = s0b at *
  generalize sAct (i + 1) (lascouxOp i (lascouxOp (i + 1) f)) = s1b at *
  generalize lascouxOp (i + 1) (lascouxOp i f) = b at *
  generalize lascouxOp i (lascouxOp (i + 1) f) = b' at *
  generalize sAct i (sAct (i + 1) (lascouxOp i f)) = s01a at *
  generalize sAct (i + 1) (sAct i (lascouxOp (i + 1) f)) = s10a at *
  generalize sAct (i + 1) (lascouxOp i f) = s1a at *
  generalize sAct i (lascouxOp (i + 1) f) = s0a at *
  generalize lascouxOp i f = a at *
  generalize lascouxOp (i + 1) f = a' at *
  generalize sAct (i + 1) (sAct i (sAct (i + 1) f)) = F010 at *
  generalize sAct i (sAct (i + 1) f) = F01 at *
  generalize sAct (i + 1) (sAct i f) = F10 at *
  generalize sAct i f = F0 at *
  generalize sAct (i + 1) f = F1 at *
  generalize (X i : R) = x at *
  generalize (X (i + 1 + 1) : R) = z at *
  generalize (X (i + 1) : R) = y at *
  generalize beta = t at *
  have hL : (x - y) * ((x - y) * (y - z) * (x - z) * c) = (x - y) *
      (x*(1+t*y)*(x*(1+t*z))*(y*(1+t*z))*f - y*(1+t*x)*(x*(1+t*z))*(y*(1+t*z))*F0
        - x*(1+t*y)*(z*(1+t*y))*(x*(1+t*z))*F1 + x*(1+t*y)*(z*(1+t*y))*(z*(1+t*x))*F10
        + y*(1+t*x)*(z*(1+t*x))*(y*(1+t*z))*F01 - y*(1+t*x)*(z*(1+t*x))*(z*(1+t*y))*F010) := by
    linear_combination (x-y)*(y-z)*(x-z)*a3 + x*(1+t*y)*(x-z)*(x-y)*a2
      - y*(1+t*x)*(y-z)*(x-y)*a2' + (x-y)*(x*(1+t*z))*(y*(1+t*z))*a1
      - x*(1+t*y)*(z*(1+t*y))*(x-y)*a1' + y*(1+t*x)*(z*(1+t*x))*(x-y)*a1''
  have hR : (y - z) * ((x - y) * (y - z) * (x - z) * c') = (y - z) *
      (x*(1+t*y)*(x*(1+t*z))*(y*(1+t*z))*f - y*(1+t*x)*(x*(1+t*z))*(y*(1+t*z))*F0
        - x*(1+t*y)*(z*(1+t*y))*(x*(1+t*z))*F1 + x*(1+t*y)*(z*(1+t*y))*(z*(1+t*x))*F10
        + y*(1+t*x)*(z*(1+t*x))*(y*(1+t*z))*F01 - y*(1+t*x)*(z*(1+t*x))*(z*(1+t*y))*F010) := by
    linear_combination (x-y)*(y-z)*(x-z)*b3 + y*(1+t*z)*(x-z)*(y-z)*b2
      - z*(1+t*y)*(x-y)*(y-z)*b2' + (y-z)*(x*(1+t*y))*(x*(1+t*z))*b1
      - y*(1+t*z)*(y*(1+t*x))*(y-z)*b1' + z*(1+t*y)*(z*(1+t*x))*(y-z)*b1''
  linear_combination (y - z) * hL - (x - y) * hR

/-- Shift of the variables, `x_i ↦ x_{i+1}`. -/
noncomputable def sh : R →ₐ[Polynomial ℤ] R := rename Nat.succ

theorem sh_X (i : ℕ) : sh (X i) = X (i + 1) := by simp [sh]

theorem sh_beta : sh beta = beta := by simp [sh, beta]

theorem sh_sAct (i : ℕ) (f : R) : sh (sAct i f) = sAct (i + 1) (sh f) := by
  simp only [sh, sAct, rename_rename]
  congr 1
  congr 1
  funext x
  simp only [Function.comp_apply, Equiv.swap_apply_def, Nat.succ_eq_add_one]
  split_ifs <;> omega

theorem sh_lascouxOp (i : ℕ) (f : R) : sh (lascouxOp i f) = lascouxOp (i + 1) (sh f) := by
  refine mul_left_cancel₀ (X_sub_ne (i + 1)) ?_
  have := congrArg sh (lascouxOp_spec i f)
  simp only [map_mul, map_add, map_sub, map_one, sh_X, sh_beta, sh_sAct] at this
  rw [this, lascouxOp_spec]

theorem sAct_sh_sh (f : R) : sAct 0 (sh (sh f)) = sh (sh f) := by
  simp only [sh, sAct, rename_rename]
  congr 1

/-- `p_{s+k-1} ⋯ p_{s+1} p_s`. -/
noncomputable def Es (s : ℕ) : ℕ → R → R
  | 0, f => f
  | k + 1, f => lascouxOp (s + k) (Es s k f)

theorem Es_add (s k : ℕ) (f g : R) : Es s k (f + g) = Es s k f + Es s k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Es, ih, lascouxOp_add]

theorem Es_symm_mul (s k : ℕ) {g : R} (h : ∀ i, s ≤ i → i < s + k → sAct i g = g) (f : R) :
    Es s k (g * f) = g * Es s k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Es]
    rw [ih fun i h1 h2 => h i h1 (by omega), lascouxOp_symm_mul (h _ (by omega) (by omega))]

theorem Es_zero_right (s k : ℕ) : Es s k 0 = 0 := by
  simpa using Es_symm_mul s k (g := 0) (by simp) 0

theorem Es_beta (s k : ℕ) (f : R) : Es s k (beta * f) = beta * Es s k f :=
  Es_symm_mul s k (fun i _ _ => sAct_beta i) f

theorem Es_neg (s k : ℕ) (f : R) : Es s k (-f) = -Es s k f := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← Es_add, neg_add_cancel, Es_zero_right]

theorem Es_X (s k : ℕ) {j : ℕ} (h : j < s ∨ s + k < j) (f : R) :
    Es s k (X j * f) = X j * Es s k f :=
  Es_symm_mul s k (fun i _ _ => sAct_X_of_ne (by omega) (by omega)) f

theorem Es_succ' (s k : ℕ) (f : R) : Es s (k + 1) f = Es (s + 1) k (lascouxOp s f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Es, ih, Es, show s + 1 + k = s + (k + 1) by omega]

theorem lascouxOp_Es_comm (s k i : ℕ) (h : i + 2 ≤ s ∨ s + k + 1 ≤ i) (f : R) :
    lascouxOp i (Es s k f) = Es s k (lascouxOp i f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Es]
    rcases h with h | h
    · rw [lascouxOp_comm (by omega), ih (by omega)]
    · rw [← lascouxOp_comm (by omega), ih (by omega)]

/-- `p_i (p_{s+k-1} ⋯ p_s) = (p_{s+k-1} ⋯ p_s) p_{i+1}`. -/
theorem lascouxOp_Es (s k i : ℕ) (h1 : s ≤ i) (h2 : i + 1 < s + k) (f : R) :
    lascouxOp i (Es s k f) = Es s k (lascouxOp (i + 1) f) := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [Es]
    rcases Nat.lt_or_ge (i + 1) (s + k) with h | h
    · rw [lascouxOp_comm (by omega), ih h]
    · obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      obtain rfl : i = s + k := by omega
      simp only [Es]
      rw [show s + (k + 1) = s + k + 1 by omega, lascouxOp_braid,
        lascouxOp_Es_comm s k _ (by omega)]

theorem Es_Es (s j k : ℕ) (h : j < k) (f : R) :
    Es s j (Es s k f) = Es s k (Es (s + 1) j f) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [Es]
    rw [ih (by omega), lascouxOp_Es s k _ (by omega) (by omega),
      show s + 1 + j = s + j + 1 by omega]

theorem Es_absorb (s k : ℕ) (h : 0 < k) (f : R) : Es s k (lascouxOp s f) = Es s k f := by
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Es_succ', Es_succ', lascouxOp_idem]

theorem sh_Es (s k : ℕ) (f : R) : sh (Es s k f) = Es (s + 1) k (sh f) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Es]; rw [sh_lascouxOp, ih, show s + 1 + k = s + k + 1 by omega]
/-! ### Words in two letters

`false` stands for the multiplier `x_i`, `true` for the multiplier `1 + β x_i` together with a
string of operators that absorbs it. -/

/-- The operator attached to a word. -/
noncomputable def Zop : ℕ → List Bool → R → R
  | _, [], f => f
  | s, false :: W, f => X s * Zop (s + 1) W f
  | s, true :: W, f => Es s W.length ((1 + beta * X s) * Zop (s + 1) W f)

/-- All ways of changing one letter `false`, preceded only by `false`, into `true`. -/
def leads : List Bool → List (ℕ × List Bool)
  | [] => []
  | true :: _ => []
  | false :: W => (0, true :: W) :: (leads W).map fun q => (q.1 + 1, false :: q.2)

theorem leads_spec (W : List Bool) : ∀ q ∈ leads W,
    q.1 < W.length ∧ q.2.length = W.length ∧ true ∈ q.2 := by
  induction W with
  | nil => simp [leads]
  | cons b W ih =>
    cases b
    · intro q hq
      simp only [leads, List.mem_cons, List.mem_map] at hq
      rcases hq with rfl | ⟨q', h, rfl⟩
      · simp
      · obtain ⟨h1, h2, h3⟩ := ih q' h
        refine ⟨by simpa using h1, by simpa using h2, by simp [h3]⟩
    · simp [leads]

theorem Zop_symm_mul (W : List Bool) : ∀ (s : ℕ) {g : R}, (∀ i, s ≤ i → sAct i g = g) →
    ∀ f, Zop s W (g * f) = g * Zop s W f := by
  induction W with
  | nil => intros; rfl
  | cons b W ih =>
    intro s g h f
    cases b
    · simp only [Zop]; rw [ih (s + 1) fun i hi => h i (by omega)]; ring
    · simp only [Zop]
      rw [ih (s + 1) fun i hi => h i (by omega), ← Es_symm_mul s _ fun i hi _ => h i hi]
      congr 1; ring

theorem Zop_add (W : List Bool) : ∀ (s : ℕ) (f g : R),
    Zop s W (f + g) = Zop s W f + Zop s W g := by
  induction W with
  | nil => intros; rfl
  | cons b W ih =>
    intro s f g
    cases b
    · simp only [Zop]; rw [ih]; ring
    · simp only [Zop]; rw [ih, ← Es_add]; congr 1; ring

theorem Zop_zero (W : List Bool) (s : ℕ) : Zop s W 0 = 0 := by
  simpa using Zop_symm_mul W s (g := 0) (by simp) 0

theorem Zop_beta (W : List Bool) (s : ℕ) (f : R) : Zop s W (beta * f) = beta * Zop s W f :=
  Zop_symm_mul W s (fun i _ => sAct_beta i) f

theorem lascouxOp_Zop (W : List Bool) : ∀ (s i : ℕ), i + 2 ≤ s → ∀ f,
    lascouxOp i (Zop s W f) = Zop s W (lascouxOp i f) := by
  induction W with
  | nil => intros; rfl
  | cons b W ih =>
    intro s i h f
    cases b
    · simp only [Zop]; rw [lascouxOp_X_of_ne (by omega) (by omega), ih _ _ (by omega)]
    · simp only [Zop]
      rw [lascouxOp_Es_comm _ _ _ (by omega), lascouxOp_T_of_ne (by omega) (by omega),
        ih _ _ (by omega)]

theorem sh_Zop (W : List Bool) : ∀ (s : ℕ) (f : R), sh (Zop s W f) = Zop (s + 1) W (sh f) := by
  induction W with
  | nil => intros; rfl
  | cons b W ih =>
    intro s f
    cases b
    · simp only [Zop]; rw [map_mul, sh_X, ih]
    · simp only [Zop]
      rw [sh_Es, map_mul, map_add, map_one, map_mul, sh_beta, sh_X, ih]

theorem map_listSum {F : R → R} (h0 : F 0 = 0) (h1 : ∀ f g, F (f + g) = F f + F g)
    {ι : Type} (l : List ι) (f : ι → R) : F (l.map f).sum = (l.map fun q => F (f q)).sum := by
  induction l with
  | nil => simpa using h0
  | cons a l ih => simp [h1, ih]

theorem sum_congr' {ι : Type} (l : List ι) {f g : ι → R} (h : ∀ q ∈ l, f q = g q) :
    (l.map f).sum = (l.map g).sum := by
  rw [List.map_congr_left h]

theorem mul_listSum {ι : Type} (c : R) (l : List ι) (f : ι → R) :
    c * (l.map f).sum = (l.map fun q => c * f q).sum :=
  map_listSum (F := fun x => c * x) (mul_zero _) (fun _ _ => mul_add _ _ _) l f

theorem neg_listSum {ι : Type} (l : List ι) (f : ι → R) :
    -(l.map f).sum = (l.map fun q => -f q).sum :=
  map_listSum (F := fun x => -x) neg_zero (fun _ _ => neg_add _ _) l f

/-- Moving the operator of a word through a full string `p_{s+r-1} ⋯ p_s`. -/
theorem Zop_Es (W : List Bool) : ∀ (s : ℕ) (g : R), Zop s W (Es s W.length g) =
    Es s W.length (Zop (s + 1) W g) +
    (if true ∈ W then beta * Es s (W.length - 1) (X s * Zop (s + 1) W g) else 0) +
    ((leads W).map fun q => Es s q.1 (X s * Zop (s + 1) q.2 g)).sum := by
  induction W with
  | nil => intro s g; simp [Zop, Es, leads]
  | cons b W ih =>
    intro s g
    have hc : ∀ V, Zop (s + 1 + 1) V (lascouxOp s g) = lascouxOp s (Zop (s + 1 + 1) V g) :=
      fun V => (lascouxOp_Zop V _ _ (by omega) g).symm
    cases b
    · simp only [Zop, List.length_cons, leads, List.map_cons, List.map_map, List.sum_cons,
        Function.comp_def, Nat.add_sub_cancel, List.mem_cons, Bool.true_eq_false, false_or]
      rw [Es_succ', ih (s + 1) (lascouxOp s g)]
      simp only [hc]
      have e1 : X s * Es (s + 1) W.length (lascouxOp s (Zop (s + 1 + 1) W g)) =
          Es s (W.length + 1) (X (s + 1) * Zop (s + 1 + 1) W g) + Es s 0 (X s *
            Es (s + 1) W.length ((1 + beta * X (s + 1)) * Zop (s + 1 + 1) W g)) := by
        rw [← Es_X (s + 1) _ (by omega), X_mul_lascouxOp, Es_add, ← Es_succ', mul_assoc,
          Es_X (s + 1) _ (by omega)]
        rfl
      have e2 : X s * (if true ∈ W then beta * Es (s + 1) (W.length - 1)
            (X (s + 1) * lascouxOp s (Zop (s + 1 + 1) W g)) else 0) =
          if true ∈ W then beta * Es s W.length
            (X s * (X (s + 1) * Zop (s + 1 + 1) W g)) else 0 := by
        split_ifs with h
        · have hl : W.length - 1 + 1 = W.length := by
            have := List.length_pos_of_mem h; omega
          rw [mul_left_comm, ← Es_X (s + 1) _ (by omega), ← lascouxOp_XX, ← Es_succ', hl]
        · simp
      have e3 : X s * ((leads W).map fun q => Es (s + 1) q.1
            (X (s + 1) * lascouxOp s (Zop (s + 1 + 1) q.2 g))).sum =
          ((leads W).map fun q => Es s (q.1 + 1)
            (X s * (X (s + 1) * Zop (s + 1 + 1) q.2 g))).sum := by
        rw [mul_listSum]
        refine sum_congr' _ fun q _ => ?_
        rw [← Es_X (s + 1) _ (by omega), ← lascouxOp_XX, ← Es_succ']
      rw [mul_add, mul_add, e1, e2, e3]; ring
    · simp only [Zop, List.length_cons, leads, List.map_nil, List.sum_nil, add_zero,
        Nat.add_sub_cancel, List.mem_cons, true_or, ite_true]
      rw [Es_succ', ih (s + 1) (lascouxOp s g)]
      simp only [hc]
      have van : ∀ (j : ℕ) (V : List Bool), j < W.length →
          Es s W.length ((1 + beta * X s) * Es (s + 1) j
            (X (s + 1) * lascouxOp s (Zop (s + 1 + 1) V g))) = 0 := by
        intro j V hj
        rw [← Es_symm_mul (s + 1) j (g := 1 + beta * X s), M_mul_lascouxOp, ← Es_Es _ _ _ hj,
          sub_eq_add_neg, Es_add, Es_absorb _ _ (by omega), Es_neg, add_neg_cancel, Es_zero_right]
        intro i h1 h2
        rw [map_add, map_one, map_mul, sAct_beta, sAct_X_of_ne (by omega) (by omega)]
      have e1 : Es s W.length ((1 + beta * X s) * Es (s + 1) W.length
            (lascouxOp s (Zop (s + 1 + 1) W g))) =
          Es s (W.length + 1) (Es (s + 1) W.length
            ((1 + beta * X (s + 1)) * Zop (s + 1 + 1) W g)) +
          beta * Es s W.length (X s * Es (s + 1) W.length
            ((1 + beta * X (s + 1)) * Zop (s + 1 + 1) W g)) := by
        rw [← Es_symm_mul (s + 1) W.length (g := 1 + beta * X s), T_mul_lascouxOp, Es_add,
          ← Es_succ', Es_beta, Es_X (s + 1) _ (by omega), Es_add, Es_beta,
          Es_Es _ _ _ (Nat.lt_succ_self _)]
        intro i h1 h2
        rw [map_add, map_one, map_mul, sAct_beta, sAct_X_of_ne (by omega) (by omega)]
      have e2 : Es s W.length ((1 + beta * X s) * (if true ∈ W then beta * Es (s + 1)
            (W.length - 1) (X (s + 1) * lascouxOp s (Zop (s + 1 + 1) W g)) else 0)) = 0 := by
        split_ifs with h
        · have := List.length_pos_of_mem h
          rw [mul_left_comm, Es_beta, van _ _ (by omega), mul_zero]
        · rw [mul_zero, Es_zero_right]
      have e3 : Es s W.length ((1 + beta * X s) * ((leads W).map fun q => Es (s + 1) q.1
            (X (s + 1) * lascouxOp s (Zop (s + 1 + 1) q.2 g))).sum) = 0 := by
        rw [mul_listSum, map_listSum (Es_zero_right _ _) (Es_add _ _)]
        rw [sum_congr' (g := fun _ => 0) _ fun q hq => van _ _ (leads_spec W q hq).1]
        simp
      rw [mul_add, mul_add, Es_add, Es_add, e1, e2, e3]; ring

/-! ### Repeated largest entries -/

/-- Insert an entry `y` at position `r`. -/
noncomputable def al (y r : ℕ) (f : R) : R := Es 0 r (X 0 ^ y * sh f)

/-- Insert an entry `y + 1` at position `j`. -/
noncomputable def el (y j : ℕ) (f : R) : R := Es 0 j (X 0 ^ (y + 1) * sh f)

theorem al_add (y r : ℕ) (f g : R) : al y r (f + g) = al y r f + al y r g := by
  simp only [al, map_add, mul_add, Es_add]

theorem al_zero (y r : ℕ) : al y r 0 = 0 := by simp [al, Es_zero_right]

theorem al_beta (y r : ℕ) (f : R) : al y r (beta * f) = beta * al y r f := by
  simp only [al, map_mul, sh_beta]; rw [mul_left_comm, Es_beta]

theorem el_add (y r : ℕ) (f g : R) : el y r (f + g) = el y r f + el y r g := by
  simp only [el, map_add, mul_add, Es_add]

theorem el_zero (y r : ℕ) : el y r 0 = 0 := by simp [el, Es_zero_right]

theorem el_beta (y r : ℕ) (f : R) : el y r (beta * f) = beta * el y r f := by
  simp only [el, map_mul, sh_beta]; rw [mul_left_comm, Es_beta]

theorem sAct_X0_pow {i : ℕ} (h : 1 ≤ i) (y : ℕ) : sAct i (X 0 ^ y) = X 0 ^ y := by
  rw [map_pow, sAct_X_of_ne (by omega) (by omega)]

theorem al_el (y r j : ℕ) (h : j < r) (f : R) :
    al y r (el y j f) = -(beta * el y j (el y (r - 1) f)) := by
  obtain ⟨r, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have key : lascouxOp 0 (X 0 ^ y * (X 1 ^ (y + 1) * sh (sh f))) =
      -(beta * (X 0 ^ (y + 1) * (X 1 ^ (y + 1) * sh (sh f)))) := by
    have e : X 0 ^ y * (X 1 ^ (y + 1) * sh (sh f)) =
        X (0 + 1) * ((X 0 * X (0 + 1)) ^ y * sh (sh f)) := by
      rw [mul_pow, pow_succ, zero_add]; ring
    rw [e, lascouxOp_X_symm]
    · rw [mul_pow, pow_succ, pow_succ, zero_add]; ring
    · rw [map_mul, map_pow, map_mul, sAct_X_left, sAct_X_right, sAct_sh_sh, mul_comm (X (0 + 1))]
  simp only [al, el, Nat.add_sub_cancel]
  rw [sh_Es, map_mul, map_pow, sh_X, ← Es_symm_mul (0 + 1) j fun i hi _ => sAct_X0_pow hi y,
    ← Es_Es _ _ _ h, Es_succ', zero_add, key, Es_neg, Es_beta, Es_neg, Es_beta,
    Es_symm_mul 1 r fun i hi _ => sAct_X0_pow hi (y + 1), sh_Es, map_mul, map_pow, sh_X]

theorem Zop_al (W : List Bool) (y : ℕ) (f : R) : Zop 0 W (al y W.length f) =
    al y W.length (Zop 0 W f) +
    (if true ∈ W then beta * el y (W.length - 1) (Zop 0 W f) else 0) +
    ((leads W).map fun q => el y q.1 (Zop 0 q.2 f)).sum := by
  have h : ∀ V, Zop (0 + 1) V (X 0 ^ y * sh f) = X 0 ^ y * sh (Zop 0 V f) := fun V => by
    rw [Zop_symm_mul V (0 + 1) fun i hi => sAct_X0_pow hi y, sh_Zop]
  have h' : ∀ V, X 0 * (X 0 ^ y * sh (Zop 0 V f)) = X 0 ^ (y + 1) * sh (Zop 0 V f) := fun V => by
    rw [pow_succ]; ring
  simp only [al, el]
  rw [Zop_Es]
  simp only [h, h']

/-- The positive part of the expansion with a largest entry repeated `q` times. -/
noncomputable def KK (y : ℕ) (z : List Bool → R) : ℕ → List Bool → R
  | 0, W => z W
  | q + 1, W => (al y W.length)^[q + 1] (z W) +
      ((leads W).map fun p => el y p.1 (KK y z q p.2)).sum

theorem Zop_al_iter (y : ℕ) (f : R) (q : ℕ) : ∀ W : List Bool,
    Zop 0 W ((al y W.length)^[q + 1] f) = KK y (fun V => Zop 0 V f) (q + 1) W +
      (if true ∈ W then beta * el y (W.length - 1) (KK y (fun V => Zop 0 V f) q W) else 0) := by
  induction q with
  | zero =>
    intro W
    rw [Function.iterate_one, Zop_al]
    simp only [KK, zero_add, Function.iterate_one]
    ring
  | succ q ih =>
    intro W
    rw [Function.iterate_succ_apply', Zop_al, ih W]
    have e1 : ((leads W).map fun p => el y p.1 (Zop 0 p.2 ((al y W.length)^[q + 1] f))).sum =
        ((leads W).map fun p => el y p.1 (KK y (fun V => Zop 0 V f) (q + 1) p.2)).sum +
        ((leads W).map fun p => beta * el y p.1 (el y (W.length - 1)
          (KK y (fun V => Zop 0 V f) q p.2))).sum := by
      rw [← List.sum_map_add]
      refine sum_congr' _ fun p hp => ?_
      obtain ⟨-, h2, h3⟩ := leads_spec W p hp
      have := ih p.2
      rw [h2] at this
      rw [this, ite_eq_left h3, el_add, el_beta]
    have e2 : al y W.length (KK y (fun V => Zop 0 V f) (q + 1) W) =
        (al y W.length)^[q + 1 + 1] (Zop 0 W f) -
        ((leads W).map fun p => beta * el y p.1 (el y (W.length - 1)
          (KK y (fun V => Zop 0 V f) q p.2))).sum := by
      rw [KK, al_add, map_listSum (al_zero _ _) (al_add _ _),
        ← Function.iterate_succ_apply' (al y W.length), sub_eq_add_neg, neg_listSum]
      congr 1
      refine sum_congr' _ fun p hp => ?_
      rw [al_el _ _ _ (leads_spec W p hp).1]
    have e3 : KK y (fun V => Zop 0 V f) (q + 1 + 1) W =
        (al y W.length)^[q + 1 + 1] (Zop 0 W f) +
        ((leads W).map fun p => el y p.1 (KK y (fun V => Zop 0 V f) (q + 1) p.2)).sum := rfl
    rw [e1, al_add, e2, e3]
    split_ifs with h
    · have hl := List.length_pos_of_mem h
      rw [al_beta, al_el _ _ _ (by omega), el_add, el_beta]
      ring
    · rw [al_zero]; ring

/-! ### Compositions as functions -/

/-- Exchange the entries at `i` and `i + 1`. -/
def sw {A : Type} (i : ℕ) (b : ℕ → A) : ℕ → A := fun k => b (Equiv.swap i (i + 1) k)

/-- Put `y` in front of `b`. -/
def cons {A : Type} (y : A) (b : ℕ → A) : ℕ → A
  | 0 => y
  | k + 1 => b k

theorem sw_left {A : Type} (i : ℕ) (b : ℕ → A) : sw i b i = b (i + 1) := by simp [sw]
theorem sw_right {A : Type} (i : ℕ) (b : ℕ → A) : sw i b (i + 1) = b i := by simp [sw]
theorem sw_ne {A : Type} {i k : ℕ} (b : ℕ → A) (h1 : k ≠ i) (h2 : k ≠ i + 1) :
    sw i b k = b k := by simp [sw, Equiv.swap_apply_of_ne_of_ne h1 h2]
theorem sw_sw {A : Type} (i : ℕ) (b : ℕ → A) : sw i (sw i b) = b := by
  funext k; simp [sw]

theorem cons_sw {A : Type} (y : A) (i : ℕ) (b : ℕ → A) :
    cons y (sw i b) = sw (i + 1) (cons y b) := by
  funext k
  cases k with
  | zero => rw [sw_ne _ (by omega) (by omega)]; rfl
  | succ k =>
    rcases eq_or_ne k i with rfl | h1
    · rw [sw_left]; exact sw_left _ _
    · rcases eq_or_ne k (i + 1) with rfl | h2
      · rw [sw_right]; exact sw_right _ _
      · rw [sw_ne _ (by omega) (by omega)]; exact sw_ne _ h1 h2

theorem sw_eq_self {A : Type} {i : ℕ} {b : ℕ → A} (h : b i = b (i + 1)) : sw i b = b := by
  funext k
  rcases eq_or_ne k i with rfl | h1
  · rw [sw_left, h]
  · rcases eq_or_ne k (i + 1) with rfl | h2
    · rw [sw_right, h]
    · exact sw_ne _ h1 h2

theorem sum_swap_lt (n i : ℕ) (hi : i + 1 < n) (c : ℕ → ℕ) (h : c i < c (i + 1)) :
    ∑ k ∈ Finset.range n, k * sw i c k < ∑ k ∈ Finset.range n, k * c k := by
  have key : ∀ f : ℕ → ℕ, ∑ k ∈ Finset.range n, f k =
      f i + (f (i + 1) + ∑ k ∈ ((Finset.range n).erase i).erase (i + 1), f k) := by
    intro f
    rw [Finset.add_sum_erase _ f (by simp; omega), Finset.add_sum_erase _ f (by simp; omega)]
  rw [key, key (fun k => k * c k), sw_left, sw_right]
  have : ∑ k ∈ ((Finset.range n).erase i).erase (i + 1), k * sw i c k =
      ∑ k ∈ ((Finset.range n).erase i).erase (i + 1), k * c k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_erase] at hk
    rw [sw_ne _ hk.2.1 hk.1]
  rw [this]
  nlinarith

/-- Induction on the number of ascents: a property holds for `b` once it holds for all `sw i b`
with `b i < b (i + 1)`. -/
theorem asc_ind {A : Type} [LinearOrder A] (n : ℕ) {motive : (ℕ → A) → Prop}
    (h : ∀ b, (∀ i, i + 1 < n → b i < b (i + 1) → motive (sw i b)) → motive b) (b : ℕ → A) :
    motive b := by
  classical
  let rk : A → ℕ := fun x => ((Finset.range n).filter fun k => b k < x).card
  have hrk : ∀ x y, (∃ m < n, b m = x) → x < y → rk x < rk y := by
    rintro _ y ⟨m, hm, rfl⟩ hxy
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨m, by simp [hm, hxy], by simp⟩
    · intro k hk
      simp only [Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, hk.2.trans hxy⟩
  have main : ∀ (M : ℕ) (c : ℕ → A), (∀ k < n, ∃ m < n, b m = c k) →
      ∑ k ∈ Finset.range n, k * rk (c k) < M → motive c := by
    intro M
    induction M with
    | zero => intro c _ h0; omega
    | succ M ih =>
      intro c hc hM
      refine h c fun i hi hlt => ih _ ?_ ?_
      · intro k hk
        rcases eq_or_ne k i with rfl | h1
        · rw [sw_left]; exact hc _ hi
        · rcases eq_or_ne k (i + 1) with rfl | h2
          · rw [sw_right]; exact hc _ (by omega)
          · rw [sw_ne _ h1 h2]; exact hc _ hk
      · have := sum_swap_lt n i hi (fun k => rk (c k)) (hrk _ _ (hc i (by omega)) hlt)
        have e : ∀ k, sw i (fun k => rk (c k)) k = rk (sw i c k) := fun k => rfl
        simp only [e] at this
        omega
  exact main _ b (fun k hk => ⟨k, hk, rfl⟩) (Nat.lt_succ_self _)

/-- `b` vanishes from `n` on. -/
def FS {A : Type} [Zero A] (n : ℕ) (b : ℕ → A) : Prop := ∀ k, n ≤ k → b k = 0

theorem FS.sw {A : Type} [Zero A] {n i : ℕ} {b : ℕ → A} (h : FS n b) (hi : i + 1 < n) :
    FS n (sw i b) := fun k hk => by rw [sw_ne _ (by omega) (by omega)]; exact h k hk

theorem FS.cons {A : Type} [Zero A] {n : ℕ} {b : ℕ → A} (h : FS n b) (y : A) :
    FS (n + 1) (cons y b) := by
  intro k hk
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact h k (by omega)

open Classical in
/-- The finitely supported function with the values of `b` (zero if there is none). -/
noncomputable def toF (b : ℕ → ℕ) : ℕ →₀ ℕ :=
  if h : (Function.support b).Finite then Finsupp.ofSupportFinite b h else 0

theorem FS.finite {n : ℕ} {b : ℕ → ℕ} (h : FS n b) : (Function.support b).Finite :=
  (Set.finite_lt_nat n).subset fun k hk => by
    by_contra h'
    exact hk (h k (by simpa using h'))

theorem toF_apply {n : ℕ} {b : ℕ → ℕ} (h : FS n b) (k : ℕ) : toF b k = b k := by
  rw [toF, dite_eq_left h.finite]; rfl

theorem toF_sw {n i : ℕ} {b : ℕ → ℕ} (h : FS n b) (hi : i + 1 < n) :
    toF (sw i b) = (toF b).mapDomain (Equiv.swap i (i + 1)) := by
  ext k
  rw [toF_apply (h.sw hi), Finsupp.mapDomain_equiv_apply, toF_apply h]
  simp [sw]

section Lascoux
variable {L : (ℕ →₀ ℕ) → R} (hL : IsLascouxFamily L)
include hL

theorem L_sw {n i : ℕ} {b : ℕ → ℕ} (h : FS n b) (hi : i + 1 < n) (hd : b (i + 1) < b i) :
    L (toF (sw i b)) = lascouxOp i (L (toF b)) := by
  rw [toF_sw h hi, hL.step _ _ (by rwa [toF_apply h, toF_apply h])]

theorem L_sw' {n i : ℕ} {b : ℕ → ℕ} (h : FS n b) (hi : i + 1 < n) (hd : b i < b (i + 1)) :
    L (toF b) = lascouxOp i (L (toF (sw i b))) := by
  rw [← L_sw hL (h.sw hi) hi (by rwa [sw_left, sw_right]), sw_sw]

omit hL in
theorem antitone_of {n : ℕ} {b : ℕ → ℕ} (h : FS n b) (hd : ∀ i, i + 1 < n → b (i + 1) ≤ b i) :
    Antitone b := antitone_nat_of_succ_le fun i => by
  rcases Nat.lt_or_ge (i + 1) n with h1 | h1
  · exact hd i h1
  · rw [h _ h1]; exact Nat.zero_le _

theorem L_dom {n : ℕ} {b : ℕ → ℕ} (h : FS n b) (hd : Antitone b) :
    L (toF b) = monomial (toF b) 1 := by
  refine hL.dominant _ ?_
  intro i j hij
  rw [toF_apply h, toF_apply h]
  exact hd hij

omit hL in
theorem sAct_monomial {n i : ℕ} {b : ℕ → ℕ} (h : FS n b) (hi : i + 1 < n) (e : b i = b (i + 1)) :
    sAct i (monomial (toF b) 1) = monomial (toF b) 1 := by
  rw [sAct, rename_monomial, ← toF_sw h hi, sw_eq_self e]

theorem L_tie (n : ℕ) (b : ℕ → ℕ) : FS n b → ∀ i, i + 1 < n → b i = b (i + 1) →
    lascouxOp i (L (toF b)) = L (toF b) := by
  let M : (ℕ → ℕ) → Prop := fun b => FS n b → ∀ i, i + 1 < n → b i = b (i + 1) →
    lascouxOp i (L (toF b)) = L (toF b)
  suffices H : M b ∧ ∀ i, i + 1 < n → b i < b (i + 1) → M (sw i b) from H.1
  refine asc_ind n (motive := fun b => M b ∧ ∀ i, i + 1 < n → b i < b (i + 1) → M (sw i b)) ?_ b
  intro b ih
  refine ⟨?_, fun i hi h => (ih i hi h).1⟩
  intro hb i hi e
  by_cases hd : ∀ k, k + 1 < n → b (k + 1) ≤ b k
  · rw [L_dom hL hb (antitone_of hb hd)]
    exact lascouxOp_of_symm (sAct_monomial hb hi e)
  · push Not at hd
    obtain ⟨k, hk, hlt⟩ := hd
    have hb' := hb.sw hk
    obtain ⟨ih1, ih2⟩ := ih k hk hlt
    rw [L_sw' hL hb hk hlt]
    have hki : k ≠ i := by rintro rfl; omega
    rcases Nat.lt_trichotomy (k + 1) i with h | h | h
    · rw [← lascouxOp_comm (by omega), ih1 hb' i hi
        (by rw [sw_ne _ (by omega) (by omega), sw_ne _ (by omega) (by omega), e])]
    · subst h
      have h2 : sw k b (k + 1) < sw k b (k + 1 + 1) := by
        rw [sw_right, sw_ne _ (by omega) (by omega)]; omega
      have ih3 := ih2 (k + 1) hi h2 (hb'.sw hi) k hk (by
        rw [sw_ne _ (by omega) (by omega), sw_left, sw_left, sw_ne _ (by omega) (by omega), e])
      rw [L_sw' hL hb' hi h2, ← lascouxOp_braid, ih3]
    · rcases Nat.lt_or_ge (i + 1) k with h3 | h3
      · rw [lascouxOp_comm (by omega), ih1 hb' i hi
          (by rw [sw_ne _ (by omega) (by omega), sw_ne _ (by omega) (by omega), e])]
      · obtain rfl : k = i + 1 := by omega
        have h2 : sw (i + 1) b i < sw (i + 1) b (i + 1) := by
          rw [sw_left, sw_ne _ (by omega) (by omega)]; omega
        have ih3 := ih2 i hi h2 (hb'.sw hi) (i + 1) hk (by
          have e1 : sw i (sw (i + 1) b) (i + 1) = sw (i + 1) b i := sw_right _ _
          have e2 : sw (i + 1) b i = b i := sw_ne _ (by omega) (by omega)
          have e3 : sw i (sw (i + 1) b) (i + 1 + 1) = sw (i + 1) b (i + 1 + 1) :=
            sw_ne _ (by omega) (by omega)
          have e4 : sw (i + 1) b (i + 1 + 1) = b (i + 1) := sw_right _ _
          rw [e1, e2, e3, e4, e])
        rw [L_sw' hL hb' hi h2, lascouxOp_braid, ih3]

/-- The action of `p_i` on Lascoux polynomials. -/
theorem L_op {n i : ℕ} {b : ℕ → ℕ} (h : FS n b) (hi : i + 1 < n) (hd : b i ≤ b (i + 1)) :
    lascouxOp i (L (toF b)) = L (toF b) := by
  rcases hd.lt_or_eq with hd | hd
  · rw [L_sw' hL h hi hd, lascouxOp_idem]
  · exact L_tie hL n b h i hi hd

/-- A largest entry can be put in front. -/
theorem L_cons (n : ℕ) (b : ℕ → ℕ) : FS n b → ∀ y, (∀ k, b k ≤ y) →
    X 0 ^ y * sh (L (toF b)) = L (toF (cons y b)) := by
  refine asc_ind n (motive := fun b => FS n b → ∀ y, (∀ k, b k ≤ y) →
    X 0 ^ y * sh (L (toF b)) = L (toF (cons y b))) ?_ b
  intro b ih hb y hy
  by_cases hd : ∀ k, k + 1 < n → b (k + 1) ≤ b k
  · have ha := antitone_of hb hd
    rw [L_dom hL hb ha, L_dom hL (hb.cons y), sh, rename_monomial, X_pow_eq_monomial, monomial_mul_monomial,
      mul_one]
    · congr 2
      ext k
      rw [toF_apply (hb.cons y), Finsupp.add_apply]
      cases k with
      | zero =>
        rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
        simp [cons]
      | succ k =>
        have := Finsupp.mapDomain_apply' Set.univ (toF b) (Set.subset_univ _)
          (Nat.succ_injective.injOn) (Set.mem_univ k)
        rw [← Nat.succ_eq_add_one, this, toF_apply hb]
        simp [cons]
    · refine antitone_nat_of_succ_le fun i => ?_
      cases i with
      | zero => exact hy 0
      | succ i => exact ha (Nat.le_succ i)
  · push Not at hd
    obtain ⟨k, hk, hlt⟩ := hd
    have := ih k hk hlt (hb.sw hk) y fun j => hy _
    rw [L_sw' hL hb hk hlt, sh_lascouxOp,
      ← lascouxOp_symm_mul (sAct_X0_pow (by omega) y), this, cons_sw,
      ← L_sw' hL (hb.cons y) (i := k + 1) (by omega) hlt]

end Lascoux

/-! ### Affine families of exponents -/

/-- An affine function `N ↦ N γ + δ`, stored as `(γ, δ)` and ordered by its values for large `N`. -/
abbrev Gam : Type := ℤ ×ₗ ℤ

/-- The constant function `1`. -/
def one' : Gam := toLex (0, 1)

/-- The value at `N`. -/
def ev (N : ℕ) (g : Gam) : ℕ := ((N : ℤ) * (ofLex g).1 + (ofLex g).2).toNat

/-- The values at `N` of a family of compositions. -/
def evs (N : ℕ) (b : ℕ → Gam) : ℕ → ℕ := fun k => ev N (b k)

theorem ev_zero (N : ℕ) : ev N 0 = 0 := by simp [ev]

theorem ev_pos_aux {c d : ℤ} (h : 0 < c ∨ c = 0 ∧ 0 < d) :
    ∀ᶠ N : ℕ in Filter.atTop, 0 < (N : ℤ) * c + d := by
  rcases h with h | ⟨rfl, h⟩
  · filter_upwards [Filter.eventually_ge_atTop (d.natAbs + 1)] with N hN
    have h1 : (d.natAbs : ℤ) + 1 ≤ N := by exact_mod_cast hN
    have h2 : -d ≤ d.natAbs := by omega
    nlinarith
  · exact Filter.Eventually.of_forall fun N => by simpa using h

theorem gam_lt {x y : Gam} : x < y ↔ (ofLex x).1 < (ofLex y).1 ∨
    (ofLex x).1 = (ofLex y).1 ∧ (ofLex x).2 < (ofLex y).2 := Prod.Lex.lt_iff

theorem ev_lt' {x y : Gam} (h : x < y) : ∀ᶠ N : ℕ in Filter.atTop,
    (N : ℤ) * (ofLex x).1 + (ofLex x).2 < (N : ℤ) * (ofLex y).1 + (ofLex y).2 := by
  have : 0 < (ofLex y).1 - (ofLex x).1 ∨ (ofLex y).1 - (ofLex x).1 = 0 ∧
      0 < (ofLex y).2 - (ofLex x).2 := by
    rcases gam_lt.1 h with h | h <;> omega
  filter_upwards [ev_pos_aux this] with N hN
  linarith

theorem ev_nonneg {x : Gam} (h : 0 ≤ x) : ∀ᶠ N : ℕ in Filter.atTop,
    0 ≤ (N : ℤ) * (ofLex x).1 + (ofLex x).2 := by
  rcases h.lt_or_eq with h | rfl
  · filter_upwards [ev_lt' h] with N hN
    have : (N : ℤ) * (ofLex (0 : Gam)).1 + (ofLex (0 : Gam)).2 = 0 := by simp
    omega
  · exact Filter.Eventually.of_forall fun N => by simp

theorem ev_lt {x y : Gam} (h : x < y) (hx : 0 ≤ x) :
    ∀ᶠ N : ℕ in Filter.atTop, ev N x < ev N y := by
  filter_upwards [ev_lt' h, ev_nonneg hx] with N h1 h2
  unfold ev; omega

theorem ev_le {x y : Gam} (h : x ≤ y) : ∀ᶠ N : ℕ in Filter.atTop, ev N x ≤ ev N y := by
  rcases h.lt_or_eq with h | rfl
  · filter_upwards [ev_lt' h] with N h1
    unfold ev; omega
  · exact Filter.Eventually.of_forall fun N => le_rfl

theorem ev_add {x y : Gam} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ᶠ N : ℕ in Filter.atTop, ev N (x + y) = ev N x + ev N y := by
  filter_upwards [ev_nonneg hx, ev_nonneg hy] with N h1 h2
  have : (N : ℤ) * (ofLex (x + y)).1 + (ofLex (x + y)).2 =
      ((N : ℤ) * (ofLex x).1 + (ofLex x).2) + ((N : ℤ) * (ofLex y).1 + (ofLex y).2) := by
    rw [ofLex_add, Prod.fst_add, Prod.snd_add]; ring
  unfold ev; omega

theorem ev_one (N : ℕ) : ev N one' = 1 := by simp [ev, one']

theorem one_pos' : (0 : Gam) < one' := gam_lt.2 (Or.inr ⟨rfl, by simp [one']⟩)

theorem lt_succ' (x : Gam) : x < x + one' := lt_add_of_pos_right x one_pos'

theorem succ_le' {x y : Gam} (h : x < y) : x + one' ≤ y := by
  rw [← not_lt, gam_lt]
  rw [gam_lt] at h
  simp only [ofLex_add, Prod.fst_add, Prod.snd_add, one', ofLex_toLex]
  omega

theorem ev_succ {x : Gam} (hx : 0 ≤ x) :
    ∀ᶠ N : ℕ in Filter.atTop, ev N (x + one') = ev N x + 1 := by
  filter_upwards [ev_add hx one_pos'.le] with N h
  rw [h, ev_one]

/-- Finitely supported and nonnegative. -/
def Adm (b : ℕ → Gam) : Prop := (∃ n, FS n b) ∧ ∀ k, 0 ≤ b k

theorem FS.mono {A : Type} [Zero A] {n m : ℕ} {b : ℕ → A} (h : FS n b) (hm : n ≤ m) : FS m b :=
  fun k hk => h k (hm.trans hk)

theorem FS.evs {n : ℕ} {b : ℕ → Gam} (h : FS n b) (N : ℕ) : FS n (evs N b) := fun k hk => by
  rw [Swarm.evs, h k hk, ev_zero]

theorem Adm.sw {b : ℕ → Gam} (h : Adm b) (i : ℕ) : Adm (sw i b) := by
  obtain ⟨⟨n, hn⟩, h0⟩ := h
  exact ⟨⟨max n (i + 2), (hn.mono (le_max_left _ _)).sw (by omega)⟩, fun k => h0 _⟩

theorem Adm.cons {b : ℕ → Gam} (h : Adm b) {y : Gam} (hy : 0 ≤ y) : Adm (cons y b) := by
  obtain ⟨⟨n, hn⟩, h0⟩ := h
  refine ⟨⟨n + 1, hn.cons y⟩, fun k => ?_⟩
  cases k with
  | zero => exact hy
  | succ k => exact h0 k

theorem Adm.evs_le {b : ℕ → Gam} (h : Adm b) {y : Gam} (hy : ∀ k, b k ≤ y) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ k, evs N b k ≤ ev N y := by
  obtain ⟨⟨n, hn⟩, h0⟩ := h
  have : ∀ᶠ N : ℕ in Filter.atTop, ∀ k ∈ Set.Iio n, ev N (b k) ≤ ev N y :=
    (Filter.eventually_all_finite (Set.finite_Iio n)).2 fun k _ => ev_le (hy k)
  filter_upwards [this] with N hN k
  rcases Nat.lt_or_ge k n with h | h
  · exact hN k h
  · rw [hn.evs N k h]; exact Nat.zero_le _

theorem exists_max {b : ℕ → Gam} (h : Adm b) : ∃ m, (∀ k, b k ≤ b m) := by
  obtain ⟨⟨n, hn⟩, h0⟩ := h
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image (Finset.range (n + 1)) b ⟨n, by simp⟩
  refine ⟨m, fun k => ?_⟩
  rcases Nat.lt_or_ge k n with h | h
  · exact hm k (by simp; omega)
  · rw [hn k h]; exact h0 m

section Fam
variable (L : (ℕ →₀ ℕ) → R)

/-- The family of Lascoux polynomials attached to a family of compositions. -/
noncomputable def La (b : ℕ → Gam) : ℕ → R := fun N => L (toF (evs N b))

/-- Sequences that are eventually zero or eventually `β^e L_b` for a fixed family `b` with `C`. -/
def Gen (C : (ℕ → Gam) → Prop) : Set (ℕ → R) :=
  {f | (∀ᶠ N in Filter.atTop, f N = 0) ∨
    ∃ b e, Adm b ∧ C b ∧ ∀ᶠ N in Filter.atTop, f N = beta ^ e * La L b N}

/-- Positive combinations. -/
noncomputable def Sm (C : (ℕ → Gam) → Prop) : AddSubmonoid (ℕ → R) := AddSubmonoid.closure (Gen L C)

variable {L}

theorem Sm_zero {C : (ℕ → Gam) → Prop} : (fun _ => 0) ∈ Sm L C := zero_mem (Sm L C)

theorem Sm_congr {C : (ℕ → Gam) → Prop} {f g : ℕ → R} (hf : f ∈ Sm L C)
    (h : ∀ᶠ N in Filter.atTop, g N = f N) : g ∈ Sm L C := by
  have : g = f + (g - f) := by abel
  rw [this]
  refine add_mem hf (AddSubmonoid.subset_closure (Or.inl ?_))
  filter_upwards [h] with N hN
  simp [hN]

theorem Sm_La {C : (ℕ → Gam) → Prop} {b : ℕ → Gam} (hb : Adm b) (hC : C b) :
    La L b ∈ Sm L C :=
  AddSubmonoid.subset_closure (Or.inr ⟨b, 0, hb, hC, Filter.Eventually.of_forall fun N => by simp⟩)

theorem Sm_mono {C C' : (ℕ → Gam) → Prop} (h : ∀ b, C b → C' b) : Sm L C ≤ Sm L C' := by
  refine AddSubmonoid.closure_mono ?_
  rintro f (hf | ⟨b, e, h1, h2, h3⟩)
  · exact Or.inl hf
  · exact Or.inr ⟨b, e, h1, h _ h2, h3⟩

theorem Sm_beta_pow {C : (ℕ → Gam) → Prop} {f : ℕ → R} (hf : f ∈ Sm L C) (e : ℕ) :
    (fun N => beta ^ e * f N) ∈ Sm L C := by
  induction hf using AddSubmonoid.closure_induction with
  | mem f hf =>
    refine AddSubmonoid.subset_closure ?_
    rcases hf with hf | ⟨b, e', h1, h2, h3⟩
    · left; filter_upwards [hf] with N hN; rw [hN, mul_zero]
    · refine Or.inr ⟨b, e + e', h1, h2, ?_⟩
      filter_upwards [h3] with N hN
      rw [hN, pow_add, mul_assoc]
  | zero => simpa only [Pi.zero_apply, mul_zero] using Sm_zero
  | add f g _ _ hf hg =>
    have : (fun N => beta ^ e * (f + g) N) = (fun N => beta ^ e * f N) + fun N => beta ^ e * g N := by
      funext N; simp [mul_add]
    rw [this]; exact add_mem hf hg

theorem Sm_beta {C : (ℕ → Gam) → Prop} {f : ℕ → R} (hf : f ∈ Sm L C) :
    (fun N => beta * f N) ∈ Sm L C := by simpa using Sm_beta_pow hf 1

/-- An additive operator maps positive combinations to positive combinations as soon as it does
so for single Lascoux polynomials. -/
theorem Sm_map {C C' : (ℕ → Gam) → Prop} (F : ℕ → R → R) (h0 : ∀ N, F N 0 = 0)
    (hadd : ∀ N f g, F N (f + g) = F N f + F N g) (hb : ∀ N f, F N (beta * f) = beta * F N f)
    (h : ∀ b, Adm b → C b → (fun N => F N (La L b N)) ∈ Sm L C') {f : ℕ → R} (hf : f ∈ Sm L C) :
    (fun N => F N (f N)) ∈ Sm L C' := by
  have hbp : ∀ N e f, F N (beta ^ e * f) = beta ^ e * F N f := by
    intro N e f
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ', mul_assoc, hb, ih, mul_assoc]
  induction hf using AddSubmonoid.closure_induction with
  | mem f hf =>
    rcases hf with hf | ⟨b, e, h1, h2, h3⟩
    · refine AddSubmonoid.subset_closure (Or.inl ?_)
      filter_upwards [hf] with N hN; rw [hN, h0]
    · refine Sm_congr (Sm_beta_pow (h b h1 h2) e) ?_
      filter_upwards [h3] with N hN
      rw [hN, hbp]
  | zero => simpa only [Pi.zero_apply, h0] using Sm_zero
  | add f g _ _ hf hg =>
    have : (fun N => F N ((f + g) N)) = (fun N => F N (f N)) + fun N => F N (g N) := by
      funext N; simp [hadd]
    rw [this]; exact add_mem hf hg

theorem Sm_listSum {C : (ℕ → Gam) → Prop} {ι : Type} (l : List ι) (f : ℕ → ι → R)
    (h : ∀ q ∈ l, (fun N => f N q) ∈ Sm L C) : (fun N => (l.map (f N)).sum) ∈ Sm L C := by
  induction l with
  | nil => simpa only [List.map_nil, List.sum_nil] using Sm_zero
  | cons a l ih =>
    have : (fun N => ((a :: l).map (f N)).sum) = (fun N => f N a) + fun N => (l.map (f N)).sum := by
      funext N; simp
    rw [this]
    exact add_mem (h a (by simp)) (ih fun q hq => h q (by simp [hq]))

variable (hL : IsLascouxFamily L)
include hL

/-- The effect of `p_i` on indices. -/
noncomputable def opb (i : ℕ) (b : ℕ → Gam) : ℕ → Gam := if b (i + 1) < b i then sw i b else b

omit hL in
theorem Adm.opb {b : ℕ → Gam} (h : Adm b) (i : ℕ) : Adm (opb i b) := by
  unfold Swarm.opb; split_ifs
  · exact h.sw i
  · exact h

theorem La_op {b : ℕ → Gam} (h : Adm b) (i : ℕ) :
    ∀ᶠ N in Filter.atTop, lascouxOp i (La L b N) = La L (opb i b) N := by
  obtain ⟨⟨n, hn⟩, h0⟩ := h
  have hn' : FS (max n (i + 2)) b := hn.mono (le_max_left _ _)
  unfold opb
  split_ifs with hd
  · filter_upwards [ev_lt hd (h0 _)] with N hN
    exact (L_sw hL (hn'.evs N) (by omega) hN).symm
  · filter_upwards [ev_le (not_lt.1 hd)] with N hN
    exact L_op hL (hn'.evs N) (by omega) hN

theorem La_cons {b : ℕ → Gam} (h : Adm b) {y : Gam} (hy : ∀ k, b k ≤ y) :
    ∀ᶠ N in Filter.atTop, X 0 ^ ev N y * sh (La L b N) = La L (cons y b) N := by
  have h' := h
  obtain ⟨⟨n, hn⟩, h0⟩ := h
  filter_upwards [h'.evs_le hy] with N hN
  have : evs N (cons y b) = cons (ev N y) (evs N b) := by
    funext k; cases k <;> rfl
  rw [La, La, this]
  exact L_cons hL n _ (hn.evs N) _ hN

/-- The effect of `Es 0 j` on indices. -/
noncomputable def Esb : ℕ → (ℕ → Gam) → ℕ → Gam
  | 0, b => b
  | j + 1, b => opb j (Esb j b)

omit hL in
theorem Adm.Esb {b : ℕ → Gam} (h : Adm b) (j : ℕ) : Adm (Esb j b) := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih.opb j

theorem La_Es {b : ℕ → Gam} (h : Adm b) (j : ℕ) :
    ∀ᶠ N in Filter.atTop, Es 0 j (La L b N) = La L (Esb j b) N := by
  induction j with
  | zero => exact Filter.Eventually.of_forall fun N => rfl
  | succ j ih =>
    filter_upwards [ih, La_op hL (h.Esb j) j] with N h1 h2
    rw [Es, h1, zero_add, h2, Esb]

omit hL in
theorem Esb_le {b : ℕ → Gam} {y : Gam} (h : ∀ k, b k ≤ y) (j : ℕ) : ∀ k, Esb j b k ≤ y := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro k
    unfold Esb opb; split_ifs
    · exact ih _
    · exact ih _

omit hL in
theorem Esb_top {b : ℕ → Gam} {y : Gam} (h0 : b 0 = y) (j : ℕ) : ∃ k ≤ j, Esb j b k = y := by
  induction j with
  | zero => exact ⟨0, le_rfl, h0⟩
  | succ j ih =>
    obtain ⟨k, hk, hy⟩ := ih
    unfold Esb opb; split_ifs
    · rcases eq_or_ne k j with rfl | hkj
      · exact ⟨k + 1, le_rfl, by rw [sw_right, hy]⟩
      · exact ⟨k, by omega, by rw [sw_ne _ hkj (by omega), hy]⟩
    · exact ⟨k, by omega, hy⟩

/-- All entries are at most `y`. -/
def LeC (y : Gam) (b : ℕ → Gam) : Prop := ∀ k, b k ≤ y

/-- All entries are at most `y + 1`, and `y + 1` occurs among the first `r` if at all. -/
def TopC (r : ℕ) (y : Gam) (b : ℕ → Gam) : Prop :=
  (∀ k, b k ≤ y + one') ∧ ((∀ k, b k ≤ y) ∨ ∃ k < r, b k = y + one')

omit hL in
theorem LeC.top {y : Gam} {b : ℕ → Gam} (h : LeC y b) (r : ℕ) : TopC r y b :=
  ⟨fun k => (h k).trans (lt_succ' y).le, Or.inl h⟩

omit hL in
theorem TopC.le {y z : Gam} {b : ℕ → Gam} {r : ℕ} (h : TopC r y b) (hyz : y < z) : LeC z b :=
  fun k => (h.1 k).trans (succ_le' hyz)

omit hL in
theorem TopC.mono {y z : Gam} {b : ℕ → Gam} {r : ℕ} (h : TopC r y b) (hyz : y ≤ z) :
    TopC r z b := by
  rcases hyz.lt_or_eq with h1 | rfl
  · exact (h.le h1).top r
  · exact h

omit hL in
theorem ne_nil_of_Adm {b : ℕ → Gam} (h : Adm b) {y : Gam} (hy : ∀ k, b k ≤ y) : 0 ≤ y :=
  (h.2 0).trans (hy 0)

/-- Inserting an entry `y` that is at least as large as everything else. -/
theorem Sm_al {y : Gam} (r : ℕ) {f : ℕ → R} (hf : f ∈ Sm L (LeC y)) :
    (fun N => al (ev N y) r (f N)) ∈ Sm L (LeC y) := by
  refine Sm_map (fun N => al (ev N y) r) (fun _ => al_zero _ _) (fun _ => al_add _ _)
    (fun _ => al_beta _ _) ?_ hf
  intro b hb hC
  have h1 : Adm (cons y b) := hb.cons (ne_nil_of_Adm hb hC)
  refine Sm_congr (Sm_La (h1.Esb r) (Esb_le (y := y) ?_ r)) ?_
  · intro k; cases k with
    | zero => exact le_rfl
    | succ k => exact hC k
  · filter_upwards [La_cons hL hb hC, La_Es hL h1 r] with N h2 h3
    rw [al, h2, h3]

theorem Sm_el' {y : Gam} {r j : ℕ} (hj : j < r) {b : ℕ → Gam} (hb : Adm b)
    (hC : ∀ k, b k ≤ y + one') (hy : 0 ≤ y) :
    (fun N => el (ev N y) j (La L b N)) ∈ Sm L (TopC r y) := by
  have h1 : Adm (cons (y + one') b) := hb.cons (hy.trans (lt_succ' y).le)
  have h2 : ∀ k, cons (y + one') b k ≤ y + one' := by
    intro k; cases k with
    | zero => exact le_rfl
    | succ k => exact hC k
  obtain ⟨k, hk, he⟩ := Esb_top (b := cons (y + one') b) (y := y + one') rfl j
  refine Sm_congr (Sm_La (h1.Esb j) ⟨Esb_le h2 j, Or.inr ⟨k, by omega, he⟩⟩) ?_
  filter_upwards [La_cons hL hb hC, La_Es hL h1 j, ev_succ hy] with N h2 h3 h4
  rw [el, ← h4, h2, h3]

/-- Inserting an entry `y + 1`, all others being at most `y + 1`. -/
theorem Sm_el {y : Gam} {r j : ℕ} (hj : j < r) (hy : 0 ≤ y) {f : ℕ → R}
    (hf : f ∈ Sm L (TopC r y)) : (fun N => el (ev N y) j (f N)) ∈ Sm L (TopC r y) :=
  Sm_map (fun N => el (ev N y) j) (fun _ => el_zero _ _) (fun _ => el_add _ _)
    (fun _ => el_beta _ _) (fun _ hb hC => Sm_el' hL hj hb hC.1 hy) hf

/-- Remove the entry at position `i`. -/
def rem (i : ℕ) (b : ℕ → Gam) : ℕ → Gam := fun k => if k < i then b k else b (k + 1)

omit hL in
theorem Adm.rem {b : ℕ → Gam} (h : Adm b) (i : ℕ) : Adm (rem i b) := by
  obtain ⟨⟨n, hn⟩, h0⟩ := h
  refine ⟨⟨max n i, fun k hk => ?_⟩, fun k => ?_⟩
  · unfold Swarm.rem; rw [ite_eq_right (by omega)]; exact hn _ (by omega)
  · unfold Swarm.rem; split_ifs <;> exact h0 _

omit hL in
theorem rem_le {b : ℕ → Gam} {y : Gam} (h : ∀ k, b k ≤ y) (i : ℕ) : ∀ k, rem i b k ≤ y := by
  intro k; unfold rem; split_ifs <;> exact h _

/-- Taking out the first occurrence of the largest entry. -/
theorem La_first {y : Gam} (i : ℕ) : ∀ {b : ℕ → Gam}, Adm b → (∀ k, b k ≤ y) → b i = y →
    (∀ k < i, b k < y) →
    ∀ᶠ N in Filter.atTop, La L b N = al (ev N y) i (La L (rem i b) N) := by
  induction i with
  | zero =>
    intro b hb hy h0 _
    have e : cons y (rem 0 b) = b := by
      funext k; cases k with
      | zero => exact h0.symm
      | succ k => simp [cons, rem]
    filter_upwards [La_cons hL (hb.rem 0) (rem_le hy 0)] with N hN
    rw [al, Es, hN, e]
  | succ i ih =>
    intro b hb hy h0 hlt
    have h1 : sw i b (i + 1) < sw i b i := by
      rw [sw_left, sw_right, h0]; exact hlt i (by omega)
    have e : rem i (sw i b) = rem (i + 1) b := by
      funext k
      unfold rem
      rcases Nat.lt_trichotomy k i with h | rfl | h
      · rw [ite_eq_left h, ite_eq_left (by omega), sw_ne _ (by omega) (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), sw_right]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), sw_ne _ (by omega) (by omega)]
    have h2 := ih (hb.sw i) (fun k => hy _) (by rw [sw_left, h0]) (fun k hk => by
      rw [sw_ne _ (by omega) (by omega)]; exact hlt k (by omega))
    filter_upwards [h2, La_op hL (hb.sw i) i] with N h3 h4
    rw [opb, ite_eq_left h1, sw_sw, h3, e] at h4
    rw [← h4, al, al, Es, zero_add]

/-! ### Positivity of the operators attached to words -/

omit hL in
theorem el_el (y r i : ℕ) (h : i < r) (f : R) :
    el y r (el y i f) = el y i (el y (r - 1) f) := by
  obtain ⟨r, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have key : lascouxOp 0 (X 0 ^ (y + 1) * (X 1 ^ (y + 1) * sh (sh f))) =
      X 0 ^ (y + 1) * (X 1 ^ (y + 1) * sh (sh f)) := by
    refine lascouxOp_of_symm ?_
    have e : X 0 ^ (y + 1) * (X 1 ^ (y + 1) * sh (sh f)) =
        (X 0 * X (0 + 1)) ^ (y + 1) * sh (sh f) := by rw [mul_pow, zero_add]; ring
    rw [e, map_mul, map_pow, map_mul, sAct_X_left, sAct_X_right, sAct_sh_sh, mul_comm (X (0 + 1))]
  simp only [el, Nat.add_sub_cancel]
  rw [sh_Es, map_mul, map_pow, sh_X,
    ← Es_symm_mul (0 + 1) i fun i hi _ => sAct_X0_pow hi (y + 1),
    ← Es_Es _ _ _ h, Es_succ', zero_add, key,
    Es_symm_mul 1 r fun i hi _ => sAct_X0_pow hi (y + 1), sh_Es, map_mul, map_pow, sh_X]

omit hL in
theorem Zop_one (V : List Bool) (y : ℕ) (f : R) :
    Zop (0 + 1) V (X 0 ^ y * sh f) = X 0 ^ y * sh (Zop 0 V f) := by
  rw [Zop_symm_mul V (0 + 1) fun i hi => sAct_X0_pow hi y, sh_Zop]

omit hL in
theorem TopC.succ {y : Gam} {b : ℕ → Gam} {r : ℕ} (h : TopC r y b) : TopC (r + 1) y b :=
  ⟨h.1, h.2.imp id fun ⟨k, hk, e⟩ => ⟨k, by omega, e⟩⟩

/-- The largest entry is in front. -/
theorem ZPos_front (r : ℕ) (b : ℕ → Gam) (hb : Adm b) (hm : ∀ k, b k ≤ b 0)
    (ih : ∀ V : List Bool, V.length = r →
      (fun N => Zop 0 V (La L (rem 0 b) N)) ∈ Sm L (TopC r (b 0)))
    (W : List Bool) (hW : W.length = r + 1) :
    (fun N => Zop 0 W (La L b N)) ∈ Sm L (TopC (r + 1) (b 0)) := by
  have hy : 0 ≤ b 0 := hb.2 0
  have h1 := La_first hL 0 hb hm rfl (by omega)
  match W, hW with
  | c :: V, hW =>
    have hV : V.length = r := by simpa using hW
    have ih' := ih V hV
    cases c
    · refine Sm_congr (Sm_el hL (r := r + 1) (j := 0) (by omega) hy
        (Sm_mono (fun b h => h.succ) ih')) ?_
      filter_upwards [h1] with N hN
      rw [hN]
      simp only [al, el, Es, Zop]
      rw [Zop_one, pow_succ]; ring
    · have h2 : ∀ N, Zop 0 (true :: V) (al (ev N (b 0)) 0 (La L (rem 0 b) N)) =
          al (ev N (b 0)) r (Zop 0 V (La L (rem 0 b) N)) +
          beta * el (ev N (b 0)) r (Zop 0 V (La L (rem 0 b) N)) := by
        intro N
        simp only [al, el, Zop]
        rw [hV, ← Es_beta, ← Es_add]
        congr 1
        rw [Es, Zop_one, pow_succ]; ring
      refine Sm_congr (Sm_map (fun N f => al (ev N (b 0)) r f + beta * el (ev N (b 0)) r f)
        ?_ ?_ ?_ ?_ ih') ?_
      · intro N; simp only [al_zero, el_zero, mul_zero, add_zero]
      · intro N f g; simp only [al_add, el_add]; ring
      · intro N f; simp only [al_beta, el_beta]; ring
      · intro c hc hC
        by_cases hle : ∀ k, c k ≤ b 0
        · refine add_mem (Sm_mono (fun b h => h.top _) (Sm_al hL r (Sm_La hc hle))) ?_
          exact Sm_beta (Sm_el' hL (by omega) hc hC.1 hy)
        · have hex : ∃ k, k < r ∧ c k = b 0 + one' := hC.2.resolve_left hle
          classical
          obtain ⟨hi, he⟩ := Nat.find_spec hex
          have hmin : ∀ k < Nat.find hex, c k < b 0 + one' := fun k hk =>
            lt_of_le_of_ne (hC.1 k) fun e => Nat.find_min hex hk ⟨by omega, e⟩
          generalize Nat.find hex = i at hi he hmin
          refine Sm_congr Sm_zero ?_
          filter_upwards [La_first hL i hc hC.1 he hmin, ev_succ hy] with N h3 h4
          have h5 : ∀ g, al (ev N (b 0) + 1) i g = el (ev N (b 0)) i g := fun g => rfl
          rw [h3, h4, h5, al_el _ _ _ hi, el_el _ _ _ hi]; ring
      · filter_upwards [h1] with N hN
        rw [hN, h2]

/-- Remove `t` entries from position `r` on. -/
def remt (r t : ℕ) (b : ℕ → Gam) : ℕ → Gam := fun k => if k < r then b k else b (k + t)

omit hL in
theorem Adm.remt {b : ℕ → Gam} (h : Adm b) (r t : ℕ) : Adm (remt r t b) := by
  obtain ⟨⟨n, hn⟩, h0⟩ := h
  refine ⟨⟨max n r, fun k hk => ?_⟩, fun k => ?_⟩
  · unfold Swarm.remt; rw [ite_eq_right (by omega)]; exact hn _ (by omega)
  · unfold Swarm.remt; split_ifs <;> exact h0 _

theorem La_iter {b : ℕ → Gam} (hb : Adm b) {y : Gam} (r : ℕ) (hy : ∀ k, b k ≤ y)
    (hlt : ∀ k < r, b k < y) (t : ℕ) : (∀ s < t, b (r + s) = y) →
    ∀ᶠ N in Filter.atTop, La L b N = (al (ev N y) r)^[t] (La L (remt r t b) N) := by
  induction t with
  | zero =>
    intro _
    have : remt r 0 b = b := by funext k; simp [remt]
    rw [this]; exact Filter.Eventually.of_forall fun N => rfl
  | succ t ih =>
    intro h
    have e : rem r (remt r t b) = remt r (t + 1) b := by
      funext k
      unfold rem remt
      split_ifs <;> first | rfl | omega | (congr 1; omega)
    have h1 := La_first hL r (hb.remt r t) (y := y)
      (fun k => by unfold remt; split_ifs <;> exact hy _)
      (by unfold remt; rw [ite_eq_right (by omega)]; exact h t (by omega))
      (fun k hk => by unfold remt; rw [ite_eq_left hk]; exact hlt k hk)
    filter_upwards [ih fun s hs => h s (by omega), h1] with N h2 h3
    rw [h2, h3, e, Function.iterate_succ_apply]

/-- The main positivity statement: all operators attached to words of length `r` are positive on
Lascoux polynomials whose index is weakly decreasing before and after position `r`. -/
theorem ZPos (r : ℕ) : ∀ (n : ℕ) (b : ℕ → Gam), Adm b → FS n b →
    (∀ i, i + 1 < r → b (i + 1) ≤ b i) → (∀ i, r ≤ i → b (i + 1) ≤ b i) →
    ∀ M, (∀ k, b k ≤ M) → ∀ W : List Bool, W.length = r →
    (fun N => Zop 0 W (La L b N)) ∈ Sm L (TopC r M) := by
  induction r with
  | zero =>
    intro n b hb _ _ _ M hM W hW
    obtain rfl := List.eq_nil_of_length_eq_zero hW
    exact Sm_La hb (LeC.top hM 0)
  | succ r ihr =>
    have front : ∀ (n : ℕ) (b : ℕ → Gam), Adm b → FS n b →
        (∀ i, i + 1 < r + 1 → b (i + 1) ≤ b i) → (∀ i, r + 1 ≤ i → b (i + 1) ≤ b i) →
        b (r + 1) ≤ b 0 → ∀ M, (∀ k, b k ≤ M) → ∀ W : List Bool, W.length = r + 1 →
        (fun N => Zop 0 W (La L b N)) ∈ Sm L (TopC (r + 1) M) := by
      intro n b hb hn h1 h2 h3 M hM W hW
      have hm : ∀ k, b k ≤ b 0 := by
        intro k
        induction k with
        | zero => exact le_rfl
        | succ k ih =>
          rcases Nat.lt_trichotomy k r with h | rfl | h
          · exact (h1 k (by omega)).trans ih
          · exact h3
          · exact (h2 k (by omega)).trans ih
      refine Sm_mono (fun c hc => hc.mono (hM 0)) (ZPos_front hL r b hb hm ?_ W hW)
      refine ihr n (rem 0 b) (hb.rem 0) (fun k hk => ?_) ?_ ?_ (b 0) (rem_le hm 0)
      · exact hn (k + 1) (by omega)
      · intro i hi; exact h1 (i + 1) (by omega)
      · intro i hi; exact h2 (i + 1) (by omega)
    intro n
    induction n with
    | zero =>
      intro b hb hn h1 h2 M hM W hW
      exact front 0 b hb hn h1 h2 (by rw [hn _ (Nat.zero_le _), hn _ (Nat.zero_le _)]) M hM W hW
    | succ n ihn =>
      intro b hb hn h1 h2 M hM W hW
      by_cases h3 : b (r + 1) ≤ b 0
      · exact front (n + 1) b hb hn h1 h2 h3 M hM W hW
      rw [not_le] at h3
      have hpos : 0 < b (r + 1) := (hb.2 0).trans_lt h3
      have hrn : r + 1 < n + 1 := by
        by_contra h; rw [hn _ (by omega)] at hpos; exact lt_irrefl _ hpos
      have hA : ∀ k, k < r + 1 → b k ≤ b 0 := by
        intro k
        induction k with
        | zero => exact fun _ => le_rfl
        | succ k ih => intro hk; exact (h1 k hk).trans (ih (by omega))
      have hB : ∀ s t, b (r + 1 + (s + t)) ≤ b (r + 1 + s) := by
        intro s t
        induction t with
        | zero => exact le_rfl
        | succ t ih => exact (h2 (r + 1 + (s + t)) (by omega)).trans ih
      have hy : ∀ k, b k ≤ b (r + 1) := by
        intro k
        rcases Nat.lt_or_ge k (r + 1) with h | h
        · exact (hA k h).trans h3.le
        · have := hB 0 (k - (r + 1))
          rwa [show r + 1 + (0 + (k - (r + 1))) = k by omega, add_zero] at this
      have hex : ∃ t, b (r + 1 + t) < b (r + 1) := ⟨n, by rw [hn _ (by omega)]; exact hpos⟩
      classical
      obtain ⟨q, hq⟩ : ∃ q, Nat.find hex = q + 1 := by
        refine ⟨Nat.find hex - 1, ?_⟩
        have : Nat.find hex ≠ 0 := by
          intro h
          have := Nat.find_spec hex
          rw [h] at this
          exact lt_irrefl _ this
        omega
      have hq1 := Nat.find_spec hex
      have hq2 : ∀ s < q + 1, b (r + 1 + s) = b (r + 1) := fun s hs =>
        le_antisymm (hy _) (not_lt.1 (Nat.find_min hex (by omega)))
      rw [hq] at hq1
      generalize hY : b (r + 1) = y at *
      have hyM : y ≤ M := hY ▸ hM (r + 1)
      have hXa : Adm (remt (r + 1) (q + 1) b) := hb.remt _ _
      have hXlt : ∀ k, remt (r + 1) (q + 1) b k < y := by
        intro k; unfold remt; split_ifs with h
        · exact (hA k h).trans_lt h3
        · refine lt_of_le_of_lt ?_ hq1
          have := hB (q + 1) (k - (r + 1))
          rwa [show r + 1 + (q + 1 + (k - (r + 1))) = k + (q + 1) by omega] at this
      have hiter := La_iter hL hb (r + 1) hy (fun k hk => (hA k hk).trans_lt h3) (q + 1) hq2
      obtain ⟨m, hm⟩ := exists_max hXa
      have hz : ∀ V : List Bool, V.length = r + 1 →
          (fun N => Zop 0 V (La L (remt (r + 1) (q + 1) b) N)) ∈ Sm L (LeC y) := by
        intro V hV
        refine Sm_mono (fun c hc => hc.le (hXlt m)) (ihn _ hXa ?_ ?_ ?_ _ hm V hV)
        · intro k hk; unfold remt; rw [ite_eq_right (by omega)]; exact hn _ (by omega)
        · intro i hi; unfold remt; rw [ite_eq_left (by omega), ite_eq_left (by omega)]
          exact h1 i hi
        · intro i hi; unfold remt; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          rw [show i + 1 + (q + 1) = i + (q + 1) + 1 by omega]
          exact h2 _ (by omega)
      generalize remt (r + 1) (q + 1) b = c at *
      have hK : ∀ (p : ℕ) (V : List Bool), V.length = r + 1 →
          (fun N => KK (ev N y) (fun V => Zop 0 V (La L c N)) p V) ∈ Sm L (TopC (r + 1) y) := by
        intro p
        induction p with
        | zero => intro V hV; exact Sm_mono (fun c hc => hc.top _) (hz V hV)
        | succ p ihp =>
          intro V hV
          refine add_mem (Sm_mono (fun c (hc : LeC y c) => hc.top (r + 1)) ?_) (Sm_listSum (leads V) (fun N x =>
            el (ev N y) x.1 (KK (ev N y) (fun V => Zop 0 V (La L c N)) p x.2)) fun x hx => ?_)
          · have : ∀ t, (fun N => (al (ev N y) V.length)^[t] (Zop 0 V (La L c N))) ∈
                Sm L (LeC y) := by
              intro t
              induction t with
              | zero => exact hz V hV
              | succ t iht =>
                simp only [Function.iterate_succ_apply']
                exact Sm_al hL _ iht
            exact this (p + 1)
          · obtain ⟨e1, e2, -⟩ := leads_spec V x hx
            exact Sm_el hL (by omega) hpos.le (ihp x.2 (by omega))
      refine Sm_mono (fun c (hc : TopC (r + 1) y c) => hc.mono hyM) ?_
      have h4 : (fun N => KK (ev N y) (fun V => Zop 0 V (La L c N)) (q + 1) W +
          (if true ∈ W then beta * el (ev N y) (W.length - 1)
            (KK (ev N y) (fun V => Zop 0 V (La L c N)) q W) else 0)) ∈ Sm L (TopC (r + 1) y) := by
        refine add_mem (hK (q + 1) W hW) ?_
        split_ifs
        · exact Sm_beta (Sm_el hL (by omega) hpos.le (hK q W hW))
        · exact Sm_zero
      refine Sm_congr h4 ?_
      filter_upwards [hiter] with N hN
      rw [hN, ← hW, Zop_al_iter]

/-! ### Multiplication by `x_0 ⋯ x_{r-1}` -/

omit hL in
/-- Multiplication by `x_0 ⋯ x_{r-1}`. -/
theorem Zop_replicate (r : ℕ) : ∀ (s : ℕ) (f : R),
    Zop s (List.replicate r false) f = (∏ k ∈ Finset.range r, X (s + k)) * f := by
  induction r with
  | zero => intro s f; simp [Zop]
  | succ r ih =>
    intro s f
    rw [List.replicate_succ, Zop, ih, Finset.prod_range_succ']
    simp only [add_zero, show ∀ k, s + 1 + k = s + (k + 1) from fun k => by omega]
    ring

/-- The monomial `x_0 ⋯ x_{r-1}`. -/
noncomputable def om (r : ℕ) : R := ∏ k ∈ Finset.range r, X k

omit hL in
theorem om_succ (r : ℕ) : om (r + 1) = om r * X r := Finset.prod_range_succ _ _

omit hL in
theorem sAct_om {r i : ℕ} (h : i + 1 ≠ r) : sAct i (om r) = om r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rcases Nat.lt_or_ge (i + 1) r with h1 | h1
    · obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
      rcases eq_or_ne (i + 1) m with rfl | h2
      · rw [om_succ, om_succ, map_mul, map_mul, sAct_X_left, sAct_X_right,
          ih i (by omega) (by omega)]; ring
      · rw [om_succ, map_mul, ih m (by omega) h2, sAct_X_of_ne (by omega) (by omega)]
    · unfold om
      rw [map_prod]
      refine Finset.prod_congr rfl fun k hk => ?_
      have := Finset.mem_range.1 hk
      exact sAct_X_of_ne (by omega) (by omega)

/-- `x_0 ⋯ x_{r-1} L_b` is a positive combination of Lascoux polynomials. -/
theorem Sm_om_La (r n : ℕ) (b : ℕ → Gam) : FS n b → Adm b →
    (fun N => om r * La L b N) ∈ Sm L fun _ => True := by
  refine asc_ind n (motive := fun b => FS n b → Adm b →
    (fun N => om r * La L b N) ∈ Sm L fun _ => True) ?_ b
  intro b ih hn hb
  by_cases hd : ∀ i, i + 1 < n → i + 1 ≠ r → b (i + 1) ≤ b i
  · have hd' : ∀ i, i + 1 ≠ r → b (i + 1) ≤ b i := by
      intro i hi
      rcases Nat.lt_or_ge (i + 1) n with h | h
      · exact hd i h hi
      · rw [hn _ h]; exact hb.2 i
    obtain ⟨m, hm⟩ := exists_max hb
    have := ZPos hL r n b hb hn (fun i hi => hd' i (by omega)) (fun i hi => hd' i (by omega))
      _ hm (List.replicate r false) (by simp)
    refine Sm_congr (Sm_mono (fun _ _ => trivial) this) (Filter.Eventually.of_forall fun N => ?_)
    simp only [Zop_replicate, zero_add, om]
  · push Not at hd
    obtain ⟨i, hi, hr, hlt⟩ := hd
    have h1 := ih i hi hlt (hn.sw hi) (hb.sw i)
    have h2 := La_op hL (hb.sw i) i
    rw [opb, ite_eq_left (by rwa [sw_left, sw_right]), sw_sw] at h2
    refine Sm_congr (Sm_map (fun _ => lascouxOp i) (fun _ => lascouxOp_zero i)
      (fun _ => lascouxOp_add i) (fun _ => lascouxOp_beta i) ?_ h1) ?_
    · intro c hc _
      exact Sm_congr (Sm_La (hc.opb i) trivial) (La_op hL hc i)
    · filter_upwards [h2] with N hN
      rw [lascouxOp_symm_mul (sAct_om hr), hN]

theorem Sm_om (r : ℕ) {f : ℕ → R} (hf : f ∈ Sm L fun _ => True) :
    (fun N => om r * f N) ∈ Sm L fun _ => True :=
  Sm_map (fun _ f => om r * f) (fun _ => mul_zero _) (fun _ => mul_add _)
    (fun _ f => mul_left_comm _ _ _)
    (fun b hb _ => by obtain ⟨⟨n, hn⟩, h0⟩ := id hb; exact Sm_om_La hL r n b hn hb) hf

theorem Sm_op (i : ℕ) {f : ℕ → R} (hf : f ∈ Sm L fun _ => True) :
    (fun N => lascouxOp i (f N)) ∈ Sm L fun _ => True :=
  Sm_map (fun _ => lascouxOp i) (fun _ => lascouxOp_zero i)
      (fun _ => lascouxOp_add i) (fun _ => lascouxOp_beta i)
      (fun _ hc _ => Sm_congr (Sm_La (hc.opb i) trivial) (La_op hL hc i)) hf

end Fam

/-! ### A positive recursion for Grothendieck polynomials -/

theorem grothOp_add (i : ℕ) (f g : R) : grothOp i (f + g) = grothOp i f + grothOp i g := by
  refine mul_left_cancel₀ (X_sub_ne i) ?_
  have h1 := divDiff_spec i ((1 + beta * X (i + 1)) * f)
  have h2 := divDiff_spec i ((1 + beta * X (i + 1)) * g)
  have h3 := divDiff_spec i ((1 + beta * X (i + 1)) * (f + g))
  simp only [map_mul, map_add] at h1 h2 h3
  simp only [grothOp]
  linear_combination h3 - h1 - h2

theorem grothOp_symm_mul {i : ℕ} {g : R} (h : sAct i g = g) (f : R) :
    grothOp i (g * f) = g * grothOp i f := by
  refine mul_left_cancel₀ (X_sub_ne i) ?_
  have h1 := divDiff_spec i ((1 + beta * X (i + 1)) * f)
  have h2 := divDiff_spec i ((1 + beta * X (i + 1)) * (g * f))
  simp only [map_mul, h] at h1 h2
  simp only [grothOp]
  linear_combination h2 - g * h1

theorem XX_grothOp (i : ℕ) (f : R) :
    X i * X (i + 1) * grothOp i f = lascouxOp i (X (i + 1) * f) := by
  rw [← grothOp_symm_mul, mul_assoc, grothOp_X_mul]
  rw [map_mul, sAct_X_left, sAct_X_right, mul_comm]

theorem X_ne (i : ℕ) : (X i : R) ≠ 0 := X_ne_zero i

theorem grothOp_lascouxOp_comm {i k : ℕ} (h : i + 2 ≤ k ∨ k + 2 ≤ i) (f : R) :
    grothOp i (lascouxOp k f) = lascouxOp k (grothOp i f) := by
  refine mul_left_cancel₀ (mul_ne_zero (X_ne i) (X_ne (i + 1))) ?_
  rw [XX_grothOp, ← lascouxOp_X_of_ne (by omega) (by omega), mul_assoc (X i),
    ← lascouxOp_X_of_ne (i := k) (j := i + 1) (by omega) (by omega),
    ← lascouxOp_X_of_ne (i := k) (j := i) (by omega) (by omega), ← mul_assoc, XX_grothOp]
  rcases h with h | h
  · rw [lascouxOp_comm h]
  · rw [lascouxOp_comm h]

theorem grothOp_braid (i : ℕ) (g : R) :
    grothOp (i + 1) (lascouxOp i (lascouxOp (i + 1) g)) =
      lascouxOp i (lascouxOp (i + 1) (grothOp i g)) := by
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (X_ne i) (X_ne (i + 1))) (X_ne (i + 2))) ?_
  have s1 : sAct i (X i * X (i + 1) * X (i + 2) : R) = X i * X (i + 1) * X (i + 2) := by
    rw [map_mul, map_mul, sAct_X_left, sAct_X_right, sAct_X_of_ne (by omega) (by omega)]; ring
  have s2 : sAct (i + 1) (X i * X (i + 1) * X (i + 2) : R) = X i * X (i + 1) * X (i + 2) := by
    rw [map_mul, map_mul, sAct_X_left, sAct_X_right, sAct_X_of_ne (by omega) (by omega)]; ring
  rw [← lascouxOp_symm_mul s1, ← lascouxOp_symm_mul s2, ← grothOp_symm_mul s1,
    ← grothOp_symm_mul s2]
  rw [show X i * X (i + 1) * X (i + 2) * g = X i * (X (i + 1) * (X (i + 1 + 1) * g)) by ring,
    grothOp_X_mul, lascouxOp_braid, lascouxOp_XX]
  generalize hh : lascouxOp (i + 1) g = h
  have hs : sAct (i + 1) h = h := by rw [← hh, sAct_lascouxOp]
  have e1 : X i * X (i + 1) * X (i + 2) * lascouxOp i h =
    X (i + 1) * (X (i + 1 + 1) * (X i * lascouxOp i h)) := by ring
  have e2 : X (i + 1) * (X (i + 1 + 1) * h) = X (i + 1 + 1) * (X (i + 1) * h) := by ring
  have e3 : lascouxOp i (X (i + 1 + 1) * (X (i + 1) * h)) =
      X (i + 1 + 1) * lascouxOp i (X (i + 1) * h) :=
    lascouxOp_X_of_ne (by omega) (by omega) _
  have e4 : X (i + 1 + 1) * (X i * lascouxOp i h) =
      X (i + 1 + 1) * lascouxOp i (X (i + 1) * h) +
        X i * ((1 + beta * X (i + 1)) * (X (i + 1 + 1) * h)) := by
    rw [X_mul_lascouxOp]; ring
  have e5 : lascouxOp (i + 1) (X i * ((1 + beta * X (i + 1)) * (X (i + 1 + 1) * h))) = 0 := by
    rw [lascouxOp_X_of_ne (by omega) (by omega), lascouxOp_M_symm hs, mul_zero]
  rw [e1, grothOp_X_mul, e2, e3, e4, lascouxOp_add, e5, add_zero]

/-- `p_j p_{j+1} ⋯ p_{j+m-1}`. -/
noncomputable def Ar : ℕ → ℕ → R → R
  | _, 0, f => f
  | j, m + 1, f => lascouxOp j (Ar (j + 1) m f)

theorem Ar_symm_mul (m : ℕ) : ∀ (j : ℕ) {g : R}, (∀ i, j ≤ i → i < j + m → sAct i g = g) →
    ∀ f, Ar j m (g * f) = g * Ar j m f := by
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    intro j g h f
    simp only [Ar]
    rw [ih (j + 1) fun i h1 h2 => h i (by omega) (by omega),
      lascouxOp_symm_mul (h j le_rfl (by omega))]

theorem Ar_succ' (m : ℕ) : ∀ (j : ℕ) (f : R), Ar j (m + 1) f = Ar j m (lascouxOp (j + m) f) := by
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    intro j f
    rw [Ar, ih, Ar, show j + 1 + m = j + (m + 1) by omega]

theorem grothOp_Ar_comm (m : ℕ) : ∀ (j i : ℕ), i + 2 ≤ j → ∀ f,
    grothOp i (Ar j m f) = Ar j m (grothOp i f) := by
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    intro j i h f
    simp only [Ar]
    rw [grothOp_lascouxOp_comm (by omega), ih _ _ (by omega)]

theorem grothOp_Ar (m : ℕ) : ∀ (j i : ℕ), j ≤ i → i + 1 < j + m → ∀ f,
    grothOp (i + 1) (Ar j m f) = Ar j m (grothOp i f) := by
  induction m with
  | zero => intros; omega
  | succ m ih =>
    intro j i h1 h2 f
    rcases h1.eq_or_lt with rfl | h1
    · obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      simp only [Ar]
      rw [grothOp_braid, grothOp_Ar_comm _ _ _ (by omega)]
    · simp only [Ar]
      rw [grothOp_lascouxOp_comm (by omega), ih _ _ (by omega) (by omega)]

theorem sAct_Ar (m : ℕ) : ∀ (j i : ℕ), j + m + 1 ≤ i → ∀ f, sAct i f = f →
    sAct i (Ar j m f) = Ar j m f := by
  induction m with
  | zero => intro j i _ f h; exact h
  | succ m ih =>
    intro j i h1 f h
    simp only [Ar]
    rw [sAct_lascouxOp_comm' (by omega), ih _ _ (by omega) f h]

/-- `j ≤ h` is the first position of the smallest entry among `c 0, …, c h`. -/
def IsArg {A : Type} [LinearOrder A] (h : ℕ) (c : ℕ → A) (j : ℕ) : Prop :=
  j ≤ h ∧ (∀ k < j, c j < c k) ∧ ∀ k ≤ h, c j ≤ c k

theorem exists_isArg {A : Type} [LinearOrder A] (h : ℕ) (c : ℕ → A) : ∃ j, IsArg h c j := by
  classical
  have hex : ∃ j, j ≤ h ∧ ∀ k ≤ h, c j ≤ c k := by
    obtain ⟨m, hm, hm'⟩ := Finset.exists_min_image (Finset.range (h + 1)) c ⟨0, by simp⟩
    exact ⟨m, by simpa [Nat.lt_succ_iff] using hm, fun k hk => hm' k (by simp; omega)⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, h1, fun k hk => ?_, h2⟩
  refine lt_of_not_ge fun hle => Nat.find_min hex hk ⟨by omega, fun l hl => hle.trans (h2 l hl)⟩

theorem IsArg.unique {A : Type} [LinearOrder A] {h : ℕ} {c : ℕ → A} {i j : ℕ}
    (hi : IsArg h c i) (hj : IsArg h c j) : i = j := by
  rcases Nat.lt_trichotomy i j with h1 | h1 | h1
  · exact absurd (hj.2.1 i h1) (not_lt.2 (hi.2.2 j hj.1))
  · exact h1
  · exact absurd (hi.2.1 j h1) (not_lt.2 (hj.2.2 i hi.1))

/-- The code obtained by removing the smallest entry. -/
def hat (j : ℕ) (c : ℕ → ℕ) : ℕ → ℕ := fun k => if k < j then c k - c j - 1 else c (k + 1) - c j

/-- The Grothendieck polynomial of the code `c 0, …, c (h - 1), 0, 0, …`, computed by a
recursion that uses only the operators `p_i` and multiplications by `x_0 ⋯ x_{j-1}`. -/
noncomputable def Gc : ℕ → (ℕ → ℕ) → R
  | 0, _ => 1
  | h + 1, c =>
    om (exists_isArg h c).choose * Ar (exists_isArg h c).choose (h - (exists_isArg h c).choose)
      (om (h + 1) ^ c (exists_isArg h c).choose * Gc h (hat (exists_isArg h c).choose c))

theorem Gc_succ {h j : ℕ} {c : ℕ → ℕ} (hj : IsArg h c j) :
    Gc (h + 1) c = om j * Ar j (h - j) (om (h + 1) ^ c j * Gc h (hat j c)) := by
  rw [Gc, (exists_isArg h c).choose_spec.unique hj]

theorem IsArg.congr {A : Type} [LinearOrder A] {h j : ℕ} {c d : ℕ → A} (hj : IsArg h c j)
    (e : ∀ k ≤ h, c k = d k) : IsArg h d j := by
  obtain ⟨h1, h2, h3⟩ := hj
  refine ⟨h1, fun k hk => ?_, fun k hk => ?_⟩
  · rw [← e j h1, ← e k (by omega)]; exact h2 k hk
  · rw [← e j h1, ← e k hk]; exact h3 k hk

theorem Gc_congr (h : ℕ) : ∀ {c d : ℕ → ℕ}, (∀ k < h, c k = d k) → Gc h c = Gc h d := by
  induction h with
  | zero => intros; rfl
  | succ h ih =>
    intro c d e
    obtain ⟨j, hj⟩ := exists_isArg h c
    have hj' := hj.congr (d := d) fun k hk => e k (by omega)
    rw [Gc_succ hj, Gc_succ hj', e j (by have := hj.1; omega)]
    rw [ih (c := hat j c) (d := hat j d)]
    intro k hk
    have := hj.1
    unfold hat
    rw [e j (by omega), e k (by omega), e (k + 1) (by omega)]

theorem sAct_om_pow {r i : ℕ} (h : i + 1 ≠ r) (z : ℕ) : sAct i (om r ^ z) = om r ^ z := by
  rw [map_pow, sAct_om h]

theorem sAct_Gc (h : ℕ) : ∀ (c : ℕ → ℕ) (i : ℕ), h ≤ i → sAct i (Gc h c) = Gc h c := by
  induction h with
  | zero => intros; simp [Gc]
  | succ h ih =>
    intro c i hi
    obtain ⟨j, hj⟩ := exists_isArg h c
    have := hj.1
    rw [Gc_succ hj, map_mul, sAct_om (by omega), sAct_Ar _ _ _ (by omega)]
    rw [map_mul, sAct_om_pow (by omega), ih _ _ (by omega)]

/-- Trailing zeros do not matter. -/
theorem Gc_stable (h : ℕ) : ∀ c : ℕ → ℕ, c h = 0 → Gc (h + 1) c = Gc h c := by
  induction h with
  | zero =>
    intro c hc
    have : IsArg 0 c 0 := ⟨le_rfl, by omega, fun k hk => by rw [Nat.le_zero.1 hk]⟩
    rw [Gc_succ this, hc]; simp [Gc, om, Ar]
  | succ h ih =>
    intro c hc
    obtain ⟨j, hj⟩ := exists_isArg (h + 1) c
    have hz : c j = 0 := by have := hj.2.2 (h + 1) le_rfl; omega
    rcases hj.1.eq_or_lt with rfl | hlt
    · obtain ⟨i, hi⟩ := exists_isArg h c
      have hpos : ∀ k ≤ h, 0 < c k := fun k hk => by have := hj.2.1 k (by omega); omega
      have hd : ∀ k ≤ h, hat (h + 1) c k = c k - 1 := fun k hk => by
        unfold hat; rw [ite_eq_left (by omega), hz]; omega
      have hi1 := hi.1
      have hi' : IsArg h (hat (h + 1) c) i := by
        refine ⟨hi.1, fun k hk => ?_, fun k hk => ?_⟩
        · rw [hd _ hi.1, hd _ (by omega)]
          have := hi.2.1 k hk; have := hpos i hi.1; omega
        · rw [hd _ hi.1, hd _ hk]
          have := hi.2.2 k hk; omega
      rw [Gc_succ hj, Gc_succ hi', Gc_succ hi, hz, hd _ hi.1]
      have e : Gc h (hat i (hat (h + 1) c)) = Gc h (hat i c) := by
        refine Gc_congr h fun k hk => ?_
        have a1 := hpos i hi1
        have a2 := hd i hi1
        have a3 := hd k (by omega)
        have a4 := hd (k + 1) (by omega)
        have hh : ∀ d : ℕ → ℕ, hat i d k = if k < i then d k - d i - 1 else d (k + 1) - d i :=
          fun d => rfl
        rw [hh, hh, a2, a3, a4]
        split_ifs <;> omega
      rw [e, Nat.sub_self]
      obtain ⟨z, hz'⟩ : ∃ z, c i = z + 1 := ⟨c i - 1, by have := hpos i hi1; omega⟩
      rw [hz', Nat.add_sub_cancel, pow_succ', mul_assoc (om (h + 1)),
        Ar_symm_mul (h - i) i (g := om (h + 1)) fun k h1 h2 => sAct_om (by omega)]
      simp only [Ar, pow_zero, one_mul]
      ring
    · have hj' : IsArg h c j := ⟨by omega, hj.2.1, fun k hk => hj.2.2 k (by omega)⟩
      rw [Gc_succ hj, Gc_succ hj', hz, ih (hat j c)
        (by unfold hat; rw [ite_eq_right (by omega), hc]; omega)]
      rw [show h + 1 - j = h - j + 1 by omega, Ar_succ', show j + (h - j) = h by omega]
      simp only [pow_zero, one_mul]
      rw [lascouxOp_of_symm (sAct_Gc h _ h le_rfl)]

theorem Gc_stable' {h n : ℕ} (hn : h ≤ n) {c : ℕ → ℕ} (hc : FS h c) : Gc n c = Gc h c := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [Gc_stable n c (hc n hn), ih]

/-- The code of `w s_i` in terms of the code of `w`, if `w` has a descent at `i`. -/
def dn (i : ℕ) (c : ℕ → ℕ) : ℕ → ℕ :=
  fun k => if k = i then c (i + 1) else if k = i + 1 then c i - 1 else c k

theorem Gc_step (h : ℕ) : ∀ (c : ℕ → ℕ) (i : ℕ), i + 1 < h → c (i + 1) < c i →
    Gc h (dn i c) = grothOp i (Gc h c) := by
  induction h with
  | zero => intros; omega
  | succ h ih =>
    intro c i hi hlt
    obtain ⟨j, hj⟩ := exists_isArg h c
    obtain ⟨j1, j2, j3⟩ := id hj
    have d1 : dn i c i = c (i + 1) := by simp [dn]
    have d2 : dn i c (i + 1) = c i - 1 := by simp [dn]
    have d3 : ∀ k, k ≠ i → k ≠ i + 1 → dn i c k = c k := fun k h1 h2 => by simp [dn, h1, h2]
    rcases Nat.lt_trichotomy (i + 1) j with h1 | rfl | h1
    · have hij := j2 (i + 1) h1
      have dj : dn i c j = c j := d3 j (by omega) (by omega)
      have hj' : IsArg h (dn i c) j := by
        refine ⟨j1, fun k hk => ?_, fun k hk => ?_⟩
        · rw [dj]
          rcases eq_or_ne k i with rfl | a
          · rw [d1]; exact hij
          · rcases eq_or_ne k (i + 1) with rfl | b
            · rw [d2]; omega
            · rw [d3 k a b]; exact j2 k hk
        · rw [dj]
          rcases eq_or_ne k i with rfl | a
          · rw [d1]; exact hij.le
          · rcases eq_or_ne k (i + 1) with rfl | b
            · rw [d2]; omega
            · rw [d3 k a b]; exact j3 k hk
      have e : hat j (dn i c) = dn i (hat j c) := by
        funext k
        unfold hat
        rw [dj]
        simp only [dn]
        split_ifs <;> omega
      have hlt' : hat j c (i + 1) < hat j c i := by
        unfold hat; rw [ite_eq_left h1, ite_eq_left (by omega)]; omega
      rw [Gc_succ hj', Gc_succ hj, dj, e, ih _ i (by omega) hlt',
        grothOp_symm_mul (sAct_om (by omega)), grothOp_Ar_comm _ _ _ (by omega),
        grothOp_symm_mul (sAct_om_pow (by omega) _)]
    · have hj' : IsArg h (dn i c) i := by
        refine ⟨by omega, fun k hk => ?_, fun k hk => ?_⟩
        · rw [d1, d3 k (by omega) (by omega)]; exact j2 k (by omega)
        · rw [d1]
          rcases eq_or_ne k i with rfl | a
          · rw [d1]
          · rcases eq_or_ne k (i + 1) with rfl | b
            · rw [d2]; omega
            · rw [d3 k a b]; exact j3 k hk
      have e : hat i (dn i c) = hat (i + 1) c := by
        funext k
        unfold hat
        rw [d1]
        rcases Nat.lt_trichotomy k i with a | rfl | a
        · rw [ite_eq_left a, ite_eq_left (by omega), d3 k (by omega) (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_left (by omega), d2]; omega
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), d3 _ (by omega) (by omega)]
      rw [Gc_succ hj', Gc_succ hj, d1, e, om_succ i, mul_assoc,
        grothOp_symm_mul (sAct_om (by omega)), grothOp_X_mul,
        show h - i = h - (i + 1) + 1 by omega]
      rfl
    · have hij : i ≠ j := by rintro rfl; have := j3 (i + 1) (by omega); omega
      have dj : dn i c j = c j := d3 j (by omega) (by omega)
      have hz := j3 (i + 1) (by omega)
      have hj' : IsArg h (dn i c) j := by
        refine ⟨j1, fun k hk => ?_, fun k hk => ?_⟩
        · rw [dj, d3 k (by omega) (by omega)]; exact j2 k hk
        · rw [dj]
          rcases eq_or_ne k i with rfl | a
          · rw [d1]; exact hz
          · rcases eq_or_ne k (i + 1) with rfl | b
            · rw [d2]; omega
            · rw [d3 k a b]; exact j3 k hk
      obtain ⟨i, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      have e : hat j (dn (i + 1) c) = dn i (hat j c) := by
        funext k
        unfold hat
        rw [dj]
        simp only [dn]
        split_ifs <;> omega
      have hlt' : hat j c (i + 1) < hat j c i := by
        unfold hat; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      rw [Gc_succ hj', Gc_succ hj, dj, e, ih _ i (by omega) hlt',
        grothOp_symm_mul (sAct_om (by omega)), grothOp_Ar _ _ _ (by omega) (by omega),
        grothOp_symm_mul (sAct_om_pow (by omega) _)]

theorem Gc_longest (n : ℕ) :
    Gc n (fun k => n - 1 - k) = ∏ k ∈ Finset.range n, X k ^ (n - 1 - k) := by
  induction n with
  | zero => simp [Gc]
  | succ n ih =>
    have hj : IsArg n (fun k => n + 1 - 1 - k) n :=
      ⟨le_rfl, fun k hk => by show n + 1 - 1 - n < n + 1 - 1 - k; omega,
        fun k hk => by show n + 1 - 1 - n ≤ n + 1 - 1 - k; omega⟩
    rw [Gc_succ hj, Gc_congr n (d := fun k => n - 1 - k), ih, Nat.sub_self, Finset.prod_range_succ]
    · simp only [Ar, om, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, mul_one]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k hk => ?_
      have := Finset.mem_range.1 hk
      rw [← pow_succ', show n - 1 - k + 1 = n - k by omega]
    · intro k hk
      simp only [hat]
      rw [ite_eq_left hk]; omega

/-! ### Monomials -/

/-- The monomial with exponent `a`. -/
noncomputable def mon (a : ℕ → ℕ) : R := monomial (toF a) 1

/-- Add `z` to the first `r` entries. -/
def bump {A : Type} [Add A] (r : ℕ) (z : A) (a : ℕ → A) : ℕ → A :=
  fun k => if k < r then a k + z else a k

theorem FS.bump {n : ℕ} {a : ℕ → ℕ} (h : FS n a) (r z : ℕ) : FS (max n r) (bump r z a) := by
  intro k hk
  unfold Swarm.bump
  rw [ite_eq_right (by omega)]; exact h k (by omega)

theorem om_pow_mon {n : ℕ} {a : ℕ → ℕ} (h : FS n a) (r z : ℕ) :
    om r ^ z * mon a = mon (bump r z a) := by
  induction r with
  | zero =>
    have : bump 0 z a = a := by funext k; simp [bump]
    rw [this]; simp [om]
  | succ r ih =>
    rw [om_succ, mul_pow, mul_right_comm, ih, mul_comm, mon, mon, X_pow_eq_monomial,
      monomial_mul_monomial, mul_one]
    congr 2
    ext k
    rw [Finsupp.add_apply, toF_apply (h.bump r z), toF_apply (h.bump (r + 1) z)]
    unfold bump
    rcases Nat.lt_trichotomy k r with h1 | rfl | h1
    · rw [Finsupp.single_eq_of_ne (by omega), ite_eq_left h1, ite_eq_left (by omega), zero_add]
    · rw [Finsupp.single_eq_same, ite_eq_right (by omega), ite_eq_left (by omega), add_comm]
    · rw [Finsupp.single_eq_of_ne (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        zero_add]

theorem mon_zero : mon (fun _ => 0) = 1 := by
  have : toF (fun _ => 0) = 0 := by
    ext k; rw [toF_apply (n := 0) fun _ _ => rfl]; rfl
  rw [mon, this]; rfl

theorem cons_mon {n : ℕ} {b : ℕ → ℕ} (hb : FS n b) (y : ℕ) :
    X 0 ^ y * sh (mon b) = mon (cons y b) := by
  rw [mon, mon, sh, rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  congr 2
  ext k
  rw [toF_apply (hb.cons y), Finsupp.add_apply]
  cases k with
  | zero =>
    rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
    simp [cons]
  | succ k =>
    have := Finsupp.mapDomain_apply' Set.univ (toF b) (Set.subset_univ _)
      (Nat.succ_injective.injOn) (Set.mem_univ k)
    rw [← Nat.succ_eq_add_one, this, toF_apply hb]
    simp [cons]

/-! ### The recursion for affine families -/

section Fam2
variable {L : (ℕ →₀ ℕ) → R} (hL : IsLascouxFamily L)
include hL

theorem La_mon {b : ℕ → Gam} (hb : Adm b) (hd : ∀ i, b (i + 1) ≤ b i) :
    ∀ᶠ N in Filter.atTop, La L b N = mon (evs N b) := by
  obtain ⟨⟨n, hn⟩, h0⟩ := hb
  have : ∀ᶠ N : ℕ in Filter.atTop, ∀ k ∈ Set.Iio n, ev N (b (k + 1)) ≤ ev N (b k) :=
    (Filter.eventually_all_finite (Set.finite_Iio n)).2 fun k _ => ev_le (hd k)
  filter_upwards [this] with N hN
  exact L_dom hL (hn.evs N) (antitone_of (hn.evs N) fun i hi =>
    hN i (by simp only [Set.mem_Iio]; omega))

theorem Sm_Ar (m : ℕ) : ∀ (j : ℕ) {f : ℕ → R}, f ∈ Sm L (fun _ => True) →
    (fun N => Ar j m (f N)) ∈ Sm L fun _ => True := by
  induction m with
  | zero => intro j f hf; exact hf
  | succ m ih => intro j f hf; exact Sm_op hL j (ih (j + 1) hf)

/-- The version of `hat` for affine families. -/
def hatG (h j : ℕ) (c : ℕ → Gam) : ℕ → Gam := fun k =>
  if k < j then c k - (c j + one') else if k < h then c (k + 1) - c j else 0

omit hL in
theorem ev_sub {x y : Gam} (hy : 0 ≤ y) (h : y ≤ x) :
    ∀ᶠ N : ℕ in Filter.atTop, ev N (x - y) = ev N x - ev N y := by
  filter_upwards [ev_add (sub_nonneg.2 h) hy] with N hN
  rw [sub_add_cancel] at hN
  omega

/-- The Grothendieck polynomials of an affine family of codes are positive combinations of
Lascoux polynomials. -/
theorem Sm_Gc (h : ℕ) : ∀ (c : ℕ → Gam), (∀ k, 0 ≤ c k) → ∀ b : ℕ → Gam, Adm b →
    (∀ i, b (i + 1) ≤ b i) → (∀ i, i + 1 < h → b i = b (i + 1)) →
    (fun N => Gc h (evs N c) * mon (evs N b)) ∈ Sm L fun _ => True := by
  induction h with
  | zero =>
    intro c _ b hb hd _
    refine Sm_congr (Sm_La hb trivial) ?_
    filter_upwards [La_mon hL hb hd] with N hN
    rw [Gc, one_mul, hN]
  | succ h ih =>
    intro c hc b hb hd he
    obtain ⟨j, hj⟩ := exists_isArg h c
    obtain ⟨j1, j2, j3⟩ := id hj
    have hc' : ∀ k, 0 ≤ hatG h j c k := by
      intro k; unfold hatG
      split_ifs with h1 h2
      · exact sub_nonneg.2 (succ_le' (j2 k h1))
      · exact sub_nonneg.2 (j3 _ (by omega))
      · exact le_rfl
    have hb' : Adm (bump (h + 1) (c j) b) := by
      obtain ⟨⟨n, hn⟩, h0⟩ := hb
      refine ⟨⟨max n (h + 1), fun k hk => ?_⟩, fun k => ?_⟩
      · unfold bump; rw [ite_eq_right (by omega)]; exact hn k (by omega)
      · unfold bump; split_ifs
        · exact add_nonneg (h0 k) (hc j)
        · exact h0 k
    have key := ih (hatG h j c) hc' (bump (h + 1) (c j) b) hb' (by
      intro i; unfold bump
      split_ifs <;> first
        | omega
        | exact add_le_add_left (hd i) _
        | exact hd i
        | exact (hd i).trans (le_add_of_nonneg_right (hc j))) (by
      intro i hi; unfold bump
      rw [ite_eq_left (by omega), ite_eq_left (by omega), he i (by omega)])
    refine Sm_congr (Sm_om hL j (Sm_Ar hL (h - j) j key)) ?_
    obtain ⟨⟨n, hn⟩, h0⟩ := hb
    have e1 : ∀ᶠ N : ℕ in Filter.atTop, ∀ k ∈ Set.Iio j, ev N (c j) < ev N (c k) :=
      (Filter.eventually_all_finite (Set.finite_Iio j)).2 fun k hk => ev_lt (j2 k hk) (hc j)
    have e2 : ∀ᶠ N : ℕ in Filter.atTop, ∀ k ∈ Set.Iic h, ev N (c j) ≤ ev N (c k) :=
      (Filter.eventually_all_finite (Set.finite_Iic h)).2 fun k hk => ev_le (j3 k hk)
    have e3 : ∀ᶠ N : ℕ in Filter.atTop, ∀ k ∈ Set.Iio j,
        ev N (c k - (c j + one')) = ev N (c k) - ev N (c j + one') :=
      (Filter.eventually_all_finite (Set.finite_Iio j)).2 fun k hk =>
        ev_sub (add_nonneg (hc j) one_pos'.le) (succ_le' (j2 k hk))
    have e4 : ∀ᶠ N : ℕ in Filter.atTop, ∀ k ∈ Set.Iio h,
        ev N (c (k + 1) - c j) = ev N (c (k + 1)) - ev N (c j) :=
      (Filter.eventually_all_finite (Set.finite_Iio h)).2 fun k hk =>
        ev_sub (hc j) (j3 _ (by simp only [Set.mem_Iio] at hk; omega))
    have e5 : ∀ᶠ N : ℕ in Filter.atTop, ∀ k ∈ Set.Iio (h + 1),
        ev N (b k + c j) = ev N (b k) + ev N (c j) :=
      (Filter.eventually_all_finite (Set.finite_Iio (h + 1))).2 fun k _ => ev_add (h0 k) (hc j)
    filter_upwards [e1, e2, e3, e4, e5, ev_succ (hc j)] with N f1 f2 f3 f4 f5 f6
    have hj' : IsArg h (evs N c) j := ⟨j1, fun k hk => f1 k hk, fun k hk => f2 k hk⟩
    have g1 : Gc h (evs N (hatG h j c)) = Gc h (hat j (evs N c)) := by
      refine Gc_congr h fun k hk => ?_
      simp only [evs, hatG, hat]
      split_ifs with hkj
      · rw [f3 k hkj, f6]; omega
      · exact f4 k hk
    have g2 : mon (evs N (bump (h + 1) (c j) b)) = om (h + 1) ^ evs N c j * mon (evs N b) := by
      rw [om_pow_mon (hn.evs N)]
      congr 1
      funext k
      simp only [evs, bump]
      split_ifs with hk
      · exact f5 k hk
      · rfl
    have g3 : ∀ i, j ≤ i → i < j + (h - j) → sAct i (mon (evs N b)) = mon (evs N b) := by
      intro i _ hi
      refine sAct_monomial (n := max n (i + 2)) ((hn.mono (le_max_left _ _)).evs N) (by omega) ?_
      simp only [evs]; rw [he i (by omega)]
    rw [Gc_succ hj', g1, g2, mul_assoc, mul_comm (Ar _ _ _) (mon _), ← Ar_symm_mul _ _ g3]
    congr 2; ring

end Fam2

/-! ### Lehmer codes -/

theorem code_finite (w : Equiv.Perm ℕ) (i : ℕ) : {j | i < j ∧ w j < w i}.Finite :=
  ((Set.finite_Iio (w i)).preimage w.injective.injOn).subset fun _ hj => hj.2

theorem finitary_iff (w : Equiv.Perm ℕ) : IsFinitary w ↔ ∃ n, ∀ k, n ≤ k → w k = k := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.bddAbove
    refine ⟨n + 1, fun k hk => ?_⟩
    by_contra h'
    have := hn h'
    omega
  · rintro ⟨n, hn⟩
    refine (Set.finite_Iio n).subset fun k hk => ?_
    by_contra h'
    exact hk (hn k (by simpa using h'))

theorem map_lt {w : Equiv.Perm ℕ} {n : ℕ} (h : ∀ k, n ≤ k → w k = k) {k : ℕ} (hk : k < n) :
    w k < n := by
  by_contra h'
  have := w.injective (h (w k) (by omega))
  omega

theorem code_FS {w : Equiv.Perm ℕ} {n : ℕ} (h : ∀ k, n ≤ k → w k = k) : FS n (code w) := by
  intro i hi
  have : {j | i < j ∧ w j < w i} = ∅ := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hj
    rw [h j (by omega), h i hi]; omega
  rw [code, this, Set.ncard_empty]

theorem code_drop {w : Equiv.Perm ℕ} {i : ℕ} (h : w (i + 1) < w i) :
    code w i = {j | i + 1 < j ∧ w j < w i}.ncard + 1 := by
  have e : {j | i < j ∧ w j < w i} = insert (i + 1) {j | i + 1 < j ∧ w j < w i} := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨h1, h2⟩
      rcases eq_or_ne j (i + 1) with h3 | h3
      · exact Or.inl h3
      · exact Or.inr ⟨by omega, h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨by omega, h⟩
      · exact ⟨by omega, h2⟩
  have hf : {j | i + 1 < j ∧ w j < w i}.Finite :=
    (code_finite w i).subset fun j hj => ⟨by have := hj.1; omega, hj.2⟩
  rw [code, e, Set.ncard_insert_of_notMem (by simp) hf]

theorem code_desc {w : Equiv.Perm ℕ} {i : ℕ} (h : w (i + 1) < w i) : code w (i + 1) < code w i := by
  rw [code_drop h, Nat.lt_succ_iff]
  exact Set.ncard_le_ncard (fun j hj => ⟨hj.1, hj.2.trans h⟩)
    ((code_finite w i).subset fun j hj => ⟨by have := hj.1; omega, hj.2⟩)

theorem desc_of_code {w : Equiv.Perm ℕ} {i : ℕ} (h : code w (i + 1) < code w i) :
    w (i + 1) < w i := by
  by_contra h'
  refine absurd h (not_lt.2 (Set.ncard_le_ncard (fun j hj => ?_) (code_finite w (i + 1))))
  have h1 : i < j := hj.1
  have h2 : w j < w i := hj.2
  refine ⟨?_, by omega⟩
  rcases eq_or_ne j (i + 1) with rfl | h3
  · omega
  · omega

theorem code_mul_swap {w : Equiv.Perm ℕ} {i : ℕ} (h : w (i + 1) < w i) (k : ℕ) :
    code (w * Equiv.swap i (i + 1)) k = dn i (code w) k := by
  have sl : (w * Equiv.swap i (i + 1)) i = w (i + 1) := by simp
  have sr : (w * Equiv.swap i (i + 1)) (i + 1) = w i := by simp
  have sn : ∀ j, j ≠ i → j ≠ i + 1 → (w * Equiv.swap i (i + 1)) j = w j := fun j h1 h2 => by
    simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  unfold dn
  split_ifs with h1 h2
  · subst h1
    unfold code
    congr 1
    ext j
    simp only [Set.mem_ofPred_eq, sl]
    rcases Nat.lt_trichotomy j (k + 1) with h3 | rfl | h3
    · constructor <;> intro h4 <;> omega
    · rw [sr]; constructor <;> intro h4 <;> omega
    · rw [sn j (by omega) (by omega)]; constructor <;> intro h4 <;> omega
  · subst h2
    rw [code_drop h, Nat.add_sub_cancel]
    unfold code
    congr 1
    ext j
    simp only [Set.mem_ofPred_eq, sr]
    refine and_congr_right fun h3 => ?_
    rw [sn j (by omega) (by omega)]
  · unfold code
    rw [sn k h1 h2]
    rcases Nat.lt_or_ge k i with h3 | h3
    · rw [← Set.ncard_image_of_injective _ (Equiv.swap i (i + 1)).injective]
      congr 1
      ext j
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨l, ⟨h4, h5⟩, rfl⟩
        refine ⟨?_, by simpa using h5⟩
        rw [Equiv.swap_apply_def]; split_ifs <;> omega
      · rintro ⟨h4, h5⟩
        refine ⟨Equiv.swap i (i + 1) j, ⟨?_, by simpa using h5⟩, by simp⟩
        rw [Equiv.swap_apply_def]; split_ifs <;> omega
    · congr 1
      ext j
      simp only [Set.mem_ofPred_eq]
      refine and_congr_right fun h4 => ?_
      rw [sn j (by omega) (by omega)]

theorem code_inj_aux {w w' : Equiv.Perm ℕ} {i : ℕ} (h : ∀ k < i, w k = w' k)
    (hc : code w i = code w' i) : ¬ w i < w' i := by
  intro hlt
  have key : ∀ v : Equiv.Perm ℕ, code v i = {x | x < v i ∧ ∀ k < i, v k ≠ x}.ncard := by
    intro v
    rw [code, ← Set.ncard_image_of_injective _ v.injective]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      exact ⟨h2, fun k hk e => by have := v.injective e; omega⟩
    · rintro ⟨h1, h2⟩
      refine ⟨v.symm x, ⟨?_, by simpa using h1⟩, by simp⟩
      by_contra h3
      rcases (not_lt.1 h3).lt_or_eq with h4 | h4
      · exact h2 _ h4 (by simp)
      · rw [← h4] at h1; simp at h1
  rw [key, key] at hc
  have hsub : {x | x < w i ∧ ∀ k < i, w k ≠ x} ⊆ {x | x < w' i ∧ ∀ k < i, w' k ≠ x} :=
    fun x hx => ⟨hx.1.trans hlt, fun k hk => by rw [← h k hk]; exact hx.2 k hk⟩
  have hfin : {x | x < w' i ∧ ∀ k < i, w' k ≠ x}.Finite :=
    (Set.finite_Iio (w' i)).subset fun x hx => hx.1
  have hmem : w i ∈ {x | x < w' i ∧ ∀ k < i, w' k ≠ x} := by
    refine ⟨hlt, fun k hk e => ?_⟩
    rw [← h k hk] at e
    have := w.injective e
    omega
  refine absurd hc (ne_of_lt (Set.ncard_lt_ncard ?_ hfin))
  exact (Set.ssubset_iff_of_subset hsub).2 ⟨w i, hmem, fun hx => lt_irrefl _ hx.1⟩

theorem code_inj {w w' : Equiv.Perm ℕ} (hc : ∀ i, code w i = code w' i) : w = w' := by
  ext i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have h1 := code_inj_aux (fun k hk => ih k hk) (hc i)
    have h2 := code_inj_aux (fun k hk => (ih k hk).symm) (hc i).symm
    omega

theorem code_longest {n : ℕ} {w : Equiv.Perm ℕ} (h : IsLongest n w) (k : ℕ) :
    code w k = n - 1 - k := by
  rcases Nat.lt_or_ge k n with hk | hk
  · have : {j | k < j ∧ w j < w k} = Set.Ioo k n := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
      refine and_congr_right fun h1 => ?_
      rw [h.1 k hk]
      rcases Nat.lt_or_ge j n with h2 | h2
      · rw [h.1 j h2]; constructor <;> intro _ <;> omega
      · rw [h.2 j h2]; constructor <;> intro _ <;> omega
    rw [code, this, ← Finset.coe_Ioo, Set.ncard_coe_finset, Nat.card_Ioo]
    omega
  · rw [code_FS h.2 k hk]; omega

theorem exists_longest (n : ℕ) : ∃ w, IsLongest n w := by
  have hinv : Function.Involutive fun k : ℕ => if k < n then n - 1 - k else k := by
    intro k
    by_cases h : k < n
    · simp only [h, ite_true]; rw [ite_eq_left (by omega)]; omega
    · simp only [h, ite_false]
  refine ⟨hinv.toPerm _, fun k hk => ?_, fun k hk => ?_⟩
  · simp [hk]
  · simp [not_lt.2 hk]

/-- Inverse of `dn`. -/
def up (i : ℕ) (c : ℕ → ℕ) : ℕ → ℕ :=
  fun k => if k = i then c (i + 1) + 1 else if k = i + 1 then c i else c k

theorem dn_up (i : ℕ) (c : ℕ → ℕ) : dn i (up i c) = c := by
  funext k
  unfold dn up
  split_ifs <;> first | omega | (subst_vars; rfl)

theorem sum_up (n i : ℕ) (hi : i + 1 < n) (c : ℕ → ℕ) :
    ∑ k ∈ Finset.range n, up i c k = ∑ k ∈ Finset.range n, c k + 1 := by
  have key : ∀ f : ℕ → ℕ, ∑ k ∈ Finset.range n, f k =
      f i + (f (i + 1) + ∑ k ∈ ((Finset.range n).erase i).erase (i + 1), f k) := by
    intro f
    rw [Finset.add_sum_erase _ f (by simp; omega), Finset.add_sum_erase _ f (by simp; omega)]
  rw [key, key c]
  have : ∑ k ∈ ((Finset.range n).erase i).erase (i + 1), up i c k =
      ∑ k ∈ ((Finset.range n).erase i).erase (i + 1), c k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_erase] at hk
    simp [up, hk.1, hk.2.1]
  rw [this]
  simp only [up]
  simp
  omega

/-- Every code belongs to a permutation, and its Grothendieck polynomial is given by the
recursion `Gc`. -/
theorem exists_perm (n : ℕ) : ∀ (d : ℕ) (c : ℕ → ℕ), (∀ k < n, c k ≤ n - 1 - k) → FS n c →
    n * n - ∑ k ∈ Finset.range n, c k = d →
    ∃ w : Equiv.Perm ℕ, (∀ k, n ≤ k → w k = k) ∧ (∀ i, code w i = c i) ∧
      ∀ G, IsGrothendieckFamily G → G w = Gc n c := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro c hc hn hd
    by_cases hasc : ∀ i, i + 1 < n → c (i + 1) < c i
    · have hge : ∀ t k, k + t + 1 = n → t ≤ c k := by
        intro t
        induction t with
        | zero => intro k _; exact Nat.zero_le _
        | succ t iht =>
          intro k hk
          have := iht (k + 1) (by omega)
          have := hasc k (by omega)
          omega
      have he : ∀ k, c k = n - 1 - k := by
        intro k
        rcases Nat.lt_or_ge k n with h | h
        · exact le_antisymm (hc k h) (hge (n - 1 - k) k (by omega))
        · rw [hn k h]; omega
      obtain ⟨w, hw⟩ := exists_longest n
      refine ⟨w, hw.2, fun i => by rw [code_longest hw, he], fun G hG => ?_⟩
      rw [hG.longest n w hw, ← Gc_longest, Gc_congr n fun k _ => (he k).symm]
    · push Not at hasc
      obtain ⟨i, hi, hle⟩ := hasc
      have hc' : ∀ k < n, up i c k ≤ n - 1 - k := by
        intro k hk
        unfold up
        have h1 := hc (i + 1) hi
        have h2 := hc k hk
        split_ifs <;> omega
      have hn' : FS n (up i c) := by
        intro k hk
        unfold up
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact hn k hk
      have hs := sum_up n i hi c
      have hb : ∑ k ∈ Finset.range n, up i c k ≤ n * n := by
        have := Finset.sum_le_card_nsmul (Finset.range n) (up i c) n fun k hk => by
          have := hc' k (Finset.mem_range.1 hk); omega
        simpa using this
      obtain ⟨w, hw1, hw2, hw3⟩ := ih _ (by omega) (up i c) hc' hn' rfl
      have hu : up i c (i + 1) < up i c i := by
        simp only [up]; simp; omega
      have hdesc : w (i + 1) < w i := desc_of_code (by rw [hw2, hw2]; exact hu)
      refine ⟨w * Equiv.swap i (i + 1), fun k hk => ?_, fun k => ?_, fun G hG => ?_⟩
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), hw1 k hk]
      · rw [code_mul_swap hdesc]
        have : code w = up i c := funext hw2
        rw [this, dn_up]
      · rw [hG.step w i ((finitary_iff w).2 ⟨n, hw1⟩) hdesc, hw3 G hG,
          ← Gc_step n _ i hi hu, dn_up]

theorem Gc_indep {n m : ℕ} {c : ℕ → ℕ} (hn : FS n c) (hm : FS m c) : Gc n c = Gc m c := by
  rw [← Gc_stable' (le_max_left n m) hn, ← Gc_stable' (le_max_right n m) hm]

theorem exists_grothendieck : ∃ G, IsGrothendieckFamily G := by
  classical
  let G : Equiv.Perm ℕ → R := fun w =>
    if h : ∃ n, ∀ k, n ≤ k → w k = k then Gc h.choose (code w) else 0
  have hG : ∀ {w : Equiv.Perm ℕ} {n : ℕ}, (∀ k, n ≤ k → w k = k) → G w = Gc n (code w) := by
    intro w n h
    have hex : ∃ n, ∀ k, n ≤ k → w k = k := ⟨n, h⟩
    simp only [G]
    rw [dite_eq_left hex]
    exact Gc_indep (code_FS hex.choose_spec) (code_FS h)
  refine ⟨G, ⟨fun n w hw => ?_, fun w i hw hd => ?_⟩⟩
  · rw [hG hw.2, ← Gc_longest, Gc_congr n fun k _ => code_longest hw k]
  · obtain ⟨n, hn⟩ := (finitary_iff w).1 hw
    have h1 : ∀ k, max n (i + 2) ≤ k → w k = k := fun k hk => hn k (by omega)
    have h2 : ∀ k, max n (i + 2) ≤ k → (w * Equiv.swap i (i + 1)) k = k := fun k hk => by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), h1 k hk]
    rw [hG h1, hG h2, ← Gc_step _ _ i (by omega) (code_desc hd),
      Gc_congr _ fun k _ => code_mul_swap hd k]

/-! ### Existence of Lascoux polynomials -/

/-- `j ≤ n` is the first position of the largest entry among `a 0, …, a n`. -/
def IsMx (n : ℕ) (a : ℕ → ℕ) (j : ℕ) : Prop :=
  j ≤ n ∧ (∀ k < j, a k < a j) ∧ ∀ k ≤ n, a k ≤ a j

theorem exists_isMx (n : ℕ) (a : ℕ → ℕ) : ∃ j, IsMx n a j :=
  exists_isArg n fun k => OrderDual.toDual (a k)

theorem IsMx.unique {n : ℕ} {a : ℕ → ℕ} {i j : ℕ} (hi : IsMx n a i) (hj : IsMx n a j) : i = j :=
  IsArg.unique (c := fun k => OrderDual.toDual (a k)) hi hj

/-- Remove the entry at position `i`. -/
def rm (i : ℕ) (b : ℕ → ℕ) : ℕ → ℕ := fun k => if k < i then b k else b (k + 1)

/-- The Lascoux polynomial of `a 0, …, a (n - 1), 0, 0, …`. -/
noncomputable def Lc : ℕ → (ℕ → ℕ) → R
  | 0, _ => 1
  | n + 1, a => al (a (exists_isMx n a).choose) (exists_isMx n a).choose
      (Lc n (rm (exists_isMx n a).choose a))

theorem Lc_succ {n j : ℕ} {a : ℕ → ℕ} (hj : IsMx n a j) :
    Lc (n + 1) a = al (a j) j (Lc n (rm j a)) := by
  rw [Lc, (exists_isMx n a).choose_spec.unique hj]

theorem Lc_stable (n : ℕ) : ∀ a : ℕ → ℕ, a n = 0 → Lc (n + 1) a = Lc n a := by
  induction n with
  | zero =>
    intro a ha
    have : IsMx 0 a 0 := ⟨le_rfl, by omega, fun k hk => by rw [Nat.le_zero.1 hk]⟩
    rw [Lc_succ this, ha]; simp [Lc, al, Es]
  | succ n ih =>
    intro a ha
    obtain ⟨j, hj⟩ := exists_isMx (n + 1) a
    obtain ⟨j1, j2, j3⟩ := id hj
    have hjn : j ≠ n + 1 := by
      rintro rfl
      have := j2 0 (by omega); omega
    have hj' : IsMx n a j := ⟨by omega, j2, fun k hk => j3 k (by omega)⟩
    rw [Lc_succ hj, Lc_succ hj', ih]
    unfold rm; rw [ite_eq_right (by omega), ha]

theorem Lc_stable' {h n : ℕ} (hn : h ≤ n) {c : ℕ → ℕ} (hc : FS h c) : Lc n c = Lc h c := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [Lc_stable n c (hc n hn), ih]

theorem Lc_dom (n : ℕ) : ∀ a : ℕ → ℕ, FS n a → Antitone a → Lc n a = mon a := by
  induction n with
  | zero =>
    intro a ha _
    have : a = fun _ => 0 := funext fun k => ha k (Nat.zero_le _)
    rw [this, mon_zero, Lc]
  | succ n ih =>
    intro a ha hd
    have hj : IsMx n a 0 := ⟨Nat.zero_le _, by omega, fun k _ => hd (Nat.zero_le k)⟩
    have h1 : FS n (rm 0 a) := fun k hk => ha (k + 1) (by omega)
    have h2 : Antitone (rm 0 a) := fun x y hxy => hd (Nat.succ_le_succ hxy)
    have h3 : cons (a 0) (rm 0 a) = a := by funext k; cases k <;> rfl
    rw [Lc_succ hj, ih _ h1 h2, al, Es, cons_mon h1, h3]

theorem Lc_step (n : ℕ) : ∀ (a : ℕ → ℕ) (i : ℕ), i + 1 < n → a (i + 1) < a i →
    Lc n (sw i a) = lascouxOp i (Lc n a) := by
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro a i hi hlt
    obtain ⟨j, hj⟩ := exists_isMx n a
    obtain ⟨j1, j2, j3⟩ := id hj
    have hsame : j ≠ i → j ≠ i + 1 → IsMx n (sw i a) j := by
      intro h1 h2
      refine ⟨j1, fun k hk => ?_, fun k hk => ?_⟩
      · rw [sw_ne _ h1 h2]
        rcases eq_or_ne k i with rfl | a1
        · rw [sw_left]; exact hlt.trans (j2 k hk)
        · rcases eq_or_ne k (i + 1) with rfl | a2
          · rw [sw_right]; exact j2 i (by omega)
          · rw [sw_ne _ a1 a2]; exact j2 k hk
      · rw [sw_ne _ h1 h2]
        rcases eq_or_ne k i with rfl | a1
        · rw [sw_left]; exact j3 _ (by omega)
        · rcases eq_or_ne k (i + 1) with rfl | a2
          · rw [sw_right]; exact j3 _ (by omega)
          · rw [sw_ne _ a1 a2]; exact j3 k hk
    have hji : j ≠ i + 1 := by rintro rfl; have := j2 i (by omega); omega
    rcases Nat.lt_trichotomy j i with h | rfl | h
    · obtain ⟨i, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      have e : rm j (sw (i + 1) a) = sw i (rm j a) := by
        funext k
        have hh : ∀ d : ℕ → ℕ, rm j d k = if k < j then d k else d (k + 1) := fun d => rfl
        rw [hh]
        split_ifs with h1
        · rw [sw_ne _ (by omega) (by omega), sw_ne _ (by omega) (by omega), hh, ite_eq_left h1]
        · rcases eq_or_ne k i with rfl | a1
          · rw [sw_left, sw_left]; unfold rm; rw [ite_eq_right (by omega)]
          · rcases eq_or_ne k (i + 1) with rfl | a2
            · rw [sw_right, sw_right]; unfold rm; rw [ite_eq_right (by omega)]
            · rw [sw_ne _ (by omega) (by omega), sw_ne _ a1 a2, hh, ite_eq_right h1]
      have hlt' : rm j a (i + 1) < rm j a i := by
        unfold rm; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact hlt
      rw [Lc_succ (hsame (by omega) (by omega)), Lc_succ hj, sw_ne _ (by omega) (by omega), e,
        ih _ i (by omega) hlt', al, al, lascouxOp_Es_comm _ _ _ (by omega), sh_lascouxOp,
        lascouxOp_symm_mul (sAct_X0_pow (by omega) _)]
    · have hj' : IsMx n (sw j a) (j + 1) := by
        refine ⟨by omega, fun k hk => ?_, fun k hk => ?_⟩
        · rw [sw_right]
          rcases eq_or_ne k j with rfl | a1
          · rw [sw_left]; exact hlt
          · rw [sw_ne _ a1 (by omega)]; exact j2 k (by omega)
        · rw [sw_right]; unfold sw; rw [Equiv.swap_apply_def]
          split_ifs
          · exact j3 _ (by omega)
          · exact j3 _ (by omega)
          · exact j3 _ hk
      have e : rm (j + 1) (sw j a) = rm j a := by
        funext k
        unfold rm
        rcases Nat.lt_trichotomy k j with h | rfl | h
        · rw [ite_eq_left h, ite_eq_left (by omega), sw_ne _ (by omega) (by omega)]
        · rw [ite_eq_left (by omega), ite_eq_right (by omega), sw_left]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), sw_ne _ (by omega) (by omega)]
      rw [Lc_succ hj', Lc_succ hj, sw_right, e, al, al, Es, zero_add]
    · have e : rm j (sw i a) = sw i (rm j a) := by
        funext k
        have hh : ∀ d : ℕ → ℕ, rm j d k = if k < j then d k else d (k + 1) := fun d => rfl
        rw [hh]
        split_ifs with h1
        · rcases eq_or_ne k i with rfl | a1
          · rw [sw_left, sw_left]; unfold rm; rw [ite_eq_left (by omega)]
          · rcases eq_or_ne k (i + 1) with rfl | a2
            · rw [sw_right, sw_right]; unfold rm; rw [ite_eq_left (by omega)]
            · rw [sw_ne _ a1 a2, sw_ne _ a1 a2, hh, ite_eq_left h1]
        · rw [sw_ne _ (by omega) (by omega), sw_ne _ (by omega) (by omega), hh, ite_eq_right h1]
      have hlt' : rm j a (i + 1) < rm j a i := by
        unfold rm; rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact hlt
      rw [Lc_succ (hsame (by omega) (by omega)), Lc_succ hj, sw_ne _ (by omega) (by omega), e,
        ih _ i (by omega) hlt', al, al, lascouxOp_Es _ _ _ (by omega) (by omega), sh_lascouxOp,
        lascouxOp_symm_mul (sAct_X0_pow (by omega) _)]

theorem finsupp_FS (a : ℕ →₀ ℕ) : ∃ n, FS n a := by
  refine ⟨a.support.sup id + 1, fun k hk => ?_⟩
  by_contra h
  have := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)
  simp only [id] at this
  omega

theorem exists_lascoux : ∃ L, IsLascouxFamily L := by
  let L : (ℕ →₀ ℕ) → R := fun a => Lc (finsupp_FS a).choose a
  have hL : ∀ {a : ℕ →₀ ℕ} {n : ℕ}, FS n a → L a = Lc n a := by
    intro a n h
    have h' := (finsupp_FS a).choose_spec
    simp only [L]
    rw [← Lc_stable' (le_max_left _ n) h', ← Lc_stable' (le_max_right _ n) h]
  refine ⟨L, ⟨fun a ha => ?_, fun a i hd => ?_⟩⟩
  · obtain ⟨n, hn⟩ := finsupp_FS a
    have : toF a = a := by ext k; rw [toF_apply hn]
    rw [hL hn, Lc_dom n a hn ha, mon, this]
  · obtain ⟨n, hn⟩ := finsupp_FS a
    have h1 : FS (max n (i + 2)) a := hn.mono (le_max_left _ _)
    have e : ⇑(a.mapDomain (Equiv.swap i (i + 1))) = sw i a := by
      funext k
      rw [Finsupp.mapDomain_equiv_apply]; simp [sw]
    have h2 : FS (max n (i + 2)) (a.mapDomain (Equiv.swap i (i + 1))) := by
      rw [e]; exact h1.sw (by omega)
    rw [hL h1, hL h2, e, Lc_step _ _ i (by omega) hd]

/-! ### Conclusion -/

theorem Sm_list {L : (ℕ →₀ ℕ) → R} {f : ℕ → R} (hf : f ∈ Sm L fun _ => True) :
    ∃ l : List (ℕ × (ℕ → Gam)), (∀ p ∈ l, Adm p.2) ∧
      ∀ᶠ N in Filter.atTop, f N = (l.map fun p => beta ^ p.1 * La L p.2 N).sum := by
  induction hf using AddSubmonoid.closure_induction with
  | mem f hf =>
    rcases hf with hf | ⟨b, e, h1, -, h3⟩
    · exact ⟨[], by simp, by simpa using hf⟩
    · exact ⟨[(e, b)], by simpa using h1, by simpa using h3⟩
  | zero => exact ⟨[], by simp, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨l1, a1, b1⟩ := hf
    obtain ⟨l2, a2, b2⟩ := hg
    refine ⟨l1 ++ l2, fun p hp => (List.mem_append.1 hp).elim (a1 p) (a2 p), ?_⟩
    filter_upwards [b1, b2] with N h1 h2
    rw [Pi.add_apply, h1, h2, List.map_append, List.sum_append]

theorem exists_finsupp {A : Type} [Zero A] {n : ℕ} {g : ℕ → A} (h : FS n g) :
    ∃ F : ℕ →₀ A, ∀ k, F k = g k :=
  ⟨Finsupp.ofSupportFinite g ((Set.finite_lt_nat n).subset fun k hk => by
    by_contra h'
    exact hk (h k (by simpa using h'))), fun _ => rfl⟩

theorem sum_get {ι : Type} (l : List ι) (f : ι → R) :
    ∑ j : Fin l.length, f (l.get j) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    exact Fin.sum_univ_succ (n := l.length) fun j => f ((a :: l).get j)

theorem solution : Statement := by
  refine ⟨exists_grothendieck, exists_lascoux, fun G L hG hL u hu => ?_⟩
  obtain ⟨h, hh⟩ := (finitary_iff u).1 hu
  have hcu : FS h (code u) := code_FS hh
  let c : ℕ → Gam := fun k => toLex ((code u k : ℤ), 0)
  have hc0 : ∀ k, 0 ≤ c k := by
    intro k
    rw [← not_lt, gam_lt]
    simp [c]
  have hcev : ∀ N, evs N c = fun k => N * code u k := by
    intro N; funext k
    simp only [evs, ev, c, ofLex_toLex, add_zero]
    exact_mod_cast Int.toNat_natCast (N * code u k)
  have hpos := Sm_Gc hL h c hc0 (fun _ => 0) ⟨⟨0, fun _ _ => rfl⟩, fun _ => le_rfl⟩
    (fun _ => le_rfl) (fun _ _ => rfl)
  obtain ⟨l, hl, hlN⟩ := Sm_list hpos
  have hb : ∀ j : Fin l.length, Adm (l.get j).2 := fun j => hl _ (List.get_mem l j)
  choose nn hnn using fun j => (hb j).1
  have hge : ∀ j k, 0 ≤ (ofLex ((l.get j).2 k)).1 := by
    intro j k
    have := (hb j).2 k
    rw [← not_lt, gam_lt] at this
    simp only [ofLex_zero, Prod.fst_zero, Prod.snd_zero] at this
    omega
  choose γ hγ using fun j => exists_finsupp (n := nn j)
    (g := fun k => (ofLex ((l.get j).2 k)).1.toNat) fun k hk => by
      simp only; rw [hnn j k hk]; rfl
  choose δ hδ using fun j => exists_finsupp (n := nn j)
    (g := fun k => (ofLex ((l.get j).2 k)).2) fun k hk => by
      simp only; rw [hnn j k hk]; rfl
  have hγδ : ∀ (N : ℕ) j k, (N : ℤ) * γ j k + δ j k =
      (N : ℤ) * (ofLex ((l.get j).2 k)).1 + (ofLex ((l.get j).2 k)).2 := by
    intro N j k
    rw [hγ, hδ, Int.toNat_of_nonneg (hge j k)]
  refine ⟨l.length, Finset.univ.sup nn, fun _ => 1, fun j => (l.get j).1, γ, δ,
    fun _ => one_pos, fun j k hk => ?_, ?_⟩
  · have : nn j ≤ k := (Finset.le_sup (Finset.mem_univ j)).trans hk
    rw [hγ, hδ, hnn j k this]; exact ⟨rfl, rfl⟩
  · have hnonneg : ∀ᶠ N : ℕ in Filter.atTop, ∀ j k, 0 ≤ (N : ℤ) * γ j k + δ j k := by
      refine Filter.eventually_all.2 fun j => ?_
      have : ∀ᶠ N : ℕ in Filter.atTop, ∀ k ∈ Set.Iio (nn j),
          0 ≤ (N : ℤ) * (ofLex ((l.get j).2 k)).1 + (ofLex ((l.get j).2 k)).2 :=
        (Filter.eventually_all_finite (Set.finite_Iio _)).2 fun k _ => ev_nonneg ((hb j).2 k)
      filter_upwards [this] with N hN k
      rw [hγδ]
      rcases Nat.lt_or_ge k (nn j) with h1 | h1
      · exact hN k h1
      · rw [hnn j k h1]; simp
    filter_upwards [hnonneg, hlN] with N h1 h2
    refine ⟨h1, ?_⟩
    -- the permutation `N * u`
    let cN : ℕ → ℕ := fun k => N * code u k
    have hcN : FS h cN := fun k hk => by simp only [cN]; rw [hcu k hk, mul_zero]
    let M := h + ∑ k ∈ Finset.range h, cN k + 1
    have hM : ∀ k < M, cN k ≤ M - 1 - k := by
      intro k hk
      rcases Nat.lt_or_ge k h with h3 | h3
      · have := Finset.single_le_sum (f := cN) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 h3)
        simp only [M]; omega
      · rw [hcN k h3]; exact Nat.zero_le _
    have hhM : h ≤ M := by simp only [M]; omega
    obtain ⟨w, w1, w2, w3⟩ := exists_perm M _ cN hM (hcN.mono hhM) rfl
    refine ⟨w, ⟨(finitary_iff w).2 ⟨M, w1⟩, w2⟩, fun w' hw' => code_inj fun i => ?_,
      fun j => toF (evs N (l.get j).2), fun j k => ?_, ?_⟩
    · rw [hw'.2, w2]
    · rw [toF_apply ((hnn j).evs N), hγδ]
      have := h1 j k
      rw [hγδ] at this
      simp only [evs, ev]
      exact Int.toNat_of_nonneg this
    · have hz' : mon (evs N fun _ => (0 : Gam)) = 1 := by
        have : evs N (fun _ => (0 : Gam)) = fun _ => 0 := funext fun _ => ev_zero N
        rw [this, mon_zero]
      rw [w3 G hG, Gc_stable' hhM hcN]
      rw [hz', mul_one, hcev] at h2
      rw [h2, ← sum_get l fun p => beta ^ p.1 * La L p.2 N]
      simp only [Nat.cast_one, one_mul]
      rfl

end Swarm
