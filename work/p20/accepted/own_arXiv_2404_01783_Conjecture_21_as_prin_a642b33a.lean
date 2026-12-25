import Mathlib

namespace Swarm

open Polynomial Equiv

/-- The number of excedances of a permutation `σ` of an `n`-element ordered set:
the number of `i` with `σ i > i`. -/
def exc {n : ℕ} (σ : Perm (Fin n)) : ℕ := (Finset.univ.filter fun i => i < σ i).card

/-- `P n k` is the number of even permutations in `S_n` with exactly `k` excedances. -/
def P (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Perm (Fin n) => Perm.sign σ = 1 ∧ exc σ = k).card

/-- `Q n k` is the number of odd permutations in `S_n` with exactly `k` excedances. -/
def Q (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Perm (Fin n) => Perm.sign σ = -1 ∧ exc σ = k).card

/-- The polynomial `∑_{k=0}^n P_{n,k} t^k`. -/
noncomputable def evenPoly (n : ℕ) : ℝ[X] := ∑ k ∈ Finset.range (n + 1), C (P n k : ℝ) * X ^ k

/-- The polynomial `∑_{k=0}^n Q_{n,k} t^k`. -/
noncomputable def oddPoly (n : ℕ) : ℝ[X] := ∑ k ∈ Finset.range (n + 1), C (Q n k : ℝ) * X ^ k

/-- A real polynomial is real-rooted if every complex zero of it is real. -/
def RealRooted (p : ℝ[X]) : Prop := ∀ z : ℂ, aeval z p = 0 → z.im = 0

/-! ### Combinatorics: the unsigned and the signed excedance enumerator -/

/-- The Eulerian polynomial as excedance enumerator. -/
noncomputable def A (n : ℕ) : ℝ[X] := ∑ σ : Perm (Fin n), X ^ exc σ

/-- The signed excedance enumerator. -/
noncomputable def D (n : ℕ) : ℝ[X] := ∑ σ : Perm (Fin n), ((Perm.sign σ : ℤ) : ℝ[X]) * X ^ exc σ

lemma exc_le {n : ℕ} (σ : Perm (Fin n)) : exc σ ≤ n := by
  simpa [exc] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => i < σ i)

lemma sum_P (n : ℕ) : evenPoly n = ∑ σ : Perm (Fin n), if Perm.sign σ = 1 then X ^ exc σ else 0 := by
  unfold evenPoly P
  simp_rw [Finset.card_filter, Nat.cast_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single (exc σ)]
  · by_cases h : Perm.sign σ = 1 <;> simp [h]
  · intro b _ hb
    simp [hb.symm]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (exc_le σ))) h

lemma sum_Q (n : ℕ) : oddPoly n = ∑ σ : Perm (Fin n), if Perm.sign σ = -1 then X ^ exc σ else 0 := by
  unfold oddPoly Q
  simp_rw [Finset.card_filter, Nat.cast_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single (exc σ)]
  · by_cases h : Perm.sign σ = -1 <;> simp [h]
  · intro b _ hb
    simp [hb.symm]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (exc_le σ))) h

lemma two_even (n : ℕ) : 2 * evenPoly n = A n + D n := by
  rw [sum_P, A, D, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h, two_mul]

lemma two_odd (n : ℕ) : 2 * oddPoly n = A n - D n := by
  rw [sum_Q, A, D, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h, two_mul]

lemma exc_zero {n : ℕ} (e : Perm (Fin n)) : exc (Perm.decomposeFin.symm (0, e)) = exc e := by
  unfold exc
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp

lemma exc_succ {n : ℕ} (e : Perm (Fin n)) (i : Fin n) :
    exc (Perm.decomposeFin.symm ((e i).succ, e)) + (if i < e i then 1 else 0) = exc e + 1 := by
  unfold exc
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  have h1 : ∀ j : Fin n, (if j.succ < Perm.decomposeFin.symm ((e i).succ, e) j.succ then 1 else 0)
      = if j = i then 0 else if j < e j then 1 else 0 := by
    intro j
    rw [Perm.decomposeFin_symm_apply_succ]
    by_cases h : j = i
    · subst h; simp
    · have h2 : e j ≠ e i := fun h3 => h (e.injective h3)
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h3 => h2 (Fin.succ_injective _ h3))]
      simp [h]
  simp_rw [h1]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (a := i) _ (fun j => if j < e j then 1 else 0) (Finset.mem_univ i)]
  have h2 : ∑ x ∈ Finset.univ.erase i, (if x = i then 0 else if x < e x then 1 else 0)
      = ∑ x ∈ Finset.univ.erase i, (if x < e x then 1 else 0) :=
    Finset.sum_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
  rw [h2]
  simp
  ring

lemma sum_insert {n : ℕ} (e : Perm (Fin n)) :
    ∑ j : Fin n, (X : ℝ[X]) ^ exc (Perm.decomposeFin.symm (j.succ, e))
      = (n : ℝ[X]) * X * X ^ exc e + X * (1 - X) * derivative (X ^ exc e) := by
  rw [← Equiv.sum_comp e]
  have h : ∀ i : Fin n, (X : ℝ[X]) ^ exc (Perm.decomposeFin.symm ((e i).succ, e))
      = X ^ (exc e + 1) + (if i < e i then 1 else 0) * (X ^ exc e - X ^ (exc e + 1)) := by
    intro i
    have := exc_succ e i
    split_ifs at this ⊢ with h
    · rw [Nat.add_right_cancel this]; ring
    · simp only [add_zero] at this
      rw [this]; ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have h3 : ∑ i : Fin n, (if i < e i then (1 : ℝ[X]) else 0) = (exc e : ℝ[X]) := by
    simp [exc]
  rw [h3, derivative_X_pow]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (exc e) with h0 | h0
  · simp [h0]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    rw [hm]; simp; ring

lemma A_succ (n : ℕ) : A (n + 1) = (1 + (n : ℝ[X]) * X) * A n + X * (1 - X) * derivative (A n) := by
  unfold A
  rw [← Equiv.sum_comp Perm.decomposeFin.symm, Fintype.sum_prod_type_right, derivative_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fin.sum_univ_succ, exc_zero, sum_insert]
  ring

lemma D_succ (n : ℕ) : D (n + 1) = (1 - (n : ℝ[X]) * X) * D n - X * (1 - X) * derivative (D n) := by
  unfold D
  rw [← Equiv.sum_comp Perm.decomposeFin.symm, Fintype.sum_prod_type_right, derivative_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fin.sum_univ_succ, exc_zero]
  simp only [Perm.decomposeFin.symm_sign, Fin.succ_ne_zero, ite_true, ite_false]
  have : ∀ j : Fin n, ((((-1 : ℤˣ) * Perm.sign e : ℤˣ) : ℤ) : ℝ[X]) *
      X ^ exc (Perm.decomposeFin.symm (j.succ, e))
      = -((Perm.sign e : ℤ) : ℝ[X]) * X ^ exc (Perm.decomposeFin.symm (j.succ, e)) := by
    intro j; simp
  simp_rw [this]
  rw [← Finset.mul_sum, sum_insert]
  rcases Int.units_eq_one_or (Perm.sign e) with h | h <;> simp [h] <;> ring

lemma A_zero : A 0 = 1 := by simp [A, exc]
lemma D_zero : D 0 = 1 := by simp [D, exc]

lemma D_eq (m : ℕ) : D (m + 1) = (1 - X) ^ m := by
  induction m with
  | zero => rw [D_succ, D_zero]; simp
  | succ m ih =>
    rw [D_succ, ih]
    rcases m with _ | m
    · simp
    · simp [derivative_pow]; ring

/-! ### Coefficients, symmetry -/

/-- Eulerian numbers: `E m k` is the coefficient of `t^k` in `A (m+1)`. -/
def E : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | m + 1, k + 1 => (k + 2) * E m (k + 1) + (m + 1 - k) * E m k

lemma E_zero (m : ℕ) : E m 0 = 1 := by cases m <;> rfl

lemma E_succ (m k : ℕ) : E (m + 1) (k + 1) = (k + 2) * E m (k + 1) + (m + 1 - k) * E m k := rfl

lemma E_gt (m : ℕ) : ∀ k, m < k → E m k = 0 := by
  induction m with
  | zero => intro k hk; obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; rfl
  | succ m ih =>
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Nat.succ_eq_add_one, E_succ, ih _ (by omega), ih _ (by omega)]; ring

lemma E_self (m : ℕ) : E m m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [E_succ, ih, E_gt _ _ (by omega)]; ring

lemma E_symm (m : ℕ) : ∀ k j, k + j = m → E m k = E m j := by
  induction m with
  | zero => intro k j h; obtain ⟨rfl, rfl⟩ : k = 0 ∧ j = 0 := by omega
            rfl
  | succ m ih =>
    intro k j h
    rcases k with _ | k
    · obtain rfl : j = m + 1 := by omega
      rw [E_zero, E_self]
    · rcases j with _ | j
      · obtain rfl : k = m := by omega
        rw [E_zero, E_self]
      · rw [E_succ, E_succ, ih (k + 1) j (by omega), ih k (j + 1) (by omega)]
        have : (m : ℤ) = k + j + 1 := by
          have : m = k + j + 1 := by omega
          exact_mod_cast this
        rw [this]; ring

lemma A_coeff (m : ℕ) : ∀ k, (A (m + 1)).coeff k = (E m k : ℝ) := by
  induction m with
  | zero =>
    intro k
    rw [A_succ, A_zero]
    rcases k with _ | k <;> simp [E, coeff_one]
  | succ m ih =>
    intro k
    have h : A (m + 1 + 1) = A (m + 1) + ((m + 1 : ℕ) : ℝ[X]) * (A (m + 1) * X)
        + derivative (A (m + 1)) * X - derivative (A (m + 1)) * X * X := by
      rw [A_succ (m + 1)]; ring
    rw [h]
    rcases k with _ | k
    · simp [ih, E_zero]
    · rw [E_succ]
      simp only [coeff_sub, coeff_add, coeff_natCast_mul, coeff_mul_X, ih]
      rcases k with _ | k
      · simp [coeff_derivative, ih]; ring
      · simp only [coeff_mul_X, coeff_derivative, ih]; push_cast; ring

lemma A_natDegree (m : ℕ) : (A (m + 1)).natDegree ≤ m := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [A_coeff, E_gt _ _ hk]; simp

lemma A_eval (m : ℕ) (t : ℝ) :
    (A (m + 1)).eval t = ∑ k ∈ Finset.range (m + 1), (E m k : ℝ) * t ^ k := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (A_natDegree m))]
  simp [A_coeff]

lemma A_inv (m : ℕ) (t : ℝ) (ht : t ≠ 0) : (A (m + 1)).eval t = t ^ m * (A (m + 1)).eval t⁻¹ := by
  rw [A_eval, A_eval, ← Finset.sum_range_reflect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  have h1 : m + 1 - 1 - k = m - k := by omega
  rw [h1, E_symm m (m - k) k (by omega)]
  have : t ^ m = t ^ (m - k) * t ^ k := by rw [← pow_add]; congr 1; omega
  rw [this, inv_pow]
  field_simp

/-- **Conjecture 21** of U. Shankar, "Synchronicity of descent and excedance enumerators in the
alternating subgroup" (arXiv:2404.01783), exactly as printed: the polynomials `∑ₖ P_{n,k} tᵏ` and
`∑ₖ Q_{n,k} tᵏ`, where `P_{n,k}` and `Q_{n,k}` are the numbers of even and odd permutations of `[n]`
with `k` excedances, are all real-rooted for `n ≥ 5`. It fails at `n = 5` only: for `n ≥ 6` the
assertion is true (H. Tang and L. L. Liu, arXiv:2611.00912, Lemma 3.6, with Mantaci's theorem). -/
def Statement : Prop := ∀ n : ℕ, 5 ≤ n → RealRooted (evenPoly n) ∧ RealRooted (oddPoly n)

/-- At `n = 5` the even polynomial is not real-rooted. -/
theorem not_realRooted_five : ¬ RealRooted (evenPoly 5) := by
  intro h
  have e : (2 * evenPoly 5 : ℝ[X]) = 2 * (1 + 11 * X + 36 * X ^ 2 + 11 * X ^ 3 + X ^ 4) := by
    have hA : A 5 = 1 + 26 * X + 66 * X ^ 2 + 26 * X ^ 3 + X ^ 4 := by
      ext k
      rw [show (5 : ℕ) = 4 + 1 from rfl, A_coeff]
      rcases Nat.lt_or_ge k 5 with hk | hk
      · interval_cases k <;> norm_num [E, coeff_one, coeff_X, coeff_X_pow, coeff_ofNat_mul]
      · rw [E_gt 4 k (by omega)]
        have h0 : k ≠ 0 := by omega
        have h1 : 1 ≠ k := by omega
        have h2 : k ≠ 2 := by omega
        have h3 : k ≠ 3 := by omega
        have h4 : k ≠ 4 := by omega
        simp [coeff_one, coeff_X, coeff_X_pow, coeff_ofNat_mul, h0, h1, h2, h3, h4]
    rw [two_even, show (5 : ℕ) = 4 + 1 from rfl, D_eq, ← show (5 : ℕ) = 4 + 1 from rfl, hA]
    ring
  have e' : evenPoly 5 = 1 + 11 * X + 36 * X ^ 2 + 11 * X ^ 3 + X ^ 4 :=
    mul_left_cancel₀ (two_ne_zero) e
  -- all four complex zeros would be real, but the polynomial is positive on the real line
  have hpos : ∀ x : ℝ, 0 < 1 + 11 * x + 36 * x ^ 2 + 11 * x ^ 3 + x ^ 4 := by
    intro x
    nlinarith [sq_nonneg (x ^ 2 + 11 / 2 * x + 1), sq_nonneg x, sq_nonneg (x + 1),
      sq_nonneg (11 / 2 * x + 1)]
  obtain ⟨z, hz⟩ := Complex.exists_root (f := (evenPoly 5).map (algebraMap ℝ ℂ)) (by
    rw [degree_map, e']
    have : (1 + 11 * X + 36 * X ^ 2 + 11 * X ^ 3 + X ^ 4 : ℝ[X]).degree = 4 := by compute_degree!
    rw [this]; norm_num)
  have hz' : aeval z (evenPoly 5) = 0 := by rwa [IsRoot, eval_map_algebraMap] at hz
  have hr : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h z hz')
  rw [hr, e'] at hz'
  have := hpos z.re
  simp only [map_add, map_mul, map_one, map_pow, aeval_X, map_ofNat] at hz'
  have h0 : 1 + 11 * z.re + 36 * z.re ^ 2 + 11 * z.re ^ 3 + z.re ^ 4 = 0 := by exact_mod_cast hz'
  linarith

theorem solution : ¬ Statement := fun h => not_realRooted_five (h 5 le_rfl).1

end Swarm
