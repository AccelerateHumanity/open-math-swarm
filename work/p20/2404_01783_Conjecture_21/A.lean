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

/-! ### Counting roots -/

lemma realRooted_of_roots (f : ℝ[X]) (hf : f ≠ 0) (S : Finset ℝ) (hS : ∀ r ∈ S, f.eval r = 0)
    (hd : f.natDegree ≤ S.card + 1) : RealRooted f := by
  have h1 : S.val ≤ f.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro r hr
    exact (mem_roots hf).2 (hS r hr)
  obtain ⟨g, hg⟩ := (Multiset.prod_X_sub_C_dvd_iff_le_roots hf S.val).2 h1
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg; exact hf hg
  have hP : (S.val.map fun a => X - C a).prod ≠ 0 := by
    intro h; rw [h, zero_mul] at hg; exact hf hg
  have hdeg : g.natDegree ≤ 1 := by
    have h2 := congrArg natDegree hg
    rw [natDegree_mul hP hg0, natDegree_multiset_prod_X_sub_C_eq_card] at h2
    have : S.val.card = S.card := rfl
    omega
  intro z hz
  rw [hg, map_mul, mul_eq_zero] at hz
  rcases hz with hz | hz
  · rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at hz
    simp only [Multiset.map_map, Multiset.mem_map, Function.comp] at hz
    obtain ⟨a, _, ha⟩ := hz
    simp [sub_eq_zero] at ha
    simp [ha]
  · rw [eq_X_add_C_of_natDegree_le_one hdeg] at hz
    simp at hz
    have h3 := congrArg Complex.im hz
    have h4 := congrArg Complex.re hz
    simp at h3 h4
    rcases h3 with h3 | h3
    · rw [h3] at h4
      exfalso; apply hg0
      rw [eq_X_add_C_of_natDegree_le_one hdeg, h3]
      have : g.coeff 0 = 0 := by simpa using h4
      simp [this]
    · exact h3

/-- Sign changes at `N+1` points `0 = z 0 < z 1 < ... < z N` on the negative axis. -/
lemma realRooted_of_signs (f : ℝ[X]) (N : ℕ) (hN : 1 ≤ N) (hd : f.natDegree ≤ N + 1) (z : ℕ → ℝ)
    (hz : ∀ i < N, z i < z (i + 1)) (h0 : 0 ≤ f.eval (-z 0))
    (hs : ∀ i, 1 ≤ i → i ≤ N → 0 < (-1) ^ i * f.eval (-z i)) : RealRooted f := by
  have hf : f ≠ 0 := by rintro rfl; have := hs 1 le_rfl hN; simp at this
  have hs' : ∀ i, i ≤ N → 0 ≤ (-1) ^ i * f.eval (-z i) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | h
    · simpa using h0
    · exact (hs i h hi).le
  have key : ∀ i < N, ∃ r, z i ≤ r ∧ r < z (i + 1) ∧ f.eval (-r) = 0 := by
    intro i hi
    have hc : ContinuousOn (fun r => (-1) ^ i * f.eval (-r)) (Set.Icc (z i) (z (i + 1))) := by
      fun_prop
    have h1 := hs' i hi.le
    have h2 := hs (i + 1) (by omega) hi
    have h3 : (-1) ^ i * f.eval (-z (i + 1)) < 0 := by rw [pow_succ] at h2; linarith
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' (hz i hi).le hc ⟨h3.le, h1⟩
    simp only at hr0
    refine ⟨r, hr.1, lt_of_le_of_ne hr.2 ?_, ?_⟩
    · rintro rfl; linarith
    · rcases mul_eq_zero.1 hr0 with h | h
      · exact absurd h (by simp)
      · exact h
  choose! r hr1 hr2 hr3 using key
  have hmono : ∀ i j, i < j → j ≤ N → z i < z j := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      intro hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | rfl
      · exact (ih h (by omega)).trans (hz j (by omega))
      · exact hz i (by omega)
  have hlt : ∀ i j, i < j → j < N → r i < r j := by
    intro i j hij hj
    refine (hr2 i (by omega)).trans_le (le_trans ?_ (hr1 j hj))
    rcases Nat.lt_or_ge (i + 1) j with h | h
    · exact (hmono _ _ h hj.le).le
    · obtain rfl : i + 1 = j := by omega
      exact le_rfl
  have hinj : Set.InjOn (fun i => -r i) (Finset.range N : Set ℕ) := by
    intro i hi j hj h
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    simp only [neg_inj] at h
    rcases lt_trichotomy i j with h1 | h1 | h1
    · have := hlt i j h1 hj; linarith
    · exact h1
    · have := hlt j i h1 hi; linarith
  refine realRooted_of_roots f hf ((Finset.range N).image fun i => -r i) ?_ ?_
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    exact hr3 i (Finset.mem_range.1 hi)
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]; exact hd

/-- Test points in `(-1, 0)` at which `A n` dominates `(1-t)^(n-1)` with alternating signs. -/
def Good (n : ℕ) : Prop := ∃ x : ℕ → ℝ,
  (∀ k, 2 ≤ k → 2 * k ≤ n + 1 → 0 < x k ∧ x k < 1 ∧
    (1 + x k) ^ (n - 1) < (-1) ^ (k - 1) * (A n).eval (-x k)) ∧
  (∀ k, 2 ≤ k → 2 * (k + 1) ≤ n + 1 → x k < x (k + 1))

lemma realRooted_of_good (m : ℕ) (hm : 3 ≤ m) (h : Good (m + 1)) (ε : ℝ) (hε : |ε| = 1) :
    RealRooted (A (m + 1) + C ε * (1 - X) ^ m) := by
  obtain ⟨x, hx, hxm⟩ := h
  simp only [Nat.add_sub_cancel] at hx
  have hεl : -1 ≤ ε ∧ ε ≤ 1 := abs_le.1 hε.le
  let z : ℕ → ℝ := fun i => if i = 0 then 0 else
    if 2 * (i + 1) ≤ m + 2 then x (i + 1) else (x (m + 1 - i))⁻¹
  have hz : ∀ i, 1 ≤ i → i ≤ m - 1 →
      0 < z i ∧ (1 + z i) ^ m < (-1) ^ i * (A (m + 1)).eval (-z i) := by
    intro i h1 h2
    by_cases hi : 2 * (i + 1) ≤ m + 2
    · have := hx (i + 1) (by omega) (by omega)
      have hzi : z i = x (i + 1) := by simp [z, hi]; omega
      rw [hzi]
      exact ⟨this.1, by simpa using this.2.2⟩
    · obtain ⟨p1, p2, p3⟩ := hx (m + 1 - i) (by omega) (by omega)
      have hzi : z i = (x (m + 1 - i))⁻¹ := by simp [z, hi]; omega
      rw [hzi]
      set y := x (m + 1 - i)
      refine ⟨by positivity, ?_⟩
      rw [A_inv m (-y⁻¹) (by simp [p1.ne'])]
      have e1 : (-y⁻¹)⁻¹ = -y := by rw [inv_neg, inv_inv]
      rw [e1]
      have e2 : (1 + y⁻¹) ^ m = (y⁻¹) ^ m * (1 + y) ^ m := by
        rw [← mul_pow]; congr 1; field_simp; ring
      have e3 : (-1 : ℝ) ^ i * ((-y⁻¹) ^ m * (A (m + 1)).eval (-y))
          = (y⁻¹) ^ m * ((-1) ^ (m + 1 - i - 1) * (A (m + 1)).eval (-y)) := by
        rw [neg_pow y⁻¹]
        have : (-1 : ℝ) ^ i * (-1) ^ m = (-1) ^ (m + 1 - i - 1) := by
          rw [← pow_add]
          have : i + m = (m + 1 - i - 1) + 2 * i := by omega
          rw [this, pow_add, pow_mul]; simp
        rw [← this]; ring
      rw [e2, e3]
      exact mul_lt_mul_of_pos_left p3 (by positivity)
  have hev : ∀ t : ℝ, (A (m + 1) + C ε * (1 - X) ^ m).eval (-t)
      = (A (m + 1)).eval (-t) + ε * (1 + t) ^ m := by intro t; simp
  refine realRooted_of_signs _ (m - 1) (by omega) ?_ z ?_ ?_ ?_
  · refine (natDegree_add_le _ _).trans (max_le ((A_natDegree m).trans (by omega)) ?_)
    refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
    have : (1 - X : ℝ[X]).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans ?_; simp
    calc m * _ ≤ m * 1 := Nat.mul_le_mul_left _ this
      _ ≤ _ := by omega
  · intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · have := (hz 1 le_rfl (by omega)).1
      simpa [z] using this
    · by_cases h1 : 2 * (i + 1 + 1) ≤ m + 2
      · have h2 : 2 * (i + 1) ≤ m + 2 := by omega
        have := hxm (i + 1) (by omega) (by omega)
        simp only [z, h1, h2, ite_true]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact this
      · by_cases h2 : 2 * (i + 1) ≤ m + 2
        · simp only [z, h1, h2, ite_true, ite_false]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          have p := hx (i + 1) (by omega) (by omega)
          have q := hx (m + 1 - (i + 1)) (by omega) (by omega)
          exact p.2.1.trans ((one_lt_inv₀ q.1).2 q.2.1)
        · simp only [z, h1, h2, ite_false]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          have q := hx (m + 1 - (i + 1)) (by omega) (by omega)
          have := hxm (m + 1 - (i + 1)) (by omega) (by omega)
          have e : m + 1 - (i + 1) + 1 = m + 1 - i := by omega
          rw [e] at this
          exact inv_strictAnti₀ q.1 this
  · rw [hev]
    have : (A (m + 1)).eval 0 = 1 := by
      rw [← coeff_zero_eq_eval_zero, A_coeff, E_zero]; simp
    simp [z, this]; linarith
  · intro i h1 h2
    obtain ⟨p1, p2⟩ := hz i h1 h2
    rw [hev, mul_add]
    have h3 : 0 < (1 + z i) ^ m := by positivity
    have h4 : |(-1) ^ i * (ε * (1 + z i) ^ m)| = (1 + z i) ^ m := by
      rw [abs_mul, abs_mul, hε, abs_pow, abs_neg, abs_one, one_pow, one_mul, one_mul,
        abs_of_pos h3]
    have := neg_abs_le ((-1) ^ i * (ε * (1 + z i) ^ m))
    linarith

lemma realRooted_two_mul {p : ℝ[X]} (h : RealRooted (2 * p)) : RealRooted p := by
  intro z hz
  exact h z (by rw [map_mul, hz, mul_zero])

lemma main_of_good (n : ℕ) (hn : 6 ≤ n) (h : Good n) :
    RealRooted (evenPoly n) ∧ RealRooted (oddPoly n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  constructor <;> apply realRooted_two_mul
  · rw [two_even, D_eq]
    simpa using realRooted_of_good m (by omega) h 1 (by simp)
  · rw [two_odd, D_eq]
    simpa [sub_eq_add_neg] using realRooted_of_good m (by omega) h (-1) (by simp)
