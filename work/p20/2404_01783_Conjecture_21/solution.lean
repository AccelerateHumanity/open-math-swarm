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

/-! ### Generating function -/

lemma summable_aux (n : ℕ) (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    Summable fun j : ℕ => ((j : ℝ) + 1) ^ n * (-x) ^ j := by
  have h := summable_pow_mul_geometric_of_norm_lt_one n (r := -x)
    (by rw [norm_neg, Real.norm_eq_abs, abs_of_pos h0]; exact h1)
  have h2 := ((summable_nat_add_iff 1).2 h).mul_left (-x)⁻¹
  refine h2.congr fun j => ?_
  have : (-x) ≠ 0 := by linarith
  push_cast
  rw [pow_succ]; field_simp

/-- Multiplying a power series by `1 - X` multiplies its value by `1 - t`. -/
lemma tsum_one_sub_mul (F : PowerSeries ℝ) (t v : ℝ)
    (h : HasSum (fun j => PowerSeries.coeff j F * t ^ j) v) :
    HasSum (fun j => PowerSeries.coeff j ((1 - PowerSeries.X) * F) * t ^ j) ((1 - t) * v) := by
  have h2 : HasSum (fun j => PowerSeries.coeff j (PowerSeries.X * F) * t ^ j) (t * v) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, PowerSeries.coeff_zero_X_mul, zero_mul, sub_zero,
      PowerSeries.coeff_succ_X_mul]
    refine (h.mul_left t).congr_fun ?_
    intro j; rw [pow_succ]; ring
  have := h.sub h2
  rw [show (1 - t) * v = v - t * v by ring]
  refine this.congr_fun fun j => ?_
  rw [sub_mul, one_mul, map_sub, sub_mul]

noncomputable def W (n : ℕ) : PowerSeries ℝ := PowerSeries.mk fun j => ((j : ℝ) + 1) ^ n

lemma W_succ (n : ℕ) : W (n + 1) = W n + PowerSeries.X * PowerSeries.derivative (R := ℝ) (W n) := by
  ext j
  rcases j with _ | j
  · simp [W]
  · rw [map_add, PowerSeries.coeff_succ_X_mul]
    simp [W, PowerSeries.coeff_derivative]; ring

lemma W_eq (n : ℕ) : (1 - PowerSeries.X) ^ (n + 1) * W n = (A n : PowerSeries ℝ) := by
  induction n with
  | zero =>
    rw [A_zero]
    have : W 0 = PowerSeries.mk 1 := by ext; simp [W]
    rw [this, zero_add, pow_one, mul_comm, PowerSeries.mk_one_mul_one_sub_eq_one]; simp
  | succ n ih =>
    have hd : PowerSeries.derivative (R := ℝ) (A n : PowerSeries ℝ)
        = (derivative (A n) : ℝ[X]) := PowerSeries.derivative_coe _
    have hcast : (((n : ℝ[X])) : PowerSeries ℝ) = (n : PowerSeries ℝ) :=
      map_natCast (Polynomial.coeToPowerSeries.ringHom (R := ℝ)) n
    rw [A_succ]
    push_cast
    rw [hcast]
    rw [← hd, ← ih, W_succ, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [map_sub, PowerSeries.derivative_X, smul_eq_mul, nsmul_eq_mul,
      Nat.add_sub_cancel, Derivation.map_one_eq_zero]
    push_cast
    ring

lemma A_gf (n : ℕ) (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    (A n).eval (-x) = (1 + x) ^ (n + 1) * ∑' j : ℕ, ((j : ℝ) + 1) ^ n * (-x) ^ j := by
  have key : ∀ m : ℕ, HasSum (fun j => PowerSeries.coeff j ((1 - PowerSeries.X) ^ m * W n) * (-x) ^ j)
      ((1 + x) ^ m * ∑' j : ℕ, ((j : ℝ) + 1) ^ n * (-x) ^ j) := by
    intro m
    induction m with
    | zero => simpa [W] using (summable_aux n x h0 h1).hasSum
    | succ m ih =>
      have := tsum_one_sub_mul _ _ _ ih
      rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
      simpa using this
  have h := key (n + 1)
  rw [W_eq] at h
  have h2 : HasSum (fun j => PowerSeries.coeff j (A n : PowerSeries ℝ) * (-x) ^ j)
      ((A n).eval (-x)) := by
    rw [eval_eq_sum_range]
    simp only [Polynomial.coeff_coe]
    refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
    rw [coeff_eq_zero_of_natDegree_lt (by simpa using hj), zero_mul]
  exact h2.unique h

/-! ### Test points near zero: one term of the series dominates -/

lemma dominant (n k : ℕ) (hk : 2 ≤ k) (u v x r : ℝ) (hu : u = (((k : ℝ) - 1) / k) ^ n)
    (hv : v = (((k : ℝ) + 1) / k) ^ n) (hx0 : 0 < x) (hx1 : x < 1) (hr : r ≤ 1 / 4)
    (h1 : r * x = u) (h2 : v * x = r) :
    1 < (-1) ^ (k - 1) * ∑' j : ℕ, ((j : ℝ) + 1) ^ n * (-x) ^ j := by
  have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hu0 : 0 < u := by rw [hu]; apply pow_pos; apply div_pos <;> linarith
  have hr0 : 0 < r := by
    by_contra h; push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h hx0.le; linarith
  set M : ℝ := (k : ℝ) ^ n * x ^ (k - 1) with hM
  have hM0 : 0 < M := by positivity
  -- terms before the peak
  have before : ∀ i, i ≤ k - 1 → ((k : ℝ) - i) ^ n * x ^ (k - 1 - i) ≤ M * r ^ i := by
    intro i hi
    have hik : (i : ℝ) ≤ k - 1 := by
      have : i + 1 ≤ k := by omega
      have : (i : ℝ) + 1 ≤ k := by exact_mod_cast this
      linarith
    have b : ((k : ℝ) - i) / k ≤ (((k : ℝ) - 1) / k) ^ i := by
      have := one_add_mul_le_pow (a := -(1 / (k : ℝ))) (by
        have : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith) i
      calc ((k : ℝ) - i) / k = 1 + i * -(1 / (k : ℝ)) := by field_simp; ring
        _ ≤ _ := this
        _ = _ := by congr 1; field_simp; ring
    have b2 : (((k : ℝ) - i) / k) ^ n ≤ u ^ i := by
      rw [hu, ← pow_mul, mul_comm n i, pow_mul]
      exact pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) b n
    have e : x ^ (k - 1) = x ^ (k - 1 - i) * x ^ i := by rw [← pow_add]; congr 1; omega
    calc ((k : ℝ) - i) ^ n * x ^ (k - 1 - i)
        = (k : ℝ) ^ n * (((k : ℝ) - i) / k) ^ n * x ^ (k - 1 - i) := by
          rw [← mul_pow]; congr 2; field_simp
      _ ≤ (k : ℝ) ^ n * u ^ i * x ^ (k - 1 - i) := by gcongr
      _ = M * r ^ i := by rw [← h1, hM, e, mul_pow]; ring
  have after : ∀ i : ℕ, ((k : ℝ) + i) ^ n * x ^ (k - 1 + i) ≤ M * r ^ i := by
    intro i
    have b : ((k : ℝ) + i) / k ≤ (((k : ℝ) + 1) / k) ^ i := by
      have := one_add_mul_le_pow (a := (1 / (k : ℝ))) (by
        have : 0 ≤ 1 / (k : ℝ) := by positivity
        linarith) i
      calc ((k : ℝ) + i) / k = 1 + i * (1 / (k : ℝ)) := by field_simp
        _ ≤ _ := this
        _ = _ := by congr 1; field_simp
    have b2 : (((k : ℝ) + i) / k) ^ n ≤ v ^ i := by
      rw [hv, ← pow_mul, mul_comm n i, pow_mul]
      exact pow_le_pow_left₀ (by positivity) b n
    calc ((k : ℝ) + i) ^ n * x ^ (k - 1 + i)
        = (k : ℝ) ^ n * (((k : ℝ) + i) / k) ^ n * x ^ (k - 1 + i) := by
          rw [← mul_pow]; congr 2; field_simp
      _ ≤ (k : ℝ) ^ n * v ^ i * x ^ (k - 1 + i) := by gcongr
      _ = M * r ^ i := by rw [← h2, hM, pow_add, mul_pow]; ring
  have hM4 : 4 ≤ M := by
    have h := before (k - 1) le_rfl
    have e : ((k : ℝ) - ((k - 1 : ℕ) : ℝ)) = 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [e] at h
    simp only [one_pow, Nat.sub_self, pow_zero, mul_one] at h
    have h3 : r ^ (k - 1) ≤ r := by
      calc r ^ (k - 1) ≤ r ^ 1 := pow_le_pow_of_le_one hr0.le (by linarith) (by omega)
        _ = r := pow_one r
    have h4 : M * r ^ (k - 1) ≤ M * (1 / 4) := by gcongr; exact h3.trans hr
    linarith
  set f : ℕ → ℝ := fun j => ((j : ℝ) + 1) ^ n * (-x) ^ j with hf
  have hsum : Summable f := summable_aux n x hx0 hx1
  have hs := hsum.sum_add_tsum_nat_add k
  have hgeo : HasSum (fun i : ℕ => M * r ^ (i + 1)) (M * (r / (1 - r))) := by
    have := (hasSum_geometric_of_lt_one hr0.le (by linarith : r < 1)).mul_left (M * r)
    rw [show M * (r / (1 - r)) = M * r * (1 - r)⁻¹ by rw [div_eq_mul_inv]; ring]
    refine this.congr_fun fun i => ?_
    rw [pow_succ]; ring
  have habs : ∀ j, |f j| = ((j : ℝ) + 1) ^ n * x ^ j := by
    intro j
    simp only [hf]
    rw [abs_mul, abs_pow, abs_pow, abs_neg, abs_of_pos hx0, abs_of_nonneg (by positivity)]
  have tail : |∑' i, f (i + k)| ≤ M * (r / (1 - r)) := by
    rw [← Real.norm_eq_abs]
    refine tsum_of_norm_bounded hgeo fun i => ?_
    rw [Real.norm_eq_abs, habs]
    have := after (i + 1)
    have e : k - 1 + (i + 1) = i + k := by omega
    rw [e] at this
    refine le_trans (le_of_eq ?_) this
    push_cast; ring
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  have head : |∑ j ∈ Finset.range l, f j| ≤ M * (r / (1 - r)) := by
    rw [← Finset.sum_range_reflect]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (Finset.sum_le_sum (g := fun i => M * r ^ (i + 1)) fun i hi => ?_)
      (sum_le_hasSum _ (fun i _ => by positivity) hgeo)
    have hi := Finset.mem_range.1 hi
    rw [habs]
    have := before (i + 1) (by omega)
    have e : l - 1 - i = l - (i + 1) := by omega
    rw [e]
    refine le_trans (le_of_eq ?_) this
    congr 2
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have peak : (-1) ^ l * f l = M := by
    simp only [hf, hM]
    rw [neg_pow x]
    have : ((-1 : ℝ) ^ l) * (-1) ^ l = 1 := by rw [← mul_pow]; simp
    push_cast
    linear_combination ((l : ℝ) + 1) ^ n * x ^ l * this
  have hq : r / (1 - r) ≤ 1 / 3 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hq2 : M * (r / (1 - r)) ≤ M * (1 / 3) := by gcongr
  rw [← hs, Finset.sum_range_succ, mul_add, mul_add, peak]
  have s1 : |(-1 : ℝ) ^ l * ∑ j ∈ Finset.range l, f j| ≤ M * (1 / 3) := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact head.trans hq2
  have s2 : |(-1 : ℝ) ^ l * ∑' i, f (i + (l + 1))| ≤ M * (1 / 3) := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact tail.trans hq2
  have := neg_abs_le ((-1 : ℝ) ^ l * ∑ j ∈ Finset.range l, f j)
  have := neg_abs_le ((-1 : ℝ) ^ l * ∑' i, f (i + (l + 1)))
  linarith

/-- Test point for small `k`. -/
noncomputable def xd (n k : ℕ) : ℝ := Real.sqrt ((((k : ℝ) - 1) / (k + 1)) ^ n)

lemma direct (n k : ℕ) (hn : 45 ≤ n) (hk : 2 ≤ k) (h4 : 4 * k ^ 2 ≤ n + 1) :
    0 < xd n k ∧ xd n k < 1 ∧
      1 < (-1) ^ (k - 1) * ∑' j : ℕ, ((j : ℝ) + 1) ^ n * (-xd n k) ^ j := by
  have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hu0 : 0 < (((k : ℝ) - 1) / k) ^ n := by apply pow_pos; apply div_pos <;> linarith
  have hv0 : 0 < (((k : ℝ) + 1) / k) ^ n := by positivity
  have hw : 0 < ((k : ℝ) - 1) / (k + 1) := by apply div_pos <;> linarith
  have hx0 : 0 < xd n k := Real.sqrt_pos.2 (pow_pos hw n)
  have hx1 : xd n k < 1 := by
    rw [xd, Real.sqrt_lt' one_pos, one_pow]
    apply pow_lt_one₀ hw.le _ (by omega)
    rw [div_lt_one (by linarith)]; linarith
  have hsq : xd n k ^ 2 = (((k : ℝ) - 1) / (k + 1)) ^ n := Real.sq_sqrt (pow_pos hw n).le
  have huv : (((k : ℝ) + 1) / k) ^ n * xd n k ^ 2 = (((k : ℝ) - 1) / k) ^ n := by
    rw [hsq, ← mul_pow]; congr 1; field_simp
  refine ⟨hx0, hx1, ?_⟩
  refine dominant n k hk _ _ (xd n k) ((((k : ℝ) + 1) / k) ^ n * xd n k) rfl rfl hx0 hx1 ?_ ?_ rfl
  · refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    have e : ((((k : ℝ) + 1) / k) ^ n * xd n k) ^ 2 = (1 - 1 / (k : ℝ) ^ 2) ^ n := by
      rw [mul_pow, sq (((((k : ℝ) + 1) / k)) ^ n), mul_assoc, huv, ← mul_pow]
      congr 1; field_simp; ring
    rw [e]
    have hkk : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    have h5 : 1 - 1 / (k : ℝ) ^ 2 ≤ Real.exp (-(1 / (k : ℝ) ^ 2)) := by
      have := Real.add_one_le_exp (-(1 / (k : ℝ) ^ 2)); linarith
    have h6 : (0 : ℝ) ≤ 1 - 1 / (k : ℝ) ^ 2 := by
      rw [sub_nonneg, div_le_one hkk]; nlinarith
    have h7 : (3 : ℝ) ≤ n * (1 / (k : ℝ) ^ 2) := by
      rw [mul_one_div, le_div_iff₀ hkk]
      have a1 : 4 * (k : ℝ) ^ 2 ≤ n + 1 := by exact_mod_cast h4
      have a2 : (45 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h8 : (16 : ℝ) ≤ Real.exp 3 := by
      have : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      calc (16 : ℝ) ≤ 2.7 ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := by gcongr
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    calc (1 - 1 / (k : ℝ) ^ 2) ^ n ≤ Real.exp (-(1 / (k : ℝ) ^ 2)) ^ n := by gcongr
      _ = Real.exp (-(n * (1 / (k : ℝ) ^ 2))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-3) := Real.exp_le_exp.2 (by linarith)
      _ = (Real.exp 3)⁻¹ := Real.exp_neg 3
      _ ≤ 16⁻¹ := by gcongr
      _ = (1 / 4) ^ 2 := by norm_num
  · rw [mul_assoc, ← sq, huv]

/-! ### Test points in the centre: Lipschitz's formula -/

lemma hasSum_tele (c : ℝ) (hc : 0 ≤ c) :
    HasSum (fun j : ℕ => c / (((j : ℝ) + 1) * (j + 2))) c := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => by positivity)]
  have h : ∀ N : ℕ, ∑ j ∈ Finset.range N, c / (((j : ℝ) + 1) * (j + 2)) = c - c * (1 / ((N : ℝ) + 1)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; field_simp; ring
  simp_rw [h]
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c
  simpa using this.const_sub c

/-- The normalised lattice points `2 sin θ (z + d)`. -/
noncomputable def w (θ : ℝ) (d : ℤ) : ℂ := (Real.sin θ * (1 + 2 * d) : ℝ) + (Real.cos θ : ℝ) * Complex.I

lemma w_norm_sq (θ : ℝ) (d : ℤ) : ‖w θ d‖ ^ 2 = 1 + 4 * (d * (d + 1)) * Real.sin θ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, w, Complex.normSq_add_mul_I]
  have := Real.sin_sq_add_cos_sq θ
  linear_combination this

lemma w_bound (θ : ℝ) (hθ : 0 < Real.sin θ) (p : ℕ) (hp : 2 ≤ p) (d : ℤ) (j : ℕ)
    (hd : (d : ℝ) * (d + 1) = ((j : ℝ) + 1) * (j + 2)) :
    ‖1 / w θ d ^ p‖ ≤ (1 / (2 * p * Real.sin θ ^ 2)) / (((j : ℝ) + 1) * (j + 2)) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 := w_norm_sq θ d
  rw [hd] at h1
  set s : ℝ := 4 * (((j : ℝ) + 1) * (j + 2)) * Real.sin θ ^ 2 with hs
  have hs0 : 0 < s := by positivity
  have h2 : 1 + (p / 2 : ℝ) * s ≤ ‖w θ d‖ ^ p := by
    have := one_add_mul_self_le_rpow_one_add (s := s) (by linarith) (p := (p / 2 : ℝ)) (by linarith)
    refine this.trans (le_of_eq ?_)
    rw [← h1, ← Real.rpow_natCast (‖w θ d‖) 2, ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_natCast]
    congr 1; push_cast; ring
  rw [norm_div, norm_one, norm_pow, div_div]
  apply one_div_le_one_div_of_le (by positivity)
  refine le_trans (le_of_eq ?_) ((le_add_of_nonneg_left zero_le_one).trans h2)
  rw [hs]; ring

set_option maxHeartbeats 1000000 in
lemma lipschitz (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) (h0 : 0 < θ) (h1 : θ < Real.pi / 2) :
    ∃ T : ℝ, |T| ≤ 1 / ((n + 1 : ℕ) * Real.sin θ ^ 2) ∧
      (∑' m : ℕ, (m : ℝ) ^ n * (-Real.exp (-(Real.pi * Real.cos θ / Real.sin θ))) ^ m)
        * Real.pi ^ (n + 1)
      = n.factorial * Real.sin θ ^ (n + 1) * (2 * Real.cos ((n + 1 : ℕ) * θ) + T) := by
  have hS : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hC : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have hπ := Real.pi_pos
  set S := Real.sin θ with hSd
  set p := n + 1 with hp
  let z : UpperHalfPlane := ⟨((1 / 2 : ℝ) : ℂ) + ((Real.cos θ / (2 * S) : ℝ) : ℂ) * Complex.I, by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.I_re]
    have : 0 < Real.cos θ / (2 * S) := by positivity
    linarith⟩
  have hz : (z : ℂ) = ((1 / 2 : ℝ) : ℂ) + ((Real.cos θ / (2 * S) : ℝ) : ℂ) * Complex.I := rfl
  have hSc : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have hid := EisensteinSeries.qExpansion_identity hn z
  have hq : Complex.exp (2 * Real.pi * Complex.I * z)
      = ((-Real.exp (-(Real.pi * Real.cos θ / S)) : ℝ) : ℂ) := by
    have : 2 * (Real.pi : ℂ) * Complex.I * z
        = Real.pi * Complex.I + ((-(Real.pi * Real.cos θ / S) : ℝ) : ℂ) := by
      rw [hz]; push_cast; field_simp
      linear_combination Complex.cos θ * Complex.I_sq
    rw [this, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]; push_cast; ring
  rw [hq] at hid
  have hw : ∀ d : ℤ, 1 / ((z : ℂ) + d) ^ p = (2 * S) ^ p * (1 / w θ d ^ p) := by
    intro d
    have : w θ d = 2 * S * ((z : ℂ) + d) := by
      rw [hz, w]; push_cast; field_simp; rw [hSd]; push_cast; ring
    rw [this, mul_pow (2 * (S : ℂ))]
    have h3 : (2 * (S : ℂ)) ^ p ≠ 0 := pow_ne_zero _ (by simpa using hSc)
    field_simp
  simp only [← hp] at hid
  simp_rw [hw] at hid
  rw [tsum_mul_left] at hid
  -- split the lattice sum
  have hp2 : 2 ≤ p := by omega
  have hp0 : (0 : ℝ) < p := by positivity
  set c : ℝ := 1 / (2 * p * S ^ 2) with hc
  have hc0 : 0 ≤ c := by positivity
  have b1 : ∀ j : ℕ, ‖1 / w θ ((j + 1 : ℕ) : ℤ) ^ p‖ ≤ c / (((j : ℝ) + 1) * (j + 2)) := fun j =>
    w_bound θ hS p hp2 _ j (by push_cast; ring)
  have b2 : ∀ j : ℕ, ‖1 / w θ (-(((j + 1 : ℕ) : ℤ) + 1)) ^ p‖ ≤ c / (((j : ℝ) + 1) * (j + 2)) := fun j =>
    w_bound θ hS p hp2 _ j (by push_cast; ring)
  have s1 : Summable fun j : ℕ => 1 / w θ ((j + 1 : ℕ) : ℤ) ^ p :=
    Summable.of_norm_bounded (hasSum_tele c hc0).summable b1
  have s2 : Summable fun j : ℕ => 1 / w θ (-(((j + 1 : ℕ) : ℤ) + 1)) ^ p :=
    Summable.of_norm_bounded (hasSum_tele c hc0).summable b2
  have s1' : Summable fun j : ℕ => 1 / w θ (j : ℤ) ^ p := (summable_nat_add_iff 1).1 s1
  have s2' : Summable fun j : ℕ => 1 / w θ (-((j : ℤ) + 1)) ^ p :=
    (summable_nat_add_iff (f := fun j : ℕ => 1 / w θ (-((j : ℤ) + 1)) ^ p) 1).1 s2
  rw [tsum_of_nat_of_neg_add_one s1' s2', s1'.tsum_eq_zero_add, s2'.tsum_eq_zero_add] at hid
  set T1 := ∑' j : ℕ, 1 / w θ ((j + 1 : ℕ) : ℤ) ^ p with hT1
  set T2 := ∑' j : ℕ, 1 / w θ (-(((j + 1 : ℕ) : ℤ) + 1)) ^ p with hT2
  have n1 : ‖T1‖ ≤ c := tsum_of_norm_bounded (hasSum_tele c hc0) b1
  have n2 : ‖T2‖ ≤ c := tsum_of_norm_bounded (hasSum_tele c hc0) b2
  have w0 : w θ ((0 : ℕ) : ℤ) = Complex.I * Complex.exp (-(θ * Complex.I)) := by
    rw [w, ← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    linear_combination (Complex.sin θ) * Complex.I_sq
  have w1 : w θ (-(((0 : ℕ) : ℤ) + 1)) = Complex.I * Complex.exp (θ * Complex.I) := by
    rw [w, Complex.exp_mul_I]
    push_cast
    linear_combination -(Complex.sin θ) * Complex.I_sq
  have hI : Complex.I ^ p ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have u0 : Complex.I ^ p * (1 / w θ ((0 : ℕ) : ℤ) ^ p) = Complex.exp ((p * θ : ℝ) * Complex.I) := by
    rw [w0, mul_pow, ← Complex.exp_nat_mul]
    have : (p : ℂ) * -(θ * Complex.I) = -((p * θ : ℝ) * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_neg]
    field_simp
  have u1 : Complex.I ^ p * (1 / w θ (-(((0 : ℕ) : ℤ) + 1)) ^ p)
      = Complex.exp (-(p * θ : ℝ) * Complex.I) := by
    rw [w1, mul_pow, ← Complex.exp_nat_mul]
    have : (p : ℂ) * (θ * Complex.I) = -(-(p * θ : ℝ) * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_neg]
    field_simp
  have hcos : Complex.exp ((p * θ : ℝ) * Complex.I) + Complex.exp (-(p * θ : ℝ) * Complex.I)
      = ((2 * Real.cos (p * θ) : ℝ) : ℂ) := by
    have := Complex.two_cos (((p * θ : ℝ)) : ℂ)
    rw [← this]; push_cast; ring
  refine ⟨(Complex.I ^ p * (T1 + T2)).re, ?_, ?_⟩
  · refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    refine (norm_add_le _ _).trans ((add_le_add n1 n2).trans (le_of_eq ?_))
    rw [hc]; field_simp; ring
  · set V : ℝ := ∑' m : ℕ, (m : ℝ) ^ n * (-Real.exp (-(Real.pi * Real.cos θ / S))) ^ m with hV
    have hVc : (∑' m : ℕ, (m : ℂ) ^ n * ((-Real.exp (-(Real.pi * Real.cos θ / S)) : ℝ) : ℂ) ^ m)
        = (V : ℂ) := by rw [hV]; push_cast; rfl
    rw [hVc] at hid
    have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hII : (-2 * (Real.pi : ℂ) * Complex.I) ^ p * Complex.I ^ p = (2 * Real.pi) ^ p := by
      rw [← mul_pow]; congr 1
      linear_combination -2 * (Real.pi : ℂ) * Complex.I_sq
    have e1 : (2 * (S : ℂ)) ^ p * (((2 * Real.cos (p * θ) : ℝ) : ℂ) + Complex.I ^ p * (T1 + T2))
        = (2 * Real.pi) ^ p / n.factorial * V := by
      rw [← hII, ← hcos, ← u0, ← u1]
      linear_combination Complex.I ^ p * hid
    have e2 : (((V * Real.pi ^ p) : ℝ) : ℂ) = ((n.factorial * S ^ p : ℝ) : ℂ) *
        (((2 * Real.cos (p * θ) : ℝ) : ℂ) + Complex.I ^ p * (T1 + T2)) := by
      have h2 : (2 : ℂ) ^ p ≠ 0 := pow_ne_zero _ two_ne_zero
      rw [mul_pow, mul_pow] at e1
      field_simp at e1
      push_cast at e1 ⊢
      linear_combination -e1
    have e3 := congrArg Complex.re e2
    rw [Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re] at e3
    exact e3

lemma factorial_bound (n : ℕ) (hn : 45 ≤ n) :
    (5 * ((n : ℝ) + 1)) ^ (n + 1) ≤ (2 * (n.factorial : ℝ)) ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ n hn ih =>
    have hn' : (45 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) ≤ 3 := by
      have : 1 + 1 / ((n : ℝ) + 1) ≤ Real.exp (1 / ((n : ℝ) + 1)) := by
        have := Real.add_one_le_exp (1 / ((n : ℝ) + 1)); linarith
      calc _ ≤ Real.exp (1 / ((n : ℝ) + 1)) ^ (n + 1) := by gcongr
        _ = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
        _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have h2 : (5 * (((n + 1 : ℕ) : ℝ) + 1)) ^ (n + 1 + 1)
        = (5 * ((n : ℝ) + 1)) ^ (n + 1) * (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) * (5 * ((n : ℝ) + 2)) := by
      rw [← mul_pow, pow_succ]
      congr 1
      · congr 1; push_cast; field_simp
      · push_cast; ring
    rw [h2, Nat.factorial_succ]
    push_cast
    calc _ ≤ (2 * (n.factorial : ℝ)) ^ 2 * 3 * (5 * ((n : ℝ) + 2)) := by gcongr
      _ = (2 * (n.factorial : ℝ)) ^ 2 * (15 * (n + 2)) := by ring
      _ ≤ (2 * (n.factorial : ℝ)) ^ 2 * ((n : ℝ) + 1) ^ 2 := by gcongr; nlinarith
      _ = _ := by ring

/-- The angle of the `k`-th central test point. -/
noncomputable def th (n k : ℕ) : ℝ := (k * Real.pi - Real.pi / 6) / ((n + 1 : ℕ) : ℝ)

/-- The `k`-th central test point. -/
noncomputable def xc (n k : ℕ) : ℝ :=
  Real.exp (-(Real.pi * Real.cos (th n k) / Real.sin (th n k)))

lemma th_mem (n k : ℕ) (hk : 2 ≤ k) (h : 2 * k ≤ n + 1) : 0 < th n k ∧ th n k < Real.pi / 2 := by
  have hπ := Real.pi_pos
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h' : 2 * (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast h
  have hp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  constructor
  · apply div_pos _ hp; nlinarith
  · rw [th, div_lt_iff₀ hp]; nlinarith

lemma cos_th (n k : ℕ) : (-1) ^ k * Real.cos ((n + 1 : ℕ) * th n k) = Real.sqrt 3 / 2 := by
  have hp : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have : ((n + 1 : ℕ) : ℝ) * th n k = k * Real.pi - Real.pi / 6 := by rw [th]; field_simp
  rw [this, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, Real.cos_pi_div_six, zero_mul,
    add_zero, ← mul_assoc, ← mul_pow]
  simp

/-- `cot θ < 1/θ`. -/
lemma cot_lt (n k : ℕ) (hk : 2 ≤ k) (h : 2 * k ≤ n + 1) :
    Real.pi * Real.cos (th n k) / Real.sin (th n k) < (n + 1) / (k - 1 / 6) := by
  obtain ⟨h0, h1⟩ := th_mem n k hk h
  have hπ := Real.pi_pos
  have hS : 0 < Real.sin (th n k) := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hC : 0 < Real.cos (th n k) := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have ht := Real.lt_tan h0 h1
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hC] at ht
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkk : (0 : ℝ) < k - 1 / 6 := by linarith
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have e : th n k * ((n : ℝ) + 1) = Real.pi * (k - 1 / 6) := by
    rw [th]; push_cast; field_simp
  rw [div_lt_div_iff₀ hS hkk]
  calc Real.pi * Real.cos (th n k) * (k - 1 / 6) = (th n k * Real.cos (th n k)) * (n + 1) := by
        linear_combination -Real.cos (th n k) * e
    _ < Real.sin (th n k) * (n + 1) := by gcongr
    _ = _ := by ring

lemma central (n k : ℕ) (hn : 45 ≤ n) (hk : 2 ≤ k) (h : 2 * k ≤ n + 1) (h4 : n + 1 < 4 * k ^ 2) :
    0 < xc n k ∧ xc n k < 1 ∧
      1 / 4 < (-1) ^ k * ∑' m : ℕ, (m : ℝ) ^ n * (-xc n k) ^ m := by
  obtain ⟨h0, h1⟩ := th_mem n k hk h
  have hπ := Real.pi_pos
  have hS : 0 < Real.sin (th n k) := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hC : 0 < Real.cos (th n k) := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hcot := cot_lt n k hk h
  refine ⟨Real.exp_pos _, by rw [xc, Real.exp_lt_one_iff]; simp only [neg_lt_zero]; positivity, ?_⟩
  obtain ⟨T, hT, hV⟩ := lipschitz n (by omega) (th n k) h0 h1
  change (∑' m : ℕ, (m : ℝ) ^ n * (-xc n k) ^ m) * _ = _ at hV
  set V := ∑' m : ℕ, (m : ℝ) ^ n * (-xc n k) ^ m
  set S := Real.sin (th n k) with hSd
  set c := Real.cos (th n k) with hCd
  have hn' : (45 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h4' : (n : ℝ) + 1 < 4 * (k : ℝ) ^ 2 := by exact_mod_cast h4
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hk1 : 11 / 12 * (k : ℝ) ≤ k - 1 / 6 := by linarith
  have hkk : (0 : ℝ) < k - 1 / 6 := by linarith
  have hk2 : 121 / 576 * ((n : ℝ) + 1) < (k - 1 / 6 : ℝ) ^ 2 := by nlinarith
  -- lower bound for the sine
  have hS2 : 121 / 144 < ((n : ℝ) + 1) * S ^ 2 := by
    have a := Real.mul_le_sin h0.le h1.le
    have e : 2 / Real.pi * th n k = 2 * (k - 1 / 6) / (n + 1) := by
      rw [th]; push_cast; field_simp
    rw [e] at a
    have a2 : (2 * (k - 1 / 6) / ((n : ℝ) + 1)) ^ 2 ≤ S ^ 2 := by gcongr
    have a3 : ((n : ℝ) + 1) * (2 * (k - 1 / 6) / ((n : ℝ) + 1)) ^ 2
        = 4 * (k - 1 / 6 : ℝ) ^ 2 / (n + 1) := by field_simp; ring
    have a4 : 121 / 144 < 4 * (k - 1 / 6 : ℝ) ^ 2 / (n + 1) := by
      rw [lt_div_iff₀ hp]; linarith
    calc (121 : ℝ) / 144 < _ := a4
      _ = _ := a3.symm
      _ ≤ _ := by gcongr
  have hT2 : |T| ≤ 144 / 121 := by
    refine hT.trans ?_
    push_cast
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- the radius
  have hrad : Real.pi ^ 2 / S ^ 2 ≤ 5 * ((n : ℝ) + 1) := by
    have e : Real.pi ^ 2 / S ^ 2 = Real.pi ^ 2 + (Real.pi * c / S) ^ 2 := by
      have := Real.sin_sq_add_cos_sq (th n k)
      field_simp
      linear_combination -this
    have b : (Real.pi * c / S) ^ 2 ≤ (((n : ℝ) + 1) / (k - 1 / 6)) ^ 2 := by gcongr
    have b2 : (((n : ℝ) + 1) / (k - 1 / 6)) ^ 2 ≤ 576 / 121 * (n + 1) := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      nlinarith
    have b3 : Real.pi ^ 2 ≤ 10 := by have := Real.pi_lt_d2; nlinarith
    rw [e]; linarith
  have hfac : Real.pi ^ (n + 1) ≤ 2 * n.factorial * S ^ (n + 1) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have g1 : (Real.pi ^ 2 / S ^ 2) ^ (n + 1) ≤ (2 * (n.factorial : ℝ)) ^ 2 :=
      (pow_le_pow_left₀ (by positivity) hrad _).trans (factorial_bound n hn)
    rw [div_pow, div_le_iff₀ (by positivity)] at g1
    calc (Real.pi ^ (n + 1)) ^ 2 = (Real.pi ^ 2) ^ (n + 1) := by ring
      _ ≤ _ := g1
      _ = _ := by ring
  have h3 : (1.732 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hct := cos_th n k
  have hsT : -(144 / 121) ≤ (-1 : ℝ) ^ k * T := by
    have := neg_abs_le ((-1 : ℝ) ^ k * T)
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at this
    linarith
  have hmain : ((-1) ^ k * V) * Real.pi ^ (n + 1)
      = n.factorial * S ^ (n + 1) * (Real.sqrt 3 + (-1) ^ k * T) := by
    linear_combination (-1 : ℝ) ^ k * hV + 2 * (n.factorial : ℝ) * S ^ (n + 1) * hct
  have hpos : 0 < (n.factorial : ℝ) * S ^ (n + 1) := by
    have : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    positivity
  have hP : 0 < Real.pi ^ (n + 1) := by positivity
  by_contra hcon
  push Not at hcon
  have q1 : ((-1) ^ k * V) * Real.pi ^ (n + 1) ≤ 1 / 4 * Real.pi ^ (n + 1) := by gcongr
  have q2 : (n.factorial : ℝ) * S ^ (n + 1) * (1 / 2) < n.factorial * S ^ (n + 1) * (Real.sqrt 3 + (-1) ^ k * T) := by
    apply mul_lt_mul_of_pos_left _ hpos; linarith
  linarith

/-! ### All large `n` -/

lemma good_large (n : ℕ) (hn : 45 ≤ n) : Good n := by
  have hπ := Real.pi_pos
  have hn' : (45 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨fun k => if 4 * k ^ 2 ≤ n + 1 then xd n k else xc n k, ?_, ?_⟩
  · intro k hk h
    by_cases h4 : 4 * k ^ 2 ≤ n + 1
    · simp only [h4, ite_true]
      obtain ⟨p1, p2, p3⟩ := direct n k hn hk h4
      refine ⟨p1, p2, ?_⟩
      rw [A_gf n _ p1 p2]
      calc (1 + xd n k) ^ (n - 1) ≤ (1 + xd n k) ^ (n + 1) :=
            pow_le_pow_right₀ (by linarith) (by omega)
        _ = (1 + xd n k) ^ (n + 1) * 1 := (mul_one _).symm
        _ < (1 + xd n k) ^ (n + 1) * _ := mul_lt_mul_of_pos_left p3 (by positivity)
        _ = _ := by ring
    · simp only [h4, ite_false]
      obtain ⟨p1, p2, p3⟩ := central n k hn hk h (by omega)
      refine ⟨p1, p2, ?_⟩
      rw [A_gf n _ p1 p2]
      set x := xc n k
      have hs : Summable fun m : ℕ => (m : ℝ) ^ n * (-x) ^ m :=
        summable_pow_mul_geometric_of_norm_lt_one n
          (by rw [norm_neg, Real.norm_eq_abs, abs_of_pos p1]; exact p2)
      have e : ∑' m : ℕ, (m : ℝ) ^ n * (-x) ^ m
          = -x * ∑' j : ℕ, ((j : ℝ) + 1) ^ n * (-x) ^ j := by
        rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
        have : ((0 : ℕ) : ℝ) ^ n = 0 := by simp; omega
        rw [this, zero_mul, zero_add]
        refine tsum_congr fun j => ?_
        push_cast; rw [pow_succ]; ring
      rw [e] at p3
      set G := ∑' j : ℕ, ((j : ℝ) + 1) ^ n * (-x) ^ j
      have e2 : (-1 : ℝ) ^ k * (-x * G) = x * ((-1) ^ (k - 1) * G) := by
        obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
      rw [e2] at p3
      have e3 : 1 < (1 + x) ^ 2 * ((-1) ^ (k - 1) * G) := by
        have : 0 < (-1) ^ (k - 1) * G := by
          by_contra hc; push Not at hc
          have := mul_nonpos_of_nonneg_of_nonpos p1.le hc; linarith
        nlinarith [mul_nonneg this.le (sq_nonneg (1 - x))]
      have e4 : (1 + x) ^ (n + 1) = (1 + x) ^ (n - 1) * (1 + x) ^ 2 := by
        rw [← pow_add]; congr 1; omega
      calc (1 + x) ^ (n - 1) = (1 + x) ^ (n - 1) * 1 := (mul_one _).symm
        _ < (1 + x) ^ (n - 1) * ((1 + x) ^ 2 * ((-1) ^ (k - 1) * G)) :=
            mul_lt_mul_of_pos_left e3 (by positivity)
        _ = _ := by rw [e4]; ring
  · intro k hk h
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have h' : 2 * ((k : ℝ) + 1) ≤ n + 1 := by exact_mod_cast h
    by_cases h4 : 4 * (k + 1) ^ 2 ≤ n + 1
    · have h5 : 4 * k ^ 2 ≤ n + 1 := by nlinarith
      simp only [h4, h5, ite_true]
      apply Real.sqrt_lt_sqrt (pow_nonneg (div_nonneg (by linarith) (by linarith)) _)
      apply pow_lt_pow_left₀ _ (div_nonneg (by linarith) (by linarith)) (by omega)
      push_cast
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    · by_cases h5 : 4 * k ^ 2 ≤ n + 1
      · simp only [h4, h5, ite_true, ite_false]
        have a1 : ((k : ℝ) - 1) / (k + 1) ≤ Real.exp (-(2 / k)) := by
          have hk1 : (0 : ℝ) < k - 1 := by linarith
          have := Real.le_log_one_add_of_nonneg (x := 2 / ((k : ℝ) - 1)) (by positivity)
          have e1 : 2 * (2 / ((k : ℝ) - 1)) / (2 / ((k : ℝ) - 1) + 2) = 2 / k := by
            field_simp; ring
          have e2 : 1 + 2 / ((k : ℝ) - 1) = (((k : ℝ) - 1) / (k + 1))⁻¹ := by
            rw [inv_div]; field_simp; ring
          have hq : 0 < ((k : ℝ) - 1) / (k + 1) := by positivity
          rw [e1, e2, Real.log_inv] at this
          rw [← Real.log_le_iff_le_exp hq]; linarith
        have a2 : xd n k ≤ Real.exp (-(n / k)) := by
          rw [xd, Real.sqrt_le_left (Real.exp_pos _).le]
          calc _ ≤ Real.exp (-(2 / k)) ^ n :=
                pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) a1 n
            _ = _ := by
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
        refine a2.trans_lt ?_
        rw [xc, Real.exp_lt_exp, neg_lt_neg_iff]
        refine (cot_lt n (k + 1) (by omega) h).trans_le ?_
        push_cast
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      · simp only [h4, h5, ite_false]
        obtain ⟨p0, p1⟩ := th_mem n k hk (by omega)
        obtain ⟨q0, q1⟩ := th_mem n (k + 1) (by omega) h
        have hlt : th n k < th n (k + 1) := by
          rw [th, th]
          apply div_lt_div_of_pos_right _ (by positivity)
          push_cast; linarith
        have hS1 : 0 < Real.sin (th n k) := Real.sin_pos_of_pos_of_lt_pi p0 (by linarith)
        have hS2 : 0 < Real.sin (th n (k + 1)) := Real.sin_pos_of_pos_of_lt_pi q0 (by linarith)
        have hC2 : 0 < Real.cos (th n (k + 1)) := Real.cos_pos_of_mem_Ioo ⟨by linarith, q1⟩
        have hs : Real.sin (th n k) < Real.sin (th n (k + 1)) :=
          Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) q1.le hlt
        have hc : Real.cos (th n (k + 1)) < Real.cos (th n k) :=
          Real.cos_lt_cos_of_nonneg_of_le_pi_div_two p0.le q1.le hlt
        rw [xc, xc, Real.exp_lt_exp, neg_lt_neg_iff]
        rw [div_lt_div_iff₀ hS2 hS1]
        have : Real.cos (th n (k + 1)) * Real.sin (th n k)
            < Real.cos (th n k) * Real.sin (th n (k + 1)) :=
          mul_lt_mul'' hc hs hC2.le hS1.le
        nlinarith

/-! ### The finitely many remaining `n`: exact rational test points -/

/-- One step of the Eulerian recurrence on lists. -/
def stepAux (m : ℕ) : ℕ → ℤ → List ℤ → List ℤ
  | k, prev, [] => [(m + 1 - k) * prev]
  | k, prev, c :: L => ((k + 2) * c + (m + 1 - k) * prev) :: stepAux m (k + 1) c L

/-- The Eulerian numbers `E m 1, ..., E m m`. -/
def tl : ℕ → List ℤ
  | 0 => []
  | m + 1 => stepAux m 0 1 (tl m)

lemma stepAux_spec (m : ℕ) (L : List ℤ) : ∀ (k : ℕ) (prev : ℤ), prev = E m k →
    (∀ i, L.getD i 0 = E m (k + 1 + i)) →
    ∀ i, (stepAux m k prev L).getD i 0 = E (m + 1) (k + 1 + i) := by
  induction L with
  | nil =>
    intro k prev hp hL i
    have h0 : ∀ i, E m (k + 1 + i) = 0 := fun i => by simpa using (hL i).symm
    rcases i with _ | i
    · have := h0 0
      simp only [add_zero] at this
      simp [stepAux, E_succ, this, hp]
    · have h1 := h0 i
      have h2 := h0 (i + 1)
      rw [show k + 1 + (i + 1) = (k + 1 + i) + 1 by ring] at h2 ⊢
      rw [E_succ, h1, h2]; simp [stepAux]
  | cons c L ih =>
    intro k prev hp hL i
    have hc : c = E m (k + 1) := by simpa using hL 0
    rcases i with _ | i
    · simp [stepAux, E_succ, hp, hc]
    · have := ih (k + 1) c hc (fun i => by
        have := hL (i + 1)
        rw [show k + 1 + 1 + i = k + 1 + (i + 1) by ring]; simpa using this) i
      rw [show k + 1 + (i + 1) = k + 1 + 1 + i by ring]
      simpa [stepAux] using this

lemma tl_spec (m : ℕ) : ∀ i, (tl m).getD i 0 = E m (0 + 1 + i) := by
  induction m with
  | zero => intro i; rw [show 0 + 1 + i = i + 1 by ring]; simp [tl, E]
  | succ m ih => exact stepAux_spec m (tl m) 0 1 (E_zero m).symm ih

lemma row_spec (m : ℕ) : ∀ i, (1 :: tl m).getD i 0 = E m i := by
  intro i
  rcases i with _ | i
  · simp [E_zero]
  · have := tl_spec m i
    rw [show 0 + 1 + i = i + 1 by ring] at this
    simpa using this

/-- Horner's scheme at `-a/b`, returning numerator and denominator. -/
def horner (a b : ℤ) : List ℤ → ℤ × ℤ
  | [] => (0, 1)
  | c :: L => let r := horner a b L; (c * (r.2 * b) - a * r.1, r.2 * b)

lemma horner_pos (a b : ℤ) (hb : 0 < b) (L : List ℤ) : 0 < (horner a b L).2 := by
  induction L with
  | nil => simp [horner]
  | cons c L ih => simp only [horner]; positivity

lemma horner_spec (a b : ℤ) (hb : 0 < b) (L : List ℤ) : ∀ N, L.length ≤ N →
    ∑ i ∈ Finset.range N, ((L.getD i 0 : ℤ) : ℝ) * (-((a : ℝ) / b)) ^ i
      = ((horner a b L).1 : ℝ) / (horner a b L).2 := by
  induction L with
  | nil => intro N _; simp [horner]
  | cons c L ih =>
    intro N hN
    obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by simp at hN; omega⟩
    rw [Finset.sum_range_succ']
    have h := ih N (by simpa using hN)
    have h2 : ∑ i ∈ Finset.range N, (((c :: L).getD (i + 1) 0 : ℤ) : ℝ) * (-((a : ℝ) / b)) ^ (i + 1)
        = -((a : ℝ) / b) * (((horner a b L).1 : ℝ) / (horner a b L).2) := by
      rw [← h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.getD_cons_succ, pow_succ]; ring
    rw [h2]
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    have hq : ((horner a b L).2 : ℝ) ≠ 0 := by exact_mod_cast (horner_pos a b hb L).ne'
    simp only [horner, List.getD_cons_zero, pow_zero, mul_one]
    push_cast
    field_simp
    ring

lemma stepAux_length (m : ℕ) (L : List ℤ) : ∀ k prev, (stepAux m k prev L).length = L.length + 1 := by
  induction L with
  | nil => intro k prev; rfl
  | cons c L ih => intro k prev; simp [stepAux, ih]

lemma tl_length (m : ℕ) : (tl m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [tl, stepAux_length, ih]

/-- Exact test at one point `x = a/b`. -/
def test (m : ℕ) (L : List ℤ) (s : ℤ) (p : ℤ × ℤ) : Bool :=
  let r := horner p.1 p.2 L
  decide (0 < p.1) && decide (p.1 < p.2) && decide ((p.1 + p.2) ^ m * r.2 < s * r.1 * p.2 ^ m)

lemma test_spec (m : ℕ) (s : ℤ) (p : ℤ × ℤ) (h : test m (1 :: tl m) s p = true) :
    0 < (p.1 : ℝ) / p.2 ∧ (p.1 : ℝ) / p.2 < 1 ∧ 0 < (p.2 : ℝ) ∧
      (1 + (p.1 : ℝ) / p.2) ^ m < s * (A (m + 1)).eval (-((p.1 : ℝ) / p.2)) := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hb : 0 < p.2 := h1.trans h2
  have h1' : (0 : ℝ) < p.1 := by exact_mod_cast h1
  have hb' : (0 : ℝ) < p.2 := by exact_mod_cast hb
  have h2' : (p.1 : ℝ) < p.2 := by exact_mod_cast h2
  refine ⟨by positivity, by rwa [div_lt_one hb'], hb', ?_⟩
  have hs := horner_spec p.1 p.2 hb (1 :: tl m) (m + 1) (by simp [tl_length])
  simp only [row_spec] at hs
  rw [A_eval, hs]
  have hq : (0 : ℝ) < (horner p.1 p.2 (1 :: tl m)).2 := by exact_mod_cast horner_pos p.1 p.2 hb _
  have h3' : ((p.1 : ℝ) + p.2) ^ m * (horner p.1 p.2 (1 :: tl m)).2
      < s * (horner p.1 p.2 (1 :: tl m)).1 * (p.2 : ℝ) ^ m := by exact_mod_cast h3
  have e : 1 + (p.1 : ℝ) / p.2 = (p.1 + p.2) / p.2 := by field_simp; ring
  rw [e, div_pow, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) hq]
  exact h3'

def allTest (m : ℕ) (L : List ℤ) : ℤ → List (ℤ × ℤ) → Bool
  | _, [] => true
  | s, p :: ps => test m L s p && allTest m L (-s) ps

def incr : List (ℤ × ℤ) → Bool
  | p :: q :: ps => decide (p.1 * q.2 < q.1 * p.2) && incr (q :: ps)
  | _ => true

lemma allTest_spec (m : ℕ) (L : List ℤ) (ps : List (ℤ × ℤ)) : ∀ s, allTest m L s ps = true →
    ∀ i < ps.length, test m L (s * (-1) ^ i) (ps.getD i 0) = true := by
  induction ps with
  | nil => intro s _ i hi; simp at hi
  | cons p ps ih =>
    intro s h i hi
    simp only [allTest, Bool.and_eq_true] at h
    rcases i with _ | i
    · simpa using h.1
    · have := ih (-s) h.2 i (by simpa using hi)
      rw [List.getD_cons_succ]
      convert this using 2
      rw [pow_succ]; ring

lemma incr_spec (ps : List (ℤ × ℤ)) : incr ps = true → ∀ i, i + 1 < ps.length →
    (ps.getD i 0).1 * (ps.getD (i + 1) 0).2 < (ps.getD (i + 1) 0).1 * (ps.getD i 0).2 := by
  induction ps with
  | nil => intro _ i hi; simp at hi
  | cons p ps ih =>
    intro h i hi
    rcases ps with _ | ⟨q, ps⟩
    · simp at hi
    · simp only [incr, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases i with _ | i
      · simpa using h.1
      · have := ih h.2 i (by simpa using hi)
        rw [List.getD_cons_succ, List.getD_cons_succ]; exact this

lemma good_of_check (m : ℕ) (ps : List (ℤ × ℤ)) (hl : m ≤ 2 * ps.length + 1)
    (h1 : allTest m (1 :: tl m) (-1) ps = true) (h2 : incr ps = true) : Good (m + 1) := by
  have key := allTest_spec m _ ps _ h1
  refine ⟨fun k => ((ps.getD (k - 2) 0).1 : ℝ) / (ps.getD (k - 2) 0).2, ?_, ?_⟩
  · intro k hk h
    obtain ⟨a1, a2, _, a4⟩ := test_spec m _ _ (key (k - 2) (by omega))
    refine ⟨a1, a2, ?_⟩
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
    simp only [Nat.add_sub_cancel] at a4 ⊢
    refine a4.trans_le (le_of_eq ?_)
    rw [show l + 2 - 1 = l + 1 by omega]
    push_cast; ring
  · intro k hk h
    obtain ⟨_, _, b1, _⟩ := test_spec m _ _ (key (k - 2) (by omega))
    obtain ⟨_, _, b2, _⟩ := test_spec m _ _ (key (k + 1 - 2) (by omega))
    have := incr_spec ps h2 (k - 2) (by omega)
    simp only
    rw [div_lt_div_iff₀ b1 b2]
    rw [show k + 1 - 2 = k - 2 + 1 by omega]
    exact_mod_cast this

/-- Test points for `6 ≤ n ≤ 44`. -/
def table : ℕ → List (ℤ × ℤ)
  | 6 => [(1, 12), (1, 2)]
  | 7 => [(1, 23), (1, 3), (16, 17)]
  | 8 => [(1, 42), (1, 6), (1, 2)]
  | 9 => [(1, 75), (1, 9), (1, 3), (16, 17)]
  | 10 => [(1, 132), (1, 15), (1, 4), (1, 2)]
  | 11 => [(1, 230), (1, 23), (1, 6), (1, 2), (16, 17)]
  | 12 => [(1, 397), (1, 34), (1, 8), (1, 3), (2, 3)]
  | 13 => [(1, 681), (1, 51), (1, 12), (1, 4), (1, 2), (16, 17)]
  | 14 => [(1, 1159), (1, 75), (1, 16), (1, 6), (1, 3), (2, 3)]
  | 15 => [(1, 1967), (1, 110), (1, 23), (1, 8), (1, 3), (1, 2), (16, 17)]
  | 16 => [(1, 3325), (1, 159), (1, 31), (1, 10), (1, 4), (1, 2), (2, 3)]
  | 17 => [(1, 5605), (1, 230), (1, 42), (1, 13), (1, 6), (1, 3), (1, 2), (16, 17)]
  | 18 => [(1, 9425), (1, 332), (1, 56), (1, 18), (1, 7), (1, 4), (1, 2), (3, 4)]
  | 19 => [(1, 15816), (1, 476), (1, 75), (1, 23), (1, 9), (1, 4), (1, 3), (1, 2), (16, 17)]
  | 20 => [(1, 26497), (1, 681), (1, 100), (1, 29), (1, 12), (1, 6), (1, 3), (1, 2), (3, 4)]
  | 21 => [(1, 44324), (1, 971), (1, 132), (1, 37), (1, 15), (1, 7), (1, 4), (1, 3), (2, 3), (16, 17)]
  | 22 => [(1, 74049), (1, 1383), (1, 175), (1, 47), (1, 18), (1, 9), (1, 5), (1, 3), (1, 2), (3, 4)]
  | 23 => [(1, 123572), (1, 1967), (1, 230), (1, 59), (1, 23), (1, 11), (1, 6), (1, 4), (1, 2), (2, 3), (16, 17)]
  | 24 => [(1, 206013), (1, 2792), (1, 303), (1, 75), (1, 28), (1, 13), (1, 7), (1, 4), (1, 3), (1, 2), (3, 4)]
  | 25 => [(1, 343156), (1, 3958), (1, 397), (1, 94), (1, 34), (1, 16), (1, 8), (1, 5), (1, 3), (1, 2), (2, 3), (16, 17)]
  | 26 => [(1, 571158), (1, 5605), (1, 520), (1, 118), (1, 42), (1, 19), (1, 10), (1, 6), (1, 4), (1, 3), (1, 2), (4, 5)]
  | 27 => [(1, 949999), (1, 7927), (1, 681), (1, 148), (1, 51), (1, 23), (1, 12), (1, 7), (1, 4), (1, 3), (1, 2), (2, 3), (16, 17)]
  | 28 => [(1, 1579153), (1, 11202), (1, 889), (1, 185), (1, 62), (1, 27), (1, 14), (1, 8), (1, 5), (1, 3), (2, 5), (2, 3), (4, 5)]
  | 29 => [(1, 2623530), (1, 15816), (1, 1159), (1, 230), (1, 75), (1, 32), (1, 16), (1, 9), (1, 6), (1, 4), (1, 3), (1, 2), (2, 3), (16, 17)]
  | 30 => [(1, 4356444), (1, 22314), (1, 1511), (1, 287), (1, 91), (1, 38), (1, 19), (1, 11), (1, 7), (1, 4), (1, 3), (1, 2), (2, 3), (4, 5)]
  | 31 => [(1, 7230746), (1, 31459), (1, 1967), (1, 356), (1, 110), (1, 45), (1, 23), (1, 13), (1, 8), (1, 5), (1, 4), (1, 3), (1, 2), (2, 3), (16, 17)]
  | 32 => [(1, 11996560), (1, 44324), (1, 2558), (1, 443), (1, 132), (1, 54), (1, 26), (1, 15), (1, 9), (1, 6), (1, 4), (1, 3), (1, 2), (2, 3), (5, 6)]
  | 33 => [(1, 19896140), (1, 62414), (1, 3325), (1, 549), (1, 159), (1, 64), (1, 31), (1, 17), (1, 10), (1, 6), (1, 5), (1, 3), (2, 5), (1, 2), (2, 3), (16, 17)]
  | 34 => [(1, 32986283), (1, 87842), (1, 4318), (1, 681), (1, 192), (1, 75), (1, 36), (1, 20), (1, 12), (1, 7), (1, 5), (1, 4), (1, 3), (1, 2), (2, 3), (5, 6)]
  | 35 => [(1, 54671729), (1, 123572), (1, 5605), (1, 843), (1, 230), (1, 88), (1, 42), (1, 23), (1, 13), (1, 9), (1, 6), (1, 4), (1, 3), (2, 5), (3, 5), (3, 4), (16, 17)]
  | 36 => [(1, 90587470), (1, 173759), (1, 7270), (1, 1043), (1, 276), (1, 104), (1, 48), (1, 26), (1, 15), (1, 10), (1, 6), (1, 5), (1, 4), (1, 3), (1, 2), (2, 3), (5, 6)]
  | 37 => [(1, 150058027), (1, 244230), (1, 9425), (1, 1289), (1, 332), (1, 122), (1, 56), (1, 30), (1, 18), (1, 11), (1, 7), (1, 5), (1, 4), (1, 3), (1, 2), (3, 5), (3, 4), (16, 17)]
  | 38 => [(1, 248510624), (1, 343156), (1, 12212), (1, 1593), (1, 397), (1, 143), (1, 65), (1, 34), (1, 20), (1, 13), (1, 8), (1, 6), (1, 4), (1, 3), (2, 5), (1, 2), (2, 3), (6, 7)]
  | 39 => [(1, 411465351), (1, 481988), (1, 15816), (1, 1967), (1, 476), (1, 168), (1, 75), (1, 39), (1, 23), (1, 14), (1, 9), (1, 6), (1, 5), (1, 4), (1, 3), (1, 2), (2, 3), (3, 4), (16, 17)]
  | 40 => [(1, 681132085), (1, 676773), (1, 20476), (1, 2427), (1, 569), (1, 197), (1, 87), (1, 45), (1, 26), (1, 16), (1, 10), (1, 7), (1, 5), (1, 4), (1, 3), (2, 5), (1, 2), (2, 3), (6, 7)]
  | 41 => [(1, 1127315946), (1, 949999), (1, 26497), (1, 2994), (1, 681), (1, 230), (1, 100), (1, 51), (1, 29), (1, 18), (1, 12), (1, 8), (1, 6), (1, 5), (2, 7), (2, 5), (1, 2), (2, 3), (3, 4), (16, 17)]
  | 42 => [(1, 1865443431), (1, 1333168), (1, 34276), (1, 3692), (1, 813), (1, 269), (1, 115), (1, 58), (1, 33), (1, 20), (1, 13), (1, 9), (1, 6), (1, 5), (1, 4), (1, 3), (2, 5), (1, 2), (2, 3), (6, 7)]
  | 43 => [(1, 3086355717), (1, 1870410), (1, 44324), (1, 4550), (1, 971), (1, 315), (1, 132), (1, 66), (1, 37), (1, 23), (1, 15), (1, 10), (1, 7), (1, 5), (1, 4), (1, 3), (2, 5), (1, 2), (2, 3), (3, 4), (16, 17)]
  | 44 => [(1, 5105546054), (1, 2623530), (1, 57298), (1, 5605), (1, 1159), (1, 368), (1, 152), (1, 75), (1, 42), (1, 25), (1, 16), (1, 11), (1, 8), (1, 6), (1, 5), (1, 4), (1, 3), (1, 2), (3, 5), (2, 3), (7, 8)]
  | _ => []

lemma good_small (n : ℕ) (h6 : 6 ≤ n) (h : n < 45) : Good n := by
  interval_cases n
  · exact good_of_check 5 (table 6) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 6 (table 7) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 7 (table 8) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 8 (table 9) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 9 (table 10) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 10 (table 11) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 11 (table 12) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 12 (table 13) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 13 (table 14) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 14 (table 15) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 15 (table 16) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 16 (table 17) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 17 (table 18) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 18 (table 19) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 19 (table 20) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 20 (table 21) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 21 (table 22) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 22 (table 23) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 23 (table 24) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 24 (table 25) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 25 (table 26) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 26 (table 27) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 27 (table 28) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 28 (table 29) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 29 (table 30) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 30 (table 31) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 31 (table 32) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 32 (table 33) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 33 (table 34) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 34 (table 35) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 35 (table 36) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 36 (table 37) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 37 (table 38) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 38 (table 39) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 39 (table 40) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 40 (table 41) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 41 (table 42) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 42 (table 43) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact good_of_check 43 (table 44) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### The statement -/

/-- **Conjecture 21** of U. Shankar, "Synchronicity of descent and excedance enumerators in the
alternating subgroup" (arXiv:2404.01783), in the corrected range `n ≥ 6`: the polynomials
`∑ₖ P_{n,k} tᵏ` and `∑ₖ Q_{n,k} tᵏ`, where `P_{n,k}` and `Q_{n,k}` are the numbers of even and odd
permutations of `[n]` with `k` excedances, are real-rooted. The paper prints the range `n ≥ 5`; for
`n = 5` the even polynomial is `1 + 11t + 36t² + 11t³ + t⁴`, which is not real-rooted, see
`not_realRooted_five` and `printed_range_false` below.

The result for `n ≥ 6` is not new: it follows from Lemma 3.6 of H. Tang and L. L. Liu, "Real zeros
of w-polynomials: cycles and complete cutsets" (arXiv:2611.00912, 31 October 2026) together with
Mantaci's signed enumerator `(1-t)^(n-1)`. This file is a formalization by a different argument. -/
def Statement : Prop := ∀ n : ℕ, 6 ≤ n → RealRooted (evenPoly n) ∧ RealRooted (oddPoly n)

theorem solution : Statement := by
  intro n hn
  refine main_of_good n hn ?_
  rcases Nat.lt_or_ge n 45 with h | h
  · exact good_small n hn h
  · exact good_large n h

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

/-- The conjecture with the range `n ≥ 5` printed in the paper fails (only) at `n = 5`. -/
theorem printed_range_false :
    ¬ ∀ n : ℕ, 5 ≤ n → RealRooted (evenPoly n) ∧ RealRooted (oddPoly n) :=
  fun h => not_realRooted_five (h 5 le_rfl).1

end Swarm
