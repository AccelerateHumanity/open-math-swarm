import Mathlib
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace Swarm
open Finset Polynomial

noncomputable def P (x : ℝ) (a : ℕ) : ℝ[X] :=
  ∑ l ∈ range (a+1), C (x^(a-l) / ((a-l).factorial : ℝ)) * X^l

lemma P_zero (x : ℝ) : P x 0 = 1 := by simp [P]

lemma P_succ (x : ℝ) (a : ℕ) :
    P x (a+1) = X * P x a + C (x^(a+1) / ((a+1).factorial : ℝ)) := by
  unfold P
  rw [Finset.sum_range_succ', Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [show a + 1 - (l+1) = a - l by omega]; ring
  · simp

lemma pfac (x : ℝ) (a : ℕ) :
    x * (x^a / (a.factorial : ℝ)) = ((a+1 : ℕ) : ℝ) * (x^(a+1) / ((a+1).factorial : ℝ)) := by
  rw [Nat.factorial_succ]; push_cast
  have : (a.factorial : ℝ) ≠ 0 := by positivity
  have : (a : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

lemma P_deriv (x : ℝ) (a : ℕ) :
    C x * P x a + X * derivative (P x (a+1)) = C ((a+1 : ℕ) : ℝ) * P x (a+1) := by
  induction a with
  | zero => simp [P_succ, P_zero]; ring
  | succ a ih =>
    rw [P_succ x (a+1)]
    have h1 := congrArg (C : ℝ → ℝ[X]) (pfac x (a+1))
    rw [C_mul, C_mul] at h1
    simp only [derivative_add, derivative_mul, derivative_X, derivative_C, add_zero, one_mul]
    have h2 : C (((a+1+1 : ℕ)) : ℝ) = C ((a+1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_succ (a+1), C_add, C_1]
    have h3 : C x * P x (a+1) = C x * X * P x a + C x * C (x^(a+1) / ((a+1).factorial : ℝ)) := by
      rw [P_succ x a]; ring
    rw [mul_add (C _), ← h1, h3, h2]
    linear_combination X * ih

/-- nonnegative coefficients -/
def NN (p : ℝ[X]) : Prop := ∀ t, 0 ≤ p.coeff t

lemma NN.mul {p q : ℝ[X]} (hp : NN p) (hq : NN q) : NN (p*q) := by
  intro t; rw [coeff_mul]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hp _) (hq _)
lemma NN.C {a : ℝ} (h : 0 ≤ a) : NN (Polynomial.C a) := by
  intro t; rw [coeff_C]; split_ifs <;> simp [h]
lemma NN.X : NN (Polynomial.X : ℝ[X]) := by
  intro t; rw [coeff_X]; split_ifs <;> simp
lemma NN.add {p q : ℝ[X]} (hp : NN p) (hq : NN q) : NN (p+q) := by
  intro t; rw [coeff_add]; exact add_nonneg (hp _) (hq _)
lemma NN.one : NN (1 : ℝ[X]) := by simpa using NN.C (zero_le_one)
lemma NN.prod {α : Type*} (s : Finset α) (f : α → ℝ[X]) (h : ∀ i, NN (f i)) : NN (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using NN.one
  | insert a s ha ih => rw [Finset.prod_insert ha]; exact (h a).mul ih
lemma NN.sum {α : Type*} (s : Finset α) (f : α → ℝ[X]) (h : ∀ i, NN (f i)) : NN (∑ i ∈ s, f i) := by
  intro t; rw [Polynomial.finsetSum_coeff]; exact Finset.sum_nonneg fun i _ => h i t
lemma NN.Xpow (n : ℕ) : NN (Polynomial.X^n : ℝ[X]) := by
  induction n with
  | zero => simpa using NN.one
  | succ n ih => rw [pow_succ]; exact ih.mul NN.X
lemma NN.P {x : ℝ} (hx : 0 ≤ x) (a : ℕ) : NN (Swarm.P x a) :=
  NN.sum _ _ fun _ => (NN.C (by positivity)).mul (NN.Xpow _)

lemma P_ne {x : ℝ} (a : ℕ) : P x a ≠ 0 := by
  intro h
  have := congrArg (fun p => Polynomial.coeff p a) h
  simp [P, Polynomial.finsetSum_coeff, coeff_X_pow] at this

noncomputable def L (r : ℕ) : ℝ[X] →ₗ[ℝ] ℝ :=
  Polynomial.lsum fun t => (if r + 1 ≤ t then 1 / ((t-1-r).factorial : ℝ) else 0) • LinearMap.id

lemma L_mon (r t : ℕ) (a : ℝ) :
    L r (monomial t a) = if r+1 ≤ t then a / ((t-1-r).factorial : ℝ) else 0 := by
  rw [L, Polynomial.lsum_apply, sum_monomial_index]
  · split_ifs <;> simp [div_eq_inv_mul]
  · simp

lemma L_X (r : ℕ) (p : ℝ[X]) : L (r+1) (X * p) = L r p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq]
  | monomial n a =>
    rw [X_mul_monomial, L_mon, L_mon]
    by_cases h : r + 1 ≤ n
    · rw [if_pos (by omega), if_pos h, show n + 1 - 1 - (r+1) = n - 1 - r by omega]
    · rw [if_neg (by omega), if_neg h]

lemma L_eul (r : ℕ) (p : ℝ[X]) :
    L r (X * derivative p) = ((r:ℝ)+1) * L r p + L (r+1) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [derivative_add, mul_add, map_add, hp, hq]; ring
  | monomial n a =>
    rw [derivative_monomial, X_mul_monomial, L_mon, L_mon, L_mon]
    rcases n with _ | n
    · simp
    rw [show n + 1 - 1 + 1 = n + 1 by omega]
    by_cases h : r + 1 ≤ n
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega),
        show r + 1 + k + 1 - 1 - r = k + 1 by omega, show r+1+k+1-1-(r+1) = k by omega,
        Nat.factorial_succ]
      push_cast
      have : (k.factorial : ℝ) ≠ 0 := by positivity
      have : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    · by_cases h2 : r = n
      · subst h2
        simp; ring
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp

lemma L_nonneg (r : ℕ) {p : ℝ[X]} (hp : NN p) : 0 ≤ L r p := by
  rw [L, Polynomial.lsum_apply, Polynomial.sum]
  refine Finset.sum_nonneg fun t _ => ?_
  have := hp t
  simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  split_ifs <;> positivity

lemma L_pos {p : ℝ[X]} (hp : NN p) (h : p ≠ 0) : 0 < L 0 (X * p) := by
  have hXp : NN (X * p) := NN.X.mul hp
  rw [L, Polynomial.lsum_apply, Polynomial.sum]
  obtain ⟨t, ht⟩ := Polynomial.support_nonempty.2 h
  refine Finset.sum_pos' (fun t _ => ?_) ⟨t+1, ?_, ?_⟩
  · have := hXp t
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    split_ifs <;> positivity
  · rw [mem_support_iff, coeff_X_mul]; exact mem_support_iff.1 ht
  · have h1 : 0 < p.coeff t := lt_of_le_of_ne (hp t) (Ne.symm (mem_support_iff.1 ht))
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, coeff_X_mul]
    rw [if_pos (by omega)]; positivity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def fac (x : ι → ℝ) (S : Finset ι) (m : ι → ℕ) (i : ι) : ℝ[X] :=
  if i ∈ S then P (x i) (m i) else C (x i ^ (m i) / ((m i).factorial : ℝ))

noncomputable def mono (x : ι → ℝ) (S : Finset ι) (m : ι → ℕ) : ℝ[X] :=
  X ^ S.card * ∏ i, fac x S m i

/-- lowered monomial -/
noncomputable def low (x : ι → ℝ) (S : Finset ι) (m : ι → ℕ) (i : ι) : ℝ[X] :=
  if 0 < m i then mono x S (m - Pi.single i 1) else 0

lemma prod_split (f : ι → ℝ[X]) (i : ι) : ∏ j, f j = f i * ∏ j ∈ univ.erase i, f j :=
  (Finset.mul_prod_erase _ _ (mem_univ i)).symm

lemma mono_lower (x : ι → ℝ) (S : Finset ι) (m : ι → ℕ) (i : ι) :
    mono x S (m - Pi.single i 1) = X ^ S.card *
      ((if i ∈ S then P (x i) (m i - 1) else C (x i ^ (m i - 1) / ((m i - 1).factorial : ℝ)))
        * ∏ j ∈ univ.erase i, fac x S m j) := by
  have h1 : fac x S (m - Pi.single i 1) i =
      (if i ∈ S then P (x i) (m i - 1) else C (x i ^ (m i - 1) / ((m i - 1).factorial : ℝ))) := by
    simp only [fac, Pi.sub_apply, Pi.single_eq_same]
  have h2 : ∏ j ∈ univ.erase i, fac x S (m - Pi.single i 1) j =
      ∏ j ∈ univ.erase i, fac x S m j := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have h3 : j ≠ i := (Finset.mem_erase.1 hj).1
    have h4 : (m - Pi.single i 1) j = m j := by simp [h3]
    simp only [fac, h4]
  rw [mono, prod_split _ i, h1, h2]

lemma mono_split (x : ι → ℝ) (S : Finset ι) (m : ι → ℕ) (i : ι) (hi : i ∈ S) :
    mono x S m = X * low x S m i + X * mono x (S.erase i) m := by
  have e1 : mono x (S.erase i) m = X ^ (S.card - 1) *
      (C (x i ^ (m i) / ((m i).factorial : ℝ)) * ∏ j ∈ univ.erase i, fac x S m j) := by
    have h1 : fac x (S.erase i) m i = C (x i ^ (m i) / ((m i).factorial : ℝ)) := by
      simp only [fac, Finset.notMem_erase, if_false]
    have h2 : ∏ j ∈ univ.erase i, fac x (S.erase i) m j = ∏ j ∈ univ.erase i, fac x S m j := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have h3 : j ≠ i := (Finset.mem_erase.1 hj).1
      simp only [fac, Finset.mem_erase, h3, ne_eq, not_false_eq_true, true_and]
    rw [mono, prod_split _ i, card_erase_of_mem hi, h1, h2]
  have hc : S.card = S.card - 1 + 1 := by have := Finset.card_pos.2 ⟨i, hi⟩; omega
  rw [e1, low, mono_lower, mono, prod_split _ i]
  simp only [if_pos hi]
  have hf : fac x S m i = P (x i) (m i) := by simp [fac, hi]
  rw [hf]
  rcases h : m i with _ | a
  · rw [if_neg (by omega), P_zero]
    nth_rw 1 [hc]
    simp; ring
  · rw [if_pos (by omega), P_succ, Nat.add_sub_cancel]
    rw [hc]
    simp only [Nat.add_sub_cancel]
    ring

lemma fac_euler (x : ι → ℝ) (S : Finset ι) (m : ι → ℕ) (i : ι) :
    C (x i) * low x S m i + X * (X ^ S.card *
      ((∏ j ∈ univ.erase i, fac x S m j) * derivative (fac x S m i)))
      = C (m i : ℝ) * mono x S m := by
  rw [low, mono_lower, mono, prod_split _ i]
  set R := ∏ j ∈ univ.erase i, fac x S m j
  unfold fac
  by_cases hi : i ∈ S
  · simp only [if_pos hi]
    rcases h : m i with _ | a
    · simp [P_zero]
    · rw [if_pos (by omega), Nat.add_sub_cancel]
      linear_combination X ^ S.card * R * P_deriv (x i) a
  · simp only [if_neg hi]
    rcases h : m i with _ | a
    · simp
    · rw [if_pos (by omega), Nat.add_sub_cancel]
      have h1 := congrArg (C : ℝ → ℝ[X]) (pfac (x i) a)
      rw [C_mul, C_mul] at h1
      rw [derivative_C]
      linear_combination X ^ S.card * R * h1

lemma mono_euler (x : ι → ℝ) (S : Finset ι) (m : ι → ℕ) :
    ∑ i, C (x i) * low x S m i + X * derivative (mono x S m)
      = C ((S.card : ℝ) + ∑ i, (m i : ℝ)) * mono x S m := by
  have h1 : X * derivative (mono x S m) = C (S.card : ℝ) * mono x S m + ∑ i, X * (X ^ S.card *
      ((∏ j ∈ univ.erase i, fac x S m j) * derivative (fac x S m i))) := by
    rw [mono, derivative_mul, Polynomial.derivative_prod_finset, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
    congr 1
    rw [derivative_X_pow]
    rcases S.card with _ | k
    · simp
    · rw [Nat.add_sub_cancel]; ring
  rw [h1, add_left_comm, ← Finset.sum_add_distrib]
  simp only [fac_euler]
  rw [← Finset.sum_mul, C_add, map_sum, add_mul]

noncomputable def con (B : Finset (ι → ℕ)) (i : ι) : Finset (ι → ℕ) :=
  B.preimage (fun m => m + Pi.single i 1) (fun _ _ _ _ h => add_right_cancel h)

lemma mem_con {B : Finset (ι → ℕ)} {i : ι} {m : ι → ℕ} : m ∈ con B i ↔ m + Pi.single i 1 ∈ B := by
  unfold con; exact Finset.mem_preimage

lemma sub_add_single {m : ι → ℕ} {i : ι} (h : 0 < m i) :
    m - Pi.single i 1 + Pi.single i 1 = m := by
  ext j
  by_cases hj : j = i
  · subst hj; simp; omega
  · simp [Pi.single_apply, hj]

noncomputable def V (x : ι → ℝ) (r : ℕ) (S : Finset ι) (B : Finset (ι → ℕ)) : ℝ :=
  ∑ m ∈ B, L r (mono x S m)

lemma V_con (x : ι → ℝ) (r : ℕ) (S : Finset ι) (B : Finset (ι → ℕ)) (i : ι) :
    V x r S (con B i) = ∑ m ∈ B, L r (low x S m i) := by
  have : ∑ m ∈ B, L r (low x S m i) = ∑ m ∈ B with 0 < m i, L r (mono x S (m - Pi.single i 1)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold low; split_ifs <;> simp
  rw [this, V]
  refine Finset.sum_bij' (fun m _ => m + Pi.single i 1) (fun m _ => m - Pi.single i 1) ?_ ?_ ?_ ?_ ?_
  · intro m hm; simp [mem_con.1 hm]
  · intro m hm
    rw [mem_filter] at hm
    rw [mem_con, sub_add_single hm.2]; exact hm.1
  · intro m _; simp
  · intro m hm; exact sub_add_single (mem_filter.1 hm).2
  · intro m _; simp

lemma V_split (x : ι → ℝ) (r : ℕ) (S : Finset ι) (B : Finset (ι → ℕ)) (i : ι) (hi : i ∈ S) :
    V x (r+1) S B = V x r S (con B i) + V x r (S.erase i) B := by
  rw [V_con, V, V, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mono_split x S m i hi, map_add, L_X, L_X]

lemma V_euler (x : ι → ℝ) (r : ℕ) (S : Finset ι) (B : Finset (ι → ℕ)) (d : ℝ)
    (hB : ∀ m ∈ B, ∑ i, (m i : ℝ) = d) :
    ∑ i, x i * V x r S (con B i) + V x (r+1) S B = (d + S.card - 1 - r) * V x r S B := by
  simp only [V_con, Finset.mul_sum]
  rw [Finset.sum_comm, V, V, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h := congrArg (L r) (mono_euler x S m)
  rw [map_add, map_sum, L_eul, ← smul_eq_C_mul, map_smul] at h
  simp only [← smul_eq_C_mul, map_smul, smul_eq_mul] at h
  have h2 : ∑ i, (m i : ℝ) = d := hB m hm
  rw [h2] at h
  linear_combination h

lemma NN_mono {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (S : Finset ι) (m : ι → ℕ) :
    NN (∏ i, fac x S m i) := by
  refine NN.prod _ _ fun i => ?_
  unfold fac; split_ifs
  · exact NN.P (hx i) _
  · exact NN.C (by have := hx i; positivity)

lemma V_nonneg {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (r : ℕ) (S : Finset ι) (B : Finset (ι → ℕ)) :
    0 ≤ V x r S B :=
  Finset.sum_nonneg fun _ _ => L_nonneg _ ((NN.Xpow _).mul (NN_mono hx _ _))

lemma V_pos {x : ι → ℝ} (hx : ∀ i, 0 < x i) {S : Finset ι} (hS : S.Nonempty)
    {B : Finset (ι → ℕ)} (hB : B.Nonempty) : 0 < V x 0 S B := by
  refine Finset.sum_pos (fun m _ => ?_) hB
  have hc : S.card = S.card - 1 + 1 := by have := Finset.card_pos.2 hS; omega
  rw [mono, hc, pow_succ', mul_assoc]
  refine L_pos ((NN.Xpow _).mul (NN_mono (fun i => (hx i).le) _ _)) ?_
  refine mul_ne_zero (pow_ne_zero _ X_ne_zero) (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
  unfold fac; split_ifs
  · exact P_ne _
  · rw [Ne, C_eq_zero]; have := hx i; positivity

end Swarm
