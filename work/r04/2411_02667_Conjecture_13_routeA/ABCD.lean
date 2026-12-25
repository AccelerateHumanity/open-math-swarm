import Mathlib
set_option linter.deprecated false
namespace Swarm
open Finset

lemma spec {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (b : n → ℝ)
    (h : ∀ (μ : ℝ) (u : n → ℝ), A.mulVec u = μ • u → u ≠ 0 → μ ≤ 0 ∨ u ⬝ᵥ b = 0) :
    b ⬝ᵥ (A.mulVec b) ≤ 0 := by
  classical
  set U := hA.eigenvectorBasis with hU
  have key : ∀ y z : n → ℝ, y ⬝ᵥ z = ∑ i, ((U i : n → ℝ) ⬝ᵥ y) * ((U i : n → ℝ) ⬝ᵥ z) := by
    intro y z
    have := U.sum_inner_mul_inner (WithLp.toLp 2 y) (WithLp.toLp 2 z)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at this
    rw [dotProduct_comm, ← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_comm z]
  rw [key]
  refine Finset.sum_nonpos fun i _ => ?_
  have hi := hA.mulVec_eigenvectorBasis i
  have h1 : (U i : n → ℝ) ⬝ᵥ (A.mulVec b) = hA.eigenvalues i * ((U i : n → ℝ) ⬝ᵥ b) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have : A.transpose = A := by
      have h2 := hA
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h2
      exact h2
    rw [this, hi, smul_dotProduct, smul_eq_mul]
  rw [h1]
  have hne : (U i : n → ℝ) ≠ 0 := by
    intro h0
    have := U.orthonormal.ne_zero i
    apply this
    ext a
    exact congrFun h0 a
  rcases h _ _ hi hne with h2 | h2
  · nlinarith [mul_self_nonneg ((U i : n → ℝ) ⬝ᵥ b)]
  · rw [h2]; simp

/-- local-to-global lemma -/
lemma trickle {n : Type*} [Fintype n] [DecidableEq n] (M : n → n → ℝ) (hM : ∀ a b, M a b = M b a)
    (lam w : n → ℝ) (hl : ∀ a, 0 < lam a) (hw : ∀ a, w a = ∑ b, M a b * lam b)
    (hw0 : ∀ a, 0 ≤ w a)
    (hoff : ∀ a b, a ≠ b → 0 ≤ M a b)
    (hloc : ∀ c : n → ℝ, ∑ a, c a * ∑ b, M a b * c b ≤ ∑ a, lam a * (∑ b, M a b * c b) ^ 2 / w a)
    (hconn : ∀ c : n → ℝ, (∀ a b, a ≠ b → M a b ≠ 0 → c a = c b) →
      ∀ a b, w a ≠ 0 → w b ≠ 0 → c a = c b)
    (c' : n → ℝ) (hc' : ∑ a, w a * c' a = 0) :
    ∑ a, c' a * ∑ b, M a b * c' b ≤ 0 := by
  classical
  set s2 : n → ℝ := fun a => if w a = 0 then 1 else w a / lam a with hs2
  have s2pos : ∀ a, 0 < s2 a := by
    intro a
    simp only [hs2]
    split_ifs with h
    · exact one_pos
    · exact div_pos (lt_of_le_of_ne (hw0 a) (Ne.symm h)) (hl a)
  set s : n → ℝ := fun a => Real.sqrt (s2 a) with hs
  have spos : ∀ a, 0 < s a := fun a => Real.sqrt_pos.2 (s2pos a)
  have ssq : ∀ a, s a * s a = s2 a := fun a => Real.mul_self_sqrt (s2pos a).le
  let A : Matrix n n ℝ := Matrix.of fun a b => M a b / (s a * s b)
  have hA : A.IsHermitian := by
    ext a b
    simp [A, hM a b, mul_comm]
  have main := spec A hA (fun a => s a * c' a) ?_
  · convert main using 1
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := (spos a).ne'; have := (spos b).ne'
    simp only [A, Matrix.of_apply]
    field_simp
  intro μ u hu hu0
  by_contra hcon
  push Not at hcon
  obtain ⟨hμ, hdot⟩ := hcon
  apply hdot
  set c : n → ℝ := fun a => u a / s a with hcdef
  have uc : ∀ a, u a = s a * c a := by
    intro a; have := (spos a).ne'; simp only [hcdef]; field_simp
  have hc : ∀ a, ∑ b, M a b * c b = μ * (s2 a * c a) := by
    intro a
    have h1 := congrFun hu a
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, A, Matrix.of_apply] at h1
    have h2 : ∑ b, M a b * c b = s a * ∑ b, M a b / (s a * s b) * u b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have := (spos a).ne'; have := (spos b).ne'
      simp only [hcdef]; field_simp
    rw [h2, h1, uc a, ← ssq]; ring
  set T := ∑ a, s2 a * c a ^ 2 with hT
  have Tpos : 0 < T := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hu0
    refine Finset.sum_pos' (fun a _ => by have := s2pos a; positivity) ⟨a, Finset.mem_univ _, ?_⟩
    have : c a ≠ 0 := div_ne_zero ha (spos a).ne'
    have := s2pos a; positivity
  have h1 : ∑ a, c a * ∑ b, M a b * c b = μ * T := by
    rw [hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hc]; ring
  have h2 : ∑ a, lam a * (∑ b, M a b * c b) ^ 2 / w a ≤ μ ^ 2 * T := by
    rw [hT, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [hc]
    by_cases h : w a = 0
    · rw [h, div_zero]; have := s2pos a; positivity
    · have h3 : s2 a = w a / lam a := by simp [hs2, h]
      have := (hl a).ne'
      rw [h3]; apply le_of_eq; field_simp
  have hμ1 : 1 ≤ μ := by
    have := hloc c
    rw [h1] at this
    have h3 : μ * T ≤ μ ^ 2 * T := this.trans h2
    have h4 : μ * 1 ≤ μ * μ := by
      have := le_of_mul_le_mul_right h3 Tpos
      nlinarith
    exact le_of_mul_le_mul_left h4 hμ
  -- Laplacian
  have lap : ∑ a, ∑ b, M a b * lam a * lam b * (c a / lam a - c b / lam b) ^ 2
      = 2 * ∑ a, w a / lam a * c a ^ 2 - 2 * (μ * T) := by
    have e1 : ∀ a b, M a b * lam a * lam b * (c a / lam a - c b / lam b) ^ 2
        = M a b * lam b * (c a ^ 2 / lam a) + M b a * lam a * (c b ^ 2 / lam b)
          - 2 * (c a * (M a b * c b)) := by
      intro a b
      have := (hl a).ne'; have := (hl b).ne'
      rw [hM b a]; field_simp; ring
    simp only [e1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a b => M b a * lam a * (c b ^ 2 / lam b))]
    have e2 : ∑ a, ∑ b, M a b * lam b * (c a ^ 2 / lam a) = ∑ a, w a / lam a * c a ^ 2 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_mul, ← hw]; ring
    have e3 : ∑ a, ∑ b, 2 * (c a * (M a b * c b)) = 2 * ∑ a, c a * ∑ b, M a b * c b := by
      simp only [Finset.mul_sum]
    rw [e2, e3, h1]
    ring
  have hle : ∀ a, w a / lam a * c a ^ 2 ≤ s2 a * c a ^ 2 := by
    intro a
    simp only [hs2]
    split_ifs with h
    · rw [h]; simp; positivity
    · exact le_rfl
  have hsum : ∑ a, w a / lam a * c a ^ 2 ≤ T := Finset.sum_le_sum fun a _ => hle a
  have hterm : ∀ a b, 0 ≤ M a b * lam a * lam b * (c a / lam a - c b / lam b) ^ 2 := by
    intro a b
    by_cases h : a = b
    · subst h; simp
    · have := hoff a b h; have := hl a; have := hl b; positivity
  have hlap0 : 0 ≤ ∑ a, ∑ b, M a b * lam a * lam b * (c a / lam a - c b / lam b) ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hterm a b
  have hμT : T ≤ μ * T := by nlinarith
  have hlapz : ∑ a, ∑ b, M a b * lam a * lam b * (c a / lam a - c b / lam b) ^ 2 = 0 := by
    linarith
  have hsume : ∑ a, w a / lam a * c a ^ 2 = T := by linarith
  have hz : ∀ a, w a = 0 → c a = 0 := by
    intro a ha
    have := (Finset.sum_eq_sum_iff_of_le (fun a _ => hle a)).1 hsume a (Finset.mem_univ _)
    have h3 : s2 a = 1 := by simp [hs2, ha]
    rw [h3, ha, zero_div, zero_mul, one_mul] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 this.symm
  have hz2 : ∀ a b, a ≠ b → M a b ≠ 0 → c a / lam a = c b / lam b := by
    intro a b _ hm
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => Finset.sum_nonneg fun b _ => hterm a b)).1 hlapz a (Finset.mem_univ _)
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hterm a b)).1 h3 b (Finset.mem_univ _)
    have := (hl a).ne'; have := (hl b).ne'
    have h5 : (c a / lam a - c b / lam b) ^ 2 = 0 := by
      rcases mul_eq_zero.1 h4 with h | h
      · exact absurd h (mul_ne_zero (mul_ne_zero hm ‹_›) ‹_›)
      · exact h
    have := pow_eq_zero_iff (two_ne_zero) |>.1 h5
    linarith
  have hconst := hconn (fun a => c a / lam a) hz2
  have hgoal : u ⬝ᵥ (fun a => s a * c' a) = ∑ a, s2 a * c a * c' a := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [uc a, ← ssq]; ring
  rw [hgoal]
  by_cases hex : ∃ a0, w a0 ≠ 0
  · obtain ⟨a0, ha0⟩ := hex
    have : ∑ a, s2 a * c a * c' a = (c a0 / lam a0) * ∑ a, w a * c' a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : w a = 0
      · rw [hz a h, h]; ring
      · have h3 : s2 a = w a / lam a := by simp [hs2, h]
        have h4 := hconst a a0 h ha0
        have := (hl a).ne'
        have h5 : c a / lam a = c a0 / lam a0 := h4
        rw [← h5, h3]; field_simp
    rw [this, hc', mul_zero]
  · push Not at hex
    exact Finset.sum_eq_zero fun a _ => by rw [hz a (hex a)]; ring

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
  have := congrArg (fun p : ℝ[X] => p.coeff a) h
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
    have h4 : (m - Pi.single i 1 : ι → ℕ) j = m j := by simp [h3]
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


lemma con_comm (B : Finset (ι → ℕ)) (i j : ι) : con (con B i) j = con (con B j) i := by
  ext m; simp only [mem_con]; rw [add_right_comm]

lemma con_deg {B : Finset (ι → ℕ)} {d : ℝ} (hB : ∀ m ∈ B, ∑ i, (m i : ℝ) = d) (k : ι) :
    ∀ m ∈ con B k, ∑ i, (m i : ℝ) = d - 1 := by
  intro m hm
  have := hB _ (mem_con.1 hm)
  simp only [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib] at this
  have h2 : ∑ i, (((Pi.single k 1 : ι → ℕ) i : ℕ) : ℝ) = 1 := by
    simp [Pi.single_apply]
  linarith

lemma V_empty (x : ι → ℝ) (r : ℕ) (S : Finset ι) : V x r S ∅ = 0 := by simp [V]
lemma con_empty (i : ι) : con (∅ : Finset (ι → ℕ)) i = ∅ := by ext m; simp [mem_con]

lemma V_emptyS (x : ι → ℝ) (r : ℕ) (B : Finset (ι → ℕ)) : V x r ∅ B = 0 := by
  refine Finset.sum_eq_zero fun m _ => ?_
  have : mono x ∅ m = monomial 0 (∏ i, (x i ^ (m i) / ((m i).factorial : ℝ))) := by
    simp only [mono, fac, Finset.notMem_empty, if_false, Finset.card_empty, pow_zero, one_mul]
    rw [monomial_zero_left, map_prod]
  rw [this, L_mon, if_neg (by omega)]

/-- directional derivative -/
noncomputable def D (x : ι → ℝ) (r : ℕ) (S : Finset ι) (B : Finset (ι → ℕ)) (p : ι → ℝ) (q : ℝ) : ℝ :=
  ∑ i, p i * V x r S (con B i) + q * V x (r+1) S B

/-- second directional derivative -/
noncomputable def Q (x : ι → ℝ) (r : ℕ) (S : Finset ι) (B : Finset (ι → ℕ))
    (p : ι → ℝ) (q : ℝ) (p' : ι → ℝ) (q' : ℝ) : ℝ :=
  ∑ i, p i * D x r S (con B i) p' q' + q * D x (r+1) S B p' q'

lemma Q_symm (x : ι → ℝ) (r : ℕ) (S : Finset ι) (B : Finset (ι → ℕ))
    (p : ι → ℝ) (q : ℝ) (p' : ι → ℝ) (q' : ℝ) : Q x r S B p q p' q' = Q x r S B p' q' p q := by
  have h : ∀ (p : ι → ℝ) (q : ℝ) (p' : ι → ℝ) (q' : ℝ), Q x r S B p q p' q' =
      ∑ i, ∑ j, p i * p' j * V x r S (con (con B i) j) +
      q' * ∑ i, p i * V x (r+1) S (con B i) + q * ∑ i, p' i * V x (r+1) S (con B i)
       + q * q' * V x (r+1+1) S B := by
    intro p q p' q'
    simp only [Q, D, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have h1 : ∀ i j, p i * (p' j * V x r S (con (con B i) j)) = p i * p' j * V x r S (con (con B i) j) :=
      fun i j => by ring
    have h2 : ∀ i, p i * (q' * V x (r+1) S (con B i)) = q' * (p i * V x (r+1) S (con B i)) :=
      fun i => by ring
    simp only [h1, h2]; ring
  rw [h, h, Finset.sum_comm]
  have : ∀ i j, p j * p' i * V x r S (con (con B j) i) = p' i * p j * V x r S (con (con B i) j) := by
    intro i j; rw [con_comm B j i]; ring
  simp only [this]; ring

lemma D_lin (x : ι → ℝ) (r : ℕ) (S : Finset ι) (B : Finset (ι → ℕ)) (a b : ℝ)
    (p : ι → ℝ) (q : ℝ) (p' : ι → ℝ) (q' : ℝ) :
    D x r S B (fun i => a * p i + b * p' i) (a * q + b * q') = a * D x r S B p q + b * D x r S B p' q' := by
  simp only [D, mul_add, Finset.mul_sum, add_mul, Finset.sum_add_distrib, mul_assoc]; ring

lemma Q_lin (x : ι → ℝ) (r : ℕ) (S : Finset ι) (B : Finset (ι → ℕ)) (a b : ℝ)
    (p : ι → ℝ) (q : ℝ) (p' : ι → ℝ) (q' : ℝ) (p1 : ι → ℝ) (q1 : ℝ) :
    Q x r S B (fun i => a * p i + b * p' i) (a * q + b * q') p1 q1
      = a * Q x r S B p q p1 q1 + b * Q x r S B p' q' p1 q1 := by
  simp only [Q, mul_add, Finset.mul_sum, add_mul, Finset.sum_add_distrib, mul_assoc]; ring

lemma Q_quad (x : ι → ℝ) (r : ℕ) (S : Finset ι) (B : Finset (ι → ℕ)) (a b : ℝ)
    (p : ι → ℝ) (q : ℝ) (p' : ι → ℝ) (q' : ℝ) :
    Q x r S B (fun i => a * p i + b * p' i) (a * q + b * q')
      (fun i => a * p i + b * p' i) (a * q + b * q')
      = a^2 * Q x r S B p q p q + 2 * a * b * Q x r S B p q p' q' + b^2 * Q x r S B p' q' p' q' := by
  rw [Q_lin, Q_symm x r S B p q, Q_symm x r S B p' q', Q_lin, Q_lin, Q_symm x r S B p' q' p q]; ring

lemma D_split (x : ι → ℝ) (r : ℕ) (S : Finset ι) (B : Finset (ι → ℕ)) (i : ι) (hi : i ∈ S)
    (p : ι → ℝ) (q : ℝ) :
    D x (r+1) S B p q = D x r S (con B i) p q + D x r (S.erase i) B p q := by
  simp only [D]
  rw [V_split x (r+1) S B i hi]
  have : ∀ j, p j * V x (r+1) S (con B j) =
      p j * V x r S (con (con B i) j) + p j * V x r (S.erase i) (con B j) := by
    intro j; rw [V_split x r S (con B j) i hi, con_comm B j i]; ring
  simp only [this, Finset.sum_add_distrib]; ring

lemma Q_split (x : ι → ℝ) (r : ℕ) (S : Finset ι) (B : Finset (ι → ℕ)) (i : ι) (hi : i ∈ S)
    (p : ι → ℝ) (q : ℝ) (p' : ι → ℝ) (q' : ℝ) :
    Q x (r+1) S B p q p' q' = Q x r S (con B i) p q p' q' + Q x r (S.erase i) B p q p' q' := by
  simp only [Q]
  rw [D_split x (r+1) S B i hi]
  have : ∀ j, p j * D x (r+1) S (con B j) p' q' =
      p j * D x r S (con (con B i) j) p' q' + p j * D x r (S.erase i) (con B j) p' q' := by
    intro j; rw [D_split x r S (con B j) i hi, con_comm B j i]; ring
  simp only [this, Finset.sum_add_distrib]; ring

lemma D_ell (x : ι → ℝ) (r : ℕ) (S : Finset ι) (B : Finset (ι → ℕ)) (d : ℝ)
    (hB : ∀ m ∈ B, ∑ i, (m i : ℝ) = d) :
    D x r S B x 1 = (d + S.card - 1 - r) * V x r S B := by
  rw [← V_euler x r S B d hB, D, one_mul]

lemma D_avg (x : ι → ℝ) (r : ℕ) (S : Finset ι) (B : Finset (ι → ℕ)) (d : ℝ)
    (hB : ∀ m ∈ B, ∑ i, (m i : ℝ) = d) (p : ι → ℝ) (q : ℝ) :
    ∑ k, x k * D x r S (con B k) p q + D x (r+1) S B p q = (d + S.card - 2 - r) * D x r S B p q := by
  have h := Q_symm x r S B x 1 p q
  simp only [Q, one_mul] at h
  rw [h, D_ell x (r+1) S B d hB]
  have : ∀ i, p i * D x r S (con B i) x 1 = (d + S.card - 2 - r) * (p i * V x r S (con B i)) := by
    intro i; rw [D_ell x r S _ _ (con_deg hB i)]; ring
  rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum, D]; push_cast; ring

lemma Q_ell (x : ι → ℝ) (r : ℕ) (S : Finset ι) (B : Finset (ι → ℕ)) (d : ℝ)
    (hB : ∀ m ∈ B, ∑ i, (m i : ℝ) = d) (p : ι → ℝ) (q : ℝ) :
    Q x r S B x 1 p q = (d + S.card - 2 - r) * D x r S B p q := by
  rw [← D_avg x r S B d hB, Q, one_mul]

lemma Q_avg (x : ι → ℝ) (r : ℕ) (S : Finset ι) (B : Finset (ι → ℕ)) (d : ℝ)
    (hB : ∀ m ∈ B, ∑ i, (m i : ℝ) = d) (p : ι → ℝ) (q : ℝ) (p' : ι → ℝ) (q' : ℝ) :
    ∑ k, x k * Q x r S (con B k) p q p' q' + Q x (r+1) S B p q p' q'
      = (d + S.card - 3 - r) * Q x r S B p q p' q' := by
  have h1 : ∀ i, p i * (∑ k, x k * D x r S (con (con B k) i) p' q' + D x (r+1) S (con B i) p' q')
      = (d + S.card - 3 - r) * (p i * D x r S (con B i) p' q') := by
    intro i
    have := D_avg x r S (con B i) _ (con_deg hB i) p' q'
    simp only [fun k => con_comm B k i]
    rw [this]; ring
  have h2 := D_avg x (r+1) S B d hB p' q'
  have h3 : (d + S.card - 3 - r) * Q x r S B p q p' q' =
      ∑ i, p i * (∑ k, x k * D x r S (con (con B k) i) p' q' + D x (r+1) S (con B i) p' q')
      + q * (∑ k, x k * D x (r+1) S (con B k) p' q' + D x (r+1+1) S B p' q') := by
    simp only [h1]; rw [h2, Q, ← Finset.mul_sum]; push_cast; ring
  rw [h3]
  simp only [Q, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e1 : ∀ i k, x k * (p i * D x r S (con (con B k) i) p' q') =
      p i * (x k * D x r S (con (con B k) i) p' q') := fun i k => by ring
  have e2 : ∀ k, x k * (q * D x (r+1) S (con B k) p' q') = q * (x k * D x (r+1) S (con B k) p' q') :=
    fun k => by ring
  simp only [e1, e2]; ring

lemma D_emptyB (x : ι → ℝ) (r : ℕ) (S : Finset ι) (p : ι → ℝ) (q : ℝ) : D x r S ∅ p q = 0 := by
  simp [D, con_empty, V_empty]
lemma D_emptyS (x : ι → ℝ) (r : ℕ) (B : Finset (ι → ℕ)) (p : ι → ℝ) (q : ℝ) : D x r ∅ B p q = 0 := by
  simp [D, V_emptyS]
lemma Q_emptyB (x : ι → ℝ) (r : ℕ) (S : Finset ι) (p : ι → ℝ) (q : ℝ) (p' : ι → ℝ) (q' : ℝ) :
    Q x r S ∅ p q p' q' = 0 := by simp [Q, con_empty, D_emptyB]
lemma Q_emptyS (x : ι → ℝ) (r : ℕ) (B : Finset (ι → ℕ)) (p : ι → ℝ) (q : ℝ) (p' : ι → ℝ) (q' : ℝ) :
    Q x r ∅ B p q p' q' = 0 := by simp [Q, D_emptyS]

/-- Lorentzian signature, as a reverse Cauchy-Schwarz inequality -/
def Hyp (x : ι → ℝ) (S : Finset ι) (B : Finset (ι → ℕ)) : Prop :=
  ∀ p q p' q', 0 ≤ Q x 0 S B p q p q →
    Q x 0 S B p q p q * Q x 0 S B p' q' p' q' ≤ (Q x 0 S B p q p' q')^2

/-- the exchange property of M-convex sets -/
def EX (B : Finset (ι → ℕ)) : Prop :=
  ∀ m ∈ B, ∀ m' ∈ B, ∀ j, m j < m' j → ∃ k, m' k < m k ∧ ∃ n ∈ B, n + Pi.single k 1 = m + Pi.single j 1

lemma EX.con {B : Finset (ι → ℕ)} (h : EX B) (i : ι) : EX (con B i) := by
  intro m hm m' hm' j hj
  rw [mem_con] at hm hm'
  obtain ⟨k, hk, n, hn, e⟩ := h _ hm _ hm' j (by simpa using hj)
  have hk' : m' k < m k := by simpa using hk
  have hkj : k ≠ j := by rintro rfl; omega
  refine ⟨k, hk', n - Pi.single i 1, ?_, ?_⟩
  · have : 0 < n i := by
      have := congrFun e i
      simp only [Pi.add_apply, Pi.single_eq_same] at this
      by_cases h1 : i = k
      · subst h1; simp at this; omega
      · have h2 : (Pi.single k 1 : ι → ℕ) i = 0 := by simp [h1]
        omega
    rw [mem_con, sub_add_single this]; exact hn
  · have : 0 < n i := by
      have := congrFun e i
      simp only [Pi.add_apply, Pi.single_eq_same] at this
      by_cases h1 : i = k
      · subst h1; simp at this; omega
      · have h2 : (Pi.single k 1 : ι → ℕ) i = 0 := by simp [h1]
        omega
    have h3 := sub_add_single this
    have h4 : n - Pi.single i 1 + Pi.single k 1 + Pi.single i 1 = m + Pi.single j 1 + Pi.single i 1 := by
      rw [add_right_comm, h3, e, add_right_comm]
    exact add_right_cancel h4

lemma rcs {A B C a b : ℝ} (hA : 0 ≤ A) (h : a^2*C + 2*a*b*B + b^2*A ≤ 0) (h0 : a = 0 → A ≤ 0) :
    A * C ≤ B^2 := by
  rcases hA.eq_or_lt with h1 | h1
  · rw [← h1]; nlinarith [sq_nonneg B]
  have ha : a ≠ 0 := fun h2 => absurd (h0 h2) (not_le.2 h1)
  have ha2 : 0 < a^2 := by positivity
  have h3 : a^2 * (A*C) ≤ a^2 * B^2 := by nlinarith [sq_nonneg (A*b + a*B), mul_nonneg hA (neg_nonneg.2 h)]
  exact le_of_mul_le_mul_left h3 ha2

/-- a linear functional with negative semidefinite kernel gives the signature condition -/
lemma hyp_of_fun (x : ι → ℝ) (S : Finset ι) (B : Finset (ι → ℕ)) (F : (ι → ℝ) → ℝ → ℝ)
    (hF : ∀ (a b : ℝ) p q p' q', F (fun i => a * p i + b * p' i) (a * q + b * q') = a * F p q + b * F p' q')
    (h : ∀ p q, F p q = 0 → Q x 0 S B p q p q ≤ 0) : Hyp x S B := by
  intro p q p' q' h0
  have h1 := h _ _ (show F (fun i => F p q * p' i + (-F p' q') * p i) (F p q * q' + (-F p' q') * q) = 0 by
    rw [hF]; ring)
  rw [Q_quad, Q_symm x 0 S B p' q' p q] at h1
  exact rcs h0 h1 (fun h2 => h p q h2)

lemma hyp_low (x : ι → ℝ) (S : Finset ι) (B : Finset (ι → ℕ)) (hB : ∀ i j, con (con B i) j = ∅) :
    Hyp x S B := by
  intro p q p' q' _
  have h : ∀ (p : ι → ℝ) (q : ℝ) (p' : ι → ℝ) (q' : ℝ), Q x 0 S B p q p' q' =
      q' * ∑ i, p i * V x 1 S (con B i) + q * ∑ i, p' i * V x 1 S (con B i)
       + q * q' * V x 2 S B := by
    intro p q p' q'
    simp only [Q, D, hB, V_empty, mul_zero, Finset.sum_const_zero, zero_add, mul_add, Finset.mul_sum]
    have h2 : ∀ i, p i * (q' * V x 1 S (con B i)) = q' * (p i * V x 1 S (con B i)) :=
      fun i => by ring
    simp only [h2]; ring
  rw [h, h, h]
  nlinarith [sq_nonneg (q' * ∑ i, p i * V x 1 S (con B i) - q * ∑ i, p' i * V x 1 S (con B i))]

lemma psd_of_rel (K : ι → ι → ℝ) (h01 : ∀ i j, K i j = 0 ∨ K i j = 1) (hs : ∀ i j, K i j = K j i)
    (ht : ∀ i j k, K i j = 1 → K j k = 1 → K i k = 1) (p : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, K i j * p i * p j := by
  set n : ι → ℝ := fun k => ∑ i, K k i with hn
  have hK0 : ∀ i j, 0 ≤ K i j := fun i j => by rcases h01 i j with h | h <;> simp [h]
  have hnn : ∀ i j, K i j = 1 → n i = n j := by
    intro i j h
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases h01 j k with h1 | h1
    · rcases h01 i k with h2 | h2
      · rw [h1, h2]
      · have := ht j i k (by rw [hs]; exact h) h2; rw [this] at h1; norm_num at h1
    · rw [h1, ht i j k h h1]
  have hnpos : ∀ i j, K i j = 1 → 0 < n i := fun i j h =>
    lt_of_lt_of_le (by rw [h]; exact one_pos) (Finset.single_le_sum (f := fun k => K i k)
      (fun k _ => hK0 i k) (mem_univ j))
  have key : ∑ i, ∑ j, K i j * p i * p j = ∑ k, (1 / n k) * (∑ i, K k i * p i)^2 := by
    have e1 : ∀ k, (1 / n k) * (∑ i, K k i * p i)^2 = ∑ i, ∑ j, (1 / n k * K k i * K k j) * (p i * p j) := by
      intro k
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e1]
    refine Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, mul_assoc]
    congr 1
    rcases h01 i j with h | h
    · rw [h]; symm
      refine Finset.sum_eq_zero fun k _ => ?_
      rcases h01 k i with h1 | h1
      · rw [h1]; ring
      · rcases h01 k j with h2 | h2
        · rw [h2]; ring
        · have := ht i k j (by rw [hs]; exact h1) h2; rw [this] at h; norm_num at h
    · have e2 : ∀ k, 1 / n k * K k i * K k j = 1 / n i * K i k := by
        intro k
        rcases h01 k i with h1 | h1
        · rw [hs i k, h1]; ring
        · rw [hs i k, h1, ht k i j h1 h, hnn k i h1]; ring
      simp only [e2]
      rw [← Finset.mul_sum, h]
      have := (hnpos i j h).ne'
      change 1 = 1 / n i * n i
      field_simp
  rw [key]
  refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ (sq_nonneg _)
  exact one_div_nonneg.2 (Finset.sum_nonneg fun i _ => hK0 k i)

lemma V_pos_iff {x : ι → ℝ} (hx : ∀ i, 0 < x i) {S : Finset ι} {B : Finset (ι → ℕ)} :
    V x 0 S B ≠ 0 ↔ S.Nonempty ∧ B.Nonempty := by
  constructor
  · intro h
    constructor
    · by_contra h1; rw [Finset.not_nonempty_iff_eq_empty] at h1; subst h1; exact h (V_emptyS _ _ _)
    · by_contra h1; rw [Finset.not_nonempty_iff_eq_empty] at h1; subst h1; exact h (V_empty _ _ _)
  · rintro ⟨h1, h2⟩; exact (V_pos hx h1 h2).ne'

lemma Q_zero {x : ι → ℝ} (hx : ∀ i, 0 < x i) {S : Finset ι} {B : Finset (ι → ℕ)}
    (h : V x 0 S B = 0) (p : ι → ℝ) (q : ℝ) (p' : ι → ℝ) (q' : ℝ) : Q x 0 S B p q p' q' = 0 := by
  by_cases h1 : S.Nonempty
  · by_cases h2 : B.Nonempty
    · exact absurd h (V_pos_iff hx |>.2 ⟨h1, h2⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at h2; subst h2; exact Q_emptyB _ _ _ _ _ _ _
  · rw [Finset.not_nonempty_iff_eq_empty] at h1; subst h1; exact Q_emptyS _ _ _ _ _ _ _

def pc (S : Finset ι) (c : ι ⊕ ι → ℝ) (i : ι) : ℝ := c (.inl i) - if i ∈ S then c (.inr i) else 0
def qc (S : Finset ι) (c : ι ⊕ ι → ℝ) : ℝ := ∑ i, if i ∈ S then c (.inr i) else 0

lemma gen_sum (S : Finset ι) (c : ι ⊕ ι → ℝ) (T : ι → ℝ) (T0 : ℝ) :
    ∑ i, c (.inl i) * T i + ∑ i, c (.inr i) * (if i ∈ S then T0 - T i else 0)
      = ∑ i, pc S c i * T i + qc S c * T0 := by
  rw [qc, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold pc; split_ifs <;> ring

/-- derivative along generator `a` of the derivative along `(p,q)` -/
noncomputable def g (x : ι → ℝ) (S : Finset ι) (B : Finset (ι → ℕ)) (a : ι ⊕ ι) (p : ι → ℝ) (q : ℝ) : ℝ :=
  match a with
  | .inl i => D x 0 S (con B i) p q
  | .inr i => if i ∈ S then D x 0 (S.erase i) B p q else 0

lemma Q_gen (x : ι → ℝ) (S : Finset ι) (B : Finset (ι → ℕ)) (c : ι ⊕ ι → ℝ) (p : ι → ℝ) (q : ℝ) :
    ∑ a, c a * g x S B a p q = Q x 0 S B (pc S c) (qc S c) p q := by
  rw [Fintype.sum_sum_type, Q, ← gen_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [g]
  split_ifs with h
  · rw [D_split x 0 S B i h]; ring
  · rfl

/-- the Hessian matrix in the generators -/
noncomputable def M (x : ι → ℝ) (S : Finset ι) (B : Finset (ι → ℕ)) (a b : ι ⊕ ι) : ℝ :=
  g x S B a (pc S (Pi.single b 1)) (qc S (Pi.single b 1))

lemma M_symm (x : ι → ℝ) (S : Finset ι) (B : Finset (ι → ℕ)) (a b : ι ⊕ ι) :
    M x S B a b = M x S B b a := by
  have h : ∀ a b, M x S B a b = Q x 0 S B (pc S (Pi.single a 1)) (qc S (Pi.single a 1))
      (pc S (Pi.single b 1)) (qc S (Pi.single b 1)) := by
    intro a b
    rw [← Q_gen]
    simp [Pi.single_apply, M]
  rw [h, h, Q_symm]

lemma pc_inl (S : Finset ι) (j : ι) : pc S (Pi.single (.inl j) 1) = Pi.single j 1 := by
  ext i; simp [pc, Pi.single_apply]
lemma qc_inl (S : Finset ι) (j : ι) : qc S (Pi.single (.inl j) 1) = 0 := by
  simp [qc]
lemma pc_inr (S : Finset ι) (j : ι) (hj : j ∈ S) : pc S (Pi.single (.inr j) 1) = - Pi.single j 1 := by
  ext i
  by_cases h : i = j
  · subst h; simp [pc, hj]
  · simp [pc, h]
lemma pc_inr' (S : Finset ι) (j : ι) (hj : j ∉ S) : pc S (Pi.single (.inr j) 1) = 0 := by
  ext i
  by_cases h : i = j
  · subst h; simp [pc, hj]
  · simp [pc, h]
lemma qc_inr (S : Finset ι) (j : ι) : qc S (Pi.single (.inr j) 1) = if j ∈ S then 1 else 0 := by
  unfold qc
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma D_single (x : ι → ℝ) (r : ℕ) (S : Finset ι) (B : Finset (ι → ℕ)) (j : ι) :
    D x r S B (Pi.single j 1) 0 = V x r S (con B j) := by
  simp [D, Pi.single_apply]
lemma D_eta (x : ι → ℝ) (r : ℕ) (S : Finset ι) (B : Finset (ι → ℕ)) (j : ι) (hj : j ∈ S) :
    D x r S B (- Pi.single j 1) 1 = V x r (S.erase j) B := by
  simp [D, Pi.single_apply, V_split x r S B j hj]
lemma D_00 (x : ι → ℝ) (r : ℕ) (S : Finset ι) (B : Finset (ι → ℕ)) :
    D x r S B 0 0 = 0 := by simp [D]

lemma M_ll (x : ι → ℝ) (S : Finset ι) (B : Finset (ι → ℕ)) (i j : ι) :
    M x S B (.inl i) (.inl j) = V x 0 S (con (con B i) j) := by
  rw [M, pc_inl, qc_inl]; exact D_single _ _ _ _ _
lemma M_lr (x : ι → ℝ) (S : Finset ι) (B : Finset (ι → ℕ)) (i j : ι) :
    M x S B (.inl i) (.inr j) = if j ∈ S then V x 0 (S.erase j) (con B i) else 0 := by
  rw [M, qc_inr]
  split_ifs with h
  · rw [pc_inr S j h]; exact D_eta _ _ _ _ _ h
  · rw [pc_inr' S j h]; exact D_00 _ _ _ _
lemma M_rr (x : ι → ℝ) (S : Finset ι) (B : Finset (ι → ℕ)) (i j : ι) (hij : i ≠ j) :
    M x S B (.inr i) (.inr j) = if i ∈ S ∧ j ∈ S then V x 0 ((S.erase i).erase j) B else 0 := by
  rw [M, qc_inr]
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · rw [if_pos hj, if_pos ⟨hi, hj⟩, pc_inr S j hj]
      simp only [g, if_pos hi]
      exact D_eta _ _ _ _ _ (Finset.mem_erase.2 ⟨hij.symm, hj⟩)
    · rw [if_neg hj, if_neg (fun h => hj h.2), pc_inr' S j hj]
      simp only [g, if_pos hi]
      exact D_00 _ _ _ _
  · rw [if_neg (fun h : i ∈ S ∧ j ∈ S => hi h.1)]; simp only [g, if_neg hi]

lemma M_sum (x : ι → ℝ) (S : Finset ι) (B : Finset (ι → ℕ)) (a : ι ⊕ ι) (c : ι ⊕ ι → ℝ) :
    ∑ b, M x S B a b * c b = g x S B a (pc S c) (qc S c) := by
  have h : ∀ b, M x S B a b * c b = c b * g x S B b (pc S (Pi.single a 1)) (qc S (Pi.single a 1)) := by
    intro b; rw [M_symm, mul_comm]; rfl
  simp only [h]
  rw [Q_gen, Q_symm, ← Q_gen]
  simp [Pi.single_apply]

/-- coordinates of `(p,q)` in the generators -/
noncomputable def cc (S : Finset ι) (p : ι → ℝ) (q : ℝ) : ι ⊕ ι → ℝ
  | .inl i => p i + if i ∈ S then q / S.card else 0
  | .inr _ => q / S.card

lemma pc_cc (S : Finset ι) (p : ι → ℝ) (q : ℝ) : pc S (cc S p q) = p := by
  ext i; simp only [pc, cc]; ring
lemma qc_cc (S : Finset ι) (hS : S.Nonempty) (p : ι → ℝ) (q : ℝ) : qc S (cc S p q) = q := by
  have : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hS).ne'
  simp only [qc, cc]
  rw [← Finset.sum_filter]
  simp
  field_simp

lemma nonempty_con {B : Finset (ι → ℕ)} {m : ι → ℕ} (hm : m ∈ B) {i : ι} (h : 0 < m i) :
    m - Pi.single i 1 ∈ con B i := by rw [mem_con, sub_add_single h]; exact hm

lemma con2 {B : Finset (ι → ℕ)} {m : ι → ℕ} (hm : m ∈ B) {i j : ι} (hij : i ≠ j)
    (h : 0 < m i) (h' : 0 < m j) : (con (con B i) j).Nonempty :=
  ⟨_, nonempty_con (nonempty_con hm h) (by simpa [hij.symm] using h')⟩

/-- step of the induction -/
lemma hyp_step {x : ι → ℝ} (hx : ∀ i, 0 < x i) {S : Finset ι} (hS : S.Nonempty)
    {B : Finset (ι → ℕ)} (d : ℕ) (hd : 2 ≤ d) (hB : ∀ m ∈ B, ∑ i, m i = d) (hex : EX B)
    (hN : 4 ≤ d + S.card)
    (ih1 : ∀ i, Hyp x S (con B i)) (ih2 : ∀ i ∈ S, Hyp x (S.erase i) B) : Hyp x S B := by
  have hx0 : ∀ i, 0 ≤ x i := fun i => (hx i).le
  have hBr : ∀ m ∈ B, ∑ i, (m i : ℝ) = (d:ℝ) := fun m hm => by rw [← hB m hm]; push_cast; rfl
  have hSc : 0 < S.card := Finset.card_pos.2 hS
  have hScr : (0:ℝ) < S.card := by exact_mod_cast hSc
  set N : ℝ := (d:ℝ) + S.card - 3 with hNdef
  have hNpos : 0 < N := by
    have : (4:ℝ) ≤ d + S.card := by exact_mod_cast hN
    linarith
  have hce : ∀ i ∈ S, ((S.erase i).card : ℝ) = S.card - 1 := by
    intro i hi; rw [Finset.card_erase_of_mem hi, Nat.cast_sub hSc]; simp
  set lam := cc S x 1 with hlam
  have hl : ∀ a, 0 < lam a := by
    rintro (i | i)
    · simp only [hlam, cc]; have := hx i; split_ifs <;> positivity
    · simp only [hlam, cc]; positivity
  have hw1 : ∀ i, g x S B (.inl i) x 1 = (N+1) * V x 0 S (con B i) := by
    intro i; simp only [g]; rw [D_ell x 0 S _ _ (con_deg hBr i)]; push_cast; ring
  have hw2 : ∀ i ∈ S, g x S B (.inr i) x 1 = (N+1) * V x 0 (S.erase i) B := by
    intro i hi; simp only [g, if_pos hi]; rw [D_ell x 0 _ _ _ hBr, hce i hi]; push_cast; ring
  have hw3 : ∀ i, i ∉ S → ∀ p q, g x S B (.inr i) p q = 0 := by
    intro i hi p q; simp only [g, if_neg hi]
  refine hyp_of_fun x S B (fun p q => Q x 0 S B x 1 p q) ?_ ?_
  · intro a b p q p' q'
    rw [Q_symm, Q_lin, Q_symm x 0 S B p q, Q_symm x 0 S B p' q']
  intro p q hpq
  have main := trickle (M x S B) (M_symm x S B) lam (fun a => g x S B a x 1) hl ?_ ?_ ?_ ?_ ?_
    (cc S p q) ?_
  · have h1 : ∀ a, ∑ b, M x S B a b * cc S p q b = g x S B a p q := by
      intro a; rw [M_sum, pc_cc, qc_cc S hS]
    simp only [h1] at main
    rw [Q_gen, pc_cc, qc_cc S hS] at main
    exact main
  · intro a; rw [M_sum, pc_cc, qc_cc S hS]
  · rintro (i | i)
    · rw [hw1]; exact mul_nonneg (by linarith) (V_nonneg hx0 _ _ _)
    · by_cases hi : i ∈ S
      · rw [hw2 i hi]; exact mul_nonneg (by linarith) (V_nonneg hx0 _ _ _)
      · rw [hw3 i hi]
  · rintro (i | i) (j | j) hij
    · rw [M_ll]; exact V_nonneg hx0 _ _ _
    · rw [M_lr]; split_ifs; exacts [V_nonneg hx0 _ _ _, le_rfl]
    · rw [M_symm, M_lr]; split_ifs; exacts [V_nonneg hx0 _ _ _, le_rfl]
    · rw [M_rr _ _ _ _ _ (fun h => hij (by rw [h]))]; split_ifs; exacts [V_nonneg hx0 _ _ _, le_rfl]
  · -- local inequality
    intro c
    simp only [M_sum]
    set P := pc S c
    set R := qc S c
    rw [Q_gen]
    -- one state
    have one : ∀ (S' : Finset ι) (B' : Finset (ι → ℕ)) (d' : ℝ), (∀ m ∈ B', ∑ i, (m i : ℝ) = d') →
        d' + S'.card - 2 = N → Hyp x S' B' →
        Q x 0 S' B' P R P R ≤ N * ((D x 0 S' B' P R)^2 / D x 0 S' B' x 1) := by
      intro S' B' d' hd' hN' hH
      by_cases hv : V x 0 S' B' = 0
      · rw [Q_zero hx hv, D_ell x 0 S' B' d' hd', hv]; simp
      · have hvp : 0 < V x 0 S' B' := lt_of_le_of_ne (V_nonneg hx0 _ _ _) (Ne.symm hv)
        have hDp : 0 < D x 0 S' B' x 1 := by
          rw [D_ell x 0 S' B' d' hd']
          refine mul_pos ?_ hvp
          push_cast; linarith
        have e1 : ∀ p q, Q x 0 S' B' x 1 p q = N * D x 0 S' B' p q := by
          intro p q; rw [Q_ell x 0 S' B' d' hd', ← hN']; push_cast; ring
        have h2 := hH x 1 P R (by rw [e1]; positivity)
        rw [e1, e1] at h2
        rw [← mul_div_assoc, le_div_iff₀ hDp]
        have h3 : N * (Q x 0 S' B' P R P R * D x 0 S' B' x 1) ≤ N * (N * D x 0 S' B' P R ^ 2) := by
          nlinarith
        exact le_of_mul_le_mul_left h3 hNpos
    have h1 := Q_avg x 0 S B d hBr P R P R
    have h2 : Q x 1 S B P R P R = ∑ i, if i ∈ S then (1 / (S.card:ℝ)) *
        (Q x 0 S (con B i) P R P R + Q x 0 (S.erase i) B P R P R) else 0 := by
      rw [← Finset.sum_filter]
      rw [Finset.sum_congr rfl (g := fun _ => 1 / (S.card:ℝ) * Q x 1 S B P R P R)]
      · simp
        field_simp
      · intro i hi
        rw [Q_split x 0 S B i (Finset.mem_filter.1 hi).2]
    rw [zero_add, h2, ← Finset.sum_add_distrib] at h1
    have h3 : (d:ℝ) + S.card - 3 - ((0:ℕ):ℝ) = N := by push_cast; ring
    rw [h3] at h1
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    have h4 : N * Q x 0 S B P R P R ≤ N * ∑ i, (lam (.inl i) * g x S B (.inl i) P R ^ 2 / g x S B (.inl i) x 1
        + lam (.inr i) * g x S B (.inr i) P R ^ 2 / g x S B (.inr i) x 1) := by
      rw [← h1, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have k1 := one S (con B i) _ (con_deg hBr i) (by rw [hNdef]; ring) (ih1 i)
      simp only [hlam, cc, g]
      by_cases hi : i ∈ S
      · have k2 := one (S.erase i) B _ hBr (by rw [hNdef, hce i hi]; ring) (ih2 i hi)
        simp only [if_pos hi]
        have hxi := hx i
        have hs1 : 0 < 1 / (S.card : ℝ) := by positivity
        have k3 := mul_le_mul_of_nonneg_left k1 (add_pos hxi hs1).le
        have k4 := mul_le_mul_of_nonneg_left k2 hs1.le
        simp only [mul_div_assoc]
        linarith
      · simp only [if_neg hi]
        have k3 := mul_le_mul_of_nonneg_left k1 (hx i).le
        simp only [mul_div_assoc]
        have : (0:ℝ)^2/0 = 0 := by simp
        rw [this]
        linarith
    exact le_of_mul_le_mul_left h4 hNpos
  · -- connectivity
    intro c hc
    have key : ∃ κ, ∀ a, g x S B a x 1 ≠ 0 → c a = κ := by
      by_cases hBe : B.Nonempty
      swap
      · rw [Finset.not_nonempty_iff_eq_empty] at hBe; subst hBe
        refine ⟨0, ?_⟩
        rintro (i | i) h
        · exact absurd (by simp only [g]; rw [con_empty, D_emptyB]) h
        · exact absurd (by simp only [g]; rw [D_emptyB]; simp) h
      obtain ⟨m0, hm0⟩ := hBe
      have hi0 : ∃ i0, 0 < m0 i0 := by
        by_contra h; push Not at h
        have : ∑ i, m0 i = 0 := Finset.sum_eq_zero fun i _ => Nat.le_zero.1 (h i)
        have := hB m0 hm0; omega
      obtain ⟨i0, hi0⟩ := hi0
      have hne0 : (con B i0).Nonempty := ⟨_, nonempty_con hm0 hi0⟩
      by_cases h2 : 2 ≤ S.card
      · have lr : ∀ i j, (con B i).Nonempty → j ∈ S → c (.inl i) = c (.inr j) := by
          intro i j hi hj
          refine hc _ _ (by simp) ?_
          rw [M_lr, if_pos hj]
          refine (V_pos_iff hx).2 ⟨?_, hi⟩
          rw [← Finset.card_pos, Finset.card_erase_of_mem hj]; omega
        refine ⟨c (.inl i0), ?_⟩
        rintro (i | i) h
        · rw [hw1] at h
          have h3 := (V_pos_iff hx).1 (right_ne_zero_of_mul h)
          obtain ⟨s, hs⟩ := hS
          rw [lr i s h3.2 hs, lr i0 s hne0 hs]
        · by_cases hi : i ∈ S
          · exact (lr i0 i hne0 hi).symm
          · exact absurd (hw3 i hi _ _) h
      · refine ⟨c (.inl i0), ?_⟩
        rintro (i | i) h
        · rw [hw1] at h
          have h3 := (V_pos_iff hx).1 (right_ne_zero_of_mul h)
          have edge : ∀ i j m, m ∈ B → 0 < m i → 0 < m j → c (.inl i) = c (.inl j) := by
            intro i j m hm h1 h2
            by_cases hij : i = j
            · rw [hij]
            refine hc _ _ (by simpa using hij) ?_
            rw [M_ll]
            exact (V_pos_iff hx).2 ⟨hS, con2 hm hij h1 h2⟩
          obtain ⟨m1, hm1⟩ := h3.2
          rw [mem_con] at hm1
          set m := m1 + Pi.single i 1 with hmdef
          have hmi : 0 < m i := by simp [hmdef]
          by_cases hj : 0 < m i0
          · exact edge _ _ m hm1 hmi hj
          have hj0 : m i0 = 0 := by omega
          obtain ⟨k, hk, n, hn, e⟩ := hex m hm1 m0 hm0 i0 (by omega)
          have hki0 : k ≠ i0 := by rintro rfl; omega
          have ii0 : i ≠ i0 := by rintro rfl; omega
          have hev : ∀ l, n l + (Pi.single k 1 : ι → ℕ) l = m l + (Pi.single i0 1 : ι → ℕ) l :=
            fun l => congrFun e l
          have hni0 : 0 < n i0 := by
            have := hev i0; simp [hki0.symm] at this; omega
          have hnsum := hB n hn
          -- another element of n
          have : ∃ l, l ≠ i0 ∧ 0 < n l := by
            by_contra hcon; push Not at hcon
            have h5 : ∑ i, n i = n i0 := Finset.sum_eq_single i0
              (fun b _ hb => Nat.le_zero.1 (hcon b hb)) (by simp)
            have := hev i0; simp [hki0.symm] at this; omega
          obtain ⟨l, hl0, hl1⟩ := this
          have hml : 0 < m l := by
            have := hev l; simp [hl0] at this; omega
          rw [edge i l m hm1 hmi hml, edge l i0 n hn hl1 hni0]
        · by_cases hi : i ∈ S
          · rw [hw2 i hi] at h
            have h3 := ((V_pos_iff hx).1 (right_ne_zero_of_mul h)).1
            rw [← Finset.card_pos, Finset.card_erase_of_mem hi] at h3; omega
          · exact absurd (hw3 i hi _ _) h
    obtain ⟨κ, hκ⟩ := key
    intro a b ha hb
    rw [hκ a ha, hκ b hb]
  · -- orthogonality
    have h1 : ∀ a, g x S B a x 1 * cc S p q a = cc S p q a * g x S B a x 1 := fun a => mul_comm _ _
    simp only [h1]
    rw [Q_gen, pc_cc, qc_cc S hS, Q_symm]; exact hpq

lemma hyp_base {x : ι → ℝ} (hx : ∀ i, 0 < x i) (s : ι)
    {B : Finset (ι → ℕ)} (hB : ∀ m ∈ B, ∑ i, m i = 2) (hex : EX B) : Hyp x {s} B := by
  classical
  set n : ι → ι → ℝ := fun i j => V x 0 {s} (con (con B i) j) with hn
  have hns : ∀ i j, n i j = n j i := fun i j => by simp only [hn, con_comm]
  have hval : ∀ i j, n i j = if (Pi.single i 1 + Pi.single j 1 : ι → ℕ) ∈ B then 1 else 0 := by
    intro i j
    have h0 : ∀ m ∈ con (con B i) j, m = 0 := by
      intro m hm
      rw [mem_con, mem_con] at hm
      have := hB _ hm
      simp [Finset.sum_add_distrib, Pi.single_apply] at this
      ext k; exact this k
    have hiff : (0 : ι → ℕ) ∈ con (con B i) j ↔ (Pi.single i 1 + Pi.single j 1 : ι → ℕ) ∈ B := by
      rw [mem_con, mem_con, zero_add, add_comm]
    split_ifs with h
    · have : con (con B i) j = {0} := by
        ext m; rw [Finset.mem_singleton]
        exact ⟨h0 m, fun h1 => by rw [h1]; exact hiff.2 h⟩
      simp only [hn, this, V, Finset.sum_singleton]
      have h1 : mono x {s} 0 = monomial 1 1 := by
        rw [mono, Finset.prod_eq_one]
        · simp [monomial_one_one_eq_X]
        · intro i _; unfold fac; split_ifs <;> simp [P_zero]
      rw [h1, L_mon]; simp
    · have : con (con B i) j = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro m hm
        rw [h0 m hm] at hm
        exact h (hiff.1 hm)
      simp only [hn, this, V_empty]
  have hv1 : ∀ B', V x 1 {s} B' = V x 0 {s} (con B' s) := by
    intro B'; rw [V_split x 0 {s} B' s (by simp)]; simp [V_emptyS]
  have hv2 : V x 2 {s} B = n s s := by
    rw [V_split x 1 {s} B s (by simp), hv1]; simp [V_emptyS, hn]
  set nz : ι → Prop := fun i => ∃ j, n i j = 1 with hnz
  have h01 : ∀ i j, n i j = 0 ∨ n i j = 1 := fun i j => by rw [hval]; split_ifs <;> simp
  have hnnz : ∀ i j, ¬ nz i → n i j = 0 := fun i j h => (h01 i j).resolve_right fun h1 => h ⟨j, h1⟩
  -- transitivity of being parallel
  have htr : ∀ i j k, nz j → n i j = 0 → n j k = 0 → n i k = 0 := by
    intro i j k ⟨l, hl⟩ hij hjk
    by_contra hik
    have mem : ∀ i j, n i j ≠ 0 → (Pi.single i 1 + Pi.single j 1 : ι → ℕ) ∈ B := by
      intro i j h; by_contra h2; rw [hval, if_neg h2] at h; exact h rfl
    have hji : j ≠ i := by rintro rfl; exact hik hjk
    have hjk' : j ≠ k := by rintro rfl; exact hik hij
    obtain ⟨t, ht, m, hm, e⟩ := hex _ (mem i k hik) _ (mem j l (by rw [hl]; exact one_ne_zero)) j (by
      simp [hji, hjk'])
    have ht2 : t = i ∨ t = k := by
      by_contra h; push Not at h
      simp [h.1, h.2] at ht
    rcases ht2 with rfl | rfl
    · have : m = Pi.single j 1 + Pi.single k 1 := by
        apply add_right_cancel (b := (Pi.single t 1 : ι → ℕ)); rw [e]; abel
      rw [this] at hm
      rw [hval, if_pos hm] at hjk; exact one_ne_zero hjk
    · have : m = Pi.single i 1 + Pi.single j 1 := by
        apply add_right_cancel (b := (Pi.single t 1 : ι → ℕ)); rw [e]; abel
      rw [this] at hm
      rw [hval, if_pos hm] at hij; exact one_ne_zero hij
  set K : ι → ι → ℝ := fun i j => if nz i ∧ nz j then 1 - n i j else 0 with hK
  have hQ : ∀ p q, Q x 0 {s} B p q p q = ∑ i, ∑ j, n i j * (p i + if i = s then q else 0) * (p j + if j = s then q else 0) := by
    intro p q
    have e1 : Q x 0 {s} B p q p q = ∑ i, ∑ j, p i * p j * n i j + q * ∑ i, p i * n i s
        + (q * ∑ i, p i * n i s + q * q * n s s) := by
      simp only [Q, D, mul_add, Finset.sum_add_distrib, Finset.mul_sum, zero_add, hv1]
      rw [show (1 + 1 : ℕ) = 2 from rfl, hv2]
      congr 1
      · congr 1
        · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [hn]; ring
        · exact Finset.sum_congr rfl fun i _ => by simp only [hn]; ring
      · ring
    rw [e1]
    have e2 : ∀ i j, n i j * (p i + if i = s then q else 0) * (p j + if j = s then q else 0)
        = p i * p j * n i j + (if j = s then n i j * p i * q else 0) + (if i = s then n i j * p j * q else 0)
          + (if i = s then (if j = s then n i j * q * q else 0) else 0) := by
      intro i j; split_ifs <;> ring
    simp only [e2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have e3 : ∑ i, ∑ j, (if i = s then n i j * p j * q else 0) = ∑ j, n s j * p j * q := by
      rw [Finset.sum_comm]; simp
    have e4 : ∑ i, ∑ j, (if i = s then (if j = s then n i j * q * q else 0) else 0) = n s s * q * q := by
      rw [Finset.sum_comm]; simp
    rw [e3, e4]
    have e5 : ∑ j, n s j * p j * q = q * ∑ i, p i * n i s := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hns s i]; ring
    have e6 : ∑ i, n i s * p i * q = q * ∑ i, p i * n i s := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e5, e6]; ring
  refine hyp_of_fun x {s} B (fun p q => ∑ i, (if nz i then (p i + if i = s then q else 0) else 0)) ?_ ?_
  · intro a b p q p' q'
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  · intro p q h
    set z : ι → ℝ := fun i => p i + if i = s then q else 0 with hz
    have hpsd := psd_of_rel K ?_ ?_ ?_ z
    · rw [hQ]
      have e1 : ∑ i, ∑ j, n i j * z i * z j =
          (∑ i, if nz i then z i else 0) * (∑ i, if nz i then z i else 0) - ∑ i, ∑ j, K i j * z i * z j := by
        rw [Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hi : nz i
        · by_cases hj : nz j
          · simp only [hK, if_pos hi, if_pos hj, if_pos (And.intro hi hj)]; ring
          · have : n i j = 0 := by rw [hns]; exact hnnz j i hj
            simp [hK, hj, this]
        · simp [hK, hi, hnnz i j hi]
      change ∑ i, ∑ j, n i j * z i * z j ≤ 0
      rw [e1]
      have h' : (∑ i, if nz i then z i else 0) = 0 := h
      rw [h']; linarith
    · intro i j; simp only [hK]
      split_ifs
      · rcases h01 i j with h1 | h1 <;> simp [h1]
      · simp
    · intro i j; simp only [hK, and_comm, hns i j]
    · intro i j k h1 h2
      simp only [hK] at h1 h2 ⊢
      split_ifs at h1 h2 with a1 a2
      · rw [if_pos ⟨a1.1, a2.2⟩, htr i j k a1.2 (by linarith) (by linarith)]; ring
      all_goals first | (norm_num at h1; done) | (norm_num at h2; done)

theorem hyp_main {x : ι → ℝ} (hx : ∀ i, 0 < x i) : ∀ (n d : ℕ) (S : Finset ι) (B : Finset (ι → ℕ)),
    d + S.card = n → (∀ m ∈ B, ∑ i, m i = d) → EX B → Hyp x S B := by
  intro n
  induction n with
  | zero =>
    intro d S B h _ _
    have : S = ∅ := by rw [← Finset.card_eq_zero]; omega
    subst this
    intro p q p' q' _; simp [Q_emptyS]
  | succ n ih =>
    intro d S B h hB hex
    by_cases hS : S.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty] at hS; subst hS
      intro p q p' q' _; simp [Q_emptyS]
    by_cases hd : 2 ≤ d
    swap
    · refine hyp_low x S B fun i j => ?_
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      rw [mem_con, mem_con] at hm
      have := hB _ hm
      simp [Finset.sum_add_distrib, Pi.single_apply] at this
      omega
    have hSc := Finset.card_pos.2 hS
    by_cases hN : 4 ≤ d + S.card
    · refine hyp_step hx hS d hd hB hex hN (fun i => ?_) (fun i hi => ?_)
      · refine ih (d-1) S (con B i) (by omega) ?_ (hex.con i)
        intro m hm
        have := hB _ (mem_con.1 hm)
        simp [Finset.sum_add_distrib, Pi.single_apply] at this
        omega
      · exact ih d (S.erase i) B (by rw [Finset.card_erase_of_mem hi]; omega) hB hex
    · have hd2 : d = 2 := by omega
      obtain ⟨s, rfl⟩ := Finset.card_eq_one.1 (show S.card = 1 by omega)
      subst hd2
      exact hyp_base hx s hB hex
end Swarm
