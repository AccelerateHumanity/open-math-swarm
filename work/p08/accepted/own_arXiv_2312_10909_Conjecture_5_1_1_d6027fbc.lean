import Mathlib
namespace Swarm

/-- An overpartition of `n`: a partition of `n` together with the set of those distinct part sizes
whose first occurrence is overlined. -/
abbrev Overpartition (n : ℕ) : Type :=
  Σ π : n.Partition, {S : Finset ℕ // S ⊆ π.parts.toFinset}

/-- The partition function `p(n)`, the number of partitions of `n` (as a rational number). -/
noncomputable def p (n : ℕ) : ℚ := Nat.card (Nat.Partition n)

/-- The overpartition function `p̄(n)`, the number of overpartitions of `n`
(as a rational number). -/
noncomputable def pbar (n : ℕ) : ℚ := Nat.card (Overpartition n)

open PowerSeries Filter
open scoped PowerSeries.WithPiTopology Topology

/-- number of overpartitions as a sum over partitions -/
def opart (n : ℕ) : ℕ := ∑ π : n.Partition, 2 ^ π.parts.toFinset.card

lemma card_overpartition (n : ℕ) : Nat.card (Overpartition n) = opart n := by
  rw [Nat.card_sigma]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [show 2 ^ π.parts.toFinset.card = π.parts.toFinset.powerset.card by simp]
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight (by simp))

lemma card_partition_le (n : ℕ) : Fintype.card (Nat.Partition n) ≤ 2 ^ n := by
  refine (Fintype.card_le_of_surjective _ Nat.Partition.ofComposition_surj).trans ?_
  rw [composition_card]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma opart_le (n : ℕ) : opart n ≤ 2 ^ (2 * n) := by
  have h : ∀ π : n.Partition, 2 ^ π.parts.toFinset.card ≤ 2 ^ n := fun π => by
    refine Nat.pow_le_pow_right (by norm_num) ?_
    refine (Multiset.toFinset_card_le _).trans ?_
    have h1 := Multiset.card_nsmul_le_sum (s := π.parts) (a := 1) (fun x hx => π.parts_pos hx)
    simpa [π.parts_sum] using h1
  calc opart n ≤ ∑ _π : n.Partition, 2 ^ n := Finset.sum_le_sum fun π _ => h π
    _ = Fintype.card (Nat.Partition n) * 2 ^ n := by simp
    _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ (card_partition_le n)
    _ = 2 ^ (2 * n) := by rw [← pow_add]; congr 1; omega

/-- generating function of `p` -/
noncomputable def P : ℤ⟦X⟧ := PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℤ)
/-- generating function of `p̄` -/
noncomputable def O : ℤ⟦X⟧ := PowerSeries.mk fun n => (opart n : ℤ)
/-- Euler's series -/
noncomputable def E : ℤ⟦X⟧ := pentagonalSeries ℤ

lemma geom (i : ℕ) : (∑' j : ℕ, (X ^ ((i + 1) * j) : ℤ⟦X⟧)) * (1 - X ^ (i + 1)) = 1 := by
  simp_rw [pow_mul]
  exact WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)

lemma P_mul_E : P * E = 1 := by
  have h1 := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ (fun _ => True)
  have h2 := WithPiTopology.hasProd_one_sub_X_pow ℤ
  have h3 := h1.mul h2
  simp only [ite_true, geom] at h3
  have h4 := h3.unique hasProd_one
  rw [← h4]
  congr 1
  ext n
  simp [P, Nat.Partition.restricted]

lemma O_eq : O = Nat.Partition.genFun (fun _ _ => (2 : ℤ)) := by
  ext n
  simp [O, opart, Finsupp.prod, Nat.Partition.coeff_genFun]

/-- `E(q^2)` -/
noncomputable def E2 : ℤ⟦X⟧ := PowerSeries.expand 2 two_ne_zero E

lemma hasProd_E2 : HasProd (fun n : ℕ => (1 - X ^ (2 * (n + 1)) : ℤ⟦X⟧)) E2 := by
  have h := WithPiTopology.hasProd_one_sub_X_pow ℤ
  rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto] at h ⊢
  intro d
  have hs : ∀ s : Finset ℕ, ∏ n ∈ s, (1 - X ^ (2 * (n + 1)) : ℤ⟦X⟧)
      = PowerSeries.expand 2 two_ne_zero (∏ n ∈ s, (1 - X ^ (n + 1))) := by
    intro s
    rw [map_prod]
    refine Finset.prod_congr rfl fun n _ => ?_
    simp [pow_mul]
  simp_rw [hs]
  by_cases hd : 2 ∣ d
  · obtain ⟨e, rfl⟩ := hd
    simp_rw [E2, coeff_expand_mul]
    exact h e
  · simp_rw [E2, coeff_expand_of_not_dvd _ _ _ hd]
    exact tendsto_const_nhds

lemma O_mul_E : O * (E * E) = E2 := by
  have h1 := Nat.Partition.hasProd_genFun (fun _ _ => (2 : ℤ))
  rw [← O_eq] at h1
  have h2 := WithPiTopology.hasProd_one_sub_X_pow ℤ
  have h3 := h1.mul (h2.mul h2)
  refine h3.unique ?_
  convert hasProd_E2 using 2 with i
  have hs : Summable fun j : ℕ => (X ^ ((i + 1) * j) : ℤ⟦X⟧) := by
    simp_rw [pow_mul]
    exact WithPiTopology.summable_pow_of_constantCoeff_eq_zero (by simp)
  have g := geom i
  rw [hs.tsum_eq_zero_add] at g
  have hs' : Summable fun j : ℕ => (X ^ ((i + 1) * (j + 1)) : ℤ⟦X⟧) :=
    (summable_nat_add_iff (f := fun j : ℕ => (X ^ ((i + 1) * j) : ℤ⟦X⟧)) 1).2 hs
  have h2C : (C (2 : ℤ) : ℤ⟦X⟧) = 2 := by simp
  simp_rw [PowerSeries.smul_eq_C_mul, h2C]
  rw [hs'.tsum_mul_left]
  generalize (∑' j : ℕ, (X ^ ((i + 1) * (j + 1)) : ℤ⟦X⟧)) = t at g ⊢
  rw [mul_comm 2 (i+1), pow_mul]
  simp only [mul_zero, pow_zero] at g
  generalize (X ^ (i + 1) : ℤ⟦X⟧) = y at g ⊢
  linear_combination (2 * (1 - y)) * g

/-- partial sum of the pentagonal series -/
noncomputable def Q (K : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range K, (-1) ^ k *
    (Polynomial.X ^ (k * (3 * k + 1) / 2) - Polynomial.X ^ ((k + 1) * (3 * k + 2) / 2))

lemma pent1 (k : ℕ) : pentagonal (-(k : ℤ)) = k * (3 * k + 1) / 2 := by
  rw [pentagonal_neg]; norm_cast
lemma pent2 (k : ℕ) : pentagonal ((k : ℤ) + 1) = (k + 1) * (3 * k + 2) / 2 := by
  rw [pentagonal_def, show ((k : ℤ) + 1) * (3 * (k + 1) - 1) / 2 = (((k + 1) * (3 * k + 2) / 2 : ℕ) : ℤ) by
    push_cast; ring_nf]
  exact Int.toNat_natCast _

lemma coeff_E (K n : ℕ) (h : n < K * (3 * K + 1) / 2) : coeff n E = (Q K).coeff n := by
  have h1 := (WithPiTopology.hasSum_pow_pentagonal_sub_pentagonalSeries ℤ).map
    (coeff (R := ℤ) n) (WithPiTopology.continuous_coeff ℤ n)
  have h2 : ∀ k ∉ Finset.range K, ((coeff (R := ℤ) n) ∘ fun k : ℕ ↦
      (-1 : ℤ⟦X⟧) ^ k * (X ^ pentagonal (-k) - X ^ pentagonal (k + 1))) k = 0 := by
    intro k hk
    have hk : K ≤ k := by simpa using hk
    have a1 : K * (3 * K + 1) / 2 ≤ k * (3 * k + 1) / 2 := by gcongr
    have a2 : k * (3 * k + 1) / 2 ≤ (k + 1) * (3 * k + 2) / 2 := by gcongr <;> omega
    have : (-1 : ℤ⟦X⟧) ^ k = C ((-1) ^ k) := by simp
    simp only [Function.comp, this, coeff_C_mul, map_sub, coeff_X_pow, pent1, pent2]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  have h3 := h1.unique (hasSum_sum_of_ne_finset_zero h2)
  rw [E, h3, Q, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e1 : (-1 : ℤ⟦X⟧) ^ k = C ((-1) ^ k) := by simp
  have e2 : (-1 : Polynomial ℤ) ^ k = Polynomial.C ((-1) ^ k) := by simp
  simp only [Function.comp, e1, e2, coeff_C_mul, Polynomial.coeff_C_mul, map_sub, coeff_X_pow,
    Polynomial.coeff_sub, Polynomial.coeff_X_pow, pent1, pent2]

lemma coeff_E2 (K n : ℕ) (h : n < K * (3 * K + 1) / 2) :
    coeff n E2 = ((Q K).comp (Polynomial.X ^ 2)).coeff n := by
  rw [← Polynomial.expand_eq_comp_X_pow]
  by_cases hd : 2 ∣ n
  · obtain ⟨e, rfl⟩ := hd
    rw [E2, coeff_expand_mul, Polynomial.coeff_expand_mul' (by norm_num), coeff_E K e (by omega)]
  · rw [E2, coeff_expand_of_not_dvd _ _ _ hd, Polynomial.coeff_expand (by norm_num), ite_eq_right hd]

/-- the truncated generating function evaluated at an integer -/
def T (a : ℕ → ℕ) (N x : ℕ) : ℕ := ∑ i ∈ Finset.range N, a i * x ^ i

lemma trunc_eval (a : ℕ → ℕ) (N x : ℕ) :
    (trunc N (PowerSeries.mk fun n => (a n : ℤ))).eval (x : ℤ) = T a N x := by
  rw [← Polynomial.eval₂_id, eval₂_trunc_eq_sum_range, T]
  simp

lemma key (F G H : ℤ⟦X⟧) (g h : Polynomial ℤ) (N : ℕ) (e : F * G = H)
    (hg : ∀ n < N, coeff n G = g.coeff n) (hh : ∀ n < N, coeff n H = h.coeff n) (x : ℤ) :
    x ^ N ∣ (trunc N F).eval x * g.eval x - h.eval x := by
  have : Polynomial.X ^ N ∣ trunc N F * g - h := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, ← hh d hd, ← e, PowerSeries.coeff_mul, Polynomial.coeff_mul, sub_eq_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hi
    rw [coeff_trunc, ite_eq_left (by omega), hg _ (by omega)]
  simpa using Polynomial.eval_dvd (x := x) this

lemma P_dvd (N K : ℕ) (x : ℕ) (h : N ≤ K * (3 * K + 1) / 2) :
    (x : ℤ) ^ N ∣ (T (fun n => Fintype.card (Nat.Partition n)) N x : ℤ) * (Q K).eval (x : ℤ) - 1 := by
  have := key P E 1 (Q K) 1 N P_mul_E (fun n hn => coeff_E K n (by omega))
    (fun n hn => by simp [PowerSeries.coeff_one, Polynomial.coeff_one]) x
  rwa [P, trunc_eval, Polynomial.eval_one] at this

lemma O_dvd (N K : ℕ) (x : ℕ) (h : N ≤ K * (3 * K + 1) / 2) :
    (x : ℤ) ^ N ∣ (T opart N x : ℤ) * ((Q K).eval (x : ℤ) * (Q K).eval (x : ℤ))
      - (Q K).eval ((x : ℤ) ^ 2) := by
  have := key O (E * E) E2 (Q K * Q K) ((Q K).comp (Polynomial.X ^ 2)) N O_mul_E
    (fun n hn => by
      rw [PowerSeries.coeff_mul, Polynomial.coeff_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hi
      rw [coeff_E K _ (by omega), coeff_E K _ (by omega)])
    (fun n hn => coeff_E2 K n (by omega)) x
  rwa [O, trunc_eval, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_pow,
    Polynomial.eval_X] at this


/-! ### Kernel computation of the coefficients -/

/-- positive part of the pentagonal sum at `x` -/
def posN (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => posN x j + x ^ (j * (6 * j + 1)) + x ^ ((j + 1) * (6 * j + 5))
/-- negative part of the pentagonal sum at `x` -/
def negN (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => negN x j + x ^ ((2 * j + 1) * (3 * j + 1)) + x ^ ((2 * j + 1) * (3 * j + 2))

lemma Q_eval (x J : ℕ) : (Q (2 * J)).eval (x : ℤ) = posN x J - negN x J := by
  induction J with
  | zero => simp [Q, posN, negN]
  | succ j ih =>
    have e1 : 2 * j * (3 * (2 * j) + 1) / 2 = j * (6 * j + 1) := by
      rw [show 2 * j * (3 * (2 * j) + 1) = 2 * (j * (6 * j + 1)) by ring]; simp
    have e2 : (2 * j + 1) * (3 * (2 * j) + 2) / 2 = (2 * j + 1) * (3 * j + 1) := by
      rw [show (2 * j + 1) * (3 * (2 * j) + 2) = 2 * ((2 * j + 1) * (3 * j + 1)) by ring]; simp
    have e3 : (2 * j + 1) * (3 * (2 * j + 1) + 1) / 2 = (2 * j + 1) * (3 * j + 2) := by
      rw [show (2 * j + 1) * (3 * (2 * j + 1) + 1) = 2 * ((2 * j + 1) * (3 * j + 2)) by ring]; simp
    have e4 : (2 * j + 1 + 1) * (3 * (2 * j + 1) + 2) / 2 = (j + 1) * (6 * j + 5) := by
      rw [show (2 * j + 1 + 1) * (3 * (2 * j + 1) + 2) = 2 * ((j + 1) * (6 * j + 5)) by ring]; simp
    have hQ : Q (2 * (j + 1)) = Q (2 * j)
        + (Polynomial.X ^ (j * (6 * j + 1)) - Polynomial.X ^ ((2 * j + 1) * (3 * j + 1)))
        - (Polynomial.X ^ ((2 * j + 1) * (3 * j + 2)) - Polynomial.X ^ ((j + 1) * (6 * j + 5))) := by
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Q, Finset.sum_range_succ, Finset.sum_range_succ,
        ← Q, e1, e2, e3, e4]
      simp [pow_succ, pow_mul]; ring
    rw [hQ]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ih,
      posN, negN]
    push_cast; ring

lemma T_lt (a : ℕ → ℕ) (N x : ℕ) (h : ∀ i < N, a i < x) : T a N x < x ^ N := by
  induction N with
  | zero => simp [T]
  | succ N ih =>
    have h1 := ih fun i hi => h i (by omega)
    have h2 := h N (by omega)
    rw [T, Finset.sum_range_succ, ← T, pow_succ]
    nlinarith [Nat.mul_le_mul_right (x ^ N) (Nat.succ_le_of_lt h2)]

lemma T_digit (a : ℕ → ℕ) (N x n : ℕ) (h : ∀ i < N, a i < x) (hn : n < N) :
    T a N x / x ^ n % x = a n := by
  induction N with
  | zero => omega
  | succ N ih =>
    have hx : 0 < x := lt_of_le_of_lt (Nat.zero_le _) (h 0 (by omega))
    have h0 : ∀ i < N, a i < x := fun i hi => h i (by omega)
    rw [T, Finset.sum_range_succ, ← T]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h1 | rfl
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt h1
      rw [show a (n + c + 1) * x ^ (n + c + 1) = x ^ n * (x * (a (n + c + 1) * x ^ c)) by ring,
        Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
      exact ih h0 h1
    · rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (T_lt a n x h0), zero_add,
        Nat.mod_eq_of_lt (h n (by omega))]

lemma digit_congr (A D N x n : ℕ) (hn : n < N) (h : A ≡ D [MOD x ^ N]) :
    A / x ^ n % x = D / x ^ n % x := by
  have h1 : A ≡ D [MOD x ^ n * x] := h.of_dvd (by rw [← pow_succ]; exact pow_dvd_pow _ hn)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, h1]

lemma cancel (A D B N : ℕ) (q r : ℤ) (hq : q % 2 = 1)
    (h1 : (((2 ^ B : ℕ) : ℤ)) ^ N ∣ (A : ℤ) * q - r) (h2 : (((2 ^ B : ℕ) : ℤ)) ^ N ∣ (D : ℤ) * q - r) :
    A ≡ D [MOD (2 ^ B) ^ N] := by
  have h3 : (((2 ^ B : ℕ) : ℤ)) ^ N ∣ ((D : ℤ) - A) * q := by
    have := dvd_sub h2 h1
    convert this using 1; ring
  have hc : IsCoprime ((((2 ^ B : ℕ) : ℤ)) ^ N) q := by
    refine IsCoprime.pow_left ?_
    push_cast
    refine IsCoprime.pow_left ?_
    exact ⟨-(q / 2), 1, by have := Int.emod_add_mul_ediv q 2; linarith⟩
  have h4 := hc.dvd_of_dvd_mul_right h3
  refine (Nat.modEq_iff_dvd).2 ?_
  exact_mod_cast h4

/-- apply a function to an evaluated numeral -/
def force {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

lemma force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by cases n <;> rfl

/-- Newton iteration for the inverse of `f` modulo `M` -/
def inv (M f : ℕ) : ℕ → ℕ
  | 0 => 1
  | s + 1 => force (inv M f s) fun d => d * (M + 2 - d * f % M) % M

/-- compare consecutive base-`x` digits of `D`, from position `n`, with a list -/
def digits (D x : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | n, v :: vs => (D / x ^ n % x == v) && digits D x (n + 1) vs

lemma digits_spec (D x : ℕ) (vs : List ℕ) (n : ℕ) (h : digits D x n vs = true) (i : ℕ)
    (hi : i < vs.length) : D / x ^ (n + i) % x = vs.getD i 0 := by
  induction vs generalizing n i with
  | nil => simp at hi
  | cons v vs ih =>
    simp only [digits, Bool.and_eq_true, beq_iff_eq] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := ih (n + 1) h.2 i (by simpa using hi)
      rw [show n + (i + 1) = n + 1 + i by ring, this]; simp

/-- certificate for values of `p` -/
def certP (B N J s n : ℕ) (vs : List ℕ) : Bool :=
  force (2 ^ B) fun x => force (x ^ N) fun M => force (posN x J) fun a => force (negN x J) fun b =>
  force ((a + (M - b % M)) % M) fun f => force (inv M f s) fun D =>
    (D * a % M == (D * b + 1) % M) && ((a + b) % 2 == 1) && digits D x n vs

/-- certificate for values of `p̄` -/
def certO (B N J s n : ℕ) (vs : List ℕ) : Bool :=
  force (2 ^ B) fun x => force (x ^ N) fun M => force (posN x J) fun a => force (negN x J) fun b =>
  force ((a + (M - b % M)) % M) fun f => force (inv M f s) fun g =>
  force (posN (x ^ 2) J) fun a2 => force (negN (x ^ 2) J) fun b2 =>
  force ((a2 + (M - b2 % M)) % M) fun h => force (h * (g * g % M) % M) fun D =>
    ((D * (a * a + b * b) + b2) % M == (D * (2 * (a * b)) + a2) % M) && ((a + b) % 2 == 1)
      && digits D x n vs

lemma certP_spec (B N J s n : ℕ) (vs : List ℕ) (h : certP B N J s n vs = true)
    (hB : N ≤ B) (hJ : N ≤ J * (6 * J + 1)) (hn : n + vs.length ≤ N) (i : ℕ) (hi : i < vs.length) :
    p (n + i) = ((vs.getD i 0 : ℕ) : ℚ) := by
  simp only [certP, force_eq, Bool.and_eq_true, beq_iff_eq] at h
  generalize inv _ _ s = D at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hJ' : N ≤ 2 * J * (3 * (2 * J) + 1) / 2 := by
    rw [show 2 * J * (3 * (2 * J) + 1) = 2 * (J * (6 * J + 1)) by ring]; simpa using hJ
  have hd := P_dvd N (2 * J) (2 ^ B) hJ'
  rw [Q_eval] at hd
  have hd2 : (((2 ^ B : ℕ) : ℤ)) ^ N ∣ (D : ℤ) * ((posN (2 ^ B) J : ℤ) - negN (2 ^ B) J) - 1 := by
    have := (Nat.modEq_iff_dvd).1 (Nat.ModEq.symm h1)
    push_cast at this ⊢
    convert this using 1; ring
  have hc := cancel _ D B N _ _ (by omega) hd hd2
  have hlt : ∀ i < N, Fintype.card (Nat.Partition i) < 2 ^ B := fun i hi =>
    (card_partition_le i).trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have := digit_congr _ D N (2 ^ B) (n + i) (by omega) hc
  rw [T_digit _ N _ _ hlt (by omega), digits_spec D _ vs n h3 i hi] at this
  rw [p, Nat.card_eq_fintype_card, this]

lemma certO_spec (B N J s n : ℕ) (vs : List ℕ) (h : certO B N J s n vs = true)
    (hB : 2 * N ≤ B) (hJ : N ≤ J * (6 * J + 1)) (hn : n + vs.length ≤ N) (i : ℕ)
    (hi : i < vs.length) : pbar (n + i) = ((vs.getD i 0 : ℕ) : ℚ) := by
  simp only [certO, force_eq, Bool.and_eq_true, beq_iff_eq] at h
  generalize _ * (inv _ _ s * inv _ _ s % _) % _ = D at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hJ' : N ≤ 2 * J * (3 * (2 * J) + 1) / 2 := by
    rw [show 2 * J * (3 * (2 * J) + 1) = 2 * (J * (6 * J + 1)) by ring]; simpa using hJ
  have hd := O_dvd N (2 * J) (2 ^ B) hJ'
  have hsq := Q_eval ((2 ^ B) ^ 2) J
  rw [Nat.cast_pow (2 ^ B) 2] at hsq
  rw [hsq, Q_eval] at hd
  have hd2 : (((2 ^ B : ℕ) : ℤ)) ^ N ∣ (D : ℤ) * (((posN (2 ^ B) J : ℤ) - negN (2 ^ B) J)
      * ((posN (2 ^ B) J : ℤ) - negN (2 ^ B) J))
      - ((posN ((2 ^ B) ^ 2) J : ℤ) - negN ((2 ^ B) ^ 2) J) := by
    have := (Nat.modEq_iff_dvd).1 (Nat.ModEq.symm h1)
    push_cast at this ⊢
    convert this using 1; ring
  have hodd : ((posN (2 ^ B) J : ℤ) - negN (2 ^ B) J) % 2 = 1 := by omega
  have hc := cancel _ D B N _ _ (by rw [Int.mul_emod, hodd]; rfl) hd hd2
  have hlt : ∀ i < N, opart i < 2 ^ B := fun i hi =>
    (opart_le i).trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have := digit_congr _ D N (2 ^ B) (n + i) (by omega) hc
  rw [T_digit _ N _ _ hlt (by omega), digits_spec D _ vs n h3 i hi] at this
  rw [pbar, card_overpartition, this]


/-! ### The conjecture -/

/-- The Laguerre expression of order `m`:
`L_m(a)(n) = (1/2) ∑_{j=0}^{2m} (-1)^{j+m} C(2m,j) a(n+j) a(n+2m-j)`. -/
def laguerre (m : ℕ) (a : ℕ → ℚ) (n : ℕ) : ℚ :=
  (1 / 2) * ∑ j ∈ Finset.range (2 * m + 1),
    (-1) ^ (j + m) * ((2 * m).choose j : ℚ) * a (n + j) * a (n + 2 * m - j)

/-- Table 1 of arXiv:2312.10909, rows `k = 1..5`, columns `m = 1..11`. -/
def table1 : List (List ℕ) :=
  [[70, 301, 738, 1413, 2346, 3557, 5062, 6873, 9006, 11467, 14270],
   [138, 451, 986, 1767, 2816, 4151, 5786, 7733, 10006, 12613, 15566],
   [234, 637, 1272, 1767, 3334, 4795, 6562, 8649, 11064, 13819, 16922],
   [362, 859, 1602, 2609, 2346, 5491, 7394, 9619, 12180, 15083, 18340],
   [522, 1121, 1974, 3101, 4518, 6241, 8280, 10649, 13356, 16411, 19822]]

/-- Table 2 of arXiv:2312.10909, rows `k = 1..5`, columns `m = 1..11`. -/
def table2 : List (List ℕ) :=
  [[7, 50, 142, 294, 509, 799, 1167, 1616, 2146, 2778, 3497],
   [21, 89, 208, 390, 641, 967, 1371, 1859, 2440, 3111, 3785],
   [45, 131, 277, 489, 773, 1126, 1575, 2105, 2722, 3435, 4241],
   [69, 179, 352, 588, 908, 1300, 1779, 2345, 3001, 3753, 4601],
   [98, 232, 429, 698, 1045, 1473, 1985, 2587, 3282, 4073, 4963]]

/-- The threshold `L_p(k,m)`, for `1 ≤ k ≤ 5` and `1 ≤ m ≤ 11`. -/
def Lp (k m : ℕ) : ℕ := (table1.getD (k - 1) []).getD (m - 1) 0

/-- The threshold `L_p̄(k,m)`, for `1 ≤ k ≤ 5` and `1 ≤ m ≤ 11`. -/
def Lpbar (k m : ℕ) : ℕ := (table2.getD (k - 1) []).getD (m - 1) 0

/-- Yang, arXiv:2312.10909, Conjecture 5.1 (1), with the thresholds printed in Tables 1 and 2:
for `1 ≤ m ≤ 11` and `1 ≤ k ≤ 5`, `Δ^k p(n)` (resp. `Δ^k p̄(n)`) satisfies the Laguerre inequality
of order `m` when `n ≥ L_p(k,m)` (resp. `n ≥ L_p̄(k,m)`). Here `Δ f(n) = f(n+1) - f(n)`, which is
Mathlib's `fwdDiff 1`. -/
def Statement : Prop :=
  ∀ m k : ℕ, 1 ≤ m → m ≤ 11 → 1 ≤ k → k ≤ 5 →
    (∀ n : ℕ, Lp k m ≤ n → 0 ≤ laguerre m ((fwdDiff 1)^[k] p) n) ∧
    (∀ n : ℕ, Lpbar k m ≤ n → 0 ≤ laguerre m ((fwdDiff 1)^[k] pbar) n)

/-- The backward difference `a(n) - a(n-1)`, the convention of arXiv:2609.14295. -/
def bwdDiff (a : ℕ → ℚ) (n : ℕ) : ℚ := a n - a (n - 1)

/-- Conjecture H of arXiv:2609.14295: the same claim, with the same tables, for iterated backward
differences. (All the thresholds are larger than `k`, so the value of `a (n - 1)` at `n = 0`
plays no role.) -/
def StatementBackward : Prop :=
  ∀ m k : ℕ, 1 ≤ m → m ≤ 11 → 1 ≤ k → k ≤ 5 →
    (∀ n : ℕ, Lp k m ≤ n → 0 ≤ laguerre m (bwdDiff^[k] p) n) ∧
    (∀ n : ℕ, Lpbar k m ≤ n → 0 ≤ laguerre m (bwdDiff^[k] pbar) n)

/-! ### Evaluation from a list of values -/

/-- integer iterated difference -/
def dZ (a : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, i => a i
  | k + 1, i => dZ a k (i + 1) - dZ a k i

/-- integer Laguerre sum -/
def LZ (m : ℕ) (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | j + 1 => LZ m a j + (-1) ^ (j + m) * ((2 * m).choose j : ℤ) * a j * a (2 * m - j)

lemma LZ_eq (m : ℕ) (a : ℕ → ℤ) (N : ℕ) : LZ m a N = ∑ j ∈ Finset.range N,
    (-1) ^ (j + m) * ((2 * m).choose j : ℤ) * a j * a (2 * m - j) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Finset.sum_range_succ, LZ, ih]

lemma iter_eq (f : ℕ → ℚ) (a : ℕ → ℤ) (n k L : ℕ) (h : ∀ i ≤ L + k, f (n + i) = a i) :
    ∀ i ≤ L, (fwdDiff 1)^[k] f (n + i) = dZ a k i := by
  induction k generalizing L with
  | zero => intro i hi; exact h i (by omega)
  | succ k ih =>
    have h1 := ih (L + 1) (fun i hi => h i (by omega))
    intro i hi
    rw [Function.iterate_succ_apply', fwdDiff, add_assoc, h1 (i + 1) (by omega), h1 i (by omega),
      dZ]
    push_cast; rfl

lemma neg_of_vals (f : ℕ → ℚ) (k m n : ℕ) (vs : List ℕ)
    (h : ∀ i ≤ 2 * m + k, f (n + i) = ((vs.getD i 0 : ℕ) : ℚ))
    (hn : LZ m (dZ (fun i => ((vs.getD i 0 : ℕ) : ℤ)) k) (2 * m + 1) < 0) :
    laguerre m ((fwdDiff 1)^[k] f) n < 0 := by
  have h1 := iter_eq f (fun i => ((vs.getD i 0 : ℕ) : ℤ)) n k (2 * m)
    (fun i hi => by rw [h i hi]; simp)
  have h2 : laguerre m ((fwdDiff 1)^[k] f) n
      = (1 / 2) * ((LZ m (dZ (fun i => ((vs.getD i 0 : ℕ) : ℤ)) k) (2 * m + 1) : ℤ) : ℚ) := by
    rw [laguerre, LZ_eq]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj : j ≤ 2 * m := by simpa [Nat.lt_succ_iff] using hj
    rw [h1 j hj, Nat.add_sub_assoc hj, h1 (2 * m - j) (by omega)]
  rw [h2]
  have : ((LZ m (dZ (fun i => ((vs.getD i 0 : ℕ) : ℤ)) k) (2 * m + 1) : ℤ) : ℚ) < 0 := by
    exact_mod_cast hn
  linarith

/-! ### The six failing entries of the tables -/

/-- values of `p` from `2162` to `2173` -/
def vals_p_3_4 : List ℕ :=
  [415702600329676409598230534926593885982499170401,
   427130679749354783768755297437892949499654467597,
   438870223937296523272831771890659665602286473475,
   450929648625159134260052749493609306300370136632,
   463317594981220971649101966934064855005088490212,
   476042935597381937471938911243959272191670950572,
   489114780633797957215706040263930987465371910798,
   502542484125264022730810437527574105649622691760,
   516335650453567079927347553251246871212620557984,
   530504140990139261462232960508189648909724886170,
   545058080913453988432836606455557467047353067377,
   560007866205722361999363584087410496745060913524]

lemma cert_p_3_4 : certP 2174 2174 19 12 2162 vals_p_3_4 = true := by decide +kernel

/-- `L_4(Δ^3 p)(2162) < 0` -/
theorem fail_p_3_4 : laguerre 4 ((fwdDiff 1)^[3] p) 2162 < 0 :=
  neg_of_vals p 3 4 2162 vals_p_3_4
    (fun i hi => certP_spec _ _ _ _ _ _ cert_p_3_4 (by norm_num) (by norm_num) (by decide) i
      (lt_of_le_of_lt hi (by decide)))
    (by decide +kernel)

/-- values of `p` from `3898` to `3912` -/
def vals_p_4_5 : List ℕ :=
  [131046658709205057285163575730484374073231447502491073057289667890,
   133732163702288772364807758317327891745176535733638779965711759925,
   136472351510363591782653499754288099391061996305932097073128381323,
   139268328506283164382119863815624453261765472151428491024912029747,
   142121223305159261815827576529439510202034513612446340157422217697,
   145032187208669677435526282161515479091790767461123267393860410195,
   148002394658185101288517925506163326821040043094460963080045287815,
   151033043696888904449514188423115321993568937556174105179046081765,
   154125356441067174537021469401793843214117255610208709498974308126,
   157280579560749819259003042823402515669524159423046538200400898801,
   160499984769887097488040399574466997980394255808445903995745631645,
   163784869326249548990512888088768017155935438956471538858583220835,
   167136556541242975861609834295825738204109161715773850438984504032,
   170556396299833882308100868454339515453407627170192118715576127104,
   174045765590784606059671961974793445539085424838445521954511882589]

lemma cert_p_4_5 : certP 3913 3913 26 12 3898 vals_p_4_5 = true := by decide +kernel

/-- `L_5(Δ^4 p)(3898) < 0` -/
theorem fail_p_4_5 : laguerre 5 ((fwdDiff 1)^[4] p) 3898 < 0 :=
  neg_of_vals p 4 5 3898 vals_p_4_5
    (fun i hi => certP_spec _ _ _ _ _ _ cert_p_4_5 (by norm_num) (by norm_num) (by decide) i
      (lt_of_le_of_lt hi (by decide)))
    (by decide +kernel)

/-- values of `pbar` from `2151` to `2170` -/
def vals_pbar_1_9 : List ℕ :=
  [109526281167961025499354666105856107562921692419898546707328,
   113246425246927430833148669810633183840942441247511962613000,
   117092030819846363665712899354161920373368686314991363721408,
   121067299073073843951363573486238672967911314169707351973280,
   125176570876719668601771950014427768281753145377150270421280,
   129424331396061381196730174890432565797942007913607282512232,
   133815214854118814727162315456355042725103398489879923694624,
   138354009450309163568539559849560502404478327894627012683600,
   143045662440261543565801023008089202059214768860721890938880,
   147895285382034104147251037250380096085107087433625203035392,
   152908159554146126352779807404718969458044835198414170143280,
   158089741551012343282985268841124182917342902177481622178784,
   163445669061547127777573492129213250415764177792094732016832,
   168981766836892384612999198645832861047963827090532502206984,
   174704052853415145313730146667226649592446491611156927455696,
   180618744677319182762862266704634088631596210967549525869960,
   186732266037419636143905691966732993993137857146098106924992,
   193051253612840866506392314174151093711474854431141379151200,
   199582564042615757969950925949088609603668473154394416509904,
   206333281164389654397860510740294470159822101193489565456448]

lemma cert_pbar_1_9 : certO 4342 2171 19 12 2151 vals_pbar_1_9 = true := by decide +kernel

/-- `L_9(Δ^1 pbar)(2151) < 0` -/
theorem fail_pbar_1_9 : laguerre 9 ((fwdDiff 1)^[1] pbar) 2151 < 0 :=
  neg_of_vals pbar 1 9 2151 vals_pbar_1_9
    (fun i hi => certO_spec _ _ _ _ _ _ cert_pbar_1_9 (by norm_num) (by norm_num) (by decide) i
      (lt_of_le_of_lt hi (by decide)))
    (by decide +kernel)

/-- values of `pbar` from `1860` to `1878` -/
def vals_pbar_2_8 : List ℕ :=
  [4641063386975622086609431673930394192420679918280532928,
   4810615795096097776961982900753768073773174096980270024,
   4986315127942810490698420755546740913462422351112437448,
   5168382532588178234368373403998165995294582392920715072,
   5357047051537274176987851123578903865417793750404511328,
   5552545902461249356033857659413524733425474258876554240,
   5755124767766084398726006528021114965491842431850607104,
   5965038094339842481744264178567812341751372486210749240,
   6182549403833478499027836766350638079149513438137159256,
   6407931613842550478768906886937117192095490868004023008,
   6641467370369892611751163549579152859889824686798691136,
   6883449391962459219630101422658361130116483956918841472,
   7134180825929150486529112841068717814121186502622423240,
   7393975617060499186782681077762710062337581791644011408,
   7663158889285648872476776923416761712155126894544477600,
   7942067340717104481092260906565234908292781993446400680,
   8231049652549303086363956072735241186160387982267742400,
   8530466912293153119224801932928488825177019210102062744,
   8840693051845342998960658428491963686421773141117604064]

lemma cert_pbar_2_8 : certO 3758 1879 18 11 1860 vals_pbar_2_8 = true := by decide +kernel

/-- `L_8(Δ^2 pbar)(1860) < 0` -/
theorem fail_pbar_2_8 : laguerre 8 ((fwdDiff 1)^[2] pbar) 1860 < 0 :=
  neg_of_vals pbar 2 8 1860 vals_pbar_2_8
    (fun i hi => certO_spec _ _ _ _ _ _ cert_pbar_2_8 (by norm_num) (by norm_num) (by decide) i
      (lt_of_le_of_lt hi (by decide)))
    (by decide +kernel)

/-- values of `pbar` from `3873` to `3897` -/
def vals_pbar_2_11 : List ℕ :=
  [260890278284581269139813119684141097603747443358010083682718780351880109358984592,
   267489735388901842961722581170751300221174981664836922343842976230032861645508176,
   274255256654312244327852530022980198964777497863357847888975448802537841519681600,
   281190998904804085775824909137913419305196540716234710806552247489504171271986272,
   288301222470494560510562044296671489221409825223007191411185221398977101368520680,
   295590293751460460362453375246599121793458957463526138840769708804221073215514272,
   303062687844745556320810618851718797799894122579399832432600833885494548366086528,
   310722991236089798730620425760565342943904616488334485649576516079359577008566640,
   318575904557966550273983722648588171805295129195379454336360402214813902698489376,
   326626245415552736682340937817140843833297098453441819834750669541519848781305696,
   334878951282296409838489264986344442153206209337304041536056585996446272733967552,
   343339082466786788155752569201731762492714360848503446530142632879822634893642072,
   352011825152673393035764618865299203915907227440800621759508229919235156040598848,
   360902494513423461532482717418994395944116131638032179805373913942801327230962064,
   370016537903750408383857581233312623402886393662850904506096642645080821141914176,
   379359538129590760192515982610365019872940042535283212350861383062705799811481112,
   388937216798552716218118887774832146464734848949902254382964191282098245037374896,
   398755437752806330073018270095116412957036659468066402117868287464061483554275408,
   408820210586433281301333225114778607807812098578983952297404356867737930712030912,
   419137694249303342722012302087526352015309863444899241579772382867241790792866800,
   429714200739594976537064274947743283174996151530103758743178999020613148619037280,
   440556198887129038226594230543257212411649414144529588550093221313034370979262528,
   451670318229737361539709275103002923403085153414573290228471399917152151683651200,
   463063352984942070515747706004035157292359086700881240054879480420144381520891920,
   474742266119276846225264147506274574843221072495193561483461340372129934685424720]

lemma cert_pbar_2_11 : certO 7796 3898 26 12 3873 vals_pbar_2_11 = true := by decide +kernel

/-- `L_11(Δ^2 pbar)(3873) < 0` -/
theorem fail_pbar_2_11 : laguerre 11 ((fwdDiff 1)^[2] pbar) 3873 < 0 :=
  neg_of_vals pbar 2 11 3873 vals_pbar_2_11
    (fun i hi => certO_spec _ _ _ _ _ _ cert_pbar_2_11 (by norm_num) (by norm_num) (by decide) i
      (lt_of_le_of_lt hi (by decide)))
    (by decide +kernel)

/-- values of `pbar` from `1129` to `1144` -/
def vals_pbar_3_6 : List ℕ :=
  [765490579644775232536773669122675244211072,
   801411468991371791120731342129205608392176,
   839001262262988488996439975117918996035520,
   878336730366996194973437523935880902090616,
   919498140823374926618786148379710559064912,
   962569415449090581745988923278051059020944,
   1007638295083324549918940133143785854765120,
   1054796511664844540413063529562270777331392,
   1104139967986432183387911481663161218149040,
   1155768925465500878364089263499590960015152,
   1209788200284871332197601021395580462621696,
   1266307368273148678912263514624604791503808,
   1325440978910291560212511426092246386467488,
   1387308778860808792643298352672817379560872,
   1452035945454593198949849072321963109772800,
   1519753330553736051604923215616436370925360]

lemma cert_pbar_3_6 : certO 2290 1145 14 11 1129 vals_pbar_3_6 = true := by decide +kernel

/-- `L_6(Δ^3 pbar)(1129) < 0` -/
theorem fail_pbar_3_6 : laguerre 6 ((fwdDiff 1)^[3] pbar) 1129 < 0 :=
  neg_of_vals pbar 3 6 1129 vals_pbar_3_6
    (fun i hi => certO_spec _ _ _ _ _ _ cert_pbar_3_6 (by norm_num) (by norm_num) (by decide) i
      (lt_of_le_of_lt hi (by decide)))
    (by decide +kernel)

lemma bwd_iter (f : ℕ → ℚ) (k : ℕ) : ∀ j, bwdDiff^[k] f (j + k) = (fwdDiff 1)^[k] f j := by
  induction k with
  | zero => intro j; rfl
  | succ k ih =>
    intro j
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fwdDiff, bwdDiff, ← ih, ← ih,
      show j + (k + 1) - 1 = j + k by omega, show j + (k + 1) = j + 1 + k by omega]

lemma laguerre_bwd (f : ℕ → ℚ) (m k n : ℕ) :
    laguerre m (bwdDiff^[k] f) (n + k) = laguerre m ((fwdDiff 1)^[k] f) n := by
  unfold laguerre
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j ≤ 2 * m := by simpa [Nat.lt_succ_iff] using hj
  rw [← bwd_iter, ← bwd_iter, show n + k + j = n + j + k by omega,
    show n + k + 2 * m - j = n + 2 * m - j + k by omega]

/-- The half of the conjecture about `p` fails, and so does the half about `p̄`: six entries of the
two tables are too small. -/
theorem table_entries_fail :
    (∃ n ≥ Lp 3 4, laguerre 4 ((fwdDiff 1)^[3] p) n < 0) ∧
    (∃ n ≥ Lp 4 5, laguerre 5 ((fwdDiff 1)^[4] p) n < 0) ∧
    (∃ n ≥ Lpbar 1 9, laguerre 9 ((fwdDiff 1)^[1] pbar) n < 0) ∧
    (∃ n ≥ Lpbar 2 8, laguerre 8 ((fwdDiff 1)^[2] pbar) n < 0) ∧
    (∃ n ≥ Lpbar 2 11, laguerre 11 ((fwdDiff 1)^[2] pbar) n < 0) ∧
    (∃ n ≥ Lpbar 3 6, laguerre 6 ((fwdDiff 1)^[3] pbar) n < 0) :=
  ⟨⟨2162, by decide, fail_p_3_4⟩, ⟨3898, by decide, fail_p_4_5⟩, ⟨2151, by decide, fail_pbar_1_9⟩,
    ⟨1860, by decide, fail_pbar_2_8⟩, ⟨3873, by decide, fail_pbar_2_11⟩,
    ⟨1129, by decide, fail_pbar_3_6⟩⟩

/-- Conjecture H of arXiv:2609.14295 (backward differences) is false as well. -/
theorem not_statementBackward : ¬ StatementBackward := by
  intro h
  have h1 := (h 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (2151 + 1) (by decide)
  rw [laguerre_bwd] at h1
  exact absurd h1 (not_le.2 fail_pbar_1_9)

/-- The conjecture is false with the printed thresholds: `L_9(Δ p̄)(2151) < 0`, although
`L_p̄(1,9) = 2146`. -/
theorem solution : ¬ Statement := by
  intro h
  exact absurd ((h 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 2151 (by decide))
    (not_le.2 fail_pbar_1_9)

end Swarm
