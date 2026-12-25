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
  have hc : (∑' j : ℕ, (2 : ℤ) • (X ^ ((i + 1) * (j + 1)) : ℤ⟦X⟧))
      = 2 * ∑' j : ℕ, (X ^ ((i + 1) * (j + 1)) : ℤ⟦X⟧) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [two_smul, two_mul]
  beta_reduce
  rw [hc]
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

lemma digit_congr (A D N x n : ℕ) (hx : 0 < x) (hn : n < N) (h : A ≡ D [MOD x ^ N]) :
    A / x ^ n % x = D / x ^ n % x := by
  have h1 : A ≡ D [MOD x ^ n * x] := h.of_dvd (by rw [← pow_succ]; exact pow_dvd_pow _ hn)
  rw [Nat.div_mod_eq_mod_mul_div, Nat.div_mod_eq_mod_mul_div, h1]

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
  have := digit_congr _ D N (2 ^ B) (n + i) (by positivity) (by omega) hc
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
  have := digit_congr _ D N (2 ^ B) (n + i) (by positivity) (by omega) hc
  rw [T_digit _ N _ _ hlt (by omega), digits_spec D _ vs n h3 i hi] at this
  rw [pbar, card_overpartition, this]


example : certP 1200 1200 15 11 100 [190569292] = true := by decide +kernel
example : certO 8 4 2 3 0 [1,2,4,8] = true := by decide +kernel
end Swarm
