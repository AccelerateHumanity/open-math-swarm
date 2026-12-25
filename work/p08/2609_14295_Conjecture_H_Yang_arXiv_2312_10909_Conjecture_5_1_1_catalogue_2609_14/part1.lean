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

