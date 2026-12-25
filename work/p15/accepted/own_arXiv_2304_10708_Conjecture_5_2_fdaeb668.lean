import Mathlib

namespace Swarm

open Finset

/-- `part l i` is the part `λ_{i+1}` of the partition `λ = (λ_1 ≥ λ_2 ≥ ...)`
(indices start at `0` in Lean), with value `0` beyond the number of parts. -/
def part {n : ℕ} (l : n.Partition) (i : ℕ) : ℕ :=
  (l.parts.sort (· ≥ ·)).getD i 0

/-- Sugimoto's `Ψ(λ) = C(l(λ), 2) + ∑_i (i - 1) λ_i + ∑_j λ'_j λ'_{j+1}`, where `l(λ)` is the number
of parts and `λ'` is the conjugate partition. With indices starting at `0`, the factor
`i - 1` becomes `i`. The last sum runs over `j < n`; all its other terms vanish. -/
def Psi {n : ℕ} (l : n.Partition) : ℕ :=
  (Multiset.card l.parts).choose 2 + ∑ i ∈ range (Multiset.card l.parts), i * part l i
    + ∑ j ∈ range n, part l.conjugate j * part l.conjugate (j + 1)

/-- Conjecture 5.2 of M. Sugimoto, "Harada's conjecture II for the finite general linear groups
and unitary groups" (arXiv:2304.10708): for `n ≥ 7` the integer
`p(n) * C(n, 2) - ∑_{λ ⊢ n} Ψ(λ)` is positive, where `p(n)` is the number of partitions of `n`. -/
def Statement : Prop :=
  ∀ n : ℕ, 7 ≤ n →
    0 < (Fintype.card n.Partition : ℤ) * (n.choose 2 : ℤ) - ∑ l : n.Partition, (Psi l : ℤ)

/-! ### Counting partitions -/

/-- the number of partitions -/
def P (n : ℕ) : ℕ := Fintype.card n.Partition

lemma card_count (n j k : ℕ) (hj : 0 < j) :
    (univ.filter fun l : n.Partition => k ≤ l.parts.count j).card
      = if j * k ≤ n then P (n - j * k) else 0 := by
  split_ifs with h
  · unfold P
    rw [← Finset.card_univ]
    refine Finset.card_bij'
      (fun l hl => (⟨l.parts - Multiset.replicate k j, ?_, ?_⟩ : (n - j * k).Partition))
      (fun m _ => (⟨m.parts + Multiset.replicate k j, ?_, ?_⟩ : n.Partition)) ?_ ?_ ?_ ?_
    · intro i hi
      exact l.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi)
    · have h1 : Multiset.replicate k j ≤ l.parts :=
        Multiset.le_count_iff_replicate_le.1 (by simpa using hl)
      have h2 := congrArg Multiset.sum (Multiset.sub_add_cancel h1)
      rw [Multiset.sum_add, l.parts_sum, Multiset.sum_replicate, smul_eq_mul] at h2
      rw [mul_comm j k]; omega
    · intro i hi
      rcases Multiset.mem_add.1 hi with h | h
      · exact m.parts_pos h
      · rw [Multiset.eq_of_mem_replicate h]; exact hj
    · rw [Multiset.sum_add, m.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_comm k j]; omega
    · intro l hl; exact Finset.mem_univ _
    · intro m hm; simp
    · intro l hl
      have h1 : Multiset.replicate k j ≤ l.parts :=
        Multiset.le_count_iff_replicate_le.1 (by simpa using hl)
      ext1
      exact Multiset.sub_add_cancel h1
    · intro m hm
      ext1
      simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro l _ hk
    apply h
    have h1 : Multiset.replicate k j ≤ l.parts := Multiset.le_count_iff_replicate_le.1 hk
    obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.1 h1
    have h2 := congrArg Multiset.sum hu
    rw [Multiset.sum_add, l.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_comm k j] at h2
    omega

lemma count_le {n : ℕ} (l : n.Partition) {j : ℕ} (hj : 0 < j) : l.parts.count j ≤ n := by
  have h1 : Multiset.replicate (l.parts.count j) j ≤ l.parts :=
    Multiset.le_count_iff_replicate_le.1 le_rfl
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.1 h1
  have h2 := congrArg Multiset.sum hu
  rw [Multiset.sum_add, l.parts_sum, Multiset.sum_replicate, smul_eq_mul] at h2
  have h3 := Nat.le_mul_of_pos_right (l.parts.count j) hj
  omega

/-- `p(n+2) ≤ p(n+1) + p(n)` -/
lemma P_fib (n : ℕ) : P (n + 2) ≤ P (n + 1) + P n := by
  classical
  have h0 := card_count (n + 2) 1 1 one_pos
  rw [ite_eq_left (by omega), show n + 2 - 1 * 1 = n + 1 by omega] at h0
  have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (n + 2).Partition))
    (fun l => 1 ≤ l.parts.count 1)
  rw [h0] at h1
  have h2 : (univ.filter fun l : (n + 2).Partition => ¬ 1 ≤ l.parts.count 1).card ≤ P n := by
    unfold P
    rw [← Finset.card_univ]
    have key : ∀ l : (n + 2).Partition, l ∈ (univ.filter fun l : (n + 2).Partition =>
        ¬ 1 ≤ l.parts.count 1) → ∃ m : n.Partition, ∃ s ∈ l.parts, 2 ≤ s ∧
          m.parts = l.parts.erase s + Multiset.replicate (s - 2) 1 := by
      intro l hl
      have hl' : 1 ∉ l.parts := by
        intro h
        exact (Finset.mem_filter.1 hl).2 (Multiset.one_le_count_iff_mem.2 h)
      have hne : l.parts ≠ 0 := by
        intro h
        have := l.parts_sum
        rw [h] at this
        simp at this
      obtain ⟨s, hs⟩ := Multiset.exists_mem_of_ne_zero hne
      have hs2 : 2 ≤ s := by
        have := l.parts_pos hs
        rcases Nat.lt_or_ge s 2 with h | h
        · have : s = 1 := by omega
          subst this; exact absurd hs hl'
        · exact h
      refine ⟨⟨l.parts.erase s + Multiset.replicate (s - 2) 1, ?_, ?_⟩, s, hs, hs2, rfl⟩
      · intro i hi
        rcases Multiset.mem_add.1 hi with h | h
        · exact l.parts_pos (Multiset.mem_of_mem_erase h)
        · rw [Multiset.eq_of_mem_replicate h]; exact one_pos
      · have h3 := congrArg Multiset.sum (Multiset.cons_erase hs)
        rw [Multiset.sum_cons, l.parts_sum] at h3
        rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
        omega
    choose f s hs hs2 hf using key
    refine Finset.card_le_card_of_injOn
      (fun l => if h : l ∈ (univ.filter fun l : (n + 2).Partition =>
        ¬ 1 ≤ l.parts.count 1) then f l h else ⟨Multiset.replicate n 1, by
          intro i hi; rw [Multiset.eq_of_mem_replicate hi]; exact one_pos, by simp⟩)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    intro a ha b hb hab
    have ha' := Finset.mem_coe.1 ha
    have hb' := Finset.mem_coe.1 hb
    simp only [dite_eq_left ha', dite_eq_left hb'] at hab
    have e := congrArg Nat.Partition.parts hab
    rw [hf, hf] at e
    have ca : (a.parts.erase (s a ha')).count 1 = 0 := by
      have := (Finset.mem_filter.1 ha').2
      have := Multiset.count_le_of_le 1 (Multiset.erase_le (s a ha') a.parts)
      omega
    have cb : (b.parts.erase (s b hb')).count 1 = 0 := by
      have := (Finset.mem_filter.1 hb').2
      have := Multiset.count_le_of_le 1 (Multiset.erase_le (s b hb') b.parts)
      omega
    have e1 := congrArg (Multiset.count 1) e
    rw [Multiset.count_add, Multiset.count_add, ca, cb, Multiset.count_replicate_self,
      Multiset.count_replicate_self] at e1
    have q1 := hs2 a ha'
    have q2 := hs2 b hb'
    have e2 : s a ha' = s b hb' := by omega
    rw [e2] at e
    have e3 := add_right_cancel e
    ext1
    rw [← Multiset.cons_erase (hs a ha'), ← Multiset.cons_erase (hs b hb'), e2, e3]
  have h3 : (univ : Finset (n + 2).Partition).card = P (n + 2) := Finset.card_univ
  omega

/-! ### Divisor sums and convolutions -/

/-- sum over divisors -/
def dv (f : ℕ → ℤ) (a : ℕ) : ℤ := ∑ d ∈ a.divisors, f d

/-- convolution -/
def cv (f g : ℕ → ℤ) (n : ℕ) : ℤ := ∑ x ∈ antidiagonal n, f x.1 * g x.2

/-- `p` as an integer valued function -/
def Q (n : ℕ) : ℤ := P n

/-- sum over all `(j,k)` of `f j * p(n - jk)` -/
def W (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ j ∈ Icc 1 n, ∑ k ∈ Icc 1 n, f j * (if j * k ≤ n then Q (n - j * k) else 0)

lemma W_eq (f : ℕ → ℤ) (n : ℕ) : W f n = cv (dv f) Q n := by
  unfold W cv
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h1 : ∀ a ∈ range n.succ, dv f a * Q (n - a)
      = ∑ j ∈ Icc 1 n, ∑ k ∈ Icc 1 n, if j * k = a then f j * Q (n - a) else 0 := by
    intro a ha
    have ha : a ≤ n := by simpa [Nat.lt_succ_iff] using ha
    unfold dv
    rw [← Nat.sum_divisorsAntidiagonal (f := fun x _ => f x), Finset.sum_mul, ← Finset.sum_product',
      ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ⟨x, y⟩
    simp only [Nat.mem_divisorsAntidiagonal, mem_filter, mem_product, mem_Icc]
    constructor
    · rintro ⟨h, h0⟩
      have hx : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; simp at h; omega)
      have hy : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; simp at h; omega)
      refine ⟨⟨⟨hx, ?_⟩, hy, ?_⟩, h⟩ <;> nlinarith
    · rintro ⟨⟨⟨h1, _⟩, h2, _⟩, h⟩
      refine ⟨h, ?_⟩
      have := Nat.mul_pos h1 h2
      omega
  symm
  refine Eq.trans (Finset.sum_congr rfl h1) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [mem_range, Nat.lt_succ_iff]
  split_ifs <;> simp

lemma sum_count (f : ℕ → ℤ) (n : ℕ) :
    ∑ l : n.Partition, ∑ j ∈ Icc 1 n, f j * (l.parts.count j : ℤ) = W f n := by
  unfold W
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : 0 < j := (mem_Icc.1 hj).1
  have h1 : ∀ l : n.Partition, f j * (l.parts.count j : ℤ)
      = ∑ k ∈ Icc 1 n, f j * if k ≤ l.parts.count j then 1 else 0 := by
    intro l
    rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (Icc 1 n).filter (fun k => k ≤ l.parts.count j) = Icc 1 (l.parts.count j) := by
      have := count_le l hj
      ext k; simp only [mem_filter, mem_Icc]; omega
    rw [this]; simp
  rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, Finset.sum_boole, card_count n j k hj]
  split_ifs <;> simp [Q]

lemma sum_count_sq (n : ℕ) :
    ∑ l : n.Partition, ∑ j ∈ Icc 1 n, (l.parts.count j : ℤ) * (l.parts.count j + 1)
      = 2 * W (fun j => j) n := by
  have h0 : W (fun j => j) n = ∑ j ∈ Icc 1 n, ∑ k ∈ Icc 1 n,
      (k : ℤ) * (if j * k ≤ n then Q (n - j * k) else 0) := by
    unfold W
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm k j]
  rw [h0, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : 0 < j := (mem_Icc.1 hj).1
  have g : ∀ c : ℕ, (c : ℤ) * (c + 1) = 2 * ∑ k ∈ Icc 1 c, (k : ℤ) := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      rw [Finset.sum_Icc_succ_top (by omega), mul_add 2, ← ih]; push_cast; ring
  have h1 : ∀ l : n.Partition, (l.parts.count j : ℤ) * (l.parts.count j + 1)
      = 2 * ∑ k ∈ Icc 1 n, (k : ℤ) * if k ≤ l.parts.count j then 1 else 0 := by
    intro l
    rw [g]
    congr 1
    have : (Icc 1 n).filter (fun k => k ≤ l.parts.count j) = Icc 1 (l.parts.count j) := by
      have := count_le l hj
      ext k; simp only [mem_filter, mem_Icc]; omega
    rw [← this, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun l _ => h1 l, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, Finset.sum_boole, card_count n j k hj]
  split_ifs <;> simp [Q]

lemma sum_parts (f : ℕ → ℤ) {n : ℕ} (l : n.Partition) :
    (l.parts.map f).sum = ∑ j ∈ Icc 1 n, f j * (l.parts.count j : ℤ) := by
  rw [Finset.sum_multiset_map_count]
  have hs : l.parts.toFinset ⊆ Icc 1 n := by
    intro j hj
    have hj := Multiset.mem_toFinset.1 hj
    exact mem_Icc.2 ⟨l.parts_pos hj, l.le_of_mem_parts hj⟩
  rw [Finset.sum_subset hs]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [nsmul_eq_mul, mul_comm]
  · intro j _ hj
    rw [Multiset.count_eq_zero_of_notMem (fun h => hj (Multiset.mem_toFinset.2 h))]
    simp

/-- `n p(n) = ∑ σ(m) p(n-m)` -/
lemma n_mul_Q (n : ℕ) : (n : ℤ) * Q n = cv (dv fun j => j) Q n := by
  rw [← W_eq, ← sum_count]
  have : ∀ l : n.Partition, ∑ j ∈ Icc 1 n, (j : ℤ) * (l.parts.count j : ℤ) = n := by
    intro l
    rw [← sum_parts (fun j => (j : ℤ)) l]
    have := l.parts_sum
    have h2 : ((l.parts.sum : ℕ) : ℤ) = (l.parts.map (fun j : ℕ => (j : ℤ))).sum :=
      Nat.cast_multiset_sum _
    rw [← h2, this]
  rw [Finset.sum_congr rfl fun l _ => this l]
  simp [Q, P, mul_comm]

lemma cv_eq (f g : ℕ → ℤ) (n : ℕ) :
    cv f g n = PowerSeries.coeff n (PowerSeries.mk f * PowerSeries.mk g) := by
  simp [cv, PowerSeries.coeff_mul]

lemma cv_assoc (f g h : ℕ → ℤ) (n : ℕ) : cv (cv f g) h n = cv f (cv g h) n := by
  have e : ∀ f g, PowerSeries.mk (cv f g) = PowerSeries.mk f * PowerSeries.mk g := by
    intro f g; ext n; rw [PowerSeries.coeff_mk, cv_eq]
  rw [cv_eq, cv_eq, e, e, mul_assoc]

/-- the coefficients `c(m) = m σ(m) + (σ * σ)(m) + 2 σ(m) - 3 σ₂(m)` -/
def c (m : ℕ) : ℤ :=
  m * dv (fun j => j) m + cv (dv fun j => j) (dv fun j => j) m + 2 * dv (fun j => j) m
    - 3 * dv (fun j => (j : ℤ) ^ 2) m

lemma cv_c (n : ℕ) :
    cv c Q n = n * (n + 2) * Q n - 3 * cv (dv fun j => (j : ℤ) ^ 2) Q n := by
  have h1 : (n : ℤ) * (n * Q n) = cv (fun m => m * dv (fun j => j) m) Q n
      + cv (cv (dv fun j => j) (dv fun j => j)) Q n := by
    rw [cv_assoc, n_mul_Q]
    unfold cv
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx := mem_antidiagonal.1 hx
    have e := n_mul_Q x.2
    unfold cv at e
    rw [← e, ← hx]; push_cast; ring
  have h2 := n_mul_Q n
  have h3 : cv c Q n = cv (fun m => m * dv (fun j => j) m) Q n
      + cv (cv (dv fun j => j) (dv fun j => j)) Q n + 2 * cv (dv fun j => j) Q n
      - 3 * cv (dv fun j => (j : ℤ) ^ 2) Q n := by
    unfold cv
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [c, cv]; ring
  rw [h3, ← h1, ← h2]; ring

/-! ### Positivity of the coefficients -/

lemma dv2_le (m : ℕ) : dv (fun j => (j : ℤ) ^ 2) m ≤ 2 * m ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [dv]
  have h1 : ∀ k : ℕ, 1 ≤ k → ∑ d ∈ Icc 1 k, (1 : ℚ) / d ^ 2 ≤ 2 - 1 / k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hk0 : (0 : ℚ) < k := by exact_mod_cast hk
      have : (1 : ℚ) / ((k + 1 : ℕ) : ℚ) ^ 2 ≤ 1 / k - 1 / ((k + 1 : ℕ) : ℚ) := by
        push_cast
        rw [div_sub_div _ _ hk0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  have hm0 : (0 : ℚ) < m := by exact_mod_cast hm
  have h2 : ((dv (fun j => (j : ℤ) ^ 2) m : ℤ) : ℚ) = ∑ d ∈ m.divisors, (m : ℚ) ^ 2 * (1 / d ^ 2) := by
    unfold dv
    rw [← Nat.sum_div_divisors m (fun j => (j : ℤ) ^ 2)]
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 := Nat.dvd_of_mem_divisors hd
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    rw [Int.cast_pow, Int.cast_natCast, Nat.cast_div hd1 hd0]
    field_simp
  have h3 : ∑ d ∈ m.divisors, (1 : ℚ) / d ^ 2 ≤ ∑ d ∈ Icc 1 m, (1 : ℚ) / d ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro d hd
    exact mem_Icc.2 ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
  have h4 := h1 m hm
  have h5 : (0 : ℚ) < 1 / m := by positivity
  have h6 : ((dv (fun j => (j : ℤ) ^ 2) m : ℤ) : ℚ) ≤ ((2 * m ^ 2 : ℤ) : ℚ) := by
    rw [h2, ← Finset.mul_sum]
    push_cast
    nlinarith [sq_nonneg (m : ℚ), mul_le_mul_of_nonneg_left (h3.trans h4) (sq_nonneg (m : ℚ)),
      mul_pos (pow_pos hm0 2) h5]
  exact_mod_cast h6

lemma le_dv1 (m : ℕ) : (m : ℤ) ≤ dv (fun j => j) m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [dv]
  unfold dv
  exact Finset.single_le_sum (f := fun j : ℕ => (j : ℤ)) (fun _ _ => by positivity)
    (Nat.mem_divisors_self m hm.ne')

lemma cv_id (m : ℕ) : 6 * cv (fun j => (j : ℤ)) (fun j => (j : ℤ)) m = (m : ℤ) ^ 3 - m := by
  unfold cv
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have : ∀ k : ℕ, ∀ N : ℤ, 6 * ∑ i ∈ range k, (i : ℤ) * (N - i)
      = 3 * N * (k * (k - 1)) - (k - 1) * k * (2 * k - 1) := by
    intro k N
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have h2 : ∑ i ∈ range m.succ, (i : ℤ) * ((m - i : ℕ) : ℤ)
      = ∑ i ∈ range (m + 1), (i : ℤ) * ((m : ℤ) - i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have : i ≤ m := by simpa [Nat.lt_succ_iff] using hi
    rw [Nat.cast_sub this]
  simp only [h2]
  rw [this]; push_cast; ring

lemma c_small : ∀ m ∈ Icc 5 31, 0 ≤ c m := by decide +kernel

lemma c_nonneg (m : ℕ) (hm : 5 ≤ m) : 0 ≤ c m := by
  rcases Nat.lt_or_ge m 31 with h | h
  · exact c_small m (mem_Icc.2 ⟨hm, h.le⟩)
  have h1 := dv2_le m
  have h2 := le_dv1 m
  have h3 : cv (fun j => (j : ℤ)) (fun j => (j : ℤ)) m ≤ cv (dv fun j => j) (dv fun j => j) m := by
    unfold cv
    refine Finset.sum_le_sum fun x _ => ?_
    exact mul_le_mul (le_dv1 _) (le_dv1 _) (by positivity) ((by positivity : (0:ℤ) ≤ x.1).trans (le_dv1 _))
  have h4 := cv_id m
  have hm' : (31 : ℤ) ≤ m := by exact_mod_cast h
  have h5 : (m : ℤ) * m ≤ m * dv (fun j => j) m := mul_le_mul_of_nonneg_left h2 (by positivity)
  unfold c
  nlinarith [mul_nonneg (sq_nonneg (m : ℤ)) (sub_nonneg.2 hm')]

lemma Q_nonneg (n : ℕ) : 0 ≤ Q n := by unfold Q; positivity

lemma Q_fib (n : ℕ) : Q (n + 2) ≤ Q (n + 1) + Q n := by
  unfold Q; exact_mod_cast P_fib n

lemma Q_zero : Q 0 = 1 := by simp [Q, P]

lemma Q_pos (n : ℕ) : 0 < Q n := by
  unfold Q P
  exact_mod_cast Fintype.card_pos

lemma cv_c_pos (n : ℕ) (hn : 7 ≤ n) : 0 < cv c Q n := by
  have c0 : c 0 = 0 := by decide +kernel
  have c1 : c 1 = 0 := by decide +kernel
  have c2 : c 2 = -2 := by decide +kernel
  have c3 : c 3 = -4 := by decide +kernel
  have c4 : c 4 = -4 := by decide +kernel
  have c5 : c 5 = 2 := by decide +kernel
  have c6 : c 6 = 16 := by decide +kernel
  have c7 : c 7 = 38 := by decide +kernel
  have c8 : c 8 = 80 := by decide +kernel
  have c9 : c 9 = 128 := by decide +kernel
  have d1 : dv (fun j => j) 1 = 1 := by decide +kernel
  have d0 : dv (fun j => j) 0 = 0 := by decide +kernel
  have d2 : dv (fun j => j) 2 = 3 := by decide +kernel
  have d3 : dv (fun j => j) 3 = 4 := by decide +kernel
  have d4 : dv (fun j => j) 4 = 7 := by decide +kernel
  have d5 : dv (fun j => j) 5 = 6 := by decide +kernel
  have d6 : dv (fun j => j) 6 = 12 := by decide +kernel
  have q0 := Q_zero
  have q1 := n_mul_Q 1
  have q2 := n_mul_Q 2
  have q3 := n_mul_Q 3
  have q4 := n_mul_Q 4
  have q5 := n_mul_Q 5
  have q6 := n_mul_Q 6
  unfold cv at q1 q2 q3 q4 q5 q6 ⊢
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at q1 q2 q3 q4 q5 q6 ⊢
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, d0, d1, d2, d3, d4, d5, d6, q0,
    Nat.succ_eq_add_one, Nat.reduceSub, Nat.sub_zero, Nat.sub_self] at q1 q2 q3 q4 q5 q6
  push_cast at q1 q2 q3 q4 q5 q6
  rcases Nat.lt_or_ge n 9 with h | h
  · interval_cases n
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, q0,
        Nat.succ_eq_add_one, Nat.reduceSub, Nat.sub_zero, Nat.sub_self]
      linarith
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8,
        q0, Nat.succ_eq_add_one, Nat.reduceSub, Nat.sub_zero, Nat.sub_self]
      linarith
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' h
    have hs : ∑ k ∈ range 10, c k * Q (t + 9 - k) ≤ ∑ k ∈ range (t + 9).succ, c k * Q (t + 9 - k) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro k hk; simp only [mem_range] at hk ⊢; omega
      · intro k _ hk
        simp only [mem_range, not_lt] at hk
        exact mul_nonneg (c_nonneg k (by omega)) (Q_nonneg _)
    refine lt_of_lt_of_le ?_ hs
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, show t + 9 - 1 = t + 8 by omega,
      show t + 9 - 2 = t + 7 by omega, show t + 9 - 3 = t + 6 by omega,
      show t + 9 - 4 = t + 5 by omega, show t + 9 - 5 = t + 4 by omega,
      show t + 9 - 6 = t + 3 by omega, show t + 9 - 7 = t + 2 by omega,
      show t + 9 - 8 = t + 1 by omega]
    have f0 := Q_fib t
    have f1 := Q_fib (t + 1)
    have f2 := Q_fib (t + 2)
    have f3 := Q_fib (t + 3)
    have f4 := Q_fib (t + 4)
    have f5 := Q_fib (t + 5)
    have p0 := Q_nonneg t
    have p1 := Q_pos (t + 1)
    have p2 := Q_nonneg (t + 2)
    simp only [add_assoc, Nat.reduceAdd] at f0 f1 f2 f3 f4 f5 p1 p2 ⊢
    linarith

/-! ### From `Ψ` to the divisor sums -/

open YoungDiagram in
lemma part_eq {n : ℕ} (l : n.Partition) (i : ℕ) : part l i = (ofPartition l).rowLen i := by
  unfold part
  rw [← rowLens_ofPartition_eq_sort_parts]
  rcases Nat.lt_or_ge i (ofPartition l).rowLens.length with h | h
  · rw [List.getD_eq_getElem _ _ h]
    exact get_rowLens
  · rw [List.getD_eq_default _ _ h]
    rw [length_rowLens] at h
    symm
    by_contra h0
    have h1 : (i, 0) ∈ ofPartition l := mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h0)
    have := mem_iff_lt_colLen.1 h1
    omega

open YoungDiagram in
lemma part_conj {n : ℕ} (l : n.Partition) (j : ℕ) :
    part l.conjugate j = (ofPartition l).colLen j := by
  rw [part_eq, Nat.Partition.conjugate, ofPartition_toPartition, rowLen_transpose]

open YoungDiagram in
lemma parts_eq {n : ℕ} (l : n.Partition) :
    l.parts = (Multiset.range ((ofPartition l).colLen 0)).map (ofPartition l).rowLen := by
  have h : ((ofPartition l).rowLens : Multiset ℕ) = l.parts := by
    rw [rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]
  rw [← h]; rfl

open YoungDiagram in
lemma card_parts {n : ℕ} (l : n.Partition) :
    Multiset.card l.parts = (ofPartition l).colLen 0 := by
  rw [parts_eq l]; simp

open YoungDiagram in
/-- the number of parts larger than `j` is the column length -/
lemma countP_eq {n : ℕ} (l : n.Partition) (j : ℕ) :
    l.parts.countP (fun x => j < x) = (ofPartition l).colLen j := by
  rw [parts_eq l, Multiset.countP_map]
  have : Multiset.filter (fun i => j < (ofPartition l).rowLen i)
      (Multiset.range ((ofPartition l).colLen 0)) = Multiset.range ((ofPartition l).colLen j) := by
    refine (Multiset.Nodup.ext ((Multiset.nodup_range _).filter _) (Multiset.nodup_range _)).2 ?_
    intro i
    have h0 := (ofPartition l).colLen_anti 0 j (Nat.zero_le _)
    rw [Multiset.mem_filter, Multiset.mem_range, Multiset.mem_range, ← mem_iff_lt_rowLen,
      mem_iff_lt_colLen]
    omega
  rw [this, Multiset.card_range]

open YoungDiagram in
lemma count_eq {n : ℕ} (l : n.Partition) (j : ℕ) :
    (ofPartition l).colLen j = (ofPartition l).colLen (j + 1) + l.parts.count (j + 1) := by
  rw [← countP_eq, ← countP_eq]
  induction l.parts using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.countP_cons, Multiset.countP_cons, Multiset.count_cons, ih]
    split_ifs <;> omega

open YoungDiagram in
lemma colLen_big {n : ℕ} (l : n.Partition) : (ofPartition l).colLen n = 0 := by
  rw [← countP_eq, Multiset.countP_eq_zero]
  intro a ha
  exact not_lt.2 (l.le_of_mem_parts ha)

open YoungDiagram in
lemma cells_sum {n : ℕ} (l : n.Partition) (f : ℕ → ℕ) :
    ∑ i ∈ range (Multiset.card l.parts), f i * part l i
      = ∑ j ∈ range n, ∑ i ∈ range ((ofPartition l).colLen j), f i := by
  rw [card_parts]
  have h1 : ∀ i ∈ range ((ofPartition l).colLen 0), f i * part l i
      = ∑ j ∈ range n, if (i, j) ∈ ofPartition l then f i else 0 := by
    intro i hi
    rw [← Finset.sum_filter]
    have : (range n).filter (fun j => (i, j) ∈ ofPartition l) = range (part l i) := by
      ext j
      rw [mem_filter, mem_range, mem_range, part_eq, mem_iff_lt_rowLen]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        by_contra hj
        have h2 := mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 h)
        have h3 := (ofPartition l).colLen_anti n j (not_lt.1 hj)
        rw [colLen_big] at h3
        omega
    rw [this, Finset.sum_const, card_range, smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  have h0 := (ofPartition l).colLen_anti 0 j (Nat.zero_le _)
  rw [mem_filter, mem_range, mem_range, mem_iff_lt_colLen]
  omega

/-- `∑_j λ'_j (λ'_j - 1)` -/
def R {n : ℕ} (l : n.Partition) : ℤ :=
  ∑ j ∈ range n, (part l.conjugate j : ℤ) * (part l.conjugate j - 1)

open YoungDiagram in
lemma two_mul_Psi {n : ℕ} (l : n.Partition) :
    2 * (Psi l : ℤ) = 3 * R l + 2 * n
      - ∑ j ∈ Icc 1 n, (l.parts.count j : ℤ) * (l.parts.count j + 1) := by
  have hc : ∀ m : ℕ, 2 * ((m.choose 2 : ℕ) : ℤ) = (m : ℤ) * (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right]; push_cast; linarith
  have hr : ∀ m : ℕ, 2 * ((∑ i ∈ range m, i : ℕ) : ℤ) = (m : ℤ) * (m - 1) := by
    intro m
    rw [Finset.sum_range_id, ← Nat.choose_two_right, hc]
  have a1 := cells_sum l (fun i => i)
  have a2 := cells_sum l (fun _ => 1)
  have a3 : ∑ i ∈ range (Multiset.card l.parts), 1 * part l i = n := by
    rw [card_parts]
    have := l.parts_sum
    rw [parts_eq l] at this
    simp only [one_mul, part_eq]
    exact this
  rw [a3] at a2
  simp only [Finset.sum_const, card_range, smul_eq_mul, mul_one] at a2
  have a2' : (n : ℤ) = ∑ j ∈ range n, ((ofPartition l).colLen j : ℤ) := by exact_mod_cast a2
  have a4 : 2 * ((∑ i ∈ range (Multiset.card l.parts), i * part l i : ℕ) : ℤ) = R l := by
    rw [a1, Nat.cast_sum, Finset.mul_sum]
    unfold R
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hr, part_conj]
  have a5 : ∑ j ∈ Icc 1 n, (l.parts.count j : ℤ) * (l.parts.count j + 1)
      = ∑ j ∈ range n, (l.parts.count (j + 1) : ℤ) * (l.parts.count (j + 1) + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun j => (l.parts.count j : ℤ) *
      (l.parts.count j + 1)) 0 n 1]
    rfl
  have a6 := Finset.sum_range_sub (fun j => ((ofPartition l).colLen j : ℤ) ^ 2
    + (ofPartition l).colLen j) n
  rw [colLen_big] at a6
  unfold Psi
  push_cast at a4 ⊢
  rw [mul_add, mul_add, a4, hc, a5, card_parts]
  have a7 : R l + 2 * ∑ j ∈ range n, (part l.conjugate j : ℤ) * (part l.conjugate (j + 1) : ℤ)
      + ∑ j ∈ range n, (l.parts.count (j + 1) : ℤ) * (l.parts.count (j + 1) + 1)
      = 3 * R l + 2 * ∑ j ∈ range n, ((ofPartition l).colLen j : ℤ)
       + ∑ j ∈ range n, ((((ofPartition l).colLen (j + 1) : ℤ) ^ 2
          + (ofPartition l).colLen (j + 1)) - (((ofPartition l).colLen j : ℤ) ^ 2
          + (ofPartition l).colLen j)) + 2 * ∑ j ∈ range n, (((ofPartition l).colLen j : ℤ)
            - (ofPartition l).colLen (j + 1)) := by
    unfold R
    simp only [part_conj, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := count_eq l j
    have : (l.parts.count (j + 1) : ℤ)
      = (ofPartition l).colLen j - (ofPartition l).colLen (j + 1) := by
      rw [this]; push_cast; ring
    rw [this]; ring
  have a8 := Finset.sum_range_sub' (fun j => ((ofPartition l).colLen j : ℤ)) n
  rw [colLen_big] at a8
  rw [a6, a8, ← a2'] at a7
  push_cast at a7
  linarith

open YoungDiagram in
lemma R_conj {n : ℕ} (l : n.Partition) :
    R l.conjugate = ∑ j ∈ Icc 1 n, ((j : ℤ) ^ 2 - j) * (l.parts.count j : ℤ) := by
  rw [← sum_parts (fun j => (j : ℤ) ^ 2 - j) l]
  unfold R
  rw [Nat.Partition.conjugate_conjugate, parts_eq l, Multiset.map_map]
  change _ = ∑ i ∈ range ((ofPartition l).colLen 0), _
  have h : range ((ofPartition l).colLen 0) ⊆ range n := by
    rw [← card_parts]
    intro i hi
    have : Multiset.card l.parts ≤ n := by
      have := Multiset.card_nsmul_le_sum (s := l.parts) (a := 1) (fun x hx => l.parts_pos hx)
      rw [l.parts_sum] at this
      simpa using this
    simp only [mem_range] at hi ⊢; omega
  rw [← Finset.sum_subset h]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [part_eq, Function.comp]; ring
  · intro i _ hi
    have : part l i = 0 := by
      rw [part_eq]
      by_contra h0
      have h1 : (i, 0) ∈ ofPartition l := mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h0)
      exact hi (mem_range.2 (mem_iff_lt_colLen.1 h1))
    simp [this]

lemma sum_R (n : ℕ) : ∑ l : n.Partition, R l = cv (dv fun j => (j : ℤ) ^ 2) Q n - n * Q n := by
  have h1 : ∑ l : n.Partition, R l = ∑ l : n.Partition, R l.conjugate :=
    (Equiv.sum_comp (Function.Involutive.toPerm (Nat.Partition.conjugate (n := n))
      Nat.Partition.conjugate_conjugate) (fun l => R l)).symm
  rw [h1, Finset.sum_congr rfl fun l _ => R_conj l, n_mul_Q, ← W_eq, ← W_eq, ← sum_count,
    ← sum_count, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem solution : Statement := by
  intro n hn
  have h1 : 2 * ∑ l : n.Partition, (Psi l : ℤ)
      = 3 * (cv (dv fun j => (j : ℤ) ^ 2) Q n - n * Q n) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun l _ => two_mul_Psi l, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, sum_count_sq, W_eq, ← n_mul_Q, ← Finset.mul_sum, sum_R]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold Q P; ring
  have h2 := cv_c_pos n hn
  rw [cv_c] at h2
  have h3 : 2 * ((n.choose 2 : ℕ) : ℤ) = (n : ℤ) * (n - 1) := by
    have := Nat.triangle_succ (n - 1)
    rw [Nat.choose_two_right]
    have e : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have e2 : ((2 * (n * (n - 1) / 2) : ℕ) : ℤ) = ((n * (n - 1) : ℕ) : ℤ) := by rw [e]
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at e2 ⊢
    exact e2
  have h4 : (Fintype.card n.Partition : ℤ) = Q n := rfl
  rw [h4]
  have h5 : 2 * (Q n * ((n.choose 2 : ℕ) : ℤ)) = Q n * (n * (n - 1)) := by rw [← h3]; ring
  nlinarith

end Swarm
