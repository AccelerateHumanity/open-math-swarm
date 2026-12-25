import Mathlib

/-!
A negative answer to Problem 3.25 of P. Das, A. Ghosh, T. Aziz, "Statistically characterized
subgroups related to some non-arithmetic sequence of integers II (a quest for countable
subgroups)", arXiv:2501.13626: there is an arithmetic sequence which is not weakly dense
density lifting invariant and for which the statistically characterized subgroup
`t^s_{(d_n)}(𝕋)` is not characterizable.
-/

namespace Swarm

open Filter Topology

/-- An arithmetic sequence: `1 = a₀ < a₁ < a₂ < ...` with `aₙ ∣ aₙ₊₁` for every `n`. -/
def IsArithmeticSeq (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ StrictMono a ∧ ∀ n, a n ∣ a (n + 1)

/-- The ratios `b_k = a_k / a_{k-1}` (used for `k ≥ 1`). -/
def ratio (a : ℕ → ℕ) (k : ℕ) : ℕ := a k / a (k - 1)

/-- The set `{ r a_k : k ≥ 0, 1 ≤ r < b_{k+1} }`. -/
def dSet (a : ℕ → ℕ) : Set ℕ :=
  {m | ∃ k r : ℕ, 1 ≤ r ∧ r < ratio a (k + 1) ∧ m = r * a k}

/-- The sequence `(d_n)`: the increasing enumeration (starting with the index `0`) of `dSet a`. -/
noncomputable def d (a : ℕ → ℕ) (n : ℕ) : ℕ := Nat.nth (fun m => m ∈ dSet a) n

/-- The index `n_k` with `d_{n_k} = a_k`. -/
noncomputable def nIdx (a : ℕ → ℕ) (k : ℕ) : ℕ := sInf {n | d a n = a k}

/-- `A` has natural density zero: `|A ∩ [0, n - 1]| / n → 0`. -/
def HasDensityZero (A : Set ℕ) : Prop :=
  Tendsto (fun n : ℕ => ((A ∩ Set.Iio n).ncard : ℝ) / n) atTop (𝓝 0)

/-- The lifting function `L(A) = ⋃_{k ∈ A} [n_{k-1}, n_k - 1]`. -/
noncomputable def lift (a : ℕ → ℕ) (A : Set ℕ) : Set ℕ :=
  ⋃ k ∈ A, Set.Icc (nIdx a (k - 1)) (nIdx a k - 1)

/-- `A - m = { a - m : a ∈ A }`, restricted to the positive integers. -/
def shift (A : Set ℕ) (m : ℕ) : Set ℕ := {n | 1 ≤ n ∧ n + m ∈ A}

/-- Definition 3.23: `(a_n)` is weakly dense density lifting invariant if every infinite set `K`
of positive integers has an infinite subset `A` such that `L(A - m)` has natural density zero for
every `m ≥ 0`. -/
def WeaklyDenseDli (a : ℕ → ℕ) : Prop :=
  ∀ K : Set ℕ, (∀ k ∈ K, 1 ≤ k) → K.Infinite →
    ∃ A ⊆ K, A.Infinite ∧ ∀ m : ℕ, HasDensityZero (lift a (shift A m))

/-- The statistically characterized subgroup `t^s_{(u_n)}(𝕋)` (as a subset of `𝕋 = ℝ/ℤ`): all `x`
such that `{n : ‖u_n x‖ ≥ ε}` has natural density zero for every `ε > 0`. The norm of
`UnitAddCircle` is the distance to the nearest integer. -/
def statChar (u : ℕ → ℕ) : Set UnitAddCircle :=
  {x | ∀ ε : ℝ, 0 < ε → HasDensityZero {n | ε ≤ ‖u n • x‖}}

/-- Definition 3.20: `H` is characterizable if `H = {x ∈ 𝕋 : u_n x → 0}` for some sequence of
integers `(u_n)`. -/
def Characterizable (H : Set UnitAddCircle) : Prop :=
  ∃ u : ℕ → ℤ, H = {x | Tendsto (fun n => u n • x) atTop (𝓝 0)}

/-- Problem 3.25 of arXiv:2501.13626 (Das, Ghosh, Aziz), read as an assertion: for every
arithmetic sequence `(a_n)` which is not weakly dense density lifting invariant, the subgroup
`t^s_{(d_n)}(𝕋)` is characterizable. -/
def Statement : Prop :=
  ∀ a : ℕ → ℕ, IsArithmeticSeq a → ¬ WeaklyDenseDli a → Characterizable (statChar (d a))

/-! ### The sequence -/

/-- The ratios of the counterexample: `b_k = k` if `k ≥ 2` is a power of two, else `b_k = 2`. -/
def b (k : ℕ) : ℕ := if 2 ≤ k ∧ k = 2 ^ Nat.log 2 k then k else 2

/-- The arithmetic sequence of the counterexample. -/
def A (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, b (i + 1)

lemma two_le_b (k : ℕ) : 2 ≤ b k := by unfold b; split_ifs <;> omega

lemma A_succ (k : ℕ) : A (k + 1) = A k * b (k + 1) := by simp [A, Finset.prod_range_succ]

lemma A_pos (k : ℕ) : 0 < A k :=
  Finset.prod_pos fun i _ => by have := two_le_b (i + 1); omega

lemma A_dvd {k l : ℕ} (h : k ≤ l) : A k ∣ A l :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono h)

lemma A_strictMono : StrictMono A := strictMono_nat_of_lt_succ fun k => by
  rw [A_succ]; have := A_pos k; have := two_le_b (k + 1); nlinarith

lemma A_arith : IsArithmeticSeq A :=
  ⟨by simp [A], A_strictMono, fun n => A_dvd (Nat.le_succ n)⟩

lemma ratio_A (k : ℕ) : ratio A (k + 1) = b (k + 1) := by
  simp only [ratio, Nat.add_sub_cancel, A_succ]
  exact Nat.mul_div_cancel_left _ (A_pos k)

lemma A_growth (k i : ℕ) : A k * 2 ^ i ≤ A (k + i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← add_assoc, A_succ, pow_succ]
    have := two_le_b (k + i + 1)
    calc A k * (2 ^ i * 2) = (A k * 2 ^ i) * 2 := by ring
      _ ≤ _ := Nat.mul_le_mul ih this

lemma mem_dSet (m : ℕ) : m ∈ dSet A ↔ ∃ k r, 1 ≤ r ∧ r < b (k + 1) ∧ m = r * A k := by
  simp [dSet, ratio_A]

lemma A_mem (k : ℕ) : A k ∈ dSet A :=
  (mem_dSet _).2 ⟨k, 1, le_refl _, two_le_b _, by simp⟩

lemma mem_block {k m : ℕ} (hm : m ∈ dSet A) (h1 : A k ≤ m) (h2 : m < A (k + 1)) :
    ∃ r, 1 ≤ r ∧ r < b (k + 1) ∧ m = r * A k := by
  obtain ⟨l, r, hr, hr', rfl⟩ := (mem_dSet _).1 hm
  have hlt : r * A l < A (l + 1) := by
    rw [A_succ, mul_comm]; exact Nat.mul_lt_mul_of_pos_left hr' (A_pos l)
  have hge : A l ≤ r * A l := Nat.le_mul_of_pos_left _ hr
  have e1 : k < l + 1 := A_strictMono.lt_iff_lt.1 (h1.trans_lt hlt)
  have e2 : l < k + 1 := A_strictMono.lt_iff_lt.1 (hge.trans_lt h2)
  obtain rfl : l = k := by omega
  exact ⟨r, hr, hr', rfl⟩

lemma dSet_inf : (Set.ofPred fun m => m ∈ dSet A).Infinite :=
  Set.infinite_of_injective_forall_mem A_strictMono.injective A_mem

open Classical in
/-- `n_k` as a counting function. -/
noncomputable def c (k : ℕ) : ℕ := Nat.count (fun m => m ∈ dSet A) (A k)

lemma d_c (k : ℕ) : d A (c k) = A k := by
  classical
  unfold d c
  convert Nat.nth_count (p := fun m => m ∈ dSet A) (A_mem k)

lemma d_inj : Function.Injective (d A) := Nat.nth_injective dSet_inf

lemma nIdx_A (k : ℕ) : nIdx A k = c k := by
  have : {n | d A n = A k} = {c k} := by
    ext n; constructor
    · intro h; exact d_inj (by rw [d_c]; exact h)
    · rintro rfl; exact d_c k
  simp [nIdx, this]

lemma c_zero : c 0 = 0 := by
  classical
  have h : ¬ (0 ∈ dSet A) := by
    rw [mem_dSet]; rintro ⟨k, r, h1, -, h⟩
    have := A_pos k
    have := Nat.mul_pos h1 this
    omega
  have : A 0 = 1 := by simp [A]
  simp [c, this, Nat.count_succ, h]

lemma c_succ (k : ℕ) : c (k + 1) = c k + (b (k + 1) - 1) := by
  classical
  unfold c
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  have : (Finset.range (A (k + 1))).filter (fun m => m ∈ dSet A)
      = (Finset.range (A k)).filter (fun m => m ∈ dSet A) ∪
        (Finset.Ico 1 (b (k + 1))).image (fun r => r * A k) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image,
      Finset.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_ge m (A k) with h | h
      · exact Or.inl ⟨h, h2⟩
      · obtain ⟨r, hr, hr', rfl⟩ := mem_block h2 h h1
        exact Or.inr ⟨r, ⟨hr, hr'⟩, rfl⟩
    · rintro (⟨h1, h2⟩ | ⟨r, ⟨hr, hr'⟩, rfl⟩)
      · exact ⟨h1.trans (A_strictMono (Nat.lt_succ_self k)), h2⟩
      · refine ⟨?_, (mem_dSet _).2 ⟨k, r, hr, hr', rfl⟩⟩
        rw [A_succ, mul_comm]; exact Nat.mul_lt_mul_of_pos_left hr' (A_pos k)
  rw [this, Finset.card_union_of_disjoint, Finset.card_image_of_injective]
  · simp
  · intro r s h; exact Nat.eq_of_mul_eq_mul_right (A_pos k) h
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Ico, not_exists]
    rintro m ⟨h1, -⟩ r ⟨⟨hr, -⟩, rfl⟩
    have : A k ≤ r * A k := Nat.le_mul_of_pos_left _ hr
    omega

lemma c_strictMono : StrictMono c := strictMono_nat_of_lt_succ fun k => by
  rw [c_succ]; have := two_le_b (k + 1); omega

lemma le_c (k : ℕ) : k ≤ c k := c_strictMono.le_apply

lemma c_le_aux (k : ℕ) : c k ≤ k + 2 * 2 ^ Nat.log 2 k := by
  induction k with
  | zero => simp [c_zero]
  | succ k ih =>
    rw [c_succ]
    have hm : 2 ^ Nat.log 2 k ≤ 2 ^ Nat.log 2 (k + 1) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.log_mono_right (Nat.le_succ k))
    unfold b
    split_ifs with h
    · obtain ⟨h1, h2⟩ := h
      have hk : k ≠ 0 := by omega
      have h3 : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 hk
      have h4 : Nat.log 2 k < Nat.log 2 (k + 1) := by
        apply (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).1
        omega
      have h5 : 2 ^ (Nat.log 2 k + 1) ≤ 2 ^ Nat.log 2 (k + 1) :=
        Nat.pow_le_pow_right (by norm_num) h4
      rw [pow_succ] at h5
      omega
    · omega

lemma c_le (k : ℕ) : c k ≤ 3 * k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [c_zero]
  · have := c_le_aux k
    have := Nat.pow_log_le_self 2 hk.ne'
    omega

lemma exists_block (n : ℕ) : ∃ l r, c l ≤ n ∧ n < c (l + 1) ∧ 1 ≤ r ∧ r < b (l + 1) ∧
    d A n = r * A l := by
  classical
  have hex : ∃ k, n < c k := ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (le_c _)⟩
  obtain ⟨l, hl⟩ : ∃ l, Nat.find hex = l + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
    have := Nat.find_spec hex
    rw [h, c_zero] at this; omega
  have h1 : c l ≤ n := not_lt.1 (Nat.find_min hex (by omega))
  have h2 : n < c (l + 1) := hl ▸ Nat.find_spec hex
  have h3 : A l ≤ d A n := by
    rw [← d_c l]; exact (Nat.nth_le_nth dSet_inf).2 h1
  have h4 : d A n < A (l + 1) := by
    rw [← d_c (l + 1)]; exact (Nat.nth_lt_nth dSet_inf).2 h2
  obtain ⟨r, hr, hr', h⟩ := mem_block (Nat.nth_mem_of_infinite dSet_inf n) h3 h4
  exact ⟨l, r, h1, h2, hr, hr', h⟩

lemma b_eq_two {j k : ℕ} (h1 : 2 ^ j < k) (h2 : k < 2 ^ (j + 1)) : b k = 2 := by
  have : Nat.log 2 k = j := Nat.log_eq_of_pow_le_of_lt_pow h1.le h2
  unfold b
  rw [this, ite_eq_right]
  rintro ⟨-, h⟩
  omega

/-! ### The sequence is not weakly dense dli -/

lemma not_wdd : ¬ WeaklyDenseDli A := by
  intro h
  obtain ⟨S, hS, hinf, hd⟩ := h (Set.range fun j : ℕ => 2 ^ (j + 1))
    (by rintro _ ⟨j, rfl⟩; exact Nat.one_le_two_pow)
    (Set.infinite_range_of_injective fun i j hij => by
      have := Nat.pow_right_injective (le_refl 2) hij; omega)
  have h0 := hd 0
  unfold HasDensityZero at h0
  have h1 := (h0.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 6 by norm_num)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  obtain ⟨k, hk, hkN⟩ := hinf.exists_gt N
  obtain ⟨j, rfl⟩ := hS hk
  dsimp only at hk hkN
  set k := 2 ^ (j + 1) with hkdef
  have hk2 : 2 ≤ k := by
    rw [hkdef, pow_succ]; have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    omega
  have hbk : b k = k := by
    unfold b
    rw [ite_eq_left ⟨hk2, by rw [hkdef, Nat.log_pow (by norm_num)]⟩]
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hc : c k = c m + (k - 1) := by
    conv_lhs => rw [hm]
    rw [c_succ, ← hm, hbk]
  have hsub : Set.Ico (c m) (c k) ⊆ lift A (shift S 0) ∩ Set.Iio (c k) := by
    rintro x ⟨hx1, hx2⟩
    refine ⟨?_, hx2⟩
    simp only [lift, Set.mem_iUnion]
    refine ⟨k, ⟨by omega, by simpa using hk⟩, ?_⟩
    rw [nIdx_A, nIdx_A, show k - 1 = m by omega]
    exact ⟨hx1, by omega⟩
  have hcard := Set.ncard_le_ncard hsub ((Set.finite_Iio _).subset Set.inter_subset_right)
  rw [← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico] at hcard
  have h2 := hN (c k) (by have := le_c k; omega)
  have h3 := c_le k
  have hpos : (0 : ℝ) < c k := by have := le_c k; exact_mod_cast (by omega : 0 < c k)
  rw [div_lt_iff₀ hpos] at h2
  have h4 : ((c k : ℕ) : ℝ) ≤ 6 * ((lift A (shift S 0) ∩ Set.Iio (c k)).ncard : ℝ) := by
    exact_mod_cast (by omega)
  linarith

/-! ### Points of the circle -/

/-- The point `1 / a_k` of the circle. -/
noncomputable def α (k : ℕ) : UnitAddCircle := ((1 / (A k : ℝ) : ℝ) : UnitAddCircle)

lemma A_pos' (k : ℕ) : (0 : ℝ) < A k := by exact_mod_cast A_pos k

lemma norm_coe_le (x : ℝ) : ‖(x : UnitAddCircle)‖ ≤ |x| := by
  rw [UnitAddCircle.norm_eq]
  simpa using round_le x 0

lemma norm_coe_of_le {x : ℝ} (h : |x| ≤ 1 / 2) : ‖(x : UnitAddCircle)‖ = |x| :=
  (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa using h)

lemma exists_lift (t : UnitAddCircle) : ∃ v : ℝ, (v : UnitAddCircle) = t ∧ |v| = ‖t‖ ∧
    |v| ≤ 1 / 2 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  refine ⟨x - round x, ?_, ?_, abs_sub_round x⟩
  · have : ((round x : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]; exact ⟨round x, by simp⟩
    rw [AddCircle.coe_sub, this, sub_zero]
  · exact (UnitAddCircle.norm_eq (x := x)).symm

lemma smul_α (m k : ℕ) : m • α k = (((m : ℝ) / A k : ℝ) : UnitAddCircle) := by
  unfold α
  rw [← AddCircle.coe_nsmul]
  congr 1
  rw [nsmul_eq_mul, mul_one_div]

lemma smul_α_zero {m k : ℕ} (h : A k ∣ m) : m • α k = 0 := by
  obtain ⟨q, rfl⟩ := h
  rw [smul_α, AddCircle.coe_eq_zero_iff]
  refine ⟨q, ?_⟩
  have := (A_pos' k).ne'
  push_cast
  field_simp
  simp

lemma norm_smul_α {m p i : ℕ} (h : m ≤ A p) : ‖m • α (p + i)‖ ≤ (1 / 2) ^ i := by
  rw [smul_α]
  refine (norm_coe_le _).trans ?_
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (A_pos' _)]
  have h1 : (A p : ℝ) * 2 ^ i ≤ A (p + i) := by exact_mod_cast A_growth p i
  have h2 : (m : ℝ) ≤ A p := by exact_mod_cast h
  have h3 : ((1 : ℝ) / 2) ^ i * 2 ^ i = 1 := by rw [← mul_pow]; norm_num
  calc (m : ℝ) ≤ A p := h2
    _ = (1 / 2) ^ i * (A p * 2 ^ i) := by rw [mul_left_comm, h3, mul_one]
    _ ≤ _ := by gcongr

lemma norm_α (k : ℕ) : ‖α k‖ ≤ (1 / 2) ^ k := by
  have := norm_smul_α (m := 1) (p := 0) (i := k) (by simp [A])
  simpa using this

lemma two_smul_α {k : ℕ} (h : b (k + 1) = 2) : (2 : ℕ) • α (k + 1) = α k := by
  rw [smul_α, α, A_succ, h]
  congr 1
  have := (A_pos' k).ne'
  push_cast
  field_simp

lemma half_α {l : ℕ} (h : b (l + 1) = 2) : ‖A l • α (l + 1)‖ = 1 / 2 := by
  rw [smul_α, A_succ, h]
  have : ((A l : ℕ) : ℝ) / ((A l * 2 : ℕ) : ℝ) = 1 / 2 := by
    have := (A_pos' l).ne'
    push_cast; field_simp
  rw [this, norm_coe_of_le] <;> norm_num [abs_of_pos]

/-! ### Subseries of `∑ 1 / a_k` -/

open Classical in
/-- The term with index `k` of the series over the indices satisfying `P`. -/
noncomputable def term (P : ℕ → Prop) (k : ℕ) : UnitAddCircle := if P k then α k else 0

/-- The sum of `1 / a_k` over all `k` satisfying `P`. -/
noncomputable def ser (P : ℕ → Prop) : UnitAddCircle := ∑' k, term P k

lemma norm_term (P : ℕ → Prop) (k : ℕ) : ‖term P k‖ ≤ (1 / 2) ^ k := by
  unfold term
  split_ifs
  · exact norm_α k
  · simp

lemma summable_half : Summable fun k : ℕ => ((1 : ℝ) / 2) ^ k :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma summable_term (P : ℕ → Prop) : Summable (term P) :=
  Summable.of_norm_bounded summable_half (norm_term P)

lemma ser_add {P Q R : ℕ → Prop} (h : ∀ k, R k ↔ P k ∨ Q k) (h' : ∀ k, P k → ¬ Q k) :
    ser R = ser P + ser Q := by
  unfold ser
  rw [← (summable_term P).tsum_add (summable_term Q)]
  congr 1; ext1 k
  unfold term
  by_cases hp : P k
  · simp [hp, h' k hp, h]
  · by_cases hq : Q k <;> simp [hp, hq, h]

lemma ser_finset {P : ℕ → Prop} (S : Finset ℕ) (h : ∀ k, P k ↔ k ∈ S) :
    ser P = ∑ k ∈ S, α k := by
  unfold ser
  rw [tsum_eq_sum (s := S)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp [term, h, hk]
  · intro k hk
    simp [term, h, hk]

lemma norm_smul_ser {P : ℕ → Prop} {m q : ℕ} {C : ℝ} (h1 : ∀ k < q, P k → m • α k = 0)
    (h2 : ∀ i, ‖m • α (q + i)‖ ≤ C * (1 / 2) ^ i) : ‖m • ser P‖ ≤ 2 * C := by
  have hC : 0 ≤ C := by have := (norm_nonneg _).trans (h2 0); simpa using this
  have hs : Summable fun k => m • term P k := (summable_term P).const_smul m
  have e1 : m • ser P = ∑' k, m • term P k := ((summable_term P).tsum_const_smul m).symm
  rw [e1, ← hs.sum_add_tsum_nat_add q, Finset.sum_eq_zero, zero_add]
  · have hg : HasSum (fun i : ℕ => C * ((1 : ℝ) / 2) ^ i) (2 * C) := by
      have := hasSum_geometric_two.mul_left C
      rwa [mul_comm C 2] at this
    refine tsum_of_norm_bounded hg fun i => ?_
    unfold term
    split_ifs
    · rw [add_comm i q]; exact h2 i
    · simp only [smul_zero, norm_zero]; positivity
  · intro k hk
    unfold term
    split_ifs with hp
    · exact h1 k (Finset.mem_range.1 hk) hp
    · simp

/-! ### Density -/

lemma density_zero_of_log {E : Set ℕ} (C D : ℕ)
    (h : ∀ N, (E ∩ Set.Iio N).ncard ≤ C + D * (Nat.log 2 N + 1)) : HasDensityZero E := by
  unfold HasDensityZero
  have h1 : Tendsto (fun N : ℕ => Real.log N / N) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun N : ℕ => ((C + D : ℕ) : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h3 := h2.add (h1.const_mul ((D : ℝ) / Real.log 2))
  simp only [mul_zero, add_zero] at h3
  refine squeeze_zero (fun N => by positivity) (fun N => ?_) h3
  have h4 : (Nat.log 2 N : ℝ) ≤ Real.log N / Real.log 2 := by
    have := Real.natLog_le_logb N 2
    simpa [Real.logb] using this
  have h5 : ((E ∩ Set.Iio N).ncard : ℝ) ≤ C + D * (Nat.log 2 N + 1) := by exact_mod_cast h N
  have h6 : ((E ∩ Set.Iio N).ncard : ℝ) ≤ ((C + D : ℕ) : ℝ) + D / Real.log 2 * Real.log N := by
    have : (D : ℝ) * Nat.log 2 N ≤ D * (Real.log N / Real.log 2) := by gcongr
    push_cast
    have e : (D : ℝ) / Real.log 2 * Real.log N = D * (Real.log N / Real.log 2) := by ring
    rw [e]; linarith
  calc ((E ∩ Set.Iio N).ncard : ℝ) / N
      ≤ (((C + D : ℕ) : ℝ) + D / Real.log 2 * Real.log N) / N := by gcongr
    _ = _ := by ring

/-! ### Points with at most one digit in every run -/

/-- `k` lies far (at least `log₂ k`) behind the last power of two. -/
def Deep (k : ℕ) : Prop := 2 ^ Nat.log 2 k + Nat.log 2 k ≤ k

lemma Deep.pos {k : ℕ} (h : Deep k) : 0 < k := by
  unfold Deep at h
  have : 0 < 2 ^ Nat.log 2 k := by positivity
  omega

lemma log_eq {j k : ℕ} (h1 : 2 ^ j ≤ k) (h2 : k < 2 ^ (j + 1)) : Nat.log 2 k = j :=
  Nat.log_eq_of_pow_le_of_lt_pow h1 h2

lemma lt_two_pow_log (k : ℕ) : k < 2 ^ (Nat.log 2 k + 1) :=
  Nat.lt_pow_succ_log_self (by norm_num) k

/-- The point having the digit `1` at the deep places `k` with `s (log₂ k) = k`. -/
noncomputable def X (s : ℕ → ℕ) : UnitAddCircle :=
  ser fun k => Deep k ∧ s (Nat.log 2 k) = k

lemma X_mem (s : ℕ → ℕ) : X s ∈ statChar (d A) := by
  classical
  intro ε hε
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 2 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine density_zero_of_log (c (2 ^ (M + 1))) (M + 1) fun N => ?_
  have hsub : {n | ε ≤ ‖d A n • X s‖} ∩ Set.Iio N ⊆
      ((Finset.range (c (2 ^ (M + 1))) ∪
        (Finset.range (M + 1) ×ˢ Finset.range (Nat.log 2 N + 1)).image
          (fun p => c (s p.2 - p.1)) : Finset ℕ) : Set ℕ) := by
    rintro n ⟨hn, hnN⟩
    simp only [Set.mem_Iio] at hnN
    obtain ⟨l, r, h1, h2, hr, hr', hd⟩ := exists_block n
    have hex : ∃ k, l < k ∧ k ≤ l + M ∧ Deep k ∧ s (Nat.log 2 k) = k := by
      by_contra hcon
      push Not at hcon
      have hle : r * A l ≤ A (l + 1) := by
        rw [A_succ, mul_comm]; exact Nat.mul_le_mul_left _ hr'.le
      have := norm_smul_ser (P := fun k => Deep k ∧ s (Nat.log 2 k) = k) (m := r * A l)
        (q := l + 1 + M) (C := (1 / 2) ^ M)
        (fun k hk hP => by
          rcases le_or_gt k l with hkl | hkl
          · exact smul_α_zero ((A_dvd hkl).mul_left r)
          · exact absurd hP.2 (hcon k hkl (by omega) hP.1))
        (fun i => by
          rw [← pow_add, add_assoc]; exact norm_smul_α hle)
      have hn' : ε ≤ ‖d A n • X s‖ := hn
      rw [hd] at hn'
      unfold X at hn'
      linarith
    obtain ⟨k, hk1, hk2, hdeep, hsk⟩ := hex
    unfold Deep at hdeep
    have hk3 := lt_two_pow_log k
    set j := Nat.log 2 k with hj
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_range,
      Finset.mem_image, Finset.mem_product, Prod.exists]
    rcases le_or_gt j M with hjM | hjM
    · left
      have : 2 ^ (j + 1) ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact h2.trans_le (c_strictMono.monotone (by omega))
    · right
      have hb : b (l + 1) = 2 := b_eq_two (j := j) (by omega) (by omega)
      rw [c_succ, hb] at h2
      have hnl : n = c l := by omega
      refine ⟨k - l, j, ⟨by omega, ?_⟩, ?_⟩
      · have : 2 ^ j ≤ N := by have := le_c l; omega
        have := Nat.le_log_of_pow_le (by norm_num) this
        omega
      · rw [hsk, hnl]; congr 1; omega
  have := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at this
  refine this.trans ((Finset.card_union_le _ _).trans ?_)
  refine add_le_add (by simp) (Finset.card_image_le.trans ?_)
  simp [Finset.card_product]

/-! ### A point outside of `t^s` -/

/-- The point having the digit `1` at all deep odd places. -/
noncomputable def Y : UnitAddCircle := ser fun k => Deep k ∧ Odd k

lemma norm_Y {j l : ℕ} (hl : Even l) (h1 : 2 ^ j + j ≤ l) (h2 : l + 1 < 2 ^ (j + 1)) :
    1 / 4 ≤ ‖A l • Y‖ := by
  have hb : b (l + 1) = 2 := b_eq_two (j := j) (by omega) h2
  have hlog : Nat.log 2 (l + 1) = j := log_eq (by omega) h2
  have hdeep : Deep (l + 1) := by unfold Deep; rw [hlog]; omega
  have hY : Y = ser (fun k => k = l + 1) + ser (fun k => (Deep k ∧ Odd k) ∧ k ≠ l + 1) := by
    refine ser_add (fun k => ?_) (fun k hk hk' => hk'.2 hk)
    constructor
    · intro h
      by_cases hk : k = l + 1
      · exact Or.inl hk
      · exact Or.inr ⟨h, hk⟩
    · rintro (rfl | h)
      · exact ⟨hdeep, hl.add_one⟩
      · exact h.1
  have hone : ser (fun k => k = l + 1) = α (l + 1) := by
    rw [ser_finset {l + 1} (by simp)]; simp
  have hrest : ‖A l • ser (fun k => (Deep k ∧ Odd k) ∧ k ≠ l + 1)‖ ≤ 2 * (1 / 8) := by
    refine norm_smul_ser (q := l + 3) (fun k hk hP => ?_) fun i => ?_
    · rcases le_or_gt k l with hkl | hkl
      · exact smul_α_zero (A_dvd hkl)
      · exfalso
        have : k = l + 2 := by have := hP.2; omega
        subst this
        have h3 := hP.1.2
        rw [Nat.odd_iff] at h3; rw [Nat.even_iff] at hl; omega
    · have := norm_smul_α (m := A l) (p := l) (i := 3 + i) le_rfl
      rw [pow_add, ← add_assoc] at this
      norm_num at this ⊢
      exact this
  rw [hY, hone, smul_add]
  have h3 := norm_sub_norm_le (A l • α (l + 1))
    (-(A l • ser (fun k => (Deep k ∧ Odd k) ∧ k ≠ l + 1)))
  rw [half_α hb, norm_neg, sub_neg_eq_add] at h3
  linarith

lemma Y_not_mem : Y ∉ statChar (d A) := by
  classical
  intro h
  have h0 := h (1 / 4) (by norm_num)
  unfold HasDensityZero at h0
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (h0.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 24 by norm_num)))
  -- use the run between `2 ^ (j + 1)` and `2 ^ (j + 2)`
  obtain ⟨j, hj1, hj2⟩ : ∃ j, N ≤ j ∧ 2 * (j + 1) ≤ 2 ^ j := by
    refine ⟨N + 4, by omega, ?_⟩
    have : ∀ i : ℕ, 2 * (i + 4 + 1) ≤ 2 ^ (i + 4) := by
      intro i
      induction i with
      | zero => norm_num
      | succ i ih => rw [show i + 1 + 4 = (i + 4) + 1 by ring, pow_succ]; omega
    exact this N
  have hp1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  have hp2 : 2 ^ (j + 1 + 1) = 4 * 2 ^ j := by rw [pow_succ, hp1]; ring
  set K := c (2 ^ (j + 1 + 1)) with hK
  have hsub : (((Finset.Ico (2 ^ j + (j + 1)) (2 ^ (j + 1))).image fun i => c (2 * i) :
      Finset ℕ) : Set ℕ) ⊆ {n | 1 / 4 ≤ ‖d A n • Y‖} ∩ Set.Iio K := by
    intro n hn
    simp only [Finset.coe_image, Finset.coe_Ico, Set.mem_image, Set.mem_Ico] at hn
    obtain ⟨i, ⟨hi1, hi2⟩, rfl⟩ := hn
    refine ⟨?_, c_strictMono (by omega)⟩
    change 1 / 4 ≤ ‖d A (c (2 * i)) • Y‖
    rw [d_c]
    exact norm_Y (j := j + 1) (even_two_mul i) (by omega) (by omega)
  have hcard := Set.ncard_le_ncard hsub ((Set.finite_Iio _).subset Set.inter_subset_right)
  rw [Set.ncard_coe_finset, Finset.card_image_of_injective, Nat.card_Ico] at hcard
  · have h1 := le_c (2 ^ (j + 1 + 1))
    have h2 := c_le (2 ^ (j + 1 + 1))
    have h3 : j < 2 ^ j := Nat.lt_two_pow_self
    have h4 := hN K (by omega)
    have hpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    rw [div_lt_iff₀ hpos] at h4
    have h5 : (K : ℝ) ≤ 24 * (({n | 1 / 4 ≤ ‖d A n • Y‖} ∩ Set.Iio K).ncard : ℝ) := by
      exact_mod_cast (by omega)
    linarith
  · intro i i' h
    have := c_strictMono.injective h
    omega

/-! ### Uniformity by Baire's theorem -/

lemma continuous_X : Continuous X := by
  unfold X ser
  refine continuous_tsum (fun k => ?_) summable_half (fun k s => norm_term _ k)
  classical
  have : (fun s : ℕ → ℕ => term (fun k => Deep k ∧ s (Nat.log 2 k) = k) k)
      = (fun v : ℕ => if Deep k ∧ v = k then α k else 0) ∘ fun s => s (Nat.log 2 k) := by
    ext1 s; simp [term]
  rw [this]
  exact continuous_of_discreteTopology.comp (continuous_apply _)

lemma X_split (s s₀ : ℕ → ℕ) (J : ℕ) (hs : ∀ j < J, s j = 0) :
    X (fun j => if j < J then s₀ j else s j) = X (fun j => if j < J then s₀ j else 0) + X s := by
  unfold X
  refine ser_add (fun k => ?_) (fun k hk hk' => ?_)
  · by_cases hj : Nat.log 2 k < J
    · simp only [hj, ite_true, hs _ hj]
      constructor
      · exact Or.inl
      · rintro (h | ⟨h, h'⟩)
        · exact h
        · exact absurd h' h.pos.ne
    · simp only [hj, ite_false]
      constructor
      · exact Or.inr
      · rintro (⟨h, h'⟩ | h)
        · exact absurd h' h.pos.ne
        · exact h
  · by_cases hj : Nat.log 2 k < J
    · exact hk.1.pos.ne ((hs _ hj).symm.trans hk'.2)
    · simp only [hj, ite_false] at hk
      exact hk.1.pos.ne hk.2

lemma uniform {u : ℕ → ℤ} (hu : ∀ s, Tendsto (fun n => u n • X s) atTop (𝓝 0)) {δ : ℝ}
    (hδ : 0 < δ) : ∃ J N : ℕ, ∀ n ≥ N, ∀ s : ℕ → ℕ, (∀ j < J, s j = 0) → ‖u n • X s‖ ≤ δ := by
  let F : ℕ → Set (ℕ → ℕ) := fun N => {s | ∀ n ≥ N, ‖u n • X s‖ ≤ δ / 2}
  have hF : ∀ N, IsClosed (F N) := fun N => by
    have : F N = ⋂ n, ⋂ (_ : n ≥ N), {s | ‖u n • X s‖ ≤ δ / 2} := by
      ext s; simp [F]
    rw [this]
    exact isClosed_iInter fun n => isClosed_iInter fun _ =>
      isClosed_le (continuous_X.const_smul (u n)).norm continuous_const
  have hU : ⋃ N, F N = Set.univ := by
    refine Set.eq_univ_of_forall fun s => Set.mem_iUnion.2 ?_
    have h1 : Tendsto (fun n => ‖u n • X s‖) atTop (𝓝 0) := by simpa using (hu s).norm
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (h1.eventually (gt_mem_nhds (show (0 : ℝ) < δ / 2 by positivity)))
    exact ⟨N, fun n hn => (hN n hn).le⟩
  obtain ⟨N, s₀, hs₀⟩ := nonempty_interior_of_iUnion_of_closed hF hU
  obtain ⟨I, v, hv, hIv⟩ := isOpen_pi_iff.1 isOpen_interior s₀ hs₀
  refine ⟨I.sup id + 1, N, fun n hn s hs => ?_⟩
  set J := I.sup id + 1 with hJ
  have key : ∀ t : ℕ → ℕ, ‖u n • X (fun j => if j < J then s₀ j else t j)‖ ≤ δ / 2 := by
    intro t
    refine interior_subset (hIv ?_) n hn
    intro i hi
    have : i < J := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    simp only [this, ite_true]
    exact (hv i hi).2
  have h1 := key s
  have h2 := key fun _ => 0
  rw [X_split s s₀ J hs, smul_add] at h1
  have h3 := norm_sub_le (u n • X (fun j => if j < J then s₀ j else 0) + u n • X s)
    (u n • X (fun j => if j < J then s₀ j else 0))
  rw [add_sub_cancel_left] at h3
  linarith

/-! ### Elementary inequalities in the circle -/

lemma norm_two_smul {t : UnitAddCircle} (h : ‖t‖ ≤ 1 / 4) : ‖(2 : ℕ) • t‖ = 2 * ‖t‖ := by
  obtain ⟨v, rfl, hv, -⟩ := exists_lift t
  rw [← hv] at h ⊢
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  have : |((2 : ℕ) : ℝ) * v| = 2 * |v| := by rw [abs_mul]; norm_num
  rw [norm_coe_of_le (by rw [this]; linarith), this]

lemma sum_nonneg_le {δ : ℝ} (hδ : δ ≤ 1 / 4) (v : ℕ → ℝ) (F : Finset ℕ) :
    (∀ j ∈ F, 0 ≤ v j) → (∀ j, |v j| ≤ 1 / 2) →
    (∀ G ⊆ F, ‖((∑ j ∈ G, v j : ℝ) : UnitAddCircle)‖ ≤ δ) → ∑ j ∈ F, v j ≤ δ := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro _ _ h
    have := (norm_nonneg _).trans (h ∅ (by simp))
    simpa using this
  | insert a F ha ih =>
    intro h1 h2 h3
    have e1 := ih (fun j hj => h1 j (Finset.mem_insert_of_mem hj)) h2
      (fun G hG => h3 G (hG.trans (Finset.subset_insert _ _)))
    have e2 := h3 {a} (by simp)
    rw [Finset.sum_singleton, norm_coe_of_le (h2 a)] at e2
    have e3 := h3 _ (Finset.Subset.refl _)
    have e4 : 0 ≤ ∑ j ∈ insert a F, v j := Finset.sum_nonneg h1
    have e5 : ∑ j ∈ insert a F, v j ≤ 1 / 2 := by
      rw [Finset.sum_insert ha]; have := le_abs_self (v a); linarith
    rw [norm_coe_of_le (by rwa [abs_of_nonneg e4]), abs_of_nonneg e4] at e3
    exact e3

lemma sum_norm_le {δ : ℝ} (hδ : δ ≤ 1 / 4) (t : ℕ → UnitAddCircle) (F : Finset ℕ)
    (h : ∀ G ⊆ F, ‖∑ j ∈ G, t j‖ ≤ δ) : ∑ j ∈ F, ‖t j‖ ≤ 2 * δ := by
  classical
  choose v hv1 hv2 hv3 using fun j => exists_lift (t j)
  have hc : ∀ G : Finset ℕ, ((∑ j ∈ G, v j : ℝ) : UnitAddCircle) = ∑ j ∈ G, t j := by
    intro G
    induction G using Finset.induction_on with
    | empty => simp
    | insert a G ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AddCircle.coe_add, ih,
        hv1]
  have p1 := sum_nonneg_le hδ v (F.filter fun j => 0 ≤ v j)
    (fun j hj => (Finset.mem_filter.1 hj).2) hv3
    (fun G hG => by rw [hc]; exact h G (hG.trans (Finset.filter_subset _ _)))
  have p2 := sum_nonneg_le hδ (fun j => -v j) (F.filter fun j => ¬ 0 ≤ v j)
    (fun j hj => by have := (Finset.mem_filter.1 hj).2; linarith)
    (fun j => by rw [abs_neg]; exact hv3 j)
    (fun G hG => by
      rw [Finset.sum_neg_distrib, AddCircle.coe_neg, norm_neg, hc]
      exact h G (hG.trans (Finset.filter_subset _ _)))
  have e : ∑ j ∈ F, ‖t j‖ = ∑ j ∈ F, |v j| := Finset.sum_congr rfl fun j _ => (hv2 j).symm
  rw [e, ← Finset.sum_filter_add_sum_filter_not F fun j => 0 ≤ v j]
  have q1 : ∑ j ∈ F.filter (fun j => 0 ≤ v j), |v j| = ∑ j ∈ F.filter (fun j => 0 ≤ v j), v j :=
    Finset.sum_congr rfl fun j hj => abs_of_nonneg (Finset.mem_filter.1 hj).2
  have q2 : ∑ j ∈ F.filter (fun j => ¬ 0 ≤ v j), |v j|
      = ∑ j ∈ F.filter (fun j => ¬ 0 ≤ v j), -v j :=
    Finset.sum_congr rfl fun j hj => abs_of_neg (not_le.1 (Finset.mem_filter.1 hj).2)
  rw [q1, q2]; linarith

/-- Along the deep part of a run the norms `‖w / a_k‖` halve from place to place. -/
lemma run_sum {w : ℤ} {j : ℕ}
    (h : ∀ k, 2 ^ j + j ≤ k → k < 2 ^ (j + 1) → ‖w • α k‖ ≤ 1 / 4) (p : ℕ)
    (hp : 2 ^ j + j + p < 2 ^ (j + 1)) :
    ∑ k ∈ Finset.Ico (2 ^ j + j) (2 ^ j + j + p + 1), ‖w • α k‖ + ‖w • α (2 ^ j + j + p)‖
      = 2 * ‖w • α (2 ^ j + j)‖ := by
  induction p with
  | zero => simp; ring
  | succ p ih =>
    have h1 := ih (by omega)
    rw [Finset.sum_Ico_succ_top (by omega)]
    have hb : b (2 ^ j + j + p + 1) = 2 := b_eq_two (j := j) (by omega) (by omega)
    have h2 := norm_two_smul (h (2 ^ j + j + p + 1) (by omega) (by omega))
    rw [smul_comm, two_smul_α hb] at h2
    rw [← add_assoc] at *
    linarith

lemma run_sum_le {w : ℤ} {j : ℕ}
    (h : ∀ k, 2 ^ j + j ≤ k → k < 2 ^ (j + 1) → ‖w • α k‖ ≤ 1 / 4) :
    ∑ k ∈ Finset.Ico (2 ^ j + j) (2 ^ (j + 1)), ‖w • α k‖ ≤ 2 * ‖w • α (2 ^ j + j)‖ := by
  have hj : j < 2 ^ j := Nat.lt_two_pow_self
  have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  have := run_sum h (2 ^ j - j - 1) (by omega)
  rw [show 2 ^ j + j + (2 ^ j - j - 1) + 1 = 2 ^ (j + 1) by omega] at this
  have h2 := norm_nonneg (w • α (2 ^ j + j + (2 ^ j - j - 1)))
  linarith

/-! ### The conclusion -/

lemma X_single {k : ℕ} (hk : Deep k) :
    X (fun j => if j = Nat.log 2 k then k else 0) = α k := by
  unfold X
  rw [ser_finset {k}]
  · simp
  · intro i
    simp only [Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      split_ifs at h2
      · exact h2.symm
      · exact absurd h2 h1.pos.ne
    · rintro rfl; exact ⟨hk, by simp⟩

lemma log_start (j : ℕ) : Nat.log 2 (2 ^ j + j) = j := by
  have : j < 2 ^ j := Nat.lt_two_pow_self
  exact log_eq (by omega) (by rw [pow_succ]; omega)

lemma X_finset (G : Finset ℕ) :
    X (fun j => if j ∈ G then 2 ^ j + j else 0) = ∑ j ∈ G, α (2 ^ j + j) := by
  classical
  unfold X
  rw [ser_finset (G.image fun j => 2 ^ j + j), Finset.sum_image]
  · intro i _ j _ h
    have := congrArg (Nat.log 2) h
    simpa only [log_start] using this
  · intro k
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      split_ifs at h2 with h
      · exact ⟨_, h, h2⟩
      · exact absurd h2 h1.pos.ne
    · rintro ⟨j, hj, rfl⟩
      rw [log_start]
      exact ⟨by unfold Deep; rw [log_start], by simp [hj]⟩

lemma tail_bound {w : ℤ} {J : ℕ} {δ : ℝ} (hδ : δ ≤ 1 / 4)
    (h : ∀ s : ℕ → ℕ, (∀ j < J, s j = 0) → ‖w • X s‖ ≤ δ) :
    ‖w • ser (fun k => (Deep k ∧ Odd k) ∧ J ≤ Nat.log 2 k)‖ ≤ 4 * δ := by
  classical
  set P : ℕ → Prop := fun k => (Deep k ∧ Odd k) ∧ J ≤ Nat.log 2 k with hP
  have h1 : ∀ k, Deep k → J ≤ Nat.log 2 k → ‖w • α k‖ ≤ δ := by
    intro k hk hJ
    rw [← X_single hk]
    refine h _ fun j hj => ?_
    rw [ite_eq_right (by omega)]
  have h2 : ∀ F : Finset ℕ, (∀ j ∈ F, J ≤ j) → ∑ j ∈ F, ‖w • α (2 ^ j + j)‖ ≤ 2 * δ := by
    intro F hF
    refine sum_norm_le hδ _ F fun G hG => ?_
    rw [← Finset.smul_sum, ← X_finset]
    refine h _ fun j hj => ?_
    rw [ite_eq_right]
    intro hjG
    have := hF j (hG hjG)
    omega
  have h3 : Tendsto (fun K => ∑ k ∈ Finset.range K, w • term P k) atTop (𝓝 (w • ser P)) :=
    ((summable_term P).hasSum.const_smul w).tendsto_sum_nat
  refine le_of_tendsto h3.norm (Eventually.of_forall fun K => ?_)
  have h4 : ‖∑ k ∈ Finset.range K, w • term P k‖
      ≤ ∑ k ∈ (Finset.range K).filter P, ‖w • α k‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold term
    split_ifs <;> simp
  refine h4.trans ?_
  have hmaps : ∀ k ∈ (Finset.range K).filter P, Nat.log 2 k ∈ Finset.Ico J (J + K) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    have := Nat.log_le_self 2 k
    exact Finset.mem_Ico.2 ⟨hk.2.2, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have h5 : ∀ j ∈ Finset.Ico J (J + K),
      ∑ k ∈ ((Finset.range K).filter P).filter (fun k => Nat.log 2 k = j), ‖w • α k‖
        ≤ 2 * ‖w • α (2 ^ j + j)‖ := by
    intro j hj
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => norm_nonneg _)
      (run_sum_le fun k hk1 hk2 => ?_)
    · intro k hk
      simp only [Finset.mem_filter] at hk
      obtain ⟨⟨-, hk1⟩, hk2⟩ := hk
      have hd : Deep k := hk1.1.1
      have hlt := lt_two_pow_log k
      unfold Deep at hd
      rw [hk2] at hd hlt
      exact Finset.mem_Ico.2 ⟨hd, hlt⟩
    · have hlog : Nat.log 2 k = j := log_eq (by omega) hk2
      refine (h1 k (by unfold Deep; rw [hlog]; exact hk1) ?_).trans hδ
      rw [hlog]; exact (Finset.mem_Ico.1 hj).1
  refine (Finset.sum_le_sum h5).trans ?_
  rw [← Finset.mul_sum]
  have := h2 (Finset.Ico J (J + K)) fun j hj => (Finset.mem_Ico.1 hj).1
  linarith

lemma Y_tendsto {u : ℕ → ℤ} (hu : ∀ s, Tendsto (fun n => u n • X s) atTop (𝓝 0)) :
    Tendsto (fun n => u n • Y) atTop (𝓝 0) := by
  classical
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  set δ := min (1 / 4) (ε / 8) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ2 : δ ≤ ε / 8 := min_le_right _ _
  obtain ⟨J, N, hJN⟩ := uniform hu hδ
  set S := (Finset.range (2 ^ J)).filter fun k => Deep k ∧ Odd k with hS
  have hY : Y = ser (fun k => k ∈ S) + ser (fun k => (Deep k ∧ Odd k) ∧ J ≤ Nat.log 2 k) := by
    have hlt : ∀ k, k < 2 ^ J → Deep k → Nat.log 2 k < J := fun k hk hd =>
      Nat.log_lt_of_lt_pow hd.pos.ne' hk
    refine ser_add (fun k => ?_) (fun k hk hk' => ?_)
    · simp only [hS, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro h
        rcases lt_or_ge k (2 ^ J) with hk | hk
        · exact Or.inl ⟨hk, h⟩
        · exact Or.inr ⟨h, Nat.le_log_of_pow_le (by norm_num) hk⟩
      · rintro (h | h)
        · exact h.2
        · exact h.1
    · simp only [hS, Finset.mem_filter, Finset.mem_range] at hk
      have := hlt k hk.1 hk.2.1
      have := hk'.2
      omega
  have hfin : Tendsto (fun n => u n • ser (fun k => k ∈ S)) atTop (𝓝 0) := by
    rw [ser_finset S (fun _ => Iff.rfl)]
    simp only [Finset.smul_sum]
    rw [← Finset.sum_const_zero (s := S)]
    refine tendsto_finsetSum _ fun k hk => ?_
    rw [← X_single (Finset.mem_filter.1 hk).2.1]
    exact hu _
  have hfin' : Tendsto (fun n => ‖u n • ser (fun k => k ∈ S)‖) atTop (𝓝 0) := by
    simpa using hfin.norm
  obtain ⟨N', hN'⟩ := eventually_atTop.1
    (hfin'.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity)))
  refine ⟨max N N', fun n hn => ?_⟩
  have h1 := hN' n (le_of_max_le_right hn)
  have h2 := tail_bound hδ1 (hJN n (le_of_max_le_left hn))
  rw [dist_zero_right, norm_norm, hY, smul_add]
  refine (norm_add_le _ _).trans_lt ?_
  linarith

/-- The answer to Problem 3.25 is negative. -/
theorem solution : ¬ Statement := by
  intro h
  obtain ⟨u, hu⟩ := h A A_arith not_wdd
  refine Y_not_mem ?_
  rw [hu]
  refine Y_tendsto fun s => ?_
  have := X_mem s
  rw [hu] at this
  exact this

end Swarm
