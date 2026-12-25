import Mathlib

namespace Swarm

/-- A permutation `π` of `{0, …, n-1}` avoids the pattern `132`: there are no positions
`i < j < k` with `π i < π k < π j`. -/
def Avoids132 {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ π i < π k ∧ π k < π j

/-- The adjacency constraint: consecutive entries of `π` differ by at most `m`. -/
def AdjBounded {n : ℕ} (m : ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < n), |((π ⟨i + 1, h⟩ : ℕ) : ℤ) - ((π ⟨i, by omega⟩ : ℕ) : ℤ)| ≤ m

/-- `A m n` is the number of permutations of length `n` that avoid `132` and whose consecutive
entries differ by at most `m`. -/
noncomputable def A (m n : ℕ) : ℕ :=
  Nat.card {π : Equiv.Perm (Fin n) // Avoids132 π ∧ AdjBounded m π}

/-- **Conjecture 2 (Monotonic growth constants)** of N. Nadler, *On 132-Avoiding Permutations with
an Adjacency Constraint*, arXiv:2604.22135. For every fixed `m ≥ 1` the limit
`α m = lim_{n → ∞} (A m n) ^ (1 / n)` exists, `1 = α 1 < α 2 < α 3 < ⋯ < 4`, and
`lim_{m → ∞} α m = 4`. -/
def Statement : Prop :=
  ∃ α : ℕ → ℝ,
    (∀ m : ℕ, 1 ≤ m → Filter.Tendsto (fun n : ℕ => (A m n : ℝ) ^ (1 / (n : ℝ)))
      Filter.atTop (nhds (α m))) ∧
    α 1 = 1 ∧
    (∀ m : ℕ, 1 ≤ m → α m < α (m + 1)) ∧
    (∀ m : ℕ, 1 ≤ m → α m < 4) ∧
    Filter.Tendsto α Filter.atTop (nhds 4)

/-- The set of binary trees with `i` nodes. -/
abbrev T (i : ℕ) : Finset (BinaryTree Unit) := BinaryTree.treesOfNumNodesEq i

/-- Number of nodes on the left spine of a binary tree. -/
def spine : BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ l _ => spine l + 1

lemma spine_le (t : BinaryTree Unit) : spine t ≤ t.numNodes := by
  induction t with
  | nil => simp [spine]
  | node _ l r ihl _ => simp only [spine, BinaryTree.numNodes]; omega

lemma spine_le_of_mem {i : ℕ} {t : BinaryTree Unit} (h : t ∈ T i) : spine t ≤ i := by
  have := BinaryTree.mem_treesOfNumNodesEq.1 h
  have := spine_le t
  omega

/-- Number of ways to extend a permutation whose first entry has depth `p` and last entry has
depth `q` below the maximum, by `k` further large entries. -/
def E (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k + 1, p, q => (if q < m then E m k (p + 1) 0 else 0) +
      ∑ i ∈ Finset.range m, if i ≤ k ∧ i + p < m then
        ∑ l ∈ T i, E m (k - i) (spine l) (q + i + 1) else 0
  termination_by k => k
  decreasing_by all_goals omega

lemma E_zero (m p q : ℕ) : E m 0 p q = 1 := by rw [E]

lemma E_succ (m k p q : ℕ) : E m (k + 1) p q = (if q < m then E m k (p + 1) 0 else 0) +
      ∑ i ∈ Finset.range m, if i ≤ k ∧ i + p < m then
        ∑ l ∈ T i, E m (k - i) (spine l) (q + i + 1) else 0 := by rw [E]

lemma E_anti (m k : ℕ) : ∀ p q p' q', p ≤ p' → q ≤ q' → E m k p' q' ≤ E m k p q := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro p q p' q' hp hq
  rcases k with _ | k
  · simp [E_zero]
  rw [E_succ, E_succ]
  refine Nat.add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)
  · split_ifs with h1 h2
    · exact ih k (by omega) _ _ _ _ (by omega) le_rfl
    · omega
    · exact Nat.zero_le _
    · exact le_rfl
  · split_ifs with h1 h2
    · exact Finset.sum_le_sum fun l _ => ih _ (by omega) _ _ _ _ le_rfl (by omega)
    · omega
    · exact Nat.zero_le _
    · exact le_rfl

lemma E_mono_m (m k : ℕ) : ∀ p q, E m k p q ≤ E (m + 1) k p q := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro p q
  rcases k with _ | k
  · simp [E_zero]
  rw [E_succ, E_succ, Finset.sum_range_succ, ← add_assoc]
  refine le_trans (Nat.add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_)) (Nat.le_add_right _ _)
  · split_ifs with h1 h2
    · exact ih k (by omega) _ _
    · omega
    · exact Nat.zero_le _
    · exact le_rfl
  · split_ifs with h1 h2
    · exact Finset.sum_le_sum fun l _ => ih _ (by omega) _ _
    · omega
    · exact Nat.zero_le _
    · exact le_rfl

lemma E_sat (m k : ℕ) : ∀ p q q', m ≤ q → m ≤ q' → E m k p q = E m k p q' := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro p q q' h h'
  rcases k with _ | k
  · simp [E_zero]
  rw [E_succ, E_succ, ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h1
  · exact Finset.sum_congr rfl fun l _ => ih _ (by omega) _ _ _ (by omega) (by omega)
  · rfl

lemma E_le_one (m k : ℕ) : ∀ p q, m ≤ p → E m k p q ≤ 1 := by
  induction k with
  | zero => simp [E_zero]
  | succ k ih =>
    intro p q h
    rw [E_succ, Finset.sum_eq_zero (fun i _ => ite_eq_right (by omega))]
    split_ifs
    · simpa using ih (p + 1) 0 (by omega)
    · simp

lemma nil_mem : BinaryTree.nil ∈ T 0 := by simp

/-- one term of the sum -/
lemma E_ge_block (m k p q i : ℕ) (l : BinaryTree Unit) (hl : l ∈ T i) (hik : i ≤ k)
    (h : i + p < m) : E m (k - i) (spine l) (q + i + 1) ≤ E m (k + 1) p q := by
  rw [E_succ]
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun i => if i ≤ k ∧ i + p < m then
        ∑ l ∈ T i, E m (k - i) (spine l) (q + i + 1) else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega : i < m)))
  simp only [hik, h, and_self, ite_true]
  exact Finset.single_le_sum (f := fun l => E m (k - i) (spine l) (q + i + 1))
    (fun _ _ => Nat.zero_le _) hl

lemma E_ge_one_block (m k p q : ℕ) (h : p < m) : E m k 0 (q + 1) ≤ E m (k + 1) p q := by
  simpa [spine] using E_ge_block m k p q 0 _ nil_mem (Nat.zero_le _) (by omega)

lemma E_ge_app (m k p q : ℕ) (h : q < m) : E m k (p + 1) 0 ≤ E m (k + 1) p q := by
  rw [E_succ, ite_eq_left h]; exact Nat.le_add_right _ _

lemma E_pos (m : ℕ) (hm : 1 ≤ m) (k : ℕ) : ∀ q, 1 ≤ E m k 0 q := by
  induction k with
  | zero => simp [E_zero]
  | succ k ih => exact fun q => (ih (q + 1)).trans (E_ge_one_block m k 0 q (by omega))

/-! ### Generating functions -/

open scoped ENNReal

/-- The generating function of `E`, with values in `[0, ∞]`. -/
noncomputable def H (m : ℕ) (x : ℝ≥0∞) (p q : ℕ) : ℝ≥0∞ := ∑' k, (E m k p q : ℝ≥0∞) * x ^ k

lemma H_anti (m : ℕ) (x : ℝ≥0∞) {p q p' q' : ℕ} (hp : p ≤ p') (hq : q ≤ q') :
    H m x p' q' ≤ H m x p q :=
  tsum_le_tsum fun k => by gcongr; exact E_anti m k _ _ _ _ hp hq

lemma H_sat (m : ℕ) (x : ℝ≥0∞) {p q q' : ℕ} (hq : m ≤ q) (hq' : m ≤ q') :
    H m x p q = H m x p q' :=
  tsum_congr fun k => by rw [E_sat m k p q q' hq hq']

lemma tsum_shift (i : ℕ) (x : ℝ≥0∞) (f : ℕ → ℝ≥0∞) :
    ∑' k, (if i ≤ k then f (k - i) else 0) * x ^ (k + 1) = x ^ (i + 1) * ∑' k, f k * x ^ k := by
  have h := Summable.sum_add_tsum_nat_add' (k := i)
    (f := fun k => (if i ≤ k then f (k - i) else 0) * x ^ (k + 1)) CompleteLattice.summable
  rw [← h, Finset.sum_eq_zero, zero_add, ← ENNReal.tsum_mul_left]
  · refine tsum_congr fun k => ?_
    rw [ite_eq_left (by omega), Nat.add_sub_cancel]
    ring
  · intro j hj
    rw [ite_eq_right (by simpa using hj), zero_mul]

/-- The contribution of blocks with `i + 1` elements. -/
noncomputable def Bl (m : ℕ) (x : ℝ≥0∞) (q i : ℕ) : ℝ≥0∞ :=
  x ^ (i + 1) * ∑ l ∈ T i, H m x (spine l) (q + i + 1)

lemma H_rec (m : ℕ) (x : ℝ≥0∞) (p q : ℕ) : H m x p q =
    1 + (if q < m then x * H m x (p + 1) 0 else 0) +
      ∑ i ∈ Finset.range m, if i + p < m then Bl m x q i else 0 := by
  have h0 : H m x p q = 1 + ∑' k, (E m (k + 1) p q : ℝ≥0∞) * x ^ (k + 1) := by
    rw [H, tsum_eq_zero_add' CompleteLattice.summable]; simp [E_zero]
  have h1 : ∀ k, (E m (k + 1) p q : ℝ≥0∞) * x ^ (k + 1) =
      (if q < m then x * ((E m k (p + 1) 0 : ℝ≥0∞) * x ^ k) else 0) +
      ∑ i ∈ Finset.range m, if i + p < m then
        (if i ≤ k then ∑ l ∈ T i, (E m (k - i) (spine l) (q + i + 1) : ℝ≥0∞) else 0)
          * x ^ (k + 1) else 0 := by
    intro k
    rw [E_succ]
    push_cast
    rw [add_mul, Finset.sum_mul]
    congr 1
    · split_ifs
      · ring
      · simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      by_cases a : i ≤ k <;> by_cases b : i + p < m <;> simp [a, b]
  rw [h0, tsum_congr h1, ENNReal.tsum_add, add_assoc]
  congr 2
  · split_ifs
    · rw [ENNReal.tsum_mul_left, H]
    · simp
  · rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [tsum_shift i x (fun j => ∑ l ∈ T i, (E m j (spine l) (q + i + 1) : ℝ≥0∞)), Bl]
      congr 1
      simp only [Finset.sum_mul]
      rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      rfl
    · simp

lemma Bl_anti (m : ℕ) (x : ℝ≥0∞) {q q' : ℕ} (i : ℕ) (h : q ≤ q') : Bl m x q' i ≤ Bl m x q i := by
  unfold Bl
  gcongr
  exact H_anti m x le_rfl (by omega)

/-- general gain -/
lemma gain_app (m : ℕ) (x g : ℝ≥0∞) (d Q : ℕ) (hQ : Q < m)
    (h : H m x (d + 2) 0 + g ≤ H m x (d + 1) 0) : H m x (d + 1) Q + x * g ≤ H m x d Q := by
  rw [H_rec m x (d + 1) Q, H_rec m x d Q, ite_eq_left hQ, ite_eq_left hQ]
  have h1 : x * H m x (d + 1 + 1) 0 + x * g ≤ x * H m x (d + 1) 0 := by
    rw [← mul_add]; gcongr
  have h2 : (∑ i ∈ Finset.range m, if i + (d + 1) < m then Bl m x Q i else 0) ≤
      ∑ i ∈ Finset.range m, if i + d < m then Bl m x Q i else 0 := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · exact le_rfl
    · omega
    · exact zero_le
    · exact le_rfl
  calc _ = 1 + (x * H m x (d + 1 + 1) 0 + x * g) +
        ∑ i ∈ Finset.range m, (if i + (d + 1) < m then Bl m x Q i else 0) := by ring
    _ ≤ _ := by gcongr

lemma gain_block (m : ℕ) (x : ℝ≥0∞) (d Q : ℕ) (hd : d < m) :
    H m x (d + 1) Q + Bl m x Q (m - 1 - d) ≤ H m x d Q := by
  rw [H_rec m x (d + 1) Q, H_rec m x d Q, add_assoc]
  have h1 : (if Q < m then x * H m x (d + 1 + 1) 0 else 0) ≤
      (if Q < m then x * H m x (d + 1) 0 else 0) := by
    split_ifs
    · gcongr; exact H_anti m x (by omega) le_rfl
    · exact le_rfl
  have h2 : (∑ i ∈ Finset.range m, if i + (d + 1) < m then Bl m x Q i else 0) +
      Bl m x Q (m - 1 - d) ≤ ∑ i ∈ Finset.range m, if i + d < m then Bl m x Q i else 0 := by
    have hmem : m - 1 - d ∈ Finset.range m := Finset.mem_range.2 (by omega)
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ (fun i => if i + d < m then _ else _) hmem,
      ite_eq_right (by omega), ite_eq_left (by omega), zero_add, add_comm]
    gcongr with i hi
    split_ifs
    · exact le_rfl
    · omega
    · exact zero_le
    · exact le_rfl
  gcongr

lemma one_block_eq (m : ℕ) (x : ℝ≥0∞) (Q : ℕ) : Bl m x Q 0 = x * H m x 0 (Q + 1) := by
  simp [Bl, spine]

/-- slack in the first depth survives a run of appended maxima -/
lemma chain_p (m : ℕ) (x : ℝ≥0∞) (hm : 1 ≤ m) : ∀ j, j < m →
    H m x (m - 1 - j + 1) 0 + x ^ (j + 1) * H m x 0 1 ≤ H m x (m - 1 - j) 0 := by
  intro j
  induction j with
  | zero =>
    intro _
    have := gain_block m x (m - 1) 0 (by omega)
    simpa [one_block_eq] using this
  | succ j ih =>
    intro hj
    have h := ih (by omega)
    obtain ⟨d, hd⟩ : ∃ d, d = m - 1 - (j + 1) := ⟨_, rfl⟩
    rw [show m - 1 - j = d + 1 by omega] at h
    rw [← hd, pow_succ', mul_assoc]
    exact gain_app m x _ d 0 (by omega) h

lemma gain_first_small (m : ℕ) (x : ℝ≥0∞) (hx : x ≤ 1) (d Q : ℕ) (hd : d + 1 < m) (hQ : Q < m)
    (hQ1 : 1 ≤ Q) : (1 + x ^ (m + 1)) * H m x (d + 1) Q ≤ H m x d Q := by
  have h := chain_p m x (by omega) (m - 1 - (d + 1)) (by omega)
  rw [show m - 1 - (m - 1 - (d + 1)) = d + 1 by omega] at h
  have h2 := gain_app m x _ d Q hQ h
  refine le_trans ?_ h2
  rw [add_mul, one_mul, ← mul_assoc, ← pow_succ']
  gcongr ?_ + ?_ * ?_
  · exact le_rfl
  · exact pow_le_pow_right_of_le_one' hx (by omega)
  · exact H_anti m x (by omega) hQ1

/-- a tree with short left spine -/
lemma exists_short (i : ℕ) : ∃ t ∈ T i, spine t ≤ 1 := by
  rcases i with _ | i
  · exact ⟨_, nil_mem, by simp [spine]⟩
  · have : (T i).Nonempty := by
      rw [← Finset.card_pos, BinaryTree.treesOfNumNodesEq_card_eq_catalan]
      have := succ_mul_catalan_eq_centralBinom i
      have h2 := Nat.centralBinom_pos i
      rw [← this] at h2
      exact Nat.pos_of_mul_pos_left h2
    obtain ⟨r, hr⟩ := this
    refine ⟨.node () .nil r, ?_, by simp [spine]⟩
    have := BinaryTree.mem_treesOfNumNodesEq.1 hr
    simp [BinaryTree.numNodes, this]

lemma gain_first_large (m : ℕ) (x : ℝ≥0∞) (hx : x ≤ 1) (hm : 2 ≤ m) (d Q : ℕ) (hd : d + 1 < m)
    (hQ : m ≤ Q) : (1 + x ^ (m + 1)) * H m x (d + 1) Q ≤ H m x d Q := by
  refine le_trans ?_ (gain_block m x d Q (by omega))
  rw [add_mul, one_mul]
  gcongr
  obtain ⟨t, ht, hs⟩ := exists_short (m - 1 - d)
  obtain ⟨i, hi⟩ : ∃ i, i = m - 1 - d := ⟨_, rfl⟩
  rw [← hi] at ht ⊢
  have h1 : x * H m x (d + 1) Q ≤ H m x (spine t) (Q + i + 1) := by
    refine le_trans ?_ (H_anti m x hs le_rfl)
    have h3 : Bl m x (Q + i + 1) 0 ≤ H m x 1 (Q + i + 1) := by
      rw [H_rec m x 1]
      refine le_trans ?_ le_add_self
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun j => if j + 1 < m then Bl m x (Q + i + 1) j else 0)
        (fun _ _ => zero_le) (Finset.mem_range.2 (by omega : 0 < m)))
      simp only [show 0 + 1 < m by omega, ite_true]
      exact le_rfl
    refine le_trans ?_ h3
    rw [one_block_eq, H_sat m x (q := Q + i + 1 + 1) (q' := Q) (by omega) hQ]
    gcongr
    exact H_anti m x (by omega) le_rfl
  calc x ^ (m + 1) * H m x (d + 1) Q ≤ x ^ (i + 2) * H m x (d + 1) Q := by
        gcongr ?_ * _
        exact pow_le_pow_right_of_le_one' hx (by omega)
    _ = x ^ (i + 1) * (x * H m x (d + 1) Q) := by ring
    _ ≤ x ^ (i + 1) * H m x (spine t) (Q + i + 1) := by gcongr
    _ ≤ Bl m x Q i := by
        unfold Bl
        gcongr
        exact Finset.single_le_sum (f := fun l => H m x (spine l) (Q + i + 1))
          (fun _ _ => zero_le) ht

lemma gain_first (m : ℕ) (x : ℝ≥0∞) (hx : x ≤ 1) (d Q : ℕ) (hd : d + 1 < m)
    (hQ1 : 1 ≤ Q) : (1 + x ^ (m + 1)) * H m x (d + 1) Q ≤ H m x d Q := by
  rcases lt_or_ge Q m with h | h
  · exact gain_first_small m x hx d Q hd h hQ1
  · exact gain_first_large m x hx (by omega) d Q hd h

/-- slack in the last depth -/
lemma gain_q_step (m : ℕ) (x g : ℝ≥0∞) (P Q : ℕ) (hP : P < m)
    (h : H m x 0 (Q + 2) + g ≤ H m x 0 (Q + 1)) : H m x P (Q + 1) + x * g ≤ H m x P Q := by
  rw [H_rec m x P (Q + 1), H_rec m x P Q]
  have h1 : (if Q + 1 < m then x * H m x (P + 1) 0 else 0) ≤
      (if Q < m then x * H m x (P + 1) 0 else 0) := by
    split_ifs
    · exact le_rfl
    · omega
    · exact zero_le
    · exact le_rfl
  have hmem : 0 ∈ Finset.range m := Finset.mem_range.2 (by omega)
  have h2 : (∑ i ∈ Finset.range m, if i + P < m then Bl m x (Q + 1) i else 0) + x * g ≤
      ∑ i ∈ Finset.range m, if i + P < m then Bl m x Q i else 0 := by
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ (fun i => if i + P < m then Bl m x Q i else _) hmem,
      ite_eq_left (by omega), ite_eq_left (by omega), one_block_eq, one_block_eq, add_right_comm, ← mul_add]
    gcongr with i hi
    split_ifs
    · exact Bl_anti m x i (by omega)
    · exact le_rfl
  rw [add_assoc]
  gcongr

lemma gain_q_base (m : ℕ) (x : ℝ≥0∞) (P : ℕ) (hm : 1 ≤ m) :
    H m x P m + x * H m x (P + 1) 0 ≤ H m x P (m - 1) := by
  rw [H_rec m x P m, H_rec m x P (m - 1), ite_eq_right (by omega), ite_eq_left (by omega)]
  have h2 : (∑ i ∈ Finset.range m, if i + P < m then Bl m x m i else 0) ≤
      ∑ i ∈ Finset.range m, if i + P < m then Bl m x (m - 1) i else 0 := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · exact Bl_anti m x i (by omega)
    · exact le_rfl
  calc _ = 1 + x * H m x (P + 1) 0 + ∑ i ∈ Finset.range m, (if i + P < m then Bl m x m i else 0) := by
        ring
    _ ≤ _ := by gcongr

lemma chain_q (m : ℕ) (x : ℝ≥0∞) (hm : 1 ≤ m) : ∀ j, j < m →
    H m x 0 (m - 1 - j + 1) + x ^ (j + 1) * H m x 1 0 ≤ H m x 0 (m - 1 - j) := by
  intro j
  induction j with
  | zero =>
    intro _
    have := gain_q_base m x 0 hm
    simpa [Nat.sub_add_cancel hm] using this
  | succ j ih =>
    intro hj
    have h := ih (by omega)
    obtain ⟨d, hd⟩ : ∃ d, d = m - 1 - (j + 1) := ⟨_, rfl⟩
    rw [show m - 1 - j = d + 1 by omega] at h
    rw [← hd, pow_succ', mul_assoc]
    exact gain_q_step m x _ 0 d (by omega) h

lemma gain_last (m : ℕ) (x : ℝ≥0∞) (hx : x ≤ 1) (P : ℕ) (hP : P < m) (hP1 : 1 ≤ P) :
    (1 + x ^ (m + 1)) * H m x P 1 ≤ H m x P 0 := by
  have h := chain_q m x (by omega) (m - 1 - 1) (by omega)
  rw [show m - 1 - (m - 1 - 1) = 1 by omega] at h
  have h2 := gain_q_step m x _ P 0 hP h
  refine le_trans ?_ h2
  rw [add_mul, one_mul, ← mul_assoc, ← pow_succ']
  gcongr ?_ + ?_ * ?_
  · exact le_rfl
  · exact pow_le_pow_right_of_le_one' hx (by omega)
  · exact H_anti m x hP1 (by omega)

/-- The comparison between the bounds `m` and `m + 1`. -/
lemma compare (m : ℕ) (x y : ℝ≥0∞) (hx : x ≤ 1) (hy : y ≤ 1)
    (hxy : ∀ i < m, y ^ (i + 1) ≤ (1 + x ^ (m + 2)) * x ^ (i + 1)) (k : ℕ) :
    ∀ p q, p < m → (E m k p q : ℝ≥0∞) * y ^ k ≤ H (m + 1) x (p + 1) (q + 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro p q hp
  rcases k with _ | k
  · rw [H_rec, E_zero, add_assoc]; simp
  have hbl : ∀ i ∈ Finset.range m, (if i ≤ k ∧ i + p < m then
        ∑ l ∈ T i, (E m (k - i) (spine l) (q + i + 1) : ℝ≥0∞) else 0) * y ^ (k + 1) ≤
      if i + (p + 1) < m + 1 then Bl (m + 1) x (q + 1) i else 0 := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    split_ifs with h1 h2
    · unfold Bl
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun l hl => ?_
      have hs := spine_le_of_mem hl
      calc (E m (k - i) (spine l) (q + i + 1) : ℝ≥0∞) * y ^ (k + 1)
          = y ^ (i + 1) * ((E m (k - i) (spine l) (q + i + 1) : ℝ≥0∞) * y ^ (k - i)) := by
            rw [show k + 1 = (i + 1) + (k - i) by omega, pow_add]; ring
        _ ≤ ((1 + x ^ (m + 2)) * x ^ (i + 1)) * H (m + 1) x (spine l + 1) (q + i + 1 + 1) := by
            gcongr
            · exact hxy i hi
            · exact ih _ (by omega) _ _ (by omega)
        _ = x ^ (i + 1) * ((1 + x ^ (m + 1 + 1)) * H (m + 1) x (spine l + 1) (q + i + 1 + 1)) := by
            ring
        _ ≤ x ^ (i + 1) * H (m + 1) x (spine l) (q + i + 1 + 1) := by
            gcongr
            exact gain_first (m + 1) x hx _ _ (by omega) (by omega)
        _ = _ := by rw [show q + i + 1 + 1 = q + 1 + i + 1 by ring]
    · omega
    · simp
    · simp
  rw [H_rec, E_succ, Finset.sum_range_succ, ← add_assoc]
  push_cast
  rw [add_mul, Finset.sum_mul]
  refine le_trans (add_le_add ?_ (Finset.sum_le_sum hbl)) le_self_add
  split_ifs with h1 h2
  · rcases Nat.lt_or_ge (p + 1) m with h3 | h3
    · refine le_trans ?_ le_add_self
      calc (E m k (p + 1) 0 : ℝ≥0∞) * y ^ (k + 1) = y ^ (0 + 1) * ((E m k (p + 1) 0 : ℝ≥0∞) * y ^ k) := by
            ring
        _ ≤ ((1 + x ^ (m + 2)) * x ^ (0 + 1)) * H (m + 1) x (p + 1 + 1) (0 + 1) := by
            gcongr
            · exact hxy 0 (by omega)
            · exact ih _ (by omega) _ _ h3
        _ = x * ((1 + x ^ (m + 1 + 1)) * H (m + 1) x (p + 1 + 1) 1) := by ring
        _ ≤ _ := by
            gcongr
            exact gain_last (m + 1) x hx _ (by omega) (by omega)
    · refine le_trans ?_ le_self_add
      have : (E m k (p + 1) 0 : ℝ≥0∞) ≤ 1 := by exact_mod_cast E_le_one m k (p + 1) 0 h3
      calc _ ≤ (1 : ℝ≥0∞) * 1 := by gcongr; exact pow_le_one' hy _
        _ = 1 := by simp
  · omega
  · simp
  · simp

/-! ### Quasi-monotonicity, submultiplicativity -/

/-- A constant bounding the number of blocks. -/
def C0 (m : ℕ) : ℕ := 1 + ∑ i ∈ Finset.range m, (T i).card

lemma E00_ge (m k : ℕ) (hm : 2 ≤ m) : max (E m k 0 1) (E m k 1 0) ≤ E m (k + 1) 0 0 :=
  max_le (E_ge_one_block m k 0 0 (by omega)) (E_ge_app m k 0 0 (by omega))

lemma S_mono (m : ℕ) (hm : 2 ≤ m) : Monotone fun k => max (E m k 0 1) (E m k 1 0) := by
  refine monotone_nat_of_le_succ fun k => max_le ?_ ?_
  · exact le_trans (E_ge_one_block m k 1 0 (by omega)) (le_max_right _ _)
  · exact le_trans (E_ge_app m k 0 1 (by omega)) (le_max_left _ _)

lemma E00_le (m k : ℕ) (hm : 2 ≤ m) :
    E m (k + 1) 0 0 ≤ C0 m * max (E m k 0 1) (E m k 1 0) := by
  rw [E_succ, C0, add_mul, one_mul, Finset.sum_mul, ite_eq_left (by omega)]
  refine Nat.add_le_add (le_max_right _ _) (Finset.sum_le_sum fun i _ => ?_)
  split_ifs with h
  · rw [← smul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun l _ => ?_
    refine le_trans (E_anti m _ 0 1 _ _ (Nat.zero_le _) (by omega)) ?_
    exact le_trans (le_max_left _ (E m (k - i) 1 0)) (S_mono m hm (Nat.sub_le k i))
  · exact Nat.zero_le _

lemma E00_quasi (m : ℕ) (hm : 2 ≤ m) {k k' : ℕ} (h : k ≤ k') :
    E m k 0 0 ≤ C0 m * E m k' 0 0 := by
  rcases k with _ | k
  · rw [E_zero]
    exact Nat.mul_pos (by unfold C0; omega) (E_pos m (by omega) k' 0)
  · obtain ⟨j, rfl⟩ : ∃ j, k' = j + 1 := ⟨k' - 1, by omega⟩
    refine (E00_le m k hm).trans (Nat.mul_le_mul_left _ ?_)
    exact (S_mono m hm (by omega : k ≤ j)).trans (E00_ge m j hm)

/-- Sum of `E` over a window of length `m` ending at `n`. -/
def Win (m n p q : ℕ) : ℕ := ∑ j ∈ Finset.range m, if j ≤ n then E m (n - j) p q else 0

lemma Win_le (m n : ℕ) (hm : 2 ≤ m) : Win m n 0 0 ≤ m * (C0 m * E m n 0 0) := by
  have := Finset.sum_le_card_nsmul (Finset.range m)
    (fun j => if j ≤ n then E m (n - j) 0 0 else 0) (C0 m * E m n 0 0) (fun j _ => by
      split_ifs
      · exact E00_quasi m hm (Nat.sub_le _ _)
      · exact Nat.zero_le _)
  simpa [Win] using this

lemma Win_succ (m n p q : ℕ) : Win m (n + 1) p q = (if n + 1 < m then 1 else 0) +
    (if q < m then Win m n (p + 1) 0 else 0) +
    ∑ i ∈ Finset.range m, if i ≤ n ∧ i + p < m then
      ∑ l ∈ T i, Win m (n - i) (spine l) (q + i + 1) else 0 := by
  have h1 : ∀ j ∈ Finset.range m, (if j ≤ n + 1 then E m (n + 1 - j) p q else 0) =
      (if j = n + 1 then 1 else 0) +
      (if q < m then (if j ≤ n then E m (n - j) (p + 1) 0 else 0) else 0) +
      ∑ i ∈ Finset.range m, if i ≤ n ∧ i + p < m then
        ∑ l ∈ T i, (if j ≤ n - i then E m (n - i - j) (spine l) (q + i + 1) else 0) else 0 := by
    intro j _
    rcases lt_trichotomy j (n + 1) with h | h | h
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), show n + 1 - j = (n - j) + 1 by omega, E_succ,
        zero_add, ite_eq_left (by omega : j ≤ n)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases a : i + p < m
      · by_cases b : i ≤ n - j
        · rw [ite_eq_left ⟨b, a⟩, ite_eq_left ⟨by omega, a⟩]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [ite_eq_left (by omega), show n - j - i = n - i - j by omega]
        · rw [ite_eq_right (by tauto)]
          symm
          split_ifs <;> first | (exfalso; omega) | simp
      · rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]
    · subst h
      rw [ite_eq_left le_rfl, ite_eq_left rfl, Nat.sub_self, E_zero, ite_eq_right (by omega : ¬ n + 1 ≤ n),
        Finset.sum_eq_zero]
      · simp
      · intro i _
        split_ifs <;> first | (exfalso; omega) | simp
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega : ¬ j ≤ n),
        Finset.sum_eq_zero]
      · simp
      · intro i _
        split_ifs <;> first | (exfalso; omega) | simp
  rw [Win, Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · simp
    · split_ifs
      · rfl
      · simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [Finset.sum_comm]; rfl
    · simp

lemma E_submul (m k : ℕ) (hm : 2 ≤ m) (n : ℕ) : ∀ p q,
    E m (n + k) p q ≤ C0 m * C0 m * E m k 0 0 * Win m n p q := by
  have hC : 1 ≤ C0 m := by unfold C0; omega
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p q
  rcases n with _ | n
  · have h1 : 1 ≤ Win m 0 p q := by
      unfold Win
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => if j ≤ 0 then E m (0 - j) p q else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega : 0 < m)))
      simp [E_zero]
    rw [zero_add]
    calc E m k p q ≤ E m k 0 0 := E_anti m k _ _ _ _ (Nat.zero_le _) (Nat.zero_le _)
      _ = 1 * 1 * E m k 0 0 * 1 := by ring
      _ ≤ _ := by gcongr
  rw [show n + 1 + k = (n + k) + 1 by ring, E_succ, Win_succ, mul_add, mul_add, Finset.mul_sum]
  have hA : (if q < m then E m (n + k) (p + 1) 0 else 0) ≤
      C0 m * C0 m * E m k 0 0 * (if q < m then Win m n (p + 1) 0 else 0) := by
    split_ifs
    · exact ih n (by omega) _ _
    · simp
  have hB : ∀ i ∈ Finset.range m, (if i ≤ n + k ∧ i + p < m then
        ∑ l ∈ T i, E m (n + k - i) (spine l) (q + i + 1) else 0) ≤
      (if n + 1 < m then (T i).card * (C0 m * E m k 0 0) else 0) +
      C0 m * C0 m * E m k 0 0 * (if i ≤ n ∧ i + p < m then
        ∑ l ∈ T i, Win m (n - i) (spine l) (q + i + 1) else 0) := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    by_cases a : i ≤ n + k ∧ i + p < m
    · rw [ite_eq_left a]
      by_cases b : i ≤ n
      · rw [ite_eq_left (⟨b, a.2⟩ : i ≤ n ∧ i + p < m), Finset.mul_sum]
        refine le_trans (Finset.sum_le_sum fun l _ => ?_) (Nat.le_add_left _ _)
        rw [show n + k - i = (n - i) + k by omega]
        exact ih _ (by omega) _ _
      · rw [ite_eq_left (by omega)]
        refine le_trans ?_ (Nat.le_add_right _ _)
        rw [← smul_eq_mul]
        refine Finset.sum_le_card_nsmul _ _ _ fun l _ => ?_
        exact (E_anti m _ 0 0 _ _ (Nat.zero_le _) (Nat.zero_le _)).trans
          (E00_quasi m hm (by omega))
    · rw [ite_eq_right a]; exact Nat.zero_le _
  have hC2 : (∑ i ∈ Finset.range m, if n + 1 < m then (T i).card * (C0 m * E m k 0 0) else 0) ≤
      C0 m * C0 m * E m k 0 0 * (if n + 1 < m then 1 else 0) := by
    split_ifs
    · rw [← Finset.sum_mul, mul_one, mul_assoc]
      exact Nat.mul_le_mul_right _ (by unfold C0; omega)
    · simp
  have h3 := Finset.sum_le_sum hB
  rw [Finset.sum_add_distrib] at h3
  omega

/-- The constant of submultiplicativity. -/
def K (m : ℕ) : ℕ := C0 m * C0 m * (m * C0 m)

lemma K_pos (m : ℕ) (hm : 2 ≤ m) : 1 ≤ K m := by
  unfold K
  have : 0 < C0 m := by unfold C0; omega
  have : 0 < m := by omega
  exact Nat.succ_le_of_lt (by positivity)

lemma E00_submul (m : ℕ) (hm : 2 ≤ m) (n k : ℕ) :
    E m (n + k) 0 0 ≤ K m * (E m n 0 0 * E m k 0 0) := by
  refine (E_submul m k hm n 0 0).trans ((Nat.mul_le_mul_left _ (Win_le m n hm)).trans (le_of_eq ?_))
  unfold K; ring

open Filter Topology

lemma exists_lim (m : ℕ) (hm : 2 ≤ m) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => Real.log (E m n 0 0) / n) atTop (𝓝 L) := by
  have hE : ∀ n, (1 : ℝ) ≤ E m n 0 0 := fun n => by exact_mod_cast E_pos m (by omega) n 0
  have hK : (1 : ℝ) ≤ K m := by exact_mod_cast K_pos m hm
  have hs : Subadditive fun n => Real.log (K m * E m n 0 0) := by
    intro a b
    have ha := hE a
    have hb := hE b
    rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by have := hE (a + b); positivity) ?_
    have h := E00_submul m hm a b
    have h' : (E m (a + b) 0 0 : ℝ) ≤ K m * (E m a 0 0 * E m b 0 0) := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_left h' (by positivity : (0 : ℝ) ≤ K m)]
  have hbdd : BddBelow (Set.range fun n : ℕ => Real.log (K m * E m n 0 0) / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hK (hE n))) (Nat.cast_nonneg n)
  refine ⟨hs.lim, ?_⟩
  have h1 := hs.tendsto_lim hbdd
  have h2 : Tendsto (fun n : ℕ => Real.log (K m) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h3 := h1.sub h2
  rw [sub_zero] at h3
  refine h3.congr fun n => ?_
  have := hE n
  rw [Real.log_mul (by positivity) (by positivity)]
  ring

/-! ### Consequences for the limits -/

/-- `L` is the logarithm of the growth constant for the bound `m`. -/
def IsL (m : ℕ) (L : ℝ) : Prop :=
  Tendsto (fun n : ℕ => Real.log (E m n 0 0) / n) atTop (𝓝 L)

lemma one_le_E (m : ℕ) (hm : 1 ≤ m) (n : ℕ) : (1 : ℝ) ≤ E m n 0 0 := by
  exact_mod_cast E_pos m hm n 0

lemma IsL.nonneg {m : ℕ} {L : ℝ} (hm : 1 ≤ m) (h : IsL m L) : 0 ≤ L :=
  ge_of_tendsto' h fun n => div_nonneg (Real.log_nonneg (one_le_E m hm n)) (Nat.cast_nonneg n)

lemma IsL.mono {m : ℕ} {L L' : ℝ} (hm : 1 ≤ m) (h : IsL m L) (h' : IsL (m + 1) L') : L ≤ L' := by
  refine le_of_tendsto_of_tendsto' h h' fun n => ?_
  have h1 := one_le_E m hm n
  have h2 : (E m n 0 0 : ℝ) ≤ E (m + 1) n 0 0 := by exact_mod_cast E_mono_m m n 0 0
  exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) h2) (Nat.cast_nonneg n)

/-- upper bound -/
lemma IsL.le_of_bound {m : ℕ} {L : ℝ} (hm : 1 ≤ m) (h : IsL m L) (c B : ℝ) (hB : 0 < B)
    (hb : ∀ n : ℕ, (E m n 0 0 : ℝ) ≤ B * Real.exp (n * c)) : L ≤ c := by
  have h1 : Tendsto (fun n : ℕ => Real.log B / n + c) atTop (𝓝 (0 + c)) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).add_const c
  rw [zero_add] at h1
  refine le_of_tendsto_of_tendsto h h1 ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := Real.log_le_log (by linarith [one_le_E m hm n]) (hb n)
  rw [Real.log_mul hB.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
  rw [div_add' _ _ _ hn'.ne']
  exact div_le_div_of_nonneg_right (by linarith) hn'.le

/-- lower bound along multiples of `k` -/
lemma IsL.ge_of_bound {m k c : ℕ} {L : ℝ} (h : IsL m L) (hk : 0 < k) (hc : 0 < c)
    (hb : ∀ j : ℕ, c ^ j ≤ E m (k * j) 0 0) : Real.log c / k ≤ L := by
  have h1 : Tendsto (fun j : ℕ => k * j) atTop atTop :=
    tendsto_id.const_mul_atTop' hk
  have h2 := h.comp h1
  refine ge_of_tendsto h2 ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h3 : ((c : ℝ)) ^ j ≤ E m (k * j) 0 0 := by exact_mod_cast hb j
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_pow] at h4
  simp only [Function.comp]
  rw [div_le_div_iff₀ hk' (by push_cast; positivity)]
  push_cast
  nlinarith

/-- blocks of a fixed size -/
lemma E_blocks (k m : ℕ) (hm : 2 * (k + 1) ≤ m) (j : ℕ) : ∀ p q, p ≤ k →
    (catalan k) ^ j ≤ E m ((k + 1) * j) p q := by
  induction j with
  | zero => simp [E_zero]
  | succ j ih =>
    intro p q hp
    rw [show (k + 1) * (j + 1) = ((k + 1) * j + k) + 1 by ring, E_succ]
    refine le_trans ?_ (Nat.le_add_left _ _)
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun i => if i ≤ (k + 1) * j + k ∧ i + p < m then
        ∑ l ∈ T i, E m ((k + 1) * j + k - i) (spine l) (q + i + 1) else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega : k < m)))
    rw [ite_eq_left ⟨Nat.le_add_left _ _, by omega⟩, Nat.add_sub_cancel, pow_succ', ← smul_eq_mul,
      ← BinaryTree.treesOfNumNodesEq_card_eq_catalan]
    refine Finset.card_nsmul_le_sum _ _ _ fun l hl => ?_
    rw [BinaryTree.treesOfNumNodesEq_card_eq_catalan]
    exact ih _ _ (spine_le_of_mem hl)

lemma E_two (j : ℕ) : 2 ^ j ≤ E 2 (3 * j) 0 0 := by
  have key : ∀ j q, 2 ≤ q → 2 ^ j ≤ E 2 (3 * j) 0 q := by
    intro j
    induction j with
    | zero => simp [E_zero]
    | succ j ih =>
      intro q hq
      have s0 : ∀ k q, E 2 k 0 (q + 1) ≤ E 2 (k + 1) 0 q := fun k q =>
        E_ge_one_block 2 k 0 q (by omega)
      have h1 := s0 (3 * j) (q + 1 + 1)
      have h2 := s0 (3 * j + 1) (q + 1)
      have h3 := ih (q + 1 + 1 + 1) (by omega)
      have hm : (BinaryTree.node () .nil .nil) ∈ T 1 := by simp [BinaryTree.numNodes]
      have h2' : E 2 (3 * j + 1) 0 (q + 1 + 1) ≤ E 2 (3 * j + 2) 0 (q + 1) := h2
      have h5 := E_ge_one_block 2 (3 * j) 1 (q + 1 + 1) (by omega)
      -- both first letters contribute
      rw [show 3 * (j + 1) = (3 * j + 2) + 1 by ring, E_succ, Finset.sum_range_succ,
        Finset.sum_range_one, ite_eq_left (by omega : 0 ≤ 3 * j + 2 ∧ 0 + 0 < 2),
        ite_eq_left (by omega : 1 ≤ 3 * j + 2 ∧ 1 + 0 < 2)]
      have e0 : (E 2 (3 * j + 2) 0 (q + 1)) ≤
          ∑ l ∈ T 0, E 2 (3 * j + 2 - 0) (spine l) (q + 0 + 1) := by
        simp [spine]
      have e1 : (E 2 (3 * j + 1) 1 (q + 1 + 1)) ≤
          ∑ l ∈ T 1, E 2 (3 * j + 2 - 1) (spine l) (q + 1 + 1) := by
        have := Finset.single_le_sum (f := fun l => E 2 (3 * j + 2 - 1) (spine l) (q + 1 + 1))
          (fun _ _ => Nat.zero_le _) hm
        simpa [spine] using this
      rw [pow_succ]
      omega
  exact (key j 2 le_rfl).trans (E_anti 2 _ _ _ _ _ le_rfl (by omega))

lemma IsL.two_pos {L : ℝ} (h : IsL 2 L) : 0 < L := by
  have h1 := h.ge_of_bound (k := 3) (c := 2) (by omega) (by omega) E_two
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine lt_of_lt_of_le ?_ h1
  push_cast
  positivity

/-- finiteness of the generating function inside the disc of convergence -/
lemma IsL.H_lt_top {m : ℕ} {L x : ℝ} (hm : 1 ≤ m) (h : IsL m L) (hx0 : 0 < x)
    (hx : x < Real.exp (-L)) : H m (ENNReal.ofReal x) 0 0 < ⊤ := by
  have hlog : Real.log x < -L := (Real.log_lt_iff_lt_exp hx0).2 hx
  obtain ⟨c, hc1, hc2⟩ : ∃ c, L < c ∧ c < - Real.log x := exists_between (by linarith)
  have hev := h.eventually (gt_mem_nhds hc1)
  have hr : Real.exp c * x < 1 := by
    have : Real.exp c * x = Real.exp (c + Real.log x) := by
      rw [Real.exp_add, Real.exp_log hx0]
    rw [this, Real.exp_lt_one_iff]; linarith
  have hsum : Summable fun n : ℕ => (E m n 0 0 : ℝ) * x ^ n := by
    refine Summable.of_norm_bounded_eventually_nat
      (summable_geometric_of_lt_one (by positivity) hr) ?_
    filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hE := one_le_E m hm n
    rw [Real.norm_of_nonneg (by positivity), mul_pow]
    gcongr
    have h5 : Real.log (E m n 0 0) < c * n := (div_lt_iff₀ hn').1 hn
    rw [← Real.exp_nat_mul, mul_comm (n : ℝ)]
    exact ((Real.log_lt_iff_lt_exp (by linarith)).1 h5).le
  have : H m (ENNReal.ofReal x) 0 0 = ENNReal.ofReal (∑' n : ℕ, (E m n 0 0 : ℝ) * x ^ n) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum, H]
    refine tsum_congr fun n => ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow hx0.le]
  rw [this]
  exact ENNReal.ofReal_lt_top

lemma strict (m : ℕ) (hm : 1 ≤ m) {L L' : ℝ} (h : IsL m L) (h' : IsL (m + 1) L') (hL' : 0 < L') :
    L < L' := by
  set a := Real.exp (-L') with ha
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a < 1 := by rw [ha, Real.exp_lt_one_iff]; linarith
  -- choice of ε
  have c1 : Tendsto (fun e : ℝ => (1 + e) ^ m) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous fun e : ℝ => (1 + e) ^ m := by fun_prop
    have h := this.tendsto 0
    simp only [add_zero, one_pow] at h
    exact h.mono_left nhdsWithin_le_nhds
  have c2 : Tendsto (fun e : ℝ => a * (1 + e)) (𝓝[>] 0) (𝓝 a) := by
    have : Continuous fun e : ℝ => a * (1 + e) := by fun_prop
    have h := this.tendsto 0
    simp only [add_zero, mul_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hd : (1 : ℝ) < 1 + (a / 2) ^ (m + 2) := by have : 0 < (a / 2) ^ (m + 2) := by positivity
                                                  linarith
  obtain ⟨e, ⟨he1, he2⟩, he3, he4⟩ := ((c1.eventually (gt_mem_nhds hd)).and
    (c2.eventually (gt_mem_nhds ha1))).and
    (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)) |>.exists
  have hlt : max (a / (1 + e)) (a / 2) < a :=
    max_lt (div_lt_self ha0 (by linarith)) (by linarith)
  obtain ⟨x, hx1, hx2⟩ := exists_between hlt
  have hx3 : a / 2 < x := (le_max_right _ _).trans_lt hx1
  have hx0 : 0 < x := by linarith [half_pos ha0]
  have hx4 : a < x * (1 + e) := (div_lt_iff₀ (by linarith)).1 ((le_max_left _ _).trans_lt hx1)
  set y := x * (1 + e) with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 := by
    have : y ≤ a * (1 + e) := by rw [hy]; gcongr
    linarith
  have hfin := h'.H_lt_top (by omega) hx0 hx2
  have hcmp := compare m (ENNReal.ofReal x) (ENNReal.ofReal y)
    (ENNReal.ofReal_le_one.2 (by linarith)) (ENNReal.ofReal_le_one.2 hy1) (by
      intro i hi
      rw [← ENNReal.ofReal_pow hy0.le, ← ENNReal.ofReal_pow hx0.le, ← ENNReal.ofReal_pow hx0.le,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hy, mul_pow, mul_comm]
      gcongr
      calc (1 + e) ^ (i + 1) ≤ (1 + e) ^ m := pow_le_pow_right₀ (by linarith) (by omega)
        _ ≤ 1 + (a / 2) ^ (m + 2) := he1.le
        _ ≤ _ := by gcongr)
  set B := (H (m + 1) (ENNReal.ofReal x) 0 0).toReal
  have hb : ∀ n : ℕ, (E m n 0 0 : ℝ) * y ^ n ≤ B := by
    intro n
    have h1 := (hcmp n 0 0 (by omega)).trans (H_anti (m + 1) _ (Nat.zero_le _) (Nat.zero_le _))
    have h2 := ENNReal.toReal_mono hfin.ne h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hy0.le] at h2
  have hB : 0 < B := by
    have h1 := hb 0
    rw [E_zero] at h1
    norm_num at h1
    linarith
  have h1 : L ≤ - Real.log y := by
    refine h.le_of_bound hm _ B hB fun n => ?_
    rw [mul_neg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hy0, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    exact hb n
  have h2 : -L' < Real.log y := (Real.lt_log_iff_exp_lt hy0).2 hx4
  linarith

lemma E_one_le (k : ℕ) : E 1 k 0 0 ≤ 2 := by
  have h1 : ∀ k q, 1 ≤ q → E 1 k 0 q ≤ 1 := by
    intro k
    induction k with
    | zero => simp [E_zero]
    | succ k ih =>
      intro q hq
      rw [E_succ, ite_eq_right (by omega)]
      simpa [spine] using ih (q + 1) (by omega)
  rcases k with _ | k
  · simp [E_zero]
  · rw [E_succ, ite_eq_left (by omega)]
    have := h1 k 1 le_rfl
    have := E_le_one 1 k 1 0 le_rfl
    simp [spine]
    omega

lemma isL_one : IsL 1 0 := by
  have h1 : Tendsto (fun n : ℕ => Real.log 2 / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  refine squeeze_zero (fun n => div_nonneg (Real.log_nonneg (one_le_E 1 le_rfl n)) (Nat.cast_nonneg n))
    (fun n => ?_) h1
  have h2 : (E 1 n 0 0 : ℝ) ≤ 2 := by exact_mod_cast E_one_le n
  exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith [one_le_E 1 le_rfl n]) h2)
    (Nat.cast_nonneg n)

/-- Exponential lower bound for the Catalan numbers. -/
lemma exists_catalan (c : ℝ) (hc : c < Real.log 4) :
    ∃ k : ℕ, c < Real.log (catalan k) / ((k + 1 : ℕ) : ℝ) := by
  by_contra! hcon
  have hcat : ∀ k : ℕ, (4 : ℝ) ^ k ≤ 2 * (k + 1) * (k + 1) * catalan k := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have h1 := Nat.four_pow_le_two_mul_self_mul_centralBinom k hk
    rw [← succ_mul_catalan_eq_centralBinom] at h1
    have h2 : (4 : ℝ) ^ k ≤ 2 * k * ((k + 1) * catalan k) := by exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ (k + 1) * catalan k := by positivity
    nlinarith
  have hpos : ∀ k : ℕ, (0 : ℝ) < catalan k := by
    intro k
    by_contra! h
    have h1 := hcat k
    have h2 : (0 : ℝ) < 4 ^ k := by positivity
    have h3 : (0 : ℝ) ≤ 2 * (k + 1) * (k + 1) := by positivity
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h3 h]
  -- 4^k ≤ 2 (k+1)^2 exp(c (k+1))
  have h5 : ∀ k : ℕ, Real.log 4 * ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
      Real.log 2 / ((k + 1 : ℕ) : ℝ) + 2 * (Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) + c := by
    intro k
    have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have h1 := Real.log_le_log (by positivity) (hcat k)
    have h2 : (2 : ℝ) * (k + 1) * (k + 1) * catalan k =
      2 * (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * catalan k)) := by push_cast; ring
    have := hpos k
    rw [h2, Real.log_mul (by norm_num) (by positivity), Real.log_mul hk.ne' (by positivity),
      Real.log_mul hk.ne' this.ne', Real.log_pow] at h1
    have h3 := (div_le_iff₀ hk).1 (hcon k)
    rw [← sub_nonneg]
    have : Real.log 2 / ((k + 1 : ℕ) : ℝ) + 2 * (Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) + c -
        Real.log 4 * ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) =
        (Real.log 2 + 2 * Real.log ((k + 1 : ℕ) : ℝ) + c * ((k + 1 : ℕ) : ℝ) - k * Real.log 4) /
          ((k + 1 : ℕ) : ℝ) := by
      field_simp
    rw [this]
    exact div_nonneg (by linarith) hk.le
  have l1 : Tendsto (fun k : ℕ => (k : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_natCast_div_add_atTop (1 : ℝ)
  have l2 : Tendsto (fun k : ℕ => Real.log 2 / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).comp (tendsto_add_atTop_nat 1)
  have l3 : Tendsto (fun k : ℕ => Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    exact (h.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
  have := le_of_tendsto_of_tendsto' (l1.const_mul (Real.log 4))
    ((l2.add (l3.const_mul 2)).add_const c) h5
  norm_num at this
  linarith

lemma lower {m k : ℕ} {L : ℝ} (hm : 2 * (k + 1) ≤ m) (h : IsL m L) :
    Real.log (catalan k) / ((k + 1 : ℕ) : ℝ) ≤ L := by
  rcases Nat.eq_zero_or_pos (catalan k) with h0 | h0
  · rw [h0]; simpa using h.nonneg (by omega)
  · exact h.ge_of_bound (by omega) h0 fun j => E_blocks k m hm j 0 0 (Nat.zero_le _)

/-! ### From permutations to binary trees -/

/-- `132`-avoidance for a triple of entries. -/
def P3 (a b c : ℕ) : Prop := ¬ (a < c ∧ c < b)

/-- Entries at distance at most `m`. -/
def R (m a b : ℕ) : Prop := a ≤ b + m ∧ b ≤ a + m

/-- The `132`-avoiding word of a binary tree: left part (large entries), maximum, right part. -/
def toL : BinaryTree Unit → List ℕ
  | .nil => []
  | .node _ l r => (toL l).map (· + r.numNodes) ++ (l.numNodes + r.numNodes) :: toL r

lemma toL_length (t : BinaryTree Unit) : (toL t).length = t.numNodes := by
  induction t with
  | nil => rfl
  | node _ l r ihl ihr => simp [toL, BinaryTree.numNodes, ihl, ihr]; omega

lemma toL_mem (t : BinaryTree Unit) : ∀ x, x ∈ toL t ↔ x < t.numNodes := by
  induction t with
  | nil => simp [toL, BinaryTree.numNodes]
  | node _ l r ihl ihr =>
    intro x
    simp only [toL, List.mem_append, List.mem_map, List.mem_cons, ihl, ihr, BinaryTree.numNodes]
    constructor
    · rintro (⟨y, hy, rfl⟩ | rfl | h) <;> omega
    · intro h
      by_cases h1 : x < r.numNodes
      · exact Or.inr (Or.inr h1)
      · by_cases h2 : x = l.numNodes + r.numNodes
        · exact Or.inr (Or.inl h2)
        · exact Or.inl ⟨x - r.numNodes, by omega, by omega⟩

lemma toL_nodup (t : BinaryTree Unit) : (toL t).Nodup := by
  induction t with
  | nil => simp [toL]
  | node _ l r ihl ihr =>
    rw [toL, List.nodup_append]
    refine ⟨ihl.map (add_left_injective _), List.nodup_cons.2 ⟨?_, ihr⟩, ?_⟩
    · rw [toL_mem]; omega
    · intro a ha b hb
      simp only [List.mem_map, toL_mem] at ha
      simp only [List.mem_cons, toL_mem] at hb
      obtain ⟨y, hy, rfl⟩ := ha
      omega

lemma pairwise_of_forall {S : ℕ → ℕ → Prop} (l : List ℕ) (h : ∀ a ∈ l, ∀ b ∈ l, S a b) :
    l.Pairwise S := List.pairwise_of_forall_mem_list h

lemma toL_avoid (t : BinaryTree Unit) : (toL t).Triplewise P3 := by
  induction t with
  | nil => exact .nil
  | node _ l r ihl ihr =>
    rw [toL, List.triplewise_append, List.triplewise_cons]
    refine ⟨ihl.map (fun h => by unfold P3 at *; omega), ⟨?_, ihr⟩, ?_, ?_⟩
    · refine pairwise_of_forall _ fun a ha b hb => ?_
      rw [toL_mem] at ha hb
      unfold P3; omega
    · intro a ha
      simp only [List.mem_map, toL_mem] at ha
      obtain ⟨y, hy, rfl⟩ := ha
      refine pairwise_of_forall _ fun b hb c hc => ?_
      simp only [List.mem_cons, toL_mem] at hb hc
      unfold P3; omega
    · intro a ha
      refine pairwise_of_forall _ fun b hb c hc => ?_
      simp only [List.mem_map, toL_mem] at hb hc
      simp only [List.mem_cons, toL_mem] at ha
      obtain ⟨y, hy, rfl⟩ := hb
      obtain ⟨z, hz, rfl⟩ := hc
      unfold P3; omega

lemma append_cons_inj {n : ℕ} : ∀ {a b c d : List ℕ}, n ∉ a → n ∉ c →
    a ++ n :: b = c ++ n :: d → a = c ∧ b = d := by
  intro a
  induction a with
  | nil =>
    intro b c d _ hc h
    rcases c with _ | ⟨x, c⟩
    · simpa using h
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (by simp [h.1]) hc
  | cons y a ih =>
    intro b c d ha hc h
    rcases c with _ | ⟨x, c⟩
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (by simp [h.1]) ha
    · simp only [List.cons_append, List.cons.injEq] at h
      have := ih (fun h' => ha (List.mem_cons_of_mem _ h')) (fun h' => hc (List.mem_cons_of_mem _ h')) h.2
      exact ⟨by rw [h.1, this.1], this.2⟩

lemma toL_inj : ∀ t t' : BinaryTree Unit, toL t = toL t' → t = t' := by
  intro t
  induction t with
  | nil =>
    intro t' h
    cases t' with
    | nil => rfl
    | node _ l r => simp [toL] at h
  | node _ l r ihl ihr =>
    intro t' h
    cases t' with
    | nil => simp [toL] at h
    | node _ l' r' =>
      have hn : l.numNodes + r.numNodes = l'.numNodes + r'.numNodes := by
        have := congrArg List.length h
        rw [toL_length, toL_length] at this
        simp only [BinaryTree.numNodes] at this
        omega
      rw [toL, toL, ← hn] at h
      obtain ⟨h1, h2⟩ := append_cons_inj (by simp [toL_mem]) (by simp only [List.mem_map, toL_mem]; rintro ⟨a, ha, h⟩; omega) h
      have hr := ihr r' h2
      subst hr
      have hl := ihl l' (List.map_injective_iff.2 (add_left_injective _) h1)
      subst hl
      rfl

lemma toL_surj : ∀ (n : ℕ) (w : List ℕ), w.length = n → w.Nodup → (∀ x, x ∈ w ↔ x < n) →
    w.Triplewise P3 → ∃ t : BinaryTree Unit, t.numNodes = n ∧ toL t = w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hlen hnd hmem hav
  rcases n with _ | n
  · exact ⟨.nil, rfl, (List.length_eq_zero_iff.1 hlen).symm⟩
  obtain ⟨a, b, rfl⟩ := List.append_of_mem ((hmem n).2 (Nat.lt_succ_self n))
  rw [List.nodup_append, List.nodup_cons] at hnd
  obtain ⟨hna, ⟨hnb', hnb⟩, hdis⟩ := hnd
  rw [List.triplewise_append, List.triplewise_cons] at hav
  obtain ⟨hava, ⟨_, havb⟩, hav1, _⟩ := hav
  simp only [List.length_append, List.length_cons] at hlen
  have hbn : ∀ y ∈ b, y < n := fun y hy => by
    have h1 := (hmem y).1 (by simp [hy])
    have h2 : y ≠ n := fun h => hnb' (h ▸ hy)
    omega
  have han : ∀ x ∈ a, x < n := fun x hx => by
    have h1 := (hmem x).1 (by simp [hx])
    have h2 : x ≠ n := hdis x hx n (by simp)
    omega
  have hgt : ∀ x ∈ a, ∀ y ∈ b, y < x := by
    intro x hx y hy
    have h1 := (List.pairwise_cons.1 (hav1 x hx)).1 y hy
    have h2 := hbn y hy
    have h3 : x ≠ y := hdis x hx y (by simp [hy])
    unfold P3 at h1
    omega
  -- the entries of `b` are the smallest ones
  have hbmem : ∀ x, x ∈ b ↔ x < b.length := by
    have hsub : ∀ x ∈ b, x < b.length := by
      intro x hx
      have h1 : (Finset.range (x + 1)) ⊆ b.toFinset := by
        intro z hz
        have hz := Finset.mem_range.1 hz
        have h2 := (hmem z).2 (by have := hbn x hx; omega)
        simp only [List.mem_append, List.mem_cons] at h2
        rcases h2 with h2 | h2 | h2
        · have := hgt z h2 x hx; omega
        · have := hbn x hx; omega
        · simpa using h2
      have h3 := Finset.card_le_card h1
      rw [Finset.card_range, List.toFinset_card_of_nodup hnb] at h3
      omega
    have heq : b.toFinset = Finset.range b.length := by
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · exact Finset.mem_range.2 (hsub x (by simpa using hx))
      · rw [Finset.card_range, List.toFinset_card_of_nodup hnb]
    intro x
    rw [← List.mem_toFinset, heq, Finset.mem_range]
  have hamem : ∀ x, x ∈ a ↔ b.length ≤ x ∧ x < n := by
    intro x
    constructor
    · intro hx
      refine ⟨?_, han x hx⟩
      by_contra h
      have := hgt x hx x ((hbmem x).2 (by omega))
      omega
    · rintro ⟨h1, h2⟩
      have h3 := (hmem x).2 (by omega)
      simp only [List.mem_append, List.mem_cons, hbmem] at h3
      rcases h3 with h3 | h3 | h3
      · exact h3
      · omega
      · omega
  obtain ⟨r, hr1, hr2⟩ := ih b.length (by omega) b rfl hnb hbmem havb
  have hback : (a.map (· - b.length)).map (· + b.length) = a := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id a]
    refine List.map_congr_left fun x hx => ?_
    have := (hamem x).1 hx
    simp only [Function.comp, id]
    omega
  have ha1 : (a.map (· - b.length)).Nodup := by
    rw [← hback] at hna
    exact List.Nodup.of_map _ hna
  have ha2 : (a.map (· - b.length)).Triplewise P3 := by
    rw [← hback, List.triplewise_map] at hava
    refine hava.imp fun h => ?_
    unfold P3 at *
    omega
  have ha3 : ∀ x, x ∈ a.map (· - b.length) ↔ x < a.length := by
    intro x
    simp only [List.mem_map, hamem]
    constructor
    · rintro ⟨y, hy, rfl⟩; omega
    · intro h
      exact ⟨x + b.length, by omega, by omega⟩
  obtain ⟨l, hl1, hl2⟩ := ih a.length (by omega) _ (by simp) ha1 ha3 ha2
  refine ⟨.node () l r, by simp only [BinaryTree.numNodes]; omega, ?_⟩
  rw [toL, hl2, hr2, hr1, hl1, hback, show a.length + b.length = n by omega]

/-- depth of the first entry -/
def pd (t : BinaryTree Unit) : ℕ := spine t - 1

/-- depth of the last entry -/
def qd : BinaryTree Unit → ℕ
  | .nil => 0
  | .node _ l r => if r.numNodes = 0 then 0 else qd r + l.numNodes + 1

/-- The adjacency condition on trees. -/
def Good (m : ℕ) : BinaryTree Unit → Prop
  | .nil => True
  | .node _ l r => Good m l ∧ Good m r ∧ (l.numNodes ≠ 0 → qd l < m) ∧
      (r.numNodes ≠ 0 → l.numNodes + pd r < m)

lemma toL_head (t : BinaryTree Unit) : t.numNodes ≠ 0 →
    ∃ x, (toL t).head? = some x ∧ x + pd t + 1 = t.numNodes := by
  induction t with
  | nil => simp [BinaryTree.numNodes]
  | node _ l r ihl _ =>
    intro _
    cases l with
    | nil => exact ⟨r.numNodes, by simp [toL, BinaryTree.numNodes], by simp [pd, spine, BinaryTree.numNodes]⟩
    | node _ a b =>
      obtain ⟨x, hx, hx2⟩ := ihl (by simp [BinaryTree.numNodes])
      refine ⟨x + r.numNodes, by rw [toL, List.head?_append, List.head?_map, hx]; rfl, ?_⟩
      simp only [pd, spine, BinaryTree.numNodes] at hx2 ⊢
      omega

lemma toL_last (t : BinaryTree Unit) : t.numNodes ≠ 0 →
    ∃ x, (toL t).getLast? = some x ∧ x + qd t + 1 = t.numNodes := by
  induction t with
  | nil => simp [BinaryTree.numNodes]
  | node _ l r _ ihr =>
    intro _
    by_cases hr : r.numNodes = 0
    · have : r = .nil := by cases r <;> simp_all [BinaryTree.numNodes]
      subst this
      exact ⟨l.numNodes, by simp [toL, BinaryTree.numNodes], by simp [qd, BinaryTree.numNodes]⟩
    · obtain ⟨x, hx, hx2⟩ := ihr hr
      refine ⟨x, ?_, ?_⟩
      · rw [toL, List.getLast?_append, List.getLast?_cons, hx]; simp
      · simp only [qd, BinaryTree.numNodes, hr, if_false]
        omega

lemma toL_chain (m : ℕ) (t : BinaryTree Unit) : (toL t).IsChain (R m) ↔ Good m t := by
  induction t with
  | nil => simp [toL, Good]
  | node _ l r ihl ihr =>
    rw [toL, List.isChain_append, List.isChain_cons, List.isChain_map, Good, ← ihl, ← ihr]
    have e1 : (toL l).IsChain (fun a b => R m (a + r.numNodes) (b + r.numNodes)) ↔
        (toL l).IsChain (R m) := by
      constructor <;> refine fun h => h.imp fun a b h => ?_ <;> unfold R at * <;> omega
    have e2 : (∀ x ∈ ((toL l).map (· + r.numNodes)).getLast?,
        ∀ y ∈ ((l.numNodes + r.numNodes) :: toL r).head?, R m x y) ↔
        (l.numNodes ≠ 0 → qd l < m) := by
      by_cases hl : l.numNodes = 0
      · have : l = .nil := by cases l <;> simp_all [BinaryTree.numNodes]
        subst this
        simp [toL, BinaryTree.numNodes]
      · obtain ⟨x, hx, hx2⟩ := toL_last l hl
        simp only [List.getLast?_map, hx, List.head?_cons, Option.map_some, Option.mem_some_iff,
          forall_eq', R]
        constructor
        · intro h _; omega
        · intro h; have := h hl; omega
    have e3 : (∀ y ∈ (toL r).head?, R m (l.numNodes + r.numNodes) y) ↔
        (r.numNodes ≠ 0 → l.numNodes + pd r < m) := by
      by_cases hr : r.numNodes = 0
      · have : r = .nil := by cases r <;> simp_all [BinaryTree.numNodes]
        subst this
        simp [toL, BinaryTree.numNodes]
      · obtain ⟨x, hx, hx2⟩ := toL_head r hr
        simp only [hx, Option.mem_some_iff, forall_eq', R]
        constructor
        · intro h _; omega
        · intro h; have := h hr; omega
    rw [e1, e2, e3]
    tauto

open Classical in
/-- good trees with `n` nodes -/
noncomputable def G (m n : ℕ) : Finset (BinaryTree Unit) := (T n).filter (Good m)

lemma mem_G {m n : ℕ} {t : BinaryTree Unit} : t ∈ G m n ↔ t.numNodes = n ∧ Good m t := by
  simp [G]

/-- The word of a permutation. -/
def word {n : ℕ} (π : Equiv.Perm (Fin n)) : List ℕ := List.ofFn fun i => (π i : ℕ)

lemma word_inj {n : ℕ} : Function.Injective (word (n := n)) := by
  intro π σ h
  have := List.ofFn_injective h
  ext i
  exact congrFun this i

lemma word_avoid {n : ℕ} (π : Equiv.Perm (Fin n)) : (word π).Triplewise P3 ↔ Avoids132 π := by
  rw [List.triplewise_iff_getElem, Avoids132]
  constructor
  · rintro h ⟨i, j, k, hij, hjk, h1, h2⟩
    have := h i j k hij hjk (by simp [word])
    simp only [word, List.getElem_ofFn, P3] at this
    exact this ⟨h1, h2⟩
  · intro h i j k hij hjk hk
    have hk' : k < n := by simpa [word] using hk
    simp only [word, List.getElem_ofFn, P3]
    rintro ⟨h1, h2⟩
    exact h ⟨⟨i, by omega⟩, ⟨j, by omega⟩, ⟨k, hk'⟩, hij, hjk, h1, h2⟩

lemma word_chain {n : ℕ} (m : ℕ) (π : Equiv.Perm (Fin n)) :
    (word π).IsChain (R m) ↔ AdjBounded m π := by
  rw [List.isChain_iff_getElem, AdjBounded]
  constructor
  · intro h i hi
    have := h i (by simpa [word] using hi)
    simp only [word, List.getElem_ofFn, R] at this
    rw [abs_le]
    omega
  · intro h i hi
    have hi' : i + 1 < n := by simpa [word] using hi
    have := h i hi'
    simp only [word, List.getElem_ofFn, R]
    rw [abs_le] at this
    omega

lemma word_of_list {n : ℕ} (w : List ℕ) (h1 : w.length = n) (h2 : w.Nodup)
    (h3 : ∀ x ∈ w, x < n) : ∃ π : Equiv.Perm (Fin n), word π = w := by
  subst h1
  let f : Fin w.length → Fin w.length := fun i => ⟨w[i], h3 _ (List.getElem_mem _)⟩
  have hf : Function.Injective f := by
    intro i j h
    have : w[i] = w[j] := congrArg Fin.val h
    exact Fin.ext ((List.Nodup.getElem_inj_iff h2).1 this)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), ?_⟩
  refine List.ext_getElem (by simp [word]) fun i h1 h2 => ?_
  simp [word, f]

lemma A_eq_card (m n : ℕ) : A m n = (G m n).card := by
  have h1 : (word '' {π : Equiv.Perm (Fin n) | Avoids132 π ∧ AdjBounded m π}) =
      toL '' (G m n : Set (BinaryTree Unit)) := by
    ext w
    constructor
    · rintro ⟨π, ⟨ha, hb⟩, rfl⟩
      have hnd : (word π).Nodup := by
        rw [word, List.nodup_ofFn]
        exact Fin.val_injective.comp π.injective
      have hmem : ∀ x, x ∈ word π ↔ x < n := by
        intro x
        rw [word, List.mem_ofFn]
        constructor
        · rintro ⟨i, rfl⟩; exact (π i).isLt
        · intro hx; exact ⟨π.symm ⟨x, hx⟩, by simp⟩
      obtain ⟨t, ht1, ht2⟩ := toL_surj n (word π) (by simp [word]) hnd hmem ((word_avoid π).2 ha)
      refine ⟨t, Finset.mem_coe.2 (mem_G.2 ⟨ht1, ?_⟩), ht2⟩
      rw [← toL_chain, ht2, word_chain]
      exact hb
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨ht1, ht2⟩ := mem_G.1 (Finset.mem_coe.1 ht)
      obtain ⟨π, hπ⟩ := word_of_list (n := n) (toL t) ((toL_length t).trans ht1) (toL_nodup t)
        (fun x hx => ht1 ▸ (toL_mem t x).1 hx)
      refine ⟨π, ⟨(word_avoid π).1 (hπ ▸ toL_avoid t), (word_chain m π).1 (hπ ▸ (toL_chain m t).2 ht2)⟩, hπ⟩
  have h2 := congrArg Set.ncard h1
  rw [Set.ncard_image_of_injective _ word_inj,
    Set.ncard_image_of_injective _ (fun a b h => toL_inj a b h), Set.ncard_coe_finset] at h2
  rw [← h2]
  rfl

/-! ### Counting good trees with `E` -/

lemma qd_lt (t : BinaryTree Unit) : t.numNodes ≠ 0 → qd t < t.numNodes := by
  intro h
  obtain ⟨x, _, hx⟩ := toL_last t h
  omega

lemma good_small (m : ℕ) (t : BinaryTree Unit) : t.numNodes ≤ m → Good m t := by
  induction t with
  | nil => simp [Good]
  | node _ l r ihl ihr =>
    intro h
    simp only [BinaryTree.numNodes] at h
    refine ⟨ihl (by omega), ihr (by omega), fun h1 => ?_, fun h1 => ?_⟩
    · have := qd_lt l h1; omega
    · obtain ⟨x, _, hx⟩ := toL_head r h1; omega

lemma sum_pair (a b : Finset (BinaryTree Unit)) (g : BinaryTree Unit → ℕ) :
    ∑ t ∈ BinaryTree.pairwiseNode a b, g t = ∑ x ∈ a, ∑ y ∈ b, g (.node () x y) := by
  rw [← Finset.sum_product']
  exact Finset.sum_map _ _ _

/-- peel the maximum and everything to its left -/
lemma peel (m n : ℕ) (hn : 1 ≤ n) (f : ℕ → ℕ → ℕ) :
    ∑ t ∈ G m (n + 1), f (pd t) (qd t) =
      (∑ t ∈ G m n, if qd t < m then f (pd t + 1) 0 else 0) +
      ∑ i ∈ Finset.range n, ∑ t ∈ G m (n - i), if i + pd t < m then
        ∑ l ∈ T i, f (spine l) (qd t + i + 1) else 0 := by
  classical
  have e1 : ∀ n', ∀ g : BinaryTree Unit → ℕ, ∑ t ∈ G m n', g t = ∑ t ∈ T n', if Good m t then g t else 0 :=
    fun n' g => by rw [G, Finset.sum_filter]
  rw [e1, T, BinaryTree.treesOfNumNodesEq_succ, Finset.sum_biUnion]
  · simp only [sum_pair]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, add_comm]
    congr 1
    · rw [e1]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl := BinaryTree.mem_treesOfNumNodesEq.1 hl
      have hs : spine l = pd l + 1 := by
        obtain ⟨x, _, _⟩ := toL_head l (by omega)
        cases l with
        | nil => simp [BinaryTree.numNodes] at hl; omega
        | node _ a b => simp [pd, spine]
      simp only [Nat.sub_self, BinaryTree.treesOfNumNodesEq_zero, Finset.sum_singleton, Good,
        BinaryTree.numNodes, qd, if_true, pd]
      have h0 : l.numNodes ≠ 0 := by omega
      simp only [ne_eq, h0, not_false_eq_true, forall_const, not_true_eq_false, IsEmpty.forall_iff,
        and_true, true_and, spine, Nat.add_sub_cancel, hs]
      by_cases a : Good m l <;> by_cases b : qd l < m <;> simp [a, b]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi := Finset.mem_range.1 hi
      rw [Finset.sum_comm, e1]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr := BinaryTree.mem_treesOfNumNodesEq.1 hr
      have h0 : r.numNodes ≠ 0 := by omega
      by_cases a : Good m r
      · by_cases b : i + pd r < m
        · rw [ite_eq_left a, ite_eq_left b]
          refine Finset.sum_congr rfl fun l hl => ?_
          have hl := BinaryTree.mem_treesOfNumNodesEq.1 hl
          have hg : Good m (.node () l r) := by
            refine ⟨good_small m l (by omega), a, fun h => ?_, fun _ => by omega⟩
            have := qd_lt l h; omega
          rw [ite_eq_left hg]
          simp [pd, qd, spine, h0, hl]
        · rw [ite_eq_left a, ite_eq_right b]
          refine Finset.sum_eq_zero fun l hl => ?_
          have hl := BinaryTree.mem_treesOfNumNodesEq.1 hl
          refine ite_eq_right fun hg => b ?_
          have := hg.2.2.2 h0
          omega
      · rw [ite_eq_right a]
        exact Finset.sum_eq_zero fun l _ => ite_eq_right fun hg => a hg.2.1
  · intro a _ b _ hab
    refine Finset.disjoint_left.2 fun t h1 h2 => hab ?_
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_map.1 h1
    obtain ⟨⟨u', v'⟩, huv', h⟩ := Finset.mem_map.1 h2
    obtain ⟨hu, hv⟩ := Finset.mem_product.1 huv
    obtain ⟨hu', hv'⟩ := Finset.mem_product.1 huv'
    have h : BinaryTree.node () u' v' = BinaryTree.node () u v := h
    injection h with _ e1 e2
    subst e1 e2
    have k1 := BinaryTree.mem_treesOfNumNodesEq.1 hu
    have k2 := BinaryTree.mem_treesOfNumNodesEq.1 hu'
    have k3 := BinaryTree.mem_treesOfNumNodesEq.1 hv
    have k4 := BinaryTree.mem_treesOfNumNodesEq.1 hv'
    exact Prod.ext (by omega) (by omega)

lemma E_succ' (m k p q : ℕ) : E m (k + 1) p q = (if q < m then E m k (p + 1) 0 else 0) +
      ∑ i ∈ Finset.range (k + 1), if i + p < m then
        ∑ l ∈ T i, E m (k - i) (spine l) (q + i + 1) else 0 := by
  rw [E_succ]
  congr 1
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

lemma card_G (m N : ℕ) : (G m (N + 1)).card = E m N 0 0 := by
  -- `F n` is the number of good trees with `N + 1` nodes, counted from their core with `n + 1` nodes
  let V : ℕ → ℕ := fun n => ∑ t ∈ G m (n + 1), if qd t < m then E m (N - 1 - n) (pd t + 1) 0 else 0
  let W : ℕ → ℕ → ℕ := fun a i => ∑ t ∈ G m (a + 1), if i + pd t < m then
    ∑ l ∈ T i, E m (N - 1 - a - i) (spine l) (qd t + i + 1) else 0
  let F : ℕ → ℕ := fun n => ∑ t ∈ G m (n + 1), E m (N - n) (pd t) (qd t)
  have h1 : ∀ n ∈ Finset.range N, F n = V n + ∑ i ∈ Finset.range (N - n), W n i := by
    intro n hn
    have hn := Finset.mem_range.1 hn
    simp only [F, V, W]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [show N - n = (N - 1 - n) + 1 by omega, E_succ']
  have h2 : ∀ n ∈ Finset.range N, F (n + 1) = V n + ∑ i ∈ Finset.range (n + 1), W (n - i) i := by
    intro n hn
    have hn := Finset.mem_range.1 hn
    simp only [F, V, W]
    rw [peel m (n + 1) (by omega) (fun p q => E m (N - (n + 1)) p q),
      show N - (n + 1) = N - 1 - n by omega]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [show n + 1 - i = n - i + 1 by omega, show N - 1 - (n - i) - i = N - 1 - n by omega]
  have h3 : ∑ n ∈ Finset.range N, F n = ∑ n ∈ Finset.range N, F (n + 1) := by
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm' (t' := Finset.range N) (s' := fun i => Finset.range (N - i)) (by
        intro x y; simp only [Finset.mem_range]; omega),
      ← Finset.sum_range_diag_flip N (fun i a => W a i)]
  have h4 := Finset.sum_range_succ F N
  have h5 := Finset.sum_range_succ' F N
  have h6 : F 0 = F N := by omega
  have h7 : F N = (G m (N + 1)).card := by
    simp only [F, Nat.sub_self, E_zero, Finset.sum_const, smul_eq_mul, mul_one]
  have h8 : F 0 = E m N 0 0 := by
    have hG : G m (0 + 1) = {.node () .nil .nil} := by
      ext t
      rw [mem_G, Finset.mem_singleton]
      constructor
      · rintro ⟨h, _⟩
        cases t with
        | nil => simp [BinaryTree.numNodes] at h
        | node _ a b =>
          cases a <;> cases b <;> simp_all [BinaryTree.numNodes]
      · rintro rfl
        exact ⟨rfl, by simp [Good, BinaryTree.numNodes]⟩
    simp only [F, hG, Finset.sum_singleton, Nat.sub_zero]
    simp [pd, qd, spine, BinaryTree.numNodes]
  rw [← h7, ← h6, h8]

lemma A_succ (m n : ℕ) : A m (n + 1) = E m n 0 0 := by rw [A_eq_card, card_G]

/-! ### The conjecture -/

lemma E_le_four (m n : ℕ) : E m n 0 0 ≤ 4 * 4 ^ n := by
  rw [← card_G]
  calc (G m (n + 1)).card ≤ (T (n + 1)).card := by classical exact Finset.card_filter_le _ _
    _ = catalan (n + 1) := BinaryTree.treesOfNumNodesEq_card_eq_catalan _
    _ ≤ Nat.centralBinom (n + 1) := by
        rw [← succ_mul_catalan_eq_centralBinom]; exact Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ 4 ^ (n + 1) := Nat.centralBinom_le_four_pow _
    _ = _ := by ring

lemma IsL.le_log_four {m : ℕ} {L : ℝ} (hm : 1 ≤ m) (h : IsL m L) : L ≤ Real.log 4 := by
  refine h.le_of_bound hm _ 4 (by norm_num) fun n => ?_
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  exact_mod_cast E_le_four m n

lemma IsL.tendsto_A {m : ℕ} {L : ℝ} (hm : 1 ≤ m) (h : IsL m L) :
    Tendsto (fun n : ℕ => (A m n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 (Real.exp L)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 : Tendsto (fun k : ℕ => (k : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_natCast_div_add_atTop (1 : ℝ)
  have h2 := (Real.continuous_exp.tendsto _).comp (h.mul h1)
  rw [mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hE := one_le_E m hm n
  rw [A_succ, Real.rpow_def_of_pos (by linarith)]
  simp only [Function.comp]
  congr 1
  field_simp

theorem solution : Statement := by
  have hex : ∀ m : ℕ, ∃ L : ℝ, 1 ≤ m → IsL m L := by
    intro m
    rcases Nat.lt_or_ge m 2 with h | h
    · refine ⟨0, fun h1 => ?_⟩
      obtain rfl : m = 1 := by omega
      exact isL_one
    · obtain ⟨L, hL⟩ := exists_lim m h
      exact ⟨L, fun _ => hL⟩
  choose L hL using hex
  have hmono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → L m ≤ L n := by
    intro m n hm hmn
    induction n, hmn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact ih.trans ((hL n (by omega)).mono (by omega) (hL (n + 1) (by omega)))
  have hpos : ∀ m, 1 ≤ m → 0 < L (m + 1) := fun m hm =>
    (hL 2 (by omega)).two_pos.trans_le (hmono 2 (m + 1) (by omega) (by omega))
  have hstrict : ∀ m, 1 ≤ m → L m < L (m + 1) := fun m hm =>
    strict m hm (hL m hm) (hL (m + 1) (by omega)) (hpos m hm)
  have hlt : ∀ m, 1 ≤ m → L m < Real.log 4 := fun m hm =>
    (hstrict m hm).trans_le ((hL (m + 1) (by omega)).le_log_four (by omega))
  refine ⟨fun m => Real.exp (L m), fun m hm => (hL m hm).tendsto_A hm, ?_, ?_, ?_, ?_⟩
  · have : L 1 = 0 := tendsto_nhds_unique (hL 1 le_rfl) isL_one
    simp [this]
  · exact fun m hm => Real.exp_lt_exp.2 (hstrict m hm)
  · intro m hm
    have := Real.exp_lt_exp.2 (hlt m hm)
    rwa [Real.exp_log (by norm_num)] at this
  · have h1 : Tendsto L atTop (𝓝 (Real.log 4)) := by
      refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
      · obtain ⟨k, hk⟩ := exists_catalan c hc
        filter_upwards [eventually_ge_atTop (2 * (k + 1))] with m hm
        exact hk.trans_le (lower hm (hL m (by omega)))
      · filter_upwards [eventually_ge_atTop 1] with m hm
        exact (hlt m hm).trans hc
    have h2 := (Real.continuous_exp.tendsto _).comp h1
    rwa [Real.exp_log (by norm_num)] at h2

end Swarm
