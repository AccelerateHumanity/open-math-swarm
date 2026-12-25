import Mathlib

namespace Swarm

open Filter Finset

/-- The set of consecutive sums `a_u + ... + a_v`, `u ≤ v`, of the elements
`a_1 < ... < a_k` of the finite set `A`, listed in increasing order. -/
def consecutiveSums (A : Finset ℕ) : Finset ℕ :=
  ((univ : Finset (Fin A.card × Fin A.card)).filter (fun q => q.1 ≤ q.2)).image
    (fun q => ∑ i ∈ Finset.Icc q.1 q.2, A.orderEmbOfFin rfl i)

open Classical in
/-- The probability that a `p`-random subset of `{1, ..., n}` (each element is kept
independently with probability `p`) has the property `E`. -/
noncomputable def randomSubsetProb (p : ℝ) (n : ℕ) (E : Finset ℕ → Prop) : ℝ :=
  ∑ A ∈ (Finset.Icc 1 n).powerset.filter E, p ^ A.card * (1 - p) ^ (n - A.card)

/-- Beker, arXiv:2311.10087, Question 3.2 (affirmative answer): for every `p ∈ (0,1)` there is
`c > 0` such that a `p`-random subset `A` of `{1, ..., n}` has at least `c n^2` distinct
consecutive sums with probability tending to `1` as `n → ∞`. -/
def Statement : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → ∃ c : ℝ, 0 < c ∧
    Tendsto (fun n : ℕ => randomSubsetProb p n
      (fun A => c * (n : ℝ) ^ 2 ≤ ((consecutiveSums A).card : ℝ))) atTop (nhds 1)

/-- Partial sum of the elements of `A` that are at most `x`. -/
def P (A : Finset ℕ) (x : ℕ) : ℕ := ∑ a ∈ A.filter (· ≤ x), a

/-- Elements of `A` in `(n/8, n/4]`. -/
def lo (n : ℕ) (A : Finset ℕ) : Finset ℕ := A.filter (fun a => n < 8 * a ∧ 4 * a ≤ n)

/-- Elements of `A` in `(n/2, n]`. -/
def hi (n : ℕ) (A : Finset ℕ) : Finset ℕ := A.filter (fun a => n < 2 * a)

/-- Ordered pairs of members of `lo × hi` with equal sums (this is `|F| + 2X`). -/
def coinc (n : ℕ) (A : Finset ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((lo n A ×ˢ hi n A) ×ˢ (lo n A ×ˢ hi n A)).filter
    (fun z => P A z.1.2 - P A z.1.1 = P A z.2.2 - P A z.2.1)

lemma prob_mono {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (n : ℕ) {E E' : Finset ℕ → Prop}
    (h : ∀ A ⊆ Finset.Icc 1 n, E A → E' A) :
    randomSubsetProb p n E ≤ randomSubsetProb p n E' := by
  classical
  unfold randomSubsetProb
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_powerset] at hA ⊢
    exact ⟨hA.1, h A hA.1 hA.2⟩
  · intro A _ _
    have : 0 < 1 - p := by linarith
    positivity

lemma prob_le_one {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (n : ℕ) (E : Finset ℕ → Prop) :
    randomSubsetProb p n E ≤ 1 := by
  classical
  refine (prob_mono h0 h1 n (E' := fun _ => True) (fun _ _ _ => trivial)).trans ?_
  unfold randomSubsetProb
  have h := Finset.sum_pow_mul_eq_add_pow p (1 - p) (Finset.Icc 1 n)
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at h
  simp [h]

/-- For `u < v` in `A`, `P v - P u` is a consecutive sum. -/
lemma sub_mem_consecutiveSums {A : Finset ℕ} {u v : ℕ} (hu : u ∈ A) (hv : v ∈ A) (huv : u < v) :
    P A v - P A u ∈ consecutiveSums A := by
  classical
  let e := A.orderIsoOfFin rfl
  have he : ∀ i, ((e i : A) : ℕ) = A.orderEmbOfFin rfl i := fun i => by simp [e]
  let i := e.symm ⟨u, hu⟩
  let j := e.symm ⟨v, hv⟩
  have hi : A.orderEmbOfFin rfl i = u := by rw [← he]; simp [i]
  have hj : A.orderEmbOfFin rfl j = v := by rw [← he]; simp [j]
  have hij : i < j := by
    rw [← (A.orderEmbOfFin rfl).lt_iff_lt, hi, hj]; exact huv
  have hlt : i.1 + 1 < A.card := lt_of_le_of_lt (Nat.succ_le_of_lt hij) j.2
  unfold consecutiveSums
  refine Finset.mem_image.2 ⟨(⟨i.1 + 1, hlt⟩, j), ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.succ_le_of_lt hij
  · have hsplit : P A v = P A u + ∑ a ∈ A.filter (fun a => u < a ∧ a ≤ v), a := by
      unfold P
      rw [← Finset.sum_union]
      · congr 1
        ext a
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨h, h'⟩
          by_cases hh : a ≤ u
          · exact Or.inl ⟨h, hh⟩
          · exact Or.inr ⟨h, by omega, h'⟩
        · rintro (⟨h, h'⟩ | ⟨h, h', h''⟩)
          · exact ⟨h, by omega⟩
          · exact ⟨h, h''⟩
      · rw [Finset.disjoint_left]
        intro a ha hb
        simp only [Finset.mem_filter] at ha hb
        omega
    rw [hsplit, Nat.add_sub_cancel_left]
    refine Finset.sum_bij (fun k _ => A.orderEmbOfFin rfl k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      refine Finset.mem_filter.2 ⟨A.orderEmbOfFin_mem rfl k, ?_, ?_⟩
      · rw [← hi]; exact (A.orderEmbOfFin rfl).lt_iff_lt.2 (Nat.lt_of_succ_le hk.1)
      · rw [← hj]; exact (A.orderEmbOfFin rfl).le_iff_le.2 hk.2
    · intro k _ k' _ h
      exact (A.orderEmbOfFin rfl).injective h
    · intro a ha
      simp only [Finset.mem_filter] at ha
      let k := e.symm ⟨a, ha.1⟩
      have hk : A.orderEmbOfFin rfl k = a := by rw [← he]; simp [k]
      refine ⟨k, ?_, hk⟩
      refine Finset.mem_Icc.2 ⟨?_, ?_⟩
      · have : i < k := by rw [← (A.orderEmbOfFin rfl).lt_iff_lt, hi, hk]; exact ha.2.1
        exact Nat.succ_le_of_lt this
      · rw [← (A.orderEmbOfFin rfl).le_iff_le, hk, hj]; exact ha.2.2
    · intro k _; rfl

/-- Cauchy-Schwarz: inequality (1) of the write-up. -/
lemma sq_le_card_mul_coinc (n : ℕ) (A : Finset ℕ) :
    ((lo n A).card * (hi n A).card) ^ 2 ≤ (consecutiveSums A).card * (coinc n A).card := by
  classical
  set F := lo n A ×ˢ hi n A with hF
  let f : ℕ × ℕ → ℕ := fun z => P A z.2 - P A z.1
  have hmap : ∀ z ∈ F, f z ∈ consecutiveSums A := by
    intro z hz
    simp only [hF, lo, hi, Finset.mem_product, Finset.mem_filter] at hz
    exact sub_mem_consecutiveSums hz.1.1 hz.2.1 (by omega)
  have h1 : F.card = ∑ s ∈ consecutiveSums A, (F.filter (fun z => f z = s)).card :=
    Finset.card_eq_sum_card_fiberwise hmap
  have h2 : (coinc n A).card
      = ∑ s ∈ consecutiveSums A, (F.filter (fun z => f z = s)).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun z => f z.1) (t := consecutiveSums A)]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [sq, ← Finset.card_product]
      congr 1
      ext z
      simp only [coinc, Finset.mem_filter, Finset.mem_product, f, hF]
      constructor
      · rintro ⟨⟨⟨a, b⟩, h⟩, h'⟩
        exact ⟨⟨a, h'⟩, ⟨b, by omega⟩⟩
      · rintro ⟨⟨a, h'⟩, ⟨b, h⟩⟩
        exact ⟨⟨⟨a, b⟩, by omega⟩, h'⟩
    · intro z hz
      have hz' := (Finset.mem_filter.1 hz).1
      exact hmap _ (Finset.mem_product.1 hz').1
  rw [← Finset.card_product, ← hF, h1, h2]
  exact sq_sum_le_card_mul_sum_sq

/-- PROBABILISTIC CORE, not yet formalized (write-up, Sections 1-5): with high probability
`|F| ≥ p² n² / 20` and the number of ordered coincidences `|F| + 2X` is at most `12005 n²`. -/
theorem core (p : ℝ) (h0 : 0 < p) (h1 : p < 1) :
    Tendsto (fun n : ℕ => randomSubsetProb p n (fun A =>
      p ^ 2 / 20 * (n : ℝ) ^ 2 ≤ ((lo n A).card * (hi n A).card : ℝ) ∧
      ((coinc n A).card : ℝ) ≤ 12005 * (n : ℝ) ^ 2)) atTop (nhds 1) := by
  sorry

theorem solution : Statement := by
  intro p h0 h1
  refine ⟨(p ^ 2 / 20) ^ 2 / 12005, by positivity, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (core p h0 h1) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    refine prob_mono h0 h1 n ?_
    rintro A - ⟨hF, hX⟩
    have hcs : ((lo n A).card * (hi n A).card : ℝ) ^ 2
        ≤ (consecutiveSums A).card * (coinc n A).card := by
      exact_mod_cast sq_le_card_mul_coinc n A
    have hn' : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have h3 : (p ^ 2 / 20 * (n : ℝ) ^ 2) ^ 2
        ≤ (consecutiveSums A).card * (12005 * (n : ℝ) ^ 2) := by
      calc _ ≤ ((lo n A).card * (hi n A).card : ℝ) ^ 2 := by gcongr
        _ ≤ _ := hcs
        _ ≤ _ := by gcongr
    have h4 : ((p ^ 2 / 20) ^ 2 * (n : ℝ) ^ 2) * (n : ℝ) ^ 2
        ≤ ((consecutiveSums A).card * 12005) * (n : ℝ) ^ 2 := by nlinarith [h3]
    have h5 := le_of_mul_le_mul_right h4 hn'
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    exact h5
  · exact Eventually.of_forall fun n => prob_le_one h0 h1 n _

end Swarm
