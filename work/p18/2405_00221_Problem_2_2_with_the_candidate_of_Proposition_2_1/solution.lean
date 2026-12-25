import Mathlib

namespace Swarm

open scoped Pointwise
open Finset

/-- The Schneider non-convexity index of a set `A ⊆ ℝ`:
`c(A) = inf {t ≥ 0 : A + t conv(A) is convex}`. -/
noncomputable def schneiderIndex (A : Set ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ Convex ℝ (A + t • convexHull ℝ A)}

/-- The function `r(c) = (1 - c) / (1 + c)`. -/
noncomputable def r (c : ℝ) : ℝ := (1 - c) / (1 + c)

/-- The candidate of Proposition 2.1:
`max (0, min_σ (1 - ∑_{j=1}^k 2^{j-1} r(c_{σ(j)})) / (2^k - 1 + ∑_{j=1}^k 2^{j-1} r(c_{σ(j)})))`,
the minimum being over all permutations `σ` of the `k` indices
(indexed here by `0, ..., k-1`, so that `2^{j-1}` becomes `2^j`). -/
noncomputable def candidate (k : ℕ) (c : Fin k → ℝ) : ℝ :=
  max 0 (⨅ σ : Equiv.Perm (Fin k),
    (1 - ∑ j : Fin k, 2 ^ (j : ℕ) * r (c (σ j))) /
      (2 ^ k - 1 + ∑ j : Fin k, 2 ^ (j : ℕ) * r (c (σ j))))

/-- M. Meyer, "Measuring the convexity of compact sumsets with the Schneider non-convexity index"
(arXiv:2405.00221), Problem 2.2 with the candidate of Proposition 2.1: for every `k ≥ 1` and all
`c_1, ..., c_k ∈ [0,1]`, the minimum of `c(A_1 + ... + A_k)` over all non-empty compact sets
`A_1, ..., A_k ⊆ ℝ` with `c(A_j) = c_j` exists and is equal to the candidate. -/
def Statement : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ c : Fin k → ℝ, (∀ j, c j ∈ Set.Icc (0 : ℝ) 1) →
    IsLeast {x : ℝ | ∃ A : Fin k → Set ℝ,
        (∀ j, (A j).Nonempty ∧ IsCompact (A j) ∧ schneiderIndex (A j) = c j) ∧
        x = schneiderIndex (∑ j, A j)}
      (candidate k c)

/-! ### Convex hulls and gaps of compact sets -/

lemma hull_eq {A : Set ℝ} {m M : ℝ} (hm : IsLeast A m) (hM : IsGreatest A M) :
    convexHull ℝ A = Set.Icc m M := by
  apply Set.Subset.antisymm
  · exact convexHull_min (fun x hx => ⟨hm.2 hx, hM.2 hx⟩) (convex_Icc m M)
  · rw [← segment_eq_Icc (hm.2 hM.1)]
    exact segment_subset_convexHull hm.1 hM.1

lemma mem_smul_Icc {t m M : ℝ} (ht : 0 ≤ t) (h : m ≤ M) (y : ℝ) :
    y ∈ t • Set.Icc m M ↔ t * m ≤ y ∧ y ≤ t * M := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [Set.zero_smul_set (Set.nonempty_Icc.2 h)]
    simp only [Set.mem_zero, zero_mul]
    constructor
    · rintro rfl; simp
    · rintro ⟨a, b⟩; linarith
  · rw [LinearOrderedField.smul_Icc ht]
    simp [Set.mem_Icc]

/-- If `A + t conv A` is not convex, then `A` has a gap longer than `t * diam A`. -/
lemma gap_of_not_convex {A : Set ℝ} (hc : IsCompact A) {m M : ℝ} (hm : IsLeast A m)
    (hM : IsGreatest A M) {t : ℝ} (ht : 0 ≤ t)
    (hn : ¬ Convex ℝ (A + t • convexHull ℝ A)) :
    ∃ p ∈ A, ∃ q ∈ A, t * (M - m) < q - p ∧ ∀ x ∈ A, x ≤ p ∨ q ≤ x := by
  have hmM : m ≤ M := hm.2 hM.1
  rw [hull_eq hm hM] at hn
  have : ∃ x, m + t * m ≤ x ∧ x ≤ M + t * M ∧ x ∉ A + t • Set.Icc m M := by
    by_contra hcon
    push Not at hcon
    apply hn
    have : A + t • Set.Icc m M = Set.Icc (m + t * m) (M + t * M) := by
      ext x
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        rw [mem_smul_Icc ht hmM] at hb
        have h1 := hm.2 ha
        have h2 := hM.2 ha
        exact ⟨add_le_add h1 hb.1, add_le_add h2 hb.2⟩
      · rintro ⟨h1, h2⟩
        exact hcon x h1 h2
    rw [this]
    exact convex_Icc _ _
  obtain ⟨x, hx1, hx2, hx⟩ := this
  have key : ∀ a ∈ A, a < x - t * M ∨ x - t * m < a := by
    intro a ha
    by_contra hcon
    push Not at hcon
    apply hx
    refine ⟨a, ha, x - a, ?_, by simp⟩
    rw [mem_smul_Icc ht hmM]
    constructor <;> linarith [hcon.1, hcon.2]
  have hmul : t * m ≤ t * M := mul_le_mul_of_nonneg_left hmM ht
  have c1 : IsCompact (A ∩ Set.Iic (x - t * M)) := hc.inter_right isClosed_Iic
  have c2 : IsCompact (A ∩ Set.Ici (x - t * m)) := hc.inter_right isClosed_Ici
  have n1 : (A ∩ Set.Iic (x - t * M)).Nonempty := by
    refine ⟨m, hm.1, ?_⟩
    rcases key m hm.1 with h | h
    · exact h.le
    · linarith
  have n2 : (A ∩ Set.Ici (x - t * m)).Nonempty := by
    refine ⟨M, hM.1, ?_⟩
    rcases key M hM.1 with h | h
    · linarith
    · exact h.le
  obtain ⟨p, hp⟩ := c1.exists_isGreatest n1
  obtain ⟨q, hq⟩ := c2.exists_isLeast n2
  refine ⟨p, hp.1.1, q, hq.1.1, ?_, ?_⟩
  · have a1 : p < x - t * M := by
      rcases key p hp.1.1 with h | h
      · exact h
      · have := hp.1.2; simp only [Set.mem_Iic] at this; linarith
    have a2 : x - t * m < q := by
      rcases key q hq.1.1 with h | h
      · have := hq.1.2; simp only [Set.mem_Ici] at this; linarith
      · exact h
    nlinarith
  · intro a ha
    rcases key a ha with h | h
    · exact Or.inl (hp.2 ⟨ha, h.le⟩)
    · exact Or.inr (hq.2 ⟨ha, h.le⟩)

lemma index_set_bdd (A : Set ℝ) :
    BddBelow {t : ℝ | 0 ≤ t ∧ Convex ℝ (A + t • convexHull ℝ A)} :=
  ⟨0, fun _ h => h.1⟩

lemma index_nonneg (A : Set ℝ) : 0 ≤ schneiderIndex A :=
  Real.sInf_nonneg fun _ h => h.1

lemma index_set_nonempty {A : Set ℝ} (hc : IsCompact A) (hne : A.Nonempty) :
    {t : ℝ | 0 ≤ t ∧ Convex ℝ (A + t • convexHull ℝ A)}.Nonempty := by
  obtain ⟨m, hm⟩ := hc.exists_isLeast hne
  obtain ⟨M, hM⟩ := hc.exists_isGreatest hne
  refine ⟨1, zero_le_one, ?_⟩
  by_contra hn
  obtain ⟨p, hp, q, hq, h, -⟩ := gap_of_not_convex hc hm hM zero_le_one hn
  linarith [hm.2 hp, hM.2 hq]

/-- Up to `ε`, a compact set lies in its convex hull minus one gap of length `c(A) diam(A)`. -/
lemma exists_gap {A : Set ℝ} (hc : IsCompact A) {m M : ℝ} (hm : IsLeast A m)
    (hM : IsGreatest A M) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ A, ∃ q ∈ A, p ≤ q ∧ (schneiderIndex A - ε) * (M - m) ≤ q - p ∧
      ∀ x ∈ A, x ≤ p ∨ q ≤ x := by
  have hmM : m ≤ M := hm.2 hM.1
  by_cases h : 0 ≤ schneiderIndex A - ε
  · have hn : ¬ Convex ℝ (A + (schneiderIndex A - ε) • convexHull ℝ A) := by
      intro hcon
      have : schneiderIndex A ≤ schneiderIndex A - ε :=
        csInf_le (index_set_bdd A) ⟨h, hcon⟩
      linarith
    obtain ⟨p, hp, q, hq, h1, h2⟩ := gap_of_not_convex hc hm hM h hn
    refine ⟨p, hp, q, hq, ?_, h1.le, h2⟩
    have := mul_nonneg h (sub_nonneg.2 hmM)
    linarith
  · refine ⟨m, hm.1, m, hm.1, le_rfl, ?_, fun x hx => Or.inr (hm.2 hx)⟩
    rw [sub_self]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-! ### The covering inequality -/

lemma covering {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → Set ℝ) (m M p q : ι → ℝ)
    (hm : ∀ j, IsLeast (A j) (m j)) (hM : ∀ j, IsGreatest (A j) (M j))
    (hp : ∀ j, p j ∈ A j) (hq : ∀ j, q j ∈ A j)
    (hgap : ∀ j, ∀ x ∈ A j, x ≤ p j ∨ q j ≤ x) (T : Finset ι) {t : ℝ} (ht : 0 ≤ t)
    (hconv : Convex ℝ ((∑ j, A j) + t • convexHull ℝ (∑ j, A j))) :
    (1 + t) * ∑ j, (M j - m j) ≤
      2 ^ T.card * ((1 + t) * ∑ j, (M j - m j)
        - ∑ j ∈ T, ((M j - m j) + (q j - p j)) / 2) := by
  have hmM : ∀ j, m j ≤ M j := fun j => (hm j).2 (hM j).1
  have hBm : IsLeast (∑ j, A j) (∑ j, m j) := by
    constructor
    · exact Set.mem_fintype_sum _ _ |>.2 ⟨m, fun j => (hm j).1, rfl⟩
    · intro x hx
      obtain ⟨f, hf, rfl⟩ := (Set.mem_fintype_sum _ _).1 hx
      exact Finset.sum_le_sum fun j _ => (hm j).2 (hf j)
  have hBM : IsGreatest (∑ j, A j) (∑ j, M j) := by
    constructor
    · exact Set.mem_fintype_sum _ _ |>.2 ⟨M, fun j => (hM j).1, rfl⟩
    · intro x hx
      obtain ⟨f, hf, rfl⟩ := (Set.mem_fintype_sum _ _).1 hx
      exact Finset.sum_le_sum fun j _ => (hM j).2 (hf j)
  have hle : ∑ j, m j ≤ ∑ j, M j := Finset.sum_le_sum fun j _ => hmM j
  rw [hull_eq hBm hBM] at hconv
  -- the pieces
  let lo : Finset ι → ι → ℝ := fun s j => if j ∈ T then (if j ∈ s then m j else q j) else m j
  let hi : Finset ι → ι → ℝ := fun s j => if j ∈ T then (if j ∈ s then p j else M j) else M j
  have hlohi : ∀ s j, lo s j ≤ hi s j := by
    intro s j
    simp only [lo, hi]
    split_ifs
    · exact (hm j).2 (hp j)
    · exact (hM j).2 (hq j)
    · exact hmM j
  have hcover : Set.Icc (∑ j, m j + t * ∑ j, m j) (∑ j, M j + t * ∑ j, M j) ⊆
      ⋃ s ∈ T.powerset, Set.Icc (∑ j, lo s j + t * ∑ j, m j) (∑ j, hi s j + t * ∑ j, M j) := by
    intro x hx
    have h1 : ∑ j, m j + t * ∑ j, m j ∈ (∑ j, A j) + t • Set.Icc (∑ j, m j) (∑ j, M j) :=
      ⟨_, hBm.1, _, (mem_smul_Icc ht hle _).2 ⟨le_rfl, mul_le_mul_of_nonneg_left hle ht⟩, rfl⟩
    have h2 : ∑ j, M j + t * ∑ j, M j ∈ (∑ j, A j) + t • Set.Icc (∑ j, m j) (∑ j, M j) :=
      ⟨_, hBM.1, _, (mem_smul_Icc ht hle _).2 ⟨mul_le_mul_of_nonneg_left hle ht, le_rfl⟩, rfl⟩
    have hx' := hconv.ordConnected.out h1 h2 hx
    obtain ⟨b, hb, w, hw, rfl⟩ := hx'
    rw [mem_smul_Icc ht hle] at hw
    obtain ⟨f, hf, rfl⟩ := (Set.mem_fintype_sum _ _).1 hb
    simp only [Set.mem_iUnion]
    refine ⟨T.filter (fun j => f j ≤ p j), by simp, ?_, ?_⟩
    · refine add_le_add (Finset.sum_le_sum fun j _ => ?_) hw.1
      simp only [lo, Finset.mem_filter]
      split_ifs with a b
      · exact (hm j).2 (hf j)
      · rcases hgap j _ (hf j) with h | h
        · exact absurd ⟨a, h⟩ b
        · exact h
      · exact (hm j).2 (hf j)
    · refine add_le_add (Finset.sum_le_sum fun j _ => ?_) hw.2
      simp only [hi, Finset.mem_filter]
      split_ifs with a b
      · exact b.2
      · exact (hM j).2 (hf j)
      · exact (hM j).2 (hf j)
  let len : Finset ι → ℝ := fun s =>
    (∑ j, hi s j + t * ∑ j, M j) - (∑ j, lo s j + t * ∑ j, m j)
  have hlen : ∀ s, 0 ≤ len s := by
    intro s
    have a1 : ∑ j, lo s j ≤ ∑ j, hi s j := Finset.sum_le_sum fun j _ => hlohi s j
    have a2 := mul_le_mul_of_nonneg_left hle ht
    simp only [len]
    linarith
  have hvol : (1 + t) * ∑ j, (M j - m j) ≤ ∑ s ∈ T.powerset, len s := by
    have h := (MeasureTheory.measure_mono (μ := MeasureTheory.volume) hcover).trans
      (MeasureTheory.measure_biUnion_finset_le _ _)
    simp only [Real.volume_Icc] at h
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => hlen s),
      ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun s _ => hlen s)] at h
    rw [Finset.sum_sub_distrib]
    linarith
  have hsym : ∑ s ∈ T.powerset, len s = ∑ s ∈ T.powerset, len (T \ s) := by
    refine Finset.sum_nbij' (fun s => T \ s) (fun s => T \ s) ?_ ?_ ?_ ?_ ?_
    · intro s _; simp
    · intro s _; simp
    · intro s hs; simpa using Finset.mem_powerset.1 hs
    · intro s hs; simpa using Finset.mem_powerset.1 hs
    · intro s hs
      simp only
      rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hs)]
  have hpair : ∀ s ∈ T.powerset, len s + len (T \ s) =
      2 * ((1 + t) * ∑ j, (M j - m j) - ∑ j ∈ T, ((M j - m j) + (q j - p j)) / 2) := by
    intro s hs
    have e : ∑ j ∈ T, ((M j - m j) + (q j - p j)) / 2 =
        ∑ j, if j ∈ T then ((M j - m j) + (q j - p j)) / 2 else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have e2 : ∑ j, hi s j - ∑ j, lo s j + (∑ j, hi (T \ s) j - ∑ j, lo (T \ s) j) =
        2 * (∑ j, (M j - m j) - ∑ j ∈ T, ((M j - m j) + (q j - p j)) / 2) := by
      rw [e, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [lo, hi, Finset.mem_sdiff]
      by_cases a : j ∈ T <;> by_cases b : j ∈ s <;> simp [a, b] <;> ring
    simp only [len]
    rw [Finset.sum_sub_distrib] at e2 ⊢
    linarith
  have h2 : 2 * ∑ s ∈ T.powerset, len s = 2 ^ T.card *
      (2 * ((1 + t) * ∑ j, (M j - m j) - ∑ j ∈ T, ((M j - m j) + (q j - p j)) / 2)) := by
    calc 2 * ∑ s ∈ T.powerset, len s
        = ∑ s ∈ T.powerset, (len s + len (T \ s)) := by
          rw [Finset.sum_add_distrib, ← hsym]; ring
      _ = _ := by
          rw [Finset.sum_congr rfl hpair, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
          push_cast; ring
  linarith

/-- The covering inequality in the limit: `∑_{j ∈ T} (1 + c_j) d_j / 2 ≤ (1 - 2^{-|T|}) (D + G)`. -/
lemma covering_index {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → Set ℝ) (m M : ι → ℝ)
    (hc : ∀ j, IsCompact (A j))
    (hm : ∀ j, IsLeast (A j) (m j)) (hM : ∀ j, IsGreatest (A j) (M j)) (T : Finset ι) :
    ∑ j ∈ T, (1 + schneiderIndex (A j)) * (M j - m j) / 2 ≤
      (1 - 1 / 2 ^ T.card) * ((1 + schneiderIndex (∑ j, A j)) * ∑ j, (M j - m j)) := by
  have hmM : ∀ j, m j ≤ M j := fun j => (hm j).2 (hM j).1
  have hD : 0 ≤ ∑ j, (M j - m j) := Finset.sum_nonneg fun j _ => sub_nonneg.2 (hmM j)
  have hDT : 0 ≤ ∑ j ∈ T, (M j - m j) := Finset.sum_nonneg fun j _ => sub_nonneg.2 (hmM j)
  have hBc : IsCompact (∑ j, A j) := by
    have : ∀ s : Finset ι, IsCompact (∑ j ∈ s, A j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using (isCompact_singleton (x := (0 : ℝ)))
      | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hc a).add ih
    exact this _
  have hBn : (∑ j, A j).Nonempty :=
    ⟨_, Set.mem_fintype_sum _ _ |>.2 ⟨m, fun j => (hm j).1, rfl⟩⟩
  have hpow : (1 : ℝ) ≤ 2 ^ T.card := one_le_pow₀ (by norm_num)
  have hcoef : 0 ≤ 1 - 1 / (2 : ℝ) ^ T.card := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hpow
  have hcoef1 : 1 - 1 / (2 : ℝ) ^ T.card ≤ 1 := by
    have : 0 < 1 / (2 : ℝ) ^ T.card := by positivity
    linarith
  have key : ∀ ε : ℝ, 0 < ε → ∑ j ∈ T, (1 + schneiderIndex (A j)) * (M j - m j) / 2 ≤
      (1 - 1 / 2 ^ T.card) * ((1 + schneiderIndex (∑ j, A j)) * ∑ j, (M j - m j)) +
        ε * (∑ j ∈ T, (M j - m j) + ∑ j, (M j - m j)) := by
    intro ε hε
    choose p hp q hq hpq hlen hgap using fun j => exists_gap (hc j) (hm j) (hM j) hε
    obtain ⟨t, ⟨ht0, htc⟩, ht⟩ :=
      exists_lt_of_csInf_lt (index_set_nonempty hBc hBn) (lt_add_of_pos_right _ hε)
    change t < schneiderIndex (∑ j, A j) + ε at ht
    have h := covering A m M p q hm hM hp hq hgap T ht0 htc
    have h3 : ∑ j ∈ T, ((M j - m j) + (q j - p j)) / 2 ≤
        (1 - 1 / 2 ^ T.card) * ((1 + t) * ∑ j, (M j - m j)) := by
      have hP : (0 : ℝ) < 2 ^ T.card := by linarith
      have : (1 - 1 / (2 : ℝ) ^ T.card) * ((1 + t) * ∑ j, (M j - m j)) =
        (1 + t) * ∑ j, (M j - m j) - ((1 + t) * ∑ j, (M j - m j)) / 2 ^ T.card := by
        field_simp
      rw [this]
      have := (div_le_iff₀' hP).2 h
      linarith
    have h4 : ∑ j ∈ T, (1 + schneiderIndex (A j)) * (M j - m j) / 2
        ≤ ∑ j ∈ T, ((M j - m j) + (q j - p j)) / 2 + ε * ∑ j ∈ T, (M j - m j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have a1 := hlen j
      have a2 := mul_nonneg hε.le (sub_nonneg.2 (hmM j))
      nlinarith
    have h5 : (1 - 1 / 2 ^ T.card) * ((1 + t) * ∑ j, (M j - m j)) ≤
        (1 - 1 / 2 ^ T.card) * ((1 + schneiderIndex (∑ j, A j)) * ∑ j, (M j - m j))
          + ε * ∑ j, (M j - m j) := by
      have b1 : (1 + t) * ∑ j, (M j - m j) ≤
          (1 + schneiderIndex (∑ j, A j)) * ∑ j, (M j - m j) + ε * ∑ j, (M j - m j) := by
        rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) hD
      have b2 := mul_le_mul_of_nonneg_left b1 hcoef
      have b3 := mul_le_mul_of_nonneg_right hcoef1 (mul_nonneg hε.le hD)
      linarith
    linarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hW : 0 < ∑ j ∈ T, (M j - m j) + ∑ j, (M j - m j) + 1 := by linarith
  refine (key (δ / (∑ j ∈ T, (M j - m j) + ∑ j, (M j - m j) + 1)) (div_pos hδ hW)).trans ?_
  have : δ / (∑ j ∈ T, (M j - m j) + ∑ j, (M j - m j) + 1) *
      (∑ j ∈ T, (M j - m j) + ∑ j, (M j - m j)) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hW]
    nlinarith
  linarith

/-! ### Abel summation -/

lemma abel : ∀ (k : ℕ) (a v : Fin k → ℝ), Monotone a → (∀ j, 0 ≤ a j) →
    (∀ i : Fin k, 0 ≤ ∑ j ∈ univ.filter (fun j => i ≤ j), v j) → 0 ≤ ∑ j, a j * v j := by
  intro k
  induction k with
  | zero => intro a v _ _ _; simp
  | succ k ih =>
    intro a v ha h0 hv
    have h1 := ih (fun j => a j.succ - a 0) (fun j => v j.succ)
      (fun i j hij => sub_le_sub_right (ha (Fin.succ_le_succ_iff.2 hij)) _)
      (fun j => sub_nonneg.2 (ha (Fin.zero_le _)))
      (fun i => by
        have := hv i.succ
        rw [Finset.sum_filter, Fin.sum_univ_succ] at this
        rw [Finset.sum_filter]
        simpa [Fin.succ_le_succ_iff] using this)
    have h2 := hv 0
    simp only [Fin.zero_le, Finset.filter_true] at h2
    rw [Fin.sum_univ_succ] at h2 ⊢
    have h3 : ∑ j : Fin k, (a j.succ - a 0) * v j.succ =
        ∑ j : Fin k, a j.succ * v j.succ - a 0 * ∑ j : Fin k, v j.succ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h4 := mul_nonneg (h0 0) h2
    rw [h3] at h1
    linarith

lemma sum_two_pow (k : ℕ) : ∑ j : Fin k, (2 : ℝ) ^ (j : ℕ) = 2 ^ k - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (2 : ℝ) ^ i) k, geom_sum_eq (by norm_num)]
  norm_num

lemma tail_two_pow : ∀ (k : ℕ) (i : Fin k),
    ∑ j ∈ univ.filter (fun j => i ≤ j), (2 : ℝ) ^ (j : ℕ) = 2 ^ k - 2 ^ (i : ℕ) := by
  intro k
  induction k with
  | zero => intro i; exact i.elim0
  | succ k ih =>
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.zero_le, Finset.filter_true]
      rw [sum_two_pow]; simp
    · have := ih i
      rw [Finset.sum_filter] at this ⊢
      rw [Fin.sum_univ_succ]
      simp only [Fin.succ_le_succ_iff, Fin.val_succ, pow_succ]
      have e : ∑ x : Fin k, (if i ≤ x then (2 : ℝ) ^ (x : ℕ) * 2 else 0) =
          (∑ x : Fin k, if i ≤ x then (2 : ℝ) ^ (x : ℕ) else 0) * 2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
      rw [e, this]
      simp [Fin.le_zero_iff, Fin.succ_ne_zero]
      ring

lemma card_tail (k : ℕ) (i : Fin k) :
    (univ.filter (fun j : Fin k => i ≤ j)).card = k - i := by
  have : univ.filter (fun j : Fin k => i ≤ j) = Finset.Ici i := by ext; simp
  rw [this, Fin.card_Ici]

/-- The linear program: maximise `∑ a_j u_j` subject to `∑_T u_j ≤ (1 - 2^{-|T|}) E`. -/
lemma lp (k : ℕ) (a u : Fin k → ℝ) (E : ℝ) (ha : Monotone a) (h0 : ∀ j, 0 ≤ a j)
    (hu : ∀ T : Finset (Fin k), ∑ j ∈ T, u j ≤ (1 - 1 / 2 ^ T.card) * E) :
    2 ^ k * ∑ j, a j * u j ≤ E * ∑ j : Fin k, 2 ^ (j : ℕ) * a j := by
  have h := abel k a (fun j => E * 2 ^ (j : ℕ) - 2 ^ k * u j) ha h0 (fun i => by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, tail_two_pow]
    have h1 := hu (univ.filter (fun j => i ≤ j))
    rw [card_tail] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 ^ k)
    have e : (2 : ℝ) ^ k = 2 ^ (k - (i : ℕ)) * 2 ^ (i : ℕ) := by
      rw [← pow_add, Nat.sub_add_cancel i.2.le]
    have e2 : (2 : ℝ) ^ k * ((1 - 1 / 2 ^ (k - (i : ℕ))) * E) = E * (2 ^ k - 2 ^ (i : ℕ)) := by
      rw [e]; field_simp
    linarith)
  have e3 : ∑ j, a j * (E * 2 ^ (j : ℕ) - 2 ^ k * u j) =
      E * ∑ j : Fin k, 2 ^ (j : ℕ) * a j - 2 ^ k * ∑ j, a j * u j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  linarith

lemma r_nonneg {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ r c :=
  div_nonneg (by linarith [hc.2]) (by linarith [hc.1])

lemma index_singletonlike {A : Set ℝ} {m : ℝ} (h1 : IsLeast A m) (h2 : IsGreatest A m) :
    schneiderIndex A = 0 := by
  have hA : A = {m} := by
    ext x
    constructor
    · intro hx; exact le_antisymm (h2.2 hx) (h1.2 hx)
    · rintro rfl; exact h1.1
  apply le_antisymm _ (index_nonneg A)
  refine csInf_le (index_set_bdd A) ⟨le_rfl, ?_⟩
  rw [hA]
  simp

lemma lower_bound (k : ℕ) (hk : 1 ≤ k) (c : Fin k → ℝ) (hc : ∀ j, c j ∈ Set.Icc (0 : ℝ) 1)
    (A : Fin k → Set ℝ)
    (hA : ∀ j, (A j).Nonempty ∧ IsCompact (A j) ∧ schneiderIndex (A j) = c j) :
    candidate k c ≤ schneiderIndex (∑ j, A j) := by
  refine max_le (index_nonneg _) ?_
  choose m hm using fun j => (hA j).2.1.exists_isLeast (hA j).1
  choose M hM using fun j => (hA j).2.1.exists_isGreatest (hA j).1
  have hmM : ∀ j, m j ≤ M j := fun j => (hm j).2 (hM j).1
  set γ := schneiderIndex (∑ j, A j) with hγ
  have hγ0 : 0 ≤ γ := index_nonneg _
  let σ : Equiv.Perm (Fin k) := Tuple.sort (fun j => r (c j))
  have hσ : Monotone (fun j => r (c (σ j))) := Tuple.monotone_sort (fun j => r (c j))
  refine (ciInf_le (Set.finite_range _).bddBelow σ).trans ?_
  set S := ∑ j : Fin k, 2 ^ (j : ℕ) * r (c (σ j)) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (r_nonneg (hc _))
  have h2k : (2 : ℝ) ≤ 2 ^ k := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hden : 0 < 2 ^ k - 1 + S := by linarith
  have hD0 : 0 ≤ ∑ j, (M j - m j) := Finset.sum_nonneg fun j _ => sub_nonneg.2 (hmM j)
  rw [div_le_iff₀ hden]
  rcases hD0.eq_or_lt with hD | hD
  · -- all sets are singletons
    have hz : ∀ j, M j = m j := fun j => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.2 (hmM j))).1 hD.symm j
        (Finset.mem_univ j)
      linarith
    have hcz : ∀ j, c j = 0 := fun j => by
      rw [← (hA j).2.2]
      exact index_singletonlike (hm j) (hz j ▸ hM j)
    have : S = 2 ^ k - 1 := by
      rw [hS, ← sum_two_pow]
      exact Finset.sum_congr rfl fun j _ => by simp [hcz, r]
    have := mul_nonneg hγ0 hden.le
    linarith
  · have hcov := covering_index A m M (fun j => (hA j).2.1) hm hM
    rw [← hγ] at hcov
    have h := lp k (fun j => 1 + r (c (σ j)))
      (fun j => (1 + c (σ j)) * (M (σ j) - m (σ j)) / 2) ((1 + γ) * ∑ j, (M j - m j))
      (fun i j hij => add_le_add_right (hσ hij) 1)
      (fun j => add_nonneg zero_le_one (r_nonneg (hc _)))
      (fun T => by
        have := hcov (T.map σ.toEmbedding)
        rw [Finset.sum_map, Finset.card_map] at this
        simpa [(hA _).2.2] using this)
    have e1 : ∑ j, (1 + r (c (σ j))) * ((1 + c (σ j)) * (M (σ j) - m (σ j)) / 2) =
        ∑ j, (M j - m j) := by
      rw [← Equiv.sum_comp σ (fun j => M j - m j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : (0 : ℝ) < 1 + c (σ j) := by linarith [(hc (σ j)).1]
      unfold r
      field_simp
      ring
    have e2 : ∑ j : Fin k, (2 : ℝ) ^ (j : ℕ) * (1 + r (c (σ j))) = 2 ^ k - 1 + S := by
      rw [← sum_two_pow, hS, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e2] at h
    have h' : 2 ^ k ≤ (1 + γ) * (2 ^ k - 1 + S) := by
      by_contra hcon
      push Not at hcon
      have := mul_lt_mul_of_pos_right hcon hD
      linarith
    linarith

/-! ### The extremal example -/

/-- `N` equally spaced intervals of length `L` at distance `s`. -/
def blocks (N : ℕ) (s L : ℝ) : Set ℝ := {x | ∃ i : ℕ, i < N ∧ i * s ≤ x ∧ x ≤ i * s + L}

lemma blocks_least {N : ℕ} {s L : ℝ} (hN : 2 ≤ N) (hs : 0 < s) (hL : 0 ≤ L) :
    IsLeast (blocks N s L) 0 := by
  constructor
  · exact ⟨0, by omega, by simp, by simpa using hL⟩
  · rintro x ⟨i, _, h, _⟩
    exact le_trans (by positivity) h

lemma blocks_greatest {N : ℕ} {s L : ℝ} (hN : 2 ≤ N) (hs : 0 < s) (hL : 0 ≤ L) :
    IsGreatest (blocks N s L) ((N - 1) * s + L) := by
  constructor
  · refine ⟨N - 1, by omega, ?_, ?_⟩ <;> rw [Nat.cast_sub (by omega)] <;> simp [hL]
  · rintro x ⟨i, hi, _, h⟩
    have : (i : ℝ) ≤ N - 1 := by
      have : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
      linarith
    have := mul_le_mul_of_nonneg_right this hs.le
    linarith

lemma blocks_compact (N : ℕ) (s L : ℝ) : IsCompact (blocks N s L) := by
  have : blocks N s L = ⋃ i ∈ Finset.range N, Set.Icc ((i : ℝ) * s) (i * s + L) := by
    ext x; simp [blocks]
  rw [this]
  exact (Finset.range N).isCompact_biUnion fun i _ => isCompact_Icc

lemma blocks_index {N : ℕ} {s L : ℝ} (hN : 2 ≤ N) (hs : 0 < s) (hL : 0 ≤ L) :
    schneiderIndex (blocks N s L) = max 0 ((s - L) / ((N - 1) * s + L)) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hD : 0 < ((N : ℝ) - 1) * s + L := by nlinarith
  have hhull := hull_eq (blocks_least hN hs hL) (blocks_greatest hN hs hL)
  apply le_antisymm
  · refine csInf_le (index_set_bdd _) ⟨le_max_left _ _, ?_⟩
    set t := max 0 ((s - L) / ((N - 1) * s + L)) with ht
    have ht0 : 0 ≤ t := le_max_left _ _
    have ht1 : s - L ≤ t * ((N - 1) * s + L) := by
      rw [← div_le_iff₀ hD]; exact le_max_right _ _
    rw [hhull]
    have : blocks N s L + t • Set.Icc 0 (((N : ℝ) - 1) * s + L) =
        Set.Icc 0 (((N : ℝ) - 1) * s + L + t * (((N : ℝ) - 1) * s + L)) := by
      ext x
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        rw [mem_smul_Icc ht0 hD.le] at hb
        have h1 := (blocks_least hN hs hL).2 ha
        have h2 := (blocks_greatest hN hs hL).2 ha
        rw [mul_zero] at hb
        exact ⟨add_nonneg h1 hb.1, add_le_add h2 hb.2⟩
      · rintro ⟨h1, h2⟩
        -- choose the block
        have : ∃ i : ℕ, i < N ∧ i * s ≤ x ∧ x ≤ i * s + L + t * ((N - 1) * s + L) := by
          by_cases hx : x < (N - 1) * s
          · refine ⟨⌊x / s⌋₊, ?_, ?_, ?_⟩
            · rw [Nat.floor_lt (div_nonneg h1 hs.le), div_lt_iff₀ hs]
              nlinarith
            · rw [← le_div_iff₀ hs]; exact Nat.floor_le (div_nonneg h1 hs.le)
            · have := Nat.lt_floor_add_one (x / s)
              rw [div_lt_iff₀ hs] at this
              nlinarith
          · push Not at hx
            refine ⟨N - 1, by omega, ?_, ?_⟩ <;> rw [Nat.cast_sub (by omega)] <;> push_cast
            · exact hx
            · exact h2
        obtain ⟨i, hi, h3, h4⟩ := this
        refine ⟨min x (i * s + L), ⟨i, hi, le_min h3 (by linarith), min_le_right _ _⟩,
          x - min x (i * s + L), ?_, by simp⟩
        rw [mem_smul_Icc ht0 hD.le, mul_zero]
        refine ⟨sub_nonneg.2 (min_le_left _ _), ?_⟩
        rcases min_cases x (i * s + L) with h | h
        · rw [h.1, sub_self]; exact mul_nonneg ht0 hD.le
        · rw [h.1]; linarith
    rw [this]
    exact convex_Icc _ _
  · refine le_csInf (index_set_nonempty (blocks_compact N s L)
      ⟨0, (blocks_least hN hs hL).1⟩) ?_
    rintro t ⟨ht0, hconv⟩
    refine max_le ht0 ?_
    rw [div_le_iff₀ hD]
    by_contra hcon
    push Not at hcon
    rw [hhull] at hconv
    have htD : 0 ≤ t * (((N : ℝ) - 1) * s + L) := mul_nonneg ht0 hD.le
    have m1 : (0 : ℝ) ∈ blocks N s L + t • Set.Icc 0 (((N : ℝ) - 1) * s + L) :=
      ⟨0, (blocks_least hN hs hL).1, 0, (mem_smul_Icc ht0 hD.le _).2 ⟨by simp, htD⟩, by simp⟩
    have m2 : ((N : ℝ) - 1) * s + L + 0 ∈
        blocks N s L + t • Set.Icc 0 (((N : ℝ) - 1) * s + L) :=
      ⟨_, (blocks_greatest hN hs hL).1, 0, (mem_smul_Icc ht0 hD.le _).2 ⟨by simp, htD⟩, rfl⟩
    have hmid := hconv.ordConnected.out m1 m2
      (show (L + t * (((N : ℝ) - 1) * s + L) + s) / 2 ∈ Set.Icc _ _ from
        ⟨by linarith, by nlinarith⟩)
    obtain ⟨a, ⟨i, hi, h1, h2⟩, b, hb, hab⟩ := hmid
    rw [mem_smul_Icc ht0 hD.le, mul_zero] at hb
    simp only at hab
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [Nat.cast_zero, zero_mul, zero_add] at h2
      linarith [hb.2]
    · have : (1 : ℝ) ≤ i := by exact_mod_cast hi0
      have := mul_le_mul_of_nonneg_right this hs.le
      linarith [hb.1]

lemma blocks_add (N : ℕ) (L l : ℝ) (hL : 0 ≤ L) (hl : 0 ≤ l) :
    blocks N 1 L + blocks 2 (N : ℝ) l = blocks (2 * N) 1 (L + l) := by
  ext x
  constructor
  · rintro ⟨a, ⟨i, hi, h1, h2⟩, b, ⟨e, he, h3, h4⟩, rfl⟩
    refine ⟨i + e * N, ?_, ?_, ?_⟩
    · have : e * N ≤ 1 * N := Nat.mul_le_mul_right _ (by omega)
      omega
    · push_cast; simp only; linarith
    · push_cast; simp only; linarith
  · rintro ⟨i, hi, h1, h2⟩
    have : ∃ i' e : ℕ, i' < N ∧ e < 2 ∧ i = i' + e * N := by
      by_cases h : i < N
      · exact ⟨i, 0, h, by omega, by simp⟩
      · exact ⟨i - N, 1, by omega, by omega, by omega⟩
    obtain ⟨i', e, hi', he, rfl⟩ := this
    push_cast at h1 h2
    refine ⟨i' + min (x - (i' + e * N)) L, ⟨i', hi', ?_, ?_⟩,
      e * N + (x - (i' + e * N) - min (x - (i' + e * N)) L), ⟨e, he, ?_, ?_⟩, by ring⟩
    · have : 0 ≤ min (x - (i' + e * N)) L := le_min (by linarith) hL
      linarith
    · linarith [min_le_right (x - ((i' : ℝ) + e * N)) L]
    · linarith [min_le_left (x - ((i' : ℝ) + e * N)) L]
    · rcases min_cases (x - ((i' : ℝ) + e * N)) L with h | h <;> rw [h.1] <;> linarith

lemma blocks_sum : ∀ (k : ℕ) (ρ : Fin k → ℝ), (∀ j, 0 ≤ ρ j) →
    ∑ j : Fin k, blocks 2 (2 ^ (j : ℕ)) (2 ^ (j : ℕ) * ρ j) =
      blocks (2 ^ k) 1 (∑ j : Fin k, 2 ^ (j : ℕ) * ρ j) := by
  intro k
  induction k with
  | zero =>
    intro ρ _
    ext x
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Set.mem_zero, blocks, pow_zero,
      Nat.lt_one_iff, Set.mem_setOf_eq, exists_eq_left]
    constructor
    · rintro rfl; simp
    · rintro ⟨a, b⟩; simp at a b; linarith
  | succ k ih =>
    intro ρ hρ
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (fun j => ρ j.castSucc) (fun j => hρ _)]
    have := blocks_add (2 ^ k) (∑ j : Fin k, 2 ^ (j : ℕ) * ρ j.castSucc)
      (2 ^ k * ρ (Fin.last k))
      (Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hρ _))
      (mul_nonneg (by positivity) (hρ _))
    push_cast at this
    rw [this, pow_succ, mul_comm (2 ^ k) 2]

lemma attained (k : ℕ) (hk : 1 ≤ k) (c : Fin k → ℝ) (hc : ∀ j, c j ∈ Set.Icc (0 : ℝ) 1) :
    ∃ A : Fin k → Set ℝ,
      (∀ j, (A j).Nonempty ∧ IsCompact (A j) ∧ schneiderIndex (A j) = c j) ∧
      candidate k c = schneiderIndex (∑ j, A j) := by
  obtain ⟨σ, hσ⟩ := exists_eq_ciInf_of_finite (f := fun σ : Equiv.Perm (Fin k) =>
    (1 - ∑ j : Fin k, 2 ^ (j : ℕ) * r (c (σ j))) /
      (2 ^ k - 1 + ∑ j : Fin k, 2 ^ (j : ℕ) * r (c (σ j))))
  have hpos : ∀ n : ℕ, (0 : ℝ) < 2 ^ n := fun n => by positivity
  refine ⟨fun i => blocks 2 (2 ^ (σ.symm i : ℕ)) (2 ^ (σ.symm i : ℕ) * r (c i)), fun i => ?_, ?_⟩
  · have hL : 0 ≤ 2 ^ (σ.symm i : ℕ) * r (c i) := mul_nonneg (hpos _).le (r_nonneg (hc i))
    refine ⟨⟨0, (blocks_least le_rfl (hpos _) hL).1⟩, blocks_compact _ _ _, ?_⟩
    rw [blocks_index le_rfl (hpos _) hL]
    have h1 : (0 : ℝ) < 1 + c i := by linarith [(hc i).1]
    have : ((2 : ℝ) ^ (σ.symm i : ℕ) - 2 ^ (σ.symm i : ℕ) * r (c i)) /
        ((((2 : ℕ) : ℝ) - 1) * 2 ^ (σ.symm i : ℕ) + 2 ^ (σ.symm i : ℕ) * r (c i)) = c i := by
      have hP := hpos (σ.symm i : ℕ)
      have hr : 0 ≤ r (c i) := r_nonneg (hc i)
      rw [div_eq_iff (by push_cast; nlinarith)]
      have hr2 : r (c i) * (1 + c i) = 1 - c i := by unfold r; field_simp
      push_cast
      linear_combination (-(2 : ℝ) ^ (σ.symm i : ℕ)) * hr2
    rw [this]
    exact max_eq_right (hc i).1
  · have e : ∑ i, blocks 2 (2 ^ (σ.symm i : ℕ)) (2 ^ (σ.symm i : ℕ) * r (c i)) =
        blocks (2 ^ k) 1 (∑ j : Fin k, 2 ^ (j : ℕ) * r (c (σ j))) := by
      rw [← blocks_sum k (fun j => r (c (σ j))) (fun j => r_nonneg (hc _)), ← Equiv.sum_comp σ]
      simp
    rw [e, blocks_index ?_ one_pos
      (Finset.sum_nonneg fun j _ => mul_nonneg (hpos _).le (r_nonneg (hc _)))]
    · unfold candidate
      rw [← hσ]
      push_cast
      rw [mul_one]
    · calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk

/-- The candidate of Proposition 2.1 is the solution of Problem 2.2. -/
theorem solution : Statement := by
  intro k hk c hc
  refine ⟨attained k hk c hc, ?_⟩
  rintro x ⟨A, hA, rfl⟩
  exact lower_bound k hk c hc A hA

end Swarm
