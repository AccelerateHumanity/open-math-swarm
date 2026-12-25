import Mathlib

namespace Swarm

/-- The largest part of a nonempty multiset of naturals belongs to it. -/
theorem sup_mem_self (s : Multiset ℕ) (h : s ≠ 0) : s.sup ∈ s := by
  induction s using Multiset.induction with
  | empty => exact absurd rfl h
  | cons a s ih =>
    rw [Multiset.sup_cons]
    by_cases hs : s = 0
    · subst hs; simp
    · rcases le_total a s.sup with h1 | h1
      · rw [sup_eq_right.mpr h1]; exact Multiset.mem_cons_of_mem (ih hs)
      · rw [sup_eq_left.mpr h1]; exact Multiset.mem_cons_self a s

/-- The blocks of an odd partition (given as the multiset of its parts), formed from the largest
part down: if `t` is the largest part, all parts equal to `t` or to `t - 2` form a block; this
block is removed and the procedure is repeated with the remaining parts. -/
def blocks (s : Multiset ℕ) : Multiset (Multiset ℕ) :=
  if h : s = 0 then 0
  else
    (s.filter fun x => x = s.sup ∨ x + 2 = s.sup) ::ₘ
      blocks (s.filter fun x => ¬ (x = s.sup ∨ x + 2 = s.sup))
termination_by s.card
decreasing_by
  apply Multiset.card_lt_card
  refine lt_of_le_of_ne (Multiset.filter_le _ _) fun h1 => ?_
  have h2 := sup_mem_self s h
  rw [← h1] at h2
  exact (Multiset.mem_filter.mp h2).2 (Or.inl (by rw [h1]))

/-- The weight of a block: 1 if it is a block with only 1's, and 2 otherwise. -/
def weight (B : Multiset ℕ) : ℕ := if ∀ x ∈ B, x = 1 then 1 else 2

/-- The block odd index `b_o`: the sum of the weights of the blocks. -/
def blockOddIndex (s : Multiset ℕ) : ℕ := ((blocks s).map weight).sum

/-- The operation `τ` on one block: in a block of weight 1 a part 1 is removed; in a block of
weight 2 with largest part `t`, one part `t` is changed to `t - 2`. -/
def tauBlock (B : Multiset ℕ) : Multiset ℕ :=
  if ∀ x ∈ B, x = 1 then B.erase 1 else (B.sup - 2) ::ₘ B.erase B.sup

/-- The operation `τ` on an odd partition: apply `τ` to every block. -/
def tau (s : Multiset ℕ) : Multiset ℕ := ((blocks s).map tauBlock).sum

/-- The map `φ` from odd partitions to distinct partitions. With
`s(λ) = (b_o(λ), b_o(τ(λ)), b_o(τ²(λ)), ...)`, the partition `φ(λ) = (π₁, π₂, ..., π_k)` has
`π_i = ` the number of entries of `s(λ)` that are at least `i`. As `s(λ)` is weakly decreasing,
its largest entry, the number `k` of (nonzero) parts of `φ(λ)`, is `b_o(λ)`. (The list below is
indexed from 0. Once `τ` has emptied the partition, `b_o` is 0, which is never counted.) -/
noncomputable def phi (s : Multiset ℕ) : List ℕ :=
  (List.range (blockOddIndex s)).map
    fun i => {u : ℕ | i + 1 ≤ blockOddIndex (tau^[u] s)}.ncard

/-- The part `π_i`, `i ≥ 1`, of a partition `π = (π₁, ..., π_k)`, with `π_i = 0` for `i > k`. -/
def part (π : List ℕ) (i : ℕ) : ℕ := π.getD (i - 1) 0

/-- `m_i = π_i - π_{i+1}`. -/
def diff (π : List ℕ) (i : ℕ) : ℕ := part π i - part π (i + 1)

/-- The lecture hall length `ℓ_h(π)`: the least `N` such that `π`, extended by zeros to
length `N`, is a lecture hall partition, i.e.
`π₁ / N ≥ π₂ / (N - 1) ≥ ... ≥ π_N / 1`. -/
noncomputable def lectureHallLength (π : List ℕ) : ℕ :=
  sInf {N : ℕ | π.length ≤ N ∧ ∀ i, 1 ≤ i → i < N →
    (part π (i + 1) : ℚ) / ((N - i : ℕ) : ℚ) ≤ (part π i : ℚ) / ((N - i + 1 : ℕ) : ℚ)}

/-- Condition (a) in the definition of the lecture hall position:
`⌈π_j / m_j⌉ + j - 1 = ℓ_h(π)`, where `1 ≤ j ≤ k`. -/
def Attains (π : List ℕ) (j : ℕ) : Prop :=
  1 ≤ j ∧ j ≤ π.length ∧
    ⌈(part π j : ℚ) / (diff π j : ℚ)⌉₊ + j - 1 = lectureHallLength π

/-- `r_i = π_i - (ℓ_h(π) - i) m_i`, used in condition (b). -/
noncomputable def rem (π : List ℕ) (i : ℕ) : ℤ :=
  (part π i : ℤ) - ((lectureHallLength π : ℤ) - i) * (diff π i : ℤ)

/-- The lecture hall position: the smallest `j` (condition (c)) with (a)
`⌈π_j / m_j⌉ + j - 1 = ℓ_h(π)` and (b) `r_j ≥ r_i` for every `i` that also satisfies (a). -/
noncomputable def lectureHallPosition (π : List ℕ) : ℕ :=
  sInf {j : ℕ | Attains π j ∧ ∀ i, Attains π i → rem π i ≤ rem π j}

/-- `r_π ≡ π_j (mod m_j)` with `1 ≤ r_π ≤ m_j`, where `j` is the lecture hall position. -/
noncomputable def rPi (π : List ℕ) : ℕ :=
  if part π (lectureHallPosition π) % diff π (lectureHallPosition π) = 0
  then diff π (lectureHallPosition π)
  else part π (lectureHallPosition π) % diff π (lectureHallPosition π)

/-- Conjecture 8.2 of A.Y.Z. Wang and L. Zhang, "Euler's partition theorem and lecture hall
partition theorem", arXiv:2607.16690: if `λ` is an odd partition (of some `n > 0`) whose largest
part occurs exactly `r` times and `π = φ(λ)`, then `r = r_π`. -/
def Statement : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ p ∈ Nat.Partition.odds n, ∀ r : ℕ,
    p.parts.count p.parts.sup = r → r = rPi (phi p.parts)

/-! ### Blocks in terms of their largest parts -/

/-- Number of tops above `t`, twice, plus one if `t` is a top. -/
def lev (D : Finset ℕ) (t : ℕ) : ℕ := 2 * (D.filter (t < ·)).card + if t ∈ D then 1 else 0

theorem count_filter_ite (s : Multiset ℕ) (p : ℕ → Prop) [DecidablePred p] (v : ℕ) :
    (s.filter p).count v = if p v then s.count v else 0 := Multiset.count_filter

theorem blocks_spec : ∀ (c : ℕ) (s : Multiset ℕ), s.card ≤ c → (∀ x ∈ s, Odd x) →
    ∃ D : Finset ℕ, (∀ t, t ∈ D ↔ t ∈ s ∧ t + 2 ∉ D) ∧ blockOddIndex s = lev D 1 ∧
      (∀ v, (tau s).count v + (if v ∈ D then 1 else 0)
        = s.count v + (if v + 2 ∈ D then 1 else 0)) ∧
      (tau s).sum + blockOddIndex s = s.sum := by
  intro c
  induction c with
  | zero =>
    intro s hs _
    have : s = 0 := Multiset.card_eq_zero.mp (by omega)
    subst this
    refine ⟨∅, by simp, ?_, ?_, ?_⟩ <;> simp [blockOddIndex, tau, blocks, lev]
  | succ c ih =>
    intro s hs hodd
    by_cases h0 : s = 0
    · exact ih s (by simp [h0]) hodd
    have hmem := sup_mem_self s h0
    have hmax : ∀ x ∈ s, x ≤ s.sup := fun x hx => Multiset.le_sup hx
    have hbl : blocks s = (s.filter fun x => x = s.sup ∨ x + 2 = s.sup) ::ₘ
      blocks (s.filter fun x => ¬ (x = s.sup ∨ x + 2 = s.sup)) := by
      rw [blocks]; simp [h0]
    generalize s.sup = t at *
    have hB : ∃ B, B = s.filter fun x => x = t ∨ x + 2 = t := ⟨_, rfl⟩
    have hR : ∃ R, R = s.filter fun x => ¬ (x = t ∨ x + 2 = t) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ := hB
    obtain ⟨R, hR⟩ := hR
    rw [← hB, ← hR] at hbl
    have hsum : B + R = s := by rw [hB, hR]; exact Multiset.filter_add_not _ _
    have htB : t ∈ B := by rw [hB]; exact Multiset.mem_filter.mpr ⟨hmem, Or.inl rfl⟩
    have hBcard : 0 < B.card := Multiset.card_pos_iff_exists_mem.mpr ⟨t, htB⟩
    have hRcard : R.card ≤ c := by
      have := congrArg Multiset.card hsum
      rw [Multiset.card_add] at this; omega
    have hRs : ∀ x, x ∈ R ↔ x ∈ s ∧ ¬ (x = t ∨ x + 2 = t) := by
      intro x; rw [hR]; exact Multiset.mem_filter
    have hBs : ∀ x, x ∈ B ↔ x ∈ s ∧ (x = t ∨ x + 2 = t) := by
      intro x; rw [hB]; exact Multiset.mem_filter
    obtain ⟨D, hD, hb, hc, hS⟩ := ih R hRcard fun x hx => hodd x ((hRs x).1 hx).1
    have htodd := hodd t hmem
    have hsm : ∀ x ∈ D, x + 4 ≤ t := by
      intro x hx
      have h1 := (hRs x).1 ((hD x).1 hx).1
      have h2 := hodd x h1.1
      have h3 := hmax x h1.1
      obtain ⟨a, ha⟩ := h2
      obtain ⟨b, hb⟩ := htodd
      omega
    have hsupB : B.sup = t := by
      apply le_antisymm
      · exact Multiset.sup_le.mpr fun x hx => hmax x ((hBs x).1 hx).1
      · exact Multiset.le_sup htB
    have hall : (∀ x ∈ B, x = 1) ↔ t = 1 := by
      constructor
      · intro h; exact h t htB
      · intro h x hx
        rcases ((hBs x).1 hx).2 with h | h <;> omega
    have hbo : blockOddIndex s = weight B + blockOddIndex R := by
      simp [blockOddIndex, hbl]
    have htau : tau s = tauBlock B + tau R := by simp [tau, hbl]
    have htD : t ∉ D := fun h => by have := hsm t h; omega
    have hcB : ∀ v, s.count v = B.count v + R.count v := by
      intro v; rw [← hsum, Multiset.count_add]
    have htpos : 1 ≤ t := by obtain ⟨b, hb⟩ := htodd; omega
    have hSs : s.sum = B.sum + R.sum := by rw [← hsum, Multiset.sum_add]
    have hBsum : B.sum = t + (B.erase t).sum := by
      rw [← Multiset.sum_cons, Multiset.cons_erase htB]
    refine ⟨insert t D, ?_, ?_, ?_, ?_⟩
    · intro v
      by_cases hv : v = t
      · subst hv
        have : v + 2 ∉ D := fun h => by have := hsm _ h; omega
        simp [hmem, this]
      · by_cases hv2 : v + 2 = t
        · have : v ∉ D := fun h => by have := hsm _ h; omega
          simp [hv, hv2, this]
        · simp only [Finset.mem_insert, hv, hv2, false_or]
          rw [hD v, hRs v]; simp [hv, hv2]
    · rw [hbo, hb, weight]
      by_cases ht1 : t = 1
      · have hDe : D = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro x hx; have := hsm x hx; omega
        rw [ite_eq_left (hall.2 ht1), hDe, ht1]; simp [lev]
      · rw [ite_eq_right (fun h => ht1 (hall.1 h))]
        have h1t : 1 < t := by omega
        have : (insert t D).filter (1 < ·) = insert t (D.filter (1 < ·)) := by
          rw [Finset.filter_insert, ite_eq_left h1t]
        rw [lev, lev, this, Finset.card_insert_of_notMem (by simp [htD])]
        have h1 : (1 ∈ insert t D) ↔ 1 ∈ D := by
          rw [Finset.mem_insert]; constructor
          · rintro (h | h)
            · omega
            · exact h
          · exact Or.inr
        simp only [h1]; ring
    · intro v
      have hcv := hc v
      rw [htau, Multiset.count_add, hcB v]
      have hBt : 1 ≤ B.count t := Multiset.one_le_count_iff_mem.mpr htB
      have key : (tauBlock B).count v + (if v = t then 1 else 0)
          = B.count v + (if v + 2 = t then 1 else 0) := by
        unfold tauBlock
        by_cases ht1 : t = 1
        · rw [ite_eq_left (hall.2 ht1), ← ht1]
          have : v + 2 ≠ t := by omega
          by_cases hv : v = t
          · subst hv; rw [Multiset.count_erase_self]; simp; omega
          · rw [Multiset.count_erase_of_ne hv]; simp [hv, this]
        · rw [ite_eq_right (fun h => ht1 (hall.1 h)), hsupB, Multiset.count_cons]
          have h3 : 3 ≤ t := by obtain ⟨b, hb⟩ := htodd; omega
          by_cases hv : v = t
          · subst hv; rw [Multiset.count_erase_self]
            have e1 : ¬ (v = v - 2) := by omega
            simp [e1]; omega
          · rw [Multiset.count_erase_of_ne hv]
            by_cases hv2 : v + 2 = t
            · have : v = t - 2 := by omega
              simp [hv, hv2, ← this]
            · have : ¬ v = t - 2 := by omega
              simp [hv, hv2, this]
      have e1 : (if v ∈ insert t D then 1 else 0)
          = (if v = t then 1 else 0) + (if v ∈ D then 1 else 0) := by
        by_cases hv : v = t
        · subst hv; simp [htD]
        · simp [hv]
      have e2 : (if v + 2 ∈ insert t D then 1 else 0)
          = (if v + 2 = t then 1 else 0) + (if v + 2 ∈ D then 1 else 0) := by
        by_cases hv : v + 2 = t
        · rw [hv]; simp [htD]
        · simp [hv]
      rw [e1, e2]; omega
    · rw [htau, hbo, Multiset.sum_add, hSs, hBsum]
      have : (tauBlock B).sum + weight B = t + (B.erase t).sum := by
        unfold tauBlock weight
        by_cases ht1 : t = 1
        · rw [ite_eq_left (hall.2 ht1), ite_eq_left (hall.2 ht1), ht1]; omega
        · rw [ite_eq_right (fun h => ht1 (hall.1 h)), ite_eq_right (fun h => ht1 (hall.1 h)), hsupB,
            Multiset.sum_cons]
          have h3 : 3 ≤ t := by obtain ⟨b, hb⟩ := htodd; omega
          omega
      omega

theorem exists_tops (s : Multiset ℕ) : ∃ D : Finset ℕ, (∀ x ∈ s, Odd x) →
    (∀ t, t ∈ D ↔ t ∈ s ∧ t + 2 ∉ D) ∧ blockOddIndex s = lev D 1 ∧
      (∀ v, (tau s).count v + (if v ∈ D then 1 else 0)
        = s.count v + (if v + 2 ∈ D then 1 else 0)) ∧
      (tau s).sum + blockOddIndex s = s.sum := by
  by_cases h : ∀ x ∈ s, Odd x
  · obtain ⟨D, hD⟩ := blocks_spec _ s le_rfl h
    exact ⟨D, fun _ => hD⟩
  · exact ⟨∅, fun h' => absurd h' h⟩

/-- The set of the largest parts of the blocks. -/
noncomputable def tops (s : Multiset ℕ) : Finset ℕ := (exists_tops s).choose

theorem mem_tops {s : Multiset ℕ} (h : ∀ x ∈ s, Odd x) (t : ℕ) :
    t ∈ tops s ↔ t ∈ s ∧ t + 2 ∉ tops s := ((exists_tops s).choose_spec h).1 t

theorem bo_eq {s : Multiset ℕ} (h : ∀ x ∈ s, Odd x) : blockOddIndex s = lev (tops s) 1 :=
  ((exists_tops s).choose_spec h).2.1

theorem count_tau {s : Multiset ℕ} (h : ∀ x ∈ s, Odd x) (v : ℕ) :
    (tau s).count v + (if v ∈ tops s then 1 else 0)
      = s.count v + (if v + 2 ∈ tops s then 1 else 0) :=
  ((exists_tops s).choose_spec h).2.2.1 v

theorem sum_tau {s : Multiset ℕ} (h : ∀ x ∈ s, Odd x) :
    (tau s).sum + blockOddIndex s = s.sum := ((exists_tops s).choose_spec h).2.2.2

theorem odd_tau {s : Multiset ℕ} (h : ∀ x ∈ s, Odd x) : ∀ x ∈ tau s, Odd x := by
  intro x hx
  have h1 := count_tau h x
  have h2 := Multiset.one_le_count_iff_mem.mpr hx
  by_cases h3 : x + 2 ∈ tops s
  · have := h _ ((mem_tops h _).1 h3).1
    obtain ⟨a, ha⟩ := this
    exact ⟨a - 1, by omega⟩
  · rw [ite_eq_right h3] at h1
    exact h x (Multiset.one_le_count_iff_mem.mp (by omega))

theorem lev_step (D : Finset ℕ) (t : ℕ) (h : ∀ x ∈ D, x % 2 = t % 2) :
    lev D t = lev D (t + 2) + (if t + 2 ∈ D then 1 else 0) + (if t ∈ D then 1 else 0) := by
  unfold lev
  by_cases h2 : t + 2 ∈ D
  · have : D.filter (t < ·) = insert (t + 2) (D.filter (t + 2 < ·)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨a, b⟩
        have := h x a
        by_cases hx : x = t + 2
        · exact Or.inl hx
        · exact Or.inr ⟨a, by omega⟩
      · rintro (a | ⟨a, b⟩)
        · exact ⟨a ▸ h2, by omega⟩
        · exact ⟨a, by omega⟩
    rw [this, Finset.card_insert_of_notMem (by simp)]
    simp [h2]; ring
  · have : D.filter (t < ·) = D.filter (t + 2 < ·) := by
      apply Finset.filter_congr
      intro x hx
      have := h x hx
      have h3 : x ≠ t + 2 := fun h => h2 (h ▸ hx)
      constructor <;> intro <;> omega
    rw [this]; simp [h2]

theorem tops_mod {s : Multiset ℕ} (h : ∀ x ∈ s, Odd x) {t : ℕ} (ht : t % 2 = 1) :
    ∀ x ∈ tops s, x % 2 = t % 2 := by
  intro x hx
  have := Nat.odd_iff.mp (h x ((mem_tops h x).1 hx).1)
  omega

/-- The level counter of a partition. -/
noncomputable def bt (t : ℕ) (s : Multiset ℕ) : ℕ := lev (tops s) t

theorem bt_step {s : Multiset ℕ} (h : ∀ x ∈ s, Odd x) {t : ℕ} (ht : t % 2 = 1) :
    bt t s = bt (t + 2) s + (if t + 2 ∈ tops s then 1 else 0) + (if t ∈ tops s then 1 else 0) :=
  lev_step _ _ (tops_mod h ht)

theorem bt_zero_of_large {s : Multiset ℕ} (h : ∀ x ∈ s, Odd x) {t : ℕ} (ht : ∀ x ∈ s, x < t) :
    bt t s = 0 ∧ t ∉ tops s := by
  have h1 : ∀ x ∈ tops s, x < t := fun x hx => ht x ((mem_tops h x).1 hx).1
  have h2 : t ∉ tops s := fun h => lt_irrefl _ (h1 t h)
  refine ⟨?_, h2⟩
  unfold bt lev
  rw [Finset.filter_eq_empty_iff.mpr (fun x hx => not_lt.mpr (h1 x hx).le)]
  simp [h2]

/-- One step of `τ` lowers each level counter by 0 or 1. -/
theorem bt_tau {s : Multiset ℕ} (h : ∀ x ∈ s, Odd x) : ∀ (c t : ℕ), t % 2 = 1 →
    s.sup + (tau s).sup < t + 2 * c →
    bt t s = bt t (tau s) + (if (t ∈ tops s ↔ t ∈ tops (tau s)) then 0 else 1) := by
  have h' := odd_tau h
  intro c
  induction c with
  | zero =>
    intro t _ hlt
    have a := bt_zero_of_large h (t := t) fun x hx => by
      have := Multiset.le_sup hx; omega
    have b := bt_zero_of_large h' (t := t) fun x hx => by
      have := Multiset.le_sup hx; omega
    simp [a, b]
  | succ c ih =>
    intro t ht hlt
    have i := ih (t + 2) (by omega) (by omega)
    have s1 := bt_step h ht
    have s2 := bt_step h' ht
    have m1 := mem_tops h t
    have m2 := mem_tops h' t
    have ct := count_tau h t
    have c1 : t ∈ s ↔ 1 ≤ s.count t := Multiset.one_le_count_iff_mem.symm
    have c2 : t ∈ tau s ↔ 1 ≤ (tau s).count t := Multiset.one_le_count_iff_mem.symm
    rw [c1] at m1
    rw [c2] at m2
    by_cases p1 : t ∈ tops s <;> by_cases p2 : t ∈ tops (tau s) <;>
      by_cases p3 : t + 2 ∈ tops s <;> by_cases p4 : t + 2 ∈ tops (tau s) <;>
      simp only [p1, p2, p3, p4, ite_true, ite_false, iff_true, iff_false, true_iff, false_iff,
        not_true_eq_false, not_false_eq_true, and_true, and_false] at i s1 s2 m1 m2 ct ⊢ <;> omega

/-! ### Counting along the orbit -/

/-- Number of `u < n` such that `p` holds for `τ^u s`. -/
noncomputable def cnt (p : Multiset ℕ → Prop) : ℕ → Multiset ℕ → ℕ
  | 0, _ => 0
  | n + 1, s => (open Classical in if p s then 1 else 0) + cnt p n (tau s)

/-- The invariants of one level: `N j` steps have counter `j`, of these `d j` are idle;
`i` is the present counter and `H` the present multiplicity. -/
structure Inv (N d : ℕ → ℕ) (i H : ℕ) : Prop where
  h0 : i = 0 → H = 0
  pos : ∀ j, 1 ≤ j → j ≤ i → 1 ≤ N j
  zer : ∀ j, i < j → N j = 0
  dle : ∀ j, d j ≤ N j
  dodd : ∀ j, j % 2 = 1 → d j = 0
  o1 : i % 2 = 1 → N i ≤ H
  o2 : i % 2 = 1 → (i = 1 ∨ 0 < d (i - 1)) → H ≤ N i
  e1 : i % 2 = 0 → 2 ≤ i → N (i - 1) + d i ≤ H + N i
  e2 : i % 2 = 0 → 0 < d i → H = 0
  e3 : i % 2 = 0 → 2 ≤ i → (i = 2 ∨ 0 < d (i - 2)) → H + N i ≤ N (i - 1) + d i
  g1 : ∀ j, j % 2 = 0 → 2 ≤ j → 0 < d j → N (j - 1) + d j ≤ N j
  g2 : ∀ j, j % 2 = 0 → 2 ≤ j → (j = 2 ∨ 0 < d (j - 2)) → N j ≤ N (j - 1) + d j

theorem Inv.nil : Inv (fun _ => 0) (fun _ => 0) 0 0 := by
  constructor <;> intros <;> simp_all

theorem Inv.up {N d N' d' : ℕ → ℕ} {i H i' H' : ℕ} (I : Inv N d i H)
    (hi : i' = i ∨ i' = i + 1) (hodd : i' % 2 = 1) (hH : H' = H + 1)
    (hN : ∀ j, N' j = (if i' = j then 1 else 0) + N j) (hd : ∀ j, d' j = d j) :
    Inv N' d' i' H' := by
  have hNi := hN i'
  rw [ite_eq_left rfl] at hNi
  have hNo : ∀ j, j ≠ i' → N' j = N j := fun j hj => by
    rw [hN, ite_eq_right (Ne.symm hj)]; omega
  have hge : ∀ j, N j ≤ N' j := fun j => by rw [hN]; omega
  constructor
  · omega
  · intro j h1 h2
    by_cases hj : j = i'
    · subst hj; omega
    · rw [hNo j hj]; exact I.pos j h1 (by omega)
  · intro j h; rw [hNo j (by omega)]; exact I.zer j (by omega)
  · intro j; rw [hd]; exact (I.dle j).trans (hge j)
  · intro j h; rw [hd]; exact I.dodd j h
  · intro _
    rcases hi with h | h
    · subst h; have := I.o1 hodd; omega
    · have := I.zer i' (by omega); omega
  · intro _ h2
    rw [hd] at h2
    rcases hi with h | h
    · subst h; have := I.o2 hodd h2; omega
    · have h3 : H = 0 := by
        rcases h2 with h2 | h2
        · exact I.h0 (by omega)
        · have e : i' - 1 = i := by omega
          rw [e] at h2; exact I.e2 (by omega) h2
      omega
  · omega
  · omega
  · omega
  · intro j h1 h2 h3
    rw [hd] at *
    rw [hNo j (by omega)]
    have g := I.g1 j h1 h2 h3
    by_cases hj : j - 1 = i'
    · have := I.zer j (by omega); omega
    · rw [hNo _ hj]; exact g
  · intro j h1 h2 h3
    rw [hd] at *
    rw [hNo j (by omega)]
    exact (I.g2 j h1 h2 h3).trans (by have := hge (j - 1); omega)

theorem Inv.used {N d N' d' : ℕ → ℕ} {i H i' H' : ℕ} (I : Inv N d i H)
    (hi : i' = i ∨ i' = i + 1) (hev : i' % 2 = 0) (hH : H = H' + 1)
    (hN : ∀ j, N' j = (if i' = j then 1 else 0) + N j) (hd : ∀ j, d' j = d j) :
    Inv N' d' i' H' := by
  have hNi := hN i'
  rw [ite_eq_left rfl] at hNi
  have hNo : ∀ j, j ≠ i' → N' j = N j := fun j hj => by
    rw [hN, ite_eq_right (Ne.symm hj)]; omega
  have hge : ∀ j, N j ≤ N' j := fun j => by rw [hN]; omega
  have hipos : i ≠ 0 := fun h => by have := I.h0 h; omega
  have E1 : 2 ≤ i' → N (i' - 1) + d i' ≤ H + N i' := by
    intro h2
    rcases hi with h | h
    · subst h; exact I.e1 hev h2
    · have a := I.zer i' (by omega)
      have b := I.dle i'
      have c := I.o1 (by omega)
      have e : i' - 1 = i := by omega
      rw [e]; omega
  have E2 : 0 < d i' → False := by
    intro h2
    rcases hi with h | h
    · subst h; have := I.e2 hev h2; omega
    · have a := I.zer i' (by omega)
      have b := I.dle i'
      omega
  have E3 : 2 ≤ i' → (i' = 2 ∨ 0 < d (i' - 2)) → H + N i' ≤ N (i' - 1) + d i' := by
    intro h2 h3
    rcases hi with h | h
    · subst h; exact I.e3 hev h2 h3
    · have a := I.zer i' (by omega)
      have e : i' - 1 = i := by omega
      have e' : i' - 2 = i - 1 := by omega
      rw [e'] at h3
      have c := I.o2 (by omega) (by omega)
      rw [e]; omega
  constructor
  · omega
  · intro j h1 h2
    by_cases hj : j = i'
    · subst hj; omega
    · rw [hNo j hj]; exact I.pos j h1 (by omega)
  · intro j h; rw [hNo j (by omega)]; exact I.zer j (by omega)
  · intro j; rw [hd]; exact (I.dle j).trans (hge j)
  · intro j h; rw [hd]; exact I.dodd j h
  · omega
  · omega
  · intro _ h2; rw [hd, hNo (i' - 1) (by omega)]; have := E1 h2; omega
  · intro _ h2; rw [hd] at h2; exact (E2 h2).elim
  · intro _ h2 h3; rw [hd] at *; rw [hNo (i' - 1) (by omega)]; have := E3 h2 h3; omega
  · intro j h1 h2 h3
    rw [hd] at *
    rw [hNo (j - 1) (by omega)]
    exact (I.g1 j h1 h2 h3).trans (hge j)
  · intro j h1 h2 h3
    rw [hd] at *
    rw [hNo (j - 1) (by omega)]
    by_cases hj : j = i'
    · subst hj; have := E3 h2 h3; omega
    · rw [hNo j hj]; exact I.g2 j h1 h2 h3

theorem Inv.idle {N d N' d' : ℕ → ℕ} {i H i' H' : ℕ} (I : Inv N d i H)
    (hi : i' = i ∨ i' = i + 1) (hev : i' % 2 = 0) (hH : H = 0) (hH' : H' = 0)
    (hN : ∀ j, N' j = (if i' = j then 1 else 0) + N j)
    (hd : ∀ j, d' j = (if i' = j then 1 else 0) + d j) :
    Inv N' d' i' H' := by
  have hii : i' = i := by
    rcases hi with h | h
    · exact h
    · have := I.o1 (by omega)
      have := I.pos i (by omega) le_rfl
      omega
  subst hii
  have hNi := hN i'
  have hdi := hd i'
  rw [ite_eq_left rfl] at hNi hdi
  have hNo : ∀ j, j ≠ i' → N' j = N j := fun j hj => by
    rw [hN, ite_eq_right (Ne.symm hj)]; omega
  have hdo : ∀ j, j ≠ i' → d' j = d j := fun j hj => by
    rw [hd, ite_eq_right (Ne.symm hj)]; omega
  have hge : ∀ j, N j ≤ N' j := fun j => by rw [hN]; omega
  constructor
  · omega
  · intro j h1 h2; exact (I.pos j h1 h2).trans (hge j)
  · intro j h; rw [hNo j (by omega)]; exact I.zer j h
  · intro j; rw [hd, hN]; have := I.dle j; omega
  · intro j h; rw [hdo j (by omega)]; exact I.dodd j h
  · omega
  · omega
  · intro _ h2; rw [hNo (i' - 1) (by omega)]; have := I.e1 hev h2; omega
  · omega
  · intro _ h2 h3; rw [hdo (i' - 2) (by omega)] at h3
    rw [hNo (i' - 1) (by omega)]; have := I.e3 hev h2 h3; omega
  · intro j h1 h2 h3
    rw [hNo (j - 1) (by omega)]
    by_cases hj : j = i'
    · subst hj; have := I.e1 hev h2; omega
    · rw [hdo j hj] at *; rw [hNo j hj]; exact I.g1 j h1 h2 h3
  · intro j h1 h2 h3
    rw [hNo (j - 1) (by omega)]
    by_cases hj : j = i'
    · subst hj; rw [hdo (j - 2) (by omega)] at h3; have := I.e3 hev h2 h3; omega
    · rw [hdo j hj, hNo j hj]
      by_cases hj2 : j - 2 = i'
      · rw [I.zer j (by omega)]; omega
      · rw [hdo _ hj2] at h3; exact I.g2 j h1 h2 h3

/-- Steps with counter `j`. -/
noncomputable def NN (t n : ℕ) (s : Multiset ℕ) (j : ℕ) : ℕ := cnt (fun s => bt t s = j) n s
/-- Idle steps with counter `j`. -/
noncomputable def dd (t n : ℕ) (s : Multiset ℕ) (j : ℕ) : ℕ :=
  cnt (fun s => bt t s = j ∧ bt (t + 2) s = j) n s
/-- Steps with counter at least `j`. -/
noncomputable def PP (t n : ℕ) (s : Multiset ℕ) (j : ℕ) : ℕ := cnt (fun s => j ≤ bt t s) n s

theorem lev_mod (D : Finset ℕ) (t : ℕ) : lev D t % 2 = if t ∈ D then 1 else 0 := by
  unfold lev; split_ifs <;> omega

theorem inv_level {t : ℕ} (ht : t % 2 = 1) : ∀ (n : ℕ) (s : Multiset ℕ), (∀ x ∈ s, Odd x) →
    tau^[n] s = 0 → Inv (NN t n s) (dd t n s) (bt t s) (s.count t) := by
  intro n
  induction n with
  | zero =>
    intro s h hs
    simp only [Function.iterate_zero, id] at hs
    subst hs
    have := (bt_zero_of_large h (t := t) (by simp)).1
    rw [this]
    exact Inv.nil
  | succ n ih =>
    intro s h hs
    rw [Function.iterate_succ_apply] at hs
    have I := ih (tau s) (odd_tau h) hs
    have b1 := bt_tau h (s.sup + (tau s).sup + 1) t ht (by omega)
    have b2 := bt_step h ht
    have b3 : bt t s % 2 = _ := lev_mod (tops s) t
    have ct := count_tau h t
    have m := mem_tops h t
    have c1 : t ∈ s ↔ 1 ≤ s.count t := Multiset.one_le_count_iff_mem.symm
    have hi : bt t s = bt t (tau s) ∨ bt t s = bt t (tau s) + 1 := by
      rw [b1]; split_ifs <;> simp
    by_cases p : t ∈ tops s
    · have p2 : t + 2 ∉ tops s := (m.1 p).2
      simp only [p, p2, ite_true, ite_false] at b2 b3 ct
      refine I.up hi b3 (by omega) (fun j => by simp [NN, cnt]) (fun j => ?_)
      simp only [dd, cnt]; rw [ite_eq_right (by omega)]; omega
    · by_cases p2 : t + 2 ∈ tops s
      · simp only [p, p2, ite_true, ite_false] at b2 b3 ct
        refine I.used hi b3 (by omega) (fun j => by simp [NN, cnt]) (fun j => ?_)
        simp only [dd, cnt]; rw [ite_eq_right (by omega)]; omega
      · simp only [p, p2, ite_false] at b2 b3 ct
        have hs0 : s.count t = 0 := by
          by_contra hne
          exact p (m.2 ⟨c1.2 (by omega), p2⟩)
        refine I.idle hi b3 (by omega) hs0 (fun j => by simp [NN, cnt]) (fun j => ?_)
        simp only [dd, cnt]
        congr 1
        by_cases hj : bt t s = j
        · rw [ite_eq_left hj, ite_eq_left ⟨hj, by omega⟩]
        · rw [ite_eq_right hj, ite_eq_right (fun h => hj h.1)]

theorem PP_step (t j : ℕ) : ∀ (n : ℕ) (s : Multiset ℕ),
    PP t n s j = NN t n s j + PP t n s (j + 1) := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    have := ih (tau s)
    simp only [PP, NN, cnt] at *
    rw [this]
    rcases lt_trichotomy (bt t s) j with h | h | h
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; omega
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; omega

theorem PP_next {t : ℕ} (ht : t % 2 = 1) (j : ℕ) : ∀ (n : ℕ) (s : Multiset ℕ),
    (∀ x ∈ s, Odd x) → PP (t + 2) n s j = PP t n s (j + 1) + dd t n s j := by
  intro n
  induction n with
  | zero => intro s _; rfl
  | succ n ih =>
    intro s h
    have := ih (tau s) (odd_tau h)
    simp only [PP, dd, cnt] at *
    rw [this]
    have b := bt_step h ht
    have m := mem_tops h t
    have b2 : bt t s = bt (t + 2) s ∨ bt t s = bt (t + 2) s + 1 := by
      by_cases p : t ∈ tops s
      · have p2 : t + 2 ∉ tops s := (m.1 p).2
        simp only [p, p2, ite_true, ite_false] at b; omega
      · simp only [p, ite_false] at b; split_ifs at b <;> omega
    by_cases h1 : j ≤ bt (t + 2) s
    · rw [ite_eq_left h1]
      by_cases h2 : j + 1 ≤ bt t s
      · rw [ite_eq_left h2, ite_eq_right (by omega)]; omega
      · rw [ite_eq_right h2, ite_eq_left (by omega)]; omega
    · rw [ite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by omega)]; omega

/-! ### Candidates and their lexicographic maximum -/

/-- `(l, r)` is the candidate of some index `j`: `P j = (l - j) m_j + r`, `1 ≤ r ≤ m_j`. -/
def Cand (P : ℕ → ℕ) (l r : ℕ) : Prop :=
  ∃ j q, 1 ≤ j ∧ l = j + q ∧ 1 ≤ r ∧ P j = q * (P j - P (j + 1)) + r ∧ r ≤ P j - P (j + 1)

/-- Lexicographic order. -/
def Lex (l r l' r' : ℕ) : Prop := l < l' ∨ (l = l' ∧ r ≤ r')

/-- `(l, r)` is the lexicographically largest candidate. -/
def IsMax (P : ℕ → ℕ) (l r : ℕ) : Prop := Cand P l r ∧ ∀ l' r', Cand P l' r' → Lex l' r' l r

theorem cand_of_ge {P : ℕ → ℕ} {j q r m : ℕ} (hj : 1 ≤ j) (hm : m = P j - P (j + 1))
    (hm0 : 1 ≤ m) (hr : 1 ≤ r) (h : q * m + r ≤ P j) :
    ∃ l' r', Cand P l' r' ∧ Lex (j + q) r l' r' := by
  have e := Nat.div_add_mod (P j - 1) m
  have e2 := Nat.mod_lt (P j - 1) (show 0 < m by omega)
  refine ⟨j + (P j - 1) / m, (P j - 1) % m + 1, ⟨j, (P j - 1) / m, hj, rfl, by omega, ?_, ?_⟩, ?_⟩
  · rw [← hm, mul_comm]; omega
  · omega
  · have h1 : q ≤ (P j - 1) / m := by
      rw [Nat.le_div_iff_mul_le (by omega)]; omega
    rcases h1.lt_or_eq with h2 | h2
    · left; omega
    · right; refine ⟨by omega, ?_⟩
      rw [← h2, mul_comm] at e; omega

theorem exists_min (N : ℕ → ℕ) : ∀ i, 1 ≤ i → ∃ p, 1 ≤ p ∧ p ≤ i ∧ ∀ x, 1 ≤ x → x ≤ i → N p ≤ N x := by
  intro i hi
  obtain ⟨p, hp, h⟩ := Finset.exists_min_image (Finset.Icc 1 i) N ⟨1, by simp [hi]⟩
  rw [Finset.mem_Icc] at hp
  exact ⟨p, hp.1, hp.2, fun x h1 h2 => h x (Finset.mem_Icc.mpr ⟨h1, h2⟩)⟩

theorem sum_ge {P N : ℕ → ℕ} (hP : ∀ j, P j = N j + P (j + 1)) {p M : ℕ} : ∀ a,
    (∀ x, p ≤ x → x < p + a → M ≤ N x) → a * M + P (p + a) ≤ P p := by
  intro a
  induction a with
  | zero => intro _; simp
  | succ a ih =>
    intro h
    have h1 := ih fun x a b => h x a (by omega)
    have h2 := h (p + a) (by omega) (by omega)
    have h3 := hP (p + a)
    rw [add_mul, one_mul, ← add_assoc p a 1]; omega

section core
variable {N d P P' : ℕ → ℕ} {i H : ℕ}

theorem stepB (I : Inv N d i H) (hP : ∀ j, P j = N j + P (j + 1)) (hz : ∀ j, i < j → P j = 0)
    (hP' : ∀ j, P' j = P (j + 1) + d j) {l r : ℕ} (h : Cand P' l r) :
    ∃ l' r', Cand P l' r' ∧ Lex (l + 1) r l' r' := by
  obtain ⟨j, q, hj, rfl, hr, hq, hrm⟩ := h
  have a0 := hP' j
  have a1 := hP' (j + 1)
  have a2 := hP (j + 1)
  have dl := I.dle (j + 1)
  have hM : P' j - P' (j + 1) = N (j + 1) - d (j + 1) + d j := by omega
  rw [hM] at hq hrm
  have hm : N (j + 1) = P (j + 1) - P (j + 1 + 1) := by omega
  by_cases hd : d j = 0
  · by_cases hd1 : d (j + 1) = 0
    · rw [hd, hd1] at hq hrm
      simp only [Nat.sub_zero, Nat.add_zero] at hq hrm
      have := cand_of_ge (P := P) (j := j + 1) (q := q) (r := r) (by omega) hm (by omega) hr
        (by omega)
      rwa [show j + 1 + q = j + q + 1 by omega] at this
    · have hev : (j + 1) % 2 = 0 := by
        by_contra hc; exact hd1 (I.dodd _ (by omega))
      have g := I.g1 (j + 1) hev (by omega) (by omega)
      rw [Nat.add_sub_cancel] at g
      obtain ⟨p, p1, p2, p3⟩ := exists_min N j hj
      have S := sum_ge hP (p := p) (M := N p) (j + 1 - p) fun x a b => p3 x (by omega) (by omega)
      rw [show p + (j + 1 - p) = j + 1 by omega] at S
      have hjp := p3 j hj le_rfl
      have hle : N p ≤ N (j + 1) - d (j + 1) + d j := by omega
      have hmul := Nat.mul_le_mul_left q hle
      have hpi : p ≤ i := by
        by_contra hc
        have := I.zer (j + 1) (by omega); omega
      have := cand_of_ge (P := P) (j := p) (q := j + 1 - p + q) (r := r) p1
        (m := N p) (by have := hP p; omega) (I.pos p p1 hpi) hr (by rw [add_mul]; omega)
      rwa [show p + (j + 1 - p + q) = j + q + 1 by omega] at this
  · have hev : j % 2 = 0 := by
      by_contra hc; exact hd (I.dodd _ (by omega))
    have hd1 := I.dodd (j + 1) (by omega)
    rw [hd1, Nat.sub_zero] at hq hrm
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · subst h0
      have g := I.g1 j hev (by omega) (by omega)
      obtain ⟨p, p1, p2, p3⟩ := exists_min N (j - 1) (by omega)
      have S := sum_ge hP (p := p) (M := N p) (j - p) fun x a b => p3 x (by omega) (by omega)
      rw [show p + (j - p) = j by omega] at S
      have hjp := p3 (j - 1) (by omega) le_rfl
      have hPj := hP j
      have hpi : p ≤ i := by
        by_contra hc
        have := I.zer j (by omega); have := I.dle j; omega
      have := cand_of_ge (P := P) (j := p) (q := j - p + 1) (r := r) p1
        (m := N p) (by have := hP p; omega) (I.pos p p1 hpi) hr
        (by rw [add_mul, one_mul]; omega)
      rwa [show p + (j - p + 1) = j + 0 + 1 by omega] at this
    · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      have e : (q' + 1) * (N (j + 1) + d j) = (q' + 1) * N (j + 1) + q' * d j + d j := by ring
      have hN : 1 ≤ N (j + 1) := by
        by_contra hc
        have z : N (j + 1) = 0 := by omega
        have : i < j + 1 := by
          by_contra hh; have := I.pos (j + 1) (by omega) (by omega); omega
        have hz1 := hz (j + 1) (by omega)
        rw [z] at e hq
        omega
      have := cand_of_ge (P := P) (j := j + 1) (q := q' + 1) (r := r) (by omega) hm hN hr
        (by omega)
      rwa [show j + 1 + (q' + 1) = j + (q' + 1) + 1 by omega] at this

theorem stepA (I : Inv N d i H) (hP : ∀ j, P j = N j + P (j + 1)) (hz : ∀ j, i < j → P j = 0)
    (hP' : ∀ j, P' j = P (j + 1) + d j) (hne : 1 ≤ P' 1) {l r : ℕ} (h : Cand P l r) :
    ∃ l' r', Cand P' l' r' ∧ Lex l r (l' + 1) r' := by
  obtain ⟨j, q, hj, rfl, hr, hq, hrm⟩ := h
  have hPj := hP j
  have hm : P j - P (j + 1) = N j := by omega
  rw [hm] at hq hrm
  have hji : j ≤ i := by
    by_contra hc
    have := I.zer j (by omega); omega
  -- using index `a` in the new level when `j = a + 1`
  have low : ∀ a, j = a + 1 → 1 ≤ a → N j - d j + d a ≤ N j → 1 ≤ N j - d j + d a →
      ∃ l' r', Cand P' l' r' ∧ Lex (j + q) r (l' + 1) r' := by
    intro a ha ha1 hle h1
    subst ha
    have a0 := hP' a
    have a1 := hP' (a + 1)
    have dl := I.dle (a + 1)
    have hmul := Nat.mul_le_mul_left q hle
    obtain ⟨l', r', hc, hl⟩ := cand_of_ge (P := P') (j := a) (q := q) (r := r)
      (m := N (a + 1) - d (a + 1) + d a) ha1 (by omega) h1 hr (by omega)
    refine ⟨l', r', hc, ?_⟩
    unfold Lex at *; omega
  by_cases hev : j % 2 = 0
  · obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
    have hd := I.dodd a (by omega)
    refine low a rfl (by omega) (by omega) ?_
    by_cases hd1 : d (a + 1) = 0
    · omega
    · have g := I.g1 (a + 1) hev (by omega) (by omega)
      rw [Nat.add_sub_cancel] at g
      have := I.pos a (by omega) (by omega)
      omega
  · have hd := I.dodd j (by omega)
    by_cases hc : j = 1 ∨ 0 < d (j - 1)
    · rcases Nat.eq_zero_or_pos q with h0 | h0
      · subst h0
        have hc : j = 1 ∨ (j ≠ 1 ∧ 0 < d (j - 1)) := by omega
        rcases hc with hc | ⟨hj1, hc⟩
        · subst hc
          have := hP' 1
          omega
        · obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
          rw [Nat.add_sub_cancel] at hc
          have ha1 : 1 ≤ a := by omega
          have a0 := hP' a
          have a1 := hP' (a + 1)
          obtain ⟨l', r', hc, hl⟩ := cand_of_ge (P := P') (j := a) (q := 0) (r := r)
            (m := P' a - P' (a + 1)) ha1 rfl (by omega) hr (by omega)
          refine ⟨l', r', hc, ?_⟩
          unfold Lex at *; omega
      · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        have g := I.g2 (j + 1) (by omega) (by omega) (by
          rcases hc with hc | hc
          · left; omega
          · right; rwa [show j + 1 - 2 = j - 1 by omega])
        rw [Nat.add_sub_cancel] at g
        have e : (q' + 1) * N j = q' * N j + N j := by ring
        rw [e] at hq
        have hj1 : j + 1 ≤ i := by
          by_contra hh
          have := hz (j + 1) (by omega); omega
        have hN := I.pos (j + 1) (by omega) hj1
        have hc1 : 1 ≤ N (j + 1) - d (j + 1) := by
          by_cases hd1 : d (j + 1) = 0
          · omega
          · have g := I.g1 (j + 1) (by omega) (by omega) (by omega)
            rw [Nat.add_sub_cancel] at g
            have := I.pos j hj hji
            omega
        have a0 := hP' j
        have a1 := hP' (j + 1)
        have a2 := hP (j + 1)
        have dl := I.dle (j + 1)
        have hmul := Nat.mul_le_mul_left q' (show N (j + 1) - d (j + 1) ≤ N j by omega)
        obtain ⟨l', r', hc, hl⟩ := cand_of_ge (P := P') (j := j) (q := q') (r := r)
          (m := N (j + 1) - d (j + 1)) hj (by omega) hc1 hr (by omega)
        refine ⟨l', r', hc, ?_⟩
        unfold Lex at *; omega
    · obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
      rw [Nat.add_sub_cancel] at hc
      exact low a rfl (by omega) (by omega) (by omega)

theorem isMax_step (I : Inv N d i H) (hP : ∀ j, P j = N j + P (j + 1))
    (hz : ∀ j, i < j → P j = 0)
    (hP' : ∀ j, P' j = P (j + 1) + d j) (hne : 1 ≤ P' 1) {l r : ℕ} (h : IsMax P' l r) :
    IsMax P (l + 1) r := by
  have ub : ∀ l' r', Cand P l' r' → Lex l' r' (l + 1) r := by
    intro l' r' hc
    obtain ⟨l2, r2, h2, h3⟩ := stepA I hP hz hP' hne hc
    have := h.2 _ _ h2
    unfold Lex at *; omega
  refine ⟨?_, ub⟩
  obtain ⟨l2, r2, h2, h3⟩ := stepB I hP hz hP' h.1
  have h4 := ub _ _ h2
  have e : l2 = l + 1 ∧ r2 = r := by unfold Lex at *; omega
  rw [← e.1, ← e.2]; exact h2
end core

theorem tau_zero : tau 0 = 0 := by simp [tau, blocks]

theorem PP_zero {t : ℕ} (ht : t % 2 = 1) (j : ℕ) : ∀ (n : ℕ) (s : Multiset ℕ),
    (∀ x ∈ s, Odd x) → bt t s < j → PP t n s j = 0 := by
  intro n
  induction n with
  | zero => intro s _ _; rfl
  | succ n ih =>
    intro s h hj
    have b1 := bt_tau h (s.sup + (tau s).sup + 1) t ht (by omega)
    have := ih (tau s) (odd_tau h) (by omega)
    simp only [PP, cnt] at *
    rw [this, ite_eq_right (by omega)]

theorem level_max {n : ℕ} {s : Multiset ℕ} (h : ∀ x ∈ s, Odd x) (hs : tau^[n] s = 0)
    (h0 : s ≠ 0) : ∀ (c t : ℕ), t % 2 = 1 → t + 2 * c = s.sup →
    IsMax (PP t n s) (c + 1) (s.count s.sup) := by
  intro c
  induction c with
  | zero =>
    intro t ht hts
    have hts : t = s.sup := by omega
    have hmem := sup_mem_self s h0
    rw [← hts] at hmem ⊢
    have big := bt_zero_of_large h (t := t + 2) fun x hx => by
      have := Multiset.le_sup hx; omega
    have htop : t ∈ tops s := (mem_tops h t).2 ⟨hmem, big.2⟩
    have b := bt_step h ht
    rw [big.1, ite_eq_right big.2, ite_eq_left htop] at b
    have I := inv_level ht n s h hs
    rw [b] at I
    have e1 := I.o1 (by omega)
    have e2 := I.o2 (by omega) (Or.inl (by omega))
    have p1 := PP_step t 1 n s
    have p2 : PP t n s (1 + 1) = 0 := PP_zero ht _ n s h (by omega)
    have cp : 1 ≤ s.count t := Multiset.one_le_count_iff_mem.mpr hmem
    simp only [Nat.zero_add] at e1 e2
    refine ⟨⟨1, 0, le_rfl, rfl, cp, by omega, by omega⟩, ?_⟩
    rintro l' r' ⟨j, q, hj, rfl, hr, hq, hrm⟩
    have hj1 : j = 1 := by
      by_contra hc
      have := PP_zero ht j n s h (by omega)
      omega
    subst hj1
    rw [p2, Nat.sub_zero] at hq hrm
    have hq0 : q = 0 := by
      by_contra hc
      have := Nat.le_mul_of_pos_left (PP t n s 1) (Nat.pos_of_ne_zero hc)
      omega
    subst hq0
    right; omega
  | succ c ih =>
    intro t ht hts
    have M := ih (t + 2) (by omega) (by omega)
    refine isMax_step (inv_level ht n s h hs) (fun j => PP_step t j n s)
      (fun j hj => PP_zero ht j n s h hj) (fun j => PP_next ht j n s h) ?_ M
    obtain ⟨j, q, hj, _, hr, hq, _⟩ := M.1
    have mono : ∀ a, PP (t + 2) n s (1 + a) ≤ PP (t + 2) n s 1 := by
      intro a
      induction a with
      | zero => exact le_rfl
      | succ a ih => have := PP_step (t + 2) (1 + a) n s; rw [← add_assoc]; omega
    have := mono (j - 1)
    rw [show 1 + (j - 1) = j by omega] at this
    omega

/-! ### The list `phi s` -/

theorem exists_iter : ∀ (c : ℕ) (s : Multiset ℕ), s.sum ≤ c → (∀ x ∈ s, Odd x) →
    ∃ n, tau^[n] s = 0 := by
  intro c
  induction c with
  | zero =>
    intro s hs h
    refine ⟨0, ?_⟩
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    change x ∈ s at hx
    have h1 := Multiset.le_sum_of_mem hx
    obtain ⟨a, ha⟩ := h x hx
    omega
  | succ c ih =>
    intro s hs h
    by_cases h0 : s = 0
    · exact ⟨0, h0⟩
    have hmem := sup_mem_self s h0
    have big := bt_zero_of_large h (t := s.sup + 2) fun x hx => by
      have := Multiset.le_sup hx; omega
    have htop : s.sup ∈ tops s := (mem_tops h _).2 ⟨hmem, big.2⟩
    have hb : 1 ≤ blockOddIndex s := by
      rw [bo_eq h, lev]
      by_cases h1 : s.sup = 1
      · rw [h1] at htop; rw [ite_eq_left htop]; omega
      · have : 0 < ((tops s).filter (1 < ·)).card := by
          apply Finset.card_pos.mpr
          refine ⟨s.sup, Finset.mem_filter.mpr ⟨htop, ?_⟩⟩
          obtain ⟨a, ha⟩ := h _ hmem
          omega
        omega
    have := sum_tau h
    obtain ⟨n, hn⟩ := ih (tau s) (by omega) (odd_tau h)
    exact ⟨n + 1, by rw [Function.iterate_succ_apply]; exact hn⟩

open Classical in
theorem cnt_eq (p : Multiset ℕ → Prop) : ∀ (n : ℕ) (s : Multiset ℕ),
    cnt p n s = ((Finset.range n).filter fun u => p (tau^[u] s)).card := by
  intro n
  induction n with
  | zero => intro s; simp [cnt]
  | succ n ih =>
    intro s
    rw [cnt, ih, Finset.card_filter, Finset.card_filter, Finset.sum_range_succ', add_comm]
    rfl

theorem odd_iter {s : Multiset ℕ} (h : ∀ x ∈ s, Odd x) : ∀ u, ∀ x ∈ tau^[u] s, Odd x := by
  intro u
  induction u with
  | zero => exact h
  | succ u ih => rw [Function.iterate_succ_apply']; exact odd_tau ih

theorem ncard_eq {n : ℕ} {s : Multiset ℕ} (h : ∀ x ∈ s, Odd x) (hs : tau^[n] s = 0) (j : ℕ)
    (hj : 1 ≤ j) : {u : ℕ | j ≤ blockOddIndex (tau^[u] s)}.ncard = PP 1 n s j := by
  classical
  rw [PP, cnt_eq, ← Set.ncard_coe_finset]
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_range]
  rw [bo_eq (odd_iter h u)]
  constructor
  · intro h1
    refine ⟨?_, h1⟩
    by_contra hc
    have e : tau^[u] s = 0 := by
      rw [show u = (u - n) + n by omega, Function.iterate_add_apply, hs]
      exact Function.iterate_fixed tau_zero _
    have := (bt_zero_of_large (s := 0) (by simp) (t := 1) (by simp)).1
    rw [e] at h1
    unfold bt at this
    omega
  · exact fun h1 => h1.2

theorem part_phi {n : ℕ} {s : Multiset ℕ} (h : ∀ x ∈ s, Odd x) (hs : tau^[n] s = 0) (j : ℕ)
    (hj : 1 ≤ j) : part (phi s) j = PP 1 n s j := by
  unfold part phi
  by_cases hk : j - 1 < blockOddIndex s
  · rw [List.getD_eq_getElem _ _ (by simpa using hk)]
    simp only [List.getElem_map, List.getElem_range]
    rw [ncard_eq h hs _ (by omega), show j - 1 + 1 = j by omega]
  · rw [List.getD_eq_default _ _ (by simpa using hk)]
    rw [bo_eq h] at hk
    exact (PP_zero (by norm_num) j n s h (by unfold bt; omega)).symm

theorem ceil_eq {a m q r : ℕ} (h : a = q * m + r) (h1 : 1 ≤ r) (h2 : r ≤ m) :
    ⌈(a : ℚ) / (m : ℚ)⌉₊ = q + 1 := by
  have hm : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [Nat.ceil_eq_iff (by omega)]
  have h1' : (1 : ℚ) ≤ r := by exact_mod_cast h1
  have h2' : (r : ℚ) ≤ m := by exact_mod_cast h2
  constructor
  · rw [lt_div_iff₀ hm, h]; push_cast [Nat.add_sub_cancel]; linarith
  · rw [div_le_iff₀ hm, h]; push_cast; linarith

/-- For a distinct partition, the lexicographically largest candidate consists of the lecture
hall length and `r_π`. -/
theorem list_max {π : List ℕ} {l r : ℕ} (hk : 1 ≤ π.length)
    (hd : ∀ j, 1 ≤ j → j ≤ π.length → part π (j + 1) < part π j)
    (h : IsMax (part π) l r) : lectureHallLength π = l ∧ rPi π = r := by
  have hz : ∀ j, π.length < j → part π j = 0 := by
    intro j hj
    exact List.getD_eq_default _ _ (by omega)
  -- every index has a candidate
  have hc : ∀ j, 1 ≤ j → j ≤ π.length → ∃ q r', 1 ≤ r' ∧ r' ≤ diff π j ∧
      part π j = q * diff π j + r' ∧ Lex (j + q) r' l r := by
    intro j h1 h2
    have h3 := hd j h1 h2
    have hm : 0 < diff π j := by unfold diff; omega
    have e := Nat.div_add_mod (part π j - 1) (diff π j)
    have e2 := Nat.mod_lt (part π j - 1) hm
    rw [mul_comm] at e
    refine ⟨(part π j - 1) / diff π j, (part π j - 1) % diff π j + 1, by omega, by omega,
      by omega, h.2 _ _ ⟨j, _, h1, rfl, by omega, ?_, ?_⟩⟩
    · change part π j = _ * diff π j + _; omega
    · change _ ≤ diff π j; omega
  obtain ⟨j0, q0, hj0, hl0, hr0, hq0, hrm0⟩ := h.1
  change part π j0 = q0 * diff π j0 + r at hq0
  change r ≤ diff π j0 at hrm0
  have hjk : j0 ≤ π.length := by
    by_contra hh
    have := hz j0 (by omega); omega
  have hkl : π.length ≤ l := by
    obtain ⟨q, r', _, _, _, h4⟩ := hc _ hk le_rfl
    unfold Lex at h4; omega
  -- the lecture hall inequality at index i
  have cond : ∀ M i, 1 ≤ i → i < M →
      ((part π (i + 1) : ℚ) / ((M - i : ℕ) : ℚ) ≤ (part π i : ℚ) / ((M - i + 1 : ℕ) : ℚ) ↔
        part π i ≤ (M - i + 1) * diff π i) := by
    intro M i h1 h2
    have hle : part π (i + 1) ≤ part π i := by
      by_cases h3 : i ≤ π.length
      · exact (hd i h1 h3).le
      · rw [hz (i + 1) (by omega)]; omega
    obtain ⟨m, hm⟩ : ∃ m, part π i = part π (i + 1) + m := ⟨_, (Nat.add_sub_of_le hle).symm⟩
    have hdm : diff π i = m := by unfold diff; omega
    obtain ⟨a, ha⟩ : ∃ a, M - i = a + 1 := ⟨M - i - 1, by omega⟩
    rw [ha, hdm, hm, div_le_div_iff₀ (by positivity) (by positivity)]
    constructor
    · intro h; have h : part π (i + 1) * (a + 1 + 1) ≤ (part π (i + 1) + m) * (a + 1) := by
        exact_mod_cast h
      nlinarith
    · intro h
      have : part π (i + 1) * (a + 1 + 1) ≤ (part π (i + 1) + m) * (a + 1) := by nlinarith
      exact_mod_cast this
  have hL : lectureHallLength π = l := by
    apply le_antisymm
    · apply Nat.sInf_le
      refine ⟨hkl, fun i h1 h2 => (cond l i h1 h2).2 ?_⟩
      by_cases h3 : i ≤ π.length
      · obtain ⟨q, r', a1, a2, a3, a4⟩ := hc i h1 h3
        have : q + 1 ≤ l - i + 1 := by unfold Lex at a4; omega
        have := Nat.mul_le_mul_right (diff π i) this
        rw [add_mul, one_mul] at this
        omega
      · rw [hz i (by omega)]; omega
    · apply le_csInf
      · refine ⟨l, hkl, fun i h1 h2 => (cond l i h1 h2).2 ?_⟩
        by_cases h3 : i ≤ π.length
        · obtain ⟨q, r', a1, a2, a3, a4⟩ := hc i h1 h3
          have : q + 1 ≤ l - i + 1 := by unfold Lex at a4; omega
          have := Nat.mul_le_mul_right (diff π i) this
          rw [add_mul, one_mul] at this
          omega
        · rw [hz i (by omega)]; omega
      · rintro M ⟨hM, hM2⟩
        by_contra hlt
        rcases (hjk.trans hM).lt_or_eq with h3 | h3
        · have h4 := (cond M j0 hj0 h3).1 (hM2 j0 hj0 h3)
          have := Nat.mul_le_mul_right (diff π j0) (show M - j0 + 1 ≤ q0 by omega)
          omega
        · have e : part π (j0 + 1) = 0 := hz _ (by omega)
          have e2 : diff π j0 = part π j0 := by unfold diff; omega
          rw [e2] at hq0
          have := Nat.le_mul_of_pos_left (part π j0) (show 0 < q0 by omega)
          omega
  refine ⟨hL, ?_⟩
  -- the remainder of an attaining index
  have rem_eq : ∀ j, 1 ≤ j → j ≤ π.length → ∀ q r', 1 ≤ r' → r' ≤ diff π j →
      part π j = q * diff π j + r' → (Attains π j ↔ j + q = l) ∧
        (j + q = l → rem π j = r') := by
    intro j h1 h2 q r' h3 h4 h5
    constructor
    · unfold Attains
      rw [ceil_eq h5 h3 h4, hL]
      omega
    · intro h6
      unfold rem
      rw [hL, h5, ← h6]; push_cast; ring
  have hatt0 := rem_eq j0 hj0 hjk q0 r hr0 hrm0 hq0
  have hrem : ∀ i, Attains π i → rem π i ≤ r := by
    intro i hi
    obtain ⟨q, r', a1, a2, a3, a4⟩ := hc i hi.1 hi.2.1
    have b := rem_eq i hi.1 hi.2.1 q r' a1 a2 a3
    have e := b.1.1 hi
    rw [b.2 e]
    unfold Lex at a4
    exact_mod_cast (by omega : r' ≤ r)
  have hne : {j : ℕ | Attains π j ∧ ∀ i, Attains π i → rem π i ≤ rem π j}.Nonempty := by
    refine ⟨j0, hatt0.1.2 hl0.symm, fun i hi => ?_⟩
    rw [hatt0.2 hl0.symm]; exact hrem i hi
  have hpos := Nat.sInf_mem hne
  change Attains π (lectureHallPosition π) ∧
    ∀ i, Attains π i → rem π i ≤ rem π (lectureHallPosition π) at hpos
  unfold rPi
  generalize lectureHallPosition π = j at hpos ⊢
  obtain ⟨hj, hj2⟩ := hpos
  obtain ⟨q, r', a1, a2, a3, a4⟩ := hc j hj.1 hj.2.1
  have b := rem_eq j hj.1 hj.2.1 q r' a1 a2 a3
  have e := b.1.1 hj
  have hge := hj2 j0 (hatt0.1.2 hl0.symm)
  have hle := hrem j hj
  rw [b.2 e] at hge hle
  rw [hatt0.2 hl0.symm] at hge
  have hrr : r' = r := by
    have : r' ≤ r := by exact_mod_cast hle
    have : r ≤ r' := by exact_mod_cast hge
    omega
  subst hrr
  have hmod : part π j % diff π j = r' % diff π j := by
    rw [a3, mul_comm]; exact Nat.mul_add_mod _ _ _
  rw [hmod]
  rcases a2.lt_or_eq with h1 | h1
  · rw [Nat.mod_eq_of_lt h1, ite_eq_right (by omega)]
  · rw [h1, Nat.mod_self, ite_eq_left rfl]

/-- Theorem 1.8 (last statistic) and Conjecture 8.2 together: for a nonempty odd partition with
largest part `N` of multiplicity `r`, and `π = φ(λ)`, the parts of `π` are distinct,
`ℓ_h(π) = (N + 1) / 2` and `r_π = r`. -/
theorem main {s : Multiset ℕ} (h : ∀ x ∈ s, Odd x) (h0 : s ≠ 0) :
    (∀ j, 1 ≤ j → j ≤ (phi s).length → part (phi s) (j + 1) < part (phi s) j) ∧
    2 * lectureHallLength (phi s) = s.sup + 1 ∧ rPi (phi s) = s.count s.sup := by
  obtain ⟨n, hn⟩ := exists_iter _ s le_rfl h
  obtain ⟨a, ha⟩ := h _ (sup_mem_self s h0)
  have M := level_max h hn h0 a 1 (by norm_num) (by omega)
  have I := inv_level (t := 1) (by norm_num) n s h hn
  have hlen : (phi s).length = bt 1 s := by simp [phi, bo_eq h, bt]
  have hp : ∀ j, 1 ≤ j → part (phi s) j = PP 1 n s j := part_phi h hn
  have hd : ∀ j, 1 ≤ j → j ≤ (phi s).length → part (phi s) (j + 1) < part (phi s) j := by
    intro j h1 h2
    rw [hp j h1, hp (j + 1) (by omega), PP_step 1 j n s]
    have := I.pos j h1 (by omega)
    omega
  have hcand : ∀ l r, Cand (part (phi s)) l r ↔ Cand (PP 1 n s) l r := by
    intro l r
    unfold Cand
    constructor
    · rintro ⟨j, q, h1, h2⟩
      rw [hp j h1, hp (j + 1) (by omega)] at h2
      exact ⟨j, q, h1, h2⟩
    · rintro ⟨j, q, h1, h2⟩
      rw [← hp j h1, ← hp (j + 1) (by omega)] at h2
      exact ⟨j, q, h1, h2⟩
  have M' : IsMax (part (phi s)) (a + 1) (s.count s.sup) :=
    ⟨(hcand _ _).2 M.1, fun l' r' hc => M.2 l' r' ((hcand _ _).1 hc)⟩
  have hk : 1 ≤ (phi s).length := by
    obtain ⟨j, q, h1, _, h3, h4, _⟩ := M.1
    rw [hlen]
    by_contra hc
    have := PP_zero (t := 1) (by norm_num) j n s h (by omega)
    omega
  have := list_max hk hd M'
  exact ⟨hd, by omega, this.2⟩

theorem solution : Statement := by
  intro n hn p hp r hr
  have hodd : ∀ x ∈ p.parts, Odd x := by
    intro x hx
    have := (Finset.mem_filter.mp hp).2 x hx
    exact Nat.not_even_iff_odd.mp this
  have h0 : p.parts ≠ 0 := by
    intro h
    have := p.parts_sum
    rw [h] at this; simp at this; omega
  rw [← hr]
  exact (main hodd h0).2.2.symm

end Swarm
