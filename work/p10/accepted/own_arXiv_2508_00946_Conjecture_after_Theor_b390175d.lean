import Mathlib

namespace Swarm

/-- A partition `P` of `[n] = {1, ..., n}` is `3`-good if each of its parts has at most `3`
elements and the sum of the elements of each part is a power `3 ^ t`, `t ≥ 0`. -/
def IsThreeGood {n : ℕ} (P : Finpartition (Finset.Icc 1 n)) : Prop :=
  ∀ p ∈ P.parts, p.card ≤ 3 ∧ ∃ t : ℕ, ∑ i ∈ p, i = 3 ^ t

/-- The set `Nu` of Theorem 3 of arXiv:2508.00946:
`{1, 2, 3, 4} ∪ {3^t-4, 3^t-2, 3^t-1, 3^t, 3^t+1, 3^t+2, 3^t+3, 3^t+5 : t ≥ 2}`.
(For `t ≥ 2` the natural number subtractions are not truncated.) -/
def Nu : Set ℕ :=
  {n | n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ ∃ t : ℕ, 2 ≤ t ∧
    (n = 3 ^ t - 4 ∨ n = 3 ^ t - 2 ∨ n = 3 ^ t - 1 ∨ n = 3 ^ t ∨ n = 3 ^ t + 1 ∨
      n = 3 ^ t + 2 ∨ n = 3 ^ t + 3 ∨ n = 3 ^ t + 5)}

/-- The conjecture stated after Theorem 3 of V. Gurvich and M. Naumova, "Partitioning set
[n] = {1, ..., n} into subsets of size at most m such that all sums are powers of m"
(arXiv:2508.00946): for every positive integer `n` that is not in `Nu`, not of the form
`3^t - 3` with `t ≥ 2`, and not `13`, the number of `3`-good partitions of `[n]` is greater
than `2`. -/
def Statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ∉ Nu → (¬ ∃ t : ℕ, 2 ≤ t ∧ n = 3 ^ t - 3) → n ≠ 13 →
    2 < {P : Finpartition (Finset.Icc 1 n) | IsThreeGood P}.ncard

/-- The sums that can occur for `n = 21`. -/
def okSum (s : ℕ) : Bool := s == 1 || s == 3 || s == 9 || s == 27

/-- All sets `{M}`, `{M, y}`, `{M, y, z}` with `z < y < M`, contained in `S`, with allowed sum. -/
def cands (M : ℕ) (S : Finset ℕ) : List (Finset ℕ) :=
  (([{M}] : List (Finset ℕ)) ++ (List.range M).map (fun y => {M, y}) ++
    (List.range M).flatMap (fun y => (List.range y).map (fun z => {M, y, z}))).filter
    (fun p => okSum (∑ i ∈ p, i) && decide (p ⊆ S))

/-- Enumeration of the partitions of `S ⊆ {1, ..., m}` into allowed parts, largest element first. -/
def enum : ℕ → Finset ℕ → List (Finset (Finset ℕ))
  | 0, _ => [∅]
  | m + 1, S =>
    if m + 1 ∈ S then
      (cands (m + 1) S).flatMap (fun p => (enum m (S \ p)).map (fun C => insert p C))
    else enum m S

lemma mem_cands {M : ℕ} {S p : Finset ℕ} (hM : M ∈ p) (hS : p ⊆ S) (hle : ∀ x ∈ S, x ≤ M)
    (hc : p.card ≤ 3) (hs : okSum (∑ i ∈ p, i) = true) : p ∈ cands M S := by
  have hlt : ∀ x ∈ p.erase M, x < M := fun x hx =>
    lt_of_le_of_ne (hle x (hS (Finset.mem_of_mem_erase hx))) (Finset.ne_of_mem_erase hx)
  have hp : p = insert M (p.erase M) := (Finset.insert_erase hM).symm
  have hce : (p.erase M).card ≤ 2 := by
    rw [Finset.card_erase_of_mem hM]; omega
  unfold cands
  rw [List.mem_filter]
  refine ⟨?_, by simp [hs, hS]⟩
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range, List.mem_singleton]
  have h3 : (p.erase M).card = 0 ∨ (p.erase M).card = 1 ∨ (p.erase M).card = 2 := by omega
  rcases h3 with h | h | h
  · rw [Finset.card_eq_zero] at h
    left; left
    rw [hp, h]; rfl
  · obtain ⟨y, hy⟩ := Finset.card_eq_one.1 h
    left; right
    refine ⟨y, hlt y (by simp [hy]), ?_⟩
    rw [hp, hy]
  · obtain ⟨y, z, hne, hy⟩ := Finset.card_eq_two.1 h
    right
    rcases lt_or_gt_of_ne hne with h1 | h1
    · refine ⟨z, hlt z (by simp [hy]), y, h1, ?_⟩
      rw [hp, hy, Finset.pair_comm]
    · refine ⟨y, hlt y (by simp [hy]), z, h1, ?_⟩
      rw [hp, hy]

lemma mem_enum : ∀ (m : ℕ) (S : Finset ℕ) (C : Finset (Finset ℕ)),
    (∀ x ∈ S, 1 ≤ x ∧ x ≤ m) → (∀ x, x ∈ S ↔ ∃ p ∈ C, x ∈ p) →
    (∀ p ∈ C, ∀ q ∈ C, ∀ x, x ∈ p → x ∈ q → p = q) → (∀ p ∈ C, p.Nonempty) →
    (∀ p ∈ C, p.card ≤ 3 ∧ okSum (∑ i ∈ p, i) = true) → C ∈ enum m S := by
  intro m
  induction m with
  | zero =>
    intro S C hS hC _ hne _
    have : C = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨x, hx⟩ := hne p hp
      have := hS x ((hC x).2 ⟨p, hp, hx⟩)
      omega
    simp [enum, this]
  | succ m ih =>
    intro S C hS hC hd hne hg
    unfold enum
    split_ifs with hm
    · obtain ⟨p, hp, hmp⟩ := (hC _).1 hm
      rw [List.mem_flatMap]
      refine ⟨p, mem_cands hmp (fun x hx => (hC x).2 ⟨p, hp, hx⟩) (fun x hx => (hS x hx).2)
        (hg p hp).1 (hg p hp).2, ?_⟩
      rw [List.mem_map]
      refine ⟨C.erase p, ih _ _ ?_ ?_ ?_ ?_ ?_, Finset.insert_erase hp⟩
      · intro x hx
        rw [Finset.mem_sdiff] at hx
        have h1 := hS x hx.1
        have h2 : x ≠ m + 1 := fun h => hx.2 (h ▸ hmp)
        omega
      · intro x
        rw [Finset.mem_sdiff, hC x]
        constructor
        · rintro ⟨⟨q, hq, hxq⟩, hxp⟩
          exact ⟨q, Finset.mem_erase.2 ⟨fun h => hxp (h ▸ hxq), hq⟩, hxq⟩
        · rintro ⟨q, hq, hxq⟩
          rw [Finset.mem_erase] at hq
          exact ⟨⟨q, hq.2, hxq⟩, fun hxp => hq.1 (hd q hq.2 p hp x hxq hxp)⟩
      · exact fun q hq r hr => hd q (Finset.mem_of_mem_erase hq) r (Finset.mem_of_mem_erase hr)
      · exact fun q hq => hne q (Finset.mem_of_mem_erase hq)
      · exact fun q hq => hg q (Finset.mem_of_mem_erase hq)
    · refine ih S C ?_ hC hd hne hg
      intro x hx
      have h1 := hS x hx
      have h2 : x ≠ m + 1 := fun h => hm (h ▸ hx)
      omega

lemma enum_length : (enum 21 (Finset.Icc 1 21)).length = 2 := by decide +kernel

lemma parts_mem_enum (P : Finpartition (Finset.Icc 1 21)) (hP : IsThreeGood P) :
    P.parts ∈ enum 21 (Finset.Icc 1 21) := by
  refine mem_enum 21 _ _ (fun x hx => Finset.mem_Icc.1 hx) ?_ ?_ ?_ ?_
  · intro x
    exact ⟨fun hx => P.exists_mem hx, fun ⟨p, hp, hx⟩ => P.le hp hx⟩
  · exact fun p hp q hq x hxp hxq => P.eq_of_mem_parts hp hq hxp hxq
  · exact fun p hp => P.nonempty_of_mem_parts hp
  · intro p hp
    obtain ⟨hc, t, ht⟩ := hP p hp
    refine ⟨hc, ?_⟩
    have h1 : ∑ i ∈ p, i ≤ p.card • 21 :=
      Finset.sum_le_card_nsmul p (fun i => i) 21 (fun x hx => (Finset.mem_Icc.1 (P.le hp hx)).2)
    have h2 : (3 : ℕ) ^ t < 3 ^ 4 := by
      rw [← ht]; simp only [smul_eq_mul] at h1; omega
    have h3 : t < 4 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h2
    rw [ht]
    interval_cases t <;> decide

/-- `[21]` has at most two `3`-good partitions. -/
lemma ncard_le_two : {P : Finpartition (Finset.Icc 1 21) | IsThreeGood P}.ncard ≤ 2 := by
  have h := Set.ncard_le_ncard_of_injOn (s := {P : Finpartition (Finset.Icc 1 21) | IsThreeGood P})
    (t := ((enum 21 (Finset.Icc 1 21)).toFinset : Set (Finset (Finset ℕ))))
    (fun P => P.parts) (fun P hP => by simpa using parts_mem_enum P hP)
    (fun P _ Q _ h => Finpartition.ext h) (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h
  exact h.trans ((List.toFinset_card_le _).trans enum_length.le)

/-- The conjecture is false: `n = 21 = 3^3 - 6` is a counterexample. -/
theorem solution : ¬ Statement := by
  intro H
  have key : ∀ t : ℕ, 2 ≤ t → t = 2 ∨ t = 3 ∨ 81 ≤ 3 ^ t := by
    intro t ht
    rcases Nat.lt_or_ge t 4 with h | h
    · omega
    · right; right
      calc 81 = 3 ^ 4 := by norm_num
        _ ≤ 3 ^ t := Nat.pow_le_pow_right (by norm_num) h
  have h := H 21 (by norm_num) ?_ ?_ (by norm_num)
  · exact absurd ncard_le_two (by omega)
  · rintro (h | h | h | h | ⟨t, ht, h⟩)
    · omega
    · omega
    · omega
    · omega
    · rcases key t ht with rfl | rfl | h81
      · norm_num at h
      · norm_num at h
      · omega
  · rintro ⟨t, ht, h⟩
    rcases key t ht with rfl | rfl | h81
    · norm_num at h
    · norm_num at h
    · omega

end Swarm
