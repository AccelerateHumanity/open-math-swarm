import FormalConjectures.OEIS.«331631»

/-!
# OEIS A331631 is a permutation of the positive integers

The sequence starts a block at the least missing positive integer `s`, lists `s, 3 s, 9 s, ...`
and stops the block at the first positive exponent `e` such that the decimal expansion of
`s * 3 ^ e` contains the decimal expansion of `s`.

* **Every block is finite.** `log₁₀ 3` is irrational, so the multiples `n * log₁₀ 3` (`n` a natural
  number) are dense modulo `1`. Hence there are `n > 0` and `m` with
  `10 ^ m < 3 ^ n < (1 + 1 / s) * 10 ^ m`, so `s * 10 ^ m ≤ s * 3 ^ n < (s + 1) * 10 ^ m`, that is,
  the decimal expansion of `s * 3 ^ n` begins with the one of `s`.
* **No value is repeated.** If `s' * 3 ^ i = s * 3 ^ j` with `s' < s` two seeds, `i` at most the
  stopping exponent of `s'`, then `i > j` and `s = s' * 3 ^ (i - j)` already occurs in the block
  of `s'`, so `s` was not missing when it was chosen.
* **Every positive integer occurs.** The seeds are strictly increasing, and a positive integer
  that never occurs would be an upper bound for all the seeds.
-/

namespace Swarm

open OeisA331631

/-! ## Step 1: the stopping exponent exists -/

/-- If `s * 10 ^ m ≤ v < (s + 1) * 10 ^ m`, then the decimal expansion of `v` starts with the one
of `s`. -/
lemma containsSeed_of_bounds {s v m : ℕ} (hs : 0 < s) (h1 : s * 10 ^ m ≤ v)
    (h2 : v < (s + 1) * 10 ^ m) : ContainsSeed s v := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h1
  have hr' : r < 10 ^ m := by
    rw [hr, Nat.add_mul, Nat.one_mul] at h2
    exact Nat.lt_of_add_lt_add_left h2
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ((Nat.digits_length_le_iff (by norm_num) r).2 hr')
  have key := Nat.digits_append_zeroes_append_digits (b := 10) (k := k) (m := s) (n := r)
    (by norm_num) hs
  have hv : v = r + 10 ^ ((Nat.digits 10 r).length + k) * s := by
    rw [hr, ← hk]
    ring
  unfold ContainsSeed
  rw [hv, ← key]
  exact (List.suffix_append _ _).isInfix

lemma irrational_logb_ten_three : Irrational (Real.logb 10 3) := by
  rintro ⟨q, hq⟩
  have hpos : (0 : ℝ) < Real.logb 10 3 := Real.logb_pos (by norm_num) (by norm_num)
  have hq0 : 0 < q := by
    have h : (0 : ℝ) < (q : ℝ) := by rw [hq]; exact hpos
    exact_mod_cast h
  have hnum : 0 < q.num := Rat.num_pos.2 hq0
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le hnum.le
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [hp] at hnum
    simp at hnum
  have h1 : (q : ℝ) * (q.den : ℝ) = (p : ℝ) := by
    have h2 : (q : ℚ) * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    rw [hp] at h2
    exact_mod_cast h2
  have h4 : (3 : ℝ) ^ q.den = (10 : ℝ) ^ p := by
    have h5 : (10 : ℝ) ^ (q : ℝ) = 3 := by
      rw [hq]
      exact Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
    calc (3 : ℝ) ^ q.den = ((10 : ℝ) ^ (q : ℝ)) ^ q.den := by rw [h5]
      _ = (10 : ℝ) ^ ((q : ℝ) * (q.den : ℝ)) := by
          rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
      _ = (10 : ℝ) ^ p := by rw [h1, Real.rpow_natCast]
  have h6 : (3 : ℕ) ^ q.den = 10 ^ p := by exact_mod_cast h4
  have h7 : Odd ((3 : ℕ) ^ q.den) := Odd.pow (by decide)
  have h8 : Even ((10 : ℕ) ^ p) := Even.pow_of_ne_zero (by decide) hp0
  rw [h6] at h7
  exact (Nat.not_even_iff_odd.2 h7) h8

lemma denseRange_nsmul_logb :
    DenseRange (fun n : ℕ => n • ((Real.logb 10 3 : ℝ) : AddCircle (1 : ℝ))) := by
  have h : DenseRange (fun n : ℤ => n • ((Real.logb 10 3 : ℝ) : AddCircle (1 : ℝ))) :=
    AddCircle.denseRange_zsmul_coe_iff.2 (by rw [div_one]; exact irrational_logb_ten_three)
  exact denseRange_zsmul_iff_nsmul.1 h

lemma exists_exponent_aux (θ : ℝ) (hθ0 : 0 < θ) (hθ : (10 : ℝ) ^ θ = 3)
    (hd : DenseRange (fun n : ℕ => n • ((θ : ℝ) : AddCircle (1 : ℝ)))) (s : ℕ) (hs : 0 < s) :
    ∃ n m : ℕ, 0 < n ∧ s * 10 ^ m ≤ s * 3 ^ n ∧ s * 3 ^ n < (s + 1) * 10 ^ m := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hinv0 : (0 : ℝ) < 1 / s := by positivity
  have hinv1 : (1 : ℝ) / s ≤ 1 := by
    rw [div_le_one hs']
    exact hs1
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ (10 : ℝ) ^ δ = 1 + 1 / s := by
    refine ⟨Real.logb 10 (1 + 1 / s), Real.logb_pos (by norm_num) (by linarith), ?_,
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)⟩
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity), Real.rpow_one]
    linarith
  have hopen : IsOpen ((fun x : ℝ => (x : AddCircle (1 : ℝ))) '' Set.Ioo 0 δ) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hne : ((fun x : ℝ => (x : AddCircle (1 : ℝ))) '' Set.Ioo 0 δ).Nonempty :=
    (Set.nonempty_Ioo.2 hδ0).image _
  obtain ⟨n, t, ⟨ht0, htδ⟩, ht⟩ := hd.exists_mem_open hopen hne
  have ht' : ((t : ℝ) : AddCircle (1 : ℝ)) = n • ((θ : ℝ) : AddCircle (1 : ℝ)) := ht
  have hzero : (((n : ℝ) * θ - t : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, sub_eq_zero, ← nsmul_eq_mul, AddCircle.coe_nsmul]
    exact ht'.symm
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 hzero
  have hz' : (z : ℝ) = n * θ - t := by
    rw [← hz]
    simp
  have hz0 : 0 ≤ z := by
    have h1 : (-1 : ℝ) < z := by
      have h2 : 0 ≤ (n : ℝ) * θ := by positivity
      rw [hz']
      linarith
    have h3 : (-1 : ℤ) < z := by exact_mod_cast h1
    omega
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso
      have h1 : (z : ℝ) < 0 := by
        rw [hz', h]
        push_cast
        linarith
      have h2 : z < 0 := by exact_mod_cast h1
      omega
    · exact h
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hz0
  have hexp : θ * (n : ℝ) = (m : ℝ) + t := by
    have h1 : (z : ℝ) = (m : ℝ) := by
      rw [hm]
      push_cast
      rfl
    rw [← h1, hz']
    ring
  have hpow : (3 : ℝ) ^ n = (10 : ℝ) ^ m * (10 : ℝ) ^ t := by
    calc (3 : ℝ) ^ n = ((10 : ℝ) ^ θ) ^ n := by rw [hθ]
      _ = (10 : ℝ) ^ (θ * (n : ℝ)) := by rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
      _ = (10 : ℝ) ^ ((m : ℝ) + t) := by rw [hexp]
      _ = (10 : ℝ) ^ m * (10 : ℝ) ^ t := by rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
  have ht1 : (1 : ℝ) < (10 : ℝ) ^ t := Real.one_lt_rpow (by norm_num) ht0
  have ht2 : (10 : ℝ) ^ t < 1 + 1 / s := by
    rw [← hδ]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) htδ
  have h10 : (0 : ℝ) < (10 : ℝ) ^ m := by positivity
  refine ⟨n, m, hn0, ?_, ?_⟩
  · have h1 : (10 : ℝ) ^ m ≤ (3 : ℝ) ^ n := by
      rw [hpow]
      exact le_mul_of_one_le_right h10.le ht1.le
    have h2 : (10 : ℕ) ^ m ≤ 3 ^ n := by exact_mod_cast h1
    exact Nat.mul_le_mul_left s h2
  · have h1 : (s : ℝ) * (10 : ℝ) ^ t < s + 1 := by
      have h3 : (s : ℝ) * (10 : ℝ) ^ t < s * (1 + 1 / s) := mul_lt_mul_of_pos_left ht2 hs'
      have h4 : (s : ℝ) * (1 + 1 / s) = s + 1 := by
        rw [mul_add, mul_one, mul_one_div_cancel hs'.ne']
      linarith
    have h2 : (s : ℝ) * (3 : ℝ) ^ n < ((s : ℝ) + 1) * (10 : ℝ) ^ m := by
      calc (s : ℝ) * (3 : ℝ) ^ n = ((s : ℝ) * (10 : ℝ) ^ t) * (10 : ℝ) ^ m := by
            rw [hpow]
            ring
        _ < ((s : ℝ) + 1) * (10 : ℝ) ^ m := mul_lt_mul_of_pos_right h1 h10
    exact_mod_cast h2

/-- For every positive seed, there is a first positive exponent at which the block stops. -/
lemma exists_stopsAt (s : ℕ) (hs : 0 < s) : ∃ e, StopsAt s e := by
  classical
  obtain ⟨n, m, hn, h1, h2⟩ := exists_exponent_aux (Real.logb 10 3)
    (Real.logb_pos (by norm_num) (by norm_num))
    (Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)) denseRange_nsmul_logb s hs
  have hex : ∃ e, 0 < e ∧ ContainsSeed s (s * 3 ^ e) := ⟨n, hn, containsSeed_of_bounds hs h1 h2⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun j hj hlt hcon => Nat.find_min hex hlt ⟨hj, hcon⟩⟩

/-! ## Step 2: every sequence that follows the rule is a permutation -/

lemma perm_of_followsRule {a : ℕ → ℕ} (h : FollowsRule a) :
    Function.Injective a ∧ ∀ k > 0, ∃ n, a n = k := by
  obtain ⟨b, e, hb0, hrule⟩ := h
  have hL : ∀ p, LeastMissingBefore a (b p) (a (b p)) := fun p => (hrule p).1
  have hB : ∀ p, ∀ j ≤ e p, a (b p + j) = a (b p) * 3 ^ j := fun p => (hrule p).2.2.1
  have hN : ∀ p, b (p + 1) = b p + e p + 1 := fun p => (hrule p).2.2.2
  have hmono : StrictMono b := strictMono_nat_of_lt_succ (fun p => by rw [hN p]; omega)
  have hseed : StrictMono (fun p => a (b p)) := by
    refine strictMono_nat_of_lt_succ (fun p => ?_)
    have hlt : b p < b (p + 1) := hmono (Nat.lt_succ_self p)
    have h1 : MissingBefore a (b p) (a (b (p + 1))) :=
      ⟨(hL (p + 1)).1.1, fun i hi => (hL (p + 1)).1.2 i (lt_trans hi hlt)⟩
    exact lt_of_le_of_ne ((hL p).2 _ h1) ((hL (p + 1)).1.2 (b p) hlt)
  have hdecomp : ∀ n, ∃ p j, j ≤ e p ∧ n = b p + j := by
    intro n
    induction n with
    | zero => exact ⟨0, 0, Nat.zero_le _, by rw [hb0]⟩
    | succ n ih =>
      obtain ⟨p, j, hj, hn⟩ := ih
      rcases Nat.lt_or_ge j (e p) with h | h
      · exact ⟨p, j + 1, h, by omega⟩
      · exact ⟨p + 1, 0, Nat.zero_le _, by rw [hN p]; omega⟩
  have hcross : ∀ p q i j, p < q → i ≤ e p → j ≤ e q → a (b p + i) ≠ a (b q + j) := by
    intro p q i j hpq hi hj heq
    rw [hB p i hi, hB q j hj] at heq
    have hlt : a (b p) < a (b q) := hseed hpq
    have h3 : ∀ x : ℕ, 0 < 3 ^ x := fun x => Nat.pow_pos (by norm_num)
    rcases le_or_gt i j with hij | hij
    · have h1 : a (b p) * 3 ^ i < a (b q) * 3 ^ j :=
        calc a (b p) * 3 ^ i < a (b q) * 3 ^ i := Nat.mul_lt_mul_of_pos_right hlt (h3 i)
          _ ≤ a (b q) * 3 ^ j :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hij)
      exact absurd heq (ne_of_lt h1)
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_of_lt hij)
      have h1 : a (b p) * 3 ^ d = a (b q) := by
        apply Nat.eq_of_mul_eq_mul_right (h3 j)
        rw [← heq, hd, pow_add]
        ring
      have h2 : a (b p + d) = a (b q) := by rw [hB p d (by omega), h1]
      have h4 : b p + d < b q := by
        have h5 : b (p + 1) ≤ b q := hmono.monotone hpq
        have h6 := hN p
        omega
      exact (hL q).1.2 _ h4 h2
  constructor
  · intro n m hnm
    obtain ⟨p, i, hi, rfl⟩ := hdecomp n
    obtain ⟨q, j, hj, rfl⟩ := hdecomp m
    rcases lt_trichotomy p q with h | h | h
    · exact absurd hnm (hcross p q i j h hi hj)
    · subst h
      rw [hB _ i hi, hB _ j hj] at hnm
      have h2 : 3 ^ i = 3 ^ j := Nat.eq_of_mul_eq_mul_left (hL _).1.1 hnm
      have h3 : i = j := Nat.pow_right_injective (by norm_num : 2 ≤ 3) h2
      rw [h3]
    · exact absurd hnm.symm (hcross q p j i h hj hi)
  · intro k hk
    by_contra hcon
    have hcon' : ∀ n, a n ≠ k := fun n hn => hcon ⟨n, hn⟩
    have h1 : a (b (k + 1)) ≤ k := (hL (k + 1)).2 k ⟨hk, fun i _ => hcon' i⟩
    have h2 : k + 1 ≤ a (b (k + 1)) := hseed.le_apply
    omega

/-! ## Step 3: a sequence that follows the rule exists -/

/-- The stopping exponent of a seed. -/
noncomputable def E (s : ℕ) : ℕ :=
  if h : 0 < s then Classical.choose (exists_stopsAt s h) else 0

lemma E_spec (s : ℕ) (hs : 0 < s) : StopsAt s (E s) := by
  unfold E
  rw [dif_pos hs]
  exact Classical.choose_spec (exists_stopsAt s hs)

lemma exists_missing (l : List ℕ) : ∃ s, 0 < s ∧ s ∉ l := by
  classical
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (insert 0 l.toFinset)
  refine ⟨s, Nat.pos_of_ne_zero ?_, ?_⟩
  · rintro rfl
    exact hs (Finset.mem_insert_self _ _)
  · intro hmem
    exact hs (Finset.mem_insert_of_mem (List.mem_toFinset.2 hmem))

/-- The least positive integer missing from a finite list. -/
noncomputable def S (l : List ℕ) : ℕ := sInf {s | 0 < s ∧ s ∉ l}

lemma S_mem (l : List ℕ) : 0 < S l ∧ S l ∉ l :=
  Nat.sInf_mem (s := {s | 0 < s ∧ s ∉ l}) (exists_missing l)

lemma S_le {l : List ℕ} {v : ℕ} (h0 : 0 < v) (h1 : v ∉ l) : S l ≤ v :=
  Nat.sInf_le (s := {s | 0 < s ∧ s ∉ l}) ⟨h0, h1⟩

/-- The concatenation of the first `k` blocks. -/
noncomputable def H : ℕ → List ℕ
  | 0 => []
  | k + 1 => H k ++ blockValues (S (H k)) (E (S (H k)))

lemma H_succ (k : ℕ) : H (k + 1) = H k ++ blockValues (S (H k)) (E (S (H k))) := rfl

lemma H_length_succ (k : ℕ) : (H (k + 1)).length = (H k).length + E (S (H k)) + 1 := by
  rw [H_succ, List.length_append, block_values_length, Nat.add_assoc]

lemma le_length_H (k : ℕ) : k ≤ (H k).length := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [H_length_succ]
    omega

lemma H_prefix {i j : ℕ} (h : i ≤ j) : ∃ t, H i ++ t = H j := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨[], List.append_nil _⟩
  | succ j hj ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨t ++ blockValues (S (H j)) (E (S (H j))), by
      rw [← List.append_assoc, ht, H_succ]⟩

/-- The sequence: the `n`-th entry (from zero) of the concatenation of all the blocks. -/
noncomputable def A (n : ℕ) : ℕ := ((H (n + 1))[n]?).getD 0

lemma A_eq {k n v : ℕ} (h : (H k)[n]? = some v) : A n = v := by
  have h1 : n < (H (n + 1)).length := lt_of_lt_of_le (Nat.lt_succ_self n) (le_length_H (n + 1))
  have h2 : (H (n + 1))[n]? = some v := by
    rcases le_total k (n + 1) with hk | hk
    · obtain ⟨t, ht⟩ := H_prefix hk
      rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]
      exact h
    · obtain ⟨t, ht⟩ := H_prefix hk
      rw [← ht, List.getElem?_append_left h1] at h
      exact h
  unfold A
  rw [h2]
  rfl

lemma mem_H {k v : ℕ} : v ∈ H k ↔ ∃ i < (H k).length, A i = v := by
  constructor
  · intro hv
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hv
    exact ⟨i, (List.getElem?_eq_some_iff.1 hi).1, A_eq hi⟩
  · rintro ⟨i, hi, rfl⟩
    have h1 : (H k)[i]? = some ((H k)[i]) := List.getElem?_eq_getElem hi
    rw [A_eq h1]
    exact List.getElem_mem hi

lemma A_block (k j : ℕ) (hj : j ≤ E (S (H k))) : A ((H k).length + j) = S (H k) * 3 ^ j := by
  apply A_eq (k := k + 1)
  have hj' : j < E (S (H k)) + 1 := Nat.lt_succ_of_le hj
  rw [H_succ, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  simp [blockValues, List.getElem?_range hj']

lemma A_follows : FollowsRule A := by
  refine ⟨fun k => (H k).length, fun k => E (S (H k)), rfl, fun k => ?_⟩
  have hseed : A (H k).length = S (H k) := by
    have h := A_block k 0 (Nat.zero_le _)
    rwa [Nat.add_zero, pow_zero, Nat.mul_one] at h
  show LeastMissingBefore A (H k).length (A (H k).length) ∧
    StopsAt (A (H k).length) (E (S (H k))) ∧
    (∀ j ≤ E (S (H k)), A ((H k).length + j) = A (H k).length * 3 ^ j) ∧
    (H (k + 1)).length = (H k).length + E (S (H k)) + 1
  rw [hseed]
  refine ⟨⟨⟨(S_mem _).1, fun i hi h => (S_mem (H k)).2 (mem_H.2 ⟨i, hi, h⟩)⟩, fun v hv => ?_⟩,
    E_spec _ (S_mem _).1, fun j hj => A_block k j hj, H_length_succ k⟩
  refine S_le hv.1 (fun hmem => ?_)
  obtain ⟨i, hi, h⟩ := mem_H.1 hmem
  exact hv.2 i hi h

/-- OEIS A331631 is a permutation of the positive integers. -/
theorem solution : type_of% @OeisA331631.conjecture :=
  ⟨A, A_follows, perm_of_followsRule A_follows⟩

end Swarm
