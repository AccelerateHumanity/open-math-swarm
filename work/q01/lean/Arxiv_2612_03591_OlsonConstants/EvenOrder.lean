import FormalConjectures.Arxiv.«2612.03591».OlsonConstants

namespace Swarm
open Arxiv.«2612.03591»

/-- Sum of the "levels" `0,1,1,2,2,3,3,...`. -/
lemma sum_levels (t : ℕ) : 4 * ∑ i ∈ Finset.range t, (i + 1) / 2 ≤ t ^ 2 := by
  have key : ∀ t : ℕ, ∑ i ∈ Finset.range t, (i + 1) / 2 = t ^ 2 / 4 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, ih]
      rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
      · have h1 : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
        have h2 : (2 * s + 1) ^ 2 = 4 * (s ^ 2 + s) + 1 := by ring
        rw [h1, h2]; omega
      · have h1 : (2 * s + 1) ^ 2 = 4 * (s ^ 2 + s) + 1 := by ring
        have h2 : (2 * s + 1 + 1) ^ 2 = 4 * (s ^ 2 + 2 * s + 1) := by ring
        rw [h1, h2]; omega
  rw [key]; omega

/-- The natural-number representatives of the zero-sum free set in `ZMod (2 * m)`. -/
def rep (m i : ℕ) : ℕ := (i + 1) / 2 + m * ((i + 1) % 2)

/-- `ZMod (2 * m)` has a zero-sum free set of every size `t` with `t ^ 2 < 4 * m`. -/
theorem exists_zeroSumFree (m t : ℕ) (h : t ^ 2 < 4 * m) :
    ∃ B : Finset (ZMod (2 * m)), B.card = t ∧ IsZeroSumFree B := by
  classical
  have hsum := sum_levels t
  have hlev : ∀ i ∈ Finset.range t, (i + 1) / 2 < m := by
    intro i hi
    have := Finset.single_le_sum (f := fun i => (i + 1) / 2) (fun _ _ => Nat.zero_le _) hi
    omega
  let f : ℕ → ZMod (2 * m) := fun i => ((rep m i : ℕ) : ZMod (2 * m))
  have hinj : Set.InjOn f (Finset.range t : Set ℕ) := by
    intro i hi j hj hij
    have hi' := hlev i (by simpa using hi)
    have hj' := hlev j (by simpa using hj)
    have := (ZMod.natCast_eq_natCast_iff _ _ _).1 hij
    have hlt : ∀ k, (k + 1) / 2 < m → rep m k < 2 * m := by
      intro k hk
      unfold rep
      rcases Nat.mod_two_eq_zero_or_one (k + 1) with h | h <;> rw [h] <;> omega
    have heq := Nat.ModEq.eq_of_lt_of_lt this (hlt i hi') (hlt j hj')
    unfold rep at heq
    rcases Nat.mod_two_eq_zero_or_one (i + 1) with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one (j + 1) with h2 | h2 <;>
      rw [h1, h2] at heq <;> omega
  refine ⟨(Finset.range t).image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  · intro S hS hne h0
    obtain ⟨I, hI, rfl⟩ := Finset.subset_image_iff.1 hS
    have hI' : I ⊆ Finset.range t := by exact_mod_cast hI
    rw [Finset.sum_image (hinj.mono (by exact_mod_cast hI))] at h0
    have h0' : ((∑ i ∈ I, rep m i : ℕ) : ZMod (2 * m)) = 0 := by
      push_cast; exact h0
    rw [ZMod.natCast_eq_zero_iff] at h0'
    have hsplit : ∑ i ∈ I, rep m i = ∑ i ∈ I, (i + 1) / 2 + m * ∑ i ∈ I, (i + 1) % 2 := by
      simp only [rep]
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    have hle : ∑ i ∈ I, (i + 1) / 2 ≤ ∑ i ∈ Finset.range t, (i + 1) / 2 :=
      Finset.sum_le_sum_of_subset hI'
    have hd : m ∣ ∑ i ∈ I, (i + 1) / 2 := by
      have := (Dvd.intro_left 2 rfl : m ∣ 2 * m).trans h0'
      rw [hsplit] at this
      exact (Nat.dvd_add_left (Dvd.intro _ rfl)).1 this
    have hz : ∑ i ∈ I, (i + 1) / 2 = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    have hall : ∀ i ∈ I, i = 0 := by
      intro i hi
      have := (Finset.sum_eq_zero_iff.1 hz) i hi
      omega
    have hI0 : I = {0} := by
      have hne' : I.Nonempty := by simpa using hne
      exact Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨hne', hall⟩
    subst hI0
    simp only [Finset.sum_singleton, rep] at h0'
    have : m = 0 := by
      by_contra hm
      have := Nat.le_of_dvd (by omega) h0'
      omega
    omega

/-- For a group of even order, the Erdős threshold implies Subocz's inequality. -/
theorem subocz_of_threshold_even (G : Type) [AddCommGroup G] [Fintype G]
    (heven : Even (Fintype.card G))
    (herd : ∀ A : Finset G, Real.sqrt (2 * Fintype.card G) ≤ A.card → ¬ IsZeroSumFree A) :
    olsonConstant G ≤ olsonConstant (ZMod (Fintype.card G)) := by
  obtain ⟨m, hm⟩ := heven
  have hm' : Fintype.card G = 2 * m := by omega
  have hpos := olsonConstant_pos G
  have hnot : olsonConstant G - 1 ∉ {k : ℕ | ∀ A : Finset G, A.card = k → ¬ IsZeroSumFree A} :=
    Nat.notMem_of_lt_sInf (by unfold olsonConstant at *; omega)
  simp only [Set.mem_ofPred_eq, not_forall, not_not] at hnot
  obtain ⟨A, hA, hfree⟩ := hnot
  have hlt : (A.card : ℝ) < Real.sqrt (2 * Fintype.card G) := by
    by_contra hcon
    exact herd A (not_lt.1 hcon) hfree
  have hsq : A.card ^ 2 < 4 * m := by
    rw [Real.lt_sqrt (by positivity), hm'] at hlt
    have : ((A.card ^ 2 : ℕ) : ℝ) < ((4 * m : ℕ) : ℝ) := by push_cast at hlt ⊢; linarith
    exact_mod_cast this
  obtain ⟨B, hB, hBfree⟩ := exists_zeroSumFree m A.card hsq
  rw [hm']
  have : NeZero (2 * m) := ⟨by rw [← hm']; exact Fintype.card_ne_zero⟩
  have := lt_olsonConstant_of_isZeroSumFree hBfree
  omega

#print axioms subocz_of_threshold_even
end Swarm
