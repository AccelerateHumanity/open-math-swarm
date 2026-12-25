import FormalConjectures.ErdosProblems.«790»

/- Conditional bridge, NOT a proof of the target: the hypothesis `h` is the matching-order
theorem published in github.com/Ghuffy1/erdos790-jsp (lower bound: S. Korsky), with the
extremal function written there as a supremum. -/
namespace Swarm
open Filter

theorem l_eq (n : ℕ) : Erdos790.l n = sSup {m : ℕ | Erdos790.Guarantees n m} := by
  classical
  have h0 : Erdos790.Guarantees n 0 := by
    intro A _
    exact ⟨∅, Finset.empty_subset _, by intro a ha; simp at ha, by simp⟩
  have hle : ∀ m, Erdos790.Guarantees n m → m ≤ n := by
    intro m hm
    obtain ⟨B, hB, -, hc⟩ := hm ((Finset.range n).map ⟨fun k : ℕ => (k : ℤ), Nat.cast_injective⟩)
      (by simp)
    exact hc.trans ((Finset.card_le_card hB).trans (by simp))
  unfold Erdos790.l
  apply le_antisymm
  · exact le_csSup ⟨n, fun m hm => hle m hm⟩ (Nat.findGreatest_spec (Nat.zero_le n) h0)
  · exact csSup_le ⟨0, h0⟩ fun m hm => Nat.le_findGreatest (hle m hm) hm

noncomputable def answer : ℕ → ℝ := fun n ↦ (n : ℝ) / Real.log n ^ 2

theorem conditional
    (h : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c * n / Real.log n ^ 2 ≤ ((sSup {m : ℕ | Erdos790.Guarantees n m} : ℕ) : ℝ) ∧
      ((sSup {m : ℕ | Erdos790.Guarantees n m} : ℕ) : ℝ) ≤ C * n / Real.log n ^ 2) :
    (fun n ↦ (Erdos790.l n : ℝ)) =Θ[atTop] answer := by
  obtain ⟨c, hc, C, hC, h⟩ := h
  have hpos : ∀ n : ℕ, 0 ≤ answer n := fun n => by unfold answer; positivity
  constructor
  · refine Asymptotics.IsBigO.of_bound C (h.mono fun n hn => ?_)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (hpos n), l_eq]
    simpa [answer, mul_div_assoc] using hn.2
  · refine Asymptotics.IsBigO.of_bound c⁻¹ (h.mono fun n hn => ?_)
    rw [Real.norm_of_nonneg (hpos n), Real.norm_of_nonneg (Nat.cast_nonneg _), l_eq]
    rw [le_inv_mul_iff₀ hc]
    simpa [answer, mul_div_assoc] using hn.1

#print axioms conditional
end Swarm
