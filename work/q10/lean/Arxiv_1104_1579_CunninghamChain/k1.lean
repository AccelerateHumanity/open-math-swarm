import FormalConjectures.Arxiv.«1104.1579».CunninghamChain

namespace Swarm

open CunninghamChain

theorem firstKind_one : Set.Infinite {p : ℕ | IsFirstKindChainOfLength p 1} := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨p, hp, hnp, hmod⟩ := Nat.exists_prime_gt_modEq_one (n + 3) (by norm_num : (3:ℕ) ≠ 0)
  refine ⟨p, ⟨by norm_num, ?_, ?_⟩, by omega⟩
  · intro i hi
    have : i = 0 := by omega
    subst this
    simpa [firstKindTerm] using hp
  · simp only [firstKindTerm]
    intro h
    have h3 : 3 ∣ 2 * p + 1 := by
      have := hmod
      unfold Nat.ModEq at this
      omega
    rcases h.eq_one_or_self_of_dvd 3 h3 with h' | h' <;> omega

theorem secondKind_one : Set.Infinite {p : ℕ | IsSecondKindChainOfLength p 1} := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  have hu : IsUnit (2 : ZMod 3) := by decide
  obtain ⟨p, hnp, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu (n + 3)
  have hm : p % 3 = 2 := by
    have : ((p : ℕ) : ZMod 3) = ((2 : ℕ) : ZMod 3) := by simpa using hmod
    rw [ZMod.natCast_eq_natCast_iff'] at this
    simpa using this
  refine ⟨p, ⟨by norm_num, ?_, ?_⟩, by omega⟩
  · intro i hi
    have : i = 0 := by omega
    subst this
    simpa [secondKindTerm] using hp
  · simp only [secondKindTerm]
    intro h
    have h3 : 3 ∣ 2 * p - 1 := by omega
    rcases h.eq_one_or_self_of_dvd 3 h3 with h' | h' <;> omega

end Swarm
