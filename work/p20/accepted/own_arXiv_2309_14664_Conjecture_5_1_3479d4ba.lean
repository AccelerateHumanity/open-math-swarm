import Mathlib

namespace Swarm

open Module

/-- Conjecture 5.1 of M. Aliabadi et al., "Conditions for matchability in groups and field
extensions II" (arXiv:2309.14664), as printed: Let `K ⊂ L` be a field extension and `A, B ⊂ L`
be `K`-subspaces of finite positive dimension. Assume that for every `a, b ∈ L` and every
nontrivial proper finite intermediate field `K ⊂ M ⊊ L` we have
`dim_K (aM ∩ A) + dim_K (bM ∩ B) ≤ [M : K] + 1`. Then for all nonzero `K`-subspaces `S ⊂ A`,
`T ⊂ B` we have `dim_K ⟨ST⟩ ≥ dim_K S + dim_K T - 1`, where `⟨ST⟩ = S * T` is the `K`-span of
all products. Here `aM` is the image of `M` under multiplication by `a`. -/
def Statement : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (A B : Submodule K L),
    FiniteDimensional K A → FiniteDimensional K B →
    0 < finrank K A → 0 < finrank K B →
    (∀ (a b : L) (M : IntermediateField K L), M ≠ ⊥ → M ≠ ⊤ → FiniteDimensional K M →
      finrank K ↥((Submodule.map (LinearMap.mulLeft K a) M.toSubalgebra.toSubmodule) ⊓ A) +
      finrank K ↥((Submodule.map (LinearMap.mulLeft K b) M.toSubalgebra.toSubmodule) ⊓ B)
        ≤ finrank K M + 1) →
    ∀ S T : Submodule K L, S ≤ A → T ≤ B → S ≠ ⊥ → T ≠ ⊥ →
      finrank K S + finrank K T ≤ finrank K ↥(S * T) + 1

theorem solution : ¬ Statement := by
  intro h
  have h2 : finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have := IntermediateField.isSimpleOrder_of_finrank_prime ℝ ℂ (h2 ▸ Nat.prime_two)
  have htop : finrank ℝ (⊤ : Submodule ℝ ℂ) = 2 := by rw [finrank_top, h2]
  have key := h ℝ ℂ ⊤ ⊤ inferInstance inferInstance (by omega) (by omega)
    (fun a b M h1 h3 _ => by
      rcases IsSimpleOrder.eq_bot_or_eq_top M with hM | hM
      · exact absurd hM h1
      · exact absurd hM h3)
    ⊤ ⊤ le_rfl le_rfl bot_ne_top.symm bot_ne_top.symm
  have hle : finrank ℝ ↥((⊤ : Submodule ℝ ℂ) * ⊤) ≤ 2 := by
    have := Submodule.finrank_le ((⊤ : Submodule ℝ ℂ) * ⊤)
    omega
  omega

end Swarm
