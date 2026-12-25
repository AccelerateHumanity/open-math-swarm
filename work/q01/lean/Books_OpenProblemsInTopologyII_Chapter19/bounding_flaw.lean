import FormalConjectures.Books.OpenProblemsInTopologyII.Chapter19

/-! No family satisfies the file's definition of a totally MAD family. -/

namespace Swarm

open Set Filter
open scoped Cardinal
open OpenProblemsInTopologyII.Chapter19

/-- No family is totally MAD in the sense of the file: take a countably infinite
subfamily `ℬ` and `𝒟 = ℬ`. -/
theorem not_isTotallyMAD (𝒜 : Set (Set ℕ)) : ¬ IsTotallyMAD 𝒜 := by
  rintro ⟨⟨⟨hinf, hA, -⟩, -⟩, h⟩
  obtain ⟨ℬ, hsub, hℬ, hcard⟩ : ∃ ℬ ⊆ 𝒜, ℬ.Infinite ∧ ℬ.Countable := by
    have := hinf.to_subtype
    let e := Infinite.natEmbedding 𝒜
    refine ⟨range fun n => (e n : Set ℕ), ?_, ?_, countable_range _⟩
    · rintro _ ⟨n, rfl⟩; exact (e n).2
    · exact infinite_range_of_injective (Subtype.val_injective.comp e.injective)
  refine h ℬ hsub hℬ ℬ hsub
    (lt_of_le_of_lt (Cardinal.le_aleph0_iff_set_countable.2 hcard) Cardinal.aleph0_lt_continuum)
    ⟨hℬ, hℬ, ?_⟩
  intro ℬ' hs hi f
  obtain ⟨B, hB⟩ := hi.nonempty
  refine ⟨B, hs hB, ?_⟩
  have : (B \ Iio (f ⟨B, hB⟩)).Infinite :=
    (hA B (hsub (hs hB))).sdiff (finite_Iio _)
  refine this.mono (fun x hx => ⟨((mem_sdiff _).1 hx).1, mem_iUnion.2 ⟨⟨B, hB⟩, hx⟩⟩)

/-- Hence the statement of `problem_410_bounding` just says that `𝔟 ≠ ℵ₁`. -/
theorem bounding_iff :
    type_of% @problem_410_bounding ↔
    ¬ IsLeast {κ | ∃ F : Set (ℕ → ℕ), #F = κ ∧ ∀ g : ℕ → ℕ, ∃ f ∈ F, ¬ f ≤ᶠ[atTop] g} ℵ₁ :=
  ⟨fun h hb => (h hb).elim fun 𝒜 h𝒜 => not_isTotallyMAD 𝒜 h𝒜, fun h hb => (h hb).elim⟩

/-- `problem_410` itself is false. -/
theorem problem_410_false : ¬ type_of% @problem_410 :=
  fun ⟨𝒜, h⟩ => not_isTotallyMAD 𝒜 h

/-- Under the continuum hypothesis `𝔟 = ℵ₁`. -/
theorem bounding_of_CH (hCH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    IsLeast {κ | ∃ F : Set (ℕ → ℕ), #F = κ ∧ ∀ g : ℕ → ℕ, ∃ f ∈ F, ¬ f ≤ᶠ[atTop] g} ℵ₁ := by
  constructor
  · refine ⟨univ, ?_, fun g => ⟨fun n => g n + 1, mem_univ _, fun h => ?_⟩⟩
    · rw [Cardinal.mk_univ, ← hCH]; simp
    · obtain ⟨n, hn⟩ := h.exists
      simp at hn
  · rintro κ ⟨F, rfl, hF⟩
    by_contra hlt
    have hc : F.Countable := by
      rw [← Cardinal.le_aleph0_iff_set_countable, ← Order.lt_succ_iff, Cardinal.succ_aleph0]
      exact not_le.1 hlt
    have hne : F.Nonempty := (hF 0).imp fun f h => h.1
    obtain ⟨e, rfl⟩ := hc.exists_eq_range hne
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hF fun n => ∑ i ∈ Finset.range (n + 1), e i n
    refine hk ((eventually_ge_atTop k).mono fun n hn => ?_)
    exact Finset.single_le_sum (f := fun i => e i n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hn))

/-- The continuum hypothesis refutes `problem_410_bounding`, so ZFC cannot prove it. -/
theorem not_bounding_of_CH (hCH : (𝔠 : Cardinal.{0}) = ℵ₁) : ¬ type_of% @problem_410_bounding :=
  fun h => bounding_iff.1 h (bounding_of_CH hCH)

end Swarm

#print axioms Swarm.bounding_iff
#print axioms Swarm.not_bounding_of_CH
