import Swarm.Cown_arXiv_2507_10289_Problems_1_4_Section_56ded7ac
open Swarm
universe u
#print axioms Swarm.solution
#print axioms Swarm.conc_eq
set_option pp.explicit true in
#print Swarm.Conc

/-- The informal question form: no common concept outside `Conc OAff`. -/
example (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (d : ℕ) [NeZero d]
    (hd : 2 ≤ d) : ¬ ∃ R, R ∈ Conc (Newt F d) ∩ Conc (Rel F d) ∧ R ∉ Conc (OAff F d) := by
  rw [(conc_eq (F := F) hd).1]; tauto

/-- Not vacuous: `Conc` is not everything. `Rest` is not a concept of ordered affine geometry. -/
example : (⟨2, Rest ℚ 2⟩ : Σ n : ℕ, Set (Fin n → (Fin 2 → ℚ))) ∉ Conc (OAff ℚ 2) := by
  intro h
  let g : (Fin 2 → ℚ) ≃ (Fin 2 → ℚ) :=
    ⟨fun x => ![x 1, x 0], fun x => ![x 1, x 0], fun x => by ext i; fin_cases i <;> rfl,
      fun x => by ext i; fin_cases i <;> rfl⟩
  have h' : (∅ : Set (Fin 2 → ℚ)).Definable (lang (OAff ℚ 2)) (Rest ℚ 2) := h
  rw [Set.empty_definable_iff] at h'
  obtain ⟨φ, hφ⟩ := h'
  have key := realize_auto (𝓡 := OAff ℚ 2) g (by
    rintro Q rfl v
    simp only [Bw, Set.mem_ofPred_eq]
    refine exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ => ?_
    simp [g, funext_iff, Fin.forall_fin_two, and_comm]) φ ![![0,0],![1,0]]
  have e : ∀ v, φ.Realize v ↔ v ∈ Rest ℚ 2 := fun v => by rw [hφ]; rfl
  rw [e, e] at key
  simp [Rest, g] at key
