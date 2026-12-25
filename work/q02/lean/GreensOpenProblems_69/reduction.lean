import FormalConjectures.GreensOpenProblems.«69»

namespace Swarm
open Green69 Finset

lemma tripleLines_le (A : Finset (ℝ × ℝ)) : (tripleLines A).ncard ≤ numPairsWithThird A := by
  classical
  unfold numPairsWithThird
  rw [← Set.ncard_coe_finset]
  refine (Set.ncard_le_ncard ?_ ?_).trans
    (Set.ncard_image_le (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) => line[ℝ, p.1, p.2])
      (Finset.finite_toSet _))
  · rintro L ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hzL, rfl⟩
    refine ⟨(x, y), ?_, rfl⟩
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq]
    exact ⟨⟨hx, hy⟩, hxy, z, hz, hzx, hzy, hzL⟩
  · exact (Finset.finite_toSet _).image _

/-- Collinear points in the plane lie on a line, a (degenerate) cubic. -/
lemma onCubic_of_collinear {S : Finset (ℝ × ℝ)} (h : Collinear ℝ (S : Set (ℝ × ℝ))) :
    OnCubic S := by
  classical
  obtain ⟨p, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).1 h
  obtain ⟨a, b, hab, hz⟩ : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a * v.1 + b * v.2 = 0 := by
    by_cases h0 : v.1 = 0
    · by_cases h1 : v.2 = 0
      · exact ⟨1, 0, by simp, by simp [h0]⟩
      · exact ⟨1, 0, by simp, by simp [h0]⟩
    · exact ⟨-v.2, v.1, Or.inr h0, by ring⟩
  let F : MvPolynomial (Fin 2) ℝ := MvPolynomial.C a * MvPolynomial.X 0 +
    MvPolynomial.C b * MvPolynomial.X 1 + MvPolynomial.C (-(a * p.1 + b * p.2))
  have ev : ∀ q : ℝ × ℝ, MvPolynomial.eval ![q.1, q.2] F
      = a * q.1 + b * q.2 - (a * p.1 + b * p.2) := by
    intro q; simp [F]; ring
  refine ⟨F, ?_, ?_, ?_⟩
  · intro hF
    have e1 := ev (p.1 + 1, p.2)
    have e2 := ev (p.1, p.2 + 1)
    rw [hF] at e1 e2
    simp only [map_zero] at e1 e2
    rcases hab with h | h
    · exact h (by linarith)
    · exact h (by linarith)
  · have hd : ∀ (c : ℝ) (i : Fin 2),
        (MvPolynomial.C c * MvPolynomial.X i : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 3 := by
      intro c i
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; omega))
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hd _ _) (hd _ _))
  · intro q hq
    obtain ⟨r, hr⟩ := hv q hq
    rw [ev, hr]
    simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination r * hz

/-- Green's Problem 69 implies the Elekes–Szabó conjecture. -/
theorem reduction (H : type_of% @Green69.green_69) :
    type_of% @Green69.green_69.variants.elekes_szabo := by
  intro c hc
  obtain ⟨d, hd, hA⟩ := H 9 c hc
  refine ⟨⌈10 / d⌉₊, fun A hn hc' => ?_⟩
  by_cases hk : AtMostOnLine 9 A
  · obtain ⟨S, hS, hcard, hcub⟩ := hA A hk
      (hc'.trans (by exact_mod_cast tripleLines_le A))
    have h1 : (10 : ℝ) / d < #A := (Nat.le_ceil _).trans_lt (by exact_mod_cast hn)
    have h2 : (10 : ℝ) < d * #A := by rw [div_lt_iff₀ hd] at h1; linarith
    have h3 : 10 ≤ #S := by exact_mod_cast (h2.le.trans hcard)
    obtain ⟨T, hT, hT'⟩ := Finset.exists_subset_card_eq h3
    exact ⟨T, hT.trans hS, hT', hcub.mono hT⟩
  · unfold AtMostOnLine at hk
    push Not at hk
    obtain ⟨S, hS, hcol, hcard⟩ := hk
    obtain ⟨T, hT, hT'⟩ := Finset.exists_subset_card_eq (show 10 ≤ #S by omega)
    exact ⟨T, hT.trans hS, hT',
      onCubic_of_collinear (hcol.subset (by exact_mod_cast hT))⟩

#print axioms reduction

end Swarm
