
lemma enorm_PG_le (ψ : X → ℂ) (G : X → X →L[ℝ] ℂ) (x : X) : ‖PG ψ G x‖ₑ ≤ ‖G x‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [PG, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (unit_le _)

theorem core_fin [Nontrivial X] {p a : ℝ} (hp : 1 ≤ p) (ha0 : 0 < a) (ha : a < 1)
    {ψ' : X → ℂ} {G' : X → X →L[ℝ] ℂ} (hψ' : Measurable ψ') (hG' : Measurable G')
    (hR' : Rem μ ψ' G') (hGp : ∫⁻ x, ‖G' x‖ₑ ^ p ∂μ ≠ ∞)
    (hE : tot μ p (Module.finrank ℝ X + a) G' ≠ ∞) :
    tot μ p (Module.finrank ℝ X + a) (PG ψ' G') ≠ ∞ := by
  obtain ⟨κ, hκ⟩ := fine_scales μ hp ha0 ha (ψ := fun _ => ψ') (G := fun _ => G') (G' := G')
    (fun _ => hψ') (fun _ => hG') hG' (fun _ => hR') hGp
    (ne_top_of_le_ne_top hE (energy_le_tot μ _ _ _ _))
    (by simpa only [lp_self μ hp] using tendsto_const_nhds)
    (by simpa only [tot_self μ hp] using tendsto_const_nhds) one_pos
  obtain ⟨_, hκ⟩ := hκ.exists
  refine ne_top_of_le_ne_top ?_ (tot_le μ (r := rr κ) hp (measurable_PG hψ' hG'))
  refine ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top (by simp) hκ, ?_⟩
  refine ENNReal.mul_ne_top (far_const μ (by linarith) (rr_pos κ)) ?_
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (two_rpow_ne_top p) (by simp)) ?_
  refine ne_top_of_le_ne_top hGp (lintegral_mono fun x => ?_)
  exact ENNReal.rpow_le_rpow (enorm_PG_le ψ' G' x) (by linarith)
