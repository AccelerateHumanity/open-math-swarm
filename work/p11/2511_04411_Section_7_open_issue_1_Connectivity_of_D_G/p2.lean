
/-! ### Bad components -/

/-- A union of components of `D(G)` without good vertices. -/
structure Bad (C : Subgroup G → Prop) : Prop where
  step : ∀ X Y, C X → Edge X Y → C Y
  bad : ∀ X, C X → ∀ T, ¬ Good X T

theorem Bad.le_core {C : Subgroup G → Prop} (hC : Bad C) {X T : Subgroup G} (hX : C X)
    (hT : NN T) (h : X ≤ T) : X ≤ T.normalCore := by
  by_contra hc
  exact hC.bad X hX T ⟨hT, hc, not_fac_self hT.1.1 h⟩

theorem Bad.nc_le {C : Subgroup G → Prop} (hC : Bad C) {X T : Subgroup G} (hX : C X)
    (hT : IsCoatom T) (h : X ≤ T) : Subgroup.normalClosure (X : Set G) ≤ T := by
  by_cases hn : T.Normal
  · exact Subgroup.normalClosure_le_normal h
  · exact (Subgroup.normalClosure_le_normal (hC.le_core hX ⟨hT, hn⟩ h)).trans
      (Subgroup.normalCore_le T)

theorem Bad.join {C : Subgroup G → Prop} (hC : Bad C) {X Y : Subgroup G} (hX : C X)
    (h : Subgroup.normalClosure (X : Set G) ⊔ Y = ⊤) : X ⊔ Y = ⊤ := by
  rcases eq_top_or_exists_le_coatom (X ⊔ Y) with h1 | ⟨T, hT, h1⟩
  · exact h1
  · exact absurd (top_le_iff.1 (h ▸ sup_le (hC.nc_le hX hT (le_sup_left.trans h1))
      (le_sup_right.trans h1))) hT.1

theorem Bad.dedekind {C : Subgroup G → Prop} (hC : Bad C) {H K W T : Subgroup G} [W.Normal]
    (hH : C H) (hHK : Edge H K) (hWH : W ≤ H) (hWK : W ≤ K) (hT : NN T) (hW : W ⊔ T = ⊤) :
    K ⊓ T ≤ T.normalCore ∧ K ≤ W ⊔ T.normalCore := by
  have hf := fac_of_normal hW
  have key : ∀ k ∈ K, ∃ w ∈ W, ∃ t ∈ K ⊓ T, w * t = k := by
    intro k hk
    obtain ⟨w, hw, t, ht, e⟩ := hf k
    refine ⟨w, hw, t, ⟨?_, ht⟩, e⟩
    rw [← eq_inv_mul_iff_mul_eq] at e
    rw [e]; exact K.mul_mem (K.inv_mem (hWK hw)) hk
  have hE : Edge H (K ⊓ T) := by
    refine ⟨?_, fun f => hHK.2 (f.mono le_rfl inf_le_left)⟩
    rw [eq_top_iff, ← hHK.1]
    refine sup_le le_sup_left fun k hk => ?_
    obtain ⟨w, hw, t, ht, rfl⟩ := key k hk
    exact mul_mem (Subgroup.mem_sup_left (hWH hw)) (Subgroup.mem_sup_right ht)
  have h1 := hC.le_core (hC.step _ _ hH hE) hT inf_le_right
  refine ⟨h1, fun k hk => ?_⟩
  obtain ⟨w, hw, t, ht, rfl⟩ := key k hk
  exact mul_mem (Subgroup.mem_sup_left hw) (Subgroup.mem_sup_right (h1 ht))

theorem Bad.le_NN {C : Subgroup G → Prop} (hC : Bad C) {H K W T : Subgroup G} [W.Normal]
    (hH : C H) (hHK : Edge H K) (hWH : W ≤ H) (hWK : W ≤ K) (hT : NN T) : W ≤ T := by
  by_contra hc
  have hW : W ⊔ T = ⊤ := hT.1.2 _ (lt_of_le_of_ne le_sup_right fun e => hc (by
    exact le_sup_left.trans e.ge))
  obtain ⟨a1, a2⟩ := hC.dedekind hH hHK hWH hWK hT hW
  obtain ⟨-, b2⟩ := hC.dedekind (hC.step _ _ hH hHK) hHK.symm hWK hWH hT hW
  have h : W ⊔ T.normalCore = ⊤ := by
    rw [eq_top_iff, ← hHK.1]; exact sup_le b2 a2
  have hf := fac_of_normal h
  have : T ≤ T.normalCore := by
    intro t ht
    obtain ⟨w, hw, n, hn, e⟩ := hf t
    have hw' : w ∈ T := by
      rw [eq_mul_inv_iff_mul_eq.2 e]
      exact T.mul_mem ht (T.inv_mem (T.normalCore_le hn))
    rw [← e]
    exact mul_mem (a1 ⟨hWK hw, hw'⟩) hn
  exact hT.2 (le_antisymm this T.normalCore_le ▸ Subgroup.normalCore_normal T)

theorem fac_mem_sup {H W : Subgroup G} [W.Normal] {x : G} (hx : x ∈ H ⊔ W) :
    ∃ h ∈ H, ∃ w ∈ W, h * w = x := by
  have h2 : x ∈ ((H ⊔ W : Subgroup G) : Set G) := hx
  rw [Subgroup.mul_normal H W] at h2
  exact h2

theorem exists_NN (h : ¬ Group.IsNilpotent G) : ∃ T : Subgroup G, NN T := by
  by_contra hc
  apply h
  refine (Group.isNilpotent_of_finite_tfae (G := G)).out 0 2 |>.2 fun T hT => ?_
  by_contra hn
  exact hc ⟨T, hT, hn⟩

theorem comap_edge {W : Subgroup G} [W.Normal] {X Y : Subgroup (G ⧸ W)} (h : Edge X Y) :
    Edge (X.comap (QuotientGroup.mk' W)) (Y.comap (QuotientGroup.mk' W)) := by
  have hs := QuotientGroup.mk'_surjective W
  constructor
  · rw [Subgroup.comap_sup_eq _ _ _ hs, h.1, Subgroup.comap_top]
  · intro f
    apply h.2
    intro g
    obtain ⟨g, rfl⟩ := hs g
    obtain ⟨a, ha, b, hb, rfl⟩ := f g
    exact ⟨_, ha, _, hb, (map_mul _ _ _).symm⟩

theorem comap_good {W : Subgroup G} [W.Normal] {X T : Subgroup (G ⧸ W)} (h : Good X T) :
    Good (X.comap (QuotientGroup.mk' W)) (T.comap (QuotientGroup.mk' W)) := by
  have hs := QuotientGroup.mk'_surjective W
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · constructor
    · intro e
      apply h1.1
      rw [← Subgroup.comap_top (QuotientGroup.mk' W)] at e
      exact Subgroup.comap_injective hs e
    · intro K hK
      have hW : (QuotientGroup.mk' W).ker ≤ K :=
        (Subgroup.ker_le_comap _ _).trans hK.le
      have e : (K.map (QuotientGroup.mk' W)).comap (QuotientGroup.mk' W) = K :=
        Subgroup.comap_map_eq_self hW
      have : T < K.map (QuotientGroup.mk' W) := by
        rw [← e] at hK
        exact (Subgroup.comap_lt_comap_of_surjective hs).1 hK
      rw [← e, h1.2 _ this, Subgroup.comap_top]
  · intro hn
    apply h2
    have := hn.map (QuotientGroup.mk' W) hs
    rwa [Subgroup.map_comap_eq_self_of_surjective hs] at this
  · intro hc
    apply h3
    intro x hx b
    obtain ⟨x, rfl⟩ := hs x
    obtain ⟨b, rfl⟩ := hs b
    have := hc (show x ∈ X.comap (QuotientGroup.mk' W) from hx) b
    simpa using this
  · intro f
    apply h4
    intro g
    obtain ⟨g, rfl⟩ := hs g
    obtain ⟨a, ha, b, hb, rfl⟩ := f g
    exact ⟨_, ha, _, hb, (map_mul _ _ _).symm⟩

/-- `HKW = G` for all edges in `C` and all non-trivial normal subgroups `W`. -/
def Full (C : Subgroup G → Prop) : Prop :=
  ∀ H K : Subgroup G, C H → Edge H K → ∀ W : Subgroup G, W.Normal → W ≠ ⊥ →
    ∀ g, ∃ h ∈ H, ∃ k ∈ K, ∃ w ∈ W, h * k * w = g

/-- Step 3a. -/
theorem Bad.reduce {C : Subgroup G → Prop} (hC : Bad C) (hG : ¬ Group.IsNilpotent G)
    (h : ¬ Full C) : ∃ W : Subgroup G, ∃ _ : W.Normal, W ≠ ⊥ ∧ ¬ Group.IsNilpotent (G ⧸ W) ∧
      ∃ C' : Subgroup (G ⧸ W) → Prop, Bad C' ∧ ∃ H K, C' H ∧ Edge H K := by
  unfold Full at h
  push Not at h
  obtain ⟨H, K, hH, hE, W, hWn, hW, g, hg⟩ := h
  have hs := QuotientGroup.mk'_surjective W
  have hf : ¬ Fac (H ⊔ W) (K ⊔ W) := by
    intro f
    obtain ⟨a, ha, b, hb, e⟩ := f g
    obtain ⟨h, hh, w, hw, rfl⟩ := (fac_mem_sup ha)
    obtain ⟨k, hk, w', hw', rfl⟩ := (fac_mem_sup hb)
    refine hg h hh k hk (k⁻¹ * w * k⁻¹⁻¹ * w') (W.mul_mem (hWn.conj_mem _ hw _) hw') ?_
    rw [← e]; group
  have e1 : Edge H (K ⊔ W) := by
    refine ⟨?_, fun f => hf (f.mono le_sup_left le_rfl)⟩
    rw [eq_top_iff, ← hE.1]; exact sup_le_sup_left le_sup_left _
  have e2 : Edge (H ⊔ W) (K ⊔ W) := by
    refine ⟨?_, hf⟩
    rw [eq_top_iff, ← hE.1]; exact sup_le_sup le_sup_left le_sup_left
  have c2 : C (H ⊔ W) := hC.step _ _ (hC.step _ _ hH e1) e2.symm
  have hk : (QuotientGroup.mk' W).ker = W := QuotientGroup.ker_mk' W
  refine ⟨W, hWn, hW, ?_, fun X => C (X.comap (QuotientGroup.mk' W)), ⟨?_, ?_⟩,
    (H ⊔ W).map (QuotientGroup.mk' W), (K ⊔ W).map (QuotientGroup.mk' W), ?_, ?_, ?_⟩
  · intro hn
    obtain ⟨T, hT⟩ := exists_NN hG
    have hWT := hC.le_NN c2 e2 le_sup_right le_sup_right hT
    have hne : T.map (QuotientGroup.mk' W) ≠ ⊤ := by
      intro e
      apply hT.1.1
      rw [← Subgroup.comap_map_eq_self (f := QuotientGroup.mk' W) (H := T) (by rwa [hk]), e,
        Subgroup.comap_top]
    obtain ⟨M, hM, hTM⟩ := (eq_top_or_exists_le_coatom _).resolve_left hne
    have hMn : M.Normal := (Group.isNilpotent_of_finite_tfae (G := G ⧸ W)).out 0 2 |>.1 hn M hM
    have h1 : T ≤ M.comap (QuotientGroup.mk' W) := Subgroup.map_le_iff_le_comap.1 hTM
    rcases eq_or_lt_of_le h1 with h2 | h2
    · exact hT.2 (h2 ▸ hMn.comap _)
    · apply hM.1
      have := hT.1.2 _ h2
      rw [← Subgroup.comap_top (QuotientGroup.mk' W)] at this
      exact Subgroup.comap_injective hs this
  · intro X Y hX hXY
    exact hC.step _ _ hX (comap_edge hXY)
  · intro X hX T hT
    exact hC.bad _ hX _ (comap_good hT)
  · show C _
    rwa [Subgroup.comap_map_eq_self (by rw [hk]; exact le_sup_right)]
  · rw [← Subgroup.map_sup, e2.1, Subgroup.map_top_of_surjective _ hs]
  · intro f
    apply hf
    intro g
    obtain ⟨a, ⟨a, ha, rfl⟩, b, ⟨b, hb, rfl⟩, e⟩ := f (QuotientGroup.mk' W g)
    refine ⟨a, ha, a⁻¹ * g, ?_, by group⟩
    have : b⁻¹ * (a⁻¹ * g) ∈ W := by
      rw [← hk, MonoidHom.mem_ker, map_mul, map_mul, ← e]; simp
    have h3 := mul_mem hb (Subgroup.mem_sup_right (S := K) this)
    simpa using h3
