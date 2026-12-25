
/-! ### General facts about `Small` groups -/

theorem small_of_cliqueNum {G : Type} [Group G] [Finite G] (h : (diffGraph G).cliqueNum ≤ 15) :
    Small G := by
  intro ι _ f hf
  classical
  by_contra hc
  push Not at hc
  have hne : ∀ i : ι, ∃ j : ι, i ≠ j := by
    intro i
    have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨j, hj.symm⟩
  have htop : ∀ i, f i ≠ ⊤ := by
    intro i hi
    obtain ⟨j, hj⟩ := hne i
    refine (hf i j hj).2 (Set.eq_univ_of_forall fun x => ?_)
    exact Set.mem_mul.mpr ⟨x, by simp [hi], 1, (f j).one_mem, by simp⟩
  have hbot : ∀ i, f i ≠ ⊥ := by
    intro i hi
    obtain ⟨j, hj⟩ := hne i
    have := (hf i j hj).1
    rw [hi, bot_sup_eq] at this
    exact htop j this
  have hinj : ∀ i j, i ≠ j → f i ≠ f j := by
    intro i j hij he
    have := (hf i j hij).1
    rw [he, sup_idem] at this
    exact htop j this
  let e : ι ↪ {H : Subgroup G // H ≠ ⊥ ∧ H ≠ ⊤} :=
    ⟨fun i => ⟨f i, hbot i, htop i⟩, fun i j hij => by
      by_contra hne
      exact hinj i j hne (congrArg Subtype.val hij)⟩
  have hcl : (diffGraph G).IsClique ((Finset.univ.map e : Finset _) : Set _) := by
    intro a ha b hb hab
    simp only [Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    exact ⟨hab, hf i j (fun h => hab (by rw [h]))⟩
  have := hcl.card_le_cliqueNum
  rw [Finset.card_map, Finset.card_univ] at this
  omega

theorem Small.of_surj {G H : Type} [Group G] [Group H] (hS : Small G) (φ : G →* H)
    (hφ : Function.Surjective φ) : Small H := by
  intro ι _ f hf
  refine hS ι (fun i => (f i).comap φ) (fun i j hij => ?_)
  obtain ⟨h1, h2⟩ := hf i j hij
  constructor
  · rw [Subgroup.comap_sup_eq φ _ _ hφ, h1, Subgroup.comap_top]
  · intro hu
    apply h2
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨x, rfl⟩ := hφ y
    have hx : x ∈ (((f i).comap φ : Subgroup G) : Set G) * (((f j).comap φ : Subgroup G) : Set G) := by
      rw [hu]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hx
    exact Set.mem_mul.mpr ⟨φ a, ha, φ b, hb, (map_mul φ a b).symm⟩

/-- The conjugate `a M a⁻¹`. -/
def cj {G : Type} [Group G] (a : G) (M : Subgroup G) : Subgroup G :=
  M.map (MulAut.conj a).toMonoidHom

theorem mem_cj {G : Type} [Group G] (a : G) (M : Subgroup G) (x : G) :
    x ∈ cj a M ↔ ∃ m ∈ M, a * m * a⁻¹ = x := by
  simp [cj, Subgroup.mem_map]

theorem cj_coatom {G : Type} [Group G] (a : G) {M : Subgroup G} (hM : IsCoatom M) :
    IsCoatom (cj a M) := by
  have := (OrderIso.isCoatom_iff (MulEquiv.mapSubgroup (MulAut.conj a)) M).mpr hM
  exact this

theorem cj_prod {G : Type} [Group G] (a b : G) {M K : Subgroup G}
    (h : (cj a M : Set G) * (cj b K : Set G) = Set.univ) :
    (∀ g, ∃ m ∈ M, ∃ k ∈ K, g = m * (a⁻¹ * b) * k) := by
  intro g
  have hx : a * g * b⁻¹ ∈ (cj a M : Set G) * (cj b K : Set G) := by rw [h]; trivial
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_mul.mp hx
  obtain ⟨m, hm, rfl⟩ := (mem_cj _ _ _).mp hx
  obtain ⟨k, hk, rfl⟩ := (mem_cj _ _ _).mp hy
  refine ⟨m, hm, k, hk, ?_⟩
  have : g = a⁻¹ * (a * g * b⁻¹) * b := by group
  rw [this, ← hxy]; group

theorem normalizer_coatom {G : Type} [Group G] {M : Subgroup G} (hM : IsCoatom M)
    (hn : ¬ M.Normal) : Subgroup.normalizer (M : Set G) = M := by
  rcases hM.le_iff.mp (Subgroup.le_normalizer (H := M)) with h | h
  · exact absurd (Subgroup.normalizer_eq_top_iff.mp h) hn
  · exact h

theorem cj_adj {G : Type} [Group G] {M : Subgroup G} (hM : IsCoatom M)
    (hn : ¬ M.Normal) (a b : G) (hab : a⁻¹ * b ∉ M) :
    cj a M ⊔ cj b M = ⊤ ∧ (cj a M : Set G) * (cj b M : Set G) ≠ Set.univ := by
  constructor
  · have hne : cj a M ≠ cj b M := by
      intro he
      apply hab
      rw [← normalizer_coatom hM hn, Subgroup.mem_normalizer_iff]
      intro h
      constructor
      · intro hh
        have : b * h * b⁻¹ ∈ cj a M := by rw [he]; exact (mem_cj _ _ _).mpr ⟨h, hh, rfl⟩
        obtain ⟨m, hm, hm'⟩ := (mem_cj _ _ _).mp this
        have : a⁻¹ * b * h * (a⁻¹ * b)⁻¹ = m := by
          calc a⁻¹ * b * h * (a⁻¹ * b)⁻¹ = a⁻¹ * (b * h * b⁻¹) * a := by group
            _ = m := by rw [← hm']; group
        rwa [this]
      · intro hh
        have : a * (a⁻¹ * b * h * (a⁻¹ * b)⁻¹) * a⁻¹ ∈ cj b M := by
          rw [← he]; exact (mem_cj _ _ _).mpr ⟨_, hh, rfl⟩
        obtain ⟨m, hm, hm'⟩ := (mem_cj _ _ _).mp this
        have : h = m := by
          calc h = b⁻¹ * (a * (a⁻¹ * b * h * (a⁻¹ * b)⁻¹) * a⁻¹) * b := by group
            _ = m := by rw [← hm']; group
        rwa [this]
    exact (cj_coatom a hM).sup_eq_top_of_ne (cj_coatom b hM) hne
  · intro h
    obtain ⟨m, hm, k, hk, h1⟩ := cj_prod a b h 1
    apply hab
    have : a⁻¹ * b = m⁻¹ * k⁻¹ := by
      calc a⁻¹ * b = m⁻¹ * (m * (a⁻¹ * b) * k) * k⁻¹ := by group
        _ = m⁻¹ * k⁻¹ := by rw [← h1]; group
    rw [this]
    exact M.mul_mem (M.inv_mem hm) (M.inv_mem hk)

theorem out_ne {G : Type} [Group G] {M : Subgroup G} {x y : G ⧸ M} (h : x ≠ y) :
    x.out⁻¹ * y.out ∉ M := by
  intro hm
  apply h
  rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y]
  exact QuotientGroup.eq.mpr hm

theorem index_le {G : Type} [Group G] [Finite G] (hS : Small G) {M : Subgroup G}
    (hM : IsCoatom M) (hn : ¬ M.Normal) : M.index ≤ 15 := by
  have := Fintype.ofFinite (G ⧸ M)
  rw [Subgroup.index, Nat.card_eq_fintype_card]
  exact hS (G ⧸ M) (fun x => cj x.out M) (fun i j hij => cj_adj hM hn _ _ (out_ne hij))

theorem prod_of_index {G : Type} [Group G] [Finite G] (hS : Small G) {M K : Subgroup G}
    (hM : IsCoatom M) (hn : ¬ M.Normal) (hK : IsCoatom K) (hn' : ¬ K.Normal)
    (hne : M.index ≠ K.index) (hlt : 15 < M.index + K.index) :
    ∀ g : G, ∃ m ∈ M, ∃ k ∈ K, g = m * k := by
  by_contra hc
  have h1 : ∀ a b, (cj a M : Set G) * (cj b K : Set G) ≠ Set.univ := by
    intro a b h
    apply hc
    have h2 := cj_prod a b h
    obtain ⟨m, hm, k, hk, h3⟩ := h2 1
    intro g
    obtain ⟨m', hm', k', hk', h4⟩ := h2 g
    refine ⟨m' * m⁻¹, M.mul_mem hm' (M.inv_mem hm), k⁻¹ * k', K.mul_mem (K.inv_mem hk) hk', ?_⟩
    have : a⁻¹ * b = m⁻¹ * k⁻¹ := by
      calc a⁻¹ * b = m⁻¹ * (m * (a⁻¹ * b) * k) * k⁻¹ := by group
        _ = m⁻¹ * k⁻¹ := by rw [← h3]; group
    rw [h4, this]; group
  have h1' : ∀ a b, (cj b K : Set G) * (cj a M : Set G) ≠ Set.univ := by
    intro a b h
    apply h1 a b
    have := congrArg (·⁻¹) h
    simpa [mul_inv_rev] using this
  have h2 : ∀ a b, cj a M ⊔ cj b K = ⊤ := by
    intro a b
    refine (cj_coatom a hM).sup_eq_top_of_ne (cj_coatom b hK) (fun he => hne ?_)
    have e1 : (cj a M).index = M.index :=
      Subgroup.index_map_equiv M (MulAut.conj a)
    have e2 : (cj b K).index = K.index :=
      Subgroup.index_map_equiv K (MulAut.conj b)
    rw [← e1, ← e2, he]
  have := Fintype.ofFinite (G ⧸ M)
  have := Fintype.ofFinite (G ⧸ K)
  have h3 := hS ((G ⧸ M) ⊕ (G ⧸ K)) (Sum.elim (fun x => cj x.out M) (fun x => cj x.out K)) (by
    rintro (i | i) (j | j) hij
    · exact cj_adj hM hn _ _ (out_ne (fun h => hij (by rw [h])))
    · exact ⟨h2 _ _, h1 _ _⟩
    · refine ⟨?_, h1' _ _⟩
      rw [sup_comm]; exact h2 _ _
    · exact cj_adj hK hn' _ _ (out_ne (fun h => hij (by rw [h]))))
  rw [Fintype.card_sum, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at h3
  change M.index + K.index ≤ 15 at h3
  omega

/-- If `G = M K` then `|K| = |M ∩ K| [G : M]`. -/
theorem trans_index {G : Type} [Group G] [Finite G] (M K : Subgroup G)
    (h : ∀ g : G, ∃ m ∈ M, ∃ k ∈ K, g = m * k) :
    Nat.card (M.subgroupOf K) * M.index = Nat.card K := by
  have h1 : (M.subgroupOf K).index = M.index := by
    have hst : MulAction.stabilizer K ((1 : G) : G ⧸ M) = M.subgroupOf K := by
      ext k
      rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf]
      change (((k : G) * 1 : G) : G ⧸ M) = ((1 : G) : G ⧸ M) ↔ _
      rw [mul_one, QuotientGroup.eq, mul_one, inv_mem_iff]
    rw [← hst, MulAction.index_stabilizer]
    have : MulAction.orbit K ((1 : G) : G ⧸ M) = Set.univ := by
      refine Set.eq_univ_of_forall fun x => ?_
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨m, hm, k, hk, h2⟩ := h g⁻¹
      refine ⟨⟨k⁻¹, K.inv_mem hk⟩, ?_⟩
      change ((k⁻¹ * 1 : G) : G ⧸ M) = _
      rw [QuotientGroup.eq]
      have : g = k⁻¹ * m⁻¹ := by rw [← inv_inv g, h2]; group
      rw [this]
      simpa using hm
    rw [this, Set.ncard_univ]; rfl
  rw [← h1, Subgroup.card_mul_index]

/-! ### The smallest nontrivial normal subgroup of a minimal counterexample -/

/-- The situation in a minimal counterexample: `N` is a perfect nontrivial normal subgroup which is
contained in every nontrivial normal subgroup. -/
structure Res {G : Type} [Group G] (N : Subgroup G) : Prop where
  normal : N.Normal
  perfect : ⁅N, N⁆ = N
  ne_bot : N ≠ ⊥
  least : ∀ K : Subgroup G, K.Normal → K ≠ ⊥ → N ≤ K

theorem Res.not_solvable {G : Type} [Group G] {N : Subgroup G} (hN : Res N) :
    ¬ Group.IsSolvable N := by
  intro h
  have h1 : ⁅(⊤ : Subgroup N), ⊤⁆ = ⊤ := by
    apply Subgroup.map_injective N.subtype_injective
    rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype, hN.perfect]
  have h2 : ∀ n, derivedSeries N n = (⊤ : Subgroup N) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [derivedSeries_succ, ih, h1]
  obtain ⟨n, hn⟩ := (Group.isSolvable_def N).mp h
  rw [h2] at hn
  apply hN.ne_bot
  have : (⊤ : Subgroup N).map N.subtype = (⊥ : Subgroup N).map N.subtype := by rw [hn]
  rwa [← MonoidHom.range_eq_map, Subgroup.range_subtype, Subgroup.map_bot] at this

theorem Res.no_normal_sylow {G : Type} [Group G] [Finite G] {N : Subgroup G} (hN : Res N)
    {p : ℕ} [Fact p.Prime] (hp : p ∣ Nat.card N) (P : Sylow p N) : ¬ (P : Subgroup N).Normal := by
  intro h
  have := hN.normal
  have hc : (P : Subgroup N).Characteristic := P.characteristic_of_normal h
  have h1 : ((P : Subgroup N).map N.subtype).Normal := inferInstance
  have hPb : (P : Subgroup N) ≠ ⊥ := P.ne_bot_of_dvd_card hp
  have h2 := hN.least _ h1 (by
    rwa [Ne, Subgroup.map_eq_bot_iff_of_injective _ N.subtype_injective])
  have h3 : (P : Subgroup N) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy, hxy⟩ := Subgroup.mem_map.mp (h2 x.2)
    have : y = x := Subtype.ext hxy
    rwa [← this]
  have h4 : IsPGroup p N := by
    have := P.isPGroup
    rw [h3] at this
    exact this.of_equiv Subgroup.topEquiv
  have h5 : Group.IsNilpotent N := h4.isNilpotent
  exact hN.not_solvable inferInstance

/-- What is known about the maximal subgroup attached to a prime divisor `p` of `|N|`. -/
structure Good {G : Type} [Group G] (N : Subgroup G) (p : ℕ) (M : Subgroup G) : Prop where
  coatom : IsCoatom M
  not_normal : ¬ M.Normal
  core : M.normalCore = ⊥
  prod : ∀ g : G, ∃ m ∈ M, ∃ k ∈ N, g = m * k
  mod : M.index ≡ 1 [MOD p]

theorem Res.exists_good {G : Type} [Group G] [Finite G] {N : Subgroup G} (hN : Res N)
    {p : ℕ} [Fact p.Prime] (hp : p ∣ Nat.card N) : ∃ M : Subgroup G, Good N p M := by
  have := hN.normal
  obtain ⟨P⟩ : Nonempty (Sylow p N) := inferInstance
  let Q : Subgroup G := (P : Subgroup N).map N.subtype
  have hQN : Q ≤ N := Subgroup.map_subtype_le _
  have hfr : Subgroup.normalizer (Q : Set G) ⊔ N = ⊤ := Sylow.normalizer_sup_eq_top P
  have hne : Subgroup.normalizer (Q : Set G) ≠ ⊤ := by
    intro h
    have h1 : Q.Normal := Subgroup.normalizer_eq_top_iff.mp h
    apply hN.no_normal_sylow hp P
    have : (P : Subgroup N) = Q.comap N.subtype :=
      (Subgroup.comap_map_eq_self_of_injective N.subtype_injective _).symm
    rw [this]; infer_instance
  obtain ⟨M, hM, hle⟩ := (eq_top_or_exists_le_coatom (Subgroup.normalizer (Q : Set G))).resolve_left hne
  have hMN : M ⊔ N = ⊤ := top_le_iff.mp (hfr ▸ sup_le_sup_right hle N)
  have hNM : ¬ N ≤ M := fun h => hM.1 (by rwa [sup_of_le_left h] at hMN)
  have hcore : M.normalCore = ⊥ := by
    by_contra hc
    exact hNM ((hN.least _ inferInstance hc).trans M.normalCore_le)
  have hnn : ¬ M.Normal := by
    intro h
    rw [M.normalCore_eq_self] at hcore
    apply hne
    have : Q ≤ M := Subgroup.le_normalizer.trans hle
    rw [hcore, le_bot_iff] at this
    exact absurd ((Subgroup.map_eq_bot_iff_of_injective _ N.subtype_injective).mp this)
      (P.ne_bot_of_dvd_card hp)
  refine ⟨M, hM, hnn, hcore, ?_, ?_⟩
  · intro g
    have hg : g ∈ M ⊔ N := by rw [hMN]; trivial
    obtain ⟨m, hm, k, hk, h⟩ := Subgroup.mem_sup_of_normal_right.mp hg
    exact ⟨m, hm, k, hk, h.symm⟩
  · have hQp : IsPGroup p Q := P.isPGroup.map _
    have h1 := hQp.card_modEq_card_fixedPoints (G ⧸ M)
    have h2 : MulAction.fixedPoints Q (G ⧸ M) = {((1 : G) : G ⧸ M)} := by
      ext x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      rw [MulAction.mem_fixedPoints, Set.mem_singleton_iff]
      have hfix : ∀ q : Q, (q • (g : G ⧸ M) = g) ↔ g⁻¹ * q * g ∈ M := by
        intro q
        change (((q : G) * g : G) : G ⧸ M) = _ ↔ _
        rw [eq_comm, QuotientGroup.eq, mul_assoc]
      constructor
      · intro hx
        -- both `Q` and `g⁻¹ Q g` are Sylow subgroups of `M ⊓ N`
        let L : Subgroup G := M ⊓ N
        have hQL : Q ≤ L := le_inf (Subgroup.le_normalizer.trans hle) hQN
        let R : Subgroup G := cj g⁻¹ Q
        have hRL : R ≤ L := by
          intro y hy
          obtain ⟨q, hq, rfl⟩ := (mem_cj _ _ _).mp hy
          refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
          · have := (hfix ⟨q, hq⟩).mp (hx ⟨q, hq⟩)
            simpa using this
          · exact hN.normal.conj_mem _ (hQN hq) _
        have cQ : Nat.card Q = p ^ (Nat.card N).factorization p := by
          rw [← P.card_eq_multiplicity]
          exact (Nat.card_congr ((P : Subgroup N).equivMapOfInjective _ N.subtype_injective).toEquiv).symm
        have cR : Nat.card R = Nat.card Q :=
          (Nat.card_congr (Q.equivMapOfInjective _ (MulAut.conj g⁻¹).injective).toEquiv).symm
        have cL : Nat.card Q = p ^ (Nat.card L).factorization p := by
          have hpp : p.Prime := Fact.out
          have d1 : Nat.card Q ∣ Nat.card L := Subgroup.card_dvd_of_le hQL
          have d2 : Nat.card L ∣ Nat.card N := Subgroup.card_dvd_of_le inf_le_right
          rw [cQ] at d1 ⊢
          congr 1
          apply le_antisymm
          · exact (hpp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp d1
          · exact (Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').mpr d2 p
        have sQ : Nat.card (Q.subgroupOf L) = p ^ (Nat.card L).factorization p := by
          rw [← cL]; exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQL).toEquiv
        have sR : Nat.card (R.subgroupOf L) = p ^ (Nat.card L).factorization p := by
          rw [← cL, ← cR]; exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hRL).toEquiv
        obtain ⟨m, hm⟩ := MulAction.exists_smul_eq L (Sylow.ofCard _ sR) (Sylow.ofCard _ sQ)
        have hm' : ∀ y : L, (y : G) ∈ R → (m : G) * y * (m : G)⁻¹ ∈ Q := by
          intro y hy
          have h3 : MulAut.conj m • y ∈ MulAut.conj m • (Sylow.ofCard _ sR : Sylow p L) :=
            Subgroup.smul_mem_pointwise_smul y (MulAut.conj m) (R.subgroupOf L)
              (Subgroup.mem_subgroupOf.mpr hy)
          have h4 : MulAut.conj m • y ∈ (Sylow.ofCard _ sQ : Sylow p L) := by
            rw [← hm]; exact h3
          exact h4
        have h5 : (m : G) * g⁻¹ ∈ Subgroup.normalizer (Q : Set G) := by
          rw [Subgroup.mem_normalizer_iff_of_finite] 
          intro q hq
          have h6 : g⁻¹ * q * g⁻¹⁻¹ ∈ R := (mem_cj _ _ _).mpr ⟨q, hq, rfl⟩
          have h7 := hm' ⟨_, hRL h6⟩ h6
          have : (m : G) * g⁻¹ * q * ((m : G) * g⁻¹)⁻¹ =
            (m : G) * (g⁻¹ * q * g⁻¹⁻¹) * (m : G)⁻¹ := by group
          rw [this]; exact h7
        have h8 : g⁻¹ ∈ M := by
          have := M.mul_mem (M.inv_mem (Subgroup.mem_inf.mp m.2).1) (hle h5)
          simpa using this
        rw [QuotientGroup.eq]
        simpa using h8
      · intro hx q
        rw [hfix]
        rw [QuotientGroup.eq, mul_one] at hx
        have hqM : (q : G) ∈ M := hle (Subgroup.le_normalizer q.2)
        exact M.mul_mem (M.mul_mem hx hqM) (by simpa using M.inv_mem hx)
    rw [h2] at h1
    simpa [Subgroup.index] using h1

theorem Good.exists_hom {G : Type} [Group G] [Finite G] {N : Subgroup G} {p : ℕ} {M : Subgroup G}
    (h : Good N p M) {n : ℕ} (hn : M.index = n) :
    ∃ φ : G →* Equiv.Perm (Fin n), Function.Injective φ := by
  have e : G ⧸ M ≃ Fin n := Nat.equivFinOfCardPos (by
    have : (Nat.card (G ⧸ M)) ≠ 0 := Nat.card_pos.ne'
    exact this) |>.trans (finCongr hn)
  refine ⟨(e.permCongrHom : _ ≃* _).toMonoidHom.comp (MulAction.toPermHom G (G ⧸ M)), ?_⟩
  refine e.permCongrHom.injective.comp ?_
  rw [← MonoidHom.ker_eq_bot_iff, ← Subgroup.normalCore_eq_ker, h.core]

theorem Res.map_alt {G : Type} [Group G] {N : Subgroup G} (hN : Res N) {n : ℕ}
    (φ : G →* Equiv.Perm (Fin n)) : N.map φ ≤ alternatingGroup (Fin n) := by
  have h1 : N ≤ (Equiv.Perm.sign.comp φ).ker := by
    rw [← hN.perfect, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  rintro _ ⟨x, hx, rfl⟩
  exact h1 hx

theorem Res.card_dvd {G : Type} [Group G] [Finite G] {N : Subgroup G} (hN : Res N) {n : ℕ}
    (φ : G →* Equiv.Perm (Fin n)) (hφ : Function.Injective φ) : 2 * Nat.card N ∣ n.factorial := by
  have h0 : Nat.card (N.map φ) = Nat.card N :=
    (Nat.card_congr (N.equivMapOfInjective _ hφ).toEquiv).symm
  have h1 := Subgroup.card_dvd_of_le (hN.map_alt φ)
  rcases Nat.lt_or_ge n 2 with h | h
  · exfalso
    apply hN.ne_bot
    rw [← Subgroup.card_eq_one, ← h0]
    have : Subsingleton (Fin n) := by
      constructor; intro a b; ext; omega
    have : Subsingleton (Equiv.Perm (Fin n)) := inferInstance
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨inferInstance, inferInstance⟩
  · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr h
    have h2 := two_mul_nat_card_alternatingGroup (α := Fin n)
    rw [Nat.card_perm, Nat.card_fin] at h2
    rw [← h2, ← h0]
    exact Nat.mul_dvd_mul_left 2 h1
