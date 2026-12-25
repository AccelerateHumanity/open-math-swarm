
section generic
variable {L R : Type u} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- field of rational functions in one variable per pair `(s,e)` -/
abbrev GF (L R : Type u) : Type u := FractionRing (MvPolynomial (L × R) ℚ)

/-- generic matrix supported on the graph -/
noncomputable def gen (N : L → Finset R) (e : R) (s : L) : GF L R :=
  if e ∈ N s then algebraMap (MvPolynomial (L × R) ℚ) _ (X (s, e)) else 0

lemma gen_matching (N : L → Finset R) (T : Finset L) (f : T → R) (hf : Function.Injective f)
    (hN : ∀ s : T, f s ∈ N s) (η : L → GF L R) (h : ∀ s : T, ∑ s' ∈ T, gen N (f s) s' * η s' = 0) :
    ∀ s ∈ T, η s = 0 := by
  classical
  let M0 : Matrix T T (MvPolynomial (L × R) ℚ) :=
    Matrix.of fun s s' => if f s ∈ N s' then X ((s' : L), f s) else 0
  let φ : MvPolynomial (L × R) ℚ →+* ℚ :=
    (MvPolynomial.aeval (fun p : L × R => if ∃ h : p.1 ∈ T, f ⟨p.1, h⟩ = p.2 then (1:ℚ) else 0)).toRingHom
  have h1 : φ.mapMatrix M0 = 1 := by
    ext s s'
    by_cases hs : s = s'
    · subst hs
      simp [φ, M0, hN, Matrix.map_apply]
    · have : ¬ f s' = f s := fun h => hs (hf h).symm
      simp [φ, M0, Matrix.map_apply, Matrix.one_apply, hs, apply_ite, this]
  have h2 : M0.det ≠ 0 := by
    intro h0
    have := congrArg φ h0
    rw [RingHom.map_det, h1] at this
    simp at this
  let M : Matrix T T (GF L R) := (algebraMap (MvPolynomial (L × R) ℚ) (GF L R)).mapMatrix M0
  have h3 : M.det ≠ 0 := by
    rw [← RingHom.map_det]
    intro h0
    exact h2 ((IsFractionRing.injective (MvPolynomial (L × R) ℚ) (GF L R)) (by rw [h0, map_zero]))
  have h4 : M.mulVec (fun s => η s) = 0 := by
    ext s
    have := h s
    rw [← Finset.sum_coe_sort] at this
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [← this]
    refine Finset.sum_congr rfl fun s' _ => ?_
    simp only [M, M0, gen, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  have h5 := Matrix.eq_zero_of_mulVec_eq_zero h3 h4
  intro s hs
  exact congrFun h5 ⟨s, hs⟩

lemma gen_few (N : L → Finset R) (η : L → GF L R) : ∀ (n : ℕ) (T : Finset L) (Z : Finset R), #T = n → T.Nonempty →
    (∀ e ∈ Z, ∃ s ∈ T, e ∈ N s) → (∀ e ∈ Z, ∑ s ∈ T, gen N e s * η s = 0) → (∀ s ∈ T, η s ≠ 0) →
    #Z < #T := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T Z hn hT hadj hz hη
  by_contra hcon
  push Not at hcon
  by_cases hall : ∀ U : Finset T, #U ≤ #(U.biUnion fun s => N s ∩ Z)
  · obtain ⟨f, hf, hf2⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).1 hall
    obtain ⟨s, hs⟩ := hT
    exact hη s hs (gen_matching N T f hf (fun s : T => (mem_inter.1 (hf2 s)).1) η
      (fun s : T => hz _ (mem_inter.1 (hf2 s)).2) s hs)
  · push Not at hall
    obtain ⟨U, hU⟩ := hall
    let T' : Finset L := U.map (Function.Embedding.subtype _)
    have hT' : T' ⊆ T := by
      intro x hx
      simp only [T', mem_map] at hx
      obtain ⟨y, _, rfl⟩ := hx
      exact y.2
    have hc : #T' = #U := card_map _
    set W := U.biUnion fun s => N s ∩ Z with hW
    have hWZ : W ⊆ Z := by
      intro x hx; simp only [hW, mem_biUnion, mem_inter] at hx; tauto
    have hmem : ∀ e ∈ Z, ∀ s ∈ T', e ∈ N s → e ∈ W := by
      intro e he s hs hes
      simp only [T', mem_map] at hs
      obtain ⟨y, hy, rfl⟩ := hs
      exact mem_biUnion.2 ⟨y, hy, mem_inter.2 ⟨hes, he⟩⟩
    have c1 := card_sdiff_add_card_eq_card hWZ
    have c2 := card_sdiff_add_card_eq_card hT'
    have hadj' : ∀ e ∈ Z \ W, ∃ s ∈ T \ T', e ∈ N s := by
      intro e he
      obtain ⟨he, heW⟩ := mem_sdiff.1 he
      obtain ⟨s, hs, hes⟩ := hadj e he
      exact ⟨s, mem_sdiff.2 ⟨hs, fun h => heW (hmem e he s h hes)⟩, hes⟩
    have hne : (T \ T').Nonempty := by
      have : 0 < #(Z \ W) := by omega
      obtain ⟨e, he⟩ := card_pos.1 this
      obtain ⟨s, hs, _⟩ := hadj' e he
      exact ⟨s, hs⟩
    have := ih #(T \ T') (by omega) (T \ T') (Z \ W) rfl hne hadj' ?_
      (fun s hs => hη s (mem_sdiff.1 hs).1)
    · omega
    · intro e he
      obtain ⟨he, heW⟩ := mem_sdiff.1 he
      rw [← hz e he]
      refine Finset.sum_subset sdiff_subset ?_
      intro s hs hs'
      have hsT' : s ∈ T' := by by_contra h; exact hs' (mem_sdiff.2 ⟨hs, h⟩)
      have : e ∉ N s := fun h => heW (hmem e he s hsT' h)
      simp [gen, this]

lemma spans_gen_iff (N : L → Finset R) (B : Finset R) :
    Spans (gen N) B ↔ ∀ T : Finset L, #T ≤ #(T.biUnion N ∩ B) := by
  constructor
  · intro h T
    by_contra hcon
    push Not at hcon
    set Q := T.biUnion N ∩ B with hQ
    let F : (T → GF L R) →ₗ[GF L R] (Q → GF L R) :=
      LinearMap.pi fun e => ∑ s : T, (gen N e s) • LinearMap.proj s
    have hF : LinearMap.ker F ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      simpa using hcon
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hF
    let η : L → GF L R := fun s => if h : s ∈ T then x ⟨s, h⟩ else 0
    have hη : η = 0 := by
      apply h
      intro e he
      have hsum : gen N e ⬝ᵥ η = ∑ s : T, gen N e s * x s := by
        simp only [dotProduct]
        rw [← Finset.sum_subset (Finset.subset_univ T) (by intro s _ hs; simp [η, hs]), ← Finset.sum_coe_sort]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp [η]
      rw [hsum]
      by_cases heQ : e ∈ Q
      · have := congrFun (LinearMap.mem_ker.1 hx) ⟨e, heQ⟩
        simpa [F] using this
      · refine Finset.sum_eq_zero fun s _ => ?_
        have : e ∉ N s := fun h => heQ (mem_inter.2 ⟨mem_biUnion.2 ⟨s, s.2, h⟩, he⟩)
        simp [gen, this]
    apply hx0
    ext s
    have := congrFun hη s
    simpa [η] using this
  · intro h η hη
    have hall : ∀ U : Finset (univ : Finset L), #U ≤ #(U.biUnion fun s => N s ∩ B) := by
      intro U
      have := h (U.map (Function.Embedding.subtype _))
      rw [card_map] at this
      refine this.trans (card_le_card ?_)
      intro e he
      simp only [mem_inter, mem_biUnion, mem_map] at he ⊢
      obtain ⟨⟨_, ⟨s, hs, rfl⟩, h1⟩, h2⟩ := he
      exact ⟨s, hs, h1, h2⟩
    obtain ⟨f, hf, hf2⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).1 hall
    ext s
    exact gen_matching N univ f hf (fun s : (univ : Finset L) => (mem_inter.1 (hf2 s)).1) η
      (fun s : (univ : Finset L) => hη _ (mem_inter.1 (hf2 s)).2) s (mem_univ _)

/-- the admissible vectors `c` -/
def CC (N : L → Finset R) : Finset (L → ℕ) :=
  {c ∈ Fintype.piFinset fun _ => range (Fintype.card R + 1) | ∀ T : Finset L, ∑ s ∈ T, c s + #T ≤ #(T.biUnion N)}

lemma mem_CC (N : L → Finset R) (c : L → ℕ) :
    c ∈ CC N ↔ ∀ T : Finset L, ∑ s ∈ T, c s + #T ≤ #(T.biUnion N) := by
  simp only [CC, mem_filter, and_iff_right_iff_imp, Fintype.mem_piFinset, mem_range]
  intro h s
  have := h {s}
  have h2 := card_le_univ (({s} : Finset L).biUnion N)
  simp only [sum_singleton] at this
  omega

/-- monomial of a vector -/
noncomputable def mono (K : Type*) [Field K] (c : L → ℕ) : MvPolynomial L K :=
  monomial (Finsupp.equivFunOnFinite.symm c) 1

lemma mono_eq (K : Type*) [Field K] (c : L → ℕ) : mono K c = ∏ s, X s ^ c s := by
  rw [mono, monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  rfl

lemma mono_mem_KK (N : L → Finset R) (c : L → ℕ) (hc : c ∈ CC N) :
    mono (GF L R) c ∈ KK (gen N) univ (∑ s, c s) := by
  classical
  rw [mem_KK]
  constructor
  · apply isHomogeneous_monomial
    rw [Finsupp.degree_eq_sum]
    rfl
  · intro η hη
    let T : Finset L := univ.filter fun s => η s ≠ 0
    have hT : T.Nonempty := by
      obtain ⟨s, hs⟩ := Function.ne_iff.1 hη
      exact ⟨s, by simpa [T] using hs⟩
    have hdot : ∀ e, gen N e ⬝ᵥ η = ∑ s ∈ T, gen N e s * η s := by
      intro e
      simp only [dotProduct]
      refine (Finset.sum_subset (Finset.subset_univ T) ?_).symm
      intro s _ hs
      have : η s = 0 := by simpa [T] using hs
      simp [this]
    let Z : Finset R := (T.biUnion N).filter fun e => gen N e ⬝ᵥ η = 0
    have hZ : #Z < #T := by
      apply gen_few N η _ T Z rfl hT
      · intro e he
        simpa using (mem_filter.1 he).1
      · intro e he
        rw [← hdot]; exact (mem_filter.1 he).2
      · intro s hs; simpa [T] using hs
    have hsub : T.biUnion N ⊆ Z ∪ univ.filter fun e => gen N e ⬝ᵥ η ≠ 0 := by
      intro e he
      by_cases h : gen N e ⬝ᵥ η = 0
      · exact mem_union_left _ (mem_filter.2 ⟨he, h⟩)
      · exact mem_union_right _ (by simpa using h)
    have hcard : #(T.biUnion N) ≤ #Z + mult (gen N) univ η := by
      refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
      unfold mult
      apply le_of_eq; congr!
    have hcT := (mem_CC N c).1 hc T
    have hdeg : (shift η (mono (GF L R) c)).degree ≤ ((∑ s ∈ T, c s : ℕ) : WithBot ℕ) := by
      rw [mono_eq, map_prod]
      refine (Polynomial.degree_prod_le _ _).trans ?_
      rw [Nat.cast_sum]
      rw [← Finset.sum_subset (Finset.subset_univ T)]
      · refine Finset.sum_le_sum fun s _ => ?_
        rw [map_pow]
        refine (Polynomial.degree_pow_le _ _).trans ?_
        have h1 : (shift η (X s)).degree ≤ 1 := by
          simp only [shift, aeval_X]
          rw [add_comm, mul_comm]
          exact Polynomial.degree_linear_le
        calc c s • (shift η (X s)).degree ≤ c s • (1 : WithBot ℕ) := nsmul_le_nsmul_right h1 _
          _ = _ := by simp
      · intro s _ hs
        have : η s = 0 := by simpa [T] using hs
        have hX : (X s : MvPolynomial L (GF L R)) ^ c s ≠ 0 := pow_ne_zero _ (X_ne_zero s)
        simp only [map_pow, shift, aeval_X, this, map_zero, mul_zero, add_zero]
        rw [← map_pow, Polynomial.degree_C hX]
    refine lt_of_le_of_lt hdeg ?_
    have : ∑ s ∈ T, c s < mult (gen N) univ η := by omega
    exact_mod_cast this

lemma supp_prod (N : L → Finset R) (Y : Finset R) : ∀ d ∈ (∏ e ∈ Y, lin (gen N e)).support,
    ∀ T : Finset L, ∑ s ∈ T, d s ≤ #(T.biUnion N ∩ Y) := by
  classical
  induction Y using Finset.induction with
  | empty =>
    intro d hd T
    rw [prod_empty] at hd
    have : d = 0 := by
      by_contra h
      rw [mem_support_iff, coeff_one] at hd
      simp [Ne.symm h] at hd
    simp [this]
  | insert e Y he ih =>
    intro d hd T
    rw [prod_insert he] at hd
    obtain ⟨d1, h1, d2, h2, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hd)
    have hh := ih d2 h2 T
    obtain ⟨s, hs, hd1⟩ : ∃ s, e ∈ N s ∧ d1 = Finsupp.single s 1 := by
      have h1 := Finset.mem_biUnion.1 (support_sum h1)
      obtain ⟨s, _, hs⟩ := h1
      refine ⟨s, ?_, ?_⟩
      · by_contra hn
        simp [gen, hn] at hs
      · rw [C_mul_X_eq_monomial] at hs
        simpa using support_monomial_subset hs
    subst hd1
    simp only [Finsupp.add_apply, Finset.sum_add_distrib]
    by_cases hsT : s ∈ T
    · have e1 : ∑ x ∈ T, (Finsupp.single s 1 : L →₀ ℕ) x = 1 := by
        simp [Finsupp.single_apply, hsT]
      have e2 : T.biUnion N ∩ insert e Y = insert e (T.biUnion N ∩ Y) :=
        inter_insert_of_mem (mem_biUnion.2 ⟨s, hsT, hs⟩)
      rw [e1, e2, card_insert_of_notMem (by simp [he])]
      omega
    · have e1 : ∑ x ∈ T, (Finsupp.single s 1 : L →₀ ℕ) x = 0 := by
        simp [Finsupp.single_apply, hsT]
      rw [e1, zero_add]
      exact hh.trans (card_le_card (inter_subset_inter_left (subset_insert _ _)))

lemma PP_le (N : L → Finset R) (j : ℕ) :
    PP (gen N) univ j ≤ Submodule.span (GF L R)
      (((CC N).filter fun c => ∑ s, c s = j).image (mono (GF L R)) : Set (MvPolynomial L (GF L R))) := by
  classical
  refine Submodule.span_le.2 ?_
  rintro f ⟨Y, -, hj, hs, rfl⟩
  have hs := (spans_gen_iff N _).1 hs
  have hhom : (∏ e ∈ Y, lin (gen N e)).IsHomogeneous j := by
    have := IsHomogeneous.prod Y (fun e => lin (gen N e)) (fun _ => 1) (fun e _ => lin_hom _)
    simpa [hj] using this
  rw [SetLike.mem_coe, MvPolynomial.as_sum (∏ e ∈ Y, lin (gen N e))]
  refine Submodule.sum_mem _ fun d hd => ?_
  have : monomial d ((∏ e ∈ Y, lin (gen N e)).coeff d) =
      ((∏ e ∈ Y, lin (gen N e)).coeff d) • mono (GF L R) (fun s => d s) := by
    have hd' : Finsupp.equivFunOnFinite.symm (fun s => d s) = d := by ext; rfl
    rw [mono, smul_monomial, smul_eq_mul, mul_one, hd']
  rw [this]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  refine Finset.mem_coe.2 (Finset.mem_image_of_mem _ (mem_filter.2 ⟨(mem_CC _ _).2 fun T => ?_, ?_⟩))
  · have h1 := supp_prod N Y d hd T
    have h2 := hs T
    have h3 : #(T.biUnion N ∩ Y) + #(T.biUnion N ∩ (univ \ Y)) = #(T.biUnion N) := by
      rw [← card_union_of_disjoint, ← inter_union_distrib_left]
      · simp
      · exact Disjoint.mono inter_subset_right inter_subset_right disjoint_sdiff
    omega
  · have := hhom (mem_support_iff.1 hd)
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp

/-- Key lemma, polynomial form, for every bipartite graph. -/
theorem key (N : L → Finset R) :
    genI (gen N) univ = (1 - Polynomial.X) ^ Fintype.card L * ∑ c ∈ CC N, Polynomial.X ^ (∑ s, c s) := by
  classical
  obtain ⟨H, h1, h2⟩ := core (univ : Finset R) (gen N)
  rw [h1]
  congr 1
  ext j
  obtain ⟨a, b, c⟩ := h2 j
  have hcard : ((∑ c ∈ CC N, (Polynomial.X : Polynomial ℤ) ^ (∑ s, c s)).coeff j) =
      #((CC N).filter fun c => ∑ s, c s = j) := by
    rw [Polynomial.finsetSum_coeff, card_filter]
    push_cast
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Polynomial.coeff_X_pow]
    simp [eq_comm]
  rw [hcard]
  have hinj : Function.Injective (mono (GF L R) : (L → ℕ) → _) := by
    intro c c' h
    have := monomial_left_injective (one_ne_zero : (1 : GF L R) ≠ 0) h
    exact Finsupp.equivFunOnFinite.symm.injective this
  have hli : LinearIndependent (GF L R) (mono (GF L R) : (L → ℕ) → _) := by
    have := (basisMonomials L (GF L R)).linearIndependent.comp _ Finsupp.equivFunOnFinite.symm.injective
    convert this using 1
    ext1 c
    simp [mono]
  have hfin : Module.finrank (GF L R) (Submodule.span (GF L R)
      (((CC N).filter fun c => ∑ s, c s = j).image (mono (GF L R)) : Set (MvPolynomial L (GF L R)))) =
      #((CC N).filter fun c => ∑ s, c s = j) := by
    rw [← card_image_of_injective _ hinj]
    apply finrank_span_finset_eq_card
    have := hli.linearIndepOn_id
    exact this.mono (by intro x hx; obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hx; exact ⟨y, rfl⟩)
  apply le_antisymm
  · refine a.trans ?_
    rw [← hfin]
    have : Module.Finite (GF L R) (Submodule.span (GF L R)
      (((CC N).filter fun c => ∑ s, c s = j).image (mono (GF L R)) : Set (MvPolynomial L (GF L R)))) :=
      Module.Finite.span_of_finite _ (Finset.finite_toSet _)
    exact_mod_cast Submodule.finrank_mono (PP_le N j)
  · refine le_trans ?_ c
    clear a c
    rw [← hfin]
    have : Submodule.span (GF L R)
      (((CC N).filter fun c => ∑ s, c s = j).image (mono (GF L R)) : Set (MvPolynomial L (GF L R)))
      ≤ KK (gen N) univ j := by
      refine Submodule.span_le.2 ?_
      intro f hf
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hf)
      obtain ⟨hc1, hc2⟩ := mem_filter.1 hc
      rw [SetLike.mem_coe, ← hc2]
      exact mono_mem_KK N c hc1
    exact_mod_cast Submodule.finrank_mono this

/-- Key lemma evaluated: `∑_A v^|A| = ∑_c v^|c| (1+v)^(|R|-|L|-|c|)`. -/
theorem key_eval {F : Type*} [Field F] (N : L → Finset R) (v : F) (hv : 1 + v ≠ 0) :
    ∑ A : Finset R with (∀ T : Finset L, #T ≤ #(T.biUnion N ∩ (univ \ A))), v ^ #A =
      ∑ c ∈ CC N, v ^ (∑ s, c s) * (1 + v) ^ (Fintype.card R - Fintype.card L - ∑ s, c s) := by
  classical
  have h := congrArg (Polynomial.eval₂ (Int.castRingHom F) (v / (1 + v))) (key N)
  have hz : 1 - v / (1 + v) = 1 / (1 + v) := by field_simp; ring
  have hg : genI (gen N) (univ : Finset R) = ∑ A : Finset R with (∀ T : Finset L, #T ≤ #(T.biUnion N ∩ (univ \ A))),
      Polynomial.X ^ #A * (1 - Polynomial.X) ^ (Fintype.card R - #A) := by
    unfold genI
    simp only [spans_gen_iff, powerset_univ, card_univ]
  rw [hg] at h
  simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
    Polynomial.eval₂_X, Polynomial.eval₂_one, hz] at h
  have h' := congrArg (fun t => (1 + v) ^ Fintype.card R * t) h
  simp only [Finset.mul_sum] at h'
  convert h' using 1
  · refine Finset.sum_congr rfl fun A _ => ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (card_le_univ A)
    rw [hk, Nat.add_sub_cancel_left, pow_add, div_pow, div_pow, one_pow]
    field_simp
  · refine Finset.sum_congr rfl fun c hc => ?_
    have hc := (mem_CC N c).1 hc univ
    rw [card_univ] at hc
    have h2 := card_le_univ ((univ : Finset L).biUnion N)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hc.trans h2)
    have : Fintype.card R - Fintype.card L - ∑ s, c s = k := by omega
    rw [this, hk, pow_add, pow_add, div_pow, div_pow, one_pow]
    field_simp

end generic
