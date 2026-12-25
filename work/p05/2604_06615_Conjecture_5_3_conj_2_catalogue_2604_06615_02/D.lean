/-! ### Coefficients of symmetric polynomials -/

section Symm

/-- The multiset of variables of a monomial of degree `n`. -/
def expSym {M n : ℕ} (α : Fin M →₀ ℕ) (h : α.degree = n) : Sym (Fin M) n :=
  ⟨Finsupp.toMultiset α, by rw [Finsupp.card_toMultiset, ← h]; rfl⟩

/-- The partition formed by the nonzero exponents of a monomial. -/
def typ {M n : ℕ} (α : Fin M →₀ ℕ) (h : α.degree = n) : n.Partition :=
  Nat.Partition.ofSym (expSym α h)

theorem prod_X_eq {M n : ℕ} (R : Type*) [CommRing R] (s : Sym (Fin M) n) :
    (s.1.map X).prod = (monomial (Multiset.toFinsupp s.1) 1 : MvPolynomial (Fin M) R) := by
  have key : ∀ s : Multiset (Fin M),
      (s.map X).prod = (monomial (Multiset.toFinsupp s) 1 : MvPolynomial (Fin M) R) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, ih, ← Multiset.singleton_add, map_add,
        Multiset.toFinsupp_singleton, X, monomial_mul_monomial, one_mul]
  exact key s.1

theorem toFinsupp_eq_iff {M n : ℕ} (α : Fin M →₀ ℕ) (h : α.degree = n) (s : Sym (Fin M) n) :
    Multiset.toFinsupp s.1 = α ↔ s = expSym α h := by
  constructor
  · intro hs
    refine Subtype.ext ?_
    change s.1 = Finsupp.toMultiset α
    rw [← hs, Multiset.toFinsupp_toMultiset]
  · rintro rfl
    exact Finsupp.toMultiset_toFinsupp α

theorem degree_toFinsupp {M n : ℕ} (s : Sym (Fin M) n) : (Multiset.toFinsupp s.1).degree = n := by
  have : (Multiset.toFinsupp s.1).degree = Multiset.card (Finsupp.toMultiset (Multiset.toFinsupp s.1)) := by
    rw [Finsupp.card_toMultiset]; rfl
  rw [this, Multiset.toFinsupp_toMultiset]
  exact s.2

theorem coeff_hsymm {M n : ℕ} (R : Type*) [CommRing R] (α : Fin M →₀ ℕ) (h : α.degree = n) :
    (hsymm (Fin M) R n).coeff α = 1 := by
  rw [hsymm, coeff_sum]
  simp only [prod_X_eq, coeff_monomial, toFinsupp_eq_iff α h]
  simp

theorem coeff_msymm {M n : ℕ} (R : Type*) [CommRing R] (α : Fin M →₀ ℕ) (h : α.degree = n)
    (μ : n.Partition) : (msymm (Fin M) R μ).coeff α = if typ α h = μ then 1 else 0 := by
  rw [msymm, coeff_sum]
  simp only [prod_X_eq, coeff_monomial, toFinsupp_eq_iff α h]
  split_ifs with hμ
  · rw [Finset.sum_eq_single ⟨expSym α h, hμ⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right]
      exact fun hb' => hb (Subtype.ext hb')
    · simp
  · refine Finset.sum_eq_zero fun b _ => ite_eq_right ?_
    intro hb
    exact hμ (by rw [typ, ← hb]; exact b.2)

theorem hsymm_hom (M n : ℕ) (R : Type*) [CommRing R] : (hsymm (Fin M) R n).IsHomogeneous n := by
  refine IsHomogeneous.sum _ _ _ fun s _ => ?_
  rw [prod_X_eq]
  exact isHomogeneous_monomial _ (degree_toFinsupp s)

theorem msymm_hom (M : ℕ) {n : ℕ} (R : Type*) [CommRing R] (μ : n.Partition) :
    (msymm (Fin M) R μ).IsHomogeneous n := by
  refine IsHomogeneous.sum _ _ _ fun s _ => ?_
  rw [prod_X_eq]
  exact isHomogeneous_monomial _ (degree_toFinsupp s.1)

theorem coeff_schur {M n : ℕ} (R : Type*) [CommRing R] (α : Fin M →₀ ℕ) (h : α.degree = n)
    (ν : n.Partition) : (schur M R ν).coeff α = kostka ν (typ α h) := by
  rw [schur, coeff_sum]
  simp only [coeff_C_mul, coeff_msymm R α h]
  simp

theorem typ_count {M n : ℕ} (α : Fin M →₀ ℕ) (h : α.degree = n) (v : ℕ) (hv : v ≠ 0) :
    (typ α h).parts.count v = Fintype.card {i // α i = v} := by
  have h1 : (typ α h).parts = α.support.val.map α := by
    change (Finsupp.toMultiset α).dedup.map (fun a => (Finsupp.toMultiset α).count a) = _
    simp only [Finsupp.count_toMultiset]
    rw [← Finsupp.toFinset_toMultiset]; rfl
  rw [h1, Multiset.count_map, Fintype.card_subtype, ← Finset.filter_val, Finset.card_val]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2.symm
  · exact fun h => ⟨by omega, h.symm⟩

theorem typ_card {M n : ℕ} (α : Fin M →₀ ℕ) (h : α.degree = n) :
    Fintype.card {i // α i = 0} + Multiset.card (typ α h).parts = M := by
  have h1 : Multiset.card (typ α h).parts = α.support.card := by
    change Multiset.card ((Finsupp.toMultiset α).dedup.map _) = _
    rw [Multiset.card_map, ← Finsupp.toFinset_toMultiset]; rfl
  rw [h1, Fintype.card_subtype]
  have : α.support = Finset.univ.filter fun i => ¬ α i = 0 := by ext; simp
  rw [this, Finset.card_filter_add_card_filter_not]
  simp

theorem exists_perm {M n : ℕ} (α β : Fin M →₀ ℕ) (h : α.degree = n) (h' : β.degree = n)
    (ht : typ α h = typ β h') : ∃ e : Equiv.Perm (Fin M), β = α.mapDomain e := by
  have hf : ∀ v, Nonempty ({i // α i = v} ≃ {i // β i = v}) := by
    intro v
    rw [← Fintype.card_eq]
    by_cases hv : v = 0
    · subst hv
      have h1 := typ_card α h
      have h2 := typ_card β h'
      rw [ht] at h1
      omega
    · rw [← typ_count α h v hv, ← typ_count β h' v hv, ht]
  let e := Equiv.ofFiberEquiv fun v => (hf v).some
  refine ⟨e, ?_⟩
  ext i
  obtain ⟨j, rfl⟩ := e.surjective i
  have h1 : α.mapDomain e (e j) = α j := Finsupp.mapDomain_apply_of_injective e.injective α j
  rw [h1]
  exact Equiv.ofFiberEquiv_map _ j

theorem symm_expand {M n : ℕ} {R : Type*} [CommRing R] (f : MvPolynomial (Fin M) R)
    (hs : f.IsSymmetric) (hh : f.IsHomogeneous n) :
    ∃ g : n.Partition → R, f = ∑ μ, C (g μ) * msymm (Fin M) R μ := by
  classical
  refine ⟨fun μ => if h : ∃ α : Fin M →₀ ℕ, ∃ h : α.degree = n, typ α h = μ then
    f.coeff h.choose else 0, ?_⟩
  ext α
  rw [coeff_sum]
  simp only [coeff_C_mul]
  by_cases h : α.degree = n
  · simp only [coeff_msymm R α h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    have hex : ∃ α' : Fin M →₀ ℕ, ∃ h' : α'.degree = n, typ α' h' = typ α h := ⟨α, h, rfl⟩
    rw [dite_eq_left hex]
    obtain ⟨h1, h2⟩ := hex.choose_spec
    obtain ⟨e, he⟩ := exists_perm _ _ h1 h h2
    conv_lhs => rw [← hs e, he]
    exact coeff_rename_mapDomain e e.injective f _
  · rw [hh.coeff_eq_zero h]
    refine (Finset.sum_eq_zero fun μ _ => ?_).symm
    rw [(msymm_hom M R μ).coeff_eq_zero h, mul_zero]

theorem schur_expand {M n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R] (f : MvPolynomial (Fin M) R)
    (hs : f.IsSymmetric) (hh : f.IsHomogeneous n) :
    ∃ c : n.Partition → R, f = ∑ θ, C (c θ) * schur M R θ := by
  obtain ⟨g, hg⟩ := symm_expand f hs hh
  obtain ⟨c, hc⟩ := kostka_solve g
  refine ⟨c, ?_⟩
  rw [hg]
  simp only [← hc, schur, Finset.mul_sum, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- Evaluation at `(1,0,…,0)` reads off the coefficient of `x_1^k`. -/
theorem eval_one_zero {M n : ℕ} {R : Type*} [CommRing R] (f : MvPolynomial (Fin (M + 1)) R)
    (hh : f.IsHomogeneous n) :
    eval (Pi.single 0 1 : Fin (M + 1) → R) f = f.coeff (Finsupp.single 0 n) := by
  classical
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single 0 n)]
  · rw [Finset.prod_eq_one, mul_one]
    intro i _
    by_cases hi : i = 0
    · subst hi; simp
    · rw [Finsupp.single_eq_of_ne hi, pow_zero]
  · intro d hd hne
    have hdeg : d.degree = n := by
      by_contra h
      exact (mem_support_iff.mp hd) (hh.coeff_eq_zero h)
    obtain ⟨i, hi, hdi⟩ : ∃ i, i ≠ 0 ∧ d i ≠ 0 := by
      by_contra h
      push Not at h
      refine hne ?_
      ext i
      by_cases hi : i = 0
      · subst hi
        rw [Finsupp.degree_eq_sum, Finset.sum_eq_single 0 (fun b _ hb => h b hb) (by simp)] at hdeg
        simp [hdeg]
      · rw [h i hi, Finsupp.single_eq_of_ne hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    rw [Pi.single_eq_of_ne hi, zero_pow hdi]
  · intro h
    rw [notMem_support_iff.mp h, zero_mul]

theorem eval_hInt {M : ℕ} {R : Type*} [CommRing R] (k : ℤ) :
    eval (Pi.single 0 1 : Fin (M + 1) → R) (hInt (M + 1) R k) = if 0 ≤ k then 1 else 0 := by
  unfold hInt
  split_ifs
  · rw [eval_one_zero _ (hsymm_hom _ _ _), coeff_hsymm]
    simp
  · simp

end Symm

/-! ### The polynomial `E^{(5)}` of the column `(1^5)` -/

section Column

/-- The column shape `λ = (1,1,1,1,1)`. -/
def col1 : Fin 5 → ℕ := fun _ => 1
/-- The empty shape. -/
def col0 : Fin 5 → ℕ := fun _ => 0

theorem col_strip : IsBorderStrip col1 col0 where
  pos := by norm_num
  lam_antitone := fun _ _ _ => le_rfl
  mu_antitone := fun _ _ _ => le_rfl
  mu_lt_lam := fun _ => Nat.zero_lt_one
  connected := by
    have hmem : ∀ i, i < 5 → (i, 0) ∈ skewCells col1 col0 := fun i hi =>
      ⟨hi, Nat.zero_le _, Nat.zero_lt_one⟩
    have hup : ∀ i, i < 5 → Relation.ReflTransGen
        (fun x y => BoxAdj x y ∧ y ∈ skewCells col1 col0) (0, 0) (i, 0) := by
      intro i
      induction i with
      | zero => exact fun _ => Relation.ReflTransGen.refl
      | succ i ih =>
        intro hi
        exact Relation.ReflTransGen.tail (ih (by omega)) ⟨Or.inr ⟨rfl, Or.inl rfl⟩, hmem _ hi⟩
    have hdown : ∀ i, i < 5 → Relation.ReflTransGen
        (fun x y => BoxAdj x y ∧ y ∈ skewCells col1 col0) (i, 0) (0, 0) := by
      intro i
      induction i with
      | zero => exact fun _ => Relation.ReflTransGen.refl
      | succ i ih =>
        intro hi
        exact Relation.ReflTransGen.head (b := (i, 0)) ⟨Or.inr ⟨rfl, Or.inr rfl⟩, hmem i (by omega)⟩
          (ih (by omega))
    rintro ⟨i, j⟩ ⟨hi, _, hj⟩ ⟨i', j'⟩ ⟨hi', _, hj'⟩
    have e1 : j = 0 := Nat.lt_one_iff.mp hj
    have e2 : j' = 0 := Nat.lt_one_iff.mp hj'
    subst e1 e2
    exact (hdown i hi).trans (hup i' hi')
  no_square := by
    rintro ⟨i, j, _, ⟨_, _, h⟩, _⟩
    have : j + 1 < 1 := h
    omega

variable {N : ℕ}

theorem immanant_hom (ν : Nat.Partition 5) :
    (immanant ν (jacobiTrudi 5 (MvPolynomial (Fin N) ℝ) col1 col0)).IsHomogeneous 5 := by
  refine IsHomogeneous.sum _ _ _ fun π _ => ?_
  rw [IsScalarTower.algebraMap_apply ℝ (MvPolynomial (Fin N) ℝ), algebraMap_eq]
  refine IsHomogeneous.C_mul ?_ _
  by_cases h : ∀ i, (0 : ℤ) ≤ ((col1 i : ℤ) - (i : ℕ)) - ((col0 (π i) : ℤ) - (π i : ℕ))
  · have h2 : ∑ i, (((col1 i : ℤ) - (i : ℕ)) - ((col0 (π i) : ℤ) - (π i : ℕ))).toNat = 5 := by
      zify
      simp only [Int.toNat_of_nonneg (h _)]
      rw [Finset.sum_sub_distrib,
        Equiv.sum_comp π (fun j => ((col0 j : ℤ) - (j : ℕ))), ← Finset.sum_sub_distrib]
      decide
    have h3 := IsHomogeneous.prod Finset.univ
      (fun i => jacobiTrudi 5 (MvPolynomial (Fin N) ℝ) col1 col0 i (π i))
      (fun i => (((col1 i : ℤ) - (i : ℕ)) - ((col0 (π i) : ℤ) - (π i : ℕ))).toNat) (fun i _ => ?_)
    · rwa [h2] at h3
    rw [jacobiTrudi, Matrix.of_apply, hInt, ite_eq_left (h i)]
    exact hsymm_hom _ _ _
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · exact isHomogeneous_zero _ _ _
    · rw [jacobiTrudi, Matrix.of_apply, hInt, ite_eq_right (not_le.mpr hi)]

theorem F_hom : (stanleyStembridgeF 5 N col1 col0).IsHomogeneous 5 :=
  IsHomogeneous.sum _ _ _ fun ν _ => (immanant_hom ν).C_mul _

theorem F_symm : (stanleyStembridgeF 5 N col1 col0).IsSymmetric := by
  rw [← mem_symmetricSubalgebra]
  refine Subalgebra.sum_mem _ fun ν _ => Subalgebra.mul_mem _ (IsSymmetric.C _) ?_
  refine Subalgebra.sum_mem _ fun π _ => Subalgebra.mul_mem _ ?_ ?_
  · rw [IsScalarTower.algebraMap_apply ℝ (MvPolynomial (Fin N) ℝ), algebraMap_eq]
    exact IsSymmetric.C _
  · refine Subalgebra.prod_mem _ fun i _ => ?_
    rw [jacobiTrudi, Matrix.of_apply, hInt]
    split_ifs
    · exact hsymm_isSymmetric _ _ _
    · exact Subalgebra.zero_mem _

set_option maxHeartbeats 1600000 in
theorem F_eval : eval (Pi.single 0 1 : Fin 5 → MvPolynomial (Fin N) ℝ)
    (stanleyStembridgeF 5 N col1 col0) = ∑ ν : Nat.Partition 5,
      schur N ℝ ν * C (∑ π : S5, character ν π * if Hess π then 1 else 0) := by
  rw [stanleyStembridgeF, map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_mul, eval_C, immanant, map_sum, map_sum]
  refine congrArg (fun z => schur N ℝ ν * z) ?_
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [map_mul, map_prod, IsScalarTower.algebraMap_apply ℝ (MvPolynomial (Fin N) ℝ), algebraMap_eq,
    algebraMap_eq, eval_C, C_mul]
  refine congrArg (fun z => C (character ν π) * z) ?_
  have h1 : ∀ i, eval (Pi.single 0 1 : Fin 5 → MvPolynomial (Fin N) ℝ)
      (jacobiTrudi 5 (MvPolynomial (Fin N) ℝ) col1 col0 i (π i)) =
      if (i : ℕ) ≤ (π i : ℕ) + 1 then 1 else 0 := by
    intro i
    rw [jacobiTrudi, Matrix.of_apply, eval_hInt (M := 4)]
    refine if_congr ?_ rfl rfl
    simp only [col1, col0]
    omega
  simp only [h1]
  by_cases h : Hess π
  · rw [ite_eq_left h, C_1]
    exact Finset.prod_eq_one fun i _ => ite_eq_left (h i)
  · rw [ite_eq_right h, C_0]
    unfold Hess at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (not_le.mpr hi))

/-- The partition `(5)`. -/
def p5 : Nat.Partition 5 := ⟨([5] : List ℕ), by decide, by decide⟩
/-- The partition `(4,1)`. -/
def p41 : Nat.Partition 5 := ⟨([4, 1] : List ℕ), by decide, by decide⟩
/-- The partition `(3,2)`. -/
def p32 : Nat.Partition 5 := ⟨([3, 2] : List ℕ), by decide, by decide⟩
/-- The partition `(3,1,1)`. -/
def p311 : Nat.Partition 5 := ⟨([3, 1, 1] : List ℕ), by decide, by decide⟩

theorem part_p5 (i) : part p5 i = [5].getD i 0 := part_eq _ _ rfl (by decide) i
theorem part_p41 (i) : part p41 i = [4, 1].getD i 0 := part_eq _ _ rfl (by decide) i
theorem part_p32 (i) : part p32 i = [3, 2].getD i 0 := part_eq _ _ rfl (by decide) i
theorem part_p311 (i) : part p311 i = [3, 1, 1].getD i 0 := part_eq _ _ rfl (by decide) i

theorem sum_part {n : ℕ} (ν : n.Partition) : ∑ i ∈ Finset.range n, part ν i = n := by
  rw [← sum_part_lt, Finset.filter_true_of_mem]
  · exact YoungDiagram.card_ofPartition ν
  · intro c hc
    by_contra h
    have h1 := part_eq_zero ν c.1 (not_lt.mp h)
    have h2 := YoungDiagram.mem_iff_lt_rowLen.mp (show (c.1, c.2) ∈ YoungDiagram.ofPartition ν from hc)
    unfold part at h1
    omega

theorem part_anti {n : ℕ} (ν : n.Partition) (i : ℕ) : part ν (i + 1) ≤ part ν i :=
  YoungDiagram.rowLen_anti _ _ _ (Nat.le_succ i)

/-- The partitions of `5` with largest part at least `3`. -/
theorem big_part (ν : Nat.Partition 5) (h : 3 ≤ part ν 0) :
    ν = p5 ∨ ν = p41 ∨ ν = p32 ∨ ν = p311 := by
  have hs := sum_part ν
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
  have a0 := part_anti ν 0
  have a1 := part_anti ν 1
  have a2 := part_anti ν 2
  have a3 := part_anti ν 3
  simp only [zero_add, Nat.reduceAdd] at *
  have key : ∀ ρ : Nat.Partition 5, part ν 0 = part ρ 0 → part ν 1 = part ρ 1 →
      part ν 2 = part ρ 2 → part ν 3 = part ρ 3 → part ν 4 = part ρ 4 → ν = ρ := by
    intro ρ h0 h1 h2 h3 h4
    refine part_injective ν ρ fun i => ?_
    rcases i with _ | _ | _ | _ | _ | i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · rw [part_eq_zero ν _ (by omega), part_eq_zero ρ _ (by omega)]
  have hc : (part ν 0 = 5 ∧ part ν 1 = 0 ∧ part ν 2 = 0 ∧ part ν 3 = 0 ∧ part ν 4 = 0) ∨
      (part ν 0 = 4 ∧ part ν 1 = 1 ∧ part ν 2 = 0 ∧ part ν 3 = 0 ∧ part ν 4 = 0) ∨
      (part ν 0 = 3 ∧ part ν 1 = 2 ∧ part ν 2 = 0 ∧ part ν 3 = 0 ∧ part ν 4 = 0) ∨
      (part ν 0 = 3 ∧ part ν 1 = 1 ∧ part ν 2 = 1 ∧ part ν 3 = 0 ∧ part ν 4 = 0) := by omega
  rcases hc with ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ |
    ⟨h0, h1, h2, h3, h4⟩
  · exact Or.inl (key _ (by simp [h0, part_p5]) (by simp [h1, part_p5]) (by simp [h2, part_p5])
      (by simp [h3, part_p5]) (by simp [h4, part_p5]))
  · exact Or.inr (Or.inl (key _ (by simp [h0, part_p41]) (by simp [h1, part_p41])
      (by simp [h2, part_p41]) (by simp [h3, part_p41]) (by simp [h4, part_p41])))
  · exact Or.inr (Or.inr (Or.inl (key _ (by simp [h0, part_p32]) (by simp [h1, part_p32])
      (by simp [h2, part_p32]) (by simp [h3, part_p32]) (by simp [h4, part_p32]))))
  · exact Or.inr (Or.inr (Or.inr (key _ (by simp [h0, part_p311]) (by simp [h1, part_p311])
      (by simp [h2, part_p311]) (by simp [h3, part_p311]) (by simp [h4, part_p311]))))

theorem dom0 (ν μ : Nat.Partition 5) (h : kostka ν μ ≠ 0) : part μ 0 ≤ part ν 0 := by
  simpa using kostka_dominance ν μ h 1
theorem dom1 (ν μ : Nat.Partition 5) (h : kostka ν μ ≠ 0) :
    part μ 0 + part μ 1 ≤ part ν 0 + part ν 1 := by
  simpa [Finset.sum_range_succ] using kostka_dominance ν μ h 2

theorem K0 (ν μ : Nat.Partition 5) (h : part ν 0 < part μ 0 ∨ part ν 0 + part ν 1 < part μ 0 + part μ 1) :
    kostka ν μ = 0 := by
  by_contra h'
  have := dom0 ν μ h'
  have := dom1 ν μ h'
  omega

/-- Sums over partitions of `5` weighted by Kostka numbers `K_{ν,μ}` with `μ_1 ≥ 3`. -/
theorem sum_big (f : Nat.Partition 5 → ℝ) (μ : Nat.Partition 5) (hμ : 3 ≤ part μ 0) :
    ∑ ν, (kostka ν μ : ℝ) * f ν = kostka p5 μ * f p5 + kostka p41 μ * f p41 +
      kostka p32 μ * f p32 + kostka p311 μ * f p311 := by
  have h1 : ∑ ν, (kostka ν μ : ℝ) * f ν =
      ∑ ν ∈ ({p5, p41, p32, p311} : Finset (Nat.Partition 5)), (kostka ν μ : ℝ) * f ν := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun ν _ hν => ?_).symm
    have : kostka ν μ = 0 := by
      by_contra h
      have := big_part ν (hμ.trans (dom0 ν μ h))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hν
      exact hν this
    rw [this]; simp
  rw [h1, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- The number `∑_π χ^ν(π)` over the permutations with `π(i) ≥ i - 1`. -/
noncomputable def Iν (ν : Nat.Partition 5) : ℝ := ∑ π : S5, character ν π * if Hess π then 1 else 0

theorem sum_p5 : ∑ ν, (kostka ν p5 : ℝ) * Iν ν = 16 := by
  rw [sum_big _ _ (by simp [part_p5]), K_5_5 p5 p5 rfl rfl, K0 p41 p5 (by simp [part_p5, part_p41]),
    K0 p32 p5 (by simp [part_p5, part_p32]), K0 p311 p5 (by simp [part_p5, part_p311]),
    Iν, I5 p5 rfl]
  norm_num

theorem sum_p41 : ∑ ν, (kostka ν p41 : ℝ) * Iν ν = 28 := by
  rw [sum_big _ _ (by simp [part_p41]), K_5_41 p5 p41 rfl rfl, K_41_41 p41 p41 rfl rfl,
    K0 p32 p41 (by simp [part_p41, part_p32]), K0 p311 p41 (by simp [part_p41, part_p311]),
    Iν, I5 p5 rfl, Iν, I41 p41 rfl]
  norm_num

theorem sum_p32 : ∑ ν, (kostka ν p32 : ℝ) * Iν ν = 37 := by
  rw [sum_big _ _ (by simp [part_p32]), K_5_32 p5 p32 rfl rfl, K_41_32 p41 p32 rfl rfl,
    K_32_32 p32 p32 rfl rfl, K0 p311 p32 (by simp [part_p32, part_p311]),
    Iν, I5 p5 rfl, Iν, I41 p41 rfl, Iν, I32 p32 rfl]
  norm_num

theorem sum_p311 : ∑ ν, (kostka ν p311 : ℝ) * Iν ν = 50 := by
  rw [sum_big _ _ (by simp [part_p311]), K_5_311 p5 p311 rfl rfl, K_41_311 p41 p311 rfl rfl,
    K_32_311 p32 p311 rfl rfl, K_311_311 p311 p311 rfl rfl,
    Iν, I5 p5 rfl, Iν, I41 p41 rfl, Iν, I32 p32 rfl, Iν, I311 p311 rfl]
  norm_num

set_option maxHeartbeats 1600000 in
/-- For any E-family of the column, `E^{(5)} = ∑_ν (∑_π χ^ν(π)) s_ν(y)`. -/
theorem E_p5 (E : Nat.Partition 5 → MvPolynomial (Fin N) ℝ)
    (hE : stanleyStembridgeF 5 N col1 col0 = ∑ θ, C (E θ) * schur 5 (MvPolynomial (Fin N) ℝ) θ) :
    E p5 = ∑ ν : Nat.Partition 5, schur N ℝ ν * C (Iν ν) := by
  have h1 := F_eval (N := N)
  rw [eval_one_zero (M := 4) _ F_hom, hE, coeff_sum] at h1
  have hd : (Finsupp.single (0 : Fin 5) 5).degree = 5 := Finsupp.degree_single _ _
  have ht : typ (Finsupp.single (0 : Fin 5) 5) hd = p5 := by
    ext1
    change (Finsupp.toMultiset (Finsupp.single (0 : Fin 5) 5)).dedup.map
      (fun a => (Finsupp.toMultiset (Finsupp.single (0 : Fin 5) 5)).count a) = _
    rw [Finsupp.toMultiset_single]
    decide
  simp only [coeff_C_mul, coeff_schur _ _ hd, ht] at h1
  rw [Finset.sum_eq_single p5, K_5_5 p5 p5 rfl rfl] at h1
  · rw [Nat.cast_one, mul_one] at h1
    exact h1
  · intro θ _ hne
    have : kostka θ p5 = 0 := by
      by_contra h
      have h2 := dom0 θ p5 h
      rw [part_p5] at h2
      have h3 : 5 ≤ part θ 0 := by simpa using h2
      rcases big_part θ (by omega) with rfl | rfl | rfl | rfl
      · exact hne rfl
      · rw [part_p41] at h3; simp at h3
      · rw [part_p32] at h3; simp at h3
      · rw [part_p311] at h3; simp at h3
    rw [this]; simp
  · simp

end Column

