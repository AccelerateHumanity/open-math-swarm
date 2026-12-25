
section finite

open Classical in
/-- A finite family contains a basis of its span. -/
lemma exists_basis {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W] [Fintype ι]
    (v : ι → W) : ∃ J : Finset ι, LinearIndependent K (fun j : J => v j) ∧
      (∀ i, ∃ a : ι → K, v i = ∑ j ∈ J, a j • v j) ∧
      J.card = Module.finrank K (Submodule.span K (Set.range v)) := by
  obtain ⟨b, -, -, h2, h3⟩ := exists_linearIndepOn_extension (K := K) (v := v) (s := ∅)
    (t := Set.univ) (linearIndepOn_empty K v) (Set.empty_subset _)
  obtain ⟨J, rfl⟩ : ∃ J : Finset ι, (J : Set ι) = b := ⟨b.toFinset, by simp⟩
  have h3' : LinearIndependent K (fun j : J => v j) := h3
  refine ⟨J, h3', fun i => ?_, ?_⟩
  · have := h2 ⟨i, trivial, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun K).mp this
    refine ⟨fun j => if h : j ∈ J then c ⟨j, h⟩ else 0, ?_⟩
    rw [← hc, ← Finset.sum_coe_sort J]
    exact Finset.sum_congr rfl fun j _ => by simp
  · have e : Submodule.span K (Set.range v) = Submodule.span K (Set.range fun j : J => v j) := by
      have r : Set.range (fun j : J => v j) = v '' (J : Set ι) := by
        ext x; simp
      rw [r]
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (Set.image_subset_range _ _))
      rintro _ ⟨i, rfl⟩
      exact h2 ⟨i, trivial, rfl⟩
    rw [e, finrank_span_eq_card h3', Fintype.card_coe]

variable {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K]

omit [Fintype V] [DecidableEq V] in
/-- A matrix is determined by a spanning set of rows and a spanning set of columns. -/
lemma eq_of_rows_cols (C C' : Matrix V V K) (I J : Finset V)
    (hI : ∀ u, ∃ a : V → K, C u = ∑ i ∈ I, a i • C i)
    (hI' : ∀ u, ∃ a : V → K, C' u = ∑ i ∈ I, a i • C' i)
    (hJ : ∀ v, ∃ b : V → K, Cᵀ v = ∑ j ∈ J, b j • Cᵀ j)
    (h1 : ∀ i ∈ I, ∀ v, C i v = C' i v) (h2 : ∀ u, ∀ j ∈ J, C u j = C' u j) : C = C' := by
  ext u v
  obtain ⟨a, ha⟩ := hI u
  obtain ⟨a', ha'⟩ := hI' u
  obtain ⟨b, hb⟩ := hJ v
  have ha : ∀ w, C u w = ∑ i ∈ I, a i * C i w := fun w => by
    simpa using congrFun ha w
  have ha' : ∀ w, C' u w = ∑ i ∈ I, a' i * C i w := fun w => by
    have := congrFun ha' w
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this]
    exact Finset.sum_congr rfl fun i hi => by rw [h1 i hi]
  have hb : ∀ w, C w v = ∑ j ∈ J, b j * C w j := fun w => by
    simpa using congrFun hb w
  have key : ∀ c : V → K, ∑ i ∈ I, c i * C i v = ∑ j ∈ J, b j * ∑ i ∈ I, c i * C i j := by
    intro c
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [ha, ha', key, key]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← ha, ← ha', h2 u j hj]

variable [Fintype K]

open Classical in
/-- Matrices supported on `F` whose rows are spanned by the rows in `I` and whose columns are
spanned by the columns in `J`. -/
noncomputable def Cfam (K : Type*) [Field K] [Fintype K] (F : SimpleGraph V) (I J : Finset V) :
    Finset (Matrix V V K) :=
  Finset.univ.filter fun C => (∀ u v, ¬ F.Adj u v → C u v = 0) ∧
    (∀ u, ∃ a : V → K, C u = ∑ i ∈ I, a i • C i) ∧
    (∀ v, ∃ b : V → K, Cᵀ v = ∑ j ∈ J, b j • Cᵀ j)

/-- The arcs of `F` leaving `I` or entering `J`. -/
def arcs (F : SimpleGraph V) [DecidableRel F.Adj] (I J : Finset V) : Finset (V × V) :=
  Finset.univ.filter fun e => F.Adj e.1 e.2 ∧ (e.1 ∈ I ∨ e.2 ∈ J)

lemma card_Cfam_le (F : SimpleGraph V) [DecidableRel F.Adj] (I J : Finset V) :
    (Cfam K F I J).card ≤ Fintype.card K ^ (arcs F I J).card := by
  classical
  have : Fintype.card K ^ (arcs F I J).card
      = (Finset.univ : Finset (arcs F I J → K)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
  rw [this]
  refine Finset.card_le_card_of_injOn (fun C e => C e.1.1 e.1.2) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
  intro C hC C' hC' h
  simp only [Cfam, Finset.coe_filter, Finset.mem_univ, true_and] at hC hC'
  obtain ⟨s, i, j⟩ := hC
  obtain ⟨s', i', j'⟩ := hC'
  have k : ∀ u v, (u ∈ I ∨ v ∈ J) → C u v = C' u v := by
    intro u v huv
    by_cases hA : F.Adj u v
    · exact congrFun h ⟨(u, v), by simp [arcs, hA, huv]⟩
    · rw [s u v hA, s' u v hA]
  exact eq_of_rows_cols C C' I J i i' j (fun u hu v => k u v (Or.inl hu))
    (fun u v hv => k u v (Or.inr hv))

lemma card_arcs_le (F : SimpleGraph V) [DecidableRel F.Adj] (I J : Finset V) :
    (arcs F I J).card ≤ (I.card + J.card) * F.maxDegree := by
  have aux : ∀ I : Finset V, (I.sigma fun u => F.neighborFinset u).card ≤ I.card * F.maxDegree := by
    intro I
    rw [Finset.card_sigma]
    refine (Finset.sum_le_card_nsmul _ _ F.maxDegree fun u _ => ?_).trans (by simp)
    simpa using F.degree_le_maxDegree u
  have h : arcs F I J ⊆ ((I.sigma fun u => F.neighborFinset u).image fun x => (x.1, x.2)) ∪
      ((J.sigma fun u => F.neighborFinset u).image fun x => (x.2, x.1)) := by
    rintro ⟨u, v⟩ h
    simp only [arcs, Finset.mem_filter, Finset.mem_univ, true_and] at h
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_sigma, SimpleGraph.mem_neighborFinset]
    rcases h.2 with hu | hv
    · exact Or.inl ⟨⟨u, v⟩, ⟨hu, h.1⟩, rfl⟩
    · exact Or.inr ⟨⟨v, u⟩, ⟨hv, h.1.symm⟩, rfl⟩
  calc _ ≤ _ := Finset.card_le_card h
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ I.card * F.maxDegree + J.card * F.maxDegree :=
      add_le_add (Finset.card_image_le.trans (aux I)) (Finset.card_image_le.trans (aux J))
    _ = _ := by ring

lemma card_arcs_le' (F : SimpleGraph V) [DecidableRel F.Adj] (I J : Finset V) :
    (arcs F I J).card ≤ Fintype.card V * F.maxDegree := by
  have h : arcs F I J ⊆ arcs F Finset.univ ∅ := by
    intro e he
    simp only [arcs, Finset.mem_filter] at he ⊢
    simp [he.2.1]
  refine (Finset.card_le_card h).trans ((card_arcs_le F _ _).trans ?_)
  simp

open Classical in
lemma card_ker {ι : Type*} [Fintype ι] (M : Matrix ι V K) :
    Fintype.card (LinearMap.ker M.mulVecLin) = Fintype.card K ^ (Fintype.card V - M.rank) := by
  rw [Module.card_eq_pow_finrank (K := K)]
  congr 1
  have := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at this
  unfold Matrix.rank
  omega

variable {m : ℕ}

open Classical in
/-- `Y` such that the rows of `Y C` are spanned by those in `J`. -/
noncomputable def Yset (m : ℕ) (C : Matrix V V K) (J : Finset (Fin m)) :
    Finset (Matrix (Fin m) V K) :=
  Finset.univ.filter fun Y => ∀ i, ∃ a : Fin m → K, Y i ᵥ* C = ∑ j ∈ J, a j • (Y j ᵥ* C)

lemma card_Yset_le (C : Matrix V V K) (J : Finset (Fin m)) :
    (Yset m C J).card ≤ Fintype.card K ^
      (Fintype.card V * J.card + (J.card + (Fintype.card V - C.rank)) * (m - J.card)) := by
  classical
  let N := LinearMap.ker (Cᵀ.mulVecLin)
  let g : (J → V → K) × ({i // i ∉ J} → (J → K) × N) → Matrix (Fin m) V K := fun x i =>
    if h : i ∈ J then x.1 ⟨i, h⟩ else ∑ j : J, (x.2 ⟨i, h⟩).1 j • x.1 j + ((x.2 ⟨i, h⟩).2 : V → K)
  have hs : Yset m C J ⊆ Finset.univ.image g := by
    intro Y hY
    simp only [Yset, Finset.mem_filter, Finset.mem_univ, true_and] at hY
    choose a ha using hY
    refine Finset.mem_image.mpr ⟨⟨fun j => Y j, fun i => ⟨fun j => a i j,
      ⟨Y i - ∑ j : J, a i j • Y j, ?_⟩⟩⟩, Finset.mem_univ _, ?_⟩
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.sub_vecMul,
        ha i, Matrix.sum_vecMul, sub_eq_zero, ← Finset.sum_coe_sort]
      exact Finset.sum_congr rfl fun j _ => (Matrix.smul_vecMul _ _ _).symm
    · funext i
      by_cases h : i ∈ J
      · simp [g, h]
      · simp only [g, h, dite_false]; abel
  refine (Finset.card_le_card hs).trans (Finset.card_image_le.trans ?_)
  have hN : Fintype.card N = Fintype.card K ^ (Fintype.card V - C.rank) := by
    rw [← Matrix.rank_transpose C]; exact card_ker Cᵀ
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_prod, Fintype.card_fun, hN, Fintype.card_coe]
  have : Fintype.card {i // i ∉ J} = m - J.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  rw [this, ← pow_mul, ← pow_add, ← pow_mul, ← pow_add]

open Classical in
/-- `Z` whose rows are orthogonal to the rows of `Y C` in `J`. -/
noncomputable def Zset (C : Matrix V V K) (J : Finset (Fin m)) (Y : Matrix (Fin m) V K) :
    Finset (Matrix (Fin m) V K) :=
  Finset.univ.filter fun Z => ∀ i, ∀ j ∈ J, (Y j ᵥ* C) ⬝ᵥ Z i = 0

lemma card_Zset_le (C : Matrix V V K) (J : Finset (Fin m)) (Y : Matrix (Fin m) V K)
    (hY : LinearIndependent K fun j : J => Y j ᵥ* C) :
    (Zset C J Y).card ≤ Fintype.card K ^ ((Fintype.card V - J.card) * m) := by
  classical
  let M : Matrix J V K := Matrix.of fun j => Y j ᵥ* C
  have hr : M.rank = J.card := by
    rw [Matrix.rank_eq_finrank_span_row]
    have := finrank_span_eq_card hY
    rw [Fintype.card_coe] at this
    exact this
  let g : (Fin m → LinearMap.ker M.mulVecLin) → Matrix (Fin m) V K := fun x i => (x i : V → K)
  have hs : Zset C J Y ⊆ Finset.univ.image g := by
    intro Z hZ
    simp only [Zset, Finset.mem_filter, Finset.mem_univ, true_and] at hZ
    refine Finset.mem_image.mpr ⟨fun i => ⟨Z i, ?_⟩, Finset.mem_univ _, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext j
    exact hZ i j j.2
  refine (Finset.card_le_card hs).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ, Fintype.card_fun, card_ker, hr, Fintype.card_fin, ← pow_mul]

/-- The numerical inequality behind the union bound. -/
lemma num_bound (n m D e p k : ℕ) (h1 : 4 * D < m) (h2 : n * D < m ^ 2) (hp : 1 ≤ p) (hpn : p ≤ n)
    (hkp : k ≤ p) (hkm : k ≤ m) (he : e ≤ (p + p) * D) (he' : e ≤ n * D) :
    e + (n * k + (k + (n - p)) * (m - k) + (n - k) * m) + 1 ≤ 2 * m * n := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hpn
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hkp
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hkm
  have e1 : k + b + a - (k + b) = a := by omega
  have e2 : k + c - k = c := by omega
  have e3 : k + b + a - k = b + a := by omega
  rw [e1, e2, e3]
  suffices e + 1 ≤ k * k + c * k + c * b by nlinarith
  rcases le_total b (k + 2 * c) with hb | hb
  · have h3 : (k + b) * (k + c) ≤ 2 * (k * k + c * k + c * b) := by
      rcases le_total b k with hbk | hbk
      · nlinarith [Nat.mul_le_mul_right k hbk]
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hbk
        have : t ≤ 2 * c := by omega
        nlinarith [Nat.mul_le_mul_left k this]
    have h4 : (k + b) * (4 * D + 1) ≤ (k + b) * (k + c) := Nat.mul_le_mul_left _ h1
    nlinarith
  · have h3 : (k + c) ^ 2 ≤ k * k + c * k + c * b := by nlinarith [Nat.mul_le_mul_left c hb]
    omega

open Classical in
/-- Pairs `(Y, Z)` for which the rows of `Y C` indexed by `J` are a basis of the row space, and
which satisfy `Y C Zᵀ = 0`. -/
noncomputable def Bset (C : Matrix V V K) (J : Finset (Fin m)) :
    Finset (Matrix (Fin m) V K × Matrix (Fin m) V K) :=
  Finset.univ.filter fun x => x.1 ∈ Yset m C J ∧
    LinearIndependent K (fun j : J => x.1 j ᵥ* C) ∧ x.2 ∈ Zset C J x.1

lemma card_Bset_le (C : Matrix V V K) (J : Finset (Fin m)) :
    (Bset C J).card ≤ Fintype.card K ^
      (Fintype.card V * J.card + (J.card + (Fintype.card V - C.rank)) * (m - J.card)
        + (Fintype.card V - J.card) * m) := by
  classical
  let A := (Yset m C J).filter fun Y => LinearIndependent K (fun j : J => Y j ᵥ* C)
  have h : Bset C J ⊆ (A.sigma fun Y => Zset C J Y).image fun x => (x.1, x.2) := by
    rintro ⟨Y, Z⟩ h
    simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact Finset.mem_image.mpr ⟨⟨Y, Z⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨h.1, h.2.1⟩, h.2.2⟩, rfl⟩
  refine (Finset.card_le_card h).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_sigma]
  refine (Finset.sum_le_card_nsmul _ _ _ fun Y hY =>
    card_Zset_le C J Y (Finset.mem_filter.mp hY).2).trans ?_
  rw [smul_eq_mul, pow_add]
  exact Nat.mul_le_mul_right _ ((Finset.card_le_card (Finset.filter_subset _ _)).trans
    (card_Yset_le C J))

lemma Bset_empty (C : Matrix V V K) (J : Finset (Fin m)) (h : C.rank < J.card) :
    Bset C J = ∅ := by
  classical
  by_contra hne
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  simp only [Bset, Finset.mem_filter] at hx
  have hli := hx.2.2.1
  have := finrank_span_eq_card hli
  rw [Fintype.card_coe] at this
  have h2 : Submodule.span K (Set.range fun j : J => x.1 j ᵥ* C)
      ≤ LinearMap.range Cᵀ.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨x.1 j, by simp [Matrix.mulVec_transpose]⟩
  have h3 := Submodule.finrank_mono h2
  have h4 : Module.finrank K (LinearMap.range Cᵀ.mulVecLin) = C.rank := by
    rw [← Matrix.rank_transpose C]; rfl
  omega

open Classical in
/-- The union of the bad events with given index sets. -/
noncomputable def Uset (K : Type*) [Field K] [Fintype K] (m : ℕ) (F : SimpleGraph V)
    (t : (Finset V × Finset V) × Finset (Fin m)) :
    Finset (Matrix (Fin m) V K × Matrix (Fin m) V K) :=
  if t.1.1.card = t.1.2.card ∧ 1 ≤ t.1.1.card then
    ((Cfam K F t.1.1 t.1.2).filter fun C => C.rank = t.1.1.card).biUnion fun C => Bset C t.2
  else ∅

lemma card_Uset_le (F : SimpleGraph V) [DecidableRel F.Adj] (h1 : 4 * F.maxDegree < m)
    (h2 : Fintype.card V * F.maxDegree < m ^ 2) (t : (Finset V × Finset V) × Finset (Fin m)) :
    (Uset K m F t).card ≤ Fintype.card K ^ (2 * m * Fintype.card V - 1) := by
  classical
  obtain ⟨⟨I, I'⟩, J⟩ := t
  unfold Uset
  split_ifs with h
  · obtain ⟨h, hp⟩ := h
    simp only at h hp ⊢
    have hq : 1 ≤ Fintype.card K := Fintype.card_pos
    by_cases hk : J.card ≤ I.card
    · refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _
        (Fintype.card K ^ (Fintype.card V * J.card + (J.card + (Fintype.card V - I.card)) *
          (m - J.card) + (Fintype.card V - J.card) * m)) fun C hC => ?_).trans ?_)
      · have := card_Bset_le C J
        rwa [(Finset.mem_filter.mp hC).2] at this
      · rw [smul_eq_mul]
        refine (Nat.mul_le_mul_right _ ((Finset.card_le_card (Finset.filter_subset _ _)).trans
          (card_Cfam_le F I I'))).trans ?_
        rw [← pow_add]
        refine Nat.pow_le_pow_right hq ?_
        have a1 := card_arcs_le F I I'
        have a2 := card_arcs_le' F I I'
        rw [← h] at a1
        have := num_bound (Fintype.card V) m F.maxDegree _ I.card J.card h1 h2 hp
          (Finset.card_le_univ I) hk (by simpa using Finset.card_le_univ J) a1 a2
        omega
    · have : (((Cfam K F I I').filter fun C => C.rank = I.card).biUnion fun C => Bset C J) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
        obtain ⟨C, hC, hx⟩ := Finset.mem_biUnion.mp hx
        rw [Bset_empty C J (by rw [(Finset.mem_filter.mp hC).2]; omega)] at hx
        exact absurd hx (Finset.notMem_empty x)
      rw [this]; simp
  · simp

lemma mem_Uset (F : SimpleGraph V) (Y Z : Matrix (Fin m) V K) (h : ¬ Indep F Y Z) :
    ∃ t, (Y, Z) ∈ Uset K m F t := by
  classical
  unfold Indep at h
  push Not at h
  obtain ⟨C, hC, h0, hne⟩ := h
  obtain ⟨I, -, hI, cI⟩ := exists_basis (K := K) (fun u => C u)
  obtain ⟨I', -, hI', cI'⟩ := exists_basis (K := K) (fun u => Cᵀ u)
  obtain ⟨J, lJ, hJ, -⟩ := exists_basis (K := K) (fun j => Y j ᵥ* C)
  have r1 : I.card = C.rank := by rw [cI, Matrix.rank_eq_finrank_span_row]; rfl
  have r2 : I'.card = C.rank := by
    rw [cI', ← Matrix.rank_transpose C, Matrix.rank_eq_finrank_span_row]; rfl
  have r3 : 1 ≤ C.rank := by
    rw [Nat.one_le_iff_ne_zero]
    intro h
    have h' : LinearMap.range C.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h
    have h'' : C.mulVecLin = 0 := LinearMap.range_eq_bot.mp h'
    refine hne ?_
    ext u v
    have := congrFun (LinearMap.congr_fun h'' (Pi.single v 1)) u
    simpa using this
  refine ⟨((I, I'), J), ?_⟩
  unfold Uset
  rw [ite_eq_left ⟨by simp only [r1, r2], by simp only [r1, r3]⟩]
  refine Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨?_, r1.symm⟩, ?_⟩
  · simp only [Cfam, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hC, hI, hI'⟩
  · simp only [Bset, Yset, Zset, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hJ, lJ, fun i j _ => ?_⟩
    have := congrFun (congrFun h0 j) i
    exact this

lemma card_coloop {ι : Type*} [Fintype ι] [DecidableEq ι] (hn : Fintype.card ι < Fintype.card V)
    (u : V) (i : ι) (S : Finset (Matrix ι V K))
    (hS : ∀ X ∈ S, ∃ s : ι → K, s i ≠ 0 ∧ s ᵥ* X = Pi.single u 1) :
    S.card ≤ Fintype.card K ^ (Fintype.card ι * Fintype.card V - 1) := by
  classical
  let g : (ι → K) × ({j // j ≠ i} → V → K) → Matrix ι V K := fun x j =>
    if h : j = i then (x.1 i)⁻¹ • (Pi.single u 1 - ∑ k : {j // j ≠ i}, x.1 k • x.2 k) else x.2 ⟨j, h⟩
  have hs : S ⊆ Finset.univ.image g := by
    intro X hX
    obtain ⟨s, hi, hs⟩ := hS X hX
    refine Finset.mem_image.mpr ⟨⟨s, fun j => X j⟩, Finset.mem_univ _, ?_⟩
    funext j
    by_cases h : j = i
    · subst h
      simp only [g, dite_true]
      rw [inv_smul_eq_iff₀ hi, ← hs, Matrix.vecMul_eq_sum, sub_eq_iff_eq_add]
      rw [← Finset.sum_subtype (Finset.univ.erase j) (p := fun k => k ≠ j) (by simp)
        (fun k => s k • X k)]
      exact (Finset.add_sum_erase _ (fun k => s k • X k) (Finset.mem_univ j)).symm
    · simp [g, h]
  refine (Finset.card_le_card hs).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun]
  have : Fintype.card {j // j ≠ i} = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [this, ← pow_mul, ← pow_add]
  refine Nat.pow_le_pow_right Fintype.card_pos ?_
  have hι : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hι
  rw [ha, Nat.add_sub_cancel_left]
  have : (1 + a) * Fintype.card V = Fintype.card V + Fintype.card V * a := by ring
  omega

/-- Over a large finite field there is a good pair `(Y, Z)`. -/
lemma exists_pair (F : SimpleGraph V) [DecidableRel F.Adj] (h1 : 4 * F.maxDegree < m)
    (h2 : Fintype.card V * F.maxDegree < m ^ 2) (h3 : 2 * m < Fintype.card V)
    (hq : 2 ^ Fintype.card V * 2 ^ Fintype.card V * 2 ^ m + Fintype.card V * (2 * m)
      < Fintype.card K) :
    ∃ Y Z : Matrix (Fin m) V K, Indep F Y Z ∧
      ∀ u : V, ¬ ∃ s : Fin m ⊕ Fin m → K, s ᵥ* (Matrix.fromRows Y Z) = Pi.single u 1 := by
  classical
  by_contra hcon
  push Not at hcon
  let L : V × (Fin m ⊕ Fin m) → Finset (Matrix (Fin m) V K × Matrix (Fin m) V K) := fun x =>
    Finset.univ.filter fun y => ∃ s : Fin m ⊕ Fin m → K, s x.2 ≠ 0 ∧
      s ᵥ* (Matrix.fromRows y.1 y.2) = Pi.single x.1 1
  have hL : ∀ x, (L x).card ≤ Fintype.card K ^ (2 * m * Fintype.card V - 1) := by
    rintro ⟨u, i⟩
    have c := card_coloop (K := K) (V := V) (ι := Fin m ⊕ Fin m) (by simp; omega) u i
      ((L (u, i)).image fun y => Matrix.fromRows y.1 y.2) (by
        intro X hX
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hX
        exact (Finset.mem_filter.mp hy).2)
    rw [Finset.card_image_of_injective _ (by
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      have h := Matrix.fromRows_inj h
      exact Prod.ext h.1 h.2)] at c
    simpa [two_mul] using c
  have cover : (Finset.univ : Finset (Matrix (Fin m) V K × Matrix (Fin m) V K)) ⊆
      (Finset.univ.biUnion (Uset K m F)) ∪ (Finset.univ.biUnion L) := by
    rintro ⟨Y, Z⟩ -
    rw [Finset.mem_union]
    by_cases hI : Indep F Y Z
    · right
      obtain ⟨u, s, hs⟩ := hcon Y Z hI
      have : s ≠ 0 := by
        rintro rfl
        have := congrFun hs u
        simp at this
      obtain ⟨i, hi⟩ := Function.ne_iff.mp this
      exact Finset.mem_biUnion.mpr ⟨(u, i), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hi, hs⟩⟩
    · left
      obtain ⟨t, ht⟩ := mem_Uset F Y Z hI
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, ht⟩
  have c := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have c1 : (Finset.univ.biUnion (Uset K m F)).card ≤
      (2 ^ Fintype.card V * 2 ^ Fintype.card V * 2 ^ m) *
        Fintype.card K ^ (2 * m * Fintype.card V - 1) := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ _ fun t _ =>
      card_Uset_le F h1 h2 t).trans ?_)
    simp
  have c2 : (Finset.univ.biUnion L).card ≤
      (Fintype.card V * (2 * m)) * Fintype.card K ^ (2 * m * Fintype.card V - 1) := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ _ fun t _ => hL t).trans ?_)
    simp [two_mul]
  have tot : (Finset.univ : Finset (Matrix (Fin m) V K × Matrix (Fin m) V K)).card
      = Fintype.card K ^ (2 * m * Fintype.card V) := by
    have : Fintype.card (Matrix (Fin m) V K) = Fintype.card K ^ (Fintype.card V * m) := by
      change Fintype.card (Fin m → V → K) = _
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, pow_mul]
    rw [Finset.card_univ, Fintype.card_prod, this, ← pow_add]
    congr 1; ring
  rw [tot] at c
  have hpos : 1 ≤ 2 * m * Fintype.card V := by
    have : 0 < m := by omega
    have : 0 < Fintype.card V := by omega
    exact Nat.succ_le_of_lt (by positivity)
  have e : Fintype.card K ^ (2 * m * Fintype.card V)
      = Fintype.card K * Fintype.card K ^ (2 * m * Fintype.card V - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hp : 0 < Fintype.card K ^ (2 * m * Fintype.card V - 1) := pow_pos Fintype.card_pos _
  have := Nat.mul_lt_mul_of_pos_right hq hp
  rw [e] at c
  nlinarith

end finite
