/-! ### The Schur polynomials of the hooks -/

lemma mem_hook {a b i j : ℕ} : (i, j) ∈ hook a b ↔ i ≤ b ∧ j ≤ a ∧ (i = 0 ∨ j = 0) := by
  rw [← YoungDiagram.mem_cells]
  simp only [hook, mem_filter, mem_product, mem_range]
  omega

/-- The boxes of a hook, read along the arm and then down the leg. -/
def boxEquiv (a b : ℕ) : Fin (a + 1 + b) ≃ (hook a b).cells where
  toFun i := ⟨if (i : ℕ) ≤ a then (0, (i : ℕ)) else ((i : ℕ) - a, 0), by
    rw [YoungDiagram.mem_cells]
    have := i.2
    split_ifs <;> rw [mem_hook] <;> omega⟩
  invFun c := ⟨if c.1.1 = 0 then c.1.2 else a + c.1.1, by
    have : c.1.1 ≤ b ∧ c.1.2 ≤ a ∧ (c.1.1 = 0 ∨ c.1.2 = 0) :=
      mem_hook.mp ((YoungDiagram.mem_cells _).mp c.2)
    split_ifs <;> omega⟩
  left_inv i := by
    ext
    by_cases h : (i : ℕ) ≤ a
    · simp [h]
    · simp only [h, ite_false]
      rw [ite_eq_right (by omega)]
      omega
  right_inv c := by
    obtain ⟨⟨i, j⟩, hc⟩ := c
    have := mem_hook.mp ((YoungDiagram.mem_cells _).mp hc)
    apply Subtype.ext
    by_cases h : i = 0
    · subst h
      simp [this.2.1]
    · have hj : j = 0 := by omega
      subst hj
      simp [h]

lemma isSemistandard_iff {a b : ℕ} (T : (hook a b).cells → Fin 4) :
    IsSemistandard T ↔ okB a b (List.ofFn fun i => T (boxEquiv a b i)) = true := by
  have hg : ∀ i (hi : i < a + 1 + b),
      ((List.ofFn fun i => T (boxEquiv a b i)).getD i 0) = T (boxEquiv a b ⟨i, hi⟩) := by
    intro i hi
    simp [List.getD_eq_getElem?_getD, hi]
  have hv : ∀ i : Fin (a + 1 + b), (boxEquiv a b i).1 =
      if (i : ℕ) ≤ a then (0, (i : ℕ)) else ((i : ℕ) - a, 0) := fun i => rfl
  rw [okB_iff]
  constructor
  · rintro ⟨h1, h2⟩ i hi j hj hij
    rw [hg i hi, hg j hj]
    refine ⟨fun hja => ?_, fun hia haj => ?_⟩
    · have hia : i ≤ a := by omega
      exact h1 _ _ (by simp [hv, hja, hia]) (by simp [hv, hja, hia, hij])
    · have haj' : ¬ j ≤ a := by omega
      rcases hia with rfl | hia
      · exact h2 _ _ (by simp [hv, haj']) (by simp [hv, haj', haj])
      · have hia' : ¬ i ≤ a := by omega
        exact h2 _ _ (by simp [hv, haj', hia']) (by simp [hv, haj', hia']; omega)
  · intro h
    have key : ∀ i j : Fin (a + 1 + b), (i : ℕ) < j →
        (((j : ℕ) ≤ a → T (boxEquiv a b i) ≤ T (boxEquiv a b j)) ∧
        (((i : ℕ) = 0 ∨ a < i) → a < j → T (boxEquiv a b i) < T (boxEquiv a b j))) := by
      intro i j hij
      have := h i i.2 j j.2 hij
      rwa [hg i i.2, hg j j.2] at this
    refine ⟨fun c d => ?_, fun c d => ?_⟩
    · obtain ⟨i, rfl⟩ := (boxEquiv a b).surjective c
      obtain ⟨j, rfl⟩ := (boxEquiv a b).surjective d
      intro h1 h2
      rw [hv, hv] at h1 h2
      by_cases hi : (i : ℕ) ≤ a <;> by_cases hj : (j : ℕ) ≤ a <;> simp [hi, hj] at h1 h2
      · exact (key i j h2).1 hj
      · omega
    · obtain ⟨i, rfl⟩ := (boxEquiv a b).surjective c
      obtain ⟨j, rfl⟩ := (boxEquiv a b).surjective d
      intro h1 h2
      rw [hv, hv] at h1 h2
      by_cases hi : (i : ℕ) ≤ a <;> by_cases hj : (j : ℕ) ≤ a <;> simp [hi, hj] at h1 h2
      · exact (key i j (by omega)).2 (Or.inl (by simp [h1])) (by omega)
      · exact (key i j (by omega)).2 (Or.inr (by omega)) (by omega)

lemma term_one {m : ℕ} (R : Type*) [CommRing R] (w : List (Fin m)) :
    term R (1, w) = (w.map X).prod := by
  induction w with
  | nil => simp [term]
  | cons i w ih =>
    have h : term R (1, i :: w) = term R ((1 : ℤ), [i]) * term R (1, w) := by
      rw [← term_mul]; simp
    rw [h, ih, List.map_cons, List.prod_cons]
    congr 1
    simp [term, X]

lemma sum_map_flatMap {M α β : Type*} [AddCommMonoid M] (L : List α) (g : α → List β) (F : β → M) :
    ((L.flatMap g).map F).sum = (L.map fun i => ((g i).map F).sum).sum := by
  induction L with
  | nil => simp
  | cons i L ih => simp [ih]

lemma sum_seqs {M : Type*} [AddCommMonoid M] (n m : ℕ) (F : List (Fin n) → M) :
    ∑ t : Fin m → Fin n, F (List.ofFn t) = ((seqs n m).map F).sum := by
  induction m generalizing F with
  | zero => simp [seqs]
  | succ m ih =>
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Fin n).sum_comp, Fintype.sum_prod_type]
    rw [seqs, sum_map_flatMap]
    rw [← List.sum_ofFn, List.ofFn_eq_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    rw [List.map_map, Function.comp_def, ← ih fun w => F (i :: w)]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [Fin.consEquiv, List.ofFn_succ]

lemma schurPoly_hook (a b : ℕ) :
    schurPoly 4 (hook a b) = poly ℝ (((seqs 4 (a + 1 + b)).filter (okB a b)).map fun w => (1, w)) := by
  classical
  have h1 : schurPoly 4 (hook a b) = ∑ t : Fin (a + 1 + b) → Fin 4,
      (fun w => if okB a b w = true then term ℝ (1, w) else 0) (List.ofFn t) := by
    rw [schurPoly, Finset.sum_filter]
    refine Fintype.sum_equiv ((boxEquiv a b).symm.arrowCongr (Equiv.refl _)) _ _ fun T => ?_
    have h2 : ((boxEquiv a b).symm.arrowCongr (Equiv.refl _)) T = fun i => T (boxEquiv a b i) := by
      ext i; simp
    rw [h2]
    simp only [isSemistandard_iff, term_one]
    split_ifs
    · rw [List.map_ofFn, List.prod_ofFn, ← (boxEquiv a b).prod_comp]
      rfl
    · rfl
  rw [h1, sum_seqs 4 (a + 1 + b) (fun w => if okB a b w = true then term ℝ (1, w) else 0), poly,
    List.map_map]
  induction seqs 4 (a + 1 + b) with
  | nil => rfl
  | cons w L ih =>
    by_cases h : okB a b w = true <;> simp [h, ih] at ih ⊢

/-! ### The character of `S_3` indexed by `(2,1)` -/

lemma rowLen_eq {μ : YoungDiagram} {i r : ℕ} (h : ∀ j, (i, j) ∈ μ ↔ j < r) : μ.rowLen i = r := by
  have h1 := h r
  have h2 := h (μ.rowLen i)
  rw [YoungDiagram.mem_iff_lt_rowLen] at h1 h2
  omega

lemma colLen_eq {μ : YoungDiagram} {j r : ℕ} (h : ∀ i, (i, j) ∈ μ ↔ i < r) : μ.colLen j = r := by
  have h1 := h r
  have h2 := h (μ.colLen j)
  rw [YoungDiagram.mem_iff_lt_colLen] at h1 h2
  omega

/-- `x_i - x_j`. -/
def diffL (i j : Fin 3) : List (ℤ × List (Fin 3)) := [(1, [i]), (-1, [j])]

/-- The Vandermonde product in three variables. -/
def vandL : List (ℤ × List (Fin 3)) := mulL (mulL (diffL 0 1) (diffL 0 2)) (diffL 1 2)

/-- The power sum `p_m` in three variables. -/
def psumL (m : ℕ) : List (ℤ × List (Fin 3)) :=
  [(1, List.replicate m 0), (1, List.replicate m 1), (1, List.replicate m 2)]

lemma poly_diffL (i j : Fin 3) : poly ℤ (diffL i j) = X i - X j := by
  have h : term ℤ (-1, [j]) = - term ℤ (1, [j]) := by simp [term]
  simp [poly, diffL, h, term_one, sub_eq_add_neg]

lemma poly_vandL : poly ℤ vandL = ∏ i : Fin 3, ∏ j ∈ Ioi i, (X i - X j) := by
  have h0 : Ioi (0 : Fin 3) = {1, 2} := by decide
  have h1 : Ioi (1 : Fin 3) = {2} := by decide
  have h2 : Ioi (2 : Fin 3) = ∅ := by decide
  simp only [vandL, poly_mul, poly_diffL, Fin.prod_univ_three, h0, h1, h2]
  simp

lemma poly_psumL (m : ℕ) : poly ℤ (psumL m) = psum (Fin 3) ℤ m := by
  simp [poly, psumL, term_one, psum, Fin.sum_univ_three, add_assoc]

lemma character_hook (σ : Equiv.Perm (Fin 3)) (L : List (ℤ × List (Fin 3)))
    (hL : poly ℤ L = (σ.partition.parts.map fun m => psum (Fin 3) ℤ m).prod) :
    character (hook 1 1) σ = coeffL [0, 0, 0, 0, 1, 1] (mulL vandL L) := by
  have he : (Finsupp.equivFunOnFinite.symm fun i : Fin 3 => (hook 1 1).rowLen i + (3 - 1 - i)) =
      Multiset.toFinsupp (([0, 0, 0, 0, 1, 1] : List (Fin 3)) : Multiset (Fin 3)) := by
    have h0 : (hook 1 1).rowLen 0 = 2 := rowLen_eq fun j => by rw [mem_hook]; omega
    have h1 : (hook 1 1).rowLen 1 = 1 := rowLen_eq fun j => by rw [mem_hook]; omega
    have h2 : (hook 1 1).rowLen 2 = 0 := rowLen_eq fun j => by rw [mem_hook]; omega
    ext i
    rw [Multiset.toFinsupp_apply, Multiset.coe_count]
    fin_cases i <;> simp [h0, h1, h2]
  rw [character, he, ← hL, ← poly_vandL, ← poly_mul, coeff_poly]
  simp

/-- The character table of `S_3` in the row `(2,1)`. -/
def chi (σ : Equiv.Perm (Fin 3)) : ℤ :=
  if σ = 1 then 2 else if σ.support.card = 2 then 0 else -1

lemma character_eq (σ : Equiv.Perm (Fin 3)) : character (hook 1 1) σ = chi σ := by
  have h : σ = 1 ∨ σ.support.card = 2 ∨ σ.support.card = 3 := by
    revert σ; decide
  rcases h with rfl | h | h
  · rw [character_hook 1 (mulL (mulL (psumL 1) (psumL 1)) (psumL 1))
      (by simp [poly_mul, poly_psumL, Equiv.Perm.parts_partition, Multiset.replicate_succ, mul_assoc])]
    decide +kernel
  · have hs : σ.IsSwap := Equiv.Perm.card_support_eq_two.mp h
    have hc : σ.cycleType = {2} := by
      rw [hs.isCycle.cycleType, h]
    rw [character_hook σ (mulL (psumL 2) (psumL 1))
      (by simp [poly_mul, poly_psumL, Equiv.Perm.parts_partition, hc, h])]
    have h1 : σ ≠ 1 := by rintro rfl; simp at h
    rw [chi, ite_eq_right h1, ite_eq_left h]
    decide +kernel
  · have hc : σ.cycleType = {3} := (card_support_eq_three_iff.mp h).cycleType
    rw [character_hook σ (psumL 3) (by simp [poly_psumL, Equiv.Perm.parts_partition, hc, h])]
    have h1 : σ ≠ 1 := by rintro rfl; simp at h
    rw [chi, ite_eq_right h1, ite_eq_right (by omega)]
    decide +kernel

/-! ### The counterexample -/

/-- The partition `(3,3,3,3)`. -/
def lam0 : YoungDiagram := YoungDiagram.ofRowLens [3, 3, 3, 3] (by decide)

lemma mem_lam0 {i j : ℕ} : (i, j) ∈ lam0 ↔ i < 4 ∧ j < 3 := by
  rw [lam0, YoungDiagram.mem_ofRowLens]
  constructor
  · rintro ⟨h, h2⟩
    have hi : i < 4 := h
    refine ⟨hi, ?_⟩
    interval_cases i <;> simpa using h2
  · rintro ⟨hi, hj⟩
    refine ⟨hi, ?_⟩
    interval_cases i <;> simpa using hj

lemma arm_lam0 (i : Fin 3) : arm lam0 i = 2 - i := by
  have : lam0.rowLen i = 3 := rowLen_eq fun j => by rw [mem_lam0]; omega
  rw [arm, this]; omega

lemma leg_lam0 (i : Fin 3) : leg lam0 i = 3 - i := by
  have : lam0.colLen i = 4 := colLen_eq fun j => by rw [mem_lam0]; omega
  rw [leg, this]; omega

/-- The entries of the Giambelli matrix of `(3,3,3,3)` in four variables, as lists of words. -/
def entryL (i j : Fin 3) : List (ℤ × List (Fin 4)) :=
  (![![L23, L22, L21], ![L13, L12, L11], ![L03, L02, L01]] i j).map fun w => (1, w)

lemma giambelli_eq (i j : Fin 3) : giambelli 4 lam0 3 i j = poly ℝ (entryL i j) := by
  rw [giambelli, Matrix.of_apply, arm_lam0, leg_lam0, schurPoly_hook]
  fin_cases i <;> fin_cases j <;>
    simp [entryL, L01_eq, L02_eq, L03_eq, L11_eq, L12_eq, L13_eq, L21_eq, L22_eq, L23_eq]

/-- The coefficient of the monomial of the word `w` in `Imm_(2,1) G_(3,3,3,3)`. -/
def immCoeff (w : List (Fin 4)) : ℤ :=
  ∑ σ : Equiv.Perm (Fin 3), chi σ *
    coeffL w (mulL (mulL (entryL 0 (σ 0)) (entryL 1 (σ 1))) (entryL 2 (σ 2)))

lemma coeff_immanant (w : List (Fin 4)) :
    (immanant (hook 1 1) (giambelli 4 lam0 3)).coeff (Multiset.toFinsupp (w : Multiset (Fin 4))) =
      (immCoeff w : ℝ) := by
  rw [immanant, coeff_sum, immCoeff, Int.cast_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fin.prod_univ_three, giambelli_eq, giambelli_eq, giambelli_eq, ← poly_mul, ← poly_mul,
    character_eq]
  have : ((chi σ : ℤ) : MvPolynomial (Fin 4) ℝ) = C (chi σ : ℝ) := by simp
  rw [this, coeff_C_mul, coeff_poly, Int.cast_mul]

/-- The table of the coefficients needed, as a Boolean test. -/
def tableOK : Bool :=
  (List.finRange 4).all fun i => (List.finRange 4).all fun j =>
    immCoeff (i :: j :: [0, 0, 0, 0, 1, 1, 1, 2, 2, 3]) ==
      ![![0, 0, 2, 3], ![0, 0, 3, 6], ![2, 3, 3, 16], ![3, 6, 16, 16]] i j

lemma tableOK_eq : tableOK = true := by decide +kernel

lemma immCoeff_table (i j : Fin 4) :
    immCoeff (i :: j :: [0, 0, 0, 0, 1, 1, 1, 2, 2, 3]) =
      ![![0, 0, 2, 3], ![0, 0, 3, 6], ![2, 3, 3, 16], ![3, 6, 16, 16]] i j := by
  have h := tableOK_eq
  simp only [tableOK, List.all_eq_true, beq_iff_eq] at h
  exact h i (List.mem_finRange i) j (List.mem_finRange j)

lemma coeff_immanant_n {n : ℕ} {ι : Fin 4 → Fin n} (hι : StrictMono ι) (w : List (Fin 4)) :
    (immanant (hook 1 1) (giambelli n lam0 3)).coeff
      (Multiset.toFinsupp ((w.map ι : List (Fin n)) : Multiset (Fin n))) = (immCoeff w : ℝ) := by
  rw [← coeff_immanant, ← killCompl_immanant hι, coeff_killCompl]
  congr 1
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons, ← Multiset.cons_coe, ← Multiset.cons_coe, ← Multiset.singleton_add,
      ← Multiset.singleton_add, map_add, map_add, Finsupp.mapDomain_add, ih]
    simp

/-- In every number `n ≥ 4` of variables, `N(Imm_(2,1) G_(3,3,3,3))` is not Lorentzian. -/
theorem not_isLorentzian {n : ℕ} (hn : 4 ≤ n) :
    ¬ IsLorentzian (normalization (immanant (hook 1 1) (giambelli n lam0 3))) := by
  rintro ⟨d, hd, -, -, hq⟩
  set f := immanant (hook 1 1) (giambelli n lam0 3) with hf
  let ι : Fin 4 → Fin n := Fin.castLE hn
  have hι : StrictMono ι := Fin.strictMono_castLE hn
  let l : List (Fin 4) := [0, 0, 0, 0, 1, 1, 1, 2, 2, 3]
  have hH : ∀ i j, hessian (iterDeriv (l.map ι) (normalization f)) (ι i) (ι j) =
      (!![0, 0, 2, 3; 0, 0, 3, 6; 2, 3, 3, 16; 3, 6, 16, 16] : Matrix (Fin 4) (Fin 4) ℝ) i j := by
    intro i j
    have h1 := coeff_immanant_n hι (i :: j :: l)
    rw [immCoeff_table] at h1
    rw [hessian_iterDeriv]
    refine h1.trans ?_
    fin_cases i <;> fin_cases j <;> simp
  have hd12 : 12 = d := by
    have h1 : f.coeff (Multiset.toFinsupp (((2 :: 2 :: l).map ι : List (Fin n)) : Multiset (Fin n))) = 3 := by
      rw [hf, coeff_immanant_n hι, immCoeff_table]; simp
    have h2 : (normalization f).coeff
        (Multiset.toFinsupp (((2 :: 2 :: l).map ι : List (Fin n)) : Multiset (Fin n))) ≠ 0 := by
      rw [coeff_normalization, h1]
      exact div_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr fun j _ => by positivity)
    have h3 := hd h2
    rw [Finsupp.weight_apply, Finsupp.sum] at h3
    rw [← h3]
    have h4 := Multiset.toFinsupp_sum_eq (((2 :: 2 :: l).map ι : List (Fin n)) : Multiset (Fin n))
    rw [Finsupp.sum] at h4
    simpa [l] using h4.symm
  exact two_positive (hessian_isHermitian f _) hι.injective hH (hq (l.map ι) (by simp [l, ← hd12]))

lemma hasRank_lam0 : HasRank lam0 3 := by
  refine ⟨by norm_num, ?_, ?_⟩ <;> rw [mem_lam0] <;> omega

/-- Conjecture 5.4 of arXiv:2604.06615 is false. -/
theorem solution : ¬ Statement := fun h =>
  not_isLorentzian le_rfl (h 3 (by norm_num) lam0 hasRank_lam0 (hook 1 1) (by decide) 4)

end Swarm
