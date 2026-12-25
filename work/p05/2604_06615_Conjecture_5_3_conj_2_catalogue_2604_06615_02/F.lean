/-! ### The Hessian -/

section Final

theorem coeff_normalization {N : ℕ} (f : MvPolynomial (Fin N) ℝ) (α : Fin N →₀ ℕ) :
    (normalization f).coeff α = f.coeff α / ∏ i, ((α i).factorial : ℝ) := by
  rw [normalization, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, zero_div]

/-- Derivatives of a normalized polynomial are normalizations of shifted polynomials. -/
theorem coeff_pderiv_shift {N : ℕ} (f g : MvPolynomial (Fin N) ℝ) (γ : Fin N →₀ ℕ)
    (h : ∀ α, g.coeff α = f.coeff (α + γ) / ∏ i, ((α i).factorial : ℝ)) (j : Fin N)
    (α : Fin N →₀ ℕ) : (pderiv j g).coeff α =
      f.coeff (α + (Finsupp.single j 1 + γ)) / ∏ i, ((α i).factorial : ℝ) := by
  rw [coeff_pderiv, h, add_assoc]
  have h1 : ∏ i, (((α + Finsupp.single j 1 : Fin N →₀ ℕ) i).factorial : ℝ) =
      (α j + 1) * ∏ i, ((α i).factorial : ℝ) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun i => ((α i).factorial : ℝ)) (Finset.mem_univ j),
      ← mul_assoc]
    congr 1
    · simp [Nat.factorial_succ]
    · refine Finset.prod_congr rfl fun i hi => ?_
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hi), add_zero]
  have h2 : ∏ i, ((α i).factorial : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (α i).factorial_ne_zero
  have h3 : (α j : ℝ) + 1 ≠ 0 := by positivity
  rw [h1]
  field_simp

theorem hessian_normalization {N : ℕ} (f : MvPolynomial (Fin N) ℝ) (a i j : Fin N) :
    hessian (iterDeriv [a, a, a] (normalization f)) i j =
      f.coeff (Finsupp.single i 1 + (Finsupp.single j 1 + Finsupp.single a 3)) := by
  have h0 : ∀ α, (normalization f).coeff α = f.coeff (α + 0) / ∏ i, ((α i).factorial : ℝ) := by
    intro α; rw [add_zero, coeff_normalization]
  have h := coeff_pderiv_shift f _ _ (coeff_pderiv_shift f _ _ (coeff_pderiv_shift f _ _
    (coeff_pderiv_shift f _ _ (coeff_pderiv_shift f _ _ h0 a) a) a) j) i 0
  have h3 : (Finsupp.single a 3 : Fin N →₀ ℕ) =
      Finsupp.single a 1 + (Finsupp.single a 1 + (Finsupp.single a 1 + 0)) := by
    simp only [add_zero, ← Finsupp.single_add, Nat.reduceAdd]
  rw [h3, hessian, Matrix.of_apply, constantCoeff_eq]
  refine h.trans ?_
  simp

theorem typ_table : ∀ i j : Fin 15,
    (({i, j, 0, 0, 0} : Multiset (Fin 15)).dedup.map
      (({i, j, 0, 0, 0} : Multiset (Fin 15)).count)) =
    if i = 0 ∧ j = 0 then (([5] : List ℕ) : Multiset ℕ) else
    if i = 0 ∨ j = 0 then (([4, 1] : List ℕ) : Multiset ℕ) else
    if i = j then (([3, 2] : List ℕ) : Multiset ℕ) else (([3, 1, 1] : List ℕ) : Multiset ℕ) := by
  decide +kernel

theorem coeff_E (E : Nat.Partition 5 → MvPolynomial (Fin 15) ℝ)
    (hE : stanleyStembridgeF 5 15 col1 col0 =
      ∑ θ, C (E θ) * schur 5 (MvPolynomial (Fin 15) ℝ) θ) (i j : Fin 15) :
    (E p5).coeff (Finsupp.single i 1 + (Finsupp.single j 1 + Finsupp.single 0 3)) =
      if i = 0 ∧ j = 0 then 16 else if i = 0 ∨ j = 0 then 28 else if i = j then 37 else 50 := by
  set α : Fin 15 →₀ ℕ := Finsupp.single i 1 + (Finsupp.single j 1 + Finsupp.single 0 3) with hα
  have hd : α.degree = 5 := by
    simp only [hα, map_add, Finsupp.degree_single]
  have ht : (typ α hd).parts = ({i, j, 0, 0, 0} : Multiset (Fin 15)).dedup.map
      (({i, j, 0, 0, 0} : Multiset (Fin 15)).count) := by
    change (Finsupp.toMultiset α).dedup.map (fun a => (Finsupp.toMultiset α).count a) = _
    have : Finsupp.toMultiset α = ({i, j, 0, 0, 0} : Multiset (Fin 15)) := by
      simp only [hα, map_add, Finsupp.toMultiset_single]
      rfl
    rw [this]
  rw [typ_table i j] at ht
  have hc : (E p5).coeff α = ∑ ν, (kostka ν (typ α hd) : ℝ) * Iν ν := by
    rw [E_p5 E hE, coeff_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [mul_comm, coeff_C_mul, coeff_schur _ _ hd, mul_comm]
  rw [hc]
  split_ifs at ht ⊢ with h1 h2 h3
  · rw [show typ α hd = p5 from Nat.Partition.ext ht, sum_p5]
  · rw [show typ α hd = p41 from Nat.Partition.ext ht, sum_p41]
  · rw [show typ α hd = p32 from Nat.Partition.ext ht, sum_p32]
  · rw [show typ α hd = p311 from Nat.Partition.ext ht, sum_p311]

theorem quad_form (A : Matrix (Fin 15) (Fin 15) ℝ)
    (hA : ∀ i j, A i j = if i = 0 ∧ j = 0 then 16 else if i = 0 ∨ j = 0 then 28 else
      if i = j then 37 else 50) (a b : ℝ) :
    (a • (fun i : Fin 15 => if i = 0 then (1 : ℝ) else 0) +
      b • (fun i : Fin 15 => if i = 0 then (0 : ℝ) else 1)) ⬝ᵥ
      A.mulVec (a • (fun i : Fin 15 => if i = 0 then (1 : ℝ) else 0) +
      b • (fun i : Fin 15 => if i = 0 then (0 : ℝ) else 1)) =
      16 * a ^ 2 + 784 * (a * b) + 9618 * b ^ 2 := by
  have hv : (a • (fun i : Fin 15 => if i = 0 then (1 : ℝ) else 0) +
      b • (fun i : Fin 15 => if i = 0 then (0 : ℝ) else 1)) =
      fun i => if i = 0 then a else b := by
    funext i
    by_cases h : i = 0 <;> simp [h]
  have hne : ∀ i : Fin 14, i.succ ≠ 0 := Fin.succ_ne_zero
  have hrow0 : A.mulVec (fun i => if i = 0 then a else b) 0 = 16 * a + 392 * b := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [hA, hne, and_false, true_or, ite_true, ite_false, and_self]
    simp; ring
  have hrow : ∀ i : Fin 14, A.mulVec (fun i => if i = 0 then a else b) i.succ =
      28 * a + 687 * b := by
    intro i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    simp only [hA, hne, and_false, false_and, or_true, or_false, ite_true, ite_false,
      Fin.succ_inj]
    have : ∀ x : Fin 14, (if i = x then (37 : ℝ) else 50) * b =
        50 * b - (if i = x then 13 * b else 0) := by
      intro x; split_ifs <;> ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp; ring
  rw [hv, dotProduct, Fin.sum_univ_succ]
  simp only [hrow0, hrow, hne, ite_true, ite_false]
  simp; ring

/-- An E-family exists for the column, so that the counterexample is not vacuous. -/
theorem exists_E : ∃ E : Nat.Partition 5 → MvPolynomial (Fin 15) ℝ,
    stanleyStembridgeF 5 15 col1 col0 = ∑ θ, C (E θ) * schur 5 (MvPolynomial (Fin 15) ℝ) θ :=
  schur_expand _ F_symm F_hom

theorem not_lorentzian (E : Nat.Partition 5 → MvPolynomial (Fin 15) ℝ)
    (hE : stanleyStembridgeF 5 15 col1 col0 =
      ∑ θ, C (E θ) * schur 5 (MvPolynomial (Fin 15) ℝ) θ) :
    ¬ IsLorentzian (normalization (E p5)) := by
  rintro ⟨d, hd, -, -, hs⟩
  have h5 : d = 5 := by
    have h1 := coeff_E E hE 0 0
    simp only [and_self, ite_true] at h1
    set α : Fin 15 →₀ ℕ := Finsupp.single 0 1 + (Finsupp.single 0 1 + Finsupp.single 0 3) with hα
    have h2 : (normalization (E p5)).coeff α ≠ 0 := by
      rw [coeff_normalization, h1]
      refine div_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
      exact_mod_cast (α i).factorial_ne_zero
    have h3 : α.degree = 5 := by simp only [hα, map_add, Finsupp.degree_single]
    by_contra h
    exact h2 (hd.coeff_eq_zero (by rw [h3]; exact fun h' => h h'.symm))
  subst h5
  refine two_pos_eig _ (hessian_isHermitian _) (fun i => if i = 0 then (1 : ℝ) else 0)
    (fun i => if i = 0 then (0 : ℝ) else 1) (fun a b hab => ?_) (hs [0, 0, 0] rfl)
  rw [quad_form _ (fun i j => (hessian_normalization _ _ _ _).trans (coeff_E E hE i j))]
  have h : 16 * a ^ 2 + 784 * (a * b) + 9618 * b ^ 2 = 16 * (a + 49 / 2 * b) ^ 2 + 14 * b ^ 2 := by
    ring
  rw [h]
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := by simpa using hab
    have := sq_pos_of_ne_zero ha
    simp only [mul_zero, add_zero]
    nlinarith
  · have := sq_pos_of_ne_zero hb
    positivity

end Final

/-- Conjecture 5.3 is false: for the column `λ = (1,1,1,1,1)`, `μ = ∅`, `θ = (5)` and `N = 15`
variables, the Hessian of `∂_1^3 N(E^θ)` has two positive eigenvalues. -/
theorem solution : ¬ Statement := by
  intro h
  obtain ⟨E, hE⟩ := exists_E
  exact not_lorentzian E hE (h 5 col1 col0 col_strip 15 E hE p5)

