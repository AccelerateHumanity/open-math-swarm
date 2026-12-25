/-! ### The family of convex functions and the rank of the contact equations -/

/-- The linear form with coefficients `a` in `{0,…,6}`. -/
def L {n : ℕ} (a : Fin n → Fin 7) (x : Fin n → ℝ) : ℝ := ∑ k, ((a k : ℕ) : ℝ) * x k

/-- A bihomogeneous form of degree 6 vanishing on the grid `{0,…,6}ⁿ` vanishes everywhere. -/
lemma grid {n : ℕ} {J : Type} [Fintype J] (w p q : J → Fin n → ℝ) (t : J → ℝ)
    (h : ∀ a : Fin n → Fin 7, ∑ j, t j * (L a (p j)) ^ 5 * L a (q j) = 0) (y : Fin n → ℝ) :
    ∑ j, t j * (∑ k, y k * p j k) ^ 5 * (∑ k, y k * q j k) = 0 := by
  classical
  let Q : (Fin n → ℝ) → MvPolynomial (Fin n) ℝ := fun v => ∑ k, MvPolynomial.X k * MvPolynomial.C (v k)
  have hQ : ∀ v i, (Q v).degreeOf i ≤ 1 := by
    intro v i
    refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k _ => ?_)
    refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X]
    split_ifs <;> simp
  have hev : ∀ v z, MvPolynomial.eval z (Q v) = ∑ k, z k * v k := by
    intro v z; simp [Q]
  let P : MvPolynomial (Fin n) ℝ := ∑ j, MvPolynomial.C (t j) * (Q (p j)) ^ 5 * Q (q j)
  have hPe : ∀ z, MvPolynomial.eval z P =
      ∑ j, t j * (∑ k, z k * p j k) ^ 5 * (∑ k, z k * q j k) := by
    intro z; simp [P, hev]
  have hP : P = 0 := by
    apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P
      (fun _ => Finset.univ.image fun i : Fin 7 => ((i : ℕ) : ℝ))
    · intro i
      rw [Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by exact_mod_cast hab)),
        Finset.card_univ, Fintype.card_fin]
      refine Nat.lt_succ_of_le ((MvPolynomial.degreeOf_sum_le _ _ _).trans
        (Finset.sup_le fun j _ => ?_))
      have h1 := MvPolynomial.degreeOf_mul_le i (MvPolynomial.C (t j) * (Q (p j)) ^ 5) (Q (q j))
      have h2 := MvPolynomial.degreeOf_mul_le i (MvPolynomial.C (t j)) ((Q (p j)) ^ 5)
      have h3 := MvPolynomial.degreeOf_pow_le i (Q (p j)) 5
      rw [MvPolynomial.degreeOf_C] at h2
      have h4 := hQ (p j) i
      have h5 := hQ (q j) i
      omega
    · intro z hz
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hz
      choose a ha using hz
      rw [hPe, ← h a]
      simp only [L, ha]
  rw [← hPe, hP, map_zero]

lemma six (A B C D E F : ℝ) (h : ∀ x y : ℝ, (A * x + B * y) * (-x - y) ^ 5 + (C * x + D * y) * x ^ 5
    + (E * x + F * y) * y ^ 5 = 0) : A = 0 ∧ C = 0 ∧ D = 0 := by
  have h1 := h 1 0
  have h2 := h 0 1
  have h3 := h 1 1
  have h4 := h 1 (-1)
  have h5 := h 1 2
  have h6 := h 1 (-2)
  have h7 := h 2 1
  have h8 := h 2 (-1)
  have h9 := h 1 3
  have h10 := h 1 (-3)
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  refine ⟨by linarith, by linarith, by linarith⟩

/-- The contact equations are linearly independent. -/
lemma rows {n : ℕ} (hn : 2 ≤ n) (u f : Fin (n + 1) → Fin n → ℝ) (hu : ∑ j, u j = 0)
    (hf : ∀ j k, ∑ i, f j i * u k i = if j = k then 1 else -1 / (n : ℝ))
    (w : Fin (n + 1) × Fin n → ℝ)
    (h : ∀ a : Fin n → Fin 7, ∑ m, w m * ((L a (u m.1)) ^ 5 * L a (u m.2.castSucc)) = 0) :
    w = 0 := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h1 := grid (fun m => u m.1) (fun m : Fin (n + 1) × Fin n => u m.1)
    (fun m => u m.2.castSucc) w (fun a => by rw [← h a]; exact Finset.sum_congr rfl fun _ _ => by ring)
  -- prescribe the values of a linear form
  have h2 : ∀ s : Fin (n + 1) → ℝ, ∑ j, s j = 0 →
      ∑ j, ∑ k : Fin n, w (j, k) * s j ^ 5 * s k.castSucc = 0 := by
    intro s hs
    have hy : ∀ k, ∑ i, (∑ j, (n / (n + 1) : ℝ) * s j * f j i) * u k i = s k := by
      intro k
      calc ∑ i, (∑ j, (n / (n + 1) : ℝ) * s j * f j i) * u k i
          = ∑ j, (n / (n + 1) : ℝ) * s j * ∑ i, f j i * u k i := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ j, ((n / (n + 1) : ℝ) * (1 + 1 / n) * (if j = k then s j else 0)
              - (n / (n + 1) : ℝ) * (1 / n) * s j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hf]; split_ifs <;> ring
        _ = s k := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
            field_simp; ring
    have h3 := h1 (fun i => ∑ j, (n / (n + 1) : ℝ) * s j * f j i)
    simp only [hy] at h3
    rwa [Fintype.sum_prod_type] at h3
  have h3 : ∀ p q : Fin n, p ≠ q → w (Fin.last n, p) = 0 ∧ w (p.castSucc, p) = 0 ∧
      w (p.castSucc, q) = 0 := by
    intro p q hpq
    refine six _ (w (Fin.last n, q)) _ _ (w (q.castSucc, p)) (w (q.castSucc, q)) fun x y => ?_
    let σ : Fin n → ℝ := fun k => (if k = p then x else 0) + (if k = q then y else 0)
    have hσ : ∀ g : Fin n → ℝ, ∑ k, g k * σ k = g p * x + g q * y := by
      intro g; simp [σ, mul_add, Finset.sum_add_distrib]
    have hσ5 : ∀ k, σ k ^ 5 = (if k = p then x ^ 5 else 0) + (if k = q then y ^ 5 else 0) := by
      intro k
      by_cases h1 : k = p
      · have : k ≠ q := h1 ▸ hpq
        simp [σ, h1, hpq]
      · by_cases h2 : k = q <;> simp [σ, h1, h2, hpq.symm]
    have h4 := h2 (Fin.snoc σ (-x - y)) (by
      rw [Fin.sum_univ_castSucc]
      have := hσ fun _ => 1
      simp only [one_mul] at this
      simp [this])
    rw [Fin.sum_univ_castSucc] at h4
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at h4
    rw [hσ fun k => w (Fin.last n, k) * (-x - y) ^ 5] at h4
    simp_rw [fun j : Fin n => hσ fun k => w (j.castSucc, k) * σ j ^ 5, hσ5] at h4
    simp only [mul_add, add_mul, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h4
    linear_combination h4
  funext ⟨j, k⟩
  have hex : ∀ k : Fin n, ∃ q, k ≠ q := by
    intro k
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    obtain ⟨q, hq⟩ := exists_ne k
    exact ⟨q, hq.symm⟩
  refine Fin.lastCases ?_ (fun j => ?_) j
  · obtain ⟨q, hq⟩ := hex k
    exact (h3 k q hq).1
  · by_cases hjk : j = k
    · subst hjk
      obtain ⟨q, hq⟩ := hex j
      exact (h3 j q hq).2.1
    · exact (h3 j k hjk).2.2

/-- For algebraically independent coefficients the contact equations have no solution. -/
theorem no_contact {n : ℕ} (hn : 2 ≤ n) (c : (Fin n → Fin 7) → ℝ) (hc : AlgebraicIndependent ℚ c)
    (u f : Fin (n + 1) → Fin n → ℝ) (hu : ∑ j, u j = 0)
    (hf : ∀ j k, ∑ i, f j i * u k i = if j = k then 1 else -1 / (n : ℝ))
    (h : ∀ j k, ∑ a, c a ^ 2 * ((L a (u j)) ^ 5 * L a (u k)) = if j = k then 1 else -1 / (n : ℝ)) :
    False := by
  classical
  let s0 : Set ℝ := Set.range fun m : Fin n × Fin n => u m.1.castSucc m.2
  let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ s0
  have hK1 : ∀ (j : Fin n) k, u j.castSucc k ∈ K := fun j k =>
    IntermediateField.subset_adjoin _ _ ⟨(j, k), rfl⟩
  have hK : ∀ j k, u j k ∈ K := by
    intro j k
    refine Fin.lastCases ?_ (fun j => hK1 j k) j
    have := congrFun hu k
    rw [Finset.sum_apply, Fin.sum_univ_castSucc] at this
    have e : u (Fin.last n) k = - ∑ j : Fin n, u j.castSucc k := by
      simp only [Pi.zero_apply] at this; linarith
    rw [e]
    exact K.neg_mem (K.sum_mem fun j _ => hK1 j k)
  have hL : ∀ (a : Fin n → Fin 7) j, L a (u j) ∈ K := fun a j =>
    K.sum_mem fun k _ => K.mul_mem (natCast_mem K _) (hK j k)
  have hr : ∀ j k : Fin (n + 1), (if j = k then 1 else -1 / (n : ℝ)) ∈ K := by
    intro j k
    split_ifs
    · exact K.one_mem
    · exact K.div_mem (K.neg_mem K.one_mem) (natCast_mem K _)
  obtain ⟨T, hT, hF⟩ := solve_system K (A := Fin n → Fin 7) (J := Fin (n + 1) × Fin n)
    (fun a m => ⟨(L a (u m.1)) ^ 5 * L a (u m.2.castSucc),
      K.mul_mem (K.pow_mem (hL a _) 5) (hL a _)⟩)
    (fun w hw => rows hn u f hu hf w hw) (fun a => c a ^ 2)
    (fun m => ⟨_, hr m.1 m.2.castSucc⟩) (fun m => h m.1 m.2.castSucc)
  let s : Set ℝ := s0 ∪ c '' (↑Tᶜ : Set (Fin n → Fin 7))
  have h1 := card_le_of_mem_adjoin hc s (hF (IntermediateField.adjoin ℚ s)
    (IntermediateField.adjoin.mono _ _ _ Set.subset_union_left) (fun b hb => by
      refine IntermediateField.pow_mem _ (IntermediateField.subset_adjoin _ _ (Or.inr ⟨b, ?_, rfl⟩)) 2
      simpa using hb))
  have h2 : s.encard ≤ ((n * n + Tᶜ.card : ℕ) : ℕ∞) := by
    refine (Set.encard_union_le _ _).trans ?_
    push_cast
    refine add_le_add ?_ ?_
    · have : s0 = (fun m : Fin n × Fin n => u m.1.castSucc m.2) '' Set.univ := Set.image_univ.symm
      rw [this]
      refine (Set.encard_image_le _ _).trans ?_
      rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]
      simp
    · refine (Set.encard_image_le _ _).trans ?_
      rw [Set.encard_coe_eq_coe_finsetCard]
  have h3 : Fintype.card (Fin n → Fin 7) ≤ n * n + Tᶜ.card := by exact_mod_cast h1.trans h2
  rw [Finset.card_compl, hT] at h3
  have h4 : T.card ≤ Fintype.card (Fin n → Fin 7) := Finset.card_le_univ T
  rw [hT] at h4
  simp only [Fintype.card_prod, Fintype.card_fin] at h3 h4
  have h5 : (n + 1) * n = n * n + n := by ring
  omega
