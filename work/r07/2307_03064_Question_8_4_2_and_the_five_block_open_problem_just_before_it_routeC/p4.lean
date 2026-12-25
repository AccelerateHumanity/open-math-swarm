
/-- number of positions of colour `k` where the pair of letters `(a, b)` occurs. -/
def cnt3 (τ : Fin N → κ) (v w : Fin N → Fin n) (k : κ) (a b : Fin n) : ℕ :=
  (univ.filter (fun i => τ i = k ∧ v i = a ∧ w i = b)).card

lemma prod_cnt3 (τ : Fin N → κ) (v w : Fin N → Fin n) (f : κ → Fin n → Fin n → ℂ) :
    ∏ i, f (τ i) (v i) (w i) = ∏ k, ∏ a, ∏ b, f k a b ^ cnt3 τ v w k a b := by
  have : ∀ k, ∏ a, ∏ b, f k a b ^ cnt3 τ v w k a b =
      ∏ p : Fin n × Fin n, f k p.1 p.2 ^ cnt3 τ v w k p.1 p.2 := fun k =>
    (Fintype.prod_prod_type' (f := fun a b => f k a b ^ cnt3 τ v w k a b)).symm
  simp only [this]
  rw [← Fintype.prod_prod_type' (f := fun k (p : Fin n × Fin n) =>
    f k p.1 p.2 ^ cnt3 τ v w k p.1 p.2)]
  rw [← Finset.prod_fiberwise (s := univ) (g := fun i => (τ i, v i, w i))]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [cnt3, ← Finset.prod_const]
  refine Finset.prod_congr (by ext i; simp [Prod.ext_iff]) fun i hi => ?_
  simp only [Finset.mem_filter] at hi
  simp [hi.2.1, hi.2.2]

lemma finrank_iso (τ : Fin N → κ) (l : κ → Fin n → ℕ) :
    Module.finrank ℂ (Iso τ l) ≤ (N + 1) ^ (Fintype.card κ * (n * n)) *
      (univ.filter fun w : Fin N → Fin n => cnt τ w = l).card := by
  classical
  let F : (κ → Fin n → Fin n → Fin (N + 1)) × {w : Fin N → Fin n // cnt τ w = l} →
      ((Fin N → Fin n) → ℂ) :=
    fun p v => if (fun k a b => cnt3 τ v p.2.1 k a b) = (fun k a b => (p.1 k a b : ℕ)) then 1 else 0
  have h1 : Iso τ l ≤ Submodule.span ℂ (Set.range F) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, t, ht, rfl⟩
    have e : tens (fun i => g (τ i)) *ᵥ t = ∑ w : {w : Fin N → Fin n // cnt τ w = l},
        ∑ m : κ → Fin n → Fin n → Fin (N + 1),
          (t w.1 * ∏ k, ∏ a, ∏ b, g k a b ^ (m k a b : ℕ)) • F (m, w) := by
      funext v
      have e1 : (tens (fun i => g (τ i)) *ᵥ t) v =
          ∑ w : {w : Fin N → Fin n // cnt τ w = l}, tens (fun i => g (τ i)) v w.1 * t w.1 := by
        have a1 : (tens (fun i => g (τ i)) *ᵥ t) v =
          ∑ w : Fin N → Fin n, tens (fun i => g (τ i)) v w * t w := rfl
        have a2 := Finset.sum_subtype (univ.filter fun w : Fin N → Fin n => cnt τ w = l)
          (p := fun w => cnt τ w = l) (F := inferInstance) (by simp) (fun w => tens (fun i => g (τ i)) v w * t w)
        rw [a1, ← a2, Finset.sum_filter_of_ne]
        intro w _ hw
        exact HW_supp ht (right_ne_zero_of_mul hw)
      rw [e1, Finset.sum_apply]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_apply]
      let m0 : κ → Fin n → Fin n → Fin (N + 1) := fun k a b =>
        ⟨cnt3 τ v w.1 k a b, Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩
      rw [Finset.sum_eq_single m0]
      · rw [Pi.smul_apply, smul_eq_mul]
        have : F (m0, w) v = 1 := by simp [F, m0]
        rw [this, mul_one, mul_comm]
        congr 1
        exact prod_cnt3 τ v w.1 g
      · intro m _ hm
        rw [Pi.smul_apply]
        have : F (m, w) v = 0 := by
          simp only [F]
          refine ite_eq_right fun h => hm ?_
          funext k a b
          exact Fin.ext (congrFun (congrFun (congrFun h k) a) b).symm
        rw [this, smul_zero]
      · simp
    rw [e]
    exact Submodule.sum_mem _ fun w _ => Submodule.sum_mem _ fun m _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  refine (Submodule.finrank_mono h1).trans ((finrank_range_le_card F).trans ?_)
  rw [Fintype.card_prod, Fintype.card_subtype]
  simp [← pow_mul, mul_comm, mul_assoc, mul_left_comm]

lemma tens_unit (τ : Fin N → κ) (V : κ → Matrix (Fin n) (Fin n) ℂ)
    (hV : ∀ k, (V k)ᴴ * V k = 1) :
    (tens (fun i => V (τ i)))ᴴ * tens (fun i => V (τ i)) = 1 := by
  rw [tens_conjTranspose, tens_mul]
  simp only [hV]
  exact tens_one

lemma prj_tens (τ : Fin N → κ) (l : κ → Fin n → ℕ) (g : κ → Matrix (Fin n) (Fin n) ℂ) :
    prj (Iso τ l) * tens (fun i => g (τ i)) = tens (fun i => g (τ i)) * prj (Iso τ l) := by
  apply prj_comm
  · intro x hx; exact iso_inv hx g
  · intro x hx
    rw [tens_conjTranspose]
    exact iso_inv hx (fun k => (g k)ᴴ)

lemma trace_bound (τ : Fin N → κ) (l : κ → Fin n → ℕ) (V : κ → Matrix (Fin n) (Fin n) ℂ)
    (hV : ∀ k, (V k)ᴴ * V k = 1) (s : κ → Fin n → ℝ) (hs : ∀ k j, 0 ≤ s k j)
    (hanti : ∀ k, Antitone (s k)) :
    (prj (Iso τ l) * tens (fun i => Dg (V (τ i)) (s (τ i)))).trace.re ≤
      (N + 1 : ℝ) ^ (Fintype.card κ * (n * n)) *
        ∑ w : Fin N → Fin n, if cnt τ w = l then ∏ i, s (τ i) (w i) else 0 := by
  have h1 : tens (fun i => Dg (V (τ i)) (s (τ i))) = tens (fun i => V (τ i)) *
      diagonal (fun w : Fin N → Fin n => ∏ i, ((s (τ i) (w i) : ℝ) : ℂ)) * (tens (fun i => V (τ i)))ᴴ := by
    rw [← tens_diag (fun i j => ((s (τ i) j : ℝ) : ℂ)), tens_conjTranspose, tens_mul, tens_mul]
    rfl
  have h2 : (prj (Iso τ l) * tens (fun i => Dg (V (τ i)) (s (τ i)))).trace =
      (prj (Iso τ l) * diagonal (fun w : Fin N → Fin n => ∏ i, ((s (τ i) (w i) : ℝ) : ℂ))).trace := by
    rw [h1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, prj_tens, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, tens_unit τ V hV, Matrix.one_mul]
  have h3 : (prj (Iso τ l) * diagonal (fun w : Fin N → Fin n => ∏ i, ((s (τ i) (w i) : ℝ) : ℂ))).trace.re =
      ∑ w, (prj (Iso τ l) w w).re * ∏ i, s (τ i) (w i) := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_diagonal, ← Complex.ofReal_prod, Complex.re_mul_ofReal]
  set c : ℝ := ∏ k, ∏ j, s k j ^ l k j with hc
  have h4 : ∀ w, (prj (Iso τ l) w w).re * ∏ i, s (τ i) (w i) ≤ (prj (Iso τ l) w w).re * c := by
    intro w
    have hnn : 0 ≤ (prj (Iso τ l) w w).re := by
      rw [prj_diag, Complex.ofReal_re]; positivity
    by_cases h0 : prj (Iso τ l) w w = 0
    · simp [h0]
    · refine mul_le_mul_of_nonneg_left ?_ hnn
      have hm := prj_mem (Iso τ l) (Pi.single w 1)
      obtain ⟨w', hw', hcw⟩ := iso_dom hm (w := w) (by
        rw [Matrix.mulVec_single_one]; exact h0)
      rw [hc, ← hcw, ← prod_cnt τ w' s]
      exact Finset.prod_le_prod₀ (fun i _ => hs _ _) fun i _ => hanti _ (hw' i)
  have h5 : ∑ w, (prj (Iso τ l) w w).re = (Module.finrank ℂ (Iso τ l) : ℝ) := by
    have := congrArg Complex.re (prj_trace (Iso τ l))
    rw [Matrix.trace, Complex.re_sum] at this
    simpa using this
  have hc0 : 0 ≤ c := Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun j _ => pow_nonneg (hs k j) _
  have h6 : ∑ w : Fin N → Fin n, (if cnt τ w = l then ∏ i, s (τ i) (w i) else 0) =
      ((univ.filter fun w : Fin N → Fin n => cnt τ w = l).card : ℝ) * c := by
    rw [← Finset.sum_filter, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [hc, prod_cnt τ w s, (Finset.mem_filter.mp hw).2]
  rw [h2, h3, h6]
  calc _ ≤ ∑ w, (prj (Iso τ l) w w).re * c := Finset.sum_le_sum fun w _ => h4 w
    _ = (Module.finrank ℂ (Iso τ l) : ℝ) * c := by rw [← Finset.sum_mul, h5]
    _ ≤ (((N + 1) ^ (Fintype.card κ * (n * n)) *
      (univ.filter fun w : Fin N → Fin n => cnt τ w = l).card : ℕ) : ℝ) * c := by
        gcongr
        exact finrank_iso τ l
    _ = _ := by push_cast; ring

/-- total mass of the type `l`. -/
noncomputable def mass (N : ℕ) (l : κ → Fin n → ℕ) (S : κ → Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ τ : Fin N → κ, (prj (Iso τ l) * tens (fun i => S (τ i))).trace.re

lemma mass_bound (l : κ → Fin n → ℕ) (V : κ → Matrix (Fin n) (Fin n) ℂ)
    (hV : ∀ k, (V k)ᴴ * V k = 1) (s : κ → Fin n → ℝ) (hs : ∀ k j, 0 ≤ s k j)
    (hanti : ∀ k, Antitone (s k)) (b : κ → Fin n → ℝ) (hb : ∀ k j, 0 < b k j) :
    mass N l (fun k => Dg (V k) (s k)) * ∏ k, ∏ j, b k j ^ l k j ≤
      (N + 1 : ℝ) ^ (Fintype.card κ * (n * n)) * (∑ k, ∑ j, s k j * b k j) ^ N := by
  have h1 : mass N l (fun k => Dg (V k) (s k)) ≤ (N + 1 : ℝ) ^ (Fintype.card κ * (n * n)) *
      ∑ τ : Fin N → κ, ∑ w : Fin N → Fin n, if cnt τ w = l then ∏ i, s (τ i) (w i) else 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun τ _ => trace_bound τ l V hV s hs hanti
  have hB : 0 ≤ ∏ k, ∏ j, b k j ^ l k j :=
    Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun j _ => pow_nonneg (hb k j).le _
  refine (mul_le_mul_of_nonneg_right h1 hB).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h2 : (∑ k, ∑ j, s k j * b k j) ^ N =
      ∑ τ : Fin N → κ, ∑ w : Fin N → Fin n, ∏ i, (s (τ i) (w i) * b (τ i) (w i)) := by
    rw [Fintype.sum_pow]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [h2, Finset.sum_mul]
  refine Finset.sum_le_sum fun τ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ => ?_
  split_ifs with h
  · rw [Finset.prod_mul_distrib, prod_cnt τ w b, h]
  · rw [zero_mul]
    exact Finset.prod_nonneg fun i _ => mul_nonneg (hs _ _) (hb _ _).le

/-- types with entries at most `N`. -/
abbrev Ty (κ : Type) (n N : ℕ) := κ → Fin n → Fin (N + 1)

/-- underlying weight. -/
def wt {N n : ℕ} {κ : Type} (l : Ty κ n N) : κ → Fin n → ℕ := fun k j => l k j

lemma wt_inj {N n : ℕ} {κ : Type} {l m : Ty κ n N} (h : wt l = wt m) : l = m := by
  funext k j
  exact Fin.ext (congrFun (congrFun h k) j)

lemma sum_prj (τ : Fin N → κ) : ∑ l : Ty κ n N, prj (Iso (n := n) τ (wt l)) = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  set x : (Fin N → Fin n) → ℂ := Pi.single i 1
  rw [Matrix.one_mulVec, eq_comm, ← sub_eq_zero]
  apply iso_total τ
  intro l hl y hy
  let l' : Ty κ n N := fun k j => ⟨l k j, Nat.lt_succ_of_le (hl k j)⟩
  have hl' : wt l' = l := rfl
  rw [Matrix.sum_mulVec, dotProduct_sub, dotProduct_sum, Finset.sum_eq_single l', hl',
    Matrix.dotProduct_mulVec]
  · have : star y ᵥ* prj (Iso τ l) = star y := by
      conv_rhs => rw [← prj_eq _ hy, Matrix.star_mulVec, prj_herm]
    rw [this, sub_self]
  · intro m _ hm
    exact iso_orth (fun h => hm (wt_inj (h ▸ hl').symm)) hy (prj_mem _ _)
  · simp
