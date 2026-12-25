
/-! ### The main decomposition -/

section Main

open scoped Matrix.Norms.L2Operator

variable {K : Type} [Fintype K] [DecidableEq K] {d m : ℕ}

lemma near_transfer (B : K → Matrix (Fin m) (Fin m) ℂ) (ε : ℝ) (N : ℕ) (L0 L : K × Fin m → ℕ)
    (U0 U : K → Matrix (Fin m) (Fin m) ℂ) (hU0 : ∀ k, (U0 k)ᴴ * U0 k = 1) (hU : ∀ k, (U k)ᴴ * U k = 1)
    (h : ∀ k, P (U0 k) (fun i => L0 (k, i)) = P (U k) (fun i => L (k, i))) (hL : Near B ε N L) :
    Near B ε N L0 := by
  obtain ⟨V, hV, hN⟩ := hL
  refine ⟨fun k => V k * (U k)ᴴ * U0 k, fun k => ?_, fun k => ?_⟩
  · have h1 := mul_eq_one_comm.1 (hU k)
    calc (V k * (U k)ᴴ * U0 k)ᴴ * (V k * (U k)ᴴ * U0 k)
        = (U0 k)ᴴ * (U k * ((V k)ᴴ * V k) * (U k)ᴴ) * U0 k := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hV, Matrix.mul_one, h1, Matrix.mul_one, hU0]
  · have : P (V k * (U k)ᴴ * U0 k) (fun i => (L0 (k, i) : ℝ) / N) = P (V k) (fun i => (L (k, i) : ℝ) / N) := by
      rw [P_smul, P_smul, P_mul, h, ← P_mul, Matrix.mul_assoc, hU, Matrix.mul_one]
    rw [this]; exact hN k

open Classical in
/-- Near contents. -/
noncomputable def NearF (B : K → Matrix (Fin m) (Fin m) ℂ) (ε : ℝ) (N : ℕ) : Finset (K × Fin m → ℕ) :=
  (univ.image (ct (N := N))).filter fun L => Near B ε N L

lemma far_perp {N : ℕ} (w : Fin N → K) (B : K → Matrix (Fin m) (Fin m) ℂ) (ε : ℝ) :
    (WF w (Far B ε N))ᗮ ≤ WF w (NearF B ε N) := by
  classical
  have htop : WF w (Far B ε N) ⊔ WF w (NearF B ε N) = ⊤ := by
    apply span_top w
    · intro L
      by_cases hb : II w L = ⊥
      · rw [hb]; exact bot_le
      · obtain ⟨j, hj⟩ := II_ne_bot w L hb
        have him : L ∈ univ.image (ct (N := N) (K := K) (m := m)) :=
          Finset.mem_image.2 ⟨fun a => (w a, j a), Finset.mem_univ _, hj⟩
        by_cases hL : Near B ε N L
        · refine le_trans ?_ le_sup_right
          exact le_iSup₂_of_le (f := fun L' (_ : L' ∈ NearF B ε N) => II w L') L
            (Finset.mem_filter.2 ⟨him, hL⟩) le_rfl
        · refine le_trans ?_ le_sup_left
          exact le_iSup₂_of_le (f := fun L' (_ : L' ∈ Far B ε N) => II w L') L
            (Finset.mem_filter.2 ⟨him, hL⟩) le_rfl
    · intro g x hx
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hx
      rw [map_add]
      exact Submodule.mem_sup.2 ⟨_, WF_inv w _ g hu, _, WF_inv w _ g hv, rfl⟩
  have horth : WF w (Far B ε N) ⟂ WF w (NearF B ε N) := by
    refine Submodule.isOrtho_iSup_left.2 fun L0 => Submodule.isOrtho_iSup_left.2 fun hL0 =>
      Submodule.isOrtho_iSup_right.2 fun L => Submodule.isOrtho_iSup_right.2 fun hL => ?_
    by_contra hcon
    obtain ⟨U0, U, hU0, hU, h⟩ := overlap w id L0 L hcon
    refine (Finset.mem_filter.1 hL0).2 (near_transfer B ε N L0 L U0 U hU0 hU (fun k => ?_)
      (Finset.mem_filter.1 hL).2)
    rw [h k]; simp [Finset.filter_eq']
  intro x hx
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top : x ∈ _)
  have h1 : ⟪u, x⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).1 hx u hu
  have h2 : ⟪u, v⟫_ℂ = 0 := horth.inner_eq hu hv
  rw [← huv, inner_add_right, h2, add_zero] at h1
  rw [← huv, inner_self_eq_zero.1 h1, zero_add]
  exact hv

lemma proj_comm {N : ℕ} (w : Fin N → K) (S : Submodule ℂ (E N m)) (hS : ∀ g, ∀ x ∈ S, T w g x ∈ S)
    (g : K → Matrix (Fin m) (Fin m) ℂ) (x : E N m) :
    S.starProjection (T w g x) = T w g (S.starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (𝕜 := ℂ) (K := S)
    (hS _ _ (Submodule.starProjection_apply_mem _ _)) fun u hu => ?_
  rw [← map_sub, T_inner]
  exact Submodule.starProjection_inner_eq_zero (K := S) x _ (hS _ _ hu)

lemma norm_row {N : ℕ} (A : Matrix (Fin d) (Fin m) ℂ) (hA : (Aᴴ * A).trace.re = 1) :
    ∑ I, ‖row (fun _ : Fin N => ()) (fun _ : Unit => A) I‖ ^ 2 = 1 := by
  have h1 : (Aᴴ * A).trace.re = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
    rw [Matrix.trace, Complex.re_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (cs_eq A i).symm.trans rfl
  have h2 : ∑ I, ‖row (fun _ : Fin N => ()) (fun _ : Unit => A) I‖ ^ 2 =
      ∑ I : Fin N → Fin d, ∑ j : Fin N → Fin m, ∏ a, ‖A (I a) (j a)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [row_apply, norm_prod, Finset.prod_pow]; simp
  have h3 : ∀ I : Fin N → Fin d, ∑ j : Fin N → Fin m, ∏ a, ‖A (I a) (j a)‖ ^ 2 =
      ∏ a, ∑ l, ‖A (I a) l‖ ^ 2 := fun I => by
    have := Finset.prod_univ_sum (ι := Fin N) (κ := fun _ => Fin m) (fun _ => univ)
      (fun a l => ‖A (I a) l‖ ^ 2)
    rw [Fintype.piFinset_univ] at this
    exact this.symm
  have h4 : ∑ I : Fin N → Fin d, ∏ a, ∑ l, ‖A (I a) l‖ ^ 2 = ∏ _a : Fin N, ∑ i, ∑ l, ‖A i l‖ ^ 2 := by
    have := Finset.prod_univ_sum (ι := Fin N) (κ := fun _ => Fin d) (fun _ => univ)
      (fun _ i => ∑ l, ‖A i l‖ ^ 2)
    rw [Fintype.piFinset_univ] at this
    exact this.symm
  rw [h2, Finset.sum_congr rfl fun I _ => h3 I, h4, ← h1, hA]; simp

lemma row_expand {N : ℕ} (A : Matrix (Fin d) (Fin m) ℂ) (Ah : K → Matrix (Fin d) (Fin m) ℂ)
    (hsum : ∀ i j, ∑ k, Ah k i j = A i j) (I : Fin N → Fin d) :
    row (fun _ : Fin N => ()) (fun _ : Unit => A) I = ∑ w : Fin N → K, row w Ah I := by
  ext j
  rw [row_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [row_apply, ← hsum, star_sum]
  have := Finset.prod_univ_sum (ι := Fin N) (κ := fun _ => K) (fun _ => univ)
      (fun a k => star (Ah k (I a) (j a)))
  rw [Fintype.piFinset_univ] at this
  exact this

/-- Data of a partition into cells `R k × C k`, with the blocks extended by zero. -/
structure Cells (A : Matrix (Fin d) (Fin m) ℂ) (Ah : K → Matrix (Fin d) (Fin m) ℂ) where
  /-- the label of a position -/
  lab : Fin d → Fin m → K
  /-- rows of a cell -/
  Rs : K → Fin d → Prop
  /-- columns of a cell -/
  Cs : K → Fin m → Prop
  lab_iff : ∀ i j k, lab i j = k ↔ Rs k i ∧ Cs k j
  val : ∀ k i j, lab i j = k → Ah k i j = A i j
  zero : ∀ k i j, lab i j ≠ k → Ah k i j = 0

lemma proj_supp {A : Matrix (Fin d) (Fin m) ℂ} {Ah : K → Matrix (Fin d) (Fin m) ℂ} (c : Cells A Ah)
    {N : ℕ} (w : Fin N → K) (S : Submodule ℂ (E N m)) (hS : ∀ g, ∀ x ∈ S, T w g x ∈ S) (I j)
    (hj : S.starProjection (row w Ah I) j ≠ 0) : (fun a => c.lab (I a) (j a)) = w := by
  classical
  have hrow : ∀ j', row w Ah I j' ≠ 0 → ∀ a, c.lab (I a) (j' a) = w a := by
    intro j' hj' a
    by_contra hcon
    apply hj'
    rw [row_apply, Finset.prod_eq_zero (Finset.mem_univ a)]
    rw [c.zero _ _ _ hcon, star_zero]
  have hR : ∀ a, c.Rs (w a) (I a) := by
    have : ∃ j', row w Ah I j' ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hj
      have : row w Ah I = 0 := by ext j'; exact hcon j'
      rw [this, map_zero]; rfl
    obtain ⟨j', hj'⟩ := this
    exact fun a => ((c.lab_iff _ _ _).1 (hrow j' hj' a)).1
  let t : K × Fin m → ℂ := fun p => if c.Cs p.1 p.2 then 1 else 0
  have e : T w (fun k => Matrix.diagonal fun i => t (k, i)) (row w Ah I) = row w Ah I := by
    ext j'
    rw [T_diag, ← prod_cnt w j' t]
    by_cases h0 : row w Ah I j' = 0
    · rw [h0, mul_zero]
    · rw [Finset.prod_eq_one, one_mul]
      intro a _
      simp [t, ((c.lab_iff _ _ _).1 (hrow j' h0 a)).2]
  rw [← e, proj_comm w S hS, T_diag, ← prod_cnt w j t] at hj
  funext a
  refine (c.lab_iff _ _ _).2 ⟨hR a, ?_⟩
  by_contra hcon
  apply hj
  rw [Finset.prod_eq_zero (Finset.mem_univ a), zero_mul]
  simp [t, hcon]

lemma norm_disjoint {N : ℕ} {ι : Type} [Fintype ι] (x : ι → E N m) (l : (Fin N → Fin m) → ι)
    (h : ∀ i j, x i j ≠ 0 → l j = i) : ‖∑ i, x i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  classical
  simp only [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h0 : ∀ i, i ≠ l j → x i j = 0 := fun i hi => by
    by_contra hne; exact hi (h i j hne).symm
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single (l j) (fun i _ hi => h0 i hi) (by simp),
    Finset.sum_eq_single (l j) (fun i _ hi => by rw [h0 i hi]; simp) (by simp)]

lemma norm_unit_le (W : Matrix (Fin m) (Fin m) ℂ) (hW : Wᴴ * W = 1) : ‖W‖ ≤ 1 := by
  have h1 := l2_opNorm_conjTranspose_mul_self W
  have h2 : ‖(1 : Matrix (Fin m) (Fin m) ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp
  rw [hW] at h1
  nlinarith [norm_nonneg W]

lemma norm_conj_le (W X : Matrix (Fin m) (Fin m) ℂ) (hW : Wᴴ * W = 1) : ‖W * X * Wᴴ‖ ≤ ‖X‖ := by
  have h1 := norm_unit_le W hW
  have h2 : ‖Wᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact h1
  calc ‖W * X * Wᴴ‖ ≤ ‖W‖ * ‖X‖ * ‖Wᴴ‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖X‖ * 1 := by gcongr
    _ = ‖X‖ := by ring

lemma approx {A : Matrix (Fin d) (Fin m) ℂ} {Ah : K → Matrix (Fin d) (Fin m) ℂ} (c : Cells A Ah)
    (hA : (Aᴴ * A).trace.re = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ W : K → Matrix (Fin m) (Fin m) ℂ, (∀ k, (W k)ᴴ * W k = 1) ∧
      ‖Aᴴ * A - ∑ k, W k * ((Ah k)ᴴ * Ah k) * (W k)ᴴ‖ ≤ (Fintype.card K + 1) * ε := by
  classical
  have hsum : ∀ i j, ∑ k, Ah k i j = A i j := fun i j => by
    rw [Finset.sum_eq_single (c.lab i j) (fun k _ hk => c.zero k i j (Ne.symm hk)) (by simp)]
    exact c.val _ i j rfl
  have htr : ∑ k, ((Ah k)ᴴ * Ah k).trace.re = 1 := by
    rw [← hA, Matrix.trace, Complex.re_sum]
    have : ∀ k, ((Ah k)ᴴ * Ah k).trace.re = ∑ i, cs (Ah k) i := fun k => by
      rw [Matrix.trace, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => (cs_eq (Ah k) i).symm
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, ← cs_eq A j]
    simp only [cs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (c.lab i j) (fun k _ hk => by rw [c.zero k i j (Ne.symm hk)]; simp) (by simp),
      c.val _ i j rfl]
  let B0 : Unit → Matrix (Fin m) (Fin m) ℂ := fun _ => Aᴴ * A
  let B : K → Matrix (Fin m) (Fin m) ℂ := fun k => (Ah k)ᴴ * Ah k
  obtain ⟨N0, hN0⟩ := LD (fun _ : Unit => A) (by simpa using hA) ε hε (1 / 20) (by norm_num)
  obtain ⟨N1, hN1⟩ := LD Ah htr ε hε (1 / 20) (by norm_num)
  set N := max (max N0 N1) 1 with hN
  have hNpos : 0 < N := lt_of_lt_of_le one_pos (le_max_right _ _)
  have b0 := hN0 N ((le_max_left _ _).trans (le_max_left _ _)) hNpos
  have b1 := hN1 N ((le_max_right _ _).trans (le_max_left _ _)) hNpos
  let w0 : Fin N → Unit := fun _ => ()
  have hw0 : (univ : Finset (Fin N → Unit)) = {w0} := by ext w; simp [Finset.mem_singleton]; exact Subsingleton.elim _ _
  rw [hw0, Finset.sum_singleton] at b0
  have hex : ∃ L0 ∈ NearF B0 ε N, ∃ w : Fin N → K, ∃ L ∈ NearF B ε N, ¬ (II w0 L0 ⟂ II w L) := by
    by_contra hcon
    push Not at hcon
    have hperp : ∀ w : Fin N → K, WF w0 (NearF B0 ε N) ⟂ WF w (NearF B ε N) := fun w =>
      Submodule.isOrtho_iSup_left.2 fun L0 => Submodule.isOrtho_iSup_left.2 fun h0 =>
        Submodule.isOrtho_iSup_right.2 fun L => Submodule.isOrtho_iSup_right.2 fun hL => hcon L0 h0 w L hL
    let q : (Fin N → Fin d) → E N m := fun I =>
      (WF w0 (Far B0 ε N)).starProjection (row w0 (fun _ : Unit => A) I)
    let q' : (Fin N → Fin d) → E N m := fun I =>
      ∑ w : Fin N → K, (WF w (Far B ε N)).starProjection (row w Ah I)
    have hq' : ∑ I, ‖q' I‖ ^ 2 ≤ 1 / 20 := by
      refine le_trans (le_of_eq ?_) b1
      simp only [HS]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => ?_
      exact norm_disjoint _ (fun j a => c.lab (I a) (j a)) fun w j hj =>
        proj_supp c w _ (fun g x hx => WF_inv w _ g hx) I j hj
    have hI : ∀ I, ‖row w0 (fun _ : Unit => A) I‖ ^ 2 ≤ 6 * ‖q I‖ ^ 2 + 4 * ‖q' I‖ ^ 2 := by
      intro I
      set a := row w0 (fun _ : Unit => A) I with ha
      have h1 : a - q I ∈ WF w0 (NearF B0 ε N) :=
        far_perp w0 B0 ε (Submodule.sub_starProjection_mem_orthogonal a)
      have h2 : a - q' I = ∑ w : Fin N → K, (row w Ah I - (WF w (Far B ε N)).starProjection (row w Ah I)) := by
        rw [Finset.sum_sub_distrib, ← row_expand A Ah hsum I]
      have h3 : ⟪a - q I, a - q' I⟫_ℂ = 0 := by
        rw [h2, inner_sum]
        exact Finset.sum_eq_zero fun w _ => (hperp w).inner_eq h1
          (far_perp w B ε (Submodule.sub_starProjection_mem_orthogonal _))
      have h4 : ‖(a - q I) - (a - q' I)‖ ^ 2 = ‖a - q I‖ ^ 2 + ‖a - q' I‖ ^ 2 := by
        rw [@norm_sub_sq ℂ, h3]; simp
      have h5 : (a - q I) - (a - q' I) = q' I - q I := by abel
      rw [h5] at h4
      have h6 : ‖q' I - q I‖ ≤ ‖q' I‖ + ‖q I‖ := norm_sub_le _ _
      have h7 : ‖a‖ ≤ ‖a - q I‖ + ‖q I‖ := by
        have := norm_add_le (a - q I) (q I); rwa [sub_add_cancel] at this
      have h8 : ‖q' I - q I‖ ^ 2 ≤ (‖q' I‖ + ‖q I‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h6 2
      have h9 : ‖a‖ ^ 2 ≤ (‖a - q I‖ + ‖q I‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h7 2
      nlinarith [sq_nonneg (‖a - q I‖ - ‖q I‖), sq_nonneg (‖q' I‖ - ‖q I‖), sq_nonneg ‖a - q' I‖]
    have h1 := Finset.sum_le_sum fun I (_ : I ∈ univ) => hI I
    rw [norm_row A hA, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have b0' : ∑ I, ‖q I‖ ^ 2 ≤ 1 / 20 := b0
    linarith
  obtain ⟨L0, hL0, w, L, hL, hno⟩ := hex
  obtain ⟨V0, hV0, n0⟩ := (Finset.mem_filter.1 hL0).2
  obtain ⟨V, hV, n1⟩ := (Finset.mem_filter.1 hL).2
  obtain ⟨U0, U, hU0, hU, h⟩ := overlap w (fun _ => ()) L0 L hno
  have h' := h ()
  simp only [Finset.filter_true] at h'
  let X : Matrix (Fin m) (Fin m) ℂ := V0 () * (U0 ())ᴴ
  have hX : Xᴴ * X = 1 := by
    have h1 := mul_eq_one_comm.1 (hU0 ())
    calc Xᴴ * X = U0 () * ((V0 ())ᴴ * V0 ()) * (U0 ())ᴴ := by
          simp only [X, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hV0, Matrix.mul_one, h1]
  have hW : ∀ k, (X * U k * (V k)ᴴ)ᴴ * (X * U k * (V k)ᴴ) = 1 := fun k => by
    have h1 := mul_eq_one_comm.1 (hV k)
    calc _ = V k * ((U k)ᴴ * (Xᴴ * X) * U k) * (V k)ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hX, Matrix.mul_one, hU, Matrix.mul_one, h1]
  refine ⟨fun k => X * U k * (V k)ᴴ, hW, ?_⟩
  have e1 : P (V0 ()) (fun i => (L0 ((), i) : ℝ) / N) =
      ∑ k, (X * U k * (V k)ᴴ) * P (V k) (fun i => (L (k, i) : ℝ) / N) * (X * U k * (V k)ᴴ)ᴴ := by
    have h2 : V0 () = X * U0 () := by simp only [X]; rw [Matrix.mul_assoc, hU0, Matrix.mul_one]
    have h3 : ∀ k, (X * U k * (V k)ᴴ) * P (V k) (fun i => (L (k, i) : ℝ) / N) * (X * U k * (V k)ᴴ)ᴴ =
        ((N : ℝ) : ℂ)⁻¹ • (X * P (U k) (fun i => L (k, i)) * Xᴴ) := fun k => by
      rw [← P_mul, Matrix.mul_assoc, hV, Matrix.mul_one, P_smul, P_mul]
    rw [Finset.sum_congr rfl fun k _ => h3 k, ← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, ← h',
      P_smul, h2, P_mul]
  have e2 : Aᴴ * A - ∑ k, (X * U k * (V k)ᴴ) * ((Ah k)ᴴ * Ah k) * (X * U k * (V k)ᴴ)ᴴ =
      -(P (V0 ()) (fun i => (L0 ((), i) : ℝ) / N) - Aᴴ * A) +
      ∑ k, (X * U k * (V k)ᴴ) * (P (V k) (fun i => (L (k, i) : ℝ) / N) - (Ah k)ᴴ * Ah k) *
        (X * U k * (V k)ᴴ)ᴴ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]
    rw [← e1]; abel
  rw [e2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, add_comm, add_mul, one_mul]
  refine add_le_add ((norm_sum_le _ _).trans ?_) (n0 ()).le
  refine (Finset.sum_le_card_nsmul univ _ ε fun k _ => ?_).trans (by simp)
  exact (norm_conj_le _ _ (hW k)).trans (n1 k).le

lemma main_one {A : Matrix (Fin d) (Fin m) ℂ} {Ah : K → Matrix (Fin d) (Fin m) ℂ} (c : Cells A Ah)
    (hA : (Aᴴ * A).trace.re = 1) :
    ∃ W : K → Matrix (Fin m) (Fin m) ℂ, (∀ k, (W k)ᴴ * W k = 1) ∧
      Aᴴ * A = ∑ k, W k * ((Ah k)ᴴ * Ah k) * (W k)ᴴ := by
  let F : (K → Matrix (Fin m) (Fin m) ℂ) → Matrix (Fin m) (Fin m) ℂ := fun W =>
    ∑ k, W k * ((Ah k)ᴴ * Ah k) * (W k)ᴴ
  have hF : Continuous F := continuous_finsetSum _ fun k _ =>
    Continuous.matrix_mul (Continuous.matrix_mul (continuous_apply k) continuous_const)
      (Continuous.matrix_conjTranspose (continuous_apply k))
  have hcl : IsClosed (F '' {U : K → Matrix (Fin m) (Fin m) ℂ | ∀ k, (U k)ᴴ * U k = 1}) :=
    ((compact_units K m).image hF).isClosed
  have hmem : Aᴴ * A ∈ closure (F '' {U : K → Matrix (Fin m) (Fin m) ℂ | ∀ k, (U k)ᴴ * U k = 1}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hc : (0 : ℝ) < Fintype.card K + 1 := by positivity
    obtain ⟨W, hW, h⟩ := approx c hA (ε / 2 / (Fintype.card K + 1)) (by positivity)
    refine ⟨F W, ⟨W, hW, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt h ?_
    rw [mul_div_cancel₀ _ hc.ne']; linarith
  rw [hcl.closure_eq] at hmem
  obtain ⟨W, hW, h⟩ := hmem
  exact ⟨W, hW, h.symm⟩

lemma main_all {A : Matrix (Fin d) (Fin m) ℂ} {Ah : K → Matrix (Fin d) (Fin m) ℂ} (c : Cells A Ah) :
    ∃ W : K → Matrix (Fin m) (Fin m) ℂ, (∀ k, (W k)ᴴ * W k = 1) ∧
      Aᴴ * A = ∑ k, W k * ((Ah k)ᴴ * Ah k) * (W k)ᴴ := by
  by_cases h0 : A = 0
  · refine ⟨fun _ => 1, fun _ => by simp, ?_⟩
    have : ∀ k, Ah k = 0 := fun k => by
      ext i j
      by_cases h : c.lab i j = k
      · rw [c.val k i j h, h0]
      · rw [c.zero k i j h]; rfl
    simp [h0, this]
  · set s := (Aᴴ * A).trace.re with hs
    have hnn := (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg
    have hne : (Aᴴ * A).trace ≠ 0 := fun h => h0 (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 h)
    have hre := Complex.le_def.1 hnn
    have hspos : 0 < s := by
      refine lt_of_le_of_ne hre.1 fun h => hne (Complex.ext h.symm hre.2.symm)
    set r : ℂ := ((√s : ℝ) : ℂ)⁻¹ with hr
    have hrr : star r * r = ((s : ℝ) : ℂ)⁻¹ := by
      have : star r = r := by simp [hr]
      rw [this, hr, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hspos.le]
    have hs0 : ((s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hspos.ne'
    let c' : Cells (r • A) (fun k => r • Ah k) :=
      { lab := c.lab, Rs := c.Rs, Cs := c.Cs, lab_iff := c.lab_iff
        val := fun k i j h => by simp [c.val k i j h]
        zero := fun k i j h => by simp [c.zero k i j h] }
    have hg : ∀ X : Matrix (Fin d) (Fin m) ℂ, (r • X)ᴴ * (r • X) = ((s : ℝ) : ℂ)⁻¹ • (Xᴴ * X) := fun X => by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hrr]
    obtain ⟨W, hW, h⟩ := main_one c' (by
      rw [hg, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_inv, Complex.re_ofReal_mul, ← hs,
        inv_mul_cancel₀ hspos.ne'])
    refine ⟨W, hW, ?_⟩
    simp only [hg, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum] at h
    exact smul_right_injective _ (inv_ne_zero hs0) h

end Main
