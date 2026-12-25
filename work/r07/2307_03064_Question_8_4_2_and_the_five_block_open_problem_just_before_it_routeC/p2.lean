
lemma sum_cnt (τ : Fin N → κ) (w : Fin N → Fin n) :
    ∑ i, (w i : ℕ) = ∑ k, ∑ j, cnt τ w k j * (j : ℕ) := by
  have := prod_cnt (R := Multiplicative ℕ) τ w (fun _ j => Multiplicative.ofAdd (j : ℕ))
  have := congrArg Multiplicative.toAdd this
  simpa [toAdd_prod] using this

lemma iso_hw {τ : Fin N → κ} {l m : κ → Fin n → ℕ} {x t : (Fin N → Fin n) → ℂ}
    (hx : x ∈ Iso τ l) (ht : t ∈ HW τ m) (h : star x ⬝ᵥ t ≠ 0) :
    ∃ w' w : Fin N → Fin n, (∀ i, w' i ≤ w i) ∧ cnt τ w' = l ∧ cnt τ w = m := by
  obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 : x w ≠ 0 := by rintro h; simp [h] at hw
  have h2 : t w ≠ 0 := by rintro h; simp [h] at hw
  obtain ⟨w', a, b⟩ := iso_dom hx h1
  exact ⟨w', w, a, b, HW_supp ht h2⟩

lemma dot_tens {N : ℕ} {m n : Type*} [Fintype m] [Fintype n] (G : Fin N → Matrix m n ℂ)
    (x : (Fin N → n) → ℂ) (y : (Fin N → m) → ℂ) :
    star (tens G *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (tens (fun i => (G i)ᴴ) *ᵥ y) := by
  classical
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, tens_conjTranspose]

lemma gen_orth {τ : Fin N → κ} {l m : κ → Fin n → ℕ} (hlm : l ≠ m)
    {t t' : (Fin N → Fin n) → ℂ} (ht : t ∈ HW τ l) (ht' : t' ∈ HW τ m)
    (g g' : κ → Matrix (Fin n) (Fin n) ℂ) :
    star (tens (fun i => g (τ i)) *ᵥ t) ⬝ᵥ (tens (fun i => g' (τ i)) *ᵥ t') = 0 := by
  by_contra h
  have e1 : star (tens (fun i => ((g' (τ i))ᴴ * g (τ i))) *ᵥ t) ⬝ᵥ t' ≠ 0 := by
    rw [← tens_mul, ← Matrix.mulVec_mulVec, dot_tens]
    simpa using h
  have e2 : star (tens (fun i => ((g (τ i))ᴴ * g' (τ i))) *ᵥ t') ⬝ᵥ t ≠ 0 := by
    rw [← tens_mul, ← Matrix.mulVec_mulVec, dot_tens]
    intro h2
    apply h
    have := congrArg star h2
    rw [Matrix.star_dotProduct] at this
    simpa using this
  obtain ⟨w', w, hw, a, b⟩ := iso_hw (Submodule.subset_span ⟨fun k => (g' k)ᴴ * g k, t, ht, rfl⟩) ht' e1
  obtain ⟨v', v, hv, c, d⟩ := iso_hw (Submodule.subset_span ⟨fun k => (g k)ᴴ * g' k, t', ht', rfl⟩) ht e2
  have s1 : ∑ i, (w' i : ℕ) ≤ ∑ i, (w i : ℕ) := Finset.sum_le_sum fun i _ => hw i
  have s2 : ∑ i, (v' i : ℕ) ≤ ∑ i, (v i : ℕ) := Finset.sum_le_sum fun i _ => hv i
  have s3 : ∑ i, (w' i : ℕ) = ∑ i, (w i : ℕ) := by
    apply le_antisymm s1
    rw [sum_cnt τ v', sum_cnt τ v, c, d] at s2
    rw [sum_cnt τ w', sum_cnt τ w, a, b]
    exact s2
  replace s3 := (Finset.sum_eq_sum_iff_of_le (f := fun i => (w' i : ℕ)) (g := fun i => (w i : ℕ))
    (fun i _ => hw i)).mp s3
  have : w' = w := funext fun i => Fin.ext (s3 i (Finset.mem_univ i))
  exact hlm (by rw [← a, ← b, this])

lemma iso_orth {τ : Fin N → κ} {l m : κ → Fin n → ℕ} (hlm : l ≠ m)
    {x y : (Fin N → Fin n) → ℂ} (hx : x ∈ Iso τ l) (hy : y ∈ Iso τ m) : star x ⬝ᵥ y = 0 := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨g, t, ht, rfl⟩ := h
    induction hy using Submodule.span_induction with
    | mem y h =>
      obtain ⟨g', t', ht', rfl⟩ := h
      exact gen_orth hlm ht ht' g g'
    | zero => simp
    | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
    | smul c a _ ha => rw [dotProduct_smul, ha, smul_zero]
  | zero => simp
  | add a b _ _ ha hb => rw [star_add, add_dotProduct, ha, hb, add_zero]
  | smul c a _ ha => rw [star_smul, smul_dotProduct, ha, smul_zero]

lemma nat_min (P : ℕ → Prop) (h : ∃ n, P n) : ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun m hm => Nat.find_min h hm⟩

lemma exists_hw (τ : Fin N → κ) (K : Submodule ℂ ((Fin N → Fin n) → ℂ))
    (hK : ∀ (g : κ → Matrix (Fin n) (Fin n) ℂ), ∀ x ∈ K, tens (fun i => g (τ i)) *ᵥ x ∈ K)
    (h0 : ∃ x ∈ K, x ≠ 0) : ∃ t ∈ K, t ≠ 0 ∧ ∃ l, t ∈ HW τ l := by
  classical
  have e1 : ∃ h : ℕ, ∃ x ∈ K, ∃ w, x w ≠ 0 ∧ ∑ i, (w i : ℕ) = h := by
    obtain ⟨x, hx, hne⟩ := h0
    obtain ⟨w, hw⟩ := Function.ne_iff.mp hne
    exact ⟨_, x, hx, w, hw, rfl⟩
  obtain ⟨h0', ⟨x0, hx0, w0, a0, b0⟩, hmin⟩ := nat_min _ e1
  have e2 : ∃ c : ℕ, ∃ x ∈ K, ∃ w, x w ≠ 0 ∧ ∑ i, (w i : ℕ) = h0' ∧
      (univ.filter fun v => x v ≠ 0).card = c := by
    exact ⟨_, x0, hx0, w0, a0, b0, rfl⟩
  obtain ⟨c0, ⟨x, hx, w, hw, hwh, hc⟩, hcmin⟩ := nat_min _ e2
  have hd : ∀ d : κ → Fin n → ℂ, ∀ v, x v ≠ 0 → ∏ i, d (τ i) (v i) = ∏ i, d (τ i) (w i) := by
    intro d v hv
    by_contra hne
    let y := tens (fun i => (fun k => diagonal (d k)) (τ i)) *ᵥ x - (∏ i, d (τ i) (v i)) • x
    have hy : y ∈ K := sub_mem (hK (fun k => diagonal (d k)) x hx) (Submodule.smul_mem _ _ hx)
    have hyv : ∀ u, y u = (∏ i, d (τ i) (u i) - ∏ i, d (τ i) (v i)) * x u := by
      intro u
      simp only [y, tens_diag, Pi.sub_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      ring
    have hlt : (univ.filter fun u => y u ≠ 0).card < c0 := by
      rw [← hc]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨v, by simpa using hv, by simp [hyv]⟩
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hyv] at hu ⊢
        exact right_ne_zero_of_mul hu
    refine hcmin _ hlt ⟨y, hy, w, ?_, hwh, rfl⟩
    rw [hyv]
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hne)) hw
  have hcnt : ∀ v, x v ≠ 0 → cnt τ v = cnt τ w := by
    intro v hv
    funext k j
    have h3 := hd (fun k' j' => if k' = k ∧ j' = j then 2 else 1) v hv
    rw [prod_cnt τ v (fun k' j' => if k' = k ∧ j' = j then (2:ℂ) else 1),
      prod_cnt τ w (fun k' j' => if k' = k ∧ j' = j then (2:ℂ) else 1)] at h3
    have key : ∀ c : κ → Fin n → ℕ,
        ∏ k', ∏ j', (if k' = k ∧ j' = j then (2:ℂ) else 1) ^ c k' j' = 2 ^ c k j := by
      intro c
      rw [Finset.prod_eq_single k, Finset.prod_eq_single j]
      · simp
      · intro b _ hb; simp [hb]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    rw [key, key] at h3
    have h4 : ((2 ^ cnt τ v k j : ℕ) : ℂ) = ((2 ^ cnt τ w k j : ℕ) : ℂ) := by push_cast; exact h3
    exact Nat.pow_right_injective le_rfl (Nat.cast_injective h4)
  refine ⟨x, hx, fun h => hw (by simp [h]), cnt τ w, fun b hb => ?_⟩
  funext v
  rw [Pi.smul_apply, smul_eq_mul]
  have hh : ∀ u, x u ≠ 0 → ∑ i, (u i : ℕ) = h0' := by
    intro u hxu
    rw [sum_cnt τ u, hcnt u hxu, ← sum_cnt τ w, hwh]
  have hle : ∀ u, tens (fun i => b (τ i)) v u ≠ 0 → ∀ i, v i ≤ u i := by
    intro u hu i
    by_contra hlt
    push Not at hlt
    exact hu (Finset.prod_eq_zero (Finset.mem_univ i) (hb (τ i) _ _ hlt))
  have hlt : ∀ u, u ≠ v → (∀ i, v i ≤ u i) → ∑ i, (v i : ℕ) < ∑ i, (u i : ℕ) := by
    intro u huv hle
    apply Finset.sum_lt_sum (f := fun i => (v i : ℕ)) (g := fun i => (u i : ℕ)) (fun i _ => hle i)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp huv
    exact ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) (fun h => hi (Fin.ext h.symm))⟩
  by_cases hv : x v = 0
  · rw [hv, mul_zero]
    by_contra hne
    obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hxu : x u ≠ 0 := right_ne_zero_of_mul hu
    have huv : u ≠ v := by rintro rfl; exact hxu hv
    have h1 := hlt u huv (hle u (left_ne_zero_of_mul hu))
    rw [hh u hxu] at h1
    exact hmin _ h1 ⟨_, hK b x hx, v, hne, rfl⟩
  · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single v]
    · rw [← hcnt v hv, ← prod_cnt τ v (fun k j => b k j j)]
      rfl
    · intro u _ huv
      by_contra hu
      have h1 := hlt u huv (hle u (left_ne_zero_of_mul hu))
      rw [hh u (right_ne_zero_of_mul hu), hh v hv] at h1
      exact lt_irrefl _ h1
    · simp

lemma iso_total (τ : Fin N → κ) (x : (Fin N → Fin n) → ℂ)
    (h : ∀ l, (∀ k j, l k j ≤ N) → ∀ y ∈ Iso τ l, star y ⬝ᵥ x = 0) : x = 0 := by
  by_contra hx
  let K : Submodule ℂ ((Fin N → Fin n) → ℂ) :=
    { carrier := {x | ∀ l, (∀ k j, l k j ≤ N) → ∀ y ∈ Iso τ l, star y ⬝ᵥ x = 0}
      add_mem' := fun ha hb l hl y hy => by rw [dotProduct_add, ha l hl y hy, hb l hl y hy, add_zero]
      zero_mem' := fun l hl y hy => by simp
      smul_mem' := fun c a ha l hl y hy => by rw [dotProduct_smul, ha l hl y hy, smul_zero] }
  obtain ⟨t, htK, ht0, l, htl⟩ := exists_hw τ K (fun g x hx l hl y hy => by
    have := hx l hl _ (iso_inv hy (fun k => (g k)ᴴ))
    rw [dot_tens] at this
    simpa using this) ⟨x, h, hx⟩
  obtain ⟨w, hw⟩ := Function.ne_iff.mp ht0
  have hl := HW_supp htl hw
  have := htK l (fun k j => by
    rw [← hl]; exact (Finset.card_filter_le _ _).trans (by simp)) t
    (Submodule.subset_span ⟨fun _ => 1, t, htl, by rw [tens_one, Matrix.one_mulVec]⟩)
  rw [dotProduct_star_self_eq_zero] at this
  exact ht0 this

lemma exists_prj {X : Type} [Fintype X] [DecidableEq X] (K : Submodule ℂ (X → ℂ)) :
    ∃ P : Matrix X X ℂ, Pᴴ = P ∧ (∀ x, P *ᵥ x ∈ K) ∧ ∀ x ∈ K, P *ᵥ x = x := by
  let K' : Submodule ℂ (EuclideanSpace ℂ X) := K.comap (WithLp.linearEquiv 2 ℂ (X → ℂ)).toLinearMap
  let T : EuclideanSpace ℂ X →ₗ[ℂ] EuclideanSpace ℂ X := K'.starProjection.toLinearMap
  have hT : Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm T) = T := by simp
  have hap : ∀ x, (Matrix.toEuclideanLin.symm T) *ᵥ x = WithLp.ofLp (T (WithLp.toLp 2 x)) := by
    intro x
    have h1 := congrArg (fun S : EuclideanSpace ℂ X →ₗ[ℂ] EuclideanSpace ℂ X =>
      WithLp.ofLp (S (WithLp.toLp 2 x))) hT
    simp only [Matrix.toLpLin_apply] at h1
    exact h1
  refine ⟨Matrix.toEuclideanLin.symm T, ?_, fun x => ?_, fun x hx => ?_⟩
  · have : (Matrix.toEuclideanLin.symm T).IsHermitian := by
      rw [← Matrix.isSymmetric_toEuclideanLin_iff, hT]
      exact K'.starProjection_isSymmetric
    exact this
  · rw [hap]
    exact (K'.starProjection_apply_mem (WithLp.toLp 2 x) : _)
  · rw [hap]
    have : T (WithLp.toLp 2 x) = WithLp.toLp 2 x := K'.starProjection_eq_self_iff.mpr hx
    rw [this]

/-- the matrix of the orthogonal projection onto `K`. -/
noncomputable def prj {X : Type} [Fintype X] [DecidableEq X] (K : Submodule ℂ (X → ℂ)) :
    Matrix X X ℂ := (exists_prj K).choose

section prj
variable {X : Type} [Fintype X] [DecidableEq X] (K : Submodule ℂ (X → ℂ))
lemma prj_herm : (prj K)ᴴ = prj K := (exists_prj K).choose_spec.1
lemma prj_mem (x) : prj K *ᵥ x ∈ K := (exists_prj K).choose_spec.2.1 x
lemma prj_eq {x} (hx : x ∈ K) : prj K *ᵥ x = x := (exists_prj K).choose_spec.2.2 x hx

lemma prj_idem : prj K * prj K = prj K := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, prj_eq K (prj_mem K _)]

lemma prj_comm (M : Matrix X X ℂ) (h1 : ∀ x ∈ K, M *ᵥ x ∈ K) (h2 : ∀ x ∈ K, Mᴴ *ᵥ x ∈ K) :
    prj K * M = M * prj K := by
  have a : ∀ M : Matrix X X ℂ, (∀ x ∈ K, M *ᵥ x ∈ K) → prj K * (M * prj K) = M * prj K := by
    intro M h
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, prj_eq K (h _ (prj_mem K _))]
  have b := congrArg Matrix.conjTranspose (a _ h2)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, prj_herm] at b
  rw [← b, Matrix.mul_assoc, a M h1]

lemma prj_trace : (prj K).trace = Module.finrank ℂ K := by
  have : LinearMap.IsProj K (Matrix.toLin' (prj K)) :=
    ⟨fun x => by rw [Matrix.toLin'_apply]; exact prj_mem K x,
     fun x hx => by rw [Matrix.toLin'_apply]; exact prj_eq K hx⟩
  rw [← this.trace, Matrix.trace_toLin'_eq]

lemma prj_diag (i : X) : (prj K i i) = ((∑ j, ‖prj K j i‖ ^ 2 : ℝ) : ℂ) := by
  conv_lhs => rw [← prj_idem K]
  rw [Matrix.mul_apply]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  have : prj K i j = star (prj K j i) := by
    conv_lhs => rw [← prj_herm K]
    rfl
  rw [this]
  simpa using Complex.conj_mul' (prj K j i)
end prj
