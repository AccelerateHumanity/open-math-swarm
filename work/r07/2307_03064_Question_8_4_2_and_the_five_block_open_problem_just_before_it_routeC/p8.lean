
/-- `mu j X` is the `j`-th singular value of `X`, `j = 1, 2, ...`, in nonincreasing order and with
`mu j X = 0` when `j` exceeds the size of the matrix. (Mathlib's sequence starts at index `0`.) -/
noncomputable def mu {a b : ℕ} (j : ℕ) (X : Matrix (Fin a) (Fin b) ℂ) : ℝ :=
  (Matrix.toEuclideanLin X).singularValues (j - 1)

/-- A partitioning of the index rectangle of a `d × d'` matrix into `r` rectangular blocks.
Block `k` has `rows k` consecutive rows, starting after the first `rowStart k` ones, and `cols k`
consecutive columns, starting after the first `colStart k` ones; every position `(i, j)` lies in
exactly one block. -/
structure BlockPartition (d d' r : ℕ) where
  rowStart : Fin r → ℕ
  rows : Fin r → ℕ
  colStart : Fin r → ℕ
  cols : Fin r → ℕ
  row_le : ∀ k, rowStart k + rows k ≤ d
  col_le : ∀ k, colStart k + cols k ≤ d'
  cover : ∀ (i : Fin d) (j : Fin d'), ∃! k,
    (rowStart k ≤ (i : ℕ) ∧ (i : ℕ) < rowStart k + rows k) ∧
    (colStart k ≤ (j : ℕ) ∧ (j : ℕ) < colStart k + cols k)

/-- The block `A_k` of `A`, as a `rows k × cols k` matrix. -/
def BlockPartition.block {d d' r : ℕ} (P : BlockPartition d d' r) (A : Matrix (Fin d) (Fin d') ℂ)
    (k : Fin r) : Matrix (Fin (P.rows k)) (Fin (P.cols k)) ℂ := fun i j =>
  A ⟨P.rowStart k + i, lt_of_lt_of_le (Nat.add_lt_add_left i.2 _) (P.row_le k)⟩
    ⟨P.colStart k + j, lt_of_lt_of_le (Nat.add_lt_add_left j.2 _) (P.col_le k)⟩

/-- Coordinate inclusion of `n` consecutive coordinates. -/
def inc (s n d : ℕ) : Matrix (Fin d) (Fin n) ℂ := fun i a => if (i : ℕ) = s + a then 1 else 0

lemma inc_iso {s n d : ℕ} (h : s + n ≤ d) : (inc s n d)ᴴ * inc s n d = 1 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨s + a, lt_of_lt_of_le (Nat.add_lt_add_left a.2 _) h⟩]
  · simp only [Matrix.conjTranspose_apply, inc, Matrix.one_apply, if_true, star_one, one_mul]
    by_cases hab : a = b
    · simp [hab]
    · have : ¬ (s + (a:ℕ) = s + b) := fun h => hab (Fin.ext (by omega))
      rw [ite_eq_right this, ite_eq_right hab]
  · intro i _ hi
    have : ¬ ((i:ℕ) = s + a) := fun h => hi (Fin.ext h)
    simp [Matrix.conjTranspose_apply, inc, this]
  · simp

lemma inc_disj {s n s' n' d : ℕ} (h : ∀ i : Fin d, ¬ ((s ≤ (i:ℕ) ∧ (i:ℕ) < s + n) ∧ (s' ≤ (i:ℕ) ∧ (i:ℕ) < s' + n'))) :
    (inc s n d)ᴴ * inc s' n' d = 0 := by
  ext a b
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [Matrix.conjTranspose_apply, inc]
  by_cases h1 : (i:ℕ) = s + a
  · by_cases h2 : (i:ℕ) = s' + b
    · exact absurd ⟨⟨by omega, by have := a.2; omega⟩, ⟨by omega, by have := b.2; omega⟩⟩ (h i)
    · simp [h2]
  · simp [h1]

lemma ext_apply {d d' s n t p : ℕ} (hs : s + n ≤ d) (ht : t + p ≤ d') (A : Matrix (Fin d) (Fin d') ℂ)
    (X : Matrix (Fin n) (Fin p) ℂ)
    (hX : ∀ a b, X a b = A ⟨s + a, lt_of_lt_of_le (Nat.add_lt_add_left a.2 _) hs⟩
      ⟨t + b, lt_of_lt_of_le (Nat.add_lt_add_left b.2 _) ht⟩) (i : Fin d) (j : Fin d') :
    (inc s n d * X * (inc t p d')ᴴ) i j =
      if (s ≤ (i:ℕ) ∧ (i:ℕ) < s + n) ∧ (t ≤ (j:ℕ) ∧ (j:ℕ) < t + p) then A i j else 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, inc]
  split_ifs with h
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    rw [Finset.sum_eq_single (⟨(j:ℕ) - t, by omega⟩ : Fin p),
      Finset.sum_eq_single (⟨(i:ℕ) - s, by omega⟩ : Fin n)]
    · have e1 : (i:ℕ) = s + (i - s) := by omega
      have e2 : (j:ℕ) = t + (j - t) := by omega
      simp only [← e1, ← e2, if_true, star_one, mul_one, one_mul]
      rw [hX]
      congr 1 <;> exact Fin.ext (by simp only; omega)
    · intro a _ ha
      have : ¬ ((i:ℕ) = s + a) := fun h => ha (Fin.ext (by simp only; omega))
      simp [this]
    · simp
    · intro b _ hb
      have : ¬ ((j:ℕ) = t + b) := fun h => hb (Fin.ext (by simp only; omega))
      simp [this]
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    by_cases h2 : (j:ℕ) = t + b
    · rw [Finset.sum_eq_zero, zero_mul]
      intro a _
      have : ¬ ((i:ℕ) = s + a) := fun h1 => h
        ⟨⟨by omega, by have := a.2; omega⟩, ⟨by omega, by have := b.2; omega⟩⟩
      simp [this]
    · simp [h2]

lemma pythagoras {d d' r : ℕ} (P : BlockPartition d d' r) (A : Matrix (Fin d) (Fin d') ℂ) :
    ∃ U : ∀ k, Matrix (Fin d') (Fin (P.cols k)) ℂ, (∀ k, (U k)ᴴ * U k = 1) ∧
      Aᴴ * A = ∑ k, U k * ((P.block A k)ᴴ * P.block A k) * (U k)ᴴ := by
  let R := fun k => inc (P.rowStart k) (P.rows k) d
  let J := fun k => inc (P.colStart k) (P.cols k) d'
  have hR : ∀ k, (R k)ᴴ * R k = 1 := fun k => inc_iso (P.row_le k)
  have hJ : ∀ k, (J k)ᴴ * J k = 1 := fun k => inc_iso (P.col_le k)
  let B : Fin r → Matrix (Fin d) (Fin d') ℂ := fun k => R k * P.block A k * (J k)ᴴ
  have hB : ∀ k i j, B k i j = if (P.rowStart k ≤ (i:ℕ) ∧ (i:ℕ) < P.rowStart k + P.rows k) ∧
      (P.colStart k ≤ (j:ℕ) ∧ (j:ℕ) < P.colStart k + P.cols k) then A i j else 0 := fun k i j =>
    ext_apply (P.row_le k) (P.col_le k) A _ (fun _ _ => rfl) i j
  have hsum : ∑ k, B k = A := by
    ext i j
    obtain ⟨k, hk, huniq⟩ := P.cover i j
    rw [Matrix.sum_apply, Finset.sum_eq_single k]
    · rw [hB]; exact ite_eq_left hk
    · intro k' _ hne
      rw [hB]
      exact ite_eq_right fun h => hne (huniq k' h)
    · simp
  have hT : Tiled B (fun k => J k * (J k)ᴴ) := by
    refine ⟨fun k => by simp, fun k => ?_, fun k k' hk => ?_⟩
    · calc _ = R k * P.block A k * ((J k)ᴴ * J k) * (J k)ᴴ := by simp only [B, Matrix.mul_assoc]
        _ = _ := by rw [hJ, Matrix.mul_one]
    · by_cases h1 : ∃ i : Fin d, ((P.rowStart k ≤ (i:ℕ) ∧ (i:ℕ) < P.rowStart k + P.rows k) ∧
          (P.rowStart k' ≤ (i:ℕ) ∧ (i:ℕ) < P.rowStart k' + P.rows k'))
      · right
        obtain ⟨i, hi1, hi2⟩ := h1
        have : (J k)ᴴ * J k' = 0 := by
          refine inc_disj fun j hj => hk ?_
          exact (P.cover i j).unique ⟨hi1, hj.1⟩ ⟨hi2, hj.2⟩
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (J k)ᴴ, this]; simp
      · left
        have : (R k)ᴴ * R k' = 0 := inc_disj fun i hi => h1 ⟨i, hi⟩
        calc _ = J k * (P.block A k)ᴴ * ((R k)ᴴ * R k') * P.block A k' * (J k')ᴴ := by
              simp only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = 0 := by rw [this]; simp
  obtain ⟨W, w1, w2⟩ := main B _ hT
  refine ⟨fun k => W k * J k, fun k => ?_, ?_⟩
  · calc _ = (J k)ᴴ * ((W k)ᴴ * W k) * J k := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [w1, Matrix.mul_one, hJ]
  · rw [hsum] at w2
    rw [w2]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (B k)ᴴ * B k = J k * ((P.block A k)ᴴ * P.block A k) * (J k)ᴴ := by
      calc _ = J k * (P.block A k)ᴴ * ((R k)ᴴ * R k) * P.block A k * (J k)ᴴ := by
            simp only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = _ := by rw [hR]; simp only [Matrix.mul_assoc, Matrix.one_mul]
    rw [this]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

section weyl
open Module

lemma sv_norm {a b : ℕ} (T : EuclideanSpace ℂ (Fin b) →ₗ[ℂ] EuclideanSpace ℂ (Fin a)) :
    ∃ e : OrthonormalBasis (Fin b) ℂ (EuclideanSpace ℂ (Fin b)),
      ∀ x, ‖T x‖ ^ 2 = ∑ i : Fin b, T.singularValues i ^ 2 * ‖inner ℂ (e i) x‖ ^ 2 := by
  have hn : finrank ℂ (EuclideanSpace ℂ (Fin b)) = b := finrank_euclideanSpace_fin
  let hs := T.isSymmetric_adjoint_comp_self
  refine ⟨hs.eigenvectorBasis hn, fun x => ?_⟩
  set e := hs.eigenvectorBasis hn
  have h1 : (‖T x‖ ^ 2 : ℝ) = (inner ℂ x ((LinearMap.adjoint T ∘ₗ T) x)).re := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h1, ← e.sum_inner_mul_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : inner ℂ (e i) ((LinearMap.adjoint T ∘ₗ T) x) =
      ((hs.eigenvalues hn i : ℝ) : ℂ) * inner ℂ (e i) x := by
    rw [← hs (e i) x, hs.apply_eigenvectorBasis hn i, inner_smul_left]
    simp only [Complex.coe_algebraMap, Complex.conj_ofReal]
    rfl
  rw [h2, T.sq_singularValues_fin hn i, ← inner_conj_symm x (e i)]
  have : (starRingEnd ℂ) (inner ℂ (e i) x) * (((hs.eigenvalues hn i : ℝ) : ℂ) * inner ℂ (e i) x) =
      ((hs.eigenvalues hn i * ‖inner ℂ (e i) x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [← Complex.conj_mul']; ring
  rw [this, Complex.ofReal_re]

lemma sv_low {a b : ℕ} (T : EuclideanSpace ℂ (Fin b) →ₗ[ℂ] EuclideanSpace ℂ (Fin a)) (j : ℕ) :
    ∃ L : EuclideanSpace ℂ (Fin b) →ₗ[ℂ] (Fin j → ℂ), ∀ x, L x = 0 →
      ‖T x‖ ^ 2 ≤ T.singularValues j ^ 2 * ‖x‖ ^ 2 := by
  obtain ⟨e, he⟩ := sv_norm T
  refine ⟨LinearMap.pi fun a => if h : (a : ℕ) < b then (innerₛₗ ℂ (e ⟨a, h⟩)) else 0, fun x hx => ?_⟩
  rw [he, ← e.sum_sq_norm_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : (i:ℕ) < j
  · have := congrFun hx ⟨i, hi⟩
    simp only [LinearMap.pi_apply, i.2, dif_pos, Pi.zero_apply] at this
    have h0 : inner ℂ (e i) x = 0 := this
    simp [h0]
  · push Not at hi
    have := T.singularValues_antitone hi
    have := T.singularValues_nonneg i
    gcongr

lemma sv_high {a b : ℕ} (T : EuclideanSpace ℂ (Fin b) →ₗ[ℂ] EuclideanSpace ℂ (Fin a)) (j : ℕ) (hj : j < b) :
    ∃ F : (Fin (j + 1) → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin b), Function.Injective F ∧
      ∀ c, T.singularValues j ^ 2 * ‖F c‖ ^ 2 ≤ ‖T (F c)‖ ^ 2 := by
  obtain ⟨e, he⟩ := sv_norm T
  let ι : Fin (j + 1) → Fin b := Fin.castLE hj
  have hι : Function.Injective ι := Fin.castLE_injective hj
  have ho : Orthonormal ℂ (e ∘ ι) := e.orthonormal.comp ι hι
  refine ⟨Fintype.linearCombination ℂ (e ∘ ι), ?_, fun c => ?_⟩
  · exact linearIndependent_iff_injective_fintypeLinearCombination.mp ho.linearIndependent
  · rw [he, ← e.sum_sq_norm_inner_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : (i:ℕ) ≤ j
    · have := T.singularValues_antitone hi
      have := T.singularValues_nonneg j
      gcongr
    · have : inner ℂ (e i) (Fintype.linearCombination ℂ (e ∘ ι) c) = 0 := by
        rw [Fintype.linearCombination_apply, inner_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [inner_smul_right]
        have : i ≠ ι k := by
          rintro rfl
          exact hi (Nat.lt_succ_iff.mp k.2)
        rw [Function.comp, e.orthonormal.2 this, mul_zero]
      rw [this]; simp

lemma normsq {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℂ) (x : EuclideanSpace ℂ (Fin b)) :
    ((‖Matrix.toEuclideanLin X x‖ ^ 2 : ℝ) : ℂ) = star x.ofLp ⬝ᵥ ((Xᴴ * X) *ᵥ x.ofLp) := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (Matrix.toEuclideanLin X x)
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm,
    Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec] at h
  rw [h]
  push_cast
  rfl

lemma weyl {d d' r : ℕ} (c m : Fin r → ℕ) (A : Matrix (Fin d) (Fin d') ℂ)
    (B : ∀ k, Matrix (Fin (m k)) (Fin (c k)) ℂ) (U : ∀ k, Matrix (Fin d') (Fin (c k)) ℂ)
    (hU : ∀ k, (U k)ᴴ * U k = 1) (h : Aᴴ * A = ∑ k, U k * ((B k)ᴴ * B k) * (U k)ᴴ) (j : Fin r → ℕ) :
    (Matrix.toEuclideanLin A).singularValues (∑ k, j k) ^ 2 ≤
      ∑ k, (Matrix.toEuclideanLin (B k)).singularValues (j k) ^ 2 := by
  by_cases hJ : ∑ k, j k < d'
  swap
  · rw [LinearMap.singularValues_of_finrank_le _ (by rw [finrank_euclideanSpace_fin]; omega)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact Finset.sum_nonneg fun k _ => sq_nonneg _
  obtain ⟨F, hF, hF2⟩ := sv_high (Matrix.toEuclideanLin A) _ hJ
  choose L hL using fun k => sv_low (Matrix.toEuclideanLin (B k)) (j k)
  let G : (Fin (∑ k, j k + 1) → ℂ) →ₗ[ℂ] (∀ k, Fin (j k) → ℂ) :=
    LinearMap.pi fun k => (L k ∘ₗ Matrix.toEuclideanLin (U k)ᴴ) ∘ₗ F
  have hker : LinearMap.ker G ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_pi_fintype]
    simp
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hker
  set x := F v with hx
  have hx0 : 0 < ‖x‖ ^ 2 := by
    have : x ≠ 0 := fun h0 => hv0 (hF (by rw [← hx, h0, map_zero]))
    positivity
  have hG : ∀ k, L k (Matrix.toEuclideanLin (U k)ᴴ x) = 0 := fun k => congrFun hv k
  have hUn : ∀ k, ‖Matrix.toEuclideanLin (U k)ᴴ x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    intro k
    set y := Matrix.toEuclideanLin (U k)ᴴ x with hy
    have e1 : ‖Matrix.toEuclideanLin (U k) y‖ ^ 2 = ‖y‖ ^ 2 := by
      have a1 := normsq (U k) y
      have a2 := normsq (1 : Matrix (Fin (c k)) (Fin (c k)) ℂ) y
      rw [hU] at a1
      rw [Matrix.conjTranspose_one, Matrix.one_mul, ← a1] at a2
      have a3 : Matrix.toEuclideanLin (1 : Matrix (Fin (c k)) (Fin (c k)) ℂ) y = y := by
        rw [Matrix.toLpLin_apply, Matrix.one_mulVec]
      rw [a3] at a2
      exact_mod_cast a2.symm
    have e2 : ((‖y‖ ^ 2 : ℝ) : ℂ) = inner ℂ (Matrix.toEuclideanLin (U k) y) x := by
      have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) y
      push_cast
      refine Eq.trans this.symm ?_
      have e0 : LinearMap.adjoint (Matrix.toEuclideanLin (U k)) x = y := by
        rw [hy, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      rw [← LinearMap.adjoint_inner_right (Matrix.toEuclideanLin (U k)) y x, e0]
    have e3 : ‖y‖ ^ 2 ≤ ‖Matrix.toEuclideanLin (U k) y‖ * ‖x‖ := by
      have := norm_inner_le_norm (𝕜 := ℂ) (Matrix.toEuclideanLin (U k) y) x
      rw [← e2, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
      exact this
    have e4 : ‖Matrix.toEuclideanLin (U k) y‖ = ‖y‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e1
    rw [e4] at e3
    nlinarith [norm_nonneg y, norm_nonneg x, sq_nonneg (‖y‖ - ‖x‖)]
  have hA : ‖Matrix.toEuclideanLin A x‖ ^ 2 =
      ∑ k, ‖Matrix.toEuclideanLin (B k) (Matrix.toEuclideanLin (U k)ᴴ x)‖ ^ 2 := by
    have : ((‖Matrix.toEuclideanLin A x‖ ^ 2 : ℝ) : ℂ) =
        ((∑ k, ‖Matrix.toEuclideanLin (B k) (Matrix.toEuclideanLin (U k)ᴴ x)‖ ^ 2 : ℝ) : ℂ) := by
      rw [normsq, h, Matrix.sum_mulVec, dotProduct_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [normsq, Matrix.toLpLin_apply, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.conjTranspose_conjTranspose]
    exact_mod_cast this
  have hfin : (Matrix.toEuclideanLin A).singularValues (∑ k, j k) ^ 2 * ‖x‖ ^ 2 ≤
      (∑ k, (Matrix.toEuclideanLin (B k)).singularValues (j k) ^ 2) * ‖x‖ ^ 2 := by
    refine (hF2 v).trans ?_
    rw [← hx, hA, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => (hL k _ (hG k)).trans ?_
    exact mul_le_mul_of_nonneg_left (hUn k) (sq_nonneg _)
  exact le_of_mul_le_mul_right hfin hx0

end weyl

/-- **Answer to Question 8.4.2** of J.-C. Bourin and E.-Y. Lee, *A Journey into Matrix Analysis*
(arXiv:2307.03064; the question goes back to *A Pythagorean theorem for partitioned matrices*,
arXiv:2011.13261): "For which partitionings does Theorem 8.2.1 hold? For which partitionings does
Corollary 8.2.2 hold?" The statement is that both hold for *every* partitioning of a complex
`d × d'` matrix `A` into rectangular blocks `A_1, ..., A_r` (in particular for every partitioning
into five blocks, which the authors single out as an open problem):

* (Theorem 8.2.1) there are isometries `U_k ∈ M_{d', m_k}`, i.e. `U_k* U_k = 1`, where `m_k` is the
  number of columns of `A_k`, with `|A|² = ∑ U_k |A_k|² U_k*`;
* (Corollary 8.2.2) for all nonnegative integers `j_1, ..., j_r`,
  `μ_{j_1+...+j_r+1}(A)² ≤ ∑ μ_{j_k+1}(A_k)²`. -/
def Statement : Prop :=
  ∀ (d d' r : ℕ) (P : BlockPartition d d' r) (A : Matrix (Fin d) (Fin d') ℂ),
    (∃ U : ∀ k, Matrix (Fin d') (Fin (P.cols k)) ℂ,
      (∀ k, (U k)ᴴ * U k = 1) ∧
      absM A ^ 2 = ∑ k, U k * absM (P.block A k) ^ 2 * (U k)ᴴ) ∧
    (∀ j : Fin r → ℕ,
      mu (∑ k, j k + 1) A ^ 2 ≤ ∑ k, mu (j k + 1) (P.block A k) ^ 2)

theorem solution : Statement := by
  intro d d' r P A
  obtain ⟨U, hU, h⟩ := pythagoras P A
  refine ⟨⟨U, hU, ?_⟩, fun j => ?_⟩
  · simp only [absM_sq]
    exact h
  · simp only [mu, Nat.add_sub_cancel]
    exact weyl P.cols P.rows A (fun k => P.block A k) U hU h j

end Swarm
