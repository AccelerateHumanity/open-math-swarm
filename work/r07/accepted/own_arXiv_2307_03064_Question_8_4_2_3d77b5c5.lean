import Mathlib

namespace Swarm

set_option linter.unusedSectionVars false

open Matrix Finset
open scoped InnerProductSpace ComplexOrder

/-! ### The statement -/

/-- A partition of the index rectangle of a `d × d'` matrix into `r` rectangular blocks. Block `k` has size
`n k × m k` with `n k, m k ≥ 1`, and occupies the consecutive rows `row k, ..., row k + n k - 1` and the consecutive
columns `col k, ..., col k + m k - 1` (counted from `0`). Every position lies in exactly one block. -/
structure BlockPartition (d d' r : ℕ) where
  /-- first row of a block -/
  row : Fin r → ℕ
  /-- first column of a block -/
  col : Fin r → ℕ
  /-- number of rows of a block -/
  n : Fin r → ℕ
  /-- number of columns of a block -/
  m : Fin r → ℕ
  n_pos : ∀ k, 0 < n k
  m_pos : ∀ k, 0 < m k
  row_le : ∀ k, row k + n k ≤ d
  col_le : ∀ k, col k + m k ≤ d'
  tile : ∀ (i : Fin d) (j : Fin d'), ∃! k : Fin r,
    (row k ≤ i ∧ (i : ℕ) < row k + n k) ∧ (col k ≤ j ∧ (j : ℕ) < col k + m k)

/-- The block `A_k` of the matrix `A`, as a matrix of size `n k × m k`. -/
def BlockPartition.block {d d' r : ℕ} (B : BlockPartition d d' r) (A : Matrix (Fin d) (Fin d') ℂ) (k : Fin r) :
    Matrix (Fin (B.n k)) (Fin (B.m k)) ℂ :=
  Matrix.of fun i j => A ⟨B.row k + i, by have := B.row_le k; have := i.2; omega⟩
    ⟨B.col k + j, by have := B.col_le k; have := j.2; omega⟩

open scoped MatrixOrder in
/-- The absolute value `|X| = (X* X)^{1/2}` of a rectangular matrix. -/
noncomputable def absM {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  CFC.sqrt (Xᴴ * X)

/-- The singular values `μ_1(X) ≥ μ_2(X) ≥ ...` of a matrix, numbered from `1` as in the paper and equal to `0`
beyond the matrix size. (Mathlib numbers them from `0`.) -/
noncomputable def mu {n m : ℕ} (j : ℕ) (X : Matrix (Fin n) (Fin m) ℂ) : ℝ :=
  (Matrix.toEuclideanLin X).singularValues (j - 1)

/-- J.-C. Bourin, E.-Y. Lee, *A Journey into Matrix Analysis*, arXiv:2307.03064, Question 8.4.2: "For which
partitionings does Theorem 8.2.1 hold? For which partitionings does Corollary 8.2.2 hold?" (five blocks being named as
open). The statement answers: for every partitioning into rectangular blocks. That is, for every such partitioning of a
complex `d × d'` matrix `A` into blocks `A_k` of size `n_k × m_k`:
(Theorem 8.2.1) there are isometries `U_k` in `M_{d', m_k}` with `|A|^2 = ∑ k, U_k |A_k|^2 U_k*`;
(Corollary 8.2.2) for all nonnegative integers `j_1, ..., j_r`,
`μ_{j_1+...+j_r+1}(A)^2 ≤ ∑ k, μ_{j_k+1}(A_k)^2`. -/
def Statement : Prop :=
  ∀ (d d' r : ℕ) (B : BlockPartition d d' r) (A : Matrix (Fin d) (Fin d') ℂ),
    (∃ U : (k : Fin r) → Matrix (Fin d') (Fin (B.m k)) ℂ,
      (∀ k, (U k)ᴴ * U k = 1) ∧
      absM A ^ 2 = ∑ k, U k * absM (B.block A k) ^ 2 * (U k)ᴴ) ∧
    (∀ j : Fin r → ℕ, mu ((∑ k, j k) + 1) A ^ 2 ≤ ∑ k, mu (j k + 1) (B.block A k) ^ 2)

/-! ### Tensor power operators -/

section Tensor

variable {K : Type} [Fintype K] [DecidableEq K] {N d m l : ℕ}

/-- Functions on words of length `N` in `m` letters. -/
abbrev E (N m : ℕ) := EuclideanSpace ℂ (Fin N → Fin m)

/-- The operator with entries `∏ a, g (w a) (i a) (j a)`. -/
noncomputable def T (w : Fin N → K) (g : K → Matrix (Fin d) (Fin m) ℂ) : E N m →ₗ[ℂ] E N d where
  toFun x := WithLp.toLp 2 fun i => ∑ j, (∏ a, g (w a) (i a) (j a)) * x j
  map_add' x y := by
    ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

lemma T_apply (w : Fin N → K) (g : K → Matrix (Fin d) (Fin m) ℂ) (x : E N m) (i) :
    T w g x i = ∑ j, (∏ a, g (w a) (i a) (j a)) * x j := rfl

lemma T_mul (w : Fin N → K) (g : K → Matrix (Fin d) (Fin m) ℂ) (h : K → Matrix (Fin m) (Fin l) ℂ)
    (x : E N l) : T w (fun k => g k * h k) x = T w g (T w h x) := by
  ext i
  simp only [T_apply, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.sum_mul, Finset.mul_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring

lemma T_inner (w : Fin N → K) (g : K → Matrix (Fin d) (Fin m) ℂ) (x : E N m) (y : E N d) :
    ⟪T w g x, y⟫_ℂ = ⟪x, T w (fun k => (g k)ᴴ) y⟫_ℂ := by
  simp only [PiLp.inner_apply, T_apply, RCLike.inner_apply, map_sum, map_mul, map_prod,
    Finset.mul_sum, Finset.sum_mul, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  simp only [RCLike.star_def]
  ring

lemma T_one (w : Fin N → K) (x : E N m) :
    T w (fun _ => (1 : Matrix (Fin m) (Fin m) ℂ)) x = x := by
  ext i
  rw [T_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hj
    rw [Finset.prod_eq_zero (Finset.mem_univ a), zero_mul]
    exact Matrix.one_apply_ne (Ne.symm ha)
  · simp

lemma T_isom (w : Fin N → K) (g : K → Matrix (Fin m) (Fin m) ℂ) (hg : ∀ k, (g k)ᴴ * g k = 1)
    (x y : E N m) : ⟪T w g x, T w g y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [T_inner, ← T_mul]; simp only [hg, T_one]

lemma T_norm (w : Fin N → K) (g : K → Matrix (Fin m) (Fin m) ℂ) (hg : ∀ k, (g k)ᴴ * g k = 1)
    (x : E N m) : ‖T w g x‖ = ‖x‖ := by
  have := T_isom w g hg x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
  have h2 : ‖T w g x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

lemma T_cont (w : Fin N → K) :
    Continuous fun p : (K → Matrix (Fin d) (Fin m) ℂ) × E N m => T w p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine continuous_finsetSum _ fun j _ => Continuous.mul (continuous_finsetProd _ fun a _ => ?_) ?_
  · exact ((continuous_apply (j a)).comp ((continuous_apply (i a)).comp
      ((continuous_apply (w a)).comp continuous_fst)))
  · exact (PiLp.continuous_apply 2 _ j).comp continuous_snd

/-- The content of a word. -/
def cnt (w : Fin N → K) (j : Fin N → Fin m) (c : K × Fin m) : ℕ :=
  (univ.filter fun a => (w a, j a) = c).card

lemma prod_cnt {M : Type*} [CommMonoid M] (w : Fin N → K) (j : Fin N → Fin m) (t : K × Fin m → M) :
    ∏ a, t (w a, j a) = ∏ c, t c ^ cnt w j c := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun a => (w a, j a))
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [cnt, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]

/-- The weight character. -/
noncomputable def chi (L : K × Fin m → ℕ) (g : K → Matrix (Fin m) (Fin m) ℂ) : ℂ :=
  ∏ c, (g c.1 c.2 c.2) ^ L c

/-- Upper triangular tuples. -/
def UT (R : K → Matrix (Fin m) (Fin m) ℂ) : Prop := ∀ k i j, j < i → R k i j = 0

/-- Highest weight vectors of weight `L`. -/
noncomputable def HW (w : Fin N → K) (L : K × Fin m → ℕ) : Submodule ℂ (E N m) where
  carrier := {b | ∀ R, UT R → T w R b = chi L R • b}
  add_mem' ha hb R hR := by rw [map_add, ha R hR, hb R hR, smul_add]
  zero_mem' R _ := by simp
  smul_mem' c x hx R hR := by rw [map_smul, hx R hR, smul_comm]

/-- The invariant subspace generated by the highest weight vectors. -/
noncomputable def II (w : Fin N → K) (L : K × Fin m → ℕ) : Submodule ℂ (E N m) :=
  Submodule.span ℂ {x | ∃ g, ∃ b ∈ HW w L, x = T w g b}

lemma II_inv (w : Fin N → K) (L : K × Fin m → ℕ) (g) {x} (hx : x ∈ II w L) : T w g x ∈ II w L := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, b, hb, rfl⟩ := hx
    rw [← T_mul]
    exact Submodule.subset_span ⟨_, b, hb, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

lemma perp_inv (w : Fin N → K) (W : Submodule ℂ (E N m)) (hW : ∀ g, ∀ x ∈ W, T w g x ∈ W) (g)
    {x} (hx : x ∈ Wᗮ) : T w g x ∈ Wᗮ := by
  rw [Submodule.mem_orthogonal'] at hx ⊢
  intro u hu
  rw [T_inner]
  exact hx _ (hW _ _ hu)

lemma HW_supp (w : Fin N → K) (L : K × Fin m → ℕ) {b} (hb : b ∈ HW w L) (j) (hj : cnt w j ≠ L) :
    b j = 0 := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 hj
  set R : K → Matrix (Fin m) (Fin m) ℂ := fun k => Matrix.diagonal fun i => if (k, i) = c then 2 else 1
    with hR
  have h1 := hb R (fun k i j hij => Matrix.diagonal_apply_ne _ hij.ne')
  have h2 := congrArg (fun v : E N m => v j) h1
  simp only [T_apply, PiLp.smul_apply, smul_eq_mul] at h2
  rw [Finset.sum_eq_single j] at h2
  · have h3 : ∏ a, R (w a) (j a) (j a) = 2 ^ cnt w j c := by
      have := prod_cnt (M := ℂ) w j (fun c' => if c' = c then 2 else 1)
      simp only [hR, Matrix.diagonal_apply_eq]
      rw [this, Finset.prod_eq_single c] <;> simp +contextual
    have h4 : chi L R = 2 ^ L c := by
      simp only [chi, hR, Matrix.diagonal_apply_eq, Prod.mk.eta]
      rw [Finset.prod_eq_single c] <;> simp +contextual
    rw [h3, h4] at h2
    by_contra hne
    have h5 := mul_right_cancel₀ hne h2
    have h6 : (2 : ℕ) ^ cnt w j c = 2 ^ L c := by exact_mod_cast h5
    exact hc (Nat.pow_right_injective le_rfl h6)
  · intro j' _ hj'
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hj'
    rw [Finset.prod_eq_zero (Finset.mem_univ a), zero_mul]
    exact Matrix.diagonal_apply_ne _ (Ne.symm ha)
  · simp

end Tensor

/-! ### QR decomposition -/

lemma qr {m : ℕ} (G : Matrix (Fin m) (Fin m) ℂ) :
    ∃ U R : Matrix (Fin m) (Fin m) ℂ, Uᴴ * U = 1 ∧ (∀ i j, j < i → R i j = 0) ∧ G = U * R := by
  let f : Fin m → EuclideanSpace ℂ (Fin m) := fun j => WithLp.toLp 2 fun i => G i j
  have hc : Module.finrank ℂ (EuclideanSpace ℂ (Fin m)) = Fintype.card (Fin m) := by simp
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis hc f
  let U : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => b j i
  have hU : Uᴴ * U = 1 := by
    ext i j
    have := orthonormal_iff_ite.1 b.orthonormal i j
    simp only [PiLp.inner_apply, RCLike.inner_apply] at this
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, U, Matrix.of_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun x _ => by simp [mul_comm]
  refine ⟨U, Uᴴ * G, hU, ?_, ?_⟩
  · intro i j hij
    have := InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular hc f hij
    simp only [PiLp.inner_apply, RCLike.inner_apply] at this
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun x _ => by simp [mul_comm, f, b]
  · rw [← Matrix.mul_assoc, mul_eq_one_comm.1 hU, Matrix.one_mul]

/-! ### Overlap of highest weight subspaces -/

section Overlap

open scoped Matrix.Norms.L2Operator

variable {K K0 : Type} [Fintype K] [DecidableEq K] [Fintype K0] [DecidableEq K0] {N m : ℕ}

lemma unit_entry {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ} (hU : Uᴴ * U = 1) (i j) : ‖U i j‖ ≤ 1 :=
  entry_norm_bound_of_unitary (Matrix.mem_unitaryGroup_iff'.2 hU) i j

lemma compact_unit (m : ℕ) : IsCompact {U : Matrix (Fin m) (Fin m) ℂ | Uᴴ * U = 1} := by
  have h1 : IsCompact (Set.pi Set.univ fun _ : Fin m => Set.pi Set.univ fun _ : Fin m =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine IsCompact.of_isClosed_subset h1 ?_ ?_
  · exact isClosed_eq (Continuous.matrix_mul (Continuous.matrix_conjTranspose continuous_id)
      continuous_id) continuous_const
  · intro U hU i _ j _
    simpa using unit_entry hU i j

lemma compact_units (K : Type) (m : ℕ) :
    IsCompact {U : K → Matrix (Fin m) (Fin m) ℂ | ∀ k, (U k)ᴴ * U k = 1} := by
  have := isCompact_univ_pi fun _ : K => compact_unit m
  convert this using 1
  ext U; simp [Set.mem_pi]

lemma compact_sph (S : Submodule ℂ (E N m)) : IsCompact {b : E N m | b ∈ S ∧ ‖b‖ = 1} := by
  have h1 : IsCompact (Metric.sphere (0 : E N m) 1) := isCompact_sphere _ _
  refine IsCompact.of_isClosed_subset h1 ?_ ?_
  · exact (Submodule.isClosed_of_finiteDimensional S).inter (isClosed_eq continuous_norm continuous_const)
  · intro b hb; simpa using hb.2

lemma qrT (w : Fin N → K) (L : K × Fin m → ℕ) (g : K → Matrix (Fin m) (Fin m) ℂ) {b}
    (hb : b ∈ HW w L) : ∃ U R : K → Matrix (Fin m) (Fin m) ℂ, (∀ k, (U k)ᴴ * U k = 1) ∧ UT R ∧
      (∀ k, g k = U k * R k) ∧ T w g b = chi L R • T w U b := by
  choose U R h1 h2 h3 using fun k => qr (g k)
  refine ⟨U, R, h1, h2, h3, ?_⟩
  rw [show g = fun k => U k * R k from funext h3, T_mul, hb R h2, map_smul]

/-- Squared column norm. -/
noncomputable def cs {d : ℕ} (G : Matrix (Fin d) (Fin m) ℂ) (i : Fin m) : ℝ := ∑ l, ‖G l i‖ ^ 2

lemma cs_eq {d : ℕ} (G : Matrix (Fin d) (Fin m) ℂ) (i : Fin m) : cs G i = ((Gᴴ * G) i i).re := by
  simp only [cs, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma cs_unit (U R : Matrix (Fin m) (Fin m) ℂ) (hU : Uᴴ * U = 1) (i) : cs (U * R) i = cs R i := by
  rw [cs_eq, cs_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU,
    Matrix.one_mul]

lemma diag_le_cs (R : Matrix (Fin m) (Fin m) ℂ) (i) : ‖R i i‖ ^ 2 ≤ cs R i :=
  Finset.single_le_sum (f := fun l => ‖R l i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)

lemma cs_nonneg (R : Matrix (Fin m) (Fin m) ℂ) (i) : 0 ≤ cs R i :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma chi_le (L : K × Fin m → ℕ) (g U R : K → Matrix (Fin m) (Fin m) ℂ)
    (hU : ∀ k, (U k)ᴴ * U k = 1) (hg : ∀ k, g k = U k * R k) :
    ‖chi L R‖ ^ 2 ≤ Real.exp (∑ c, L c * (cs (g c.1) c.2 - 1)) := by
  rw [Real.exp_sum, chi, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun c _ => ?_
  rw [norm_pow, ← pow_mul, mul_comm, pow_mul, Real.exp_nat_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  refine (diag_le_cs _ _).trans ?_
  rw [hg, cs_unit _ _ (hU _)]
  linarith [Real.add_one_le_exp (cs (R c.1) c.2 - 1)]

lemma overlap_max (w : Fin N → K) (π : K → K0) (L0 : K0 × Fin m → ℕ) (L : K × Fin m → ℕ)
    (h : ¬ (II (π ∘ w) L0 ⟂ II w L)) :
    ∃ (U0 : K0 → Matrix (Fin m) (Fin m) ℂ) (U : K → Matrix (Fin m) (Fin m) ℂ),
      (∀ k, (U0 k)ᴴ * U0 k = 1) ∧ (∀ k, (U k)ᴴ * U k = 1) ∧
      ∀ h' g : K0 → Matrix (Fin m) (Fin m) ℂ, (∀ k, (h' k)ᴴ * g k = 1) →
        0 ≤ ∑ c, L0 c * (cs (h' c.1 * U0 c.1) c.2 - 1) + ∑ c, L c * (cs (g (π c.1) * U c.1) c.2 - 1) := by
  rw [II, II, Submodule.isOrtho_span] at h
  push Not at h
  obtain ⟨_, ⟨g0, b0, hb0, rfl⟩, _, ⟨g, b, hb, rfl⟩, hne⟩ := h
  obtain ⟨V0, R0, hV0, -, -, e0⟩ := qrT (π ∘ w) L0 g0 hb0
  obtain ⟨V, R, hV, -, -, e⟩ := qrT w L g hb
  rw [e0, e, inner_smul_left, inner_smul_right] at hne
  have hne' : ⟪T (π ∘ w) V0 b0, T w V b⟫_ℂ ≠ 0 := fun h => hne (by rw [h]; simp)
  have hb0' : b0 ≠ 0 := by rintro rfl; simp at hne'
  have hb' : b ≠ 0 := by rintro rfl; simp at hne'
  let f : ((K0 → Matrix (Fin m) (Fin m) ℂ) × E N m) × ((K → Matrix (Fin m) (Fin m) ℂ) × E N m) → ℝ :=
    fun p => ‖⟪T (π ∘ w) p.1.1 p.1.2, T w p.2.1 p.2.2⟫_ℂ‖
  have hf : Continuous f := by
    refine Continuous.norm (Continuous.inner ?_ ?_)
    · exact (T_cont (π ∘ w)).comp continuous_fst
    · exact (T_cont w).comp continuous_snd
  have hC := ((compact_units K0 m).prod (compact_sph (HW (π ∘ w) L0))).prod
    ((compact_units K m).prod (compact_sph (HW w L)))
  have hu : ∀ {x : E N m}, x ≠ 0 → ‖((‖x‖ : ℂ)⁻¹) • x‖ = 1 := fun {x} hx => by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  have hmem : ((V0, (‖b0‖ : ℂ)⁻¹ • b0), (V, (‖b‖ : ℂ)⁻¹ • b)) ∈
      ({U : K0 → Matrix (Fin m) (Fin m) ℂ | ∀ k, (U k)ᴴ * U k = 1} ×ˢ
        {b : E N m | b ∈ HW (π ∘ w) L0 ∧ ‖b‖ = 1}) ×ˢ
      ({U : K → Matrix (Fin m) (Fin m) ℂ | ∀ k, (U k)ᴴ * U k = 1} ×ˢ
        {b : E N m | b ∈ HW w L ∧ ‖b‖ = 1}) :=
    ⟨⟨hV0, Submodule.smul_mem _ _ hb0, hu hb0'⟩, ⟨hV, Submodule.smul_mem _ _ hb, hu hb'⟩⟩
  obtain ⟨⟨⟨U0, x0⟩, ⟨U, x⟩⟩, ⟨⟨hU0, hx0, nx0⟩, ⟨hU, hx, nx⟩⟩, hmax⟩ :=
    hC.exists_isMaxOn ⟨_, hmem⟩ hf.continuousOn
  have hpos : 0 < ‖⟪T (π ∘ w) U0 x0, T w U x⟫_ℂ‖ := by
    refine lt_of_lt_of_le ?_ (hmax hmem)
    simp only [f, map_smul, inner_smul_left, inner_smul_right, norm_mul]
    have := norm_pos_iff.2 hne'
    have := norm_pos_iff.2 hb0'
    have := norm_pos_iff.2 hb'
    simp only [RCLike.norm_conj, norm_inv, Complex.norm_real, norm_norm]
    positivity
  refine ⟨U0, U, hU0, hU, fun h' g hg => ?_⟩
  obtain ⟨W0, S0, hW0, -, eS0, e0⟩ := qrT (π ∘ w) L0 (fun k => h' k * U0 k) hx0
  obtain ⟨W, S, hW, -, eS, e⟩ := qrT w L (fun k => g (π k) * U k) hx
  have key : ⟪T (π ∘ w) (fun k => h' k * U0 k) x0, T w (fun k => g (π k) * U k) x⟫_ℂ
      = ⟪T (π ∘ w) U0 x0, T w U x⟫_ℂ := by
    rw [T_mul, T_mul w (fun k => g (π k)) U, T_inner]
    congr 1
    change T (π ∘ w) (fun k => (h' k)ᴴ) (T (π ∘ w) g _) = _
    rw [← T_mul]; simp only [hg, T_one]
  have hle := hmax (show ((W0, x0), (W, x)) ∈ _ from ⟨⟨hW0, hx0, nx0⟩, ⟨hW, hx, nx⟩⟩)
  simp only [f, Set.mem_ofPred_eq] at hle
  rw [e0, e, inner_smul_left, inner_smul_right] at key
  have k2 := congrArg norm key
  rw [norm_mul, norm_mul, RCLike.norm_conj] at k2
  have h1 : 1 ≤ ‖chi L0 S0‖ * ‖chi L S‖ := by
    by_contra hlt
    push Not at hlt
    have : ‖chi L0 S0‖ * (‖chi L S‖ * ‖⟪T (π ∘ w) W0 x0, T w W x⟫_ℂ‖) ≤
        (‖chi L0 S0‖ * ‖chi L S‖) * ‖⟪T (π ∘ w) U0 x0, T w U x⟫_ℂ‖ := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hle (by positivity)
    nlinarith
  have h2 : 1 ≤ ‖chi L0 S0‖ ^ 2 * ‖chi L S‖ ^ 2 := by
    rw [← mul_pow]; exact one_le_pow₀ h1
  have h3 := h2.trans (mul_le_mul (chi_le L0 _ _ _ hW0 eS0) (chi_le L _ _ _ hW eS)
    (by positivity) (by positivity))
  rw [← Real.exp_add] at h3
  exact Real.one_le_exp_iff.1 h3

lemma entry_deriv (A B X : Matrix (Fin m) (Fin m) ℂ) (f : ℂ → Matrix (Fin m) (Fin m) ℂ)
    (hf : HasDerivAt f X 0) (i : Fin m) :
    HasDerivAt (fun s : ℂ => (A * f s * B) i i) ((A * X * B) i i) 0 := by
  let ℓ : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun Y => (A * Y * B) i i
      map_add' := fun Y Z => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c Y => by simp }
  exact (LinearMap.toContinuousLinearMap ℓ).hasFDerivAt.comp_hasDerivAt (0 : ℂ) hf

lemma cs_exp (X U : Matrix (Fin m) (Fin m) ℂ) (hX : Xᴴ = X) (i) :
    HasDerivAt (fun t : ℝ => cs (NormedSpace.exp ((t : ℂ) • X) * U) i)
      (2 * ((Uᴴ * X * U) i i).re) 0 := by
  have h1 : ∀ t : ℝ, cs (NormedSpace.exp ((t : ℂ) • X) * U) i =
      ((Uᴴ * NormedSpace.exp (((2 * t : ℝ) : ℂ) • X) * U) i i).re := by
    intro t
    rw [cs_eq, Matrix.conjTranspose_mul, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hX]
    have : star (t : ℂ) = t := by simp
    have e : (t : ℂ) + t = ((2 * t : ℝ) : ℂ) := by push_cast; ring
    rw [this, Matrix.mul_assoc, ← Matrix.mul_assoc (NormedSpace.exp _), ← Matrix.exp_add_of_commute _ _
      (Commute.refl _), ← add_smul, ← Matrix.mul_assoc, e]
  have h2 : HasDerivAt (fun s : ℂ => NormedSpace.exp (s • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℂ) X (0 : ℂ)
  have h3 : HasDerivAt (fun s : ℂ => (Uᴴ * NormedSpace.exp (s • X) * U) i i) ((Uᴴ * X * U) i i) 0 := by
    exact entry_deriv Uᴴ U X _ h2 i
  have h4 : HasDerivAt (fun s : ℝ => ((Uᴴ * NormedSpace.exp ((s : ℂ) • X) * U) i i).re)
      ((Uᴴ * X * U) i i).re 0 := by
    have := HasDerivAt.real_of_complex (z := 0) (e := fun s : ℂ => (Uᴴ * NormedSpace.exp (s • X) * U) i i)
      (by simpa using h3)
    exact this
  have h5 : HasDerivAt (fun t : ℝ => 2 * t) 2 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
  rw [funext h1]
  have h6 := HasDerivAt.comp (0 : ℝ) (h₂ := fun s : ℝ => ((Uᴴ * NormedSpace.exp ((s : ℂ) • X) * U) i i).re)
    (h := fun t : ℝ => 2 * t) (by simpa using h4) h5
  rw [mul_comm]
  exact h6

/-- `U diag(L) U*`. -/
noncomputable def P (U : Matrix (Fin m) (Fin m) ℂ) (q : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  U * Matrix.diagonal (fun i => (q i : ℂ)) * Uᴴ

lemma P_herm (U : Matrix (Fin m) (Fin m) ℂ) (q) : (P U q)ᴴ = P U q := by
  simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 3

lemma P_trace (U X : Matrix (Fin m) (Fin m) ℂ) (q) :
    ∑ i, q i * ((Uᴴ * X * U) i i).re = (X * P U q).trace.re := by
  have : (X * P U q).trace = (Uᴴ * X * U * Matrix.diagonal (fun i => (q i : ℂ))).trace := by
    rw [P, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [this, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_mul_ofReal, mul_comm]

lemma overlap (w : Fin N → K) (π : K → K0) (L0 : K0 × Fin m → ℕ) (L : K × Fin m → ℕ)
    (h : ¬ (II (π ∘ w) L0 ⟂ II w L)) :
    ∃ (U0 : K0 → Matrix (Fin m) (Fin m) ℂ) (U : K → Matrix (Fin m) (Fin m) ℂ),
      (∀ k, (U0 k)ᴴ * U0 k = 1) ∧ (∀ k, (U k)ᴴ * U k = 1) ∧
      ∀ k0, P (U0 k0) (fun i => L0 (k0, i)) =
        ∑ k ∈ univ.filter (fun k => π k = k0), P (U k) (fun i => L (k, i)) := by
  obtain ⟨U0, U, hU0, hU, H⟩ := overlap_max w π L0 L h
  refine ⟨U0, U, hU0, hU, ?_⟩
  set X : K0 → Matrix (Fin m) (Fin m) ℂ := fun k0 => P (U0 k0) (fun i => L0 (k0, i)) -
    ∑ k ∈ univ.filter (fun k => π k = k0), P (U k) (fun i => L (k, i)) with hXdef
  have hX : ∀ k, (X k)ᴴ = X k := fun k => by
    simp only [hXdef, Matrix.conjTranspose_sub, Matrix.conjTranspose_sum, P_herm]
  have hX' : ∀ k, (-X k)ᴴ = -X k := fun k => by rw [Matrix.conjTranspose_neg, hX]
  let φ : ℝ → ℝ := fun t =>
    ∑ c : K0 × Fin m, L0 c * (cs (NormedSpace.exp ((t : ℂ) • (-X c.1)) * U0 c.1) c.2 - 1) +
    ∑ c : K × Fin m, L c * (cs (NormedSpace.exp ((t : ℂ) • X (π c.1)) * U c.1) c.2 - 1)
  have cs1 : ∀ V : Matrix (Fin m) (Fin m) ℂ, Vᴴ * V = 1 → ∀ i, cs V i = 1 := fun V hV i => by
    rw [cs_eq, hV]; simp
  have φ0 : φ 0 = 0 := by
    simp [φ, cs1 _ (hU0 _), cs1 _ (hU _)]
  have φpos : ∀ t, 0 ≤ φ t := fun t => by
    refine H (fun k => NormedSpace.exp ((t : ℂ) • (-X k))) (fun k => NormedSpace.exp ((t : ℂ) • X k))
      fun k => ?_
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hX',
      ← Matrix.exp_add_of_commute]
    · simp
    · simp only [smul_neg]
      have : star (t : ℂ) = t := by simp
      rw [this]
      exact (Commute.refl _).neg_left
  have hd : HasDerivAt φ (∑ c : K0 × Fin m, L0 c * (2 * (((U0 c.1)ᴴ * (-X c.1) * U0 c.1) c.2 c.2).re) +
      ∑ c : K × Fin m, L c * (2 * (((U c.1)ᴴ * X (π c.1) * U c.1) c.2 c.2).re)) 0 := by
    refine HasDerivAt.add ?_ ?_
    · refine HasDerivAt.fun_sum fun c _ => ?_
      exact ((cs_exp _ _ (hX' _) _).sub_const 1).const_mul _
    · refine HasDerivAt.fun_sum fun c _ => ?_
      exact ((cs_exp _ _ (hX _) _).sub_const 1).const_mul _
  have hmin : IsLocalMin φ 0 := Filter.Eventually.of_forall fun t => by rw [φ0]; exact φpos t
  have h0 := hmin.hasDerivAt_eq_zero hd
  have e1 : ∑ c : K0 × Fin m, (L0 c : ℝ) * (2 * (((U0 c.1)ᴴ * (-X c.1) * U0 c.1) c.2 c.2).re) =
      -2 * ∑ k0, (X k0 * P (U0 k0) (fun i => L0 (k0, i))).trace.re := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k0 _ => ?_
    rw [← P_trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply, Complex.neg_re]; ring
  have e2 : ∑ c : K × Fin m, (L c : ℝ) * (2 * (((U c.1)ᴴ * X (π c.1) * U c.1) c.2 c.2).re) =
      2 * ∑ k0, (X k0 * ∑ k ∈ univ.filter (fun k => π k = k0), P (U k) (fun i => L (k, i))).trace.re := by
    rw [Fintype.sum_prod_type, ← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := π)
      (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k0 _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : π k = k0 := (Finset.mem_filter.1 hk).2
    subst hk'
    rw [← P_trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have e3 : ∑ k0, (X k0 * X k0).trace.re = 0 := by
    have : ∀ k0, (X k0 * X k0).trace.re = (X k0 * P (U0 k0) (fun i => L0 (k0, i))).trace.re -
        (X k0 * ∑ k ∈ univ.filter (fun k => π k = k0), P (U k) (fun i => L (k, i))).trace.re := by
      intro k0
      rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub]
    simp only [this, Finset.sum_sub_distrib]
    rw [e1, e2] at h0
    linarith
  have e4 : ∀ k0, 0 ≤ (X k0 * X k0).trace.re := fun k0 => by
    have := (Matrix.posSemidef_conjTranspose_mul_self (X k0)).trace_nonneg
    rw [hX] at this
    exact (Complex.le_def.1 this).1
  intro k0
  have e5 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => e4 k).1 e3 k0 (Finset.mem_univ _)
  have e6 : ((X k0)ᴴ * X k0).trace = 0 := by
    have := (Matrix.posSemidef_conjTranspose_mul_self (X k0)).trace_nonneg
    apply Complex.ext
    · rw [hX]; exact e5
    · exact (Complex.le_def.1 this).2.symm
  exact sub_eq_zero.1 (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 e6)

end Overlap

/-! ### The invariant subspaces span everything -/

section Span

variable {K : Type} [Fintype K] [DecidableEq K] {N m : ℕ}

/-- Projection to the vectors of content `L`. -/
noncomputable def comp (w : Fin N → K) (L : K × Fin m → ℕ) (x : E N m) : E N m :=
  WithLp.toLp 2 fun j => if cnt w j = L then x j else 0

lemma comp_apply (w : Fin N → K) (L : K × Fin m → ℕ) (x : E N m) (j) :
    comp w L x j = if cnt w j = L then x j else 0 := rfl

lemma T_diag (w : Fin N → K) (t : K × Fin m → ℂ) (x : E N m) (j) :
    T w (fun k => Matrix.diagonal fun i => t (k, i)) x j = (∏ c, t c ^ cnt w j c) * x j := by
  rw [T_apply, Finset.sum_eq_single j]
  · simp only [Matrix.diagonal_apply_eq]
    rw [prod_cnt w j t]
  · intro j' _ hj'
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hj'
    rw [Finset.prod_eq_zero (Finset.mem_univ a), zero_mul]
    exact Matrix.diagonal_apply_ne _ (Ne.symm ha)
  · simp

lemma comp_mem (w : Fin N → K) (W : Submodule ℂ (E N m)) (hW : ∀ g, ∀ x ∈ W, T w g x ∈ W)
    (L : K × Fin m → ℕ) {x} (hx : x ∈ W) : comp w L x ∈ W := by
  rw [← Submodule.orthogonal_orthogonal W, Submodule.mem_orthogonal]
  intro u hu
  let p : MvPolynomial (K × Fin m) ℂ :=
    ∑ j, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (cnt w j)) (x j * star (u j))
  have hp : p = 0 := by
    refine MvPolynomial.funext fun t => ?_
    have h1 := (Submodule.mem_orthogonal' _ _).1 hu _ (hW (fun k => Matrix.diagonal fun i => t (k, i)) x hx)
    rw [map_zero, ← h1, PiLp.inner_apply]
    simp only [p, map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [T_diag, RCLike.inner_apply, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, RCLike.star_def]
    ring
  have h2 := congrArg (fun p => p.coeff (Finsupp.equivFunOnFinite.symm L)) hp
  simp only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
    EmbeddingLike.apply_eq_iff_eq] at h2
  rw [PiLp.inner_apply, ← h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [comp_apply, RCLike.inner_apply]
  split_ifs <;> simp

/-- Height of a content. -/
def ht (L : K × Fin m → ℕ) : ℕ := ∑ c, L c * (c.2 : ℕ)

lemma ht_cnt (w : Fin N → K) (j : Fin N → Fin m) : ht (cnt w j) = ∑ a, (j a : ℕ) := by
  have := prod_cnt (M := Multiplicative ℕ) w j (fun c => Multiplicative.ofAdd (c.2 : ℕ))
  have h2 := congrArg Multiplicative.toAdd this
  simp only [toAdd_prod, toAdd_ofAdd, toAdd_pow, smul_eq_mul] at h2
  exact h2.symm

lemma T_ut (w : Fin N → K) (L : K × Fin m → ℕ) {x : E N m} (hx : ∀ j, cnt w j ≠ L → x j = 0)
    {R} (hR : UT R) (j) (hj : ht L ≤ ht (cnt w j)) : T w R x j = chi L R * x j := by
  rw [T_apply, Finset.sum_eq_single j]
  · by_cases h : cnt w j = L
    · congr 1
      rw [chi, ← h]
      exact prod_cnt w j (fun c => R c.1 c.2 c.2)
    · rw [hx j h]; simp
  · intro i _ hij
    by_cases h : cnt w i = L
    · suffices ∃ a, i a < j a by
        obtain ⟨a, ha⟩ := this
        rw [Finset.prod_eq_zero (Finset.mem_univ a) (hR _ _ _ ha), zero_mul]
      by_contra hcon
      push Not at hcon
      obtain ⟨a, ha⟩ := Function.ne_iff.1 hij
      rw [← h, ht_cnt, ht_cnt] at hj
      have : ∑ a, (j a : ℕ) < ∑ a, (i a : ℕ) :=
        Finset.sum_lt_sum (fun a _ => hcon a) ⟨a, Finset.mem_univ a, lt_of_le_of_ne (hcon a)
          fun e => ha (Fin.ext e.symm)⟩
      omega
    · rw [hx i h, mul_zero]
  · simp

lemma span_top (w : Fin N → K) (W : Submodule ℂ (E N m)) (hW : ∀ L, II w L ≤ W)
    (hinv : ∀ g, ∀ x ∈ W, T w g x ∈ W) : W = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  by_contra hcon
  push Not at hcon
  obtain ⟨x0, hx0, hne0⟩ := hcon
  have hinv' : ∀ g, ∀ x ∈ Wᗮ, T w g x ∈ Wᗮ := fun g x hx => perp_inv w W hinv g hx
  have hpure : ∀ y ∈ Wᗮ, ∀ j, y j ≠ 0 → ∃ z ∈ Wᗮ, z ≠ 0 ∧
      (∀ i, cnt w i ≠ cnt w j → z i = 0) := fun y hy j hj =>
    ⟨comp w (cnt w j) y, comp_mem w _ hinv' _ hy, fun h => hj (by
      have := congrArg (fun v : E N m => v j) h
      simpa [comp_apply] using this), fun i hi => by rw [comp_apply, ite_eq_right hi]⟩
  have hex : ∃ n, ∃ L : K × Fin m → ℕ, ht L = n ∧ ∃ z ∈ Wᗮ, z ≠ 0 ∧ ∀ i, cnt w i ≠ L → z i = 0 := by
    have : ∃ j, x0 j ≠ 0 := by
      by_contra h; push Not at h; exact hne0 (by ext j; simpa using h j)
    obtain ⟨j, hj⟩ := this
    exact ⟨_, _, rfl, hpure x0 hx0 j hj⟩
  classical
  obtain ⟨L, hL, z, hz, hzne, hzs⟩ := Nat.find_spec hex
  have hHW : z ∈ HW w L := by
    intro R hR
    by_contra hy
    have hyne : T w R z - chi L R • z ≠ 0 := sub_ne_zero.2 hy
    have hymem : T w R z - chi L R • z ∈ Wᗮ :=
      Submodule.sub_mem _ (hinv' _ _ hz) (Submodule.smul_mem _ _ hz)
    have : ∃ j, (T w R z - chi L R • z) j ≠ 0 := by
      by_contra h; push Not at h; exact hyne (by ext j; simpa using h j)
    obtain ⟨j, hj⟩ := this
    have h1 := Nat.find_min' hex ⟨_, rfl, hpure _ hymem j hj⟩
    rw [← hL] at h1
    apply hj
    rw [PiLp.sub_apply, T_ut w L hzs hR j h1]
    simp
  have h1 : z ∈ W := hW L (Submodule.subset_span ⟨fun _ => 1, z, hHW, (T_one w z).symm⟩)
  exact hzne (inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 hz z h1))

lemma II_ne_bot (w : Fin N → K) (L : K × Fin m → ℕ) (h : II w L ≠ ⊥) : ∃ j, cnt w j = L := by
  by_contra hcon
  push Not at hcon
  apply h
  rw [II, Submodule.span_eq_bot]
  rintro _ ⟨g, b, hb, rfl⟩
  have : b = 0 := by ext j; exact HW_supp w L hb j (hcon j)
  rw [this, map_zero]

lemma prod_fib {α M : Type*} [Fintype α] [DecidableEq α] [CommMonoid M] (f : Fin N → α) (t : α → M) :
    ∏ a, t (f a) = ∏ c, t c ^ (univ.filter fun a => f a = c).card := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := univ) (t := univ) (g := f)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [← Finset.prod_const]
  exact Finset.prod_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]

lemma II_dim (w : Fin N → K) (L : K × Fin m → ℕ) :
    Module.finrank ℂ (II w L) ≤ (N + 1) ^ (Fintype.card (K × Fin m × Fin m)) *
      (univ.filter fun j : Fin N → Fin m => cnt w j = L).card := by
  classical
  let c3 : (Fin N → Fin m) → (Fin N → Fin m) → K × Fin m × Fin m → Fin (N + 1) := fun i j c =>
    ⟨(univ.filter fun a => (w a, i a, j a) = c).card,
      Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩
  let v : (K × Fin m × Fin m → Fin (N + 1)) × (Fin N → Fin m) → E N m := fun p =>
    WithLp.toLp 2 fun i => if c3 i p.2 = p.1 then 1 else 0
  let S : Finset (E N m) :=
    ((univ : Finset (K × Fin m × Fin m → Fin (N + 1))) ×ˢ
      (univ.filter fun j : Fin N → Fin m => cnt w j = L)).image v
  have hle : II w L ≤ Submodule.span ℂ (S : Set (E N m)) := by
    rw [II, Submodule.span_le]
    rintro _ ⟨g, b, hb, rfl⟩
    have : T w g b = ∑ j, ∑ μ : K × Fin m × Fin m → Fin (N + 1),
        (b j * ∏ c, g c.1 c.2.1 c.2.2 ^ (μ c : ℕ)) • v (μ, j) := by
      ext i
      rw [T_apply, WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single (c3 i j)]
      · simp only [PiLp.smul_apply, v, ite_true, smul_eq_mul, mul_one]
        rw [mul_comm, prod_fib (fun a => (w a, i a, j a)) (fun c => g c.1 c.2.1 c.2.2)]
      · intro μ _ hμ
        simp [v, Ne.symm hμ]
      · simp
    rw [this]
    refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun μ _ => ?_
    by_cases h : cnt w j = L
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem v (by simp [h]))
    · rw [HW_supp w L hb j h]; simp
  refine (Submodule.finrank_mono hle).trans ((finrank_span_finset_le_card S).trans ?_)
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product]
  simp

end Span

/-! ### A multinomial estimate -/

lemma multi_exp {C : Type} [Fintype C] [DecidableEq C] {N : ℕ} (f : C → ℝ)
    (hf : ∀ c, 0 ≤ f c) (L : C → ℕ) :
    ((univ.filter fun z : Fin N → C => (fun c => (univ.filter fun a => z a = c).card) = L).card : ℝ) *
      ∏ c, f c ^ L c ≤ (∑ c, f c) ^ N := by
  have e : (∑ c, f c) ^ N = ∑ z : Fin N → C, ∏ a, f (z a) := by
    have := Finset.prod_univ_sum (ι := Fin N) (κ := fun _ => C) (fun _ => univ) (fun _ c => f c)
    rw [Fintype.piFinset_univ] at this
    rw [← this]; simp
  rw [e, ← nsmul_eq_mul, ← Finset.sum_const]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_univ_sum_of_nonneg
    (s := univ.filter fun z : Fin N → C => (fun c => (univ.filter fun a => z a = c).card) = L)
    (f := fun z => ∏ a, f (z a))
    fun _ => Finset.prod_nonneg fun _ _ => hf _)
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [prod_fib z f]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [← (Finset.mem_filter.1 hz).2]

lemma multinom {C : Type} [Fintype C] [DecidableEq C] {N : ℕ} (hN : 0 < N) (p : C → ℝ)
    (hp : ∀ c, 0 ≤ p c) (L : C → ℕ) (hL : ∑ c, L c = N) :
    ((univ.filter fun z : Fin N → C => (fun c => (univ.filter fun a => z a = c).card) = L).card : ℝ) *
      ∏ c, p c ^ L c ≤ (∑ c, √(p c * (L c / N))) ^ (2 * N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set q : C → ℝ := fun c => (L c : ℝ) / N with hq
  have hq0 : ∀ c, 0 ≤ q c := fun c => by positivity
  set S := ∑ c, √(p c * q c) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have h1 : ((univ.filter fun z : Fin N → C => (fun c => (univ.filter fun a => z a = c).card) = L).card : ℝ) *
      ∏ c, √(p c * q c) ^ L c ≤ S ^ N :=
    multi_exp (fun c => √(p c * q c)) (fun _ => Real.sqrt_nonneg _) L
  have h2 : ∏ c, √(p c / q c) ^ L c ≤ S ^ N := by
    have := Real.geom_mean_le_arith_mean_weighted univ q (fun c => √(p c / q c)) (fun c _ => hq0 c)
      (by rw [hq, ← Finset.sum_div]; rw [← Nat.cast_sum, hL]; exact div_self hN'.ne')
      (fun _ _ => Real.sqrt_nonneg _)
    have e2 : ∑ c, q c * √(p c / q c) = S := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rcases (hq0 c).eq_or_lt with h | h
      · rw [← h]; simp
      · rw [← Real.sqrt_sq h.le, ← Real.sqrt_mul (by positivity), Real.sqrt_sq h.le]
        congr 1; field_simp
    rw [e2] at this
    have h3 := pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _) this N
    refine le_trans (le_of_eq ?_) h3
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (Real.sqrt_nonneg _), ← Real.rpow_natCast]
    congr 1
    rw [hq]; field_simp
  have h3 : ∏ c, p c ^ L c = (∏ c, √(p c * q c) ^ L c) * ∏ c, √(p c / q c) ^ L c := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [← mul_pow]
    rcases Nat.eq_zero_or_pos (L c) with h | h
    · simp [h]
    · have hqc : 0 < q c := by
        have : (0 : ℝ) < L c := by exact_mod_cast h
        rw [hq]; positivity
      rw [← Real.sqrt_mul (mul_nonneg (hp c) hqc.le)]
      congr 1
      rw [show p c * q c * (p c / q c) = p c ^ 2 by field_simp, Real.sqrt_sq (hp c)]
  rw [h3, ← mul_assoc, two_mul, pow_add]
  exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)

/-! ### Large deviations -/

section LD

open scoped Matrix.Norms.L2Operator

variable {K : Type} [Fintype K] [DecidableEq K] {N d m : ℕ}

/-- Rows of the tensor power. -/
noncomputable def row (w : Fin N → K) (A : K → Matrix (Fin d) (Fin m) ℂ) (I : Fin N → Fin d) : E N m :=
  T w (fun k => (A k)ᴴ) (EuclideanSpace.single I 1)

/-- Hilbert-Schmidt mass of the tensor power on the subspace `S`. -/
noncomputable def HS (w : Fin N → K) (A : K → Matrix (Fin d) (Fin m) ℂ) (S : Submodule ℂ (E N m)) : ℝ :=
  ∑ I, ‖S.starProjection (row w A I)‖ ^ 2

lemma row_apply (w : Fin N → K) (A : K → Matrix (Fin d) (Fin m) ℂ) (I) (j) :
    row w A I j = ∏ a, star (A (w a) (I a) (j a)) := by
  rw [row, T_apply, Finset.sum_eq_single I]
  · simp [Matrix.conjTranspose_apply]
  · intro i _ hi; simp [hi]
  · simp

lemma inner_row (w : Fin N → K) (A : K → Matrix (Fin d) (Fin m) ℂ) (I) (y : E N m) :
    ⟪row w A I, y⟫_ℂ = T w A y I := by
  rw [row, T_inner]
  simp only [Matrix.conjTranspose_conjTranspose]
  rw [EuclideanSpace.inner_single_left]; simp

lemma HS_basis (w : Fin N → K) (A : K → Matrix (Fin d) (Fin m) ℂ) (S : Submodule ℂ (E N m))
    {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℂ S) :
    HS w A S = ∑ i, ‖T w A (b i : E N m)‖ ^ 2 := by
  have h1 : ∀ x : E N m, ‖S.starProjection x‖ ^ 2 = ∑ i, ‖⟪x, (b i : E N m)⟫_ℂ‖ ^ 2 := fun x => by
    rw [Submodule.starProjection_apply, Submodule.norm_coe, ← b.sum_sq_norm_inner_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_inner, ← Submodule.starProjection_apply,
      Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 (b i).2]
  simp only [HS, h1, inner_row]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.norm_sq_eq]

lemma T_gram (w : Fin N → K) (A : K → Matrix (Fin d) (Fin m) ℂ) (M : K → Matrix (Fin m) (Fin m) ℂ)
    (hM : ∀ k, (M k)ᴴ = M k) (hAM : ∀ k, M k * M k = (A k)ᴴ * A k) (y : E N m) :
    ‖T w A y‖ ^ 2 = ‖T w M y‖ ^ 2 := by
  have h1 : ⟪T w A y, T w A y⟫_ℂ = ⟪T w M y, T w M y⟫_ℂ := by
    rw [T_inner, T_inner, ← T_mul, ← T_mul]
    simp only [hM, hAM]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  exact_mod_cast h1

lemma eig_bound (w : Fin N → K) (L : K × Fin m → ℕ) (M : K → Matrix (Fin m) (Fin m) ℂ)
    (hM : ∀ k, (M k)ᴴ = M k) (y : E N m) (θ : ℝ) (hy : T w M y = (θ : ℂ) • y)
    (hne : ∃ x ∈ II w L, ⟪y, x⟫_ℂ ≠ 0) :
    ∃ U V R : K → Matrix (Fin m) (Fin m) ℂ, (∀ k, (U k)ᴴ * U k = 1) ∧ (∀ k, (V k)ᴴ * V k = 1) ∧
      UT R ∧ (∀ k, M k * U k = V k * R k) ∧ |θ| ≤ ‖chi L R‖ := by
  have h1 : ∃ g, ∃ b ∈ HW w L, ⟪y, T w g b⟫_ℂ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hx, hxy⟩ := hne
    have : (ℂ ∙ y) ⟂ II w L := by
      rw [II, Submodule.isOrtho_span]
      rintro u hu _ ⟨g, b, hb, rfl⟩
      rw [Set.mem_singleton_iff.1 hu]; exact hcon g b hb
    exact hxy (Submodule.IsOrtho.inner_eq this (Submodule.mem_span_singleton_self y) hx)
  obtain ⟨g, b, hb, hgb⟩ := h1
  obtain ⟨V, R, hV, -, -, e⟩ := qrT w L g hb
  rw [e, inner_smul_right] at hgb
  have hne' := right_ne_zero_of_mul hgb
  have hb' : b ≠ 0 := by rintro rfl; simp at hne'
  let f : (K → Matrix (Fin m) (Fin m) ℂ) × E N m → ℝ := fun p => ‖⟪y, T w p.1 p.2⟫_ℂ‖
  have hf : Continuous f := Continuous.norm (Continuous.inner continuous_const (T_cont w))
  have hC := (compact_units K m).prod (compact_sph (HW w L))
  have hmem : (V, (‖b‖ : ℂ)⁻¹ • b) ∈ {U : K → Matrix (Fin m) (Fin m) ℂ | ∀ k, (U k)ᴴ * U k = 1} ×ˢ
        {b : E N m | b ∈ HW w L ∧ ‖b‖ = 1} :=
    ⟨hV, Submodule.smul_mem _ _ hb, by
      rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hb')]⟩
  obtain ⟨⟨U, x⟩, ⟨hU, hx, nx⟩, hmax⟩ := hC.exists_isMaxOn ⟨_, hmem⟩ hf.continuousOn
  have hpos : 0 < ‖⟪y, T w U x⟫_ℂ‖ := by
    refine lt_of_lt_of_le ?_ (hmax hmem)
    simp only [f, map_smul, inner_smul_right, norm_mul]
    have := norm_pos_iff.2 hne'
    have := norm_pos_iff.2 hb'
    simp only [norm_inv, Complex.norm_real, norm_norm]
    positivity
  obtain ⟨W, S, hW, hS, eS, e2⟩ := qrT w L (fun k => M k * U k) hx
  refine ⟨U, W, S, hU, hW, hS, eS, ?_⟩
  have hle := hmax (show (W, x) ∈ _ from ⟨hW, hx, nx⟩)
  simp only [f, Set.mem_ofPred_eq] at hle
  have key : ⟪T w M y, T w U x⟫_ℂ = chi L S * ⟪y, T w W x⟫_ℂ := by
    rw [T_inner, ← inner_smul_right, ← e2, T_mul]; simp only [hM]
  rw [hy, inner_smul_left] at key
  have k2 := congrArg norm key
  rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs] at k2
  have : |θ| * ‖⟪y, T w U x⟫_ℂ‖ ≤ ‖chi L S‖ * ‖⟪y, T w U x⟫_ℂ‖ := by
    rw [k2]; exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  exact le_of_mul_le_mul_right this hpos

lemma HS_step (w : Fin N → K) (L : K × Fin m → ℕ) (A : K → Matrix (Fin d) (Fin m) ℂ)
    (M : K → Matrix (Fin m) (Fin m) ℂ)
    (hM : ∀ k, (M k)ᴴ = M k) (hAM : ∀ k, M k * M k = (A k)ᴴ * A k) (J : Submodule ℂ (E N m))
    (hJ : ∀ g, ∀ x ∈ J, T w g x ∈ J) (hne : ∀ y ∈ J, y ≠ 0 → ∃ x ∈ II w L, ⟪y, x⟫_ℂ ≠ 0)
    (β : ℝ) (hβ : ∀ U V R : K → Matrix (Fin m) (Fin m) ℂ, (∀ k, (U k)ᴴ * U k = 1) →
      (∀ k, (V k)ᴴ * V k = 1) → UT R → (∀ k, M k * U k = V k * R k) → ‖chi L R‖ ^ 2 ≤ β) :
    HS w A J ≤ Module.finrank ℂ J * β := by
  have hS0 : (T w M).IsSymmetric := by
    intro x y
    have := T_inner w M x y
    simp only [hM] at this
    exact this
  have hS := hS0.restrict_invariant (hJ M)
  rw [HS_basis w A J (hS.eigenvectorBasis rfl)]
  refine (Finset.sum_le_card_nsmul univ _ β fun i _ => ?_).trans (by simp)
  set y := hS.eigenvectorBasis rfl i with hy
  have h1 : T w M (y : E N m) = ((hS.eigenvalues rfl i : ℝ) : ℂ) • (y : E N m) := by
    have := congrArg (Subtype.val) (hS.apply_eigenvectorBasis rfl i)
    simpa using this
  have hn : ‖(y : E N m)‖ = 1 := by
    have := (hS.eigenvectorBasis rfl).orthonormal.1 i
    rw [Submodule.norm_coe]; exact this
  have hy0 : (y : E N m) ≠ 0 := by intro h; rw [h] at hn; simp at hn
  obtain ⟨U, V, R, hU, hV, hR, e, hθ⟩ := eig_bound w L M hM y _ h1 (hne _ y.2 hy0)
  rw [T_gram w A M hM hAM, h1, norm_smul, hn, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hθ 2).trans (hβ U V R hU hV hR e)

lemma HS_split (w : Fin N → K) (A : K → Matrix (Fin d) (Fin m) ℂ) (S S' : Submodule ℂ (E N m))
    (h : S ≤ S') : HS w A S' = HS w A S + HS w A (Sᗮ ⊓ S') := by
  rw [HS, HS, HS, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  set x := row w A I
  have e : (Sᗮ ⊓ S').starProjection x = S'.starProjection x - S.starProjection x := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (𝕜 := ℂ) (K := Sᗮ ⊓ S') (Submodule.mem_inf.2 ⟨?_, ?_⟩) ?_
    · rw [Submodule.mem_orthogonal]
      intro u hu
      have h1 := Submodule.starProjection_inner_eq_zero (K := S) x u hu
      have h2 := Submodule.starProjection_inner_eq_zero (K := S') x u (h hu)
      have h3 : ⟪S'.starProjection x - S.starProjection x, u⟫_ℂ = 0 := by
        have : S'.starProjection x - S.starProjection x =
          (x - S.starProjection x) - (x - S'.starProjection x) := by abel
        rw [this, inner_sub_left, h1, h2, sub_zero]
      rw [← inner_conj_symm, h3, map_zero]
    · exact Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _)
        (h (Submodule.starProjection_apply_mem _ _))
    · intro u hu
      have h2 := Submodule.starProjection_inner_eq_zero (K := S') x u (Submodule.mem_inf.1 hu).2
      have h1 := (Submodule.mem_orthogonal _ _).1 (Submodule.mem_inf.1 hu).1 _
        (Submodule.starProjection_apply_mem S x)
      have : x - (S'.starProjection x - S.starProjection x) =
          (x - S'.starProjection x) + S.starProjection x := by abel
      rw [this, inner_add_left, h1, h2, add_zero]
  have e2 : S'.starProjection x = S.starProjection x + (Sᗮ ⊓ S').starProjection x := by rw [e]; abel
  have h3 : ⟪S.starProjection x, (Sᗮ ⊓ S').starProjection x⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).1 (Submodule.mem_inf.1 (Submodule.starProjection_apply_mem (Sᗮ ⊓ S') x)).1 _
      (Submodule.starProjection_apply_mem S x)
  rw [e2, @norm_add_sq ℂ, h3]; simp

/-- Sum of the subspaces with contents in `F`. -/
noncomputable def WF (w : Fin N → K) (F : Finset (K × Fin m → ℕ)) : Submodule ℂ (E N m) :=
  ⨆ L ∈ F, II w L

lemma WF_inv (w : Fin N → K) (F : Finset (K × Fin m → ℕ)) (g) {x} (hx : x ∈ WF w F) :
    T w g x ∈ WF w F := by
  have : WF w F ≤ (WF w F).comap (T w g) := by
    refine iSup₂_le fun L hL y hy => ?_
    exact (le_iSup₂_of_le (f := fun L (_ : L ∈ F) => II w L) L hL le_rfl) (II_inv w L g hy)
  exact this hx

lemma HS_WF (w : Fin N → K) (A : K → Matrix (Fin d) (Fin m) ℂ)
    (M : K → Matrix (Fin m) (Fin m) ℂ)
    (hM : ∀ k, (M k)ᴴ = M k) (hAM : ∀ k, M k * M k = (A k)ᴴ * A k) (F : Finset (K × Fin m → ℕ))
    (β : (K × Fin m → ℕ) → ℝ) (hβ0 : ∀ L, 0 ≤ β L)
    (hβ : ∀ L ∈ F, ∀ U V R : K → Matrix (Fin m) (Fin m) ℂ, (∀ k, (U k)ᴴ * U k = 1) →
      (∀ k, (V k)ᴴ * V k = 1) → UT R → (∀ k, M k * U k = V k * R k) → ‖chi L R‖ ^ 2 ≤ β L) :
    HS w A (WF w F) ≤ ∑ L ∈ F, Module.finrank ℂ (II w L) * β L := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [WF, HS]
  | insert L F hL ih =>
    have hle : WF w F ≤ WF w (insert L F) := by
      refine iSup₂_le fun L' hL' => ?_
      exact le_iSup₂_of_le (f := fun L' (_ : L' ∈ insert L F) => II w L') L' (Finset.mem_insert_of_mem hL') le_rfl
    have heq : WF w (insert L F) = II w L ⊔ WF w F := by
      rw [WF, Finset.iSup_insert]; rfl
    rw [HS_split w A _ _ hle, Finset.sum_insert hL, add_comm]
    refine add_le_add ?_ (ih fun L' hL' => hβ L' (Finset.mem_insert_of_mem hL'))
    refine (HS_step w L A M hM hAM _ ?_ ?_ (β L) (hβ L (Finset.mem_insert_self _ _))).trans ?_
    · intro g x hx
      obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hx
      exact Submodule.mem_inf.2 ⟨perp_inv w _ (fun g x hx => WF_inv w F g hx) g h1, WF_inv w _ g h2⟩
    · intro y hy hy0
      obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hy
      by_contra hcon
      push Not at hcon
      apply hy0
      rw [heq, Submodule.mem_sup] at h2
      obtain ⟨u, hu, v, hv, huv⟩ := h2
      have : ⟪y, y⟫_ℂ = 0 := by
        nth_rewrite 2 [← huv]
        rw [inner_add_right, hcon u hu, (Submodule.mem_orthogonal' _ _).1 h1 v hv, add_zero]
      exact inner_self_eq_zero.1 this
    · refine mul_le_mul_of_nonneg_right ?_ (hβ0 L)
      have h1 := Submodule.finrank_add_inf_finrank_orthogonal hle
      have h2 := Submodule.finrank_add_le_finrank_add_finrank (II w L) (WF w F)
      rw [← heq] at h2
      exact_mod_cast (by omega : Module.finrank ℂ ↥((WF w F)ᗮ ⊓ WF w (insert L F)) ≤ Module.finrank ℂ (II w L))

end LD

section LD2

open scoped Matrix.Norms.L2Operator

variable {K : Type} [Fintype K] [DecidableEq K] {d m : ℕ}

lemma P_mul (W U : Matrix (Fin m) (Fin m) ℂ) (q) : P (W * U) q = W * P U q * Wᴴ := by
  simp only [P, Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma P_smul (U : Matrix (Fin m) (Fin m) ℂ) (q : Fin m → ℝ) (c : ℝ) :
    P U (fun i => q i / c) = ((c : ℂ)⁻¹) • P U q := by
  have : Matrix.diagonal (fun i => ((q i / c : ℝ) : ℂ)) = (c : ℂ)⁻¹ • Matrix.diagonal (fun i => (q i : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [div_eq_inv_mul]
    · simp [Matrix.diagonal_apply_ne _ h]
  rw [P, this, P]; simp

lemma P_cont {Y : Type} [TopologicalSpace Y] (f : Y → Matrix (Fin m) (Fin m) ℂ) (q : Y → Fin m → ℝ)
    (hf : Continuous f) (hq : ∀ i, Continuous fun y => q y i) : Continuous fun y => P (f y) (q y) := by
  unfold P
  refine Continuous.matrix_mul (Continuous.matrix_mul hf ?_) (Continuous.matrix_conjTranspose hf)
  exact Continuous.matrix_diagonal (continuous_pi fun i => Complex.continuous_ofReal.comp (hq i))

lemma gap_point (B M U V R : K → Matrix (Fin m) (Fin m) ℂ) (q : K × Fin m → ℝ)
    (hM : ∀ k, (M k)ᴴ = M k) (hMM : ∀ k, M k * M k = B k)
    (htr : ∑ k, (B k).trace.re = 1) (hU' : ∀ k, (U k)ᴴ * U k = 1) (hV' : ∀ k, (V k)ᴴ * V k = 1)
    (hMU : ∀ k, M k * U k = V k * R k) (hq0 : ∀ c, 0 ≤ q c) (hq1 : ∑ c, q c = 1)
    (hge' : 1 ≤ ∑ c : K × Fin m, √(‖R c.1 c.2 c.2‖ ^ 2 * q c)) (k : K) :
    P (U k) (fun i => q (k, i)) = B k := by
  have hgram : ∀ k, (R k)ᴴ * R k = (U k)ᴴ * B k * U k := fun k => by
    have : (V k * R k)ᴴ * (V k * R k) = (R k)ᴴ * R k := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (V k)ᴴ, hV', Matrix.one_mul]
    rw [← this, ← hMU, Matrix.conjTranspose_mul, hM, ← hMM]
    simp only [Matrix.mul_assoc]
  have hcs : ∑ c : K × Fin m, cs (R c.1) c.2 = 1 := by
    rw [Fintype.sum_prod_type, ← htr]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (B k).trace = ((R k)ᴴ * R k).trace := by
      rw [hgram, Matrix.trace_mul_comm, ← Matrix.mul_assoc, mul_eq_one_comm.1 (hU' k), Matrix.one_mul]
    rw [this, Matrix.trace, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [cs_eq]; rfl
  set p : K × Fin m → ℝ := fun c => ‖R c.1 c.2 c.2‖ ^ 2 with hp
  have hp0 : ∀ c, 0 ≤ p c := fun c => by positivity
  have hple : ∑ c, p c ≤ 1 := hcs ▸ Finset.sum_le_sum fun c _ => diag_le_cs _ _
  have h1 : ∑ c, (√(p c) - √(q c)) ^ 2 = ∑ c, p c + ∑ c, q c - 2 * ∑ c, √(p c * q c) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Real.sqrt_mul (hp0 c), sub_sq, Real.sq_sqrt (hp0 c), Real.sq_sqrt (hq0 c)]; ring
  have h2 : ∑ c, (√(p c) - √(q c)) ^ 2 = 0 :=
    le_antisymm (by rw [h1]; linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hpq : ∀ c, p c = q c := fun c => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => sq_nonneg (√(p c) - √(q c))).1 h2 c (Finset.mem_univ _)
    exact (Real.sqrt_inj (hp0 c) (hq0 c)).1 (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))
  have h3 : ∀ c : K × Fin m, cs (R c.1) c.2 = p c := by
    have h4 : ∑ c : K × Fin m, (cs (R c.1) c.2 - p c) = 0 := by
      rw [Finset.sum_sub_distrib, hcs, Finset.sum_congr rfl fun c _ => hpq c, hq1, sub_self]
    intro c
    exact sub_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
      sub_nonneg.2 (diag_le_cs (R c.1) c.2)).1 h4 c (Finset.mem_univ _))
  have hoff : ∀ k i l, l ≠ i → R k l i = 0 := fun k i l hl => by
    have h5 := h3 (k, i)
    simp only [cs, hp] at h5
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h5
    have h6 : ∑ l ∈ univ.erase i, ‖R k l i‖ ^ 2 = 0 := by linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg ‖R k l i‖).1 h6 l
      (Finset.mem_erase.2 ⟨hl, Finset.mem_univ _⟩)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have hdiag : ∀ k, (R k)ᴴ * R k = Matrix.diagonal (fun i => (q (k, i) : ℂ)) := fun k => by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · by_cases h : i = j
      · subst h
        rw [Matrix.diagonal_apply_eq, ← hpq, Matrix.conjTranspose_apply, RCLike.star_def,
          ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      · rw [hoff k j i h, Matrix.diagonal_apply_ne _ h, mul_zero]
    · intro l _ hl
      rw [Matrix.conjTranspose_apply, hoff k i l hl]; simp
    · simp
  have hUU := mul_eq_one_comm.1 (hU' k)
  rw [P, ← hdiag, hgram]
  calc U k * ((U k)ᴴ * B k * U k) * (U k)ᴴ = (U k * (U k)ᴴ) * B k * (U k * (U k)ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = B k := by rw [hUU, Matrix.one_mul, Matrix.mul_one]

/-- Auxiliary parameter space. -/
abbrev XX (K : Type) (m : ℕ) :=
  (K → Matrix (Fin m) (Fin m) ℂ) × (K → Matrix (Fin m) (Fin m) ℂ) × (K × Fin m → ℝ)

/-- The triangular factor as a function of the parameters. -/
noncomputable def RR (M : K → Matrix (Fin m) (Fin m) ℂ) (p : XX K m) (k : K) : Matrix (Fin m) (Fin m) ℂ :=
  (p.2.1 k)ᴴ * (M k * p.1 k)

lemma RR_cont (M : K → Matrix (Fin m) (Fin m) ℂ) (k i j) : Continuous fun p : XX K m => RR M p k i j := by
  have : Continuous fun p : XX K m => RR M p k :=
    Continuous.matrix_mul (Continuous.matrix_conjTranspose
      ((continuous_apply k).comp (continuous_fst.comp continuous_snd)))
      (Continuous.matrix_mul continuous_const ((continuous_apply k).comp continuous_fst))
  exact (continuous_apply j).comp ((continuous_apply i).comp this)

lemma Pk_cont (B : K → Matrix (Fin m) (Fin m) ℂ) (k) :
    Continuous fun p : XX K m => ‖P (p.1 k) (fun i => p.2.2 (k, i)) - B k‖ := by
  have h2 : Continuous fun p : XX K m => P (p.1 k) (fun i => p.2.2 (k, i)) :=
    P_cont _ _ ((continuous_apply k).comp continuous_fst)
      fun i => (continuous_apply (k, i)).comp (continuous_snd.comp continuous_snd)
  exact continuous_norm.comp (h2.sub continuous_const)

lemma compact_simplex (C : Type) [Fintype C] : IsCompact {q : C → ℝ | (∀ c, 0 ≤ q c) ∧ ∑ c, q c = 1} := by
  have h1 : IsCompact (Set.pi Set.univ fun _ : C => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hs : Continuous fun q : C → ℝ => ∑ c, q c :=
    continuous_finsetSum _ fun c _ => continuous_apply c
  have h2 : IsClosed {q : C → ℝ | ∑ c, q c = 1} := isClosed_eq hs continuous_const
  have h3 : IsClosed (⋂ c, {q : C → ℝ | 0 ≤ q c}) :=
    isClosed_iInter fun c => isClosed_le continuous_const (continuous_apply c)
  have e : {q : C → ℝ | (∀ c, 0 ≤ q c) ∧ ∑ c, q c = 1} =
      (⋂ c, {q : C → ℝ | 0 ≤ q c}) ∩ {q : C → ℝ | ∑ c, q c = 1} := by ext q; simp
  rw [e]
  refine IsCompact.of_isClosed_subset h1 (h3.inter h2) ?_
  rw [← e]
  intro q hq c _
  have h4 : ∑ c, q c = 1 := hq.2
  have h5 : q c ≤ ∑ c, q c := Finset.single_le_sum (fun c _ => hq.1 c) (Finset.mem_univ c)
  exact ⟨hq.1 c, h4 ▸ h5⟩

lemma gap (B M : K → Matrix (Fin m) (Fin m) ℂ) (hM : ∀ k, (M k)ᴴ = M k) (hMM : ∀ k, M k * M k = B k)
    (htr : ∑ k, (B k).trace.re = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ (U V R : K → Matrix (Fin m) (Fin m) ℂ) (q : K × Fin m → ℝ),
      (∀ k, (U k)ᴴ * U k = 1) → (∀ k, (V k)ᴴ * V k = 1) → UT R → (∀ k, M k * U k = V k * R k) →
      (∀ c, 0 ≤ q c) → ∑ c, q c = 1 → (∃ k, ε ≤ ‖P (U k) (fun i => q (k, i)) - B k‖) →
      ∑ c : K × Fin m, √(‖R c.1 c.2 c.2‖ ^ 2 * q c) ≤ ρ := by
  have hf : Continuous fun p : XX K m => ∑ c : K × Fin m, √(‖RR M p c.1 c.2 c.2‖ ^ 2 * p.2.2 c) := by
    refine continuous_finsetSum _ fun c _ => Real.continuous_sqrt.comp (Continuous.mul ?_ ?_)
    · exact (continuous_norm.comp (RR_cont M _ _ _)).pow 2
    · exact (continuous_apply c).comp (continuous_snd.comp continuous_snd)
  have hZ0 := (compact_units K m).prod ((compact_units K m).prod (compact_simplex (K × Fin m)))
  have hZ2 : IsClosed (⋃ k, {p : XX K m | ε ≤ ‖P (p.1 k) (fun i => p.2.2 (k, i)) - B k‖}) :=
    isClosed_iUnion_of_finite fun k => isClosed_le continuous_const (Pk_cont B k)
  have hZ := hZ0.inter_right hZ2
  have hlt : ∀ p ∈ (({U : K → Matrix (Fin m) (Fin m) ℂ | ∀ k, (U k)ᴴ * U k = 1} ×ˢ
      ({U : K → Matrix (Fin m) (Fin m) ℂ | ∀ k, (U k)ᴴ * U k = 1} ×ˢ
        {q : K × Fin m → ℝ | (∀ c, 0 ≤ q c) ∧ ∑ c, q c = 1})) ∩
      (⋃ k, {p : XX K m | ε ≤ ‖P (p.1 k) (fun i => p.2.2 (k, i)) - B k‖})),
      ∑ c : K × Fin m, √(‖RR M p c.1 c.2 c.2‖ ^ 2 * p.2.2 c) < 1 := by
    rintro ⟨U, V, q⟩ ⟨⟨hU, hV, hq⟩, hfar⟩
    by_contra hge
    push Not at hge
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hfar
    have hk' : ε ≤ ‖P (U k) (fun i => q (k, i)) - B k‖ := hk
    have hV' : ∀ k, (V k)ᴴ * V k = 1 := hV
    rw [gap_point B M U V (RR M (U, V, q)) q hM hMM htr hU hV (fun k => by
      change _ = V k * ((V k)ᴴ * (M k * U k))
      rw [← Matrix.mul_assoc (V k), mul_eq_one_comm.1 (hV' k), Matrix.one_mul]) hq.1 hq.2 hge k,
      sub_self, norm_zero] at hk'
    linarith
  have key : ∀ ρ : ℝ, (∀ p ∈ (({U : K → Matrix (Fin m) (Fin m) ℂ | ∀ k, (U k)ᴴ * U k = 1} ×ˢ
      ({U : K → Matrix (Fin m) (Fin m) ℂ | ∀ k, (U k)ᴴ * U k = 1} ×ˢ
        {q : K × Fin m → ℝ | (∀ c, 0 ≤ q c) ∧ ∑ c, q c = 1})) ∩
      (⋃ k, {p : XX K m | ε ≤ ‖P (p.1 k) (fun i => p.2.2 (k, i)) - B k‖})),
      ∑ c : K × Fin m, √(‖RR M p c.1 c.2 c.2‖ ^ 2 * p.2.2 c) ≤ ρ) →
      ∀ (U V R : K → Matrix (Fin m) (Fin m) ℂ) (q : K × Fin m → ℝ),
      (∀ k, (U k)ᴴ * U k = 1) → (∀ k, (V k)ᴴ * V k = 1) → UT R → (∀ k, M k * U k = V k * R k) →
      (∀ c, 0 ≤ q c) → ∑ c, q c = 1 → (∃ k, ε ≤ ‖P (U k) (fun i => q (k, i)) - B k‖) →
      ∑ c : K × Fin m, √(‖R c.1 c.2 c.2‖ ^ 2 * q c) ≤ ρ := by
    intro ρ h2 U V R q hU hV _ hMU hq0 hq1 hfar
    have hReq : RR M (U, V, q) = R := by
      funext k
      change (V k)ᴴ * (M k * U k) = R k
      rw [hMU, ← Matrix.mul_assoc, hV, Matrix.one_mul]
    have := h2 (U, V, q) ⟨⟨hU, hV, hq0, hq1⟩, Set.mem_iUnion.2 hfar⟩
    rw [hReq] at this
    exact this
  rcases Set.eq_empty_or_nonempty (({U : K → Matrix (Fin m) (Fin m) ℂ | ∀ k, (U k)ᴴ * U k = 1} ×ˢ
      ({U : K → Matrix (Fin m) (Fin m) ℂ | ∀ k, (U k)ᴴ * U k = 1} ×ˢ
        {q : K × Fin m → ℝ | (∀ c, 0 ≤ q c) ∧ ∑ c, q c = 1})) ∩
      (⋃ k, {p : XX K m | ε ≤ ‖P (p.1 k) (fun i => p.2.2 (k, i)) - B k‖})) with he | hne
  · exact ⟨0, le_rfl, one_pos, key 0 fun p hp => by rw [he] at hp; exact hp.elim⟩
  · obtain ⟨p, hp, hmax⟩ := hZ.exists_isMaxOn hne hf.continuousOn
    exact ⟨_, Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _, hlt p hp, key _ fun p' hp' => hmax hp'⟩

/-- Contents of words. -/
def ct {N : ℕ} (z : Fin N → K × Fin m) : K × Fin m → ℕ := fun c => (univ.filter fun a => z a = c).card

lemma ct_sum {N : ℕ} (z : Fin N → K × Fin m) : ∑ c, ct z c = N := by
  have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin N))) (t := univ) (f := z)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  simpa [ct] using this.symm

/-- `L / N` is, up to unitary conjugation, `ε`-close to `B`. -/
def Near (B : K → Matrix (Fin m) (Fin m) ℂ) (ε : ℝ) (N : ℕ) (L : K × Fin m → ℕ) : Prop :=
  ∃ U : K → Matrix (Fin m) (Fin m) ℂ, (∀ k, (U k)ᴴ * U k = 1) ∧
    ∀ k, ‖P (U k) (fun i => (L (k, i) : ℝ) / N) - B k‖ < ε

open Classical in
/-- Far contents. -/
noncomputable def Far (B : K → Matrix (Fin m) (Fin m) ℂ) (ε : ℝ) (N : ℕ) : Finset (K × Fin m → ℕ) :=
  (univ.image (ct (N := N))).filter fun L => ¬ Near B ε N L

lemma ct_card (N : ℕ) : (univ.image (ct (N := N) (K := K) (m := m))).card ≤
    (N + 1) ^ Fintype.card (K × Fin m) := by
  have : univ.image (ct (N := N) (K := K) (m := m)) ⊆ Fintype.piFinset fun _ => range (N + 1) := by
    intro L hL
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hL
    refine Fintype.mem_piFinset.2 fun c => Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
    exact (Finset.card_le_univ _).trans (by simp)
  refine (Finset.card_le_card this).trans ?_
  rw [Fintype.card_piFinset]; simp

lemma card_words (N : ℕ) (L : K × Fin m → ℕ) :
    ∑ w : Fin N → K, (univ.filter fun j : Fin N → Fin m => cnt w j = L).card =
      (univ.filter fun z : Fin N → K × Fin m => ct z = L).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij' (fun p _ a => (p.1 a, p.2 a)) (fun z _ => ⟨fun a => (z a).1, fun a => (z a).2⟩)
    ?_ ?_ ?_ ?_
  · intro p hp
    have := (Finset.mem_filter.1 (Finset.mem_sigma.1 hp).2).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, this⟩
  · intro z hz
    have := (Finset.mem_filter.1 hz).2
    exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, this⟩⟩
  · intro p _; rfl
  · intro z _; rfl

lemma poly_exp (k : ℕ) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (η : ℝ) (hη : 0 < η) :
    ∃ N0 : ℕ, ∀ N ≥ N0, ((N : ℝ) + 1) ^ k * ρ ^ (2 * N) ≤ η := by
  set r := max ρ (1 / 2) with hr
  have hr0 : 0 < r := lt_max_of_lt_right (by norm_num)
  have hr1 : r < 1 := max_lt h1 (by norm_num)
  have h2 := tendsto_pow_const_mul_const_pow_of_abs_lt_one k (r := r) (by rwa [abs_of_pos hr0])
  have h3 := (h2.comp (Filter.tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds (mul_pos hη hr0))
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 h3
  refine ⟨N0, fun N hN => ?_⟩
  have h4 := hN0 N hN
  simp only [Function.comp, Nat.cast_add, Nat.cast_one, pow_succ r] at h4
  rw [← mul_assoc] at h4
  have h5 := lt_of_mul_lt_mul_right h4 hr0.le
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h5.le
  calc ρ ^ (2 * N) ≤ r ^ (2 * N) := pow_le_pow_left₀ h0 (le_max_left _ _) _
    _ ≤ r ^ N := pow_le_pow_of_le_one hr0.le hr1.le (by omega)

lemma exists_sqrt (H : Matrix (Fin m) (Fin m) ℂ) (hH : H.PosSemidef) :
    ∃ M : Matrix (Fin m) (Fin m) ℂ, Mᴴ = M ∧ M * M = H := by
  have h := hH.isHermitian.spectral_theorem
  set V : Matrix (Fin m) (Fin m) ℂ := (hH.isHermitian.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) with hV
  have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.1 hH.isHermitian.eigenvectorUnitary.2
  refine ⟨P V fun i => √(hH.isHermitian.eigenvalues i), P_herm _ _, ?_⟩
  have h2 : H = P V hH.isHermitian.eigenvalues := by
    conv_lhs => rw [h]
    simp only [P, Unitary.conjStarAlgAut_apply]
    rfl
  conv_rhs => rw [h2]
  simp only [P]
  calc _ = V * (Matrix.diagonal (fun i => ((√(hH.isHermitian.eigenvalues i) : ℝ) : ℂ)) * (Vᴴ * V) *
        Matrix.diagonal (fun i => ((√(hH.isHermitian.eigenvalues i) : ℝ) : ℂ))) * Vᴴ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hVV, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        congr 3
        ext i
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hH.eigenvalues_nonneg i)]

lemma LD (A : K → Matrix (Fin d) (Fin m) ℂ) (htr : ∑ k, ((A k)ᴴ * A k).trace.re = 1)
    (ε : ℝ) (hε : 0 < ε) (η : ℝ) (hη : 0 < η) :
    ∃ N0 : ℕ, ∀ N ≥ N0, 0 < N →
      ∑ w : Fin N → K, HS w A (WF w (Far (fun k => (A k)ᴴ * A k) ε N)) ≤ η := by
  classical
  choose M hM hMM using fun k => exists_sqrt _ (Matrix.posSemidef_conjTranspose_mul_self (A k))
  obtain ⟨ρ, h0, h1, hρ⟩ := gap _ M hM hMM htr ε hε
  obtain ⟨N0, hN0⟩ := poly_exp (Fintype.card (K × Fin m × Fin m) + Fintype.card (K × Fin m)) ρ h0 h1 η hη
  refine ⟨N0, fun N hN hNpos => ?_⟩
  refine le_trans ?_ (hN0 N hN)
  let Z : (K × Fin m → ℕ) → ℕ := fun L => (univ.filter fun z : Fin N → K × Fin m => ct z = L).card
  let β : (K × Fin m → ℕ) → ℝ := fun L => ρ ^ (2 * N) / Z L
  have hβ0 : ∀ L, 0 ≤ β L := fun L => by positivity
  have hZpos : ∀ L ∈ Far (fun k => (A k)ᴴ * A k) ε N, (0 : ℝ) < Z L := fun L hL => by
    obtain ⟨z, -, hz⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hL).1
    exact_mod_cast Finset.card_pos.2 ⟨z, by simp [hz]⟩
  have hβ : ∀ L ∈ Far (fun k => (A k)ᴴ * A k) ε N, ∀ U V R : K → Matrix (Fin m) (Fin m) ℂ,
      (∀ k, (U k)ᴴ * U k = 1) →
      (∀ k, (V k)ᴴ * V k = 1) → UT R → (∀ k, M k * U k = V k * R k) → ‖chi L R‖ ^ 2 ≤ β L := by
    intro L hL U V R hU hV hR hMU
    have hsum : ∑ c, L c = N := by
      obtain ⟨z, -, hz⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hL).1
      rw [← hz]; exact ct_sum z
    have hN' : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hfar := (Finset.mem_filter.1 hL).2
    have h2 := hρ U V R (fun c => (L c : ℝ) / N) hU hV hR hMU (fun c => by positivity)
      (by rw [← Finset.sum_div, ← Nat.cast_sum, hsum]; exact div_self hN'.ne') (by
        by_contra hcon
        push Not at hcon
        exact hfar ⟨U, hU, hcon⟩)
    have h3 := multinom hNpos (fun c : K × Fin m => ‖R c.1 c.2 c.2‖ ^ 2) (fun _ => by positivity) L hsum
    have h4 : ‖chi L R‖ ^ 2 = ∏ c : K × Fin m, (‖R c.1 c.2 c.2‖ ^ 2) ^ L c := by
      rw [chi, norm_prod, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun c _ => by rw [norm_pow, ← pow_mul, ← pow_mul, mul_comm]
    rw [le_div_iff₀ (hZpos L hL), h4, mul_comm]
    exact h3.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) h2 _)
  calc ∑ w : Fin N → K, HS w A (WF w (Far (fun k => (A k)ᴴ * A k) ε N))
      ≤ ∑ w : Fin N → K, ∑ L ∈ Far (fun k => (A k)ᴴ * A k) ε N,
          (((N + 1) ^ (Fintype.card (K × Fin m × Fin m)) *
      (univ.filter fun j : Fin N → Fin m => cnt w j = L).card : ℕ) : ℝ) * β L := by
        refine Finset.sum_le_sum fun w _ => (HS_WF w A M hM hMM _ β hβ0 hβ).trans ?_
        refine Finset.sum_le_sum fun L _ => mul_le_mul_of_nonneg_right ?_ (hβ0 L)
        exact_mod_cast II_dim w L
    _ = ∑ L ∈ Far (fun k => (A k)ᴴ * A k) ε N,
          ((N : ℝ) + 1) ^ (Fintype.card (K × Fin m × Fin m)) * ρ ^ (2 * N) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun L hL => ?_
        rw [← Finset.sum_mul, ← Nat.cast_sum, ← Finset.mul_sum, card_words]
        have := (hZpos L hL).ne'
        change ((((N + 1) ^ _ * Z L : ℕ)) : ℝ) * (ρ ^ (2 * N) / Z L) = _
        push_cast
        field_simp
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, pow_add, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact_mod_cast (Finset.card_filter_le _ _).trans (ct_card N)

end LD2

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

/-! ### Conclusion -/

section Final

open scoped Matrix.Norms.L2Operator MatrixOrder

lemma absM_sq {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℂ) : absM X ^ 2 = Xᴴ * X := by
  rw [absM]
  exact CFC.sq_sqrt _ (Matrix.nonneg_iff_posSemidef.2 (Matrix.posSemidef_conjTranspose_mul_self X))

lemma inj_isom {a b : ℕ} (f : Fin a → Fin b) (hf : Function.Injective f) :
    ((1 : Matrix (Fin b) (Fin b) ℂ).submatrix id f)ᴴ * (1 : Matrix (Fin b) (Fin b) ℂ).submatrix id f = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id, Matrix.one_apply]
  rw [Finset.sum_eq_single (f i)]
  · simp [hf.eq_iff]
  · intro l _ hl; simp [hl]
  · simp

lemma part_one {d d' r : ℕ} (B : BlockPartition d d' r) (A : Matrix (Fin d) (Fin d') ℂ) :
    ∃ U : (k : Fin r) → Matrix (Fin d') (Fin (B.m k)) ℂ, (∀ k, (U k)ᴴ * U k = 1) ∧
      Aᴴ * A = ∑ k, U k * ((B.block A k)ᴴ * B.block A k) * (U k)ᴴ := by
  classical
  choose lab hlab huniq using B.tile
  let Ah : Fin r → Matrix (Fin d) (Fin d') ℂ := fun k => Matrix.of fun i j => if lab i j = k then A i j else 0
  let c : Cells A Ah :=
    { lab := lab
      Rs := fun k i => B.row k ≤ i ∧ (i : ℕ) < B.row k + B.n k
      Cs := fun k j => B.col k ≤ j ∧ (j : ℕ) < B.col k + B.m k
      lab_iff := fun i j k => ⟨fun h => h ▸ hlab i j, fun h => (huniq i j k h).symm⟩
      val := fun k i j h => by simp [Ah, h]
      zero := fun k i j h => by simp [Ah, h] }
  obtain ⟨W, hW, h⟩ := main_all c
  let f : (k : Fin r) → Fin (B.n k) → Fin d := fun k i =>
    ⟨B.row k + i, by have := B.row_le k; have := i.2; omega⟩
  let e : (k : Fin r) → Fin (B.m k) → Fin d' := fun k j =>
    ⟨B.col k + j, by have := B.col_le k; have := j.2; omega⟩
  have hf : ∀ k, Function.Injective (f k) := fun k i j hij => by
    have := congrArg Fin.val hij; simp only [f] at this; exact Fin.ext (by omega)
  have he : ∀ k, Function.Injective (e k) := fun k i j hij => by
    have := congrArg Fin.val hij; simp only [e] at this; exact Fin.ext (by omega)
  let F := fun k => (1 : Matrix (Fin d) (Fin d) ℂ).submatrix id (f k)
  let G := fun k => (1 : Matrix (Fin d') (Fin d') ℂ).submatrix id (e k)
  have hF : ∀ k, (F k)ᴴ * F k = 1 := fun k => inj_isom _ (hf k)
  have hG : ∀ k, (G k)ᴴ * G k = 1 := fun k => inj_isom _ (he k)
  have hAh : ∀ k, Ah k = F k * B.block A k * (G k)ᴴ := by
    intro k
    ext i j
    have hR : (F k * B.block A k * (G k)ᴴ) i j = ∑ b, ∑ a, (if i = f k a then (1 : ℂ) else 0) * A (f k a) (e k b) *
        (if j = e k b then 1 else 0) := by
      simp only [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      simp only [F, G, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id, Matrix.one_apply,
        BlockPartition.block, Matrix.of_apply, f, e]
      split_ifs <;> simp
    rw [hR]
    by_cases hk : lab i j = k
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (c.lab_iff i j k).1 hk
      have hi : i = f k ⟨i - B.row k, by omega⟩ := Fin.ext (by simp only [f]; omega)
      have hj : j = e k ⟨j - B.col k, by omega⟩ := Fin.ext (by simp only [e]; omega)
      rw [Finset.sum_eq_single ⟨j - B.col k, by omega⟩, Finset.sum_eq_single ⟨i - B.row k, by omega⟩]
      · rw [← hi, ← hj]; simp [Ah, hk]
      · intro a _ ha
        rw [ite_eq_right (fun h => ha (hf k (h.symm.trans hi)))]; simp
      · simp
      · intro b _ hb
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [ite_eq_right (c := j = e k b) (fun h => hb (he k (h.symm.trans hj)))]; simp
      · simp
    · have h0 : Ah k i j = 0 := by simp [Ah, hk]
      rw [h0]
      symm
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a _ => ?_
      by_cases hi : i = f k a
      · by_cases hj : j = e k b
        · exfalso; apply hk
          refine (c.lab_iff i j k).2 ⟨?_, ?_⟩
          · have := congrArg Fin.val hi; simp only [f] at this; have := a.2; constructor <;> omega
          · have := congrArg Fin.val hj; simp only [e] at this; have := b.2; constructor <;> omega
        · simp [hj]
      · simp [hi]
  refine ⟨fun k => W k * G k, fun k => ?_, ?_⟩
  · calc (W k * G k)ᴴ * (W k * G k) = (G k)ᴴ * ((W k)ᴴ * W k) * G k := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hW, Matrix.mul_one, hG]
  · rw [h]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (Ah k)ᴴ * Ah k = G k * ((B.block A k)ᴴ * B.block A k) * (G k)ᴴ := by
      rw [hAh]
      calc _ = G k * ((B.block A k)ᴴ * ((F k)ᴴ * F k) * B.block A k) * (G k)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = _ := by rw [hF, Matrix.mul_one]
    rw [this]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The quadratic form of `X* X`. -/
lemma quad {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℂ) (x : EuclideanSpace ℂ (Fin m)) :
    ((‖Matrix.toEuclideanLin X x‖ ^ 2 : ℝ) : ℂ) = ⟪x, Matrix.toEuclideanLin (Xᴴ * X) x⟫_ℂ := by
  have h1 : Matrix.toEuclideanLin (Xᴴ * X) x =
      LinearMap.adjoint (Matrix.toEuclideanLin X) (Matrix.toEuclideanLin X x) := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    ext i
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [h1, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  simp

lemma sv_basis {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℂ) :
    ∃ b : OrthonormalBasis (Fin m) ℂ (EuclideanSpace ℂ (Fin m)), ∀ x,
      ‖Matrix.toEuclideanLin X x‖ ^ 2 =
        ∑ i : Fin m, (Matrix.toEuclideanLin X).singularValues i ^ 2 * ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
  set S := Matrix.toEuclideanLin X with hS
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin m)) = m := by simp
  let b := S.isSymmetric_adjoint_comp_self.eigenvectorBasis hn
  refine ⟨b, fun x => ?_⟩
  have h1 : ((‖S x‖ ^ 2 : ℝ) : ℂ) = ⟪x, (LinearMap.adjoint S ∘ₗ S) x⟫_ℂ := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]; simp
  have h2 : ⟪x, (LinearMap.adjoint S ∘ₗ S) x⟫_ℂ = ∑ i, ⟪x, b i⟫_ℂ * ⟪b i, (LinearMap.adjoint S ∘ₗ S) x⟫_ℂ :=
    (b.sum_inner_mul_inner _ _).symm
  have h3 : ∀ i, ⟪b i, (LinearMap.adjoint S ∘ₗ S) x⟫_ℂ = ((S.singularValues i ^ 2 : ℝ) : ℂ) * ⟪b i, x⟫_ℂ := by
    intro i
    rw [← S.isSymmetric_adjoint_comp_self (b i) x,
      S.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hn i, inner_smul_left, S.sq_singularValues_fin hn]
    simp [b]
  have h4 : ((‖S x‖ ^ 2 : ℝ) : ℂ) = ((∑ i : Fin m, S.singularValues i ^ 2 * ‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [h1, h2, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h3, ← inner_conj_symm x (b i), Complex.ofReal_mul, Complex.ofReal_pow ‖_‖,
      ← Complex.conj_mul']
    ring
  exact_mod_cast h4

lemma part_two {d d' r : ℕ} {m n : Fin r → ℕ} (A : Matrix (Fin d) (Fin d') ℂ)
    (Y : (k : Fin r) → Matrix (Fin (n k)) (Fin (m k)) ℂ) (U : (k : Fin r) → Matrix (Fin d') (Fin (m k)) ℂ)
    (hU : ∀ k, (U k)ᴴ * U k = 1) (h : Aᴴ * A = ∑ k, U k * ((Y k)ᴴ * Y k) * (U k)ᴴ) (j : Fin r → ℕ) :
    mu ((∑ k, j k) + 1) A ^ 2 ≤ ∑ k, mu (j k + 1) (Y k) ^ 2 := by
  classical
  simp only [mu, Nat.add_sub_cancel]
  by_cases hJ : d' ≤ ∑ k, j k
  · rw [LinearMap.singularValues_of_finrank_le _ (by simpa using hJ)]
    have : 0 ≤ ∑ k, (Matrix.toEuclideanLin (Y k)).singularValues (j k) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    simpa using this
  push Not at hJ
  set J := ∑ k, j k with hJdef
  obtain ⟨b, hb⟩ := sv_basis A
  choose b' hb' using fun k => sv_basis (Y k)
  let ι : Fin (J + 1) → Fin d' := fun i => ⟨i, by have := i.2; omega⟩
  let Ψ : (Fin (J + 1) → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin d') :=
    { toFun := fun c => ∑ i, c i • b (ι i)
      map_add' := fun c c' => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by simp [Finset.smul_sum, smul_smul] }
  let Φ : EuclideanSpace ℂ (Fin d') →ₗ[ℂ] ((p : Σ k, Fin (j k)) → ℂ) :=
    { toFun := fun x p => if hp : (p.2 : ℕ) < m p.1 then
        ⟪b' p.1 ⟨p.2, hp⟩, Matrix.toEuclideanLin (U p.1)ᴴ x⟫_ℂ else 0
      map_add' := fun x y => by
        funext p; simp only [Pi.add_apply]; split_ifs
        · rw [map_add, inner_add_right]
        · simp
      map_smul' := fun a x => by
        funext p; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs
        · rw [map_smul, inner_smul_right]; rfl
        · simp }
  have hker : LinearMap.ker (Φ ∘ₗ Ψ) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp [hJdef]
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hc' : Φ (Ψ c) = 0 := hc
  set x := Ψ c with hx
  have hin : ∀ i : Fin d', ⟪b i, x⟫_ℂ = ∑ l, c l * (if i = ι l then 1 else 0) := fun i => by
    change ⟪b i, ∑ l, c l • b (ι l)⟫_ℂ = _
    rw [inner_sum]
    exact Finset.sum_congr rfl fun l _ => by
      rw [inner_smul_right, orthonormal_iff_ite.1 b.orthonormal]
  have hx0 : x ≠ 0 := by
    intro h0
    apply hc0
    funext l
    have := hin (ι l)
    rw [h0, inner_zero_right, Finset.sum_eq_single l] at this
    · simpa using this.symm
    · intro l' _ hl'
      rw [ite_eq_right, mul_zero]
      intro h; apply hl'; have := congrArg Fin.val h; simp only [ι] at this; exact Fin.ext this.symm
    · simp
  have hhigh : ∀ i : Fin d', J < i → ⟪b i, x⟫_ℂ = 0 := fun i hi => by
    rw [hin]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [ite_eq_right, mul_zero]
    intro h; have := congrArg Fin.val h; simp only [ι] at this; have := l.2; omega
  have hlow : (Matrix.toEuclideanLin A).singularValues J ^ 2 * ‖x‖ ^ 2 ≤ ‖Matrix.toEuclideanLin A x‖ ^ 2 := by
    rw [hb, ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : J < i
    · rw [hhigh i hi]; simp
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact pow_le_pow_left₀ (LinearMap.singularValues_nonneg _ _)
        (LinearMap.singularValues_antitone _ (by omega)) 2
  have hup : ∀ k, ‖Matrix.toEuclideanLin (Y k) (Matrix.toEuclideanLin (U k)ᴴ x)‖ ^ 2 ≤
      (Matrix.toEuclideanLin (Y k)).singularValues (j k) ^ 2 * ‖x‖ ^ 2 := by
    intro k
    set y := Matrix.toEuclideanLin (U k)ᴴ x with hy
    have h1 : ‖y‖ ≤ ‖x‖ := by
      have h2 := l2_opNorm_mulVec (U k)ᴴ x
      have h3 : ‖(U k)ᴴ‖ ≤ 1 := by
        rw [l2_opNorm_conjTranspose]
        have h4 := l2_opNorm_conjTranspose_mul_self (U k)
        have h5 : ‖(1 : Matrix (Fin (m k)) (Fin (m k)) ℂ)‖ ≤ 1 := by
          rw [← Matrix.diagonal_one, l2_opNorm_diagonal]
          exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp
        rw [hU] at h4
        nlinarith [norm_nonneg (U k)]
      have h4 : ‖y‖ ≤ ‖(U k)ᴴ‖ * ‖x‖ := h2
      exact h4.trans (mul_le_of_le_one_left (norm_nonneg _) h3)
    rw [hb' k y]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) (sq_nonneg _))
    rw [← (b' k).sum_sq_norm_inner_right y, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : (i : ℕ) < j k
    · have h2 := congrFun hc' ⟨k, ⟨i, hi⟩⟩
      have h3 : ⟪b' k i, y⟫_ℂ = 0 := by
        simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h2
        rw [dite_eq_left i.2] at h2
        exact h2
      rw [h3]; simp
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact pow_le_pow_left₀ (LinearMap.singularValues_nonneg _ _)
        (LinearMap.singularValues_antitone _ (by omega)) 2
  have hsum : ‖Matrix.toEuclideanLin A x‖ ^ 2 =
      ∑ k, ‖Matrix.toEuclideanLin (Y k) (Matrix.toEuclideanLin (U k)ᴴ x)‖ ^ 2 := by
    have h1 : ((‖Matrix.toEuclideanLin A x‖ ^ 2 : ℝ) : ℂ) =
        ((∑ k, ‖Matrix.toEuclideanLin (Y k) (Matrix.toEuclideanLin (U k)ᴴ x)‖ ^ 2 : ℝ) : ℂ) := by
      rw [quad, h, map_sum, LinearMap.sum_apply, inner_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h2 : Matrix.toEuclideanLin (Y k) (Matrix.toEuclideanLin (U k)ᴴ x) =
          Matrix.toEuclideanLin (Y k * (U k)ᴴ) x := by
        ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      rw [h2, quad]
      congr 3
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    exact_mod_cast h1
  have hpos : 0 < ‖x‖ ^ 2 := by have := norm_pos_iff.2 hx0; positivity
  refine le_of_mul_le_mul_right ?_ hpos
  rw [Finset.sum_mul]
  exact hlow.trans (hsum ▸ Finset.sum_le_sum fun k _ => hup k)

theorem solution : Statement := by
  intro d d' r B A
  obtain ⟨U, hU, h⟩ := part_one B A
  refine ⟨⟨U, hU, ?_⟩, fun j => part_two A (B.block A) U hU h j⟩
  rw [absM_sq, h]
  exact Finset.sum_congr rfl fun k _ => by rw [absM_sq]

end Final

end Swarm
