import Mathlib
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Swarm
open Matrix FirstOrder

universe u

/-! ### The three geometries

The dimension of the paper is `d = n + 2` (so `n` ranges over all naturals, i.e. `d ≥ 2`), and the universe of all
three structures is `F ^ d = (Fin (n+2) → F)`. -/

/-- Relation symbols of ordered affine geometry `OAff = ⟨F^d, Bw⟩`. -/
inductive OAffRel : ℕ → Type
  | bw : OAffRel 3
/-- Relation symbols of Euclidean geometry `Eucl = ⟨F^d, ≅, Bw⟩`. -/
inductive EuclRel : ℕ → Type
  | cong : EuclRel 4
  | bw : EuclRel 3
/-- Relation symbols of relativistic spacetime `Rel = ⟨F^d, λ, Bw⟩`. -/
inductive RelRel : ℕ → Type
  | light : RelRel 2
  | bw : RelRel 3
/-- The language of `OAff`: one ternary relation symbol, no functions or constants. -/
def LOAff : FirstOrder.Language.{0,0} := ⟨fun _ => Empty, OAffRel⟩
/-- The language of `Eucl`: a 4-ary and a ternary relation symbol. -/
def LEucl : FirstOrder.Language.{0,0} := ⟨fun _ => Empty, EuclRel⟩
/-- The language of `Rel`: a binary and a ternary relation symbol. -/
def LRel : FirstOrder.Language.{0,0} := ⟨fun _ => Empty, RelRel⟩

section defs
variable {F : Type u} [Field F]

/-- Betweenness: `q = p + t (r - p)` for some `t ∈ [0,1] ⊆ F`. -/
def Bw [LinearOrder F] {d : ℕ} (p q r : Fin d → F) : Prop := ∃ t : F, 0 ≤ t ∧ t ≤ 1 ∧ q = p + t • (r - p)

/-- Euclidean congruence `(p,q) ≅ (r,s)`: equal squared Euclidean distances. -/
def Cong {d : ℕ} (p q r s : Fin d → F) : Prop := ∑ i, (p i - q i)^2 = ∑ i, (r i - s i)^2

/-- Lightlike relatedness: `(p₁-q₁)² = (p₂-q₂)² + ... + (p_d-q_d)²`. -/
def Lightlike {n : ℕ} (p q : Fin (n+2) → F) : Prop :=
  (p 0 - q 0)^2 = ∑ i : Fin (n+1), (p i.succ - q i.succ)^2

/-- `OAff` over `F`. -/
instance [LinearOrder F] (d : ℕ) : LOAff.Structure (Fin d → F) where
  funMap := fun f => nomatch f
  RelMap := fun r v => match r with
    | .bw => Bw (v 0) (v 1) (v 2)
/-- `Eucl` over `F`. -/
instance [LinearOrder F] (d : ℕ) : LEucl.Structure (Fin d → F) where
  funMap := fun f => nomatch f
  RelMap := fun r v => match r with
    | .cong => Cong (v 0) (v 1) (v 2) (v 3)
    | .bw => Bw (v 0) (v 1) (v 2)
/-- `Rel` over `F`. -/
instance [LinearOrder F] (n : ℕ) : LRel.Structure (Fin (n+2) → F) where
  funMap := fun f => nomatch f
  RelMap := fun r v => match r with
    | .light => Lightlike (v 0) (v 1)
    | .bw => Bw (v 0) (v 1) (v 2)
end defs

/-- `Conc G`: the finitary relations on the universe `M` that are first-order definable in the structure `G` (an
`L`-structure on `M`) without parameters. -/
def Conc (L : FirstOrder.Language.{0,0}) (M : Type u) [L.Structure M] : Set (Σ k : ℕ, Set (Fin k → M)) :=
  {R | (∅ : Set M).Definable L R.2}

/-- The diagonal matrix `diag(1,-1,...,-1)` of the Minkowski product. -/
def minkJ (F : Type u) [Field F] (n : ℕ) : Matrix (Fin (n+2)) (Fin (n+2)) F :=
  Matrix.diagonal (fun i => if i = 0 then 1 else -1)

/-- `m ≠ 0` is a similarity factor of the symmetric matrix `J`: some matrix `A` has `Aᵀ J A = m J`. -/
def SimFactor {F : Type u} [Field F] {n : ℕ} (J : Matrix (Fin (n+2)) (Fin (n+2)) F) (m : F) : Prop :=
  m ≠ 0 ∧ ∃ A : Matrix (Fin (n+2)) (Fin (n+2)) F, Aᵀ * J * A = m • J

/-- arXiv:2507.10289, Problem 5 asks, for an ordered field `F` and a dimension `d ≥ 2`: is `Conc OAff` a proper subset
of `Conc Eucl ∩ Conc Rel`? The answer depends on `F` and `d = n + 2`, and this statement determines it.
(1) For all `F` and `d`: it is a proper subset iff some `c > 0` in `F` satisfies `c² ≠ (m₁ m₂)^d` for all similarity
factors `m₁` of the Euclidean and `m₂` of the Minkowski product.
(2) For `d = 2` the answer is "no" over every ordered field.
(3) For odd `d` the answer is "yes" iff some positive element of `F` is not a `d`-th power.
(4) Over the rationals the answer is "yes" for every `d ≥ 3`.
(5) Over the reals the answer is "no" for every `d ≥ 2`. -/
def Statement : Prop :=
  (∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (n : ℕ),
    Conc LOAff (Fin (n+2) → F) ⊂ Conc LEucl (Fin (n+2) → F) ∩ Conc LRel (Fin (n+2) → F) ↔
      ∃ c : F, 0 < c ∧ ∀ m₁ m₂ : F, SimFactor (1 : Matrix (Fin (n+2)) (Fin (n+2)) F) m₁ → SimFactor (minkJ F n) m₂ →
        c^2 ≠ (m₁ * m₂)^(n+2)) ∧
  (∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    Conc LOAff (Fin 2 → F) = Conc LEucl (Fin 2 → F) ∩ Conc LRel (Fin 2 → F)) ∧
  (∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (n : ℕ), Odd (n+2) →
    (Conc LOAff (Fin (n+2) → F) ⊂ Conc LEucl (Fin (n+2) → F) ∩ Conc LRel (Fin (n+2) → F) ↔
      ∃ c : F, 0 < c ∧ ∀ x : F, x^(n+2) ≠ c)) ∧
  (∀ n : ℕ, 3 ≤ n+2 →
    Conc LOAff (Fin (n+2) → ℚ) ⊂ Conc LEucl (Fin (n+2) → ℚ) ∩ Conc LRel (Fin (n+2) → ℚ)) ∧
  (∀ n : ℕ, Conc LOAff (Fin (n+2) → ℝ) = Conc LEucl (Fin (n+2) → ℝ) ∩ Conc LRel (Fin (n+2) → ℝ))

section gen
variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ}

/-- plane embedding of 2x2 matrices -/
def emb (i j : Fin (n+2)) (a b c d : F) : Matrix (Fin (n+2)) (Fin (n+2)) F :=
  1 + Matrix.single i i (a-1) + Matrix.single i j b + Matrix.single j i c + Matrix.single j j (d-1)

lemma emb_mul {i j : Fin (n+2)} (h : i ≠ j) (a b c d a' b' c' d' : F) :
    emb i j a b c d * emb i j a' b' c' d' =
      emb i j (a*a'+b*c') (a*b'+b*d') (c*a'+d*c') (c*b'+d*d') := by
  have h' := h.symm
  simp only [emb, add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ h, Matrix.single_mul_single_of_ne _ _ _ _ h', add_zero, zero_add]
  ext k l
  simp only [Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> ring

lemma emb_one (i j : Fin (n+2)) : emb i j (1:F) 0 0 1 = 1 := by simp [emb]

lemma emb_transpose (i j : Fin (n+2)) (a b c d : F) : (emb i j a b c d)ᵀ = emb i j a c b d := by
  simp only [emb, transpose_add, transpose_one, transpose_single]; abel

lemma emb_transvection (i j : Fin (n+2)) (c : F) : Matrix.transvection i j c = emb i j 1 c 0 1 := by
  simp [emb, Matrix.transvection]

lemma J_emb (j : Fin (n+2)) (h : j ≠ 0) (a b c d : F) :
    minkJ F n * emb 0 j a b c d = emb 0 j a (-b) (-c) d * minkJ F n := by
  ext k l
  simp only [minkJ, diagonal_mul, mul_diagonal, emb, Matrix.add_apply, Matrix.single_apply, Matrix.one_apply]
  by_cases h1 : k = 0 <;> by_cases h2 : l = 0 <;> by_cases h3 : k = j <;> by_cases h4 : l = j <;>
   by_cases h5 : k = l <;> simp_all [eq_comm]

variable (P : Matrix (Fin (n+2)) (Fin (n+2)) F → Prop)
  (hmul : ∀ A B, P A → P B → P (A * B))
  (hinv : ∀ A B, A * B = 1 → P A → P B)
  (hE : ∀ (A : Matrix (Fin (n+2)) (Fin (n+2)) F) (m : F), m ≠ 0 → Aᵀ * A = m • 1 → P A)
  (hM : ∀ (A : Matrix (Fin (n+2)) (Fin (n+2)) F) (m : F), m ≠ 0 → Aᵀ * minkJ F n * A = m • minkJ F n → P A)

include hE in
lemma P_rot {i j : Fin (n+2)} (h : i ≠ j) (a b c d : F) (h1 : a*a+c*c = 1) (h2 : a*b+c*d=0)
    (h3 : b*b+d*d=1) : P (emb i j a b c d) := by
  refine hE _ 1 one_ne_zero ?_
  rw [emb_transpose, emb_mul h, h1, h2, h3, show b*a+d*c = 0 by linarith, emb_one, one_smul]

include hM in
lemma P_boost {j : Fin (n+2)} (h : j ≠ 0) (a b : F) (h1 : a*a-b*b = 1) : P (emb 0 j a b b a) := by
  refine hM _ 1 one_ne_zero ?_
  rw [emb_transpose, Matrix.mul_assoc, J_emb j h, ← Matrix.mul_assoc, emb_mul h.symm,
    show a*a+b*(-b) = 1 by linarith, show a*(-b)+b*a = 0 by ring, show b*a+a*(-b) = 0 by ring,
    show b*(-b)+a*a = 1 by linarith, emb_one, one_smul, one_mul]

/-- the unipotent matrix along the null direction -/
def N (j : Fin (n+2)) (x : F) := emb 0 j (1+x/2) (-(x/2)) (x/2) (1-x/2)

include hmul hE hM in
lemma P_N0 {j : Fin (n+2)} (h : j ≠ 0) : P (N j (-7/12 : F)) := by
  have e : N j (-7/12 : F) = emb 0 j (4/5) (-3/5) (3/5) (4/5) * emb 0 j (25/24) (7/24) (7/24) (25/24) *
      emb 0 j (3/5) (4/5) (-4/5) (3/5) := by
    rw [emb_mul h.symm, emb_mul h.symm, N]; congr 1 <;> norm_num
  rw [e]
  refine hmul _ _ (hmul _ _ (P_rot P hE h.symm _ _ _ _ ?_ ?_ ?_) (P_boost P hM h _ _ ?_)) (P_rot P hE h.symm _ _ _ _ ?_ ?_ ?_) <;> norm_num

include hmul hE hM in
lemma P_Nsq {j : Fin (n+2)} (h : j ≠ 0) (x s : F) (hx : P (N j x)) : P (N j (x*s^2)) := by
  by_cases hs : s = 0
  · subst hs
    have : N j (x*0^2) = (1 : Matrix (Fin (n+2)) (Fin (n+2)) F) := by simp [N, emb]
    rw [this]; exact hE 1 1 one_ne_zero (by simp)
  have e : N j (x*s^2) = emb 0 j ((s+1/s)/2) ((s-1/s)/2) ((s-1/s)/2) ((s+1/s)/2) * N j x *
      emb 0 j ((s+1/s)/2) (-((s-1/s)/2)) (-((s-1/s)/2)) ((s+1/s)/2) := by
    rw [N, N, emb_mul h.symm, emb_mul h.symm]; congr 1 <;> field_simp <;> ring
  rw [e]
  refine hmul _ _ (hmul _ _ (P_boost P hM h _ _ ?_) hx) (P_boost P hM h _ _ ?_) <;> field_simp <;> ring

lemma N_add {j : Fin (n+2)} (h : j ≠ 0) (x y : F) : N j x * N j y = N j (x+y) := by
  rw [N, N, N, emb_mul h.symm]; congr 1 <;> ring

include hmul hinv hE hM in
lemma P_N {j : Fin (n+2)} (h : j ≠ 0) (x : F) : P (N j x) := by
  have h0 := P_N0 P hmul hE hM h
  have h0' : P (N j (7/12 : F)) := by
    refine hinv _ _ ?_ h0
    rw [N_add h]; simp [N, emb]; norm_num
  have a := P_Nsq P hmul hE hM h _ ((x*(-12/7)+1)/2) h0
  have b := P_Nsq P hmul hE hM h _ ((x*(-12/7)-1)/2) h0'
  have := hmul _ _ a b
  rw [N_add h] at this
  convert this using 2; ring

include hmul hinv hE hM in
lemma P_tr0 {j : Fin (n+2)} (h : j ≠ 0) (z : F) : P (emb 0 j 1 z 0 1) := by
  have a := P_N P hmul hinv hE hM h
  have hD : P (emb 0 j (1:F) 0 0 (-1)) := P_rot P hE h.symm _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have e : emb 0 j 1 z 0 1 = N j 1 * (emb 0 j (1:F) 0 0 (-1) * N j (z/2) * emb 0 j (1:F) 0 0 (-1)) * N j (-1) := by
    rw [N, N, N]; simp only [emb_mul h.symm]; congr 1 <;> ring
  rw [e]
  exact hmul _ _ (hmul _ _ (a _) (hmul _ _ (hmul _ _ hD (a _)) hD)) (a _)

include hmul hinv hE hM in
lemma P_tr (i j : Fin (n+2)) (h : i ≠ j) (z : F) : P (Matrix.transvection i j z) := by
  obtain ⟨σ, h0, h1⟩ : ∃ σ : Equiv.Perm (Fin (n+2)), σ i = 0 ∧ σ j ≠ 0 := by
    refine ⟨Equiv.swap i 0, by simp, ?_⟩
    intro hh
    have : Equiv.swap i 0 j = Equiv.swap i 0 i := by rw [hh]; simp
    exact h ((Equiv.swap i 0).injective this).symm
  have hs : ∀ τ : Equiv.Perm (Fin (n+2)), P ((1 : Matrix (Fin (n+2)) (Fin (n+2)) F).submatrix τ id) := by
    intro τ
    refine hE _ 1 one_ne_zero ?_
    rw [transpose_submatrix, transpose_one, Matrix.submatrix_mul_equiv (e₂ := τ)]
    simp
  have key := P_tr0 P hmul hinv hE hM h1 z
  have e : Matrix.transvection i j z = (1 : Matrix (Fin (n+2)) (Fin (n+2)) F).submatrix σ id *
      emb 0 (σ j) 1 z 0 1 * (1 : Matrix (Fin (n+2)) (Fin (n+2)) F).submatrix σ.symm id := by
    rw [← emb_transvection]
    ext k l
    have : (1 : Matrix (Fin (n+2)) (Fin (n+2)) F).submatrix σ.symm id = (1 : Matrix (Fin (n+2)) (Fin (n+2)) F).submatrix id σ := by
      ext a b; simp [Matrix.one_apply, Equiv.symm_apply_eq]
    rw [this]
    have e2 : (1 : Matrix (Fin (n+2)) (Fin (n+2)) F).submatrix σ id * transvection 0 (σ j) z * (1 : Matrix (Fin (n+2)) (Fin (n+2)) F).submatrix id σ
       = (transvection 0 (σ j) z).submatrix σ σ := by
      ext a b
      simp [Matrix.mul_apply, Matrix.one_apply]
    rw [e2]
    simp only [Matrix.transvection, submatrix_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, ← h0, σ.injective.eq_iff]
  rw [e]
  exact hmul _ _ (hmul _ _ (hs _) key) (hs _)

include hmul hinv hE hM in
lemma P_swapdiag (i : Fin (n+2)) (a : F) (ha : a ≠ 0) :
    P (diagonal (Pi.mulSingle i a * Pi.mulSingle 0 a⁻¹)) := by
  by_cases hi : i = 0
  · subst hi
    rw [← Pi.mulSingle_mul, mul_inv_cancel₀ ha]
    simp only [Pi.mulSingle_one]
    exact hE _ 1 one_ne_zero (by simp)
  have t := P_tr P hmul hinv hE hM
  have e : diagonal (Pi.mulSingle i a * Pi.mulSingle 0 a⁻¹) = emb i 0 a 0 0 a⁻¹ := by
    ext k l
    simp only [emb, diagonal_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Pi.mul_apply, Pi.mulSingle_apply]
    by_cases h1 : k = 0 <;> by_cases h2 : l = 0 <;> by_cases h3 : k = i <;> by_cases h4 : l = i <;>
      by_cases h5 : k = l <;> simp_all [eq_comm]
  have t1 : ∀ z, P (emb i 0 1 z 0 1) := fun z => by rw [← emb_transvection]; exact t _ _ hi z
  have t2 : ∀ z, P (emb i 0 1 0 z 1) := fun z => by
    have := t 0 i (Ne.symm hi) z
    convert this using 1
    simp [emb, transvection]
  have e2 : emb i 0 a 0 0 a⁻¹ = emb i 0 1 a 0 1 * emb i 0 1 0 (-a⁻¹) 1 * emb i 0 1 a 0 1 *
      (emb i 0 1 (-1) 0 1 * emb i 0 1 0 1 1 * emb i 0 1 (-1) 0 1) := by
    simp only [emb_mul hi]; congr 1 <;> field_simp <;> ring
  rw [e, e2]
  exact hmul _ _ (hmul _ _ (hmul _ _ (t1 _) (t2 _)) (t1 _)) (hmul _ _ (hmul _ _ (t1 _) (t2 _)) (t1 _))

include hmul hinv hE hM in
lemma P_diag0 (D : Fin (n+2) → F) (hD : ∀ i, D i ≠ 0) :
    P (diagonal (D * Pi.mulSingle 0 (∏ i, D i)⁻¹)) := by
  have e : D * Pi.mulSingle 0 (∏ i, D i)⁻¹ = ∏ i, (Pi.mulSingle i (D i) * Pi.mulSingle 0 (D i)⁻¹) := by
    rw [Finset.prod_mul_distrib, Finset.univ_prod_mulSingle]
    congr 1
    ext k
    simp only [Finset.prod_apply, Pi.mulSingle_apply]
    by_cases h : k = 0 <;> simp [h]
  rw [e]
  refine Finset.prod_induction _ (fun D => P (diagonal D)) ?_ ?_ ?_
  · intro a b ha hb
    have := hmul _ _ ha hb
    rwa [diagonal_mul_diagonal] at this
  · exact hE _ 1 one_ne_zero (by simp)
  · intro i _
    exact P_swapdiag P hmul hinv hE hM i _ (hD i)

include hmul hinv hE hM in
theorem P_all
   (hc : ∀ c : F, 0 < c → ∃ m₁ m₂, SimFactor (1 : Matrix (Fin (n+2)) (Fin (n+2)) F) m₁ ∧ SimFactor (minkJ F n) m₂ ∧
     c^2 = (m₁*m₂)^(n+2)) (M : Matrix (Fin (n+2)) (Fin (n+2)) F) (hMd : M.det ≠ 0) : P M := by
  have t := P_tr P hmul hinv hE hM
  -- a matrix of every determinant
  have hC : ∀ c : F, c ≠ 0 → ∃ C, P C ∧ C.det = c := by
    intro c hc0
    obtain ⟨m₁, m₂, ⟨h1, A, hA⟩, ⟨h2, B, hB⟩, h3⟩ := hc |c| (abs_pos.2 hc0)
    rw [Matrix.mul_one] at hA
    have dA : A.det^2 = m₁^(n+2) := by
      have := congrArg det hA
      simpa [det_smul, sq] using this
    have hJ : (minkJ F n).det ≠ 0 := by
      rw [minkJ, det_diagonal]; exact Finset.prod_ne_zero_iff.2 (fun i _ => by split_ifs <;> simp)
    have dB : B.det^2 = m₂^(n+2) := by
      have := congrArg det hB
      rw [det_smul, det_mul, det_mul, det_transpose, Fintype.card_fin] at this
      apply mul_right_cancel₀ hJ; rw [← this]; ring
    have h4 : (A*B).det^2 = c^2 := by
      rw [det_mul, mul_pow, dA, dB, ← mul_pow, ← h3, sq_abs]
    have pAB := hmul _ _ (hE A m₁ h1 hA) (hM B m₂ h2 hB)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h | h
    · exact ⟨_, pAB, h⟩
    · refine ⟨diagonal (Pi.mulSingle 0 (-1)) * (A*B), hmul _ _ (hE _ 1 one_ne_zero ?_) pAB, ?_⟩
      · rw [diagonal_transpose, diagonal_mul_diagonal, one_smul, ← diagonal_one]
        congr 1; ext i; by_cases hi : i = 0 <;> simp [Pi.mulSingle_apply, hi]
      · rw [det_mul, h, det_diagonal]; simp
  refine diagonal_transvection_induction_of_det_ne_zero P M hMd ?_ (fun t' => t _ _ t'.hij _) (fun A B _ _ => hmul A B)
  intro D hD
  rw [det_diagonal] at hD
  have hD' := fun i => Finset.prod_ne_zero_iff.1 hD i (Finset.mem_univ i)
  obtain ⟨C, pC, dC⟩ := hC _ hD
  obtain ⟨L, L', D', hL⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec C
  have one : P 1 := hE 1 1 one_ne_zero (by simp)
  have lst : ∀ L : List (TransvectionStruct (Fin (n+2)) F), P (L.map TransvectionStruct.toMatrix).prod := by
    intro L
    induction L with
    | nil => simpa using one
    | cons a L ih => rw [List.map_cons, List.prod_cons]; exact hmul _ _ (t _ _ a.hij a.c) ih
  have detD' : ∏ i, D' i = ∏ i, D i := by
    rw [← dC, hL, det_mul, det_mul, TransvectionStruct.det_toMatrix_prod, TransvectionStruct.det_toMatrix_prod]
    simp
  have hD'' : ∀ i, D' i ≠ 0 := fun i => Finset.prod_ne_zero_iff.1 (detD' ▸ hD) i (Finset.mem_univ i)
  have pinv : ∀ A, A.det ≠ 0 → P A → P A⁻¹ := fun A hA h =>
    hinv A _ (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA)) h
  have pD' : P (diagonal D') := by
    have dl : ∀ L : List (TransvectionStruct (Fin (n+2)) F), (L.map TransvectionStruct.toMatrix).prod.det ≠ 0 := by
      intro L; simp
    have : diagonal D' = (L.map TransvectionStruct.toMatrix).prod⁻¹ * C * (L'.map TransvectionStruct.toMatrix).prod⁻¹ := by
      rw [hL]
      rw [Matrix.mul_assoc _ _ ((L'.map TransvectionStruct.toMatrix).prod⁻¹), Matrix.mul_assoc _ _ ((L'.map TransvectionStruct.toMatrix).prod⁻¹),
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (dl L')), Matrix.mul_one, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (dl L)), Matrix.one_mul]
    rw [this]
    exact hmul _ _ (hmul _ _ (pinv _ (dl _) (lst _)) pC) (pinv _ (dl _) (lst _))
  have a1 := P_diag0 P hmul hinv hE hM D hD'
  have a2 := P_diag0 P hmul hinv hE hM D' hD''
  rw [detD'] at a2
  have a3 := pinv _ (by
    rw [det_diagonal]; refine Finset.prod_ne_zero_iff.2 (fun i _ => mul_ne_zero (hD'' i) ?_)
    by_cases hi : i = 0 <;> simp [Pi.mulSingle_apply, hi, hD]) a2
  have a4 := hmul _ _ (hmul _ _ a1 a3) pD'
  convert a4 using 1
  have e : diagonal (D' * Pi.mulSingle 0 (∏ i, D i)⁻¹) * (diagonal ((D' * Pi.mulSingle 0 (∏ i, D i)⁻¹)⁻¹) : Matrix (Fin (n+2)) (Fin (n+2)) F) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i
    have : (D' * (Pi.mulSingle 0 (∏ i, D i)⁻¹ : Fin (n+2) → F)) i ≠ 0 := by
      refine mul_ne_zero (hD'' i) ?_
      by_cases hi : i = 0 <;> simp [Pi.mulSingle_apply, hi, hD]
    exact mul_inv_cancel₀ this
  rw [Matrix.inv_eq_right_inv e, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; ext i
  have h1 := hD'' i
  by_cases hi : i = 0
  · subst hi; simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same]; field_simp
  · simp [Pi.mulSingle_apply, hi, h1]
end gen

section
variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {d : ℕ}

/-- parameter-free definability in ordered affine geometry -/
def Df {α : Type} (S : Set (α → (Fin d → F))) : Prop := (∅ : Set (Fin d → F)).Definable LOAff S

variable {α β : Type}

lemma Df.of_eq {S T : Set (α → (Fin d → F))} (h : Df S) (e : ∀ v, v ∈ T ↔ v ∈ S) : Df T := by
  have : T = S := Set.ext e
  rwa [this]

lemma Df.and {S T : (α → (Fin d → F)) → Prop} (h : Df {v | S v}) (h' : Df {v | T v}) : Df {v | S v ∧ T v} :=
  Set.Definable.inter h h'
lemma Df.or {S T : (α → (Fin d → F)) → Prop} (h : Df {v | S v}) (h' : Df {v | T v}) : Df {v | S v ∨ T v} :=
  Set.Definable.union h h'
lemma Df.not {S : (α → (Fin d → F)) → Prop} (h : Df {v | S v}) : Df {v | ¬ S v} :=
  Set.Definable.compl h
lemma Df.imp {S T : (α → (Fin d → F)) → Prop} (h : Df {v | S v}) (h' : Df {v | T v}) : Df {v | S v → T v} :=
  (h.not.or h').of_eq (fun v => by simp only [Set.mem_ofPred_eq]; tauto)
lemma Df.iff {S T : (α → (Fin d → F)) → Prop} (h : Df {v | S v}) (h' : Df {v | T v}) : Df {v | S v ↔ T v} :=
  ((h.imp h').and (h'.imp h)).of_eq (fun v => by simp only [Set.mem_ofPred_eq]; tauto)
lemma Df.all_fin [Finite β] {S : β → (α → (Fin d → F)) → Prop} (h : ∀ b, Df {v | S b v}) : Df {v | ∀ b, S b v} := by
  have := Set.definable_iInter_of_finite (L := LOAff) (A := (∅ : Set (Fin d → F))) (f := fun b => {v | S b v}) h
  exact Df.of_eq this (fun v => by simp)
lemma Df.comp {S : (β → (Fin d → F)) → Prop} (h : Df {v | S v}) (f : β → α) : Df {v : α → (Fin d → F) | S (fun b => v (f b))} :=
  Set.Definable.preimage_comp f h
lemma Df.exs [Finite β] {S : (α → (Fin d → F)) → (β → (Fin d → F)) → Prop}
    (h : Df {w : α ⊕ β → (Fin d → F) | S (fun a => w (Sum.inl a)) (fun b => w (Sum.inr b))}) :
    Df {v | ∃ x, S v x} := by
  have := Set.Definable.exists_of_finite (L := LOAff) (A := (∅ : Set (Fin d → F))) (α := α) (β := β) h
  exact Df.of_eq this (fun v => by simp)
lemma Df.ex {S : (α → (Fin d → F)) → (Fin d → F) → Prop}
    (h : Df {w : α ⊕ Unit → (Fin d → F) | S (fun a => w (Sum.inl a)) (w (Sum.inr ()))}) :
    Df {v | ∃ x, S v x} := by
  refine (Df.exs (β := Unit) (S := fun v x => S v (x ())) h).of_eq (fun v => ?_)
  exact ⟨fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩, fun ⟨x, hx⟩ => ⟨x (), hx⟩⟩
lemma Df.all {S : (α → (Fin d → F)) → (Fin d → F) → Prop}
    (h : Df {w : α ⊕ Unit → (Fin d → F) | S (fun a => w (Sum.inl a)) (w (Sum.inr ()))}) :
    Df {v | ∀ x, S v x} := by
  refine (Df.ex (S := fun v x => ¬ S v x) h.not).not.of_eq (fun v => ?_)
  simp

lemma df_eq (i j : α) : Df {v : α → (Fin d → F) | v i = v j} := by
  refine Set.empty_definable_iff.2 ⟨Language.Term.equal (Language.var i) (Language.var j), ?_⟩
  ext v; simp [Language.Formula.realize_equal]

lemma df_bw (i j k : α) : Df {v : α → (Fin d → F) | Bw (v i) (v j) (v k)} := by
  refine Set.empty_definable_iff.2 ⟨Language.Relations.formula (L := LOAff) OAffRel.bw ![Language.var i, Language.var j, Language.var k], ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Set.ofPred, Language.Formula.realize_rel]
  rfl

/-- `r` lies on the line through `p` and `q`, parametrised. -/
def K (p q r : Fin d → F) : Prop := ∃ t : F, r = p + t • (q - p)

lemma K_iff (p q r : Fin d → F) : K p q r ↔ (p = q ∧ r = p) ∨ (p ≠ q ∧ (Bw p r q ∨ Bw p q r ∨ Bw r p q)) := by
  constructor
  · rintro ⟨t, rfl⟩
    by_cases h : p = q
    · left; subst h; simp
    · right; refine ⟨h, ?_⟩
      rcases le_or_gt t 0 with h0 | h0
      · right; right
        have : (0:F) < 1 - t := by linarith
        refine ⟨-t/(1-t), div_nonneg (by linarith) this.le, (div_le_one this).2 (by linarith), ?_⟩
        ext i; simp; field_simp; ring
      · rcases le_or_gt t 1 with h1 | h1
        · left; exact ⟨t, h0.le, h1, rfl⟩
        · right; left
          refine ⟨1/t, by positivity, (div_le_one h0).2 h1.le, ?_⟩
          ext i; simp; field_simp; ring
  · rintro (⟨rfl, rfl⟩ | ⟨h, ⟨t, _, _, h1⟩ | ⟨t, _, _, h1⟩ | ⟨t, _, _, h1⟩⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨t, h1⟩
    · have ht : t ≠ 0 := by rintro rfl; apply h; simp [h1]
      refine ⟨1/t, ?_⟩
      rw [h1]; ext i; simp; field_simp; ring
    · have ht : 1 - t ≠ 0 := by
        intro h0; have : t = 1 := by linarith
        subst this; apply h; simp [h1]
      refine ⟨-t/(1-t), ?_⟩
      have : ∀ i, p i = r i + t * (q i - r i) := fun i => by rw [h1]; simp
      ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp; linear_combination -this i

lemma df_K (i j k : α) : Df {v : α → (Fin d → F) | K (v i) (v j) (v k)} := by
  simp only [K_iff]
  exact ((df_eq _ _).and (df_eq _ _)).or ((df_eq _ _).not.and ((df_bw _ _ _).or ((df_bw _ _ _).or (df_bw _ _ _))))

/-- noncollinear -/
def NC (p q r : Fin d → F) : Prop := p ≠ q ∧ ¬ K p q r
lemma df_NC (i j k : α) : Df {v : α → (Fin d → F) | NC (v i) (v j) (v k)} :=
  (df_eq _ _).not.and (df_K _ _ _).not

lemma NC.ind {p q r : Fin d → F} (h : NC p q r) {a b : F} (e : a • (q - p) + b • (r - p) = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    apply h.2
    refine ⟨-a/b, ?_⟩
    ext i
    have := congrFun e i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    field_simp; linear_combination this
  subst hb
  refine ⟨?_, rfl⟩
  by_contra ha
  apply h.1
  have : q - p = 0 := by simpa [ha] using e
  exact (sub_eq_zero.1 this).symm

lemma NC.of_ind {p q r : Fin d → F} (h : ∀ a b : F, a • (q - p) + b • (r - p) = 0 → a = 0 ∧ b = 0) : NC p q r := by
  constructor
  · rintro rfl; have := (h 1 0 (by simp)).1; exact one_ne_zero this
  · rintro ⟨t, rfl⟩; have := (h (-t) 1 (by simp)).2; exact one_ne_zero this

lemma NC.ext {p q r : Fin d → F} (h : NC p q r) {a b a' b' : F}
    (e : a • (q - p) + b • (r - p) = a' • (q - p) + b' • (r - p)) : a = a' ∧ b = b' := by
  have := h.ind (a := a - a') (b := b - b') (by
    have := sub_eq_zero.2 e
    rw [← this]; module)
  exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩

/-- parallel, for noncollinear p q r -/
def Par (p q r s : Fin d → F) : Prop :=
  s = r ∨ ((∃ u : Fin d → F, ∃ v : Fin d → F, K p q u ∧ K p r v ∧ K u v s) ∧ ¬ ∃ z : Fin d → F, K p q z ∧ K r s z)
lemma df_Par (i j k l : α) : Df {v : α → (Fin d → F) | Par (v i) (v j) (v k) (v l)} :=
  (df_eq _ _).or ((Df.ex (Df.ex ((df_K _ _ _).and ((df_K _ _ _).and (df_K _ _ _))))).and
    (Df.ex ((df_K _ _ _).and (df_K _ _ _))).not)

lemma plane_iff {p q r s : Fin d → F} :
    (∃ u : Fin d → F, ∃ v : Fin d → F, K p q u ∧ K p r v ∧ K u v s) ↔ ∃ a b : F, s = p + a • (q - p) + b • (r - p) := by
  constructor
  · rintro ⟨u, v, ⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩
    exact ⟨a - c * a, c * b, by module⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨p + (2*a) • (q - p), p + (2*b) • (r - p), ⟨_, rfl⟩, ⟨_, rfl⟩, 1/2, by module⟩

lemma Par_iff {p q r s : Fin d → F} (h : NC p q r) : Par p q r s ↔ ∃ k : F, s - r = k • (q - p) := by
  rw [Par, plane_iff]
  constructor
  · rintro (rfl | ⟨⟨a, b, rfl⟩, h2⟩)
    · exact ⟨0, by simp⟩
    · by_cases hb : b = 1
      · subst hb; exact ⟨a, by module⟩
      · exfalso; apply h2
        have hb' : 1 - b ≠ 0 := fun h => hb (by linarith)
        refine ⟨p + (a/(1-b)) • (q-p), ⟨_, rfl⟩, 1/(1-b), ?_⟩
        ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        field_simp; ring
  · rintro ⟨k, hk⟩
    by_cases h0 : k = 0
    · left; subst h0; rw [zero_smul] at hk; exact sub_eq_zero.1 hk
    right
    have hs : s = r + k • (q - p) := by rw [← hk]; abel
    refine ⟨⟨k, 1, by rw [hs]; module⟩, ?_⟩
    rintro ⟨z, ⟨a, ha⟩, ⟨b, hb⟩⟩
    have := h.ext (a := a) (b := 0) (a' := b*k) (b' := 1) (by
      have e := ha.symm.trans hb
      rw [hs] at e
      calc _ = p + a • (q - p) - p := by module
        _ = r + b • (r + k • (q - p) - r) - p := by rw [e]
        _ = _ := by module)
    exact zero_ne_one this.2

/-- scalar transport : x = o + t(a-o), y = o + t(b-o) for noncollinear o a b -/
def Sc (o a b x y : Fin d → F) : Prop :=
  (x = a ∧ y = b) ∨ (x ≠ a ∧ K o a x ∧ K o b y ∧ Par a b x y)
lemma df_Sc (i j k l m : α) : Df {v : α → (Fin d → F) | Sc (v i) (v j) (v k) (v l) (v m)} :=
  ((df_eq _ _).and (df_eq _ _)).or ((df_eq _ _).not.and ((df_K _ _ _).and ((df_K _ _ _).and (df_Par _ _ _ _))))

lemma Sc_iff {o a b x y : Fin d → F} (h : NC o a b) :
    Sc o a b x y ↔ ∃ t : F, x = o + t • (a - o) ∧ y = o + t • (b - o) := by
  have nc : ∀ t : F, t ≠ 1 → NC a b (o + t • (a - o)) := by
    intro t ht
    refine NC.of_ind (fun c e he => ?_)
    have := h.ind (a := -c + e*(t-1)) (b := c) (by rw [← he]; module)
    obtain ⟨h1, h2⟩ := this
    subst h2
    refine ⟨rfl, ?_⟩
    have : e * (t-1) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 ht)
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨hx, ⟨t, rfl⟩, ⟨u, rfl⟩, h2⟩)
    · exact ⟨1, by module, by module⟩
    · have ht : t ≠ 1 := by rintro rfl; apply hx; module
      obtain ⟨k, hk⟩ := (Par_iff (nc t ht)).1 h2
      have := h.ext (a := -t) (b := u) (a' := -k) (b' := k) (by
        calc _ = o + u • (b - o) - (o + t • (a - o)) := by module
          _ = _ := hk
          _ = _ := by module)
      have : u = t := by linarith [this.1, this.2]
      exact ⟨t, rfl, by rw [this]⟩
  · rintro ⟨t, rfl, rfl⟩
    by_cases ht : t = 1
    · left; subst ht; exact ⟨by module, by module⟩
    · right
      refine ⟨?_, ⟨t, rfl⟩, ⟨t, rfl⟩, (Par_iff (nc t ht)).2 ⟨t, by module⟩⟩
      intro e
      have := h.ext (a := t) (b := 0) (a' := 1) (b' := 0) (by
        calc _ = o + t • (a - o) - o := by module
          _ = a - o := by rw [e]
          _ = _ := by module)
      exact ht this.1

/-- vector addition with origin `o`, generic case -/
def Va0 (o p q r : Fin d → F) : Prop :=
  (p = o ∧ r = q) ∨ (q = o ∧ r = p) ∨ (NC o p q ∧ Par o p q r ∧ NC o q p ∧ Par o q p r)
lemma df_Va0 (i j k l : α) : Df {v : α → (Fin d → F) | Va0 (v i) (v j) (v k) (v l)} :=
  ((df_eq _ _).and (df_eq _ _)).or (((df_eq _ _).and (df_eq _ _)).or
    ((df_NC _ _ _).and ((df_Par _ _ _ _).and ((df_NC _ _ _).and (df_Par _ _ _ _)))))

lemma Va0.sound {o p q r : Fin d → F} (h : Va0 o p q r) : r - o = (p - o) + (q - o) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h, h1, h', h2⟩
  · simp
  · simp
  · obtain ⟨k, hk⟩ := (Par_iff h).1 h1
    obtain ⟨l, hl⟩ := (Par_iff h').1 h2
    have := h.ext (a := k) (b := 1) (a' := 1) (b' := l) (by
      calc _ = (r - q) + (q - o) := by rw [hk]; module
        _ = (r - p) + (p - o) := by abel
        _ = _ := by rw [hl]; module)
    have e : r - o = (r - q) + (q - o) := by abel
    rw [e, hk, this.1, one_smul]

lemma NC.symm {p q r : Fin d → F} (h : NC p q r) : NC p r q :=
  NC.of_ind (fun a b e => (h.ind (a := b) (b := a) (by rw [← e]; abel)).symm)

lemma Va0.complete {o p q : Fin d → F} (h : NC o p q ∨ p = o ∨ q = o) : Va0 o p q (p + q - o) := by
  rcases h with h | rfl | rfl
  · right; right
    exact ⟨h, (Par_iff h).2 ⟨1, by module⟩, h.symm, (Par_iff h.symm).2 ⟨1, by module⟩⟩
  · left; exact ⟨rfl, by abel⟩
  · right; left; exact ⟨rfl, by abel⟩

/-- vector addition with origin `o` -/
def Va (o p q r : Fin d → F) : Prop := ∃ c, ∃ u, ∃ w, Va0 o p c u ∧ Va0 o u q w ∧ Va0 o r c w
lemma df_Va (i j k l : α) : Df {v : α → (Fin d → F) | Va (v i) (v j) (v k) (v l)} :=
  Df.ex (Df.ex (Df.ex ((df_Va0 _ _ _ _).and ((df_Va0 _ _ _ _).and (df_Va0 _ _ _ _)))))

end

section
variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ}

lemma exists_NC (o p : Fin (n+2) → F) (h : p ≠ o) : ∃ c, NC o p c := by
  by_contra hc
  push Not at hc
  have hk : ∀ c, K o p c := fun c => by
    by_contra hk; exact hc c ⟨h.symm, hk⟩
  obtain ⟨s, hs⟩ := hk (o + Pi.single 0 1)
  obtain ⟨t, ht⟩ := hk (o + Pi.single 1 1)
  have hs := add_left_cancel hs
  have ht := add_left_cancel ht
  have a := congrFun hs 0
  have b := congrFun hs 1
  have a' := congrFun ht 0
  have b' := congrFun ht 1
  simp at a b a' b'
  rcases b with b | b
  · subst b; simp at a
  · rw [b] at b'; simp at b'

lemma Va_iff {o p q r : Fin (n+2) → F} : Va o p q r ↔ r - o = (p - o) + (q - o) := by
  constructor
  · rintro ⟨c, u, w, h1, h2, h3⟩
    have h1 := h1.sound
    have h2 := h2.sound
    have h3 := h3.sound
    rw [h1, h3] at h2
    have : r - o = (r - o + (c - o)) - (c - o) := by abel
    rw [this, h2]; abel
  · intro h
    have hr : r = p + q - o := by rw [← sub_add_cancel r o, h]; abel
    subst hr
    by_cases hp : p = o
    · subst hp
      refine ⟨p, p, q, ?_, ?_, ?_⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, by abel⟩)
    by_cases hk : K o p q
    · obtain ⟨t, rfl⟩ := hk
      obtain ⟨c, hc⟩ := exists_NC o p hp
      refine ⟨c, p + c - o, p + (o + t • (p - o)) - o + c - o, Va0.complete (Or.inl hc), ?_, ?_⟩
      · have : p + (o + t • (p - o)) - o + c - o = (p + c - o) + (o + t • (p - o)) - o := by abel
        rw [this]
        apply Va0.complete
        by_cases ht : t = 0
        · right; right; subst ht; simp
        · left
          refine NC.of_ind (fun a b e => ?_)
          have := hc.ind (a := a + b * t) (b := a) (by rw [← e]; module)
          obtain ⟨h1, h2⟩ := this
          subst h2
          refine ⟨rfl, ?_⟩
          have : b * t = 0 := by linarith
          exact (mul_eq_zero.1 this).resolve_right ht
      · apply Va0.complete
        by_cases ht : 1 + t = 0
        · right; left
          have : t = -1 := by linarith
          subst this; module
        · left
          refine NC.of_ind (fun a b e => ?_)
          have := hc.ind (a := a * (1+t)) (b := b) (by rw [← e]; module)
          exact ⟨(mul_eq_zero.1 this.1).resolve_right ht, this.2⟩
    · refine ⟨o, p, p + q - o, ?_, ?_, ?_⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Va0.complete (Or.inl ⟨fun h => hp h.symm, hk⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)

/-- finite sums with origin o -/
lemma df_sum {α : Type} (o : α) : ∀ (k : ℕ) (y : Fin k → α) (p : α),
    Df {v : α → (Fin (n+2) → F) | v p - v o = ∑ i, (v (y i) - v o)} := by
  intro k
  induction k generalizing α with
  | zero =>
    intro y p
    refine (df_eq p o).of_eq (fun v => ?_)
    simp [sub_eq_zero]
  | succ k ih =>
    intro y p
    refine (Df.ex (S := fun v s => (s - v o = ∑ i : Fin k, (v (y i.castSucc) - v o)) ∧ Va (v o) s (v (y (Fin.last k))) (v p)) ?_).of_eq ?_
    · exact (ih (Sum.inl o) (fun i => Sum.inl (y i.castSucc)) (Sum.inr ())).and (df_Va _ _ _ _)
    · intro v
      simp only [Set.mem_ofPred_eq, Va_iff, Fin.sum_univ_castSucc]
      constructor
      · intro h
        exact ⟨(∑ i : Fin k, (v (y i.castSucc) - v o)) + v o, by abel, by rw [h]; abel⟩
      · rintro ⟨s, h1, h2⟩
        rw [h2, h1]

end

section frames
variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ} {α β : Type}

/-- matrix of a frame -/
def Mat (e : Fin (n+3) → Fin (n+2) → F) : Matrix (Fin (n+2)) (Fin (n+2)) F :=
  Matrix.of fun i j => e i.succ j - e 0 j
def IsFrame (e : Fin (n+3) → Fin (n+2) → F) : Prop := (Mat e).det ≠ 0
def act (e : Fin (n+3) → Fin (n+2) → F) (x : Fin (n+2) → F) : Fin (n+2) → F := e 0 + x ᵥ* Mat e
noncomputable def inv (e : Fin (n+3) → Fin (n+2) → F) (x : Fin (n+2) → F) : Fin (n+2) → F := (x - e 0) ᵥ* (Mat e)⁻¹

lemma act_sum (e : Fin (n+3) → Fin (n+2) → F) (x : Fin (n+2) → F) :
    act e x - e 0 = ∑ i, x i • (e i.succ - e 0) := by
  ext j
  simp [act, Mat, Matrix.vecMul, dotProduct]

lemma act_inv {e : Fin (n+3) → Fin (n+2) → F} (h : IsFrame e) (x : Fin (n+2) → F) : act e (inv e x) = x := by
  simp only [act, inv, Matrix.vecMul_vecMul]
  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h), Matrix.vecMul_one]; abel

lemma inv_act {e : Fin (n+3) → Fin (n+2) → F} (h : IsFrame e) (x : Fin (n+2) → F) : inv e (act e x) = x := by
  simp only [act, inv, add_sub_cancel_left, Matrix.vecMul_vecMul]
  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h), Matrix.vecMul_one]

lemma act_injective {e : Fin (n+3) → Fin (n+2) → F} (h : IsFrame e) : Function.Injective (act e) :=
  Function.LeftInverse.injective (inv_act h)
lemma inv_injective {e : Fin (n+3) → Fin (n+2) → F} (h : IsFrame e) : Function.Injective (inv e) :=
  Function.LeftInverse.injective (act_inv h)

lemma frame_iff (e : Fin (n+3) → Fin (n+2) → F) : IsFrame e ↔
    ∀ p, ∃ y : Fin (n+2) → Fin (n+2) → F, (∀ i, K (e 0) (e i.succ) (y i)) ∧ p - e 0 = ∑ i, (y i - e 0) := by
  constructor
  · intro h p
    refine ⟨fun i => e 0 + inv e p i • (e i.succ - e 0), fun i => ⟨_, rfl⟩, ?_⟩
    have := act_sum e (inv e p)
    rw [act_inv h] at this
    rw [this]; simp
  · intro h
    have : Function.Surjective (Mat e).vecMul := by
      intro q
      obtain ⟨y, hy, hs⟩ := h (q + e 0)
      choose t ht using hy
      refine ⟨t, ?_⟩
      have h2 := act_sum e t
      simp only [act, add_sub_cancel_left] at h2
      show t ᵥ* Mat e = q
      rw [h2]
      rw [add_sub_cancel_right] at hs
      rw [hs]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [ht i]; simp
    have hu := Matrix.vecMul_surjective_iff_isUnit.1 this
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero

lemma df_frame (f : Fin (n+3) → α) : Df {v : α → (Fin (n+2) → F) | IsFrame (fun i => v (f i))} := by
  simp only [frame_iff]
  exact Df.all (Df.exs ((Df.all_fin (fun i => df_K _ _ _)).and (df_sum _ _ _ _)))

lemma NC_frame {e : Fin (n+3) → Fin (n+2) → F} (h : IsFrame e) {i j : Fin (n+2)} (hij : i ≠ j) :
    NC (e 0) (e i.succ) (e j.succ) := by
  refine NC.of_ind (fun a b he => ?_)
  have h1 := act_sum e (Pi.single i a + Pi.single j b)
  have h2 : ∑ k, (Pi.single i a + Pi.single j b : Fin (n+2) → F) k • (e k.succ - e 0) = 0 := by
    rw [← he]
    simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul]
  rw [h2] at h1
  have h3 : (Pi.single i a + Pi.single j b : Fin (n+2) → F) = 0 := by
    apply act_injective h
    rw [sub_eq_zero.1 h1]; simp [act]
  have a1 := congrFun h3 i
  have a2 := congrFun h3 j
  simp [hij, hij.symm] at a1 a2
  exact ⟨a1, a2⟩

/-- coordinate on the first axis -/
noncomputable def co (e : Fin (n+3) → Fin (n+2) → F) (y : Fin (n+2) → F) : F := inv e y 0
def pt (e : Fin (n+3) → Fin (n+2) → F) (t : F) : Fin (n+2) → F := e 0 + t • (e (0 : Fin (n+2)).succ - e 0)

lemma pt_eq (e : Fin (n+3) → Fin (n+2) → F) (t : F) : pt e t = act e (Pi.single 0 t) := by
  have := act_sum e (Pi.single 0 t)
  rw [← sub_add_cancel (act e _) (e 0), this]
  simp [pt, Pi.single_apply, ite_smul]; abel

lemma co_pt {e : Fin (n+3) → Fin (n+2) → F} (h : IsFrame e) (t : F) : co e (pt e t) = t := by
  rw [co, pt_eq, inv_act h]; simp

def OnL (e : Fin (n+3) → Fin (n+2) → F) (y : Fin (n+2) → F) : Prop := K (e 0) (e (0 : Fin (n+2)).succ) y
lemma onL_pt (e : Fin (n+3) → Fin (n+2) → F) (t : F) : OnL e (pt e t) := ⟨t, rfl⟩
lemma pt_co {e : Fin (n+3) → Fin (n+2) → F} (h : IsFrame e) {y : Fin (n+2) → F} (hy : OnL e y) : pt e (co e y) = y := by
  obtain ⟨t, rfl⟩ := hy
  have := co_pt h t
  rw [pt] at this
  rw [this]; rfl

variable (n) in
/-- coded scalar sets -/
def SC (S : (α → F) → Prop) : Prop :=
  Df {w : Fin (n+3) ⊕ α → (Fin (n+2) → F) | (IsFrame (fun i => w (Sum.inl i)) ∧ ∀ a, OnL (fun i => w (Sum.inl i)) (w (Sum.inr a))) ∧
    S (fun a => co (fun i => w (Sum.inl i)) (w (Sum.inr a)))}

lemma df_base [Finite α] {γ : Type} (f : Fin (n+3) → γ) (g : α → γ) :
    Df {w : γ → (Fin (n+2) → F) | IsFrame (fun i => w (f i)) ∧ ∀ a, OnL (fun i => w (f i)) (w (g a))} :=
  (df_frame _).and (Df.all_fin (fun a => df_K _ _ _))

lemma SC.of {S : (α → F) → Prop} [Finite α] {T : (Fin (n+3) ⊕ α → (Fin (n+2) → F)) → Prop} (h : Df {w | T w})
   (H : ∀ w, IsFrame (fun i => w (Sum.inl i)) → (∀ a, OnL (fun i => w (Sum.inl i)) (w (Sum.inr a))) →
    (S (fun a => co (fun i => w (Sum.inl i)) (w (Sum.inr a))) ↔ T w)) : SC n S := by
  refine ((df_base Sum.inl Sum.inr).and h).of_eq (fun w => ?_)
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, (H w h1 h2).1 h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h2⟩, (H w h1 h2).2 h3⟩

lemma SC.and {S T : (α → F) → Prop} (h : SC n S) (h' : SC n T) : SC n (fun t => S t ∧ T t) :=
  (Df.and h h').of_eq (fun w => by simp only [Set.mem_ofPred_eq]; tauto)
lemma SC.not [Finite α] {S : (α → F) → Prop} (h : SC n S) : SC n (fun t => ¬ S t) :=
  SC.of (Df.not h) (fun w h1 h2 => by simp only [h1, h2, true_and, implies_true])
lemma SC.comp [Finite α] {S : (β → F) → Prop} (h : SC n S) (f : β → α) : SC n (fun t : α → F => S (fun b => t (f b))) :=
  SC.of (Df.comp h (Sum.map id f)) (fun w h1 h2 => by
    simp only [Sum.map_inl, Sum.map_inr, id, h1, h2, true_and, implies_true])
lemma SC.exs [Finite α] [Finite β] {S : (α → F) → (β → F) → Prop}
    (h : SC n (fun u : α ⊕ β → F => S (fun a => u (Sum.inl a)) (fun b => u (Sum.inr b)))) :
    SC n (fun t => ∃ s, S t s) := by
  refine SC.of (T := fun w => ∃ y : β → (Fin (n+2) → F),
     (IsFrame (fun i => w (Sum.inl i)) ∧ ∀ a : α ⊕ β, OnL (fun i => w (Sum.inl i)) (Sum.elim (fun a => w (Sum.inr a)) y a)) ∧
     S (fun a => co (fun i => w (Sum.inl i)) (w (Sum.inr a))) (fun b => co (fun i => w (Sum.inl i)) (y b))) (Df.exs ?_) ?_
  · refine (Df.comp h (Sum.elim (fun i => Sum.inl (Sum.inl i)) (Sum.elim (fun a => Sum.inl (Sum.inr a)) Sum.inr))).of_eq (fun w => ?_)
    simp only [Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, Sum.forall]
  · intro w h1 h2
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨fun b => pt (fun i => w (Sum.inl i)) (s b), ⟨h1, ?_⟩, ?_⟩
      · rintro (a | b)
        · exact h2 a
        · exact onL_pt _ _
      · simp only [co_pt h1]; exact hs
    · rintro ⟨y, _, h⟩; exact ⟨_, h⟩
lemma SC.ex [Finite α] {S : (α → F) → F → Prop}
    (h : SC n (fun u : α ⊕ Unit → F => S (fun a => u (Sum.inl a)) (u (Sum.inr ())))) :
    SC n (fun t => ∃ s, S t s) := by
  have := SC.exs (β := Unit) (S := fun t s => S t (s ())) h
  convert this using 2 with t
  exact ⟨fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩, fun ⟨x, hx⟩ => ⟨x (), hx⟩⟩
lemma SC.all_fin [Finite α] [Finite β] {S : β → (α → F) → Prop} (h : ∀ b, SC n (S b)) : SC n (fun t => ∀ b, S b t) :=
  SC.of (Df.all_fin h) (fun w h1 h2 => by simp only [h1, h2, true_and, implies_true])

lemma sc_eq [Finite α] (i j : α) : SC n (fun t : α → F => t i = t j) :=
  SC.of (df_eq (Sum.inr i) (Sum.inr j)) (fun w h1 h2 => by
    beta_reduce
    constructor
    · intro h; rw [← pt_co h1 (h2 i), h, pt_co h1 (h2 j)]
    · intro h; rw [h])
lemma sc_zero [Finite α] (i : α) : SC n (fun t : α → F => t i = 0) :=
  SC.of (df_eq (Sum.inr i) (Sum.inl 0)) (fun w h1 h2 => by
    beta_reduce
    constructor
    · intro h; rw [← pt_co h1 (h2 i), h]; simp [pt]
    · intro h
      have : w (Sum.inr i) = pt (fun i => w (Sum.inl i)) 0 := by rw [h]; simp [pt]
      rw [this, co_pt h1])
lemma sc_one [Finite α] (i : α) : SC n (fun t : α → F => t i = 1) :=
  SC.of (df_eq (Sum.inr i) (Sum.inl (0 : Fin (n+2)).succ)) (fun w h1 h2 => by
    beta_reduce
    constructor
    · intro h; rw [← pt_co h1 (h2 i), h]; simp [pt]
    · intro h
      have : w (Sum.inr i) = pt (fun i => w (Sum.inl i)) 1 := by rw [h]; simp [pt]
      rw [this, co_pt h1])
lemma pt_inj {e : Fin (n+3) → Fin (n+2) → F} (h : IsFrame e) {s t : F} : pt e s = pt e t ↔ s = t :=
  ⟨fun h' => by rw [← co_pt h s, h', co_pt h], fun h => by rw [h]⟩
lemma sc_add [Finite α] (i j k : α) : SC n (fun t : α → F => t k = t i + t j) :=
  SC.of (df_Va (Sum.inl 0) (Sum.inr i) (Sum.inr j) (Sum.inr k)) (fun w h1 h2 => by
    beta_reduce
    rw [← pt_inj h1, Va_iff, pt_co h1 (h2 k), ← sub_left_inj (a := w (Sum.inl 0))]
    have e : pt (fun i => w (Sum.inl i)) (co (fun i => w (Sum.inl i)) (w (Sum.inr i)) + co (fun i => w (Sum.inl i)) (w (Sum.inr j))) - w (Sum.inl 0) =
      (pt (fun i => w (Sum.inl i)) (co (fun i => w (Sum.inl i)) (w (Sum.inr i))) - w (Sum.inl 0)) +
      (pt (fun i => w (Sum.inl i)) (co (fun i => w (Sum.inl i)) (w (Sum.inr j))) - w (Sum.inl 0)) := by
      simp only [pt]; module
    rw [e, pt_co h1 (h2 i), pt_co h1 (h2 j)])

lemma mul_geo {e : Fin (n+3) → Fin (n+2) → F} (h : IsFrame e) (s t r : F) :
    r = s * t ↔ ∃ y, Sc (e 0) (e (0 : Fin (n+2)).succ) (e (1 : Fin (n+2)).succ) (pt e t) y ∧
      ((pt e s = e 0 ∧ pt e r = e 0) ∨ (pt e s ≠ e 0 ∧ Sc (e 0) (pt e s) (e (1 : Fin (n+2)).succ) (pt e r) y)) := by
  have nc := NC_frame h (i := 0) (j := 1) (by simp)
  have z : ∀ s, pt e s = e 0 ↔ s = 0 := fun s => by
    rw [← pt_inj h (t := 0)]; simp [pt]
  have nc' : s ≠ 0 → NC (e 0) (pt e s) (e (1 : Fin (n+2)).succ) := by
    intro hs
    refine NC.of_ind (fun a b he => ?_)
    have := nc.ind (a := a * s) (b := b) (by rw [← he, pt]; module)
    exact ⟨(mul_eq_zero.1 this.1).resolve_right hs, this.2⟩
  constructor
  · rintro rfl
    refine ⟨e 0 + t • (e (1 : Fin (n+2)).succ - e 0), (Sc_iff nc).2 ⟨t, rfl, rfl⟩, ?_⟩
    by_cases hs : s = 0
    · left; subst hs; simp [pt]
    · right; rw [Ne, z]
      exact ⟨hs, (Sc_iff (nc' hs)).2 ⟨t, by simp only [pt]; module, rfl⟩⟩
  · rintro ⟨y, h1, h2⟩
    rw [Sc_iff nc] at h1
    obtain ⟨t', h1, rfl⟩ := h1
    have := (pt_inj h).1 (h1 : pt e t = pt e t'); subst this
    rw [Ne, z, z] at h2
    rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h3, h4]; simp
    · rw [Sc_iff (nc' h3)] at h4
      obtain ⟨u, h5, h6⟩ := h4
      have := nc.ext (a := 0) (b := t) (a' := 0) (b' := u) (by
        have := add_left_cancel h6
        rw [this])
      rw [← this.2] at h5
      apply (pt_inj h).1
      rw [h5]; simp only [pt]; module

lemma sc_mul [Finite α] (i j k : α) : SC n (fun t : α → F => t k = t i * t j) :=
  SC.of (T := fun w => ∃ y, Sc (w (Sum.inl 0)) (w (Sum.inl (0 : Fin (n+2)).succ)) (w (Sum.inl (1 : Fin (n+2)).succ)) (w (Sum.inr j)) y ∧
      ((w (Sum.inr i) = w (Sum.inl 0) ∧ w (Sum.inr k) = w (Sum.inl 0)) ∨ (w (Sum.inr i) ≠ w (Sum.inl 0) ∧
        Sc (w (Sum.inl 0)) (w (Sum.inr i)) (w (Sum.inl (1 : Fin (n+2)).succ)) (w (Sum.inr k)) y)))
    (Df.ex ((df_Sc _ _ _ _ _).and (((df_eq _ _).and (df_eq _ _)).or ((df_eq _ _).not.and (df_Sc _ _ _ _ _)))))
    (fun w h1 h2 => by
      beta_reduce
      rw [mul_geo h1, pt_co h1 (h2 i), pt_co h1 (h2 j), pt_co h1 (h2 k)])

variable (n) in
/-- coded scalar functions -/
def SF (g : (α → F) → F) : Prop := SC n (fun u : α ⊕ Unit → F => u (Sum.inr ()) = g (fun a => u (Sum.inl a)))

lemma SF.proj [Finite α] (a : α) : SF n (fun t : α → F => t a) := sc_eq _ _
lemma SF.zero [Finite α] : SF n (fun _ : α → F => (0:F)) := sc_zero _
lemma SF.one [Finite α] : SF n (fun _ : α → F => (1:F)) := sc_one _

/-- composition with a coded relation -/
lemma SC.subst [Finite α] [Finite β] {R : (β → F) → Prop} (hR : SC n R) {g : β → (α → F) → F} (hg : ∀ b, SF n (g b)) :
    SC n (fun t => R (fun b => g b t)) := by
  have : SC n (fun t : α → F => ∃ s : β → F, (∀ b, s b = g b t) ∧ R s) := by
    refine SC.exs ((SC.all_fin (fun b => ?_)).and (hR.comp Sum.inr))
    exact (hg b).comp (Sum.elim Sum.inl (fun _ => Sum.inr b))
  convert this using 2 with t
  constructor
  · intro h; exact ⟨_, fun b => rfl, h⟩
  · rintro ⟨s, h1, h2⟩; rwa [← funext h1]

lemma SF.wk [Finite α] {g : (α → F) → F} (hg : SF n g) : SF n (fun u : α ⊕ Unit → F => g (fun a => u (Sum.inl a))) :=
  SC.comp hg (Sum.map Sum.inl id)

lemma SF.op2 [Finite α] {op : F → F → F} (h : SC n (fun t : Fin 3 → F => t 2 = op (t 0) (t 1))) {f g : (α → F) → F}
    (hf : SF n f) (hg : SF n g) : SF n (fun t => op (f t) (g t)) := by
  have := SC.subst (α := α ⊕ Unit) h (g := ![fun u => f (fun a => u (Sum.inl a)), fun u => g (fun a => u (Sum.inl a)), fun u => u (Sum.inr ())]) (by
    intro b; fin_cases b
    · exact hf.wk
    · exact hg.wk
    · exact SF.proj _)
  exact this
lemma SF.add [Finite α] {f g : (α → F) → F} (hf : SF n f) (hg : SF n g) : SF n (fun t => f t + g t) :=
  SF.op2 (sc_add _ _ _) hf hg
lemma SF.mul [Finite α] {f g : (α → F) → F} (hf : SF n f) (hg : SF n g) : SF n (fun t => f t * g t) :=
  SF.op2 (sc_mul _ _ _) hf hg
lemma SC.eq [Finite α] {f g : (α → F) → F} (hf : SF n f) (hg : SF n g) : SC n (fun t => f t = g t) :=
  SC.subst (sc_eq (0 : Fin 2) 1) (g := ![f, g]) (by intro b; fin_cases b; exacts [hf, hg])
lemma SF.neg [Finite α] {f : (α → F) → F} (hf : SF n f) : SF n (fun t => - f t) := by
  have : SC n (fun u : α ⊕ Unit → F => u (Sum.inr ()) + f (fun a => u (Sum.inl a)) = 0) :=
    SC.eq ((SF.proj _).add hf.wk) SF.zero
  unfold SF
  convert this using 2 with t
  exact eq_neg_iff_add_eq_zero
lemma SF.sub [Finite α] {f g : (α → F) → F} (hf : SF n f) (hg : SF n g) : SF n (fun t => f t - g t) := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg
lemma SF.sum [Finite α] {ι : Type} (s : Finset ι) {f : ι → (α → F) → F} (hf : ∀ i, SF n (f i)) : SF n (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SF.zero
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hf a).add ih
lemma SF.prod [Finite α] {ι : Type} (s : Finset ι) {f : ι → (α → F) → F} (hf : ∀ i, SF n (f i)) : SF n (fun t => ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SF.one
  | insert a s ha ih => simp only [Finset.prod_insert ha]; exact (hf a).mul ih
lemma SF.pow [Finite α] {f : (α → F) → F} (hf : SF n f) (k : ℕ) : SF n (fun t => f t ^ k) := by
  induction k with
  | zero => simpa using SF.one
  | succ k ih => simp only [pow_succ]; exact ih.mul hf
lemma SF.det [Finite α] {k : ℕ} {f : Fin k → Fin k → (α → F) → F} (hf : ∀ i j, SF n (f i j)) :
    SF n (fun t => (Matrix.of (fun i j => f i j t)).det) := by
  simp only [Matrix.det_apply', Matrix.of_apply]
  refine SF.sum _ (fun σ => SF.mul ?_ (SF.prod _ (fun i => hf _ _)))
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · simpa using SF.one
  · simpa using SF.one.neg

/-- coded point relations -/
def PC (R : (α → (Fin (n+2) → F)) → Prop) : Prop :=
  Df {w : Fin (n+3) ⊕ α → (Fin (n+2) → F) | IsFrame (fun i => w (Sum.inl i)) ∧ R (fun a => inv (fun i => w (Sum.inl i)) (w (Sum.inr a)))}

/-- linking the coordinate on the first axis to the one on the axis `i` -/
def Link (e : Fin (n+3) → Fin (n+2) → F) (i : Fin (n+2)) (y z : Fin (n+2) → F) : Prop :=
  (0 = i ∧ z = y) ∨ (0 ≠ i ∧ Sc (e 0) (e (0 : Fin (n+2)).succ) (e i.succ) y z)
lemma df_const (p : Prop) : Df {_v : α → (Fin (n+2) → F) | p} := by
  by_cases h : p
  · exact Df.of_eq (S := Set.univ) Set.definable_univ (fun v => by simp [h])
  · exact Df.of_eq (S := ∅) Set.definable_empty (fun v => by simp [h])
lemma df_Link (f : Fin (n+3) → α) (i : Fin (n+2)) (y z : α) :
    Df {v : α → (Fin (n+2) → F) | Link (fun i => v (f i)) i (v y) (v z)} :=
  ((df_const _).and (df_eq _ _)).or ((df_const _).and (df_Sc _ _ _ _ _))
lemma Link_iff {e : Fin (n+3) → Fin (n+2) → F} (h : IsFrame e) (i : Fin (n+2)) (t : F) (z : Fin (n+2) → F) :
    Link e i (pt e t) z ↔ z = e 0 + t • (e i.succ - e 0) := by
  unfold Link
  by_cases hi : 0 = i
  · subst hi; simp [pt]
  · simp only [hi, false_and, false_or, not_false_eq_true, Ne, true_and]
    rw [Sc_iff (NC_frame h hi)]
    constructor
    · rintro ⟨u, h1, h2⟩
      have := (pt_inj h).1 (h1 : pt e t = pt e u); subst this; exact h2
    · intro h; exact ⟨t, rfl, h⟩

lemma coord_iff {e : Fin (n+3) → Fin (n+2) → F} (h : IsFrame e) (t : Fin (n+2) → F) (p : Fin (n+2) → F) :
    (∃ z : Fin (n+2) → Fin (n+2) → F, (∀ i, Link e i (pt e (t i)) (z i)) ∧ p - e 0 = ∑ i, (z i - e 0)) ↔ inv e p = t := by
  simp only [Link_iff h]
  constructor
  · rintro ⟨z, h1, h2⟩
    apply act_injective h
    rw [act_inv h, ← sub_left_inj (a := e 0), h2, act_sum]
    refine Finset.sum_congr rfl (fun i _ => by rw [h1]; simp)
  · rintro rfl
    refine ⟨_, fun i => rfl, ?_⟩
    have := act_sum e (inv e p)
    rw [act_inv h] at this
    rw [this]; simp

lemma PC.of_SC [Finite α] {R : (α → (Fin (n+2) → F)) → Prop}
    (h : SC n (fun t : α × Fin (n+2) → F => R (fun a i => t (a, i)))) : PC R := by
  have : Df {w : Fin (n+3) ⊕ α → (Fin (n+2) → F) | ∃ y : α × Fin (n+2) → (Fin (n+2) → F),
     ((IsFrame (fun i => w (Sum.inl i)) ∧ ∀ a, OnL (fun i => w (Sum.inl i)) (y a)) ∧
      R (fun a i => co (fun i => w (Sum.inl i)) (y (a, i)))) ∧
     ∀ a, ∃ z : Fin (n+2) → Fin (n+2) → F, (∀ i, Link (fun i => w (Sum.inl i)) i (y (a,i)) (z i)) ∧
        w (Sum.inr a) - w (Sum.inl 0) = ∑ i, (z i - w (Sum.inl 0))} := by
    refine Df.exs (Df.and ?_ (Df.all_fin (fun a => Df.exs ((Df.all_fin (fun i => ?_)).and (df_sum _ _ _ _)))))
    · exact Df.comp h (Sum.map Sum.inl id)
    · exact df_Link (fun i => Sum.inl (Sum.inl (Sum.inl i))) i _ _
  refine this.of_eq (fun w => ?_)
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a => pt (fun i => w (Sum.inl i)) (inv (fun i => w (Sum.inl i)) (w (Sum.inr a.1)) a.2), ⟨⟨h1, fun a => onL_pt _ _⟩, ?_⟩, fun a => ?_⟩
    · simp only [co_pt h1]; exact h2
    · exact (coord_iff h1 _ _).2 rfl
  · rintro ⟨y, ⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨h1, ?_⟩
    convert h3 using 2 with a
    refine (coord_iff h1 _ _).1 ?_
    obtain ⟨z, h5, h6⟩ := h4 a
    refine ⟨z, fun i => ?_, h6⟩
    rw [pt_co h1 (h2 _)]; exact h5 i

lemma PC.not {R : (α → (Fin (n+2) → F)) → Prop} (h : PC R) : PC (fun x => ¬ R x) :=
  ((df_frame Sum.inl).and (Df.not h)).of_eq (fun w => by simp only [Set.mem_ofPred_eq]; tauto)
lemma PC.imp {R S : (α → (Fin (n+2) → F)) → Prop} (h : PC R) (h' : PC S) : PC (fun x => R x → S x) :=
  ((df_frame Sum.inl).and (Df.imp h h')).of_eq (fun w => by simp only [Set.mem_ofPred_eq]; tauto)
lemma PC.comp {R : (β → (Fin (n+2) → F)) → Prop} (h : PC R) (f : β → α) : PC (fun x : α → _ => R (fun b => x (f b))) :=
  (Df.comp h (Sum.map id f)).of_eq (fun w => by simp only [Set.mem_ofPred_eq, Sum.map_inl, Sum.map_inr, id])

/-- relations definable in a structure with coded basic relations are coded -/
lemma PC.of_formula {L : FirstOrder.Language.{0,0}} [L.Structure (Fin (n+2) → F)] (hf : ∀ k, IsEmpty (L.Functions k))
    (hr : ∀ k (r : L.Relations k), PC (fun x : Fin k → (Fin (n+2) → F) => Language.Structure.RelMap r x)) :
    ∀ {k : ℕ} (φ : L.BoundedFormula α k), PC (fun x : α ⊕ Fin k → (Fin (n+2) → F) =>
      φ.Realize (fun a => x (Sum.inl a)) (fun i => x (Sum.inr i))) := by
  have tm : ∀ {γ : Type} (t : L.Term γ), ∃ g, t = Language.Term.var g := by
    intro γ t
    cases t with
    | var g => exact ⟨g, rfl⟩
    | func f _ => exact ((hf _).false f).elim
  have ev : ∀ {k : ℕ} (x : α ⊕ Fin k → (Fin (n+2) → F)), Sum.elim (fun a => x (Sum.inl a)) (fun i => x (Sum.inr i)) = x := by
    intro k x; ext g : 1; cases g <;> rfl
  intro k φ
  induction φ with
  | falsum => exact (df_const False).of_eq (fun w => by simp [Language.BoundedFormula.Realize])
  | equal t₁ t₂ =>
    obtain ⟨a, rfl⟩ := tm t₁
    obtain ⟨b, rfl⟩ := tm t₂
    refine ((df_frame Sum.inl).and (df_eq (Sum.inr a) (Sum.inr b))).of_eq (fun w => ?_)
    simp only [Set.mem_ofPred_eq, Language.BoundedFormula.Realize, Language.Term.realize_var]
    rw [ev (fun x => inv (fun i => w (Sum.inl i)) (w (Sum.inr x)))]
    refine and_congr_right (fun h => (inv_injective h).eq_iff)
  | rel r ts =>
    choose g hg using fun i => tm (ts i)
    have := (hr _ r).comp g
    simp only [Language.BoundedFormula.Realize, hg, Language.Term.realize_var, ev]
    exact this
  | imp _ _ h1 h2 => exact h1.imp h2
  | @all k φ ih =>
    have : Df {w : Fin (n+3) ⊕ (α ⊕ Fin k) → (Fin (n+2) → F) | ∀ p, IsFrame (fun i => w (Sum.inl i)) ∧
       φ.Realize (fun a => inv (fun i => w (Sum.inl i)) (w (Sum.inr (Sum.inl a))))
        (Fin.snoc (fun j => inv (fun i => w (Sum.inl i)) (w (Sum.inr (Sum.inr j)))) (inv (fun i => w (Sum.inl i)) p))} := by
      refine Df.all ?_
      refine (Df.comp ih (Sum.elim (fun i => Sum.inl (Sum.inl i)) (Sum.elim (fun a => Sum.inl (Sum.inr (Sum.inl a)))
        (Fin.snoc (α := fun _ => (Fin (n+3) ⊕ (α ⊕ Fin k)) ⊕ Unit) (fun j => Sum.inl (Sum.inr (Sum.inr j))) (Sum.inr ()))))).of_eq (fun w => ?_)
      simp only [Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
      refine and_congr_right (fun _ => iff_of_eq (congrArg _ ?_))
      ext j : 1
      refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
    refine this.of_eq (fun w => ?_)
    simp only [Set.mem_ofPred_eq, Language.BoundedFormula.Realize]
    constructor
    · rintro ⟨h1, h2⟩ p; exact ⟨h1, h2 _⟩
    · intro h
      refine ⟨(h 0).1, fun q => ?_⟩
      have := (h (act (fun i => w (Sum.inl i)) q)).2
      rwa [inv_act (h 0).1] at this

lemma PC.of_definable {L : FirstOrder.Language.{0,0}} [L.Structure (Fin (n+2) → F)] (hf : ∀ k, IsEmpty (L.Functions k))
    (hr : ∀ k (r : L.Relations k), PC (fun x : Fin k → (Fin (n+2) → F) => Language.Structure.RelMap r x))
    {R : (α → (Fin (n+2) → F)) → Prop} (h : (∅ : Set (Fin (n+2) → F)).Definable L {x | R x}) : PC R := by
  obtain ⟨φ, hφ⟩ := Set.empty_definable_iff.1 h
  have e : ∀ x, R x ↔ φ.Realize x := fun x => by
    have := Set.ext_iff.1 hφ x; simpa using this
  have := PC.of_formula (α := α) hf hr φ
  refine (Df.comp this (Sum.elim Sum.inl (Sum.elim Sum.inr (fun i : Fin 0 => i.elim0)))).of_eq (fun w => ?_)
  simp only [Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, e, Language.Formula.Realize]
  refine and_congr_right (fun _ => iff_of_eq (congrArg _ (Subsingleton.elim _ _)))

/-- the standard frame -/
def std : Fin (n+3) → Fin (n+2) → F := Fin.cons 0 (fun i => Pi.single i 1)
lemma Mat_std : Mat (std : Fin (n+3) → Fin (n+2) → F) = 1 := by
  ext i j; simp [Mat, std, Matrix.one_apply, Pi.single_apply, eq_comm]
lemma std_frame : IsFrame (std : Fin (n+3) → Fin (n+2) → F) := by simp [IsFrame, Mat_std]
lemma inv_std (x : Fin (n+2) → F) : inv std x = x := by
  rw [inv, Mat_std]; simp [std]

lemma definable_of_PC {L : FirstOrder.Language.{0,0}} [L.Structure (Fin (n+2) → F)]
    (hL : ∀ {γ : Type} {S : Set (γ → (Fin (n+2) → F))}, Df S → (∅ : Set (Fin (n+2) → F)).Definable L S)
    {m : ℕ} {Q : (Fin m → (Fin (n+2) → F)) → Prop} (hQ : (∅ : Set (Fin (n+2) → F)).Definable L {x | Q x}) (hQ' : PC Q)
    {R : (α → (Fin (n+2) → F)) → Prop} (hR : PC R)
    (H : ∀ e, IsFrame e → (∀ x, Q x ↔ Q (fun a => inv e (x a))) → ∀ x, R (fun a => inv e (x a)) → R x) :
    (∅ : Set (Fin (n+2) → F)).Definable L {x | R x} := by
  have h1 : (∅ : Set (Fin (n+2) → F)).Definable L {w : α ⊕ Fin (n+3) → (Fin (n+2) → F) |
      ∀ x : Fin m → (Fin (n+2) → F), Q x ↔ (IsFrame (fun i => w (Sum.inr i)) ∧ Q (fun a => inv (fun i => w (Sum.inr i)) (x a)))} := by
    have a1 := Set.Definable.preimage_comp (Sum.inr : Fin m → (α ⊕ Fin (n+3)) ⊕ Fin m) hQ
    have a2 := Set.Definable.preimage_comp (Sum.map Sum.inr id : Fin (n+3) ⊕ Fin m → (α ⊕ Fin (n+3)) ⊕ Fin m) (hL hQ')
    have a3 := (a1.inter a2).union (a1.compl.inter a2.compl)
    have := Set.Definable.forall_of_finite a3
    convert this using 1
    ext w
    simp only [Set.mem_ofPred_eq]
    refine forall_congr' (fun x => ?_)
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply,
      Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, id]
    exact iff_iff_and_or_not_and_not
  have h2 := Set.Definable.preimage_comp (Sum.elim Sum.inr Sum.inl : Fin (n+3) ⊕ α → α ⊕ Fin (n+3)) (hL hR)
  have := Set.Definable.exists_of_finite (h1.inter h2)
  convert this using 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h
    exact ⟨std, fun x => by simp [inv_std, std_frame], std_frame, by simpa [inv_std] using h⟩
  · rintro ⟨e, h1, h2, h3⟩
    exact H e h2 (fun x => by rw [h1 x]; simp [h2]) v h3

lemma definable_invariant {L : FirstOrder.Language.{0,0}} [L.Structure (Fin (n+2) → F)] (hf : ∀ k, IsEmpty (L.Functions k))
    (g : (Fin (n+2) → F) ≃ (Fin (n+2) → F))
    (hg : ∀ k (r : L.Relations k) (x : Fin k → (Fin (n+2) → F)), Language.Structure.RelMap r (g ∘ x) ↔ Language.Structure.RelMap r x)
    {R : (α → (Fin (n+2) → F)) → Prop} (h : (∅ : Set (Fin (n+2) → F)).Definable L {x | R x}) (x : α → (Fin (n+2) → F)) :
    R (fun a => g (x a)) ↔ R x := by
  obtain ⟨φ, hφ⟩ := Set.empty_definable_iff.1 h
  have e : ∀ x, R x ↔ φ.Realize x := fun x => by
    have := Set.ext_iff.1 hφ x; simpa using this
  let G : (Fin (n+2) → F) ≃[L] (Fin (n+2) → F) :=
    { toEquiv := g, map_fun' := fun f => ((hf _).false f).elim, map_rel' := fun r x => hg _ r x }
  rw [e, e]
  exact Language.StrongHomClass.realize_formula G φ
end frames

section main
variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n : ℕ}

lemma act_affine (e : Fin (n+3) → Fin (n+2) → F) (p r : Fin (n+2) → F) (t : F) :
    act e (p + t • (r - p)) = act e p + t • (act e r - act e p) := by
  simp only [act, Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.sub_vecMul]; module

lemma bw_act {e : Fin (n+3) → Fin (n+2) → F} (h : IsFrame e) (p q r : Fin (n+2) → F) :
    Bw (act e p) (act e q) (act e r) ↔ Bw p q r := by
  constructor
  · rintro ⟨t, h0, h1, h2⟩
    exact ⟨t, h0, h1, act_injective h (by rw [h2, act_affine])⟩
  · rintro ⟨t, h0, h1, rfl⟩
    exact ⟨t, h0, h1, act_affine _ _ _ _⟩

lemma pc_bw {α : Type} (i j k : α) : PC (fun x : α → (Fin (n+2) → F) => Bw (x i) (x j) (x k)) :=
  ((df_frame Sum.inl).and (df_bw (Sum.inr i) (Sum.inr j) (Sum.inr k))).of_eq (fun w => by
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right (fun h => ?_)
    rw [← bw_act h, act_inv h, act_inv h, act_inv h])

lemma pc_cong : PC (fun x : Fin 4 → (Fin (n+2) → F) => Cong (x 0) (x 1) (x 2) (x 3)) :=
  PC.of_SC (SC.eq (SF.sum _ (fun i => ((SF.proj _).sub (SF.proj _)).pow 2)) (SF.sum _ (fun i => ((SF.proj _).sub (SF.proj _)).pow 2)))

lemma pc_light : PC (fun x : Fin 2 → (Fin (n+2) → F) => Lightlike (x 0) (x 1)) :=
  PC.of_SC (SC.eq (((SF.proj _).sub (SF.proj _)).pow 2) (SF.sum _ (fun i => ((SF.proj _).sub (SF.proj _)).pow 2)))

/-- inclusion of languages -/
def toEucl : LOAff →ᴸ LEucl := ⟨fun {_} f => (nomatch f), fun {_} r => match r with | .bw => EuclRel.bw⟩
def toRel : LOAff →ᴸ LRel := ⟨fun {_} f => (nomatch f), fun {_} r => match r with | .bw => RelRel.bw⟩
instance : toEucl.IsExpansionOn (Fin (n+2) → F) := ⟨fun f => (nomatch f), fun r x => by cases r; rfl⟩
instance : toRel.IsExpansionOn (Fin (n+2) → F) := ⟨fun f => (nomatch f), fun r x => by cases r; rfl⟩

lemma noF1 : ∀ k, IsEmpty (LOAff.Functions k) := fun _ => inferInstanceAs (IsEmpty Empty)
lemma noF2 : ∀ k, IsEmpty (LEucl.Functions k) := fun _ => inferInstanceAs (IsEmpty Empty)
lemma noF3 : ∀ k, IsEmpty (LRel.Functions k) := fun _ => inferInstanceAs (IsEmpty Empty)

lemma eucl_PC : ∀ k (r : LEucl.Relations k), PC (fun x : Fin k → (Fin (n+2) → F) => Language.Structure.RelMap r x) := by
  intro k r
  cases r
  · exact pc_cong
  · exact pc_bw 0 1 2

lemma def_cong : (∅ : Set (Fin (n+2) → F)).Definable LEucl {x : Fin 4 → (Fin (n+2) → F) | Cong (x 0) (x 1) (x 2) (x 3)} := by
  refine Set.empty_definable_iff.2 ⟨Language.Relations.formula (L := LEucl) EuclRel.cong (fun i => Language.var i), ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Set.ofPred, Language.Formula.realize_rel]
  rfl
lemma def_light : (∅ : Set (Fin (n+2) → F)).Definable LRel {x : Fin 2 → (Fin (n+2) → F) | Lightlike (x 0) (x 1)} := by
  refine Set.empty_definable_iff.2 ⟨Language.Relations.formula (L := LRel) RelRel.light (fun i => Language.var i), ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Set.ofPred, Language.Formula.realize_rel]
  rfl

/-! forms -/
def BE (u v : Fin (n+2) → F) : F := ∑ i, u i * v i
def BM (u v : Fin (n+2) → F) : F := u 0 * v 0 - ∑ i : Fin (n+1), u i.succ * v i.succ

lemma cong_BE (p q r s : Fin (n+2) → F) : Cong p q r s ↔ BE (p - q) (p - q) = BE (r - s) (r - s) := by
  simp [Cong, BE, sq]
lemma light_BM (p q : Fin (n+2) → F) : Lightlike p q ↔ BM (p - q) (p - q) = 0 := by
  simp [Lightlike, BM, sq, sub_eq_zero]

lemma BE_add_left (u v w : Fin (n+2) → F) : BE (u + v) w = BE u w + BE v w := by
  simp [BE, add_mul, Finset.sum_add_distrib]
lemma BE_smul_left (c : F) (u w : Fin (n+2) → F) : BE (c • u) w = c * BE u w := by
  simp [BE, Finset.mul_sum, mul_assoc]
lemma BE_comm (u v : Fin (n+2) → F) : BE u v = BE v u := by simp [BE, mul_comm]
lemma BM_add_left (u v w : Fin (n+2) → F) : BM (u + v) w = BM u w + BM v w := by
  simp [BM, add_mul, Finset.sum_add_distrib]; ring
lemma BM_smul_left (c : F) (u w : Fin (n+2) → F) : BM (c • u) w = c * BM u w := by
  simp [BM, Finset.mul_sum, mul_assoc, mul_sub]
lemma BM_comm (u v : Fin (n+2) → F) : BM u v = BM v u := by simp [BM, mul_comm]
lemma BE_add_right (u v w : Fin (n+2) → F) : BE w (u + v) = BE w u + BE w v := by
  rw [BE_comm, BE_add_left, BE_comm u, BE_comm v]
lemma BE_smul_right (c : F) (u w : Fin (n+2) → F) : BE w (c • u) = c * BE w u := by
  rw [BE_comm, BE_smul_left, BE_comm u]
lemma BM_add_right (u v w : Fin (n+2) → F) : BM w (u + v) = BM w u + BM w v := by
  rw [BM_comm, BM_add_left, BM_comm u, BM_comm v]
lemma BM_smul_right (c : F) (u w : Fin (n+2) → F) : BM w (c • u) = c * BM w u := by
  rw [BM_comm, BM_smul_left, BM_comm u]

lemma BE_mat (u v : Fin (n+2) → F) : BE u v = u ⬝ᵥ v := rfl
lemma BM_mat (u v : Fin (n+2) → F) : BM u v = u ⬝ᵥ (minkJ F n *ᵥ v) := by
  simp only [BM, dotProduct, minkJ, Matrix.mulVec_diagonal]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp [sub_eq_add_neg, Finset.sum_neg_distrib]

lemma act_sub (e : Fin (n+3) → Fin (n+2) → F) (a b : Fin (n+2) → F) : act e a - act e b = (a - b) ᵥ* Mat e := by
  simp only [act, Matrix.sub_vecMul]; abel

lemma single_vecMul' (M : Matrix (Fin (n+2)) (Fin (n+2)) F) (i : Fin (n+2)) (c : F) :
    (Pi.single i c : Fin (n+2) → F) ᵥ* M = c • M i := by
  ext j; simp [Matrix.single_vecMul]

lemma eucl_sim {e : Fin (n+3) → Fin (n+2) → F} (h : IsFrame e)
    (H : ∀ x : Fin 4 → (Fin (n+2) → F), Cong (x 0) (x 1) (x 2) (x 3) ↔
      Cong (inv e (x 0)) (inv e (x 1)) (inv e (x 2)) (inv e (x 3))) :
    ∃ m, SimFactor (1 : Matrix (Fin (n+2)) (Fin (n+2)) F) m ∧ (Mat e).det^2 = m^(n+2) := by
  have H' : ∀ a b : Fin (n+2) → F, BE a a = BE b b → BE (a ᵥ* Mat e) (a ᵥ* Mat e) = BE (b ᵥ* Mat e) (b ᵥ* Mat e) := by
    intro a b hab
    have := (H ![act e a, act e 0, act e b, act e 0]).2 (by
      simp only [Matrix.cons_val, inv_act h, cong_BE, sub_zero]; exact hab)
    simpa only [Matrix.cons_val, cong_BE, act_sub, sub_zero] using this
  have s1 : ∀ i j : Fin (n+2), BE (Pi.single i (1:F)) (Pi.single j 1) = if i = j then 1 else 0 := by
    intro i j
    by_cases h : i = j
    · subst h; simp [BE, Pi.single_apply]
    · simp [BE, Pi.single_apply, h, Ne.symm h]
  have diag : ∀ i, BE (Mat e i) (Mat e i) = BE (Mat e 0) (Mat e 0) := by
    intro i
    have := H' (Pi.single i 1) (Pi.single 0 1) (by simp [s1])
    simp only [single_vecMul', one_smul] at this
    exact this
  have off : ∀ i j, i ≠ j → BE (Mat e i) (Mat e j) = 0 := by
    intro i j hij
    have := H' (Pi.single i 1 + Pi.single j 1) (Pi.single i 1 + Pi.single j (-1)) (by
      have : (Pi.single j (-1) : Fin (n+2) → F) = (-1:F) • Pi.single j 1 := by
        ext k; simp [Pi.single_apply]
      rw [this]
      simp only [BE_add_left, BE_add_right, BE_smul_left, BE_smul_right, s1, hij, hij.symm]; simp)
    simp only [Matrix.add_vecMul, single_vecMul', BE_add_left, BE_add_right, BE_smul_left, BE_smul_right] at this
    rw [BE_comm (Mat e j) (Mat e i)] at this
    linarith
  have key : Mat e * (Mat e)ᵀ = BE (Mat e 0) (Mat e 0) • (1 : Matrix (Fin (n+2)) (Fin (n+2)) F) := by
    ext i j
    have : (Mat e * (Mat e)ᵀ) i j = BE (Mat e i) (Mat e j) := by simp [Matrix.mul_apply, BE]
    rw [this]
    by_cases hij : i = j
    · subst hij; simp [diag]
    · simp [hij, off i j hij]
  have hd := congrArg Matrix.det key
  rw [det_mul, det_transpose, det_smul, det_one, mul_one, Fintype.card_fin] at hd
  refine ⟨_, ⟨?_, (Mat e)ᵀ, ?_⟩, by rw [sq]; exact hd⟩
  · intro h0
    rw [h0, zero_pow (by omega)] at hd
    exact h (mul_self_eq_zero.1 hd)
  · rw [transpose_transpose, Matrix.mul_one]; exact key

lemma detJ : (minkJ F n).det ≠ 0 := by
  rw [minkJ, det_diagonal]; exact Finset.prod_ne_zero_iff.2 (fun i _ => by split_ifs <;> simp)

lemma rel_sim {e : Fin (n+3) → Fin (n+2) → F} (h : IsFrame e)
    (H : ∀ x : Fin 2 → (Fin (n+2) → F), Lightlike (x 0) (x 1) ↔ Lightlike (inv e (x 0)) (inv e (x 1))) :
    ∃ m, SimFactor (minkJ F n) m ∧ (Mat e).det^2 = m^(n+2) := by
  have H' : ∀ a : Fin (n+2) → F, BM a a = 0 → BM (a ᵥ* Mat e) (a ᵥ* Mat e) = 0 := by
    intro a hab
    have := (H ![act e a, act e 0]).2 (by
      simp only [Matrix.cons_val, inv_act h, light_BM, sub_zero]; exact hab)
    simpa only [Matrix.cons_val, light_BM, act_sub, sub_zero] using this
  have s1 : ∀ i j : Fin (n+2), BM (Pi.single i (1:F)) (Pi.single j 1) = if i = j then (if i = 0 then 1 else -1) else 0 := by
    intro i j
    rw [BM_mat]
    simp only [minkJ, dotProduct, Matrix.mulVec_diagonal]
    by_cases h : i = j
    · subst h; simp [Pi.single_apply]
    · simp [Pi.single_apply, h, Ne.symm h]
  have g : ∀ (i j : Fin (n+2)) (a b : F), 0 ≠ i → 0 ≠ j → i ≠ j → a^2 + b^2 = 1 →
      BM (Mat e 0) (Mat e 0) + a^2 * BM (Mat e i) (Mat e i) + b^2 * BM (Mat e j) (Mat e j) +
       2 * a * BM (Mat e 0) (Mat e i) + 2 * b * BM (Mat e 0) (Mat e j) + 2 * a * b * BM (Mat e i) (Mat e j) = 0 := by
    intro i j a b hi hj hij hab
    have := H' ((1:F) • Pi.single 0 1 + a • Pi.single i 1 + b • Pi.single j 1) (by
      simp only [BM_add_left, BM_add_right, BM_smul_left, BM_smul_right, s1, hi, hj, hij, hi.symm, hj.symm, hij.symm]
      simp; linear_combination -hab)
    simp only [Matrix.add_vecMul, Matrix.smul_vecMul, single_vecMul', one_smul, BM_add_left, BM_add_right, BM_smul_left, BM_smul_right] at this
    rw [BM_comm (Mat e j) (Mat e i), BM_comm (Mat e i) (Mat e 0), BM_comm (Mat e j) (Mat e 0)] at this
    linear_combination this
  have g1 : ∀ (i : Fin (n+2)) (a : F), 0 ≠ i → a^2 = 1 →
      BM (Mat e 0) (Mat e 0) + a^2 * BM (Mat e i) (Mat e i) + 2 * a * BM (Mat e 0) (Mat e i) = 0 := by
    intro i a hi hab
    have := H' ((1:F) • Pi.single 0 1 + a • Pi.single i 1) (by
      simp only [BM_add_left, BM_add_right, BM_smul_left, BM_smul_right, s1, hi, hi.symm]
      simp; linear_combination -hab)
    simp only [Matrix.add_vecMul, Matrix.smul_vecMul, single_vecMul', one_smul, BM_add_left, BM_add_right, BM_smul_left, BM_smul_right] at this
    rw [BM_comm (Mat e i) (Mat e 0)] at this
    linear_combination this
  have o0 : ∀ i, 0 ≠ i → BM (Mat e 0) (Mat e i) = 0 := fun i hi => by
    have a := g1 i 1 hi (by norm_num); have b := g1 i (-1) hi (by norm_num); linarith
  have dg : ∀ i, 0 ≠ i → BM (Mat e i) (Mat e i) = - BM (Mat e 0) (Mat e 0) := fun i hi => by
    have a := g1 i 1 hi (by norm_num); have b := g1 i (-1) hi (by norm_num); linarith
  have off : ∀ i j, i ≠ j → BM (Mat e i) (Mat e j) = 0 := by
    intro i j hij
    by_cases hi : 0 = i
    · subst hi; exact o0 j hij
    by_cases hj : 0 = j
    · subst hj; rw [BM_comm]; exact o0 i hi
    have := g i j (3/5) (4/5) hi hj hij (by norm_num)
    rw [o0 i hi, o0 j hj, dg i hi, dg j hj] at this
    linarith
  have key : Mat e * minkJ F n * (Mat e)ᵀ = BM (Mat e 0) (Mat e 0) • minkJ F n := by
    ext i j
    have : (Mat e * minkJ F n * (Mat e)ᵀ) i j = BM (Mat e i) (Mat e j) := by
      rw [BM_mat, Matrix.mul_apply]
      simp only [minkJ, Matrix.mul_diagonal, Matrix.mulVec_diagonal, dotProduct, transpose_apply]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [this]
    by_cases hij : i = j
    · subst hij
      by_cases hi : 0 = i
      · subst hi; simp [minkJ]
      · simp [minkJ, dg i hi, Ne.symm hi]
    · simp [hij, off i j hij, minkJ]
  have hd := congrArg Matrix.det key
  rw [det_mul, det_mul, det_transpose, det_smul, Fintype.card_fin] at hd
  have hd' : (Mat e).det^2 = BM (Mat e 0) (Mat e 0)^(n+2) := by
    apply mul_right_cancel₀ (detJ (F := F) (n := n)); rw [← hd]; ring
  refine ⟨_, ⟨?_, (Mat e)ᵀ, ?_⟩, hd'⟩
  · intro h0
    rw [h0, zero_pow (by omega)] at hd'
    exact h (pow_eq_zero_iff (two_ne_zero) |>.1 hd')
  · rw [transpose_transpose]; exact key

lemma rel_PC : ∀ k (r : LRel.Relations k), PC (fun x : Fin k → (Fin (n+2) → F) => Language.Structure.RelMap r x) := by
  intro k r
  cases r
  · exact pc_light
  · exact pc_bw 0 1 2

/-- invertible affine map -/
noncomputable def aff (A : Matrix (Fin (n+2)) (Fin (n+2)) F) (hA : A.det ≠ 0) (v : Fin (n+2) → F) :
    (Fin (n+2) → F) ≃ (Fin (n+2) → F) where
  toFun x := v + A *ᵥ x
  invFun y := A⁻¹ *ᵥ (y - v)
  left_inv x := by
    simp only [add_sub_cancel_left, Matrix.mulVec_mulVec]
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA), Matrix.one_mulVec]
  right_inv y := by
    simp only [Matrix.mulVec_mulVec]
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA), Matrix.one_mulVec]; abel

lemma aff_apply (A : Matrix (Fin (n+2)) (Fin (n+2)) F) (hA : A.det ≠ 0) (v x : Fin (n+2) → F) :
    aff A hA v x = v + A *ᵥ x := rfl
lemma aff_sub (A : Matrix (Fin (n+2)) (Fin (n+2)) F) (hA : A.det ≠ 0) (v x y : Fin (n+2) → F) :
    aff A hA v x - aff A hA v y = A *ᵥ (x - y) := by
  simp only [aff_apply, Matrix.mulVec_sub]; abel
lemma aff_bw (A : Matrix (Fin (n+2)) (Fin (n+2)) F) (hA : A.det ≠ 0) (v p q r : Fin (n+2) → F) :
    Bw (aff A hA v p) (aff A hA v q) (aff A hA v r) ↔ Bw p q r := by
  have e : ∀ t : F, aff A hA v (p + t • (r - p)) = aff A hA v p + t • (aff A hA v r - aff A hA v p) := by
    intro t; rw [aff_sub]; simp only [aff_apply, Matrix.mulVec_add, Matrix.mulVec_smul]; abel
  constructor
  · rintro ⟨t, h0, h1, h2⟩
    exact ⟨t, h0, h1, (aff A hA v).injective (by rw [h2, e])⟩
  · rintro ⟨t, h0, h1, rfl⟩
    exact ⟨t, h0, h1, e t⟩

lemma form_mul (J A : Matrix (Fin (n+2)) (Fin (n+2)) F) (m : F) (h : Aᵀ * J * A = m • J) (x : Fin (n+2) → F) :
    (A *ᵥ x) ⬝ᵥ (J *ᵥ (A *ᵥ x)) = m * (x ⬝ᵥ (J *ᵥ x)) := by
  have : (A *ᵥ x) ⬝ᵥ (J *ᵥ (A *ᵥ x)) = x ⬝ᵥ ((Aᵀ * J * A) *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x Aᵀ, Matrix.vecMul_transpose]
  rw [this, h, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

lemma aff_cong (A : Matrix (Fin (n+2)) (Fin (n+2)) F) (hA : A.det ≠ 0) (m : F) (hm : m ≠ 0) (h : Aᵀ * A = m • 1)
    (v p q r s : Fin (n+2) → F) :
    Cong (aff A hA v p) (aff A hA v q) (aff A hA v r) (aff A hA v s) ↔ Cong p q r s := by
  have f : ∀ x, BE (A *ᵥ x) (A *ᵥ x) = m * BE x x := fun x => by
    have := form_mul 1 A m (by rw [Matrix.mul_one]; exact h) x
    simpa [BE_mat] using this
  rw [cong_BE, cong_BE, aff_sub, aff_sub, f, f]
  exact mul_right_inj' hm
lemma aff_light (A : Matrix (Fin (n+2)) (Fin (n+2)) F) (hA : A.det ≠ 0) (m : F) (hm : m ≠ 0) (h : Aᵀ * minkJ F n * A = m • minkJ F n)
    (v p q : Fin (n+2) → F) : Lightlike (aff A hA v p) (aff A hA v q) ↔ Lightlike p q := by
  rw [light_BM, light_BM, aff_sub, BM_mat, form_mul _ A m h, ← BM_mat]
  simp [hm]

lemma sim_det {J A : Matrix (Fin (n+2)) (Fin (n+2)) F} {m : F} (hJ : J.det ≠ 0) (h : Aᵀ * J * A = m • J) : A.det^2 = m^(n+2) := by
  have := congrArg det h
  rw [det_smul, det_mul, det_mul, det_transpose, Fintype.card_fin] at this
  apply mul_right_cancel₀ hJ; rw [← this]; ring
lemma det_ne {A : Matrix (Fin (n+2)) (Fin (n+2)) F} {m : F} (hm : m ≠ 0) (h : A.det^2 = m^(n+2)) : A.det ≠ 0 := by
  intro h0; rw [h0] at h
  exact pow_ne_zero (n+2) hm (by rw [← h]; simp)

/-- equality direction -/
theorem sup_dir (hc : ∀ c : F, 0 < c → ∃ m₁ m₂, SimFactor (1 : Matrix (Fin (n+2)) (Fin (n+2)) F) m₁ ∧ SimFactor (minkJ F n) m₂ ∧
     c^2 = (m₁*m₂)^(n+2)) {k : ℕ} (R : Set (Fin k → (Fin (n+2) → F)))
    (h1 : (∅ : Set (Fin (n+2) → F)).Definable LEucl R) (h2 : (∅ : Set (Fin (n+2) → F)).Definable LRel R) :
    (∅ : Set (Fin (n+2) → F)).Definable LOAff R := by
  have pc : PC (fun x => x ∈ R) := PC.of_definable noF2 eucl_PC (R := fun x => x ∈ R) h1
  have iE : ∀ (A : Matrix (Fin (n+2)) (Fin (n+2)) F) (m : F), m ≠ 0 → Aᵀ * A = m • 1 → ∃ hA : A.det ≠ 0,
      ∀ v x, (fun a => aff A hA v (x a)) ∈ R ↔ x ∈ R := by
    intro A m hm h
    have hA := det_ne hm (sim_det (J := 1) (A := A) (m := m) (by simp) (by rw [Matrix.mul_one]; exact h))
    refine ⟨hA, fun v x => definable_invariant noF2 (aff A hA v) ?_ (R := fun x => x ∈ R) h1 x⟩
    intro k r x
    cases r
    · exact aff_cong A hA m hm h v _ _ _ _
    · exact aff_bw A hA v _ _ _
  have iM : ∀ (A : Matrix (Fin (n+2)) (Fin (n+2)) F) (m : F), m ≠ 0 → Aᵀ * minkJ F n * A = m • minkJ F n → ∃ hA : A.det ≠ 0,
      ∀ v x, (fun a => aff A hA v (x a)) ∈ R ↔ x ∈ R := by
    intro A m hm h
    have hA := det_ne hm (sim_det detJ h)
    refine ⟨hA, fun v x => definable_invariant noF3 (aff A hA v) ?_ (R := fun x => x ∈ R) h2 x⟩
    intro k r x
    cases r
    · exact aff_light A hA m hm h v _ _
    · exact aff_bw A hA v _ _ _
  have all := P_all (fun A : Matrix (Fin (n+2)) (Fin (n+2)) F => ∀ x, (fun a => A *ᵥ x a) ∈ R ↔ x ∈ R)
    (fun A B hA hB x => by
      have := hA (fun a => B *ᵥ x a)
      simp only [Matrix.mulVec_mulVec] at this
      exact this.trans (hB x))
    (fun A B hAB hA x => by
      have := hA (fun a => B *ᵥ x a)
      simp only [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec] at this
      exact this.symm)
    (fun A m hm h x => by obtain ⟨hA, h⟩ := iE A m hm h; simpa [aff_apply] using h 0 x)
    (fun A m hm h x => by obtain ⟨hA, h⟩ := iM A m hm h; simpa [aff_apply] using h 0 x)
    hc
  have tr : ∀ v x, (fun a => v + x a) ∈ R ↔ x ∈ R := by
    intro v x
    obtain ⟨hA, h⟩ := iE 1 1 one_ne_zero (by simp)
    simpa [aff_apply] using h v x
  refine definable_of_PC (L := LOAff) (fun h => h) (m := 0) (Q := fun _ => True) (by simp)
    ((df_frame Sum.inl).of_eq (fun w => by simp)) (R := fun x => x ∈ R) pc ?_
  intro e he _ x hx
  have a := (all (Mat e)ᵀ (by rw [det_transpose]; exact he) _).2 hx
  have b := (tr (e 0) _).2 a
  convert b using 2 with a
  rw [Matrix.mulVec_transpose]; exact (act_inv he (x a)).symm

/-- the witness: volume lies in the group of determinants -/
def Wit (x : Fin (n+3) → (Fin (n+2) → F)) : Prop :=
  ∃ m₁ m₂, SimFactor (1 : Matrix (Fin (n+2)) (Fin (n+2)) F) m₁ ∧ SimFactor (minkJ F n) m₂ ∧ (Mat x).det^2 = (m₁*m₂)^(n+2)

lemma sc_sim {J : Matrix (Fin (n+2)) (Fin (n+2)) F} (hJ : ∀ i j (α : Type) [Finite α], SF n (fun _ : α → F => J i j)) :
    SC n (fun t : Unit → F => SimFactor J (t ())) := by
  have : SC n (fun t : Unit → F => ¬ (t () = 0) ∧ ∃ A : Fin (n+2) × Fin (n+2) → F,
      ∀ i j, ∑ l, (∑ k, A (k, i) * J k l) * A (l, j) = t () * J i j) := by
    refine (SC.not (sc_zero ())).and (SC.exs (SC.all_fin (fun i => SC.all_fin (fun j => SC.eq ?_ ?_))))
    · exact SF.sum _ (fun l => (SF.sum _ (fun k => (SF.proj _).mul (hJ _ _ _))).mul (SF.proj _))
    · exact (SF.proj _).mul (hJ _ _ _)
  convert this using 2 with t
  unfold SimFactor
  refine and_congr_right (fun _ => ?_)
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨fun x => A x.1 x.2, fun i j => ?_⟩
    have := congrFun (congrFun hA i) j
    simpa [Matrix.mul_apply] using this
  · rintro ⟨A, hA⟩
    refine ⟨Matrix.of (fun i j => A (i, j)), ?_⟩
    ext i j
    simpa [Matrix.mul_apply] using hA i j

lemma pc_wit : PC (Wit : (Fin (n+3) → (Fin (n+2) → F)) → Prop) := by
  refine PC.of_SC (SC.ex (SC.ex ((?_ : SC n _).and ((?_ : SC n _).and (SC.eq ((SF.det (fun i j => (SF.proj _).sub (SF.proj _))).pow 2) (((SF.proj _).mul (SF.proj _)).pow _))))))
  · refine (sc_sim (J := 1) (fun i j α _ => ?_)).comp (fun _ => Sum.inl (Sum.inr ()))
    by_cases h : i = j
    · simpa [Matrix.one_apply, h] using SF.one (n := n) (α := α) (F := F)
    · simpa [Matrix.one_apply, h] using SF.zero (n := n) (α := α) (F := F)
  · refine (sc_sim (J := minkJ F n) (fun i j α _ => ?_)).comp (fun _ => Sum.inr ())
    by_cases h : i = j
    · subst h
      by_cases h0 : i = 0
      · simpa [minkJ, h0] using SF.one (n := n) (α := α) (F := F)
      · simpa [minkJ, h0] using (SF.one (n := n) (α := α) (F := F)).neg
    · simpa [minkJ, h] using SF.zero (n := n) (α := α) (F := F)

lemma mat_inv {e : Fin (n+3) → Fin (n+2) → F} (he : IsFrame e) (x : Fin (n+3) → (Fin (n+2) → F)) :
    Mat x = Mat (fun a => inv e (x a)) * Mat e := by
  ext i j
  have : x i.succ - x 0 = (inv e (x i.succ) - inv e (x 0)) ᵥ* Mat e := by
    rw [← act_sub, act_inv he, act_inv he]
  have := congrFun this j
  simpa [Mat, Matrix.vecMul, dotProduct, Matrix.mul_apply] using this

lemma SimFactor.mul {J : Matrix (Fin (n+2)) (Fin (n+2)) F} {m m' : F} (h : SimFactor J m) (h' : SimFactor J m') : SimFactor J (m * m') := by
  obtain ⟨h1, A, hA⟩ := h
  obtain ⟨h2, B, hB⟩ := h'
  refine ⟨mul_ne_zero h1 h2, A * B, ?_⟩
  have : (A * B)ᵀ * J * (A * B) = Bᵀ * (Aᵀ * J * A) * B := by simp only [transpose_mul, Matrix.mul_assoc]
  rw [this, hA, Matrix.mul_smul, Matrix.smul_mul, hB, smul_smul]
lemma SimFactor.one (J : Matrix (Fin (n+2)) (Fin (n+2)) F) : SimFactor J 1 := ⟨one_ne_zero, 1, by simp⟩
lemma SimFactor.sq (J : Matrix (Fin (n+2)) (Fin (n+2)) F) {x : F} (hx : x ≠ 0) : SimFactor J (x^2) :=
  ⟨pow_ne_zero 2 hx, x • 1, by simp [smul_smul, _root_.sq]⟩

lemma wit_eucl : (∅ : Set (Fin (n+2) → F)).Definable LEucl {x : Fin (n+3) → (Fin (n+2) → F) | Wit x} := by
  refine definable_of_PC (fun h => h.map_expansion toEucl) def_cong pc_cong pc_wit ?_
  rintro e he H x ⟨m₁, m₂, h1, h2, h3⟩
  obtain ⟨m, hm, hd⟩ := eucl_sim he H
  exact ⟨m₁ * m, m₂, h1.mul hm, h2, by rw [mat_inv he, det_mul, mul_pow, h3, hd]; ring⟩
lemma wit_rel : (∅ : Set (Fin (n+2) → F)).Definable LRel {x : Fin (n+3) → (Fin (n+2) → F) | Wit x} := by
  refine definable_of_PC (fun h => h.map_expansion toRel) def_light pc_light pc_wit ?_
  rintro e he H x ⟨m₁, m₂, h1, h2, h3⟩
  obtain ⟨m, hm, hd⟩ := rel_sim he H
  exact ⟨m₁, m₂ * m, h1, h2.mul hm, by rw [mat_inv he, det_mul, mul_pow, h3, hd]; ring⟩

lemma wit_not {c : F} (hc : 0 < c) (H : ∀ m₁ m₂ : F, SimFactor (1 : Matrix (Fin (n+2)) (Fin (n+2)) F) m₁ → SimFactor (minkJ F n) m₂ →
        c^2 ≠ (m₁ * m₂)^(n+2)) : ¬ (∅ : Set (Fin (n+2) → F)).Definable LOAff {x : Fin (n+3) → (Fin (n+2) → F) | Wit x} := by
  intro h
  have hd : (diagonal (Pi.mulSingle 0 c) : Matrix (Fin (n+2)) (Fin (n+2)) F).det = c := by
    rw [det_diagonal]; simp
  have hA : (diagonal (Pi.mulSingle 0 c) : Matrix (Fin (n+2)) (Fin (n+2)) F).det ≠ 0 := by rw [hd]; exact hc.ne'
  have := (definable_invariant noF1 (aff _ hA 0) (by
    intro k r x
    cases r
    exact aff_bw _ hA 0 _ _ _) h std).2 ⟨1, 1, SimFactor.one _, SimFactor.one _, by simp [Mat_std]⟩
  obtain ⟨m₁, m₂, h1, h2, h3⟩ := this
  apply H m₁ m₂ h1 h2
  rw [← h3]
  congr 1
  have : Mat (fun a => aff _ hA 0 (std a)) = Mat (std : Fin (n+3) → Fin (n+2) → F) * (diagonal (Pi.mulSingle 0 c))ᵀ := by
    ext i j
    have := congrFun (aff_sub _ hA 0 (std i.succ) (std 0)) j
    rw [diagonal_transpose, Matrix.mul_diagonal]
    rw [Matrix.mulVec_diagonal] at this
    simpa [Mat, mul_comm] using this
  rw [this, Mat_std, Matrix.one_mul, det_transpose, hd]

lemma sub_dir : Conc LOAff (Fin (n+2) → F) ⊆ Conc LEucl (Fin (n+2) → F) ∩ Conc LRel (Fin (n+2) → F) :=
  fun _ h => ⟨Set.Definable.map_expansion h toEucl, Set.Definable.map_expansion h toRel⟩

theorem main : Conc LOAff (Fin (n+2) → F) ⊂ Conc LEucl (Fin (n+2) → F) ∩ Conc LRel (Fin (n+2) → F) ↔
      ∃ c : F, 0 < c ∧ ∀ m₁ m₂ : F, SimFactor (1 : Matrix (Fin (n+2)) (Fin (n+2)) F) m₁ → SimFactor (minkJ F n) m₂ →
        c^2 ≠ (m₁ * m₂)^(n+2) := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    apply h.2
    rintro ⟨k, R⟩ ⟨h1, h2⟩
    refine sup_dir (fun c hc0 => ?_) R h1 h2
    obtain ⟨m₁, m₂, a, b, c⟩ := hc c hc0
    exact ⟨m₁, m₂, a, b, c⟩
  · rintro ⟨c, hc, H⟩
    refine ⟨sub_dir, fun h => ?_⟩
    exact wit_not hc H (h (a := ⟨n+3, {x | Wit x}⟩) ⟨wit_eucl, wit_rel⟩)

lemma eq_of_not (h : ¬ ∃ c : F, 0 < c ∧ ∀ m₁ m₂ : F, SimFactor (1 : Matrix (Fin (n+2)) (Fin (n+2)) F) m₁ → SimFactor (minkJ F n) m₂ →
        c^2 ≠ (m₁ * m₂)^(n+2)) : Conc LOAff (Fin (n+2) → F) = Conc LEucl (Fin (n+2) → F) ∩ Conc LRel (Fin (n+2) → F) := by
  by_contra hne
  exact h (main.1 (sub_dir.ssubset_of_ne hne))

lemma cond_of_root (h : ∃ c : F, 0 < c ∧ ∀ m₁ m₂ : F, SimFactor (1 : Matrix (Fin (n+2)) (Fin (n+2)) F) m₁ → SimFactor (minkJ F n) m₂ →
        c^2 ≠ (m₁ * m₂)^(n+2)) : ∃ c : F, 0 < c ∧ ∀ x : F, x^(n+2) ≠ c := by
  obtain ⟨c, hc, H⟩ := h
  refine ⟨c, hc, ?_⟩
  rintro x rfl
  have hx : x ≠ 0 := by rintro rfl; simp at hc
  exact H (x^2) 1 (SimFactor.sq _ hx) (SimFactor.one _) (by ring)

lemma odd_sq {J : Matrix (Fin (n+2)) (Fin (n+2)) F} (hJ : J.det ≠ 0) (ho : Odd (n+2)) {m : F} (h : SimFactor J m) : ∃ y, m = y^2 := by
  obtain ⟨hm, A, hA⟩ := h
  have hd := sim_det hJ hA
  obtain ⟨k, hk⟩ := ho
  refine ⟨A.det / m^k, ?_⟩
  rw [div_pow, hd, hk]; field_simp; ring

theorem odd_case (ho : Odd (n+2)) : Conc LOAff (Fin (n+2) → F) ⊂ Conc LEucl (Fin (n+2) → F) ∩ Conc LRel (Fin (n+2) → F) ↔
      ∃ c : F, 0 < c ∧ ∀ x : F, x^(n+2) ≠ c := by
  rw [main]
  refine ⟨cond_of_root, ?_⟩
  rintro ⟨c, hc, H⟩
  refine ⟨c, hc, fun m₁ m₂ h1 h2 h3 => ?_⟩
  obtain ⟨y, rfl⟩ := odd_sq (by simp) ho h1
  obtain ⟨z, rfl⟩ := odd_sq detJ ho h2
  have : c^2 = ((y*z)^(n+2))^2 := by rw [h3]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h | h
  · exact H _ h.symm
  · exact H (-(y*z)) (by rw [ho.neg_pow, h])

theorem two_case : Conc LOAff (Fin 2 → F) = Conc LEucl (Fin 2 → F) ∩ Conc LRel (Fin 2 → F) := by
  refine eq_of_not (n := 0) ?_
  rintro ⟨c, hc, H⟩
  refine H 1 c (SimFactor.one _) ⟨hc.ne', !![(c+1)/2, (c-1)/2; (c-1)/2, (c+1)/2], ?_⟩ (by simp)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [minkJ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal] <;> ring
end main

theorem rat_case (n : ℕ) (hn : 3 ≤ n+2) :
    Conc LOAff (Fin (n+2) → ℚ) ⊂ Conc LEucl (Fin (n+2) → ℚ) ∩ Conc LRel (Fin (n+2) → ℚ) := by
  rw [main]
  refine ⟨2, by norm_num, fun m₁ m₂ h1 h2 h3 => ?_⟩
  have hm : m₁ * m₂ ≠ 0 := mul_ne_zero h1.1 h2.1
  have := congrArg (padicValRat 2) h3
  rw [padicValRat.pow, padicValRat.pow] at this
  have h22 : padicValRat 2 (2:ℚ) = 1 := by simpa using padicValRat.self (p := 2) (by norm_num)
  rw [h22] at this
  have hd : ((n+2 : ℕ) : ℤ) ∣ 2 := ⟨_, by simpa using this⟩
  have := Int.le_of_dvd (by norm_num) hd
  omega

theorem real_case (n : ℕ) : Conc LOAff (Fin (n+2) → ℝ) = Conc LEucl (Fin (n+2) → ℝ) ∩ Conc LRel (Fin (n+2) → ℝ) := by
  refine eq_of_not (fun h => ?_)
  obtain ⟨c, hc, H⟩ := cond_of_root h
  exact H (c ^ (((n+2 : ℕ) : ℝ)⁻¹)) (Real.rpow_inv_natCast_pow hc.le (by omega))

/-- The answer to Problem 5 of arXiv:2507.10289. -/
theorem solution : Statement.{u} :=
  ⟨fun F _ _ _ n => main, fun F _ _ _ => two_case, fun F _ _ _ n ho => odd_case ho, rat_case, real_case⟩

end Swarm
