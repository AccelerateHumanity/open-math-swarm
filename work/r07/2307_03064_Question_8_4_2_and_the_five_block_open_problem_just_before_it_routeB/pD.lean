import Mathlib
namespace Swarm
open Matrix Finset Filter Topology

/-! ### Tensor powers -/
section LemD

/-- tensor product of matrices, indexed by words -/
def tens {n : ℕ} {Y Z : Type*} (G : Fin n → Matrix Y Z ℂ) :
    Matrix (Fin n → Y) (Fin n → Z) ℂ := Matrix.of fun f g => ∏ s, G s (f s) (g s)

/-- product vector -/
def pv {n : ℕ} {Y : Type*} (x : Fin n → Y → ℂ) : (Fin n → Y) → ℂ := fun f => ∏ s, x s (f s)

variable {n : ℕ} {Y Z W : Type*} [Fintype Y] [Fintype Z] [Fintype W]
  [DecidableEq Y] [DecidableEq Z] [DecidableEq W]

omit [Fintype Y] [Fintype W] [DecidableEq Y] [DecidableEq W] in
lemma tens_mul (G : Fin n → Matrix Y Z ℂ) (H : Fin n → Matrix Z W ℂ) :
    tens G * tens H = tens (fun s => G s * H s) := by
  ext f g
  simp only [tens, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum]
  simp

omit [Fintype Y] [DecidableEq Y] in
lemma tens_mulVec (G : Fin n → Matrix Y Z ℂ) (x : Fin n → Z → ℂ) :
    tens G *ᵥ pv x = pv (fun s => G s *ᵥ x s) := by
  ext f
  simp only [tens, pv, Matrix.mulVec, dotProduct, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum]
  simp

lemma pv_dot (x y : Fin n → Y → ℂ) : star (pv x) ⬝ᵥ pv y = ∏ s, star (x s) ⬝ᵥ y s := by
  simp only [pv, dotProduct, Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum]
  simp

omit [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z] in
lemma tens_ct (G : Fin n → Matrix Y Z ℂ) : (tens G)ᴴ = tens (fun s => (G s)ᴴ) := by
  ext f g
  simp [tens, Matrix.conjTranspose_apply]

omit [Fintype Y] in
lemma tens_diag (d : Y → ℂ) :
    tens (fun _ : Fin n => diagonal d) = diagonal (fun f : Fin n → Y => ∏ s, d (f s)) := by
  ext f g
  simp only [tens, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases h : f = g
  · simp [h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

omit [Fintype Y] in
lemma tens_one : tens (fun _ : Fin n => (1 : Matrix Y Y ℂ)) = 1 := by
  rw [← Matrix.diagonal_one, tens_diag]; simp

/-- one-site operator -/
def site (s : Fin n) (M : Matrix Y Y ℂ) : Matrix (Fin n → Y) (Fin n → Y) ℂ :=
  tens (Function.update (fun _ => 1) s M)

omit [Fintype Y] in
lemma site_apply (s : Fin n) (M : Matrix Y Y ℂ) (f g : Fin n → Y) :
    site s M f g = M (f s) (g s) * ∏ t ∈ univ.erase s, (1 : Matrix Y Y ℂ) (f t) (g t) := by
  simp only [site, tens, Matrix.of_apply]
  rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ s)]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun t ht => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]

/-- one-site operators form a star algebra homomorphism -/
noncomputable def siteHom (s : Fin n) :
    Matrix Y Y ℂ →⋆ₐ[ℂ] Matrix (Fin n → Y) (Fin n → Y) ℂ where
  toFun := site s
  map_one' := by
    rw [site, Function.update_eq_self_iff.2 rfl]; exact tens_one
  map_mul' M M' := by
    rw [site, site, site, tens_mul]
    congr 1
    ext t : 1
    by_cases h : t = s
    · subst h; simp
    · simp [Function.update_of_ne h]
  map_zero' := by ext f g; simp [site_apply]
  map_add' M M' := by ext f g; simp [site_apply, add_mul]
  commutes' r := by
    have : site s (1 : Matrix Y Y ℂ) = (1 : Matrix (Fin n → Y) (Fin n → Y) ℂ) := by
      rw [site, Function.update_eq_self_iff.2 rfl]; exact tens_one
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← this]
    ext f g; simp [site_apply, mul_assoc]
  map_star' M := by
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, site, site, tens_ct]
    congr 1
    ext t : 1
    by_cases h : t = s
    · subst h; simp
    · simp [Function.update_of_ne h]

lemma site_comm {s t : Fin n} (h : s ≠ t) (M M' : Matrix Y Y ℂ) :
    site s M * site t M' = site t M' * site s M := by
  rw [site, site, tens_mul, tens_mul]
  congr 1
  ext u : 1
  by_cases h1 : u = s
  · subst h1; simp [Function.update_of_ne h]
  · simp [Function.update_of_ne h1]

/-- constant tensor power -/
def tpow (n : ℕ) {Y Z : Type*} (G : Matrix Y Z ℂ) :
    Matrix (Fin (n + 1) → Y) (Fin (n + 1) → Z) ℂ := tens (fun _ => G)

/-- normalised sum over sites -/
noncomputable def Gam (n : ℕ) (M : Matrix Y Y ℂ) :
    Matrix (Fin (n + 1) → Y) (Fin (n + 1) → Y) ℂ :=
  ((n + 1 : ℕ) : ℂ)⁻¹ • ∑ s, siteHom s M

lemma Gam_star (M : Matrix Y Y ℂ) : star (Gam n M) = Gam n (star M) := by
  simp only [Gam, star_smul, star_sum, map_star]
  congr 1
  simp

lemma Gam_add (M M' : Matrix Y Y ℂ) : Gam n (M + M') = Gam n M + Gam n M' := by
  simp [Gam, Finset.sum_add_distrib]

lemma Gam_sub (M M' : Matrix Y Y ℂ) : Gam n (M - M') = Gam n M - Gam n M' := by
  simp [Gam, Finset.sum_sub_distrib, smul_sub]

lemma Gam_zero : Gam n (0 : Matrix Y Y ℂ) = 0 := by simp [Gam]

lemma Gam_sum {κ : Type*} (S : Finset κ) (M : κ → Matrix Y Y ℂ) :
    Gam n (∑ k ∈ S, M k) = ∑ k ∈ S, Gam n (M k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Gam_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Gam_add, ih]

lemma Gam_comm (M M' : Matrix Y Y ℂ) :
    Gam n M * Gam n M' - Gam n M' * Gam n M = ((n + 1 : ℕ) : ℂ)⁻¹ • Gam n (M * M' - M' * M) := by
  simp only [Gam, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  congr 2
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := univ) (t := univ)
    (f := fun i j => siteHom i M' * siteHom j M), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single s]
  · rw [map_sub, map_mul, map_mul]
  · intro t _ ht
    rw [sub_eq_zero]
    exact site_comm (Ne.symm ht) M M'
  · simp

lemma Gam_intertwine (m1 : Matrix Z Y ℂ) (M : Matrix Y Y ℂ) (M' : Matrix Z Z ℂ)
    (h : m1 * M = M' * m1) :
    tpow n m1 * Gam n M = Gam n M' * tpow n m1 := by
  rw [Gam, Gam, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  change tens _ * tens _ = tens _ * tens _
  rw [tens_mul, tens_mul]
  congr 1
  ext t : 1
  by_cases h1 : t = s
  · subst h1; simp [h]
  · simp [Function.update_of_ne h1]

open scoped Matrix.Norms.L2Operator in
lemma Gam_norm (M : Matrix Y Y ℂ) : ‖Gam n M‖ ≤ ‖M‖ := by
  rw [Gam]
  refine (norm_smul_le _ _).trans ?_
  have h1 : ‖∑ s : Fin (n + 1), siteHom s M‖ ≤ (n + 1 : ℕ) * ‖M‖ := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun s _ => NonUnitalStarAlgHom.norm_apply_le (siteHom s) M).trans ?_
    simp
  have h2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  calc ‖(((n + 1 : ℕ) : ℂ)⁻¹)‖ * ‖∑ s : Fin (n + 1), siteHom s M‖
      ≤ (((n + 1 : ℕ) : ℝ)⁻¹) * ((n + 1 : ℕ) * ‖M‖) := by
        rw [norm_inv, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ‖M‖ := by field_simp

lemma nsq (v : Y → ℂ) : ((‖WithLp.toLp 2 v‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.conj_mul']

/-- law of large numbers for product vectors -/
lemma lln (M : Matrix Y Y ℂ) (x : Y → ℂ) (hx : star x ⬝ᵥ x = 1) :
    Tendsto (fun n : ℕ => ‖(WithLp.toLp 2 (Gam n M *ᵥ pv (fun _ => x)
      - (star x ⬝ᵥ (M *ᵥ x)) • pv (fun _ => x)) : EuclideanSpace ℂ (Fin (n + 1) → Y))‖)
      atTop (𝓝 0) := by
  set τ := star x ⬝ᵥ (M *ᵥ x) with hτ
  set y := M *ᵥ x - τ • x with hy
  have hxy : star x ⬝ᵥ y = 0 := by
    rw [hy, dotProduct_sub, dotProduct_smul, hx, ← hτ]; simp
  have hyx : star y ⬝ᵥ x = 0 := by
    have := congrArg star hxy
    rw [star_zero, star_dotProduct, star_star] at this
    rw [← this, dotProduct_comm]
  have h1 : ∀ n : ℕ, Gam n M *ᵥ pv (fun _ => x) - τ • pv (fun _ => x)
      = ((n + 1 : ℕ) : ℂ)⁻¹ • ∑ s : Fin (n + 1), pv (Function.update (fun _ => x) s y) := by
    intro n
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have e : ∀ s : Fin (n + 1), pv (Function.update (fun _ => x) s y)
        = siteHom s M *ᵥ pv (fun _ => x) - τ • pv (fun _ => x) := by
      intro s
      have e1 : siteHom s M *ᵥ pv (fun _ => x) = pv (Function.update (fun _ => x) s (M *ᵥ x)) := by
        change tens _ *ᵥ _ = _
        rw [tens_mulVec]
        congr 1
        ext t : 1
        by_cases h : t = s
        · subst h; simp
        · simp [Function.update_of_ne h]
      rw [e1]
      ext f
      have e2 : ∀ z : Y → ℂ, pv (Function.update (fun _ => x) s z) f
          = z (f s) * ∏ t ∈ univ.erase s, x (f t) := by
        intro z
        simp only [pv]
        rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ s)]
        congr 1
        · simp
        · refine Finset.prod_congr rfl fun t ht => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
      have e3 : pv (fun _ => x) f = x (f s) * ∏ t ∈ univ.erase s, x (f t) := by
        simp only [pv]
        rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ s)]
      simp only [Pi.sub_apply, Pi.smul_apply, e2, e3, hy, smul_eq_mul]
      ring
    simp only [e, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    rw [Gam, Matrix.smul_mulVec, Matrix.sum_mulVec]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, inv_mul_cancel₀ hne, one_mul]
  have h2 : ∀ n : ℕ, ‖(WithLp.toLp 2 (Gam n M *ᵥ pv (fun _ => x) - τ • pv (fun _ => x)) :
      EuclideanSpace ℂ (Fin (n + 1) → Y))‖ ^ 2 = (star y ⬝ᵥ y).re * (1 / ((n : ℝ) + 1)) := by
    intro n
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have h3 := nsq (Gam n M *ᵥ pv (fun _ => x) - τ • pv (fun _ => x))
    have h4 : star (∑ s : Fin (n + 1), pv (Function.update (fun _ => x) s y)) ⬝ᵥ
        (∑ s : Fin (n + 1), pv (Function.update (fun _ => x) s y))
        = ((n + 1 : ℕ) : ℂ) * (star y ⬝ᵥ y) := by
      rw [star_sum, sum_dotProduct]
      have : ∀ s : Fin (n + 1), star (pv (Function.update (fun _ => x) s y)) ⬝ᵥ
          (∑ s : Fin (n + 1), pv (Function.update (fun _ => x) s y)) = star y ⬝ᵥ y := by
        intro s
        rw [dotProduct_sum, Finset.sum_eq_single s]
        · rw [pv_dot, Finset.prod_eq_single s]
          · simp
          · intro t _ ht; simp [Function.update_of_ne ht, hx]
          · simp
        · intro t _ ht
          rw [pv_dot]
          exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [Function.update_of_ne ht.symm, hyx])
        · simp
      simp [this]
    rw [h1] at h3 ⊢
    rw [star_smul, smul_dotProduct, dotProduct_smul, h4] at h3
    have h5 := congrArg Complex.re h3
    rw [Complex.ofReal_re] at h5
    rw [h5]
    have h6 : star (((n + 1 : ℕ) : ℂ)⁻¹) = (((n + 1 : ℕ) : ℂ)⁻¹) := by simp
    rw [h6, smul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ hne]
    have h7 : (((n + 1 : ℕ) : ℂ)⁻¹) = (((1 / ((n : ℝ) + 1)) : ℝ) : ℂ) := by push_cast; simp
    rw [h7, Complex.re_ofReal_mul, mul_comm]
  have h8 : Tendsto (fun n : ℕ => (star y ⬝ᵥ y).re * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (star y ⬝ᵥ y).re
  have h9 := h8.sqrt
  rw [Real.sqrt_zero] at h9
  refine h9.congr fun n => ?_
  rw [← h2, Real.sqrt_sq (norm_nonneg _)]
end LemD
end Swarm
