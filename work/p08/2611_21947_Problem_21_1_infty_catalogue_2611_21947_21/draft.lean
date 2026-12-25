import Mathlib

namespace Swarm

open Matrix Finset

/-- The Banach-Mazur distance of two real normed spaces: the infimum of `‖T‖ * ‖T⁻¹‖` over all
linear isomorphisms `T : E → F` that are continuous with continuous inverse. -/
noncomputable def bmDist (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : ℝ :=
  ⨅ T : E ≃L[ℝ] F, ‖(T : E →L[ℝ] F)‖ * ‖(T.symm : F →L[ℝ] E)‖

/-- The space `ℓ₁ⁿ`: `ℝⁿ` with the norm `∑ |x i|`. -/
abbrev ell1 (n : ℕ) : Type := PiLp 1 (fun _ : Fin n => ℝ)

/-- The space `ℓ_∞ⁿ`: `ℝⁿ` with the norm `max |x i|`. -/
abbrev ellInf (n : ℕ) : Type := PiLp ⊤ (fun _ : Fin n => ℝ)

/-- Improvement of the constant in the inequality `d(ℓ₁ⁿ, ℓ_∞ⁿ) ≤ (1 + √2) √n`, which is
the second inequality in (43) of arXiv:2611.21947 (Problem 21 there): the constant `1 + √2`
can be replaced by the smaller constant `9/8`, for every dimension `n ≥ 1`. -/
def Statement : Prop :=
  (9 / 8 : ℝ) < 1 + √2 ∧
    ∀ n : ℕ, 1 ≤ n → bmDist (ell1 n) (ellInf n) ≤ 9 / 8 * √(n : ℝ)

/-- `Good n K`: some invertible `n × n` matrix with entries in `[-1,1]` has an inverse of norm at
most `K` from `ℓ_∞ⁿ` to `ℓ₁ⁿ`. -/
def Good (n : ℕ) (K : ℝ) : Prop :=
  ∃ A B : Matrix (Fin n) (Fin n) ℝ, A * B = 1 ∧ (∀ i j, |A i j| ≤ 1) ∧
    ∀ v : Fin n → ℝ, (∀ j, |v j| ≤ 1) → ∑ i, |(B *ᵥ v) i| ≤ K

lemma Good.mono {n : ℕ} {K L : ℝ} (h : Good n K) (hKL : K ≤ L) : Good n L := by
  obtain ⟨A, B, h1, h2, h3⟩ := h
  exact ⟨A, B, h1, h2, fun v hv => (h3 v hv).trans hKL⟩

lemma Good.nonneg {n : ℕ} {K : ℝ} (h : Good n K) : 0 ≤ K := by
  obtain ⟨A, B, -, -, h3⟩ := h
  have := h3 0 (by simp)
  simpa using this

lemma bmDist_le {n : ℕ} {K : ℝ} (h : Good n K) : bmDist (ell1 n) (ellInf n) ≤ K := by
  have hK := h.nonneg
  obtain ⟨A, B, hAB, hA, hB⟩ := h
  have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
  let e : ell1 n ≃ₗ[ℝ] ellInf n :=
    (WithLp.linearEquiv 1 ℝ (Fin n → ℝ)).trans
      ((Matrix.toLin'OfInv hBA hAB).trans (WithLp.linearEquiv ⊤ ℝ (Fin n → ℝ)).symm)
  let T : ell1 n ≃L[ℝ] ellInf n := e.toContinuousLinearEquiv
  have hTa : ∀ x i, (T x) i = (A *ᵥ (WithLp.ofLp x)) i := fun x i => by
    simp [T, e, Matrix.toLin'OfInv]
  have hTb : ∀ x i, (T.symm x) i = (B *ᵥ (WithLp.ofLp x)) i := fun x i => by
    simp [T, e, Matrix.toLin'OfInv]
  have h1 : ‖(T : ell1 n →L[ℝ] ellInf n)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul, PiLp.norm_eq_ciSup]
    refine Real.iSup_le (fun i => ?_) (norm_nonneg _)
    have : ‖x‖ = ∑ j, |x j| := by
      rw [PiLp.norm_eq_sum (by simp)]; simp
    rw [this]
    change ‖(T x) i‖ ≤ _
    rw [hTa, Real.norm_eq_abs, Matrix.mulVec, dotProduct]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hA i j)
  have h2 : ‖(T.symm : ellInf n →L[ℝ] ell1 n)‖ ≤ K := by
    refine ContinuousLinearMap.opNorm_le_bound _ hK fun x => ?_
    have hx : ‖(T.symm x)‖ = ∑ j, |(B *ᵥ (WithLp.ofLp x)) j| := by
      rw [PiLp.norm_eq_sum (by simp)]; simp [hTb]
    change ‖T.symm x‖ ≤ _
    rw [hx]
    have hle : ∀ j, |x j| ≤ ‖x‖ := fun j => by
      simpa using PiLp.norm_apply_le x j
    rcases (norm_nonneg x).eq_or_lt with h0 | h0
    · have hz : WithLp.ofLp x = 0 := by
        have := norm_eq_zero.mp h0.symm
        simp [this]
      rw [hz, ← h0]; simp
    · have := hB (fun j => ‖x‖⁻¹ * x j) (fun j => by
        rw [abs_mul, abs_of_pos (inv_pos.mpr h0), inv_mul_le_iff₀ h0, mul_one]; exact hle j)
      have h3 : (fun j => ‖x‖⁻¹ * x j) = ‖x‖⁻¹ • (WithLp.ofLp x) := rfl
      rw [h3, Matrix.mulVec_smul] at this
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr h0),
        ← mul_sum] at this
      rwa [inv_mul_le_iff₀ h0, mul_comm] at this
  refine (ciInf_le ⟨0, ?_⟩ T).trans ?_
  · rintro _ ⟨S, rfl⟩; positivity
  · calc _ ≤ 1 * K := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = K := one_mul K

/-- Block diagonal matrices. -/
lemma Good.add {m k : ℕ} {K L : ℝ} (h : Good m K) (h' : Good k L) : Good (m + k) (K + L) := by
  obtain ⟨A, B, h1, h2, h3⟩ := h
  obtain ⟨A', B', h1', h2', h3'⟩ := h'
  let e : Fin m ⊕ Fin k ≃ Fin (m + k) := finSumFinEquiv
  refine ⟨(fromBlocks A 0 0 A').submatrix e.symm e.symm,
    (fromBlocks B 0 0 B').submatrix e.symm e.symm, ?_, ?_, ?_⟩
  · rw [submatrix_mul_equiv, fromBlocks_multiply]
    simp [h1, h1']
  · intro i j
    simp only [submatrix_apply]
    rcases e.symm i with a | a <;> rcases e.symm j with b | b <;> simp [h2, h2']
  · intro v hv
    have hs : ∀ i, ((fromBlocks B 0 0 B').submatrix e.symm e.symm *ᵥ v) i
        = (fromBlocks B 0 0 B' *ᵥ (v ∘ e)) (e.symm i) := fun i => by
      have := congrFun (submatrix_mulVec_equiv (fromBlocks B 0 0 B') v e.symm e.symm) i
      simpa using this
    simp_rw [hs]
    rw [Equiv.sum_comp e.symm (fun i => |(fromBlocks B 0 0 B' *ᵥ (v ∘ e)) i|),
      Fintype.sum_sum_type]
    have h5 : v ∘ e = Sum.elim (v ∘ e ∘ Sum.inl) (v ∘ e ∘ Sum.inr) := by
      ext (a | a) <;> rfl
    rw [h5, fromBlocks_mulVec]
    simp only [Sum.elim_inl, Sum.elim_inr, zero_mulVec, add_zero, zero_add]
    exact add_le_add (h3 _ fun j => hv _) (h3' _ fun j => hv _)

/-- `Fl n c`: some `n × n` matrix `M` with entries in `[-1,1]` satisfies `|Mᵀ y|² ≥ c |y|²`. -/
def Fl (n : ℕ) (c : ℝ) : Prop :=
  ∃ M : Matrix (Fin n) (Fin n) ℝ, (∀ i j, |M i j| ≤ 1) ∧
    ∀ y : Fin n → ℝ, c * ∑ i, y i ^ 2 ≤ ∑ j, (∑ i, M i j * y i) ^ 2

lemma Fl.of {ι : Type*} [Fintype ι] {n : ℕ} {c : ℝ} (hn : Fintype.card ι = n)
    (M : Matrix ι ι ℝ) (h1 : ∀ i j, |M i j| ≤ 1)
    (h2 : ∀ y : ι → ℝ, c * ∑ i, y i ^ 2 ≤ ∑ j, (∑ i, M i j * y i) ^ 2) : Fl n c := by
  let e := Fintype.equivFinOfCardEq hn
  refine ⟨M.submatrix e.symm e.symm, fun i j => h1 _ _, fun y => ?_⟩
  have := h2 (y ∘ e)
  rw [← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm (fun j => (∑ i, M i j * (y ∘ e) i) ^ 2)]
    at this
  simp_rw [← Equiv.sum_comp e.symm (fun i => M i _ * (y ∘ e) i)] at this
  simpa using this

lemma Fl.good {n : ℕ} {c : ℝ} (hc : 0 < c) (h : Fl n c) : Good n (n / √c) := by
  obtain ⟨M, h1, h2⟩ := h
  have hdet : IsUnit M.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨y, hy, hy0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    have h3 := h2 y
    have h4 : ∀ j, ∑ i, M i j * y i = 0 := fun j => by
      have := congrFun hy0 j
      simpa [Matrix.vecMul, dotProduct, mul_comm] using this
    simp only [h4] at h3
    have h5 : ∑ i, y i ^ 2 ≤ 0 := by
      by_contra hcon
      have := mul_pos hc (not_le.mp hcon)
      simp at h3; linarith
    apply hy
    ext i
    have h6 := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (y i))).mp
      (le_antisymm h5 (sum_nonneg fun i _ => sq_nonneg (y i))) i (mem_univ i)
    simpa using h6
  refine ⟨M, M⁻¹, mul_nonsing_inv M hdet, h1, fun v hv => ?_⟩
  set x := M⁻¹ *ᵥ v with hx
  set y := (Mᵀ)⁻¹ *ᵥ x with hy
  have hdt : IsUnit (Mᵀ).det := by rwa [det_transpose]
  have hMy : ∀ j, ∑ i, M i j * y i = x j := fun j => by
    have : Mᵀ *ᵥ y = x := by rw [hy, mulVec_mulVec, mul_nonsing_inv _ hdt, one_mulVec]
    simpa [Matrix.mulVec, dotProduct] using congrFun this j
  have hMx : ∀ i, ∑ j, M i j * x j = v i := fun i => by
    have : M *ᵥ x = v := by rw [hx, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    simpa [Matrix.mulVec, dotProduct] using congrFun this i
  have hxy : ∑ j, x j ^ 2 = ∑ i, y i * v i := by
    calc ∑ j, x j ^ 2 = ∑ j, ∑ i, M i j * y i * x j := by
          refine sum_congr rfl fun j _ => ?_
          rw [← sum_mul, hMy, sq]
      _ = ∑ i, y i * ∑ j, M i j * x j := by
          rw [sum_comm]; simp_rw [mul_sum]
          exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      _ = _ := by simp_rw [hMx]
  have hq := h2 y
  simp_rw [hMy] at hq
  have hv2 : ∑ i, v i ^ 2 ≤ n := by
    calc ∑ i, v i ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) :=
          sum_le_sum fun i _ => by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hv i)
      _ = n := by simp
  have hcs := sum_mul_sq_le_sq_mul_sq univ y v
  rw [← hxy] at hcs
  set X := ∑ j, x j ^ 2
  set Y := ∑ i, y i ^ 2
  have hX : 0 ≤ X := sum_nonneg fun i _ => sq_nonneg _
  have hY : 0 ≤ Y := sum_nonneg fun i _ => sq_nonneg _
  have hcX : c * X ≤ n := by
    rcases hX.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have : X * (c * X) ≤ X * n := by nlinarith [mul_le_mul_of_nonneg_left hv2 hY]
      exact le_of_mul_le_mul_left this h0
  have h7 : (∑ i, |x i|) ^ 2 ≤ n * X := by
    have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |x i|)
    simpa [X] using this
  have hsc := Real.sqrt_pos.mpr hc
  rw [le_div_iff₀ hsc]
  refine abs_le_of_sq_le_sq' ?_ (Nat.cast_nonneg n) |>.2
  rw [mul_pow, Real.sq_sqrt hc.le]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

lemma Fl.good' {n : ℕ} {c q : ℝ} (hc : 0 < c) (hq : 0 ≤ q) (h : Fl n c)
    (hnq : (n : ℝ) ^ 2 ≤ q ^ 2 * c) : Good n q := by
  refine (h.good hc).mono ?_
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hc)]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rwa [mul_pow, Real.sq_sqrt hc.le]

/-- Doubling. -/
lemma Fl.double {n : ℕ} {c : ℝ} (h : Fl n c) : Fl (2 * n) (2 * c) := by
  obtain ⟨M, h1, h2⟩ := h
  refine Fl.of (ι := Fin n ⊕ Fin n) (by simp [two_mul]) (fromBlocks M M M (-M)) ?_ ?_
  · rintro (i | i) (j | j) <;> simp [h1]
  · intro y
    have a := h2 (fun i => y (Sum.inl i) + y (Sum.inr i))
    have b := h2 (fun i => y (Sum.inl i) - y (Sum.inr i))
    simp only [Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.neg_apply, neg_mul, sum_neg_distrib]
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib] at a b
    have e : ∑ i, (y (Sum.inl i) + y (Sum.inr i)) ^ 2 + ∑ i, (y (Sum.inl i) - y (Sum.inr i)) ^ 2
        = 2 * (∑ i, y (Sum.inl i) ^ 2 + ∑ i, y (Sum.inr i) ^ 2) := by
      rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    simp only [← sub_eq_add_neg]
    calc _ = c * (∑ i, (y (Sum.inl i) + y (Sum.inr i)) ^ 2
          + ∑ i, (y (Sum.inl i) - y (Sum.inr i)) ^ 2) := by rw [e]; ring
      _ ≤ _ := by rw [mul_add]; exact add_le_add a b

/-- The quadratic form of `M Mᵀ`. -/
lemma quad {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (y : ι → ℝ) :
    ∑ j, (∑ i, M i j * y i) ^ 2 = ∑ i, ∑ k, (M * Mᵀ) i k * (y i * y k) := by
  simp_rw [sq, sum_mul_sum, Matrix.mul_apply, transpose_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring

/-- Diagonal dominance (Gershgorin). -/
lemma Fl.of_dom {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {c a : ℝ}
    (hn : Fintype.card ι = n) (ha : 0 < a)
    (M : Matrix ι ι ℝ) (h1 : ∀ i j, |M i j| ≤ a)
    (h2 : ∀ i, c + ∑ k ∈ univ.erase i, |(M * Mᵀ) i k| ≤ (M * Mᵀ) i i) : Fl n (c / a ^ 2) := by
  have key : ∀ y : ι → ℝ, c * ∑ i, y i ^ 2 ≤ ∑ j, (∑ i, M i j * y i) ^ 2 := by
    intro y
    rw [quad]
    set G := M * Mᵀ
    have hs : ∀ i k, G i k = G k i := fun i k => by
      have : Gᵀ = G := by simp [G]
      exact (congrFun (congrFun this i) k).symm
    have hi : ∀ i, ∑ k, G i k * (y i * y k) ≥
        G i i * y i ^ 2 - ∑ k ∈ univ.erase i, |G i k| * ((y i ^ 2 + y k ^ 2) / 2) := by
      intro i
      rw [← add_sum_erase univ _ (mem_univ i), ge_iff_le, sub_le_iff_le_add, add_assoc,
        ← sum_add_distrib]
      have : 0 ≤ ∑ k ∈ univ.erase i, (G i k * (y i * y k) + |G i k| * ((y i ^ 2 + y k ^ 2) / 2)) := by
        refine sum_nonneg fun k _ => ?_
        have h3 : |y i * y k| ≤ (y i ^ 2 + y k ^ 2) / 2 := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y i + y k), sq_nonneg (y i - y k)]
        have h4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg (G i k))
        rw [← abs_mul] at h4
        linarith [neg_abs_le (G i k * (y i * y k))]
      nlinarith
    have hsym : ∑ i, ∑ k ∈ univ.erase i, |G i k| * y k ^ 2
        = ∑ i, ∑ k ∈ univ.erase i, |G i k| * y i ^ 2 := by
      have hh : ∀ f : ι → ι → ℝ, ∑ i, ∑ k ∈ univ.erase i, f i k
          = ∑ i, ∑ k, if k = i then 0 else f i k := fun f => by
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_filter_add_sum_filter_not univ (fun k => k = i)]
        rw [sum_eq_zero (s := filter (fun k => k = i) univ) (fun k hk => by simp_all), zero_add]
        refine sum_congr (by ext; simp) fun k hk => by simp_all
      rw [hh, hh, sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
      rw [hs k i]; simp [eq_comm]
    have hsum : ∑ i, ∑ k ∈ univ.erase i, |G i k| * ((y i ^ 2 + y k ^ 2) / 2)
        = ∑ i, (∑ k ∈ univ.erase i, |G i k|) * y i ^ 2 := by
      have : ∀ i k, |G i k| * ((y i ^ 2 + y k ^ 2) / 2)
          = (|G i k| * y i ^ 2 + |G i k| * y k ^ 2) / 2 := fun i k => by ring
      simp_rw [this, ← sum_div, sum_add_distrib]
      rw [hsym]; simp_rw [sum_mul]; ring
    calc c * ∑ i, y i ^ 2
        ≤ ∑ i, (G i i * y i ^ 2 - (∑ k ∈ univ.erase i, |G i k|) * y i ^ 2) := by
          rw [mul_sum]
          refine sum_le_sum fun i _ => ?_
          rw [← sub_mul]
          exact mul_le_mul_of_nonneg_right (by linarith [h2 i]) (sq_nonneg _)
      _ = ∑ i, G i i * y i ^ 2 - ∑ i, ∑ k ∈ univ.erase i, |G i k| * ((y i ^ 2 + y k ^ 2) / 2) := by
          rw [sum_sub_distrib, hsum]
      _ ≤ _ := by rw [← sum_sub_distrib]; exact sum_le_sum fun i _ => hi i
  refine Fl.of hn (fun i j => M i j / a) (fun i j => ?_) fun y => ?_
  · rw [abs_div, abs_of_pos ha, div_le_one ha]; exact h1 i j
  · have : ∀ j, ∑ i, M i j / a * y i = (∑ i, M i j * y i) / a := fun j => by
      rw [sum_div]; exact sum_congr rfl fun i _ => by ring
    simp_rw [this, div_pow, ← sum_div]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (key y) (by positivity)


/-- `Had n`: there is an `n × n` Hadamard matrix. -/
def Had (n : ℕ) : Prop :=
  ∃ H : Matrix (Fin n) (Fin n) ℝ, (∀ i j, H i j = 1 ∨ H i j = -1) ∧
    ∀ i k, ∑ j, H i j * H k j = if i = k then (n : ℝ) else 0

lemma Had.of {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : Fintype.card ι = n)
    (H : Matrix ι ι ℝ) (h1 : ∀ i j, H i j = 1 ∨ H i j = -1)
    (h2 : ∀ i k, ∑ j, H i j * H k j = if i = k then (n : ℝ) else 0) : Had n := by
  let e := Fintype.equivFinOfCardEq hn
  refine ⟨H.submatrix e.symm e.symm, fun i j => h1 _ _, fun i k => ?_⟩
  have := h2 (e.symm i) (e.symm k)
  rw [← Equiv.sum_comp e.symm] at this
  simpa using this

lemma quad_orth {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ) (n : ℝ)
    (h2 : ∀ i k, ∑ j, H i j * H k j = if i = k then n else 0) (y : ι → ℝ) :
    ∑ j, (∑ i, H i j * y i) ^ 2 = n * ∑ i, y i ^ 2 := by
  rw [quad, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have : ∀ k, (H * Hᵀ) i k = if i = k then n else 0 := fun k => by
    rw [Matrix.mul_apply]; simpa using h2 i k
  simp_rw [this]
  simp [sq]

lemma Had.fl {n : ℕ} (h : Had n) : Fl n n := by
  obtain ⟨H, h1, h2⟩ := h
  refine ⟨H, fun i j => ?_, fun y => (quad_orth H n h2 y).ge⟩
  rcases h1 i j with h | h <;> simp [h]

lemma Had.double {n : ℕ} (h : Had n) : Had (2 * n) := by
  obtain ⟨H, h1, h2⟩ := h
  refine Had.of (ι := Fin n ⊕ Fin n) (by simp [two_mul]) (fromBlocks H H H (-H)) ?_ ?_
  · rintro (i | i) (j | j) <;> simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.neg_apply, neg_inj]
    · exact h1 i j
    · exact h1 i j
    · exact h1 i j
    · rcases h1 i j with h | h <;> simp [h]
  · rintro (i | i) (k | k) <;> simp [Fintype.sum_sum_type, h2] <;> split_ifs <;> ring

lemma had_one : Had 1 := ⟨fun _ _ => 1, by simp, by
  intro i k; simp [Subsingleton.elim i k]⟩

lemma Had.double_pow {n : ℕ} (h : Had n) (a : ℕ) : Had (2 ^ a * n) := by
  induction a with
  | zero => simpa using h
  | succ a ih => rw [pow_succ', mul_assoc]; exact ih.double

section Paley

variable {p : ℕ} [Fact p.Prime]

/-- The quadratic character of `ZMod p`, with real values. -/
noncomputable def chi (x : ZMod p) : ℝ := (quadraticChar (ZMod p) x : ℤ)

lemma ringChar_ne (hp : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]

lemma chi_sum (hp : p ≠ 2) : ∑ x : ZMod p, chi x = 0 := by
  unfold chi
  exact_mod_cast quadraticChar_sum_zero (ringChar_ne hp)

lemma chi_mul (x y : ZMod p) : chi (x * y) = chi x * chi y := by
  unfold chi; rw [map_mul]; push_cast; rfl

lemma chi_zero : chi (0 : ZMod p) = 0 := by simp [chi]

lemma chi_or {x : ZMod p} (hx : x ≠ 0) : chi x = 1 ∨ chi x = -1 := by
  unfold chi
  rcases quadraticChar_dichotomy hx with h | h <;> simp [h]

lemma chi_sq {x : ZMod p} (hx : x ≠ 0) : chi x * chi x = 1 := by
  rcases chi_or hx with h | h <;> simp [h]

lemma chi_abs (x : ZMod p) : |chi x| ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx, chi_zero]
  · rcases chi_or hx with h | h <;> simp [h]

lemma chi_corr (hp : p ≠ 2) {a : ZMod p} (ha : a ≠ 0) :
    ∑ x : ZMod p, chi x * chi (x + a) = -1 := by
  have hj := jacobiSum_nontrivial_inv (quadraticChar_ne_one (ringChar_ne hp))
  rw [(quadraticChar_isQuadratic (ZMod p)).inv, jacobiSum] at hj
  have hj' : ∑ t : ZMod p, chi t * chi (1 - t) = - chi (-1 : ZMod p) := by
    unfold chi; exact_mod_cast hj
  have hna : -a ≠ 0 := neg_ne_zero.mpr ha
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ (-a) hna)]
  have : ∀ t : ZMod p, chi ((Equiv.mulLeft₀ (-a) hna) t) * chi ((Equiv.mulLeft₀ (-a) hna) t + a)
      = chi (-1 : ZMod p) * (chi t * chi (1 - t)) := fun t => by
    have e1 : (Equiv.mulLeft₀ (-a) hna) t = (-1) * a * t := by simp
    have e2 : (-1) * a * t + a = a * (1 - t) := by ring
    rw [e1, e2, chi_mul, chi_mul, chi_mul]
    linear_combination (chi (-1 : ZMod p) * chi t * chi (1 - t)) * chi_sq ha
  simp_rw [this]
  rw [← mul_sum, hj']
  linear_combination -chi_sq (p := p) (x := -1) (by simp)

lemma chi_row (hp : p ≠ 2) (i k : ZMod p) :
    ∑ j, chi (j - i) * chi (j - k) = if i = k then (p : ℝ) - 1 else -1 := by
  rw [← Equiv.sum_comp (Equiv.addRight i)]
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  split_ifs with h
  · subst h
    simp only [add_sub_cancel_right]
    have : ∀ x : ZMod p, chi x * chi x = 1 - if x = 0 then 1 else 0 := fun x => by
      by_cases hx : x = 0
      · simp [hx, chi_zero]
      · simp [hx, chi_sq hx]
    simp_rw [this, sum_sub_distrib]
    simp [ZMod.card]
  · rw [← chi_corr hp (sub_ne_zero.mpr h)]
    exact sum_congr rfl fun x _ => by rw [add_sub_assoc]

lemma chi_rowsum (hp : p ≠ 2) (i : ZMod p) : ∑ j, chi (j - i) = 0 := by
  rw [← chi_sum hp, ← Equiv.sum_comp (Equiv.addRight i)]; simp

lemma chi_neg_one (hp : p ≠ 2) : chi (-1 : ZMod p) = if p % 4 = 1 then 1 else -1 := by
  have h := quadraticChar_neg_one (F := ZMod p) (ringChar_ne hp)
  rw [ZMod.card] at h
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  unfold chi
  split_ifs with h1
  · rw [h, ZMod.χ₄_nat_one_mod_four h1]; simp
  · rw [h, ZMod.χ₄_nat_three_mod_four (by omega)]; simp

/-- Paley's first construction. -/
lemma paley1 (h4 : p % 4 = 3) : Had (p + 1) := by
  have hp : p ≠ 2 := by omega
  have hneg : ∀ x : ZMod p, chi (-x) = - chi x := fun x => by
    rw [← neg_one_mul, chi_mul, chi_neg_one hp, if_neg (by omega)]; ring
  refine Had.of (ι := Option (ZMod p)) (by simp [ZMod.card])
    (fun i j => match i, j with
      | none, _ => 1
      | some _, none => -1
      | some i, some j => chi (j - i) + if j = i then 1 else 0) ?_ ?_
  · rintro (_ | i) (_ | j)
    · simp
    · simp
    · simp
    · by_cases h : j = i
      · simp [h, chi_zero]
      · simpa [h] using chi_or (sub_ne_zero.mpr h)
  · rintro (_ | i) (_ | k)
    · simp [Fintype.sum_option, ZMod.card, add_comm]
    · simp [Fintype.sum_option, sum_add_distrib, chi_rowsum hp]
    · simp [Fintype.sum_option, sum_add_distrib, chi_rowsum hp]
    · simp only [Fintype.sum_option, add_mul, mul_add, sum_add_distrib, chi_row hp, mul_ite,
        ite_mul, mul_one, one_mul, mul_zero, zero_mul, sum_ite_eq', mem_univ, if_true,
        Option.some.injEq]
      have := hneg (i - k)
      rw [neg_sub] at this
      by_cases h : i = k
      · subst h; simp [chi_zero]; ring
      · simp [h, Ne.symm h, this]

/-- Conference matrices from primes `p ≡ 1 mod 4`. -/
lemma conf (h4 : p % 4 = 1) : Fl (p + 1) p := by
  have hp : p ≠ 2 := by omega
  let C : Matrix (Option (ZMod p)) (Option (ZMod p)) ℝ := fun i j => match i, j with
      | none, none => 0
      | none, some _ => 1
      | some _, none => 1
      | some i, some j => chi (j - i)
  refine Fl.of (ι := Option (ZMod p)) (by simp [ZMod.card]) C ?_ fun y =>
    (quad_orth C p ?_ y).ge
  · rintro (_ | i) (_ | j) <;> simp [C, chi_abs]
  · rintro (_ | i) (_ | k)
    · simp [C, Fintype.sum_option, ZMod.card]
    · simp [C, Fintype.sum_option, chi_rowsum hp]
    · simp [C, Fintype.sum_option, chi_rowsum hp]
    · simp only [C, Fintype.sum_option, chi_row hp, Option.some.injEq]
      split_ifs <;> ring

/-- Paley's second construction. -/
lemma paley2 (h4 : p % 4 = 1) : Had (2 * (p + 1)) := by
  have hp : p ≠ 2 := by omega
  have hneg : ∀ x : ZMod p, chi (-x) = chi x := fun x => by
    rw [← neg_one_mul, chi_mul, chi_neg_one hp, if_pos h4]; ring
  let C : Matrix (Option (ZMod p)) (Option (ZMod p)) ℝ := fun i j => match i, j with
      | none, none => 0
      | none, some _ => 1
      | some _, none => 1
      | some i, some j => chi (j - i)
  have hC0 : ∀ i, C i i = 0 := by rintro (_ | i) <;> simp [C, chi_zero]
  have hC1 : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1 := by
    rintro (_ | i) (_ | j) h
    · simp at h
    · simp [C]
    · simp [C]
    · exact chi_or (sub_ne_zero.mpr fun h' => h (by rw [h']))
  have hCs : ∀ i j, C i j = C j i := by
    rintro (_ | i) (_ | j) <;> simp only [C]
    rw [← hneg, neg_sub]
  have hC2 : ∀ i k, ∑ j, C i j * C k j = if i = k then (p : ℝ) else 0 := by
    rintro (_ | i) (_ | k)
    · simp [C, Fintype.sum_option, ZMod.card]
    · simp [C, Fintype.sum_option, chi_rowsum hp]
    · simp [C, Fintype.sum_option, chi_rowsum hp]
    · simp only [C, Fintype.sum_option, chi_row hp, Option.some.injEq]
      split_ifs <;> ring
  let D : Matrix (Option (ZMod p)) (Option (ZMod p)) ℝ := fun i j => if j = i then 1 else 0
  refine Had.of (ι := Option (ZMod p) ⊕ Option (ZMod p)) (by simp [ZMod.card, two_mul])
    (fun i j => match i, j with
      | .inl i, .inl j => C i j + D i j
      | .inl i, .inr j => C i j - D i j
      | .inr i, .inl j => C i j - D i j
      | .inr i, .inr j => -(C i j + D i j)) ?_ ?_
  · rintro (i | i) (j | j) <;> by_cases h : j = i
    all_goals first
      | (subst h; simp [D, hC0]; done)
      | (rcases hC1 i j (Ne.symm h) with h' | h' <;> simp [D, h, h'])
  · have hD : ∀ i k, ∑ j, C i j * D k j = C i k := fun i k => by simp [D]
    have hD' : ∀ i k, ∑ j, D i j * C k j = C i k := fun i k => by simp [D, hCs k i]
    have hD2 : ∀ i k, ∑ j, D i j * D k j = if i = k then 1 else 0 := fun i k => by
      simp [D, eq_comm]
    rintro (i | i) (k | k) <;>
      simp only [Fintype.sum_sum_type, add_mul, mul_add, sub_mul, mul_sub, sum_add_distrib,
        sum_sub_distrib, neg_mul, mul_neg, neg_neg, sum_neg_distrib, hD, hD', hD2, hC2,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false]
    · split_ifs <;> push_cast <;> ring
    · ring
    · ring
    · split_ifs <;> push_cast <;> ring

end Paley

/-- Bordered Hadamard matrices: removing a row and a column and correcting by a rank one matrix. -/
lemma Had.core {n : ℕ} (h : Had (n + 1)) (hn : 39 ≤ n) : Good n (9 / 8 * √n) := by
  obtain ⟨H, h1, h2⟩ := h
  set r := √((n : ℝ) + 1) with hr
  have hn' : (39 : ℝ) ≤ n := by exact_mod_cast hn
  have hr2 : r ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr6 : (63 / 10 : ℝ) ≤ r := by
    by_contra hcon; rw [not_le] at hcon; nlinarith
  set d := H 0 0 with hd
  have hdd : d * d = 1 := by rcases h1 0 0 with h | h <;> rw [hd, h] <;> norm_num
  set t := 1 / (r + 1) with ht
  have ht1 : t * (r + 1) = 1 := by rw [ht]; field_simp
  have htp : 0 < t := by positivity
  let M : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    (d * H i.succ j.succ - t * (H i.succ 0 * H 0 j.succ)) / (1 + t)
  have hab : ∀ i j, |H i j| = 1 := fun i j => by rcases h1 i j with h | h <;> simp [h]
  have hfl : Fl n ((n + 1) / (1 + t) ^ 2) := by
    refine ⟨M, fun i j => ?_, fun y => ?_⟩
    · simp only [M]
      rw [abs_div, abs_of_pos (show (0 : ℝ) < 1 + t by positivity), div_le_one (by positivity)]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, hab, hab, hab, hab, abs_of_pos htp]; simp
    · set u : Fin n → ℝ := fun j => ∑ i, H i.succ j.succ * y i with hu
      set β := ∑ i : Fin n, H i.succ 0 * y i with hβ
      have e1 : ∑ j, u j ^ 2 + β ^ 2 = (n + 1) * ∑ i, y i ^ 2 := by
        have := quad_orth H (n + 1) (by simpa using h2) (Fin.cons 0 y)
        rw [Fin.sum_univ_succ] at this
        simp only [Fin.sum_univ_succ (n := n), Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add]
          at this
        simp only [hu, hβ]
        rw [add_comm]
        simpa using this
      have e2 : ∑ j, u j * H 0 j.succ + β * d = 0 := by
        have : ∀ i : Fin n, ∑ j : Fin n, H i.succ j.succ * H 0 j.succ + H i.succ 0 * d = 0 :=
          fun i => by
            have := h2 i.succ 0
            rw [Fin.sum_univ_succ, if_neg (Fin.succ_ne_zero i)] at this
            linarith
        calc _ = ∑ i, y i * (∑ j : Fin n, H i.succ j.succ * H 0 j.succ + H i.succ 0 * d) := by
              simp only [hu, hβ, sum_mul, mul_add, mul_sum, sum_add_distrib]
              rw [sum_comm]
              congr 1
              · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
              · exact sum_congr rfl fun i _ => by ring
          _ = 0 := by simp [this]
      have e3 : ∑ j : Fin n, H 0 j.succ ^ 2 = n := by
        have : ∀ j : Fin n, H 0 j.succ ^ 2 = 1 := fun j => by
          rw [← sq_abs, hab]; norm_num
        simp [this]
      have e4 : ∀ j, ∑ i, M i j * y i = (d * u j - t * β * H 0 j.succ) / (1 + t) := fun j => by
        simp only [M, hu, hβ, mul_sum, sum_mul]
        rw [← sum_sub_distrib, sum_div]
        exact sum_congr rfl fun i _ => by ring
      have e5 : ∑ j, (d * u j - t * β * H 0 j.succ) ^ 2 = (n + 1) * ∑ i, y i ^ 2 := by
        have : ∀ j, (d * u j - t * β * H 0 j.succ) ^ 2 = u j ^ 2
            - 2 * t * β * d * (u j * H 0 j.succ) + t ^ 2 * β ^ 2 * H 0 j.succ ^ 2 := fun j => by
          linear_combination (u j ^ 2) * hdd
        simp_rw [this, sum_add_distrib, sum_sub_distrib, ← mul_sum]
        rw [e3]
        have hnr : (n : ℝ) = r ^ 2 - 1 := by linarith
        have h9 : -1 + 2 * t + t ^ 2 * n = 0 := by
          rw [hnr]; linear_combination (t * (r - 1) + 1) * ht1
        linear_combination e1 - 2 * t * β * d * e2 + 2 * t * β ^ 2 * hdd + β ^ 2 * h9
      simp_rw [e4, div_pow, ← sum_div]
      rw [e5, div_mul_eq_mul_div]
  refine hfl.good' (by positivity) (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have h10 : (64 : ℝ) * n * (1 + t) ^ 2 ≤ 81 * (n + 1) := by
    have e : 1 + t = (r + 2) / (r + 1) := by rw [ht]; field_simp; ring
    rw [e, div_pow, mul_div_assoc', div_le_iff₀ (by positivity), ← hr2,
      show (n : ℝ) = r ^ 2 - 1 by linarith]
    have h11 : 0 ≤ 17 * r ^ 3 - 111 * r ^ 2 + 256 := by nlinarith [mul_self_nonneg (r - 63/10)]
    nlinarith [mul_nonneg h11 (show 0 ≤ r + 1 by linarith)]
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  nlinarith


/-- The target bound in dimension `n`. -/
def Q (n : ℕ) : Prop := Good n (9 / 8 * √n)

lemma Q.of {n : ℕ} {K : ℝ} (h : Good n K) (hK : K ^ 2 ≤ 81 / 64 * n) : Q n := by
  refine h.mono ?_
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  linarith

lemma Fl.q {n : ℕ} {c : ℝ} (hc : 0 < c) (h : Fl n c) (h1 : 64 * (n : ℝ) ≤ 81 * c) : Q n := by
  refine h.good' hc (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

lemma Had.q {n : ℕ} (hn : 0 < n) (h : Had n) : Q n :=
  h.fl.q (by exact_mod_cast hn) (by have : (0 : ℝ) < n := by exact_mod_cast hn
                                    linarith)

/-- Combination of a flat matrix with a block of small order. -/
lemma Fl.comb {m k : ℕ} {c κ : ℝ} (h : Fl m c) (q : ℝ) (h' : Good k κ) (hc : 0 < c) (hq : 0 ≤ q)
    (h1 : (m : ℝ) ^ 2 ≤ q ^ 2 * c) (h2 : (q + κ) ^ 2 ≤ 81 / 64 * ((m + k : ℕ) : ℝ)) :
    Q (m + k) :=
  Q.of ((h.good' hc hq h1).add h') h2

/-- The main step: a Hadamard matrix of order `m` and a much smaller block. -/
lemma Had.step {m u : ℕ} (h : Had m) (hm : 0 < m) (hu : Q u) (h1 : 20736 * u ≤ 289 * m) :
    Q (m + u) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1' : 20736 * (u : ℝ) ≤ 289 * m := by exact_mod_cast h1
  refine Q.of ((h.fl.good hm').add hu) ?_
  rw [Real.div_sqrt]
  push_cast
  have ha := Real.sq_sqrt hm'.le
  have hb := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) u)
  have ha0 := Real.sqrt_nonneg (m : ℝ)
  have hb0 := Real.sqrt_nonneg (u : ℝ)
  set a := √(m : ℝ)
  set b := √(u : ℝ)
  have hab : b ≤ 17 / 144 * a := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hab ha0]

lemma Had.range {m n : ℕ} (h : Had m) (hm : 0 < m) (hs : ∀ u, 1 ≤ u → u ≤ 15 → Q u)
    (h1 : m ≤ n) (h2 : 20736 * (n - m) ≤ 289 * m) (h3 : n ≤ m + 15) : Q n := by
  rcases h1.eq_or_lt with h0 | h0
  · exact h0 ▸ h.q hm
  · have := h.step hm (hs (n - m) (by omega) (by omega)) h2
    rwa [Nat.add_sub_cancel' h1] at this

/-- From an octave of Hadamard orders without large gaps to all larger dimensions. -/
lemma induct {N : ℕ} (hN : 0 < N) (hsmall : ∀ n, 1 ≤ n → n < N → Q n)
    (hcov : ∀ x, N ≤ x → x < 2 * N →
      ∃ m, 0 < m ∧ Had m ∧ m ≤ x ∧ 20736 * (x + 1 - m) ≤ 289 * m) :
    ∀ n, 1 ≤ n → Q n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hlt : n < N
    · exact hsmall n hn hlt
    · have hex : ∃ a, n < 2 ^ a * (2 * N) := ⟨n, by
        have := Nat.lt_two_pow_self (n := n)
        nlinarith⟩
      classical
      set a := Nat.find hex with ha
      have h1 : n < 2 ^ a * (2 * N) := Nat.find_spec hex
      have h2 : 2 ^ a * N ≤ n := by
        rcases Nat.eq_zero_or_pos a with h0 | h0
        · rw [h0]; omega
        · have := Nat.find_min hex (m := a - 1) (by omega)
          have e : 2 ^ a = 2 ^ (a - 1) * 2 := by rw [← pow_succ]; congr 1; omega
          rw [e]; nlinarith
      have hp : 0 < 2 ^ a := by positivity
      obtain ⟨m, hm0, hm, hmx, hm2⟩ := hcov (n / 2 ^ a)
        ((Nat.le_div_iff_mul_le hp).mpr (by linarith))
        ((Nat.div_lt_iff_lt_mul hp).mpr (by linarith))
      have h3 : 2 ^ a * m ≤ n := by
        have := Nat.mul_div_le n (2 ^ a)
        nlinarith
      have h4 : n < 2 ^ a * (n / 2 ^ a + 1) := by
        have := Nat.lt_mul_div_succ n hp
        simpa using this
      rcases h3.eq_or_lt with h0 | h0
      · rw [← h0]; exact (hm.double_pow a).q (by positivity)
      · have h5 : 20736 * (n - 2 ^ a * m) ≤ 289 * (2 ^ a * m) := by
          have h6 : n - 2 ^ a * m ≤ 2 ^ a * (n / 2 ^ a + 1 - m) := by
            rw [Nat.mul_sub]; omega
          calc _ ≤ 20736 * (2 ^ a * (n / 2 ^ a + 1 - m)) := Nat.mul_le_mul_left _ h6
            _ = 2 ^ a * (20736 * (n / 2 ^ a + 1 - m)) := by ring
            _ ≤ 2 ^ a * (289 * m) := Nat.mul_le_mul_left _ hm2
            _ = _ := by ring
        have h7 : 0 < 2 ^ a * m := by positivity
        have := (hm.double_pow a).step h7 (ih (n - 2 ^ a * m) (by omega) (by omega)) h5
        rwa [Nat.add_sub_cancel' h3] at this

/-! ### Circulant matrices, given by packed integer sequences -/

/-- The `j`-th entry of the integer sequence packed in `w` (12 bits per entry, offset 2048). -/
def ent (w j : ℕ) : ℤ := (((w >>> (12 * j)) &&& 4095 : ℕ) : ℤ) - 2048

/-- `∑ i < n, f i`, by structural recursion. -/
def sumN (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => sumN f n + f n

/-- `∀ i < n, f i`, by structural recursion. -/
def allN (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && allN f n

lemma sumN_eq (f : ℕ → ℤ) (n : ℕ) : sumN f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

lemma allN_iff (f : ℕ → Bool) (n : ℕ) : allN f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allN]
  | succ n ih =>
    simp only [allN, Bool.and_eq_true, ih, Nat.lt_succ_iff_lt_or_eq]
    constructor
    · rintro ⟨h1, h2⟩ i (h | rfl)
      · exact h2 i h
      · exact h1
    · exact fun h => ⟨h n (Or.inr rfl), fun i hi => h i (Or.inl hi)⟩

/-- Periodic autocorrelation. -/
def pc (w m s : ℕ) : ℤ := sumN (fun j => ent w j * ent w ((j + s) % m)) m

section Circ

variable {m : ℕ} [NeZero m]

lemma sum_zmod {R : Type*} [AddCommMonoid R] (g : ℕ → R) :
    ∑ j : ZMod m, g j.val = ∑ i ∈ Finset.range m, g i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  exact Fin.sum_univ_eq_sum_range g (k + 1)

/-- The sequence packed in `w` as a real function on `ZMod m`. -/
noncomputable def sq' (w : ℕ) (x : ZMod m) : ℝ := (ent w x.val : ℝ)

lemma pc_eq (w : ℕ) (s : ZMod m) :
    ∑ j : ZMod m, sq' w j * sq' w (j + s) = (pc w m s.val : ℝ) := by
  rw [pc, sumN_eq, ← sum_zmod]
  push_cast
  exact sum_congr rfl fun j _ => by simp [sq', ZMod.val_add]

lemma corr_eq (a : ZMod m → ℝ) (i k : ZMod m) :
    ∑ j, a (j - i) * a (j - k) = ∑ j, a j * a (j + (i - k)) := by
  rw [← Equiv.sum_comp (Equiv.addRight i)]
  exact sum_congr rfl fun j _ => by simp [add_sub_assoc]

lemma corr_eq' (a : ZMod m → ℝ) (i k : ZMod m) :
    ∑ j, a (i - j) * a (k - j) = ∑ j, a j * a (j + (i - k)) := by
  rw [← Equiv.sum_comp (Equiv.subLeft k)]
  refine sum_congr rfl fun j _ => ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  rw [mul_comm]; congr 2; ring

/-- One circulant. -/
lemma circ1 (w : ℕ) (A : ℕ) (c : ℕ) (hA : 0 < A)
    (h1 : allN (fun j => decide (|ent w j| ≤ (A : ℤ))) m = true)
    (h2 : (c : ℤ) + sumN (fun s => |pc w m s|) m ≤ 2 * pc w m 0) :
    Fl m ((c : ℝ) / (A : ℝ) ^ 2) := by
  rw [allN_iff] at h1
  let M : Matrix (ZMod m) (ZMod m) ℝ := Matrix.of fun i j => sq' w (j - i)
  refine Fl.of_dom (ι := ZMod m) (ZMod.card m) (by exact_mod_cast hA) M (fun i j => ?_) fun i => ?_
  · have := h1 _ (ZMod.val_lt (j - i))
    rw [decide_eq_true_eq] at this
    simp only [M, Matrix.of_apply, sq']; exact_mod_cast this
  · have hG : ∀ k, (M * Mᵀ) i k = (pc w m (i - k).val : ℝ) := fun k => by
      rw [Matrix.mul_apply, ← pc_eq, ← corr_eq]; rfl
    simp_rw [hG]
    rw [sum_erase_eq_sub (mem_univ i)]
    have e : ∑ k : ZMod m, |(pc w m (i - k).val : ℝ)| = ∑ s : ZMod m, |(pc w m s.val : ℝ)| :=
      Equiv.sum_comp (Equiv.subLeft i) (fun s : ZMod m => |(pc w m s.val : ℝ)|)
    rw [e, sum_zmod (fun s => |(pc w m s : ℝ)|)]
    rw [sumN_eq] at h2
    have h2' : (c : ℝ) + ∑ s ∈ Finset.range m, |(pc w m s : ℝ)| ≤ 2 * pc w m 0 := by
      exact_mod_cast h2
    simp only [sub_self, ZMod.val_zero]
    linarith [le_abs_self (pc w m 0 : ℝ)]

/-- Two circulants. -/
lemma circ2 (w v : ℕ) (A : ℕ) (c : ℕ) (hA : 0 < A)
    (h1 : allN (fun j => decide (|ent w j| ≤ (A : ℤ)) && decide (|ent v j| ≤ (A : ℤ))) m = true)
    (h2 : (c : ℤ) + sumN (fun s => |pc w m s + pc v m s|) m ≤ 2 * (pc w m 0 + pc v m 0)) :
    Fl (2 * m) ((c : ℝ) / (A : ℝ) ^ 2) := by
  rw [allN_iff] at h1
  have b1 : ∀ x : ZMod m, |sq' w x| ≤ A := fun x => by
    have := h1 _ (ZMod.val_lt x)
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this
    unfold sq'; exact_mod_cast this.1
  have b2 : ∀ x : ZMod m, |sq' v x| ≤ A := fun x => by
    have := h1 _ (ZMod.val_lt x)
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this
    unfold sq'; exact_mod_cast this.2
  let M : Matrix (ZMod m ⊕ ZMod m) (ZMod m ⊕ ZMod m) ℝ :=
    fromBlocks (Matrix.of fun i j => sq' w (j - i)) (Matrix.of fun i j => sq' v (j - i))
      (Matrix.of fun i j => -sq' v (i - j)) (Matrix.of fun i j => sq' w (i - j))
  have g11 : ∀ i k, (M * Mᵀ) (.inl i) (.inl k) = ((pc w m (i - k).val + pc v m (i - k).val : ℤ) : ℝ) := by
    intro i k
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [M, transpose_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.of_apply]
    rw [corr_eq, corr_eq, pc_eq, pc_eq]; push_cast; rfl
  have g22 : ∀ i k, (M * Mᵀ) (.inr i) (.inr k) = ((pc w m (i - k).val + pc v m (i - k).val : ℤ) : ℝ) := by
    intro i k
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [M, transpose_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.of_apply, neg_mul_neg]
    rw [corr_eq', corr_eq', pc_eq, pc_eq]; push_cast; ring
  have g12 : ∀ i k, (M * Mᵀ) (.inl i) (.inr k) = 0 := by
    intro i k
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [M, transpose_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.of_apply, mul_neg, sum_neg_distrib]
    rw [neg_add_eq_zero, ← Equiv.sum_comp (Equiv.subLeft (i + k))]
    refine sum_congr rfl fun j _ => ?_
    simp only [Equiv.subLeft_apply]
    rw [mul_comm]; congr 2 <;> ring
  have g21 : ∀ i k, (M * Mᵀ) (.inr i) (.inl k) = 0 := by
    intro i k
    have : (M * Mᵀ)ᵀ = M * Mᵀ := by simp
    rw [← this, transpose_apply, g12]
  have e : ∀ i : ZMod m, ∑ k : ZMod m, |((pc w m (i - k).val + pc v m (i - k).val : ℤ) : ℝ)|
      = ∑ s ∈ Finset.range m, |((pc w m s + pc v m s : ℤ) : ℝ)| := fun i => by
    rw [← sum_zmod (fun s => |((pc w m s + pc v m s : ℤ) : ℝ)|)]
    exact Equiv.sum_comp (Equiv.subLeft i)
      (fun s : ZMod m => |((pc w m s.val + pc v m s.val : ℤ) : ℝ)|)
  rw [sumN_eq] at h2
  have h2' : (c : ℝ) + ∑ s ∈ Finset.range m, |((pc w m s + pc v m s : ℤ) : ℝ)|
      ≤ 2 * ((pc w m 0 + pc v m 0 : ℤ) : ℝ) := by exact_mod_cast h2
  refine Fl.of_dom (ι := ZMod m ⊕ ZMod m) (by simp [ZMod.card, two_mul]) (by exact_mod_cast hA)
    M ?_ ?_
  · rintro (i | i) (j | j) <;> simp only [M, abs_neg, b1, b2, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.of_apply]
  · rintro (i | i) <;> rw [sum_erase_eq_sub (mem_univ _), Fintype.sum_sum_type]
    · simp only [g11, g12, abs_zero, sum_const_zero, add_zero, e, sub_self, ZMod.val_zero]
      linarith [le_abs_self ((pc w m 0 + pc v m 0 : ℤ) : ℝ)]
    · simp only [g22, g21, abs_zero, sum_const_zero, zero_add, e, sub_self, ZMod.val_zero]
      linarith [le_abs_self ((pc w m 0 + pc v m 0 : ℤ) : ℝ)]

/-- Williamson's construction: four symmetric sequences with entries `±1`. -/
lemma williamson (w : Fin 4 → ℕ)
    (h1 : ∀ p, allN (fun j => (decide (ent (w p) j = 1) || decide (ent (w p) j = -1)) &&
      decide (ent (w p) ((m - j) % m) = ent (w p) j)) m = true)
    (h2 : allN (fun s => decide (pc (w 0) m s + pc (w 1) m s + pc (w 2) m s + pc (w 3) m s
      = if s = 0 then 4 * (m : ℤ) else 0)) m = true) : Had (4 * m) := by
  simp only [allN_iff, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h1 h2
  let a : Fin 4 → ZMod m → ℝ := fun p => sq' (w p)
  have ha : ∀ p x, a p x = 1 ∨ a p x = -1 := fun p x => by
    rcases (h1 p _ (ZMod.val_lt x)).1 with h | h <;> simp [a, sq', h]
  have hs : ∀ p x, a p (-x) = a p x := fun p x => by
    have := (h1 p _ (ZMod.val_lt x)).2
    simp only [a, sq']
    rw [ZMod.neg_val']; exact_mod_cast this
  have hc : ∀ p q i k, ∑ j, a p (j - i) * a q (j - k) = ∑ j, a q (j - i) * a p (j - k) := by
    intro p q i k
    rw [← Equiv.sum_comp (Equiv.subLeft (i + k))]
    refine sum_congr rfl fun j _ => ?_
    simp only [Equiv.subLeft_apply]
    rw [show i + k - j - i = -(j - k) by ring, show i + k - j - k = -(j - i) by ring, hs, hs,
      mul_comm]
  have hP : ∀ i k, ∑ j, a 0 (j - i) * a 0 (j - k) + ∑ j, a 1 (j - i) * a 1 (j - k)
      + ∑ j, a 2 (j - i) * a 2 (j - k) + ∑ j, a 3 (j - i) * a 3 (j - k)
      = if i = k then 4 * (m : ℝ) else 0 := by
    intro i k
    simp only [a, corr_eq, pc_eq]
    have := h2 _ (ZMod.val_lt (i - k))
    simp only [ZMod.val_eq_zero, sub_eq_zero] at this
    exact_mod_cast this
  let S : Fin 4 → Fin 4 → ZMod m → ℝ := fun p q x =>
    !![a 0 x, a 1 x, a 2 x, a 3 x; -a 1 x, a 0 x, -a 3 x, a 2 x;
       -a 2 x, a 3 x, a 0 x, -a 1 x; -a 3 x, -a 2 x, a 1 x, a 0 x] p q
  refine Had.of (ι := Fin 4 × ZMod m) (by simp [ZMod.card])
    (fun i j => S i.1 j.1 (j.2 - i.2)) ?_ ?_
  · rintro ⟨p, i⟩ ⟨q, j⟩
    fin_cases p <;> fin_cases q <;> simp only [S] <;> simp [neg_eq_iff_eq_neg, ha, or_comm]
  · rintro ⟨p, i⟩ ⟨q, k⟩
    have h3 := hP i k
    rw [Fintype.sum_prod_type, Fin.sum_univ_four]
    fin_cases p <;> fin_cases q <;> simp [S] <;> first
      | linarith [hc 0 1 i k, hc 0 2 i k, hc 0 3 i k, hc 1 2 i k, hc 1 3 i k, hc 2 3 i k]
      | (rw [← h3]; ring)

end Circ

/-- A general integer matrix, given by packed rows. -/
lemma dense {n : ℕ} (w : List ℕ) (A : ℕ) (c : ℕ) (hA : 0 < A)
    (h1 : allN (fun i => allN (fun j => decide (|ent (w.getD i 0) j| ≤ (A : ℤ))) n) n = true)
    (h2 : allN (fun i => decide ((c : ℤ) + sumN (fun k =>
      |sumN (fun j => ent (w.getD i 0) j * ent (w.getD k 0) j) n|) n
        ≤ 2 * sumN (fun j => ent (w.getD i 0) j * ent (w.getD i 0) j) n)) n = true) :
    Fl n ((c : ℝ) / (A : ℝ) ^ 2) := by
  simp only [allN_iff, decide_eq_true_eq, sumN_eq] at h1 h2
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (ent (w.getD i 0) j : ℝ)
  refine Fl.of_dom (ι := Fin n) (by simp) (by exact_mod_cast hA) M (fun i j => ?_) fun i => ?_
  · simp only [M, Matrix.of_apply]; exact_mod_cast h1 i i.2 j j.2
  · have hG : ∀ k : Fin n, (M * Mᵀ) i k
        = ((∑ j ∈ Finset.range n, ent (w.getD i 0) j * ent (w.getD k 0) j : ℤ) : ℝ) := fun k => by
      rw [Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range
        (fun j => ent (w.getD i 0) j * ent (w.getD k 0) j)]
      push_cast; rfl
    simp_rw [hG]
    rw [sum_erase_eq_sub (mem_univ i)]
    rw [Fin.sum_univ_eq_sum_range
      (fun k => |((∑ j ∈ Finset.range n, ent (w.getD i 0) j * ent (w.getD k 0) j : ℤ) : ℝ)|)]
    have h3 := h2 i i.2
    have h3' : (c : ℝ) + ∑ k ∈ Finset.range n,
        |((∑ j ∈ Finset.range n, ent (w.getD i 0) j * ent (w.getD k 0) j : ℤ) : ℝ)|
        ≤ 2 * ((∑ j ∈ Finset.range n, ent (w.getD i 0) j * ent (w.getD i 0) j : ℤ) : ℝ) := by
      exact_mod_cast h3
    linarith [le_abs_self
      ((∑ j ∈ Finset.range n, ent (w.getD i 0) j * ent (w.getD i 0) j : ℤ) : ℝ)]

/-! ### Small dimensions: maximum over all sign vectors -/

/-- `tree K p cs`: every signed sum `p ± c₁ ± c₂ ...` has `ℓ₁`-norm at most `K`. -/
def tree (K : ℕ) : List ℤ → List (List ℤ) → Bool
  | p, [] => Nat.ble (p.foldr (fun x s => x.natAbs + s) 0) K
  | p, c :: cs => tree K (List.zipWith (· + ·) p c) cs && tree K (List.zipWith (· - ·) p c) cs

/-- A list of integers as a real vector. -/
noncomputable def vec (n : ℕ) (l : List ℤ) (i : Fin n) : ℝ := (l.getD i 0 : ℤ)

lemma foldr_eq (l : List ℤ) :
    ((l.foldr (fun x s => x.natAbs + s) 0 : ℕ) : ℝ) = ∑ i : Fin l.length, |vec l.length l i| := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.foldr_cons]
    push_cast
    rw [ih, List.length_cons, Fin.sum_univ_succ]
    simp [vec, Nat.cast_natAbs]

lemma tree_sound {n : ℕ} {K : ℕ} : ∀ (cs : List (List ℤ)) (p : List ℤ), p.length = n →
    (∀ c ∈ cs, c.length = n) → tree K p cs = true →
    ∀ v : ℕ → ℝ, (∀ j, |v j| ≤ 1) →
      ∑ i, |vec n p i + ∑ j ∈ Finset.range cs.length, v j * vec n (cs.getD j []) i| ≤ K
  | [], p, hp, _, h, v, _ => by
    subst hp
    simp only [tree, Nat.ble_eq] at h
    simp only [List.length_nil, range_zero, sum_empty, add_zero]
    rw [← foldr_eq]; exact_mod_cast h
  | c :: cs, p, hp, hc, h, v, hv => by
    rw [tree, Bool.and_eq_true] at h
    have hcl : c.length = n := hc c (by simp)
    have hcs : ∀ d ∈ cs, d.length = n := fun d hd => hc d (by simp [hd])
    have i1 := tree_sound cs _ (by simp [hp, hcl]) hcs h.1 (fun j => v (j + 1)) fun j => hv _
    have i2 := tree_sound cs _ (by simp [hp, hcl]) hcs h.2 (fun j => v (j + 1)) fun j => hv _
    have e1 : ∀ i, vec n (List.zipWith (· + ·) p c) i = vec n p i + vec n c i := fun i => by
      have a1 : (i : ℕ) < p.length := by rw [hp]; exact i.2
      have a2 : (i : ℕ) < c.length := by rw [hcl]; exact i.2
      simp [vec, List.getD_eq_getElem?_getD, List.getElem?_zipWith, a1, a2]
    have e2 : ∀ i, vec n (List.zipWith (· - ·) p c) i = vec n p i - vec n c i := fun i => by
      have a1 : (i : ℕ) < p.length := by rw [hp]; exact i.2
      have a2 : (i : ℕ) < c.length := by rw [hcl]; exact i.2
      simp [vec, List.getD_eq_getElem?_getD, List.getElem?_zipWith, a1, a2]
    simp_rw [e1] at i1
    simp_rw [e2] at i2
    have h0 := abs_le.mp (hv 0)
    set t := v 0
    set W : Fin n → ℝ := fun i =>
      ∑ j ∈ Finset.range cs.length, v (j + 1) * vec n (cs.getD j []) i with hW
    have e3 : ∀ i, vec n p i + ∑ j ∈ Finset.range (c :: cs).length, v j * vec n ((c :: cs).getD j []) i
        = (1 + t) / 2 * (vec n p i + vec n c i + W i)
          + (1 - t) / 2 * (vec n p i - vec n c i + W i) := fun i => by
      rw [List.length_cons, sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero, hW, t]
      ring
    simp_rw [e3]
    calc _ ≤ ∑ i, ((1 + t) / 2 * |vec n p i + vec n c i + W i|
          + (1 - t) / 2 * |vec n p i - vec n c i + W i|) := by
          refine sum_le_sum fun i _ => (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (1 + t) / 2 by linarith),
            abs_of_nonneg (show 0 ≤ (1 - t) / 2 by linarith)]
      _ = (1 + t) / 2 * ∑ i, |vec n p i + vec n c i + W i|
          + (1 - t) / 2 * ∑ i, |vec n p i - vec n c i + W i| := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ (1 + t) / 2 * K + (1 - t) / 2 * K :=
          add_le_add (mul_le_mul_of_nonneg_left i1 (by linarith))
            (mul_le_mul_of_nonneg_left i2 (by linarith))
      _ = K := by ring

/-- By symmetry the first sign may be fixed. -/
lemma tree_sound' {n : ℕ} {K : ℕ} (c : List ℤ) (cs : List (List ℤ)) (hc : c.length = n)
    (hcs : ∀ d ∈ cs, d.length = n) (h : tree K c cs = true) (v : ℕ → ℝ) (hv : ∀ j, |v j| ≤ 1) :
    ∑ i, |∑ j ∈ Finset.range (cs.length + 1), v j * vec n ((c :: cs).getD j []) i| ≤ K := by
  have i1 := tree_sound cs c hc hcs h (fun j => v (j + 1)) fun j => hv _
  have i2 := tree_sound cs c hc hcs h (fun j => -v (j + 1)) fun j => by rw [abs_neg]; exact hv _
  have h0 := abs_le.mp (hv 0)
  simp only [neg_mul, sum_neg_distrib] at i2
  set t := v 0
  set W : Fin n → ℝ := fun i =>
    ∑ j ∈ Finset.range cs.length, v (j + 1) * vec n (cs.getD j []) i with hW
  have e3 : ∀ i, ∑ j ∈ Finset.range (cs.length + 1), v j * vec n ((c :: cs).getD j []) i
      = (1 + t) / 2 * (vec n c i + W i) - (1 - t) / 2 * (vec n c i + -W i) := fun i => by
    rw [sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, hW, t]
    ring
  simp_rw [e3]
  calc _ ≤ ∑ i, ((1 + t) / 2 * |vec n c i + W i| + (1 - t) / 2 * |vec n c i + -W i|) := by
        refine sum_le_sum fun i _ => (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (1 + t) / 2 by linarith),
          abs_of_nonneg (show 0 ≤ (1 - t) / 2 by linarith)]
    _ = (1 + t) / 2 * ∑ i, |vec n c i + W i| + (1 - t) / 2 * ∑ i, |vec n c i + -W i| := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ (1 + t) / 2 * K + (1 - t) / 2 * K :=
        add_le_add (mul_le_mul_of_nonneg_left i1 (by linarith))
          (mul_le_mul_of_nonneg_left i2 (by linarith))
    _ = K := by ring

/-- Certificate for one small dimension: `A` (rows) has entries at most `a`, `A B = D`, where the
columns of `B` are `c :: cs`, and all signed sums of the columns of `B` have `ℓ₁`-norm `≤ K`. -/
lemma small {n : ℕ} (A : List (List ℤ)) (c : List ℤ) (cs : List (List ℤ)) (a D K : ℕ)
    (ha : 0 < a) (hD : 0 < D) (hn : cs.length + 1 = n) (hc : c.length = n)
    (hcs : ∀ d ∈ cs, d.length = n)
    (h1 : ∀ i j : Fin n, |(A.getD i []).getD j 0| ≤ (a : ℤ))
    (h2 : ∀ i j : Fin n, ∑ k : Fin n, (A.getD i []).getD k 0 * (((c :: cs).getD j []).getD k 0)
      = if i = j then (D : ℤ) else 0)
    (h3 : tree K c cs = true) : Good n ((a : ℝ) * K / D) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨Matrix.of fun i j => ((A.getD i []).getD j 0 : ℤ) / (a : ℝ),
    Matrix.of fun i j => (a : ℝ) / D * vec n ((c :: cs).getD j []) i, ?_, fun i j => ?_, fun v hv => ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have : (∑ k : Fin n, (((A.getD i []).getD k 0 : ℤ) : ℝ) * (((c :: cs).getD j []).getD k 0 : ℤ))
        = if i = j then (D : ℝ) else 0 := by exact_mod_cast h2 i j
    calc _ = (∑ k : Fin n, (((A.getD i []).getD k 0 : ℤ) : ℝ)
          * (((c :: cs).getD j []).getD k 0 : ℤ)) / D := by
          rw [sum_div]
          refine sum_congr rfl fun k _ => ?_
          simp only [vec, Matrix.of_apply]; field_simp
      _ = _ := by rw [this]; split_ifs <;> simp [hD'.ne']
  · rw [Matrix.of_apply, abs_div, abs_of_pos ha', div_le_one ha']; exact_mod_cast h1 i j
  · have := tree_sound' c cs hc hcs h3 (fun j => if h : j < n then v ⟨j, h⟩ else 0) (fun j => by
      by_cases h : j < n <;> simp [h, hv])
    rw [hn] at this
    have e : ∀ i, ((Matrix.of fun i j => (a : ℝ) / D * vec n ((c :: cs).getD j []) i :
        Matrix (Fin n) (Fin n) ℝ) *ᵥ v) i = a / D * ∑ j ∈ Finset.range n,
          (if h : j < n then v ⟨j, h⟩ else 0) * vec n ((c :: cs).getD j []) i := fun i => by
      rw [← Fin.sum_univ_eq_sum_range
        (fun j => (if h : j < n then v ⟨j, h⟩ else 0) * vec n ((c :: cs).getD j []) i), mul_sum]
      rw [Matrix.mulVec, dotProduct]
      refine sum_congr rfl fun j _ => ?_
      simp; ring
    simp_rw [e, abs_mul, ← mul_sum, abs_of_pos (div_pos ha' hD')]
    calc _ ≤ (a : ℝ) / D * K := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring


set_option maxRecDepth 100000 in
lemma s2 : Good 2 ((1 : ℕ) * (2 : ℕ) / (2 : ℕ)) :=
  small [[1, 1], [1, -1]]
    [1, 1]
    [[1, -1]]
    1 2 2 (by decide) (by decide) rfl rfl (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

set_option maxRecDepth 100000 in
lemma s3 : Good 3 ((3 : ℕ) * (12 : ℕ) / (20 : ℕ)) :=
  small [[3, -1, 3], [3, 3, -1], [-1, 3, 3]]
    [3, -2, 3]
    [[3, 3, -2], [-2, 3, 3]]
    3 20 12 (by decide) (by decide) rfl rfl (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

set_option maxRecDepth 100000 in
lemma s5 : Good 5 ((1 : ℕ) * (14 : ℕ) / (6 : ℕ)) :=
  small [[1, -1, 1, 1, 1], [1, 1, -1, 1, 1], [1, 1, 1, -1, 1], [1, 1, 1, 1, -1], [-1, 1, 1, 1, 1]]
    [1, -2, 1, 1, 1]
    [[1, 1, -2, 1, 1], [1, 1, 1, -2, 1], [1, 1, 1, 1, -2], [-2, 1, 1, 1, 1]]
    1 6 14 (by decide) (by decide) rfl rfl (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

set_option maxRecDepth 100000 in
lemma s6 : Good 6 ((1 : ℕ) * (12 : ℕ) / (5 : ℕ)) :=
  small [[-1, 1, 0, 1, -1, -1], [-1, -1, 1, 0, 1, -1], [1, -1, -1, 1, 0, -1], [0, 1, -1, -1, 1, -1], [1, 0, 1, -1, -1, -1], [-1, -1, -1, -1, -1, 0]]
    [-1, 1, 0, 1, -1, -1]
    [[-1, -1, 1, 0, 1, -1], [1, -1, -1, 1, 0, -1], [0, 1, -1, -1, 1, -1], [1, 0, 1, -1, -1, -1], [-1, -1, -1, -1, -1, 0]]
    1 5 12 (by decide) (by decide) rfl rfl (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

set_option maxRecDepth 100000 in
lemma s7 : Good 7 ((1 : ℕ) * (52 : ℕ) / (20 : ℕ)) :=
  small [[0, 1, -1, -1, 1, 1, -1], [1, 0, 1, -1, -1, 1, -1], [-1, 1, 0, 1, -1, 1, -1], [-1, -1, 1, 0, 1, 1, -1], [1, -1, -1, 1, 0, 1, -1], [1, 1, 1, 1, 1, 1, 1], [-1, -1, -1, -1, -1, 1, 1]]
    [0, 4, -4, -4, 4, 2, -2]
    [[4, 0, 4, -4, -4, 2, -2], [-4, 4, 0, 4, -4, 2, -2], [-4, -4, 4, 0, 4, 2, -2], [4, -4, -4, 4, 0, 2, -2], [2, 2, 2, 2, 2, 5, 5], [-2, -2, -2, -2, -2, 5, 5]]
    1 20 52 (by decide) (by decide) rfl rfl (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

set_option maxRecDepth 100000 in
lemma s9 : Good 9 ((1 : ℕ) * (72 : ℕ) / (24 : ℕ)) :=
  small [[1, -1, -1, -1, 1, -1, 1, 1, -1], [-1, 1, -1, -1, 1, 1, -1, 1, -1], [-1, -1, 1, -1, 1, 1, 1, -1, -1], [-1, -1, -1, 1, -1, 1, 1, 1, -1], [1, -1, 1, 1, 1, 1, -1, 1, 0], [1, 1, -1, 1, 1, 1, 1, -1, 0], [1, 1, 1, -1, -1, 1, 1, 1, 0], [-1, 1, 1, 1, 1, -1, 1, 1, 0], [1, 1, 1, 1, -1, -1, -1, -1, -1]]
    [4, -2, -2, -2, 2, -4, 2, 2, -4]
    [[-2, 4, -2, -2, 2, 2, -4, 2, -4], [-2, -2, 4, -2, 2, 2, 2, -4, -4], [-2, -2, -2, 4, -4, 2, 2, 2, -4], [3, -3, 3, 3, 3, 3, -3, 3, 0], [3, 3, -3, 3, 3, 3, 3, -3, 0], [3, 3, 3, -3, -3, 3, 3, 3, 0], [-3, 3, 3, 3, 3, -3, 3, 3, 0], [2, 2, 2, 2, -2, -2, -2, -2, -8]]
    1 24 72 (by decide) (by decide) rfl rfl (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

set_option maxRecDepth 100000 in
lemma s10 : Good 10 ((1 : ℕ) * (36 : ℕ) / (12 : ℕ)) :=
  small [[1, 1, 1, 1, -1, -1, 1, 1, 1, 1], [-1, 1, 1, 1, 1, 1, -1, 1, 1, 1], [1, -1, 1, 1, 1, 1, 1, -1, 1, 1], [1, 1, -1, 1, 1, 1, 1, 1, -1, 1], [1, 1, 1, -1, 1, 1, 1, 1, 1, -1], [-1, 1, 1, 1, 1, -1, 1, -1, -1, -1], [1, -1, 1, 1, 1, -1, -1, 1, -1, -1], [1, 1, -1, 1, 1, -1, -1, -1, 1, -1], [1, 1, 1, -1, 1, -1, -1, -1, -1, 1], [1, 1, 1, 1, -1, 1, -1, -1, -1, -1]]
    [1, 1, 1, 1, -2, -2, 1, 1, 1, 1]
    [[-2, 1, 1, 1, 1, 1, -2, 1, 1, 1], [1, -2, 1, 1, 1, 1, 1, -2, 1, 1], [1, 1, -2, 1, 1, 1, 1, 1, -2, 1], [1, 1, 1, -2, 1, 1, 1, 1, 1, -2], [-2, 1, 1, 1, 1, -1, 2, -1, -1, -1], [1, -2, 1, 1, 1, -1, -1, 2, -1, -1], [1, 1, -2, 1, 1, -1, -1, -1, 2, -1], [1, 1, 1, -2, 1, -1, -1, -1, -1, 2], [1, 1, 1, 1, -2, 2, -1, -1, -1, -1]]
    1 12 36 (by decide) (by decide) rfl rfl (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

set_option maxRecDepth 100000 in
lemma s11 : Good 11 ((1 : ℕ) * (208 : ℕ) / (60 : ℕ)) :=
  small [[1, -1, 0, -1, 1, -1, 1, -1, -1, -1, -1], [1, 1, -1, 0, -1, -1, -1, 1, -1, -1, -1], [-1, 1, 1, -1, 0, -1, -1, -1, 1, -1, -1], [0, -1, 1, 1, -1, -1, -1, -1, -1, 1, -1], [-1, 0, -1, 1, 1, 1, -1, -1, -1, -1, -1], [0, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1], [-1, 0, -1, 1, 1, -1, 1, 1, 1, 1, -1], [1, -1, 0, -1, 1, 1, -1, 1, 1, 1, -1], [1, 1, -1, 0, -1, 1, 1, -1, 1, 1, -1], [-1, 1, 1, -1, 0, 1, 1, 1, -1, 1, -1], [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]]
    [6, -6, 0, -6, 6, -5, 10, -5, -5, -5, -6]
    [[6, 6, -6, 0, -6, -5, -5, 10, -5, -5, -6], [-6, 6, 6, -6, 0, -5, -5, -5, 10, -5, -6], [0, -6, 6, 6, -6, -5, -5, -5, -5, 10, -6], [-6, 0, -6, 6, 6, 10, -5, -5, -5, -5, -6], [0, -6, 6, 6, -6, 5, 5, 5, 5, -10, -6], [-6, 0, -6, 6, 6, -10, 5, 5, 5, 5, -6], [6, -6, 0, -6, 6, 5, -10, 5, 5, 5, -6], [6, 6, -6, 0, -6, 5, 5, -10, 5, 5, -6], [-6, 6, 6, -6, 0, 5, 5, 5, -10, 5, -6], [12, 12, 12, 12, 12, 0, 0, 0, 0, 0, 0]]
    1 60 208 (by decide) (by decide) rfl rfl (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

set_option maxRecDepth 100000 in
lemma s13 : Good 13 ((1 : ℕ) * (102 : ℕ) / (30 : ℕ)) :=
  small [[1, 1, 1, -1, 1, 1, 1, 1, 1, -1, 1, -1, -1], [-1, 1, 1, 1, -1, 1, 1, 1, 1, 1, -1, 1, -1], [-1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1, -1, 1], [1, -1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1, -1], [-1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1], [1, -1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, 1], [1, 1, -1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1], [1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, 1, 1], [1, 1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, 1], [1, 1, 1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1], [-1, 1, 1, 1, 1, 1, -1, 1, -1, -1, 1, 1, 1], [1, -1, 1, 1, 1, 1, 1, -1, 1, -1, -1, 1, 1], [1, 1, -1, 1, 1, 1, 1, 1, -1, 1, -1, -1, 1]]
    [2, 2, 2, -3, 2, 2, 2, 2, 2, -3, 2, -3, -3]
    [[-3, 2, 2, 2, -3, 2, 2, 2, 2, 2, -3, 2, -3], [-3, -3, 2, 2, 2, -3, 2, 2, 2, 2, 2, -3, 2], [2, -3, -3, 2, 2, 2, -3, 2, 2, 2, 2, 2, -3], [-3, 2, -3, -3, 2, 2, 2, -3, 2, 2, 2, 2, 2], [2, -3, 2, -3, -3, 2, 2, 2, -3, 2, 2, 2, 2], [2, 2, -3, 2, -3, -3, 2, 2, 2, -3, 2, 2, 2], [2, 2, 2, -3, 2, -3, -3, 2, 2, 2, -3, 2, 2], [2, 2, 2, 2, -3, 2, -3, -3, 2, 2, 2, -3, 2], [2, 2, 2, 2, 2, -3, 2, -3, -3, 2, 2, 2, -3], [-3, 2, 2, 2, 2, 2, -3, 2, -3, -3, 2, 2, 2], [2, -3, 2, 2, 2, 2, 2, -3, 2, -3, -3, 2, 2], [2, 2, -3, 2, 2, 2, 2, 2, -3, 2, -3, -3, 2]]
    1 30 102 (by decide) (by decide) rfl rfl (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

set_option maxRecDepth 100000 in
lemma s15 : Good 15 ((1 : ℕ) * (212 : ℕ) / (52 : ℕ)) :=
  small [[1, 1, -1, -1, -1, -1, 1, 1, -1, 1, 0, 1, -1, -1, 1], [-1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1, 0, 1, -1, 1], [1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1, 0, -1, 1], [0, 1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1, -1, 1], [1, 0, 1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, -1, 1], [-1, 1, 0, 1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1], [1, -1, 1, 0, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, 1], [1, 1, -1, 1, 0, 1, -1, 1, 1, -1, -1, -1, -1, -1, 1], [-1, 1, 1, -1, 1, 0, 1, -1, 1, 1, -1, -1, -1, -1, 1], [-1, -1, 1, 1, -1, 1, 0, 1, -1, 1, 1, -1, -1, -1, 1], [-1, -1, -1, 1, 1, -1, 1, 0, 1, -1, 1, 1, -1, -1, 1], [-1, -1, -1, -1, 1, 1, -1, 1, 0, 1, -1, 1, 1, -1, 1], [1, -1, -1, -1, -1, 1, 1, -1, 1, 0, 1, -1, 1, -1, 1], [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [-1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 1, 1]]
    [4, 4, -4, -4, -4, -4, 4, 4, -4, 4, 0, 4, -4, -2, 2]
    [[-4, 4, 4, -4, -4, -4, -4, 4, 4, -4, 4, 0, 4, -2, 2], [4, -4, 4, 4, -4, -4, -4, -4, 4, 4, -4, 4, 0, -2, 2], [0, 4, -4, 4, 4, -4, -4, -4, -4, 4, 4, -4, 4, -2, 2], [4, 0, 4, -4, 4, 4, -4, -4, -4, -4, 4, 4, -4, -2, 2], [-4, 4, 0, 4, -4, 4, 4, -4, -4, -4, -4, 4, 4, -2, 2], [4, -4, 4, 0, 4, -4, 4, 4, -4, -4, -4, -4, 4, -2, 2], [4, 4, -4, 4, 0, 4, -4, 4, 4, -4, -4, -4, -4, -2, 2], [-4, 4, 4, -4, 4, 0, 4, -4, 4, 4, -4, -4, -4, -2, 2], [-4, -4, 4, 4, -4, 4, 0, 4, -4, 4, 4, -4, -4, -2, 2], [-4, -4, -4, 4, 4, -4, 4, 0, 4, -4, 4, 4, -4, -2, 2], [-4, -4, -4, -4, 4, 4, -4, 4, 0, 4, -4, 4, 4, -2, 2], [4, -4, -4, -4, -4, 4, 4, -4, 4, 0, 4, -4, 4, -2, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 13], [-2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, -2, 13, 13]]
    1 52 212 (by decide) (by decide) rfl rfl (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

set_option maxRecDepth 100000 in
lemma s17 : Good 17 ((1 : ℕ) * (168 : ℕ) / (40 : ℕ)) :=
  small [[-1, 1, -1, -1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, 1], [1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1], [1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1], [1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1], [-1, 1, 1, 1, -1, 1, -1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1], [-1, -1, 1, 1, 1, -1, 1, -1, -1, 1, 1, 1, 1, -1, 1, 1, 1], [-1, -1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, 1, 1], [1, -1, -1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, 1], [1, -1, -1, -1, -1, 1, -1, -1, -1, 1, 1, 1, -1, -1, -1, 1, 1], [-1, 1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1], [-1, -1, 1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, -1, -1, 1], [1, -1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1], [-1, 1, -1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, 1, 1, 1, 1], [-1, -1, 1, -1, -1, 1, -1, -1, 1, -1, -1, -1, 1, -1, 1, 1, 1], [-1, -1, -1, 1, -1, -1, 1, -1, 1, 1, -1, -1, -1, 1, -1, 1, 1], [-1, -1, -1, -1, 1, -1, -1, 1, 1, 1, 1, -1, -1, -1, 1, -1, 1], [1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1, 1]]
    [-2, 3, -2, -2, -2, 3, 3, 3, -3, 2, 2, -3, 2, 2, 2, 2, 2]
    [[3, -2, 3, -2, -2, -2, 3, 3, 2, -3, 2, 2, -3, 2, 2, 2, 2], [3, 3, -2, 3, -2, -2, -2, 3, 2, 2, -3, 2, 2, -3, 2, 2, 2], [3, 3, 3, -2, 3, -2, -2, -2, 2, 2, 2, -3, 2, 2, -3, 2, 2], [-2, 3, 3, 3, -2, 3, -2, -2, 2, 2, 2, 2, -3, 2, 2, -3, 2], [-2, -2, 3, 3, 3, -2, 3, -2, -3, 2, 2, 2, 2, -3, 2, 2, 2], [-2, -2, -2, 3, 3, 3, -2, 3, 2, -3, 2, 2, 2, 2, -3, 2, 2], [3, -2, -2, -2, 3, 3, 3, -2, 2, 2, -3, 2, 2, 2, 2, -3, 2], [3, -2, -2, -2, -2, 3, -2, -2, -3, 2, 2, 2, -3, -3, -3, 2, 2], [-2, 3, -2, -2, -2, -2, 3, -2, 2, -3, 2, 2, 2, -3, -3, -3, 2], [-2, -2, 3, -2, -2, -2, -2, 3, -3, 2, -3, 2, 2, 2, -3, -3, 2], [3, -2, -2, 3, -2, -2, -2, -2, -3, -3, 2, -3, 2, 2, 2, -3, 2], [-2, 3, -2, -2, 3, -2, -2, -2, -3, -3, -3, 2, -3, 2, 2, 2, 2], [-2, -2, 3, -2, -2, 3, -2, -2, 2, -3, -3, -3, 2, -3, 2, 2, 2], [-2, -2, -2, 3, -2, -2, 3, -2, 2, 2, -3, -3, -3, 2, -3, 2, 2], [-2, -2, -2, -2, 3, -2, -2, 3, 2, 2, 2, -3, -3, -3, 2, -3, 2], [2, 2, 2, 2, 2, 2, 2, 2, -2, -2, -2, -2, -2, -2, -2, -2, 8]]
    1 40 168 (by decide) (by decide) rfl rfl (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

lemma s1 : Good 1 1 := had_one.fl.good' (by norm_num) (by norm_num) (by norm_num)

lemma f19 : Fl 19 ((3872148 : ℕ) / ((500 : ℕ) : ℝ) ^ 2) :=
  circ1 (m := 19) 163088923161432639510976250212855404455361446308870835905010806688243
    500 3872148 (by decide) (by decide +kernel) (by decide +kernel)

lemma f23 : Fl 23 ((4785997 : ℕ) / ((500 : ℕ) : ℝ) ^ 2) :=
  circ1 (m := 23) 75518548498613575192604050912506875906971993034782861113308153390467333629276927500
    500 4785997 (by decide) (by decide +kernel) (by decide +kernel)

lemma f25 : Fl 25 ((4980196 : ℕ) / ((500 : ℕ) : ℝ) ^ 2) :=
  circ1 (m := 25) 770558447836984525186123760042483545624853650270884434867707966721887981929613772397159949
    500 4980196 (by decide) (by decide +kernel) (by decide +kernel)

lemma f27 : Fl 27 ((22306125 : ℕ) / ((1000 : ℕ) : ℝ) ^ 2) :=
  circ1 (m := 27) 25354364005144519186750159990761435598850147668886614840275601754607869662119158132712634576907239
    1000 22306125 (by decide) (by decide +kernel) (by decide +kernel)

lemma f29 : Fl 29 ((5797032 : ℕ) / ((500 : ℕ) : ℝ) ^ 2) :=
  circ1 (m := 29) 356626459017511874157914751939803454126441459520989166966248554481985071687953106524666198291272978876474
    500 5797032 (by decide) (by decide +kernel) (by decide +kernel)

lemma f31 : Fl 31 ((25432553 : ℕ) / ((1000 : ℕ) : ℝ) ^ 2) :=
  circ1 (m := 31) 2465368411385370853192786560554954160881476903279839321396235914976694889987316926907265766166657152519494165609
    1000 25432553 (by decide) (by decide +kernel) (by decide +kernel)

lemma f33 : Fl 33 ((6593297 : ℕ) / ((500 : ℕ) : ℝ) ^ 2) :=
  circ1 (m := 33) 61016244313517756230056333947832646307461524455699811138031244998042736672239906998588359218630859220283708102154238451
    500 6593297 (by decide) (by decide +kernel) (by decide +kernel)

lemma f35 : Fl 35 ((7085572 : ℕ) / ((500 : ℕ) : ℝ) ^ 2) :=
  circ1 (m := 35) 1684000127198608015252931682455819310690946918232162385354926193772292123058135298922676780405458483735829772600752455628682791
    500 7085572 (by decide) (by decide +kernel) (by decide +kernel)

lemma f37 : Fl 37 ((7779165 : ℕ) / ((500 : ℕ) : ℝ) ^ 2) :=
  circ1 (m := 37) 27267207144416881560637295338332235892114454821315881984433282646673566739545579030165864496503612550727480398569464528257405780441039
    500 7779165 (by decide) (by decide +kernel) (by decide +kernel)

lemma f41 : Fl 41 ((8246752 : ℕ) / ((500 : ℕ) : ℝ) ^ 2) :=
  circ1 (m := 41) 7375511548905741223006941990511813282048488116755749929997818211343115343544135807228587106795051078829463515336909461588715701311685313324803929868
    500 8246752 (by decide) (by decide +kernel) (by decide +kernel)

lemma f45 : Fl 45 ((9023317 : ℕ) / ((500 : ℕ) : ℝ) ^ 2) :=
  circ1 (m := 45) 1766721631345763562050015226351861507860029239154013211033604409326501852659676918819044537109580174625113184525348158561562948217351891771195278661320542693415411
    500 9023317 (by decide) (by decide +kernel) (by decide +kernel)

lemma f49 : Fl 49 ((9739573 : ℕ) / ((500 : ℕ) : ℝ) ^ 2) :=
  circ1 (m := 49) 383208967157706504321257996596081593872119086071806626236409062806766077673828967263053239935869065706699673317680662691951389860389220682537318391300857343574034056169006246334
    500 9739573 (by decide) (by decide +kernel) (by decide +kernel)

lemma f51 : Fl 51 ((41776368 : ℕ) / ((1000 : ℕ) : ℝ) ^ 2) :=
  circ1 (m := 51) 12366620867408360739365807855942622500319168623413305700062744697883113410634276765445536117993007208356239757663577782655036804426833835897894754414926508757209167113543662583007034343
    1000 41776368 (by decide) (by decide +kernel) (by decide +kernel)

lemma f53 : Fl 53 ((10976521 : ℕ) / ((500 : ℕ) : ℝ) ^ 2) :=
  circ1 (m := 53) 107797632804330428340014909301523007822021057209379183948957510987341115592589275097814099626344656972547527750271454988173362004444375917367155248684617717888959893078110781996588253560392180
    500 10976521 (by decide) (by decide +kernel) (by decide +kernel)

lemma f22 : Fl 22 ((193153 : ℕ) / ((100 : ℕ) : ℝ) ^ 2) :=
  circ2 (m := 11) 2589978512381764838504881083791670835300
    2855878955177275737459061411621936449636
    100 193153 (by decide) (by decide +kernel) (by decide +kernel)

lemma f26 : Fl 26 ((250000 : ℕ) / ((100 : ℕ) : ℝ) ^ 2) :=
  circ2 (m := 13) 43453549326938044155499377863804952917789231104
    43452460157583201710034312925776058943752751204
    100 250000 (by decide) (by decide +kernel) (by decide +kernel)

lemma f34 : Fl 34 ((307680 : ℕ) / ((100 : ℕ) : ℝ) ^ 2) :=
  circ2 (m := 17) 12287280256458907815583022547204823884129313042253290194487196
    13486209753283170472340993849861904208813026368778859786066020
    100 307680 (by decide) (by decide +kernel) (by decide +kernel)

lemma f46 : Fl 46 ((39955265 : ℕ) / ((1000 : ℕ) : ℝ) ^ 2) :=
  circ2 (m := 23) 84177865373565695368667084479680146549060800485692692289943583389787518046182677479
    90225009631389990988745277365930849925352466058349815987143982562720161902031950877
    1000 39955265 (by decide) (by decide +kernel) (by decide +kernel)

lemma f154 : Fl 154 ((141665569 : ℕ) / ((1000 : ℕ) : ℝ) ^ 2) :=
  circ2 (m := 77) 105503052897202995513307664496556165363999431400103777413572959809344669436383813091693425612378409226571085606796054164145409029283589653817859793978445263816863600860110558191296517994054650636510779376716798583764151232981129310375294137948831796382695620984147395514284528665
    105554559656640658947115224126280993293126782455048307152842143351727981477777481268863397165020223152115118211832443309652104185684034841065452113214578568881925902858933636852249730519408179742891905317011507136913824195283198218366939703463696504263360641389522393923141604541
    1000 141665569 (by decide) (by decide +kernel) (by decide +kernel)

lemma f156 : Fl 156 ((5701976 : ℕ) / ((200 : ℕ) : ℝ) ^ 2) :=
  circ2 (m := 78) 262148239841764442106524862138198161529993102159809132634264545577758708825609652332383253941929540490268209682598168904305229147021433301436951588461173776548000609425105341223305327855716769530602760579801717568545378414446282167555132434327117577919188738098741091692379702003912
    262715491775185755036974703059541862782507360615840240114307010672410433284232298419216626662869468276473145747011779573821946014327819048894774686098128870489781090958930300946805738356164389356179370542105704952201740390146558910010039031757234945278189071980446363899627461379896
    200 5701976 (by decide) (by decide +kernel) (by decide +kernel)

lemma f170 : Fl 170 ((154499845 : ℕ) / ((1000 : ℕ) : ℝ) ^ 2) :=
  circ2 (m := 85) 8148935294666272916785050164220793241091456443563027868634389124455810569049376198062708509504811051587065832510120688264915270931644337234630276139700563055535037781257713456068765966022892769348682870292213801234981982584893782423587304323229087876109306909137832974587588645705599097666525127300597314585
    8359287510278415168563313165786598831250964700760369207086873176245514959004270227876108189501656935444057407865014752997497411875976564913143924838794937420792909371020946979939981065675820774335096315046929814094290531178323314145695996200055649175407330811877203464454486733836764854841796618332798817305
    1000 154499845 (by decide) (by decide +kernel) (by decide +kernel)

lemma f172 : Fl 172 ((6226188 : ℕ) / ((200 : ℕ) : ℝ) ^ 2) :=
  circ2 (m := 86) 25263651949808195167594848598924267889010424218637985331038283706366081018099198768909828712408169808197063091664954041598199137151809630142937157607856006754171253999326088762198754038708294432612621696169401907116324064183714863634169963679974202036033331109920645022048306991639119870189176924717331967609032
    20768511171906622453638411545349828092481046008012714969110664823768080586802628636772755795023502021671383546302270297017453311379122027207260199741630099338359425640873912536471677496281106650946323916818125907917111071104695466236238385125631042766979865827522322075024074790963267821797739720303949256599710
    200 6226188 (by decide) (by decide +kernel) (by decide +kernel)

lemma f188 : Fl 188 ((169646481 : ℕ) / ((1000 : ℕ) : ℝ) ^ 2) :=
  circ2 (m := 94) 934455435081419911090335004282629592486737887209834826513010105653877893446809069656708531104712804793054268862504057079916151611000377039165112577789672888962072137225608295949300556029981244757115639787768208320680938092565007500618113559326637885571091727825485537583347571745188051008052452015018060264630944568284180473255373414964199
    934021214181765625461551745087410688835823299720383728943979153179816862295404668143997860348194738718159034795919999557843151402978967393760081621660864845652507831287875166402082144672060693320696680946353347443079642899061699915052964872329088612499604902477080878579941145182792742633982461101387390487219481579437518820954877655043047
    1000 169646481 (by decide) (by decide +kernel) (by decide +kernel)

lemma f268 : Fl 268 ((238104909 : ℕ) / ((1000 : ℕ) : ℝ) ^ 2) :=
  circ2 (m := 134) 2917134837607848407770400471044205834456484150325111793256590135625473467613056323107080093756866030466414876843881382996768273044128306426485278826349171365176971615703505795442999320046680874766089128980395666758385392134864169776167389887952898366357396312077769100966066165101967619073475030404446119383090716481047177857058328038977756716565118490813663979128325348820289536162283532480418661782143970967742625933170548419356961447996391844721537262945663169160794425643371492377
    2917134200241216173386630637440367620486402993849900694349693280810509291535862857159729902024424229303464889195450323879414849668009839393046641899078568732483711840190310071258869686144906529472539793436490613321326939384299285039081132724514688855482122686679163230636859712160779668825302594904409992484564898161297583020674946953952667732201030199079502048321464438433063029275568573549500863987138888212828975246186615917396506361051174557280839889751858409352416663215353731456
    1000 238104909 (by decide) (by decide +kernel) (by decide +kernel)

lemma f146 : Fl 146 ((32290249 : ℕ) / ((500 : ℕ) : ℝ) ^ 2) :=
  circ2 (m := 73) 313119469614234440207786085186079456252541877761932740330012996506561552915462954276537216780872818492044857871544633144586317588955527884312256400786529511007567611299233818294101305876314875161806270109855920894406430539683302933425254594818126837239175788426766
    311766501662184137285119318256732993965486084547492048035595593994610137021012608138587383110926634066744058248526391189398519467614961516513372701248010575700916845441080354495354649357847111764210963595186565654105403550724149201953324820755520978399385977038385
    500 32290249 (by decide) (by decide +kernel) (by decide +kernel)

lemma f238 : Fl 238 ((52390496 : ℕ) / ((500 : ℕ) : ℝ) ^ 2) :=
  circ2 (m := 119) 2811328974531172084173456144529416677163424946931212484645700874007861311292817588731901296300250169351194594801848444551899406765146422145388618091275658213287071144104288940485309500537656562009410138851431416465628450678340435078534266877820391179964829998521154168292440243658548989107873258430736632343568231676536147029144696924078239384462299085404496384518242623229171621829129769879484047687277051609877169188696257128858
    2811769908190837007300005887973831566934785059649403185733347101512344459107738945236371315925059586674510951459608535511064315882779308495513133964652231885659736869082970816445194945414819224441058812992216516392443040031140240946376533219477041134914938903583014754418509045367469913651032866620244080307727281861527787678916653030864138399290064171009752835489730802578517962808440310113542353550121518829456744564022625494581
    500 52390496 (by decide) (by decide +kernel) (by decide +kernel)

lemma f21 : Fl 21 ((16688031 : ℕ) / ((1000 : ℕ) : ℝ) ^ 2) :=
  dense [5384410032625489564840547549411234241926286384637908728625234030701283433447, 3387499502602291610583958800856689054051387844468589183840299074648283182307, 1858270913039772765296184546529177797689542289503825949748763158679636555342, 5384798034701659767352825199469731381404247143511210063830860998459351428072, 4976756006595441100872560184305124738115889179316537021770861868972953732132, 5384897247276354625513091650889984289825512404147779010268280439575360457702, 5383130712545580125324015166667419936602896993466656820930235594571931085517, 1856503880079610762148739557822814244420459475533937981987520327537051292699, 5384036607210357089390805987883570588819295640683111472553984293472116521959, 1857949002219672168442615945506735948892918581269917119757685334577961138944, 4066251315569615055135833540825822926877802916704172600412511322803962645479, 3015555131607911484072369341164906232024902271965235663556769002181170723814, 5382304137166101722168043506586081526150530403635102884820761485171499101159, 1998757278281950237979937185651341740255261410087044905881755187337255352189, 1864477332663553074718562255411745090972844555745278830684611299861950520229, 1858270504376758305518631272596772161907302174027369002592019807186716351274, 5383124150994432518493868005931191265188055045813799214815674205515442988194, 5357533919124891988557828057459601439449668978055470548230897311947474740499, 1858022264138552366162145397507914797500952027415838941668232494253383695334, 4366332135302904914327775648045689439627295884907699018758470365088107619354, 1855644612678598358824844976019513768800304680809598157359319242416804965349]
    1000 16688031 (by decide) (by decide +kernel) (by decide +kernel)

lemma h52 : Had 52 :=
  williamson (m := 13) ![45705385450501190971414852398973300633669474305, 45660783962761936679632990925742122779543599105, 45660783960103480846519484210769026717845551105, 45660773071067739218032328351947070704927635457]
    (by decide +kernel) (by decide +kernel)

lemma h92 : Had 92 :=
  williamson (m := 23) ![60752877898946752547955555115986723643562507517507836621315915953504357220458960897, 60693592349257246445274115991815615787848274553040256086154752338776312101411485697, 60752877898945889829662206295512546192884501756620028959669260635635025843431938049, 60752863428469292013039317846195732141726596924096189856566137123066945309377566721]
    (by decide +kernel) (by decide +kernel)

lemma h100 : Had 100 :=
  williamson (m := 25) ![1019263912357929857935278814772758985031970182199367622073640509265589788905221225558579201, 1018269265825810264484864130972125215661124695770103834567595359604474126350923307048499201, 1019263912298629834234618258191462694335143993496029885746685070328388612507433100690593793, 1019264155132241362450752123124188493070788444329338941114694039443284732893186037223790593]
    (by decide +kernel) (by decide +kernel)

lemma h116 : Had 116 :=
  williamson (m := 29) ![286617317900188199546333275491703537116361337562003954912123960646668859807826499980103119310086681393153, 286617317900184125474380665805080689730665951090689062050149613582143359728788797083783746133055122700289, 286897285976273027349167377863186460251051763852073865891214095449159542406358172112490751488254931900417, 286617386251773349015698805043946517642320910692515724879947361381463716855066132902430739317287265761281]
    (by decide +kernel) (by decide +kernel)
lemma h4 : Had 4 :=
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  paley1 (p := 3) (by norm_num)

lemma h8 : Had 8 :=
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  paley1 (p := 7) (by norm_num)

lemma s4 : Good 4 2 := h4.fl.good' (by norm_num) (by norm_num) (by norm_num)

lemma s8 : Good 8 (17 / 6) := h8.fl.good' (by norm_num) (by norm_num) (by norm_num)

lemma h12 : Had 12 :=
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  paley1 (p := 11) (by norm_num)

lemma h16 : Had 16 := h8.double

lemma h20 : Had 20 :=
  haveI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  paley1 (p := 19) (by norm_num)

lemma h24 : Had 24 :=
  haveI : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  paley1 (p := 23) (by norm_num)

lemma h28 : Had 28 :=
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  paley2 (p := 13) (by norm_num)

lemma h32 : Had 32 :=
  haveI : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  paley1 (p := 31) (by norm_num)

lemma h36 : Had 36 :=
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  paley2 (p := 17) (by norm_num)

lemma h40 : Had 40 := h20.double

lemma h44 : Had 44 :=
  haveI : Fact (Nat.Prime 43) := ⟨by norm_num⟩
  paley1 (p := 43) (by norm_num)

lemma h48 : Had 48 :=
  haveI : Fact (Nat.Prime 47) := ⟨by norm_num⟩
  paley1 (p := 47) (by norm_num)

lemma h56 : Had 56 := h28.double

lemma h60 : Had 60 :=
  haveI : Fact (Nat.Prime 59) := ⟨by norm_num⟩
  paley1 (p := 59) (by norm_num)

lemma h64 : Had 64 := h32.double

lemma h68 : Had 68 :=
  haveI : Fact (Nat.Prime 67) := ⟨by norm_num⟩
  paley1 (p := 67) (by norm_num)

lemma h72 : Had 72 :=
  haveI : Fact (Nat.Prime 71) := ⟨by norm_num⟩
  paley1 (p := 71) (by norm_num)

lemma h76 : Had 76 :=
  haveI : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  paley2 (p := 37) (by norm_num)

lemma h80 : Had 80 :=
  haveI : Fact (Nat.Prime 79) := ⟨by norm_num⟩
  paley1 (p := 79) (by norm_num)

lemma h84 : Had 84 :=
  haveI : Fact (Nat.Prime 83) := ⟨by norm_num⟩
  paley1 (p := 83) (by norm_num)

lemma h88 : Had 88 := h44.double

lemma h96 : Had 96 := h48.double

lemma h104 : Had 104 :=
  haveI : Fact (Nat.Prime 103) := ⟨by norm_num⟩
  paley1 (p := 103) (by norm_num)

lemma h108 : Had 108 :=
  haveI : Fact (Nat.Prime 107) := ⟨by norm_num⟩
  paley1 (p := 107) (by norm_num)

lemma h112 : Had 112 := h56.double

lemma h120 : Had 120 := h60.double

lemma h124 : Had 124 :=
  haveI : Fact (Nat.Prime 61) := ⟨by norm_num⟩
  paley2 (p := 61) (by norm_num)

lemma h128 : Had 128 :=
  haveI : Fact (Nat.Prime 127) := ⟨by norm_num⟩
  paley1 (p := 127) (by norm_num)

lemma h132 : Had 132 :=
  haveI : Fact (Nat.Prime 131) := ⟨by norm_num⟩
  paley1 (p := 131) (by norm_num)

lemma h136 : Had 136 := h68.double

lemma h140 : Had 140 :=
  haveI : Fact (Nat.Prime 139) := ⟨by norm_num⟩
  paley1 (p := 139) (by norm_num)

lemma h144 : Had 144 := h72.double

lemma h148 : Had 148 :=
  haveI : Fact (Nat.Prime 73) := ⟨by norm_num⟩
  paley2 (p := 73) (by norm_num)

lemma h152 : Had 152 :=
  haveI : Fact (Nat.Prime 151) := ⟨by norm_num⟩
  paley1 (p := 151) (by norm_num)

lemma h160 : Had 160 := h80.double

lemma h164 : Had 164 :=
  haveI : Fact (Nat.Prime 163) := ⟨by norm_num⟩
  paley1 (p := 163) (by norm_num)

lemma h168 : Had 168 :=
  haveI : Fact (Nat.Prime 167) := ⟨by norm_num⟩
  paley1 (p := 167) (by norm_num)

lemma h176 : Had 176 := h88.double

lemma h180 : Had 180 :=
  haveI : Fact (Nat.Prime 179) := ⟨by norm_num⟩
  paley1 (p := 179) (by norm_num)

lemma h184 : Had 184 := h92.double

lemma h192 : Had 192 :=
  haveI : Fact (Nat.Prime 191) := ⟨by norm_num⟩
  paley1 (p := 191) (by norm_num)

lemma h196 : Had 196 :=
  haveI : Fact (Nat.Prime 97) := ⟨by norm_num⟩
  paley2 (p := 97) (by norm_num)

lemma h200 : Had 200 :=
  haveI : Fact (Nat.Prime 199) := ⟨by norm_num⟩
  paley1 (p := 199) (by norm_num)

lemma h204 : Had 204 :=
  haveI : Fact (Nat.Prime 101) := ⟨by norm_num⟩
  paley2 (p := 101) (by norm_num)

lemma h208 : Had 208 := h104.double

lemma h212 : Had 212 :=
  haveI : Fact (Nat.Prime 211) := ⟨by norm_num⟩
  paley1 (p := 211) (by norm_num)

lemma h216 : Had 216 := h108.double

lemma h220 : Had 220 :=
  haveI : Fact (Nat.Prime 109) := ⟨by norm_num⟩
  paley2 (p := 109) (by norm_num)

lemma h224 : Had 224 :=
  haveI : Fact (Nat.Prime 223) := ⟨by norm_num⟩
  paley1 (p := 223) (by norm_num)

lemma h228 : Had 228 :=
  haveI : Fact (Nat.Prime 227) := ⟨by norm_num⟩
  paley1 (p := 227) (by norm_num)

lemma h232 : Had 232 := h116.double

lemma h240 : Had 240 :=
  haveI : Fact (Nat.Prime 239) := ⟨by norm_num⟩
  paley1 (p := 239) (by norm_num)

lemma h248 : Had 248 := h124.double

lemma h252 : Had 252 :=
  haveI : Fact (Nat.Prime 251) := ⟨by norm_num⟩
  paley1 (p := 251) (by norm_num)

lemma h256 : Had 256 := h128.double

lemma h264 : Had 264 :=
  haveI : Fact (Nat.Prime 263) := ⟨by norm_num⟩
  paley1 (p := 263) (by norm_num)

lemma h272 : Had 272 :=
  haveI : Fact (Nat.Prime 271) := ⟨by norm_num⟩
  paley1 (p := 271) (by norm_num)

lemma h276 : Had 276 :=
  haveI : Fact (Nat.Prime 137) := ⟨by norm_num⟩
  paley2 (p := 137) (by norm_num)

lemma h280 : Had 280 := h140.double

lemma h284 : Had 284 :=
  haveI : Fact (Nat.Prime 283) := ⟨by norm_num⟩
  paley1 (p := 283) (by norm_num)

lemma h288 : Had 288 := h144.double

lemma h296 : Had 296 := h148.double

lemma h300 : Had 300 :=
  haveI : Fact (Nat.Prime 149) := ⟨by norm_num⟩
  paley2 (p := 149) (by norm_num)

lemma h304 : Had 304 := h152.double

lemma h308 : Had 308 :=
  haveI : Fact (Nat.Prime 307) := ⟨by norm_num⟩
  paley1 (p := 307) (by norm_num)

lemma h312 : Had 312 :=
  haveI : Fact (Nat.Prime 311) := ⟨by norm_num⟩
  paley1 (p := 311) (by norm_num)

lemma h316 : Had 316 :=
  haveI : Fact (Nat.Prime 157) := ⟨by norm_num⟩
  paley2 (p := 157) (by norm_num)

lemma h320 : Had 320 := h160.double

lemma h328 : Had 328 := h164.double

lemma h332 : Had 332 :=
  haveI : Fact (Nat.Prime 331) := ⟨by norm_num⟩
  paley1 (p := 331) (by norm_num)

lemma h336 : Had 336 := h168.double

lemma h348 : Had 348 :=
  haveI : Fact (Nat.Prime 347) := ⟨by norm_num⟩
  paley1 (p := 347) (by norm_num)

lemma h352 : Had 352 := h176.double

lemma h360 : Had 360 :=
  haveI : Fact (Nat.Prime 359) := ⟨by norm_num⟩
  paley1 (p := 359) (by norm_num)

lemma h364 : Had 364 :=
  haveI : Fact (Nat.Prime 181) := ⟨by norm_num⟩
  paley2 (p := 181) (by norm_num)

lemma h368 : Had 368 :=
  haveI : Fact (Nat.Prime 367) := ⟨by norm_num⟩
  paley1 (p := 367) (by norm_num)

lemma h380 : Had 380 :=
  haveI : Fact (Nat.Prime 379) := ⟨by norm_num⟩
  paley1 (p := 379) (by norm_num)

lemma h384 : Had 384 :=
  haveI : Fact (Nat.Prime 383) := ⟨by norm_num⟩
  paley1 (p := 383) (by norm_num)

lemma h388 : Had 388 :=
  haveI : Fact (Nat.Prime 193) := ⟨by norm_num⟩
  paley2 (p := 193) (by norm_num)

lemma h392 : Had 392 := h196.double

lemma h396 : Had 396 :=
  haveI : Fact (Nat.Prime 197) := ⟨by norm_num⟩
  paley2 (p := 197) (by norm_num)

lemma h400 : Had 400 := h200.double

lemma h408 : Had 408 := h204.double

lemma h416 : Had 416 := h208.double

lemma h420 : Had 420 :=
  haveI : Fact (Nat.Prime 419) := ⟨by norm_num⟩
  paley1 (p := 419) (by norm_num)

lemma h424 : Had 424 := h212.double

lemma h432 : Had 432 :=
  haveI : Fact (Nat.Prime 431) := ⟨by norm_num⟩
  paley1 (p := 431) (by norm_num)

lemma h440 : Had 440 :=
  haveI : Fact (Nat.Prime 439) := ⟨by norm_num⟩
  paley1 (p := 439) (by norm_num)

lemma h444 : Had 444 :=
  haveI : Fact (Nat.Prime 443) := ⟨by norm_num⟩
  paley1 (p := 443) (by norm_num)

lemma h448 : Had 448 := h224.double

lemma h456 : Had 456 := h228.double

lemma h460 : Had 460 :=
  haveI : Fact (Nat.Prime 229) := ⟨by norm_num⟩
  paley2 (p := 229) (by norm_num)

lemma h464 : Had 464 :=
  haveI : Fact (Nat.Prime 463) := ⟨by norm_num⟩
  paley1 (p := 463) (by norm_num)

lemma h468 : Had 468 :=
  haveI : Fact (Nat.Prime 467) := ⟨by norm_num⟩
  paley1 (p := 467) (by norm_num)

lemma h480 : Had 480 :=
  haveI : Fact (Nat.Prime 479) := ⟨by norm_num⟩
  paley1 (p := 479) (by norm_num)

lemma h484 : Had 484 :=
  haveI : Fact (Nat.Prime 241) := ⟨by norm_num⟩
  paley2 (p := 241) (by norm_num)

lemma h488 : Had 488 :=
  haveI : Fact (Nat.Prime 487) := ⟨by norm_num⟩
  paley1 (p := 487) (by norm_num)

lemma h492 : Had 492 :=
  haveI : Fact (Nat.Prime 491) := ⟨by norm_num⟩
  paley1 (p := 491) (by norm_num)

lemma h496 : Had 496 := h248.double

lemma h500 : Had 500 :=
  haveI : Fact (Nat.Prime 499) := ⟨by norm_num⟩
  paley1 (p := 499) (by norm_num)

lemma h504 : Had 504 :=
  haveI : Fact (Nat.Prime 503) := ⟨by norm_num⟩
  paley1 (p := 503) (by norm_num)

lemma h512 : Had 512 := h256.double

lemma h516 : Had 516 :=
  haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  paley2 (p := 257) (by norm_num)

lemma h524 : Had 524 :=
  haveI : Fact (Nat.Prime 523) := ⟨by norm_num⟩
  paley1 (p := 523) (by norm_num)

lemma h528 : Had 528 := h264.double

lemma h540 : Had 540 :=
  haveI : Fact (Nat.Prime 269) := ⟨by norm_num⟩
  paley2 (p := 269) (by norm_num)

lemma h544 : Had 544 := h272.double

lemma h548 : Had 548 :=
  haveI : Fact (Nat.Prime 547) := ⟨by norm_num⟩
  paley1 (p := 547) (by norm_num)

lemma h552 : Had 552 := h276.double

lemma h556 : Had 556 :=
  haveI : Fact (Nat.Prime 277) := ⟨by norm_num⟩
  paley2 (p := 277) (by norm_num)

lemma h560 : Had 560 := h280.double

lemma h564 : Had 564 :=
  haveI : Fact (Nat.Prime 563) := ⟨by norm_num⟩
  paley1 (p := 563) (by norm_num)

lemma h568 : Had 568 := h284.double

lemma h572 : Had 572 :=
  haveI : Fact (Nat.Prime 571) := ⟨by norm_num⟩
  paley1 (p := 571) (by norm_num)

lemma h576 : Had 576 := h288.double

lemma h588 : Had 588 :=
  haveI : Fact (Nat.Prime 587) := ⟨by norm_num⟩
  paley1 (p := 587) (by norm_num)

lemma h592 : Had 592 := h296.double

lemma h600 : Had 600 :=
  haveI : Fact (Nat.Prime 599) := ⟨by norm_num⟩
  paley1 (p := 599) (by norm_num)

lemma h608 : Had 608 :=
  haveI : Fact (Nat.Prime 607) := ⟨by norm_num⟩
  paley1 (p := 607) (by norm_num)

lemma h616 : Had 616 := h308.double

lemma h620 : Had 620 :=
  haveI : Fact (Nat.Prime 619) := ⟨by norm_num⟩
  paley1 (p := 619) (by norm_num)

lemma h624 : Had 624 := h312.double

lemma h628 : Had 628 :=
  haveI : Fact (Nat.Prime 313) := ⟨by norm_num⟩
  paley2 (p := 313) (by norm_num)

lemma h632 : Had 632 :=
  haveI : Fact (Nat.Prime 631) := ⟨by norm_num⟩
  paley1 (p := 631) (by norm_num)

lemma h636 : Had 636 :=
  haveI : Fact (Nat.Prime 317) := ⟨by norm_num⟩
  paley2 (p := 317) (by norm_num)

lemma h640 : Had 640 := h320.double

lemma h644 : Had 644 :=
  haveI : Fact (Nat.Prime 643) := ⟨by norm_num⟩
  paley1 (p := 643) (by norm_num)

lemma h648 : Had 648 :=
  haveI : Fact (Nat.Prime 647) := ⟨by norm_num⟩
  paley1 (p := 647) (by norm_num)

lemma h656 : Had 656 := h328.double

lemma h660 : Had 660 :=
  haveI : Fact (Nat.Prime 659) := ⟨by norm_num⟩
  paley1 (p := 659) (by norm_num)

lemma h664 : Had 664 := h332.double

lemma h672 : Had 672 := h336.double

lemma h676 : Had 676 :=
  haveI : Fact (Nat.Prime 337) := ⟨by norm_num⟩
  paley2 (p := 337) (by norm_num)

lemma h684 : Had 684 :=
  haveI : Fact (Nat.Prime 683) := ⟨by norm_num⟩
  paley1 (p := 683) (by norm_num)

lemma h692 : Had 692 :=
  haveI : Fact (Nat.Prime 691) := ⟨by norm_num⟩
  paley1 (p := 691) (by norm_num)

lemma h696 : Had 696 := h348.double

lemma h700 : Had 700 :=
  haveI : Fact (Nat.Prime 349) := ⟨by norm_num⟩
  paley2 (p := 349) (by norm_num)

lemma h704 : Had 704 := h352.double

lemma h708 : Had 708 :=
  haveI : Fact (Nat.Prime 353) := ⟨by norm_num⟩
  paley2 (p := 353) (by norm_num)

lemma h720 : Had 720 :=
  haveI : Fact (Nat.Prime 719) := ⟨by norm_num⟩
  paley1 (p := 719) (by norm_num)

lemma h728 : Had 728 :=
  haveI : Fact (Nat.Prime 727) := ⟨by norm_num⟩
  paley1 (p := 727) (by norm_num)

lemma h736 : Had 736 := h368.double

lemma h740 : Had 740 :=
  haveI : Fact (Nat.Prime 739) := ⟨by norm_num⟩
  paley1 (p := 739) (by norm_num)

lemma h744 : Had 744 :=
  haveI : Fact (Nat.Prime 743) := ⟨by norm_num⟩
  paley1 (p := 743) (by norm_num)

lemma h748 : Had 748 :=
  haveI : Fact (Nat.Prime 373) := ⟨by norm_num⟩
  paley2 (p := 373) (by norm_num)

lemma h752 : Had 752 :=
  haveI : Fact (Nat.Prime 751) := ⟨by norm_num⟩
  paley1 (p := 751) (by norm_num)

lemma h760 : Had 760 := h380.double

lemma h768 : Had 768 := h384.double

lemma h776 : Had 776 := h388.double

lemma h780 : Had 780 :=
  haveI : Fact (Nat.Prime 389) := ⟨by norm_num⟩
  paley2 (p := 389) (by norm_num)

lemma h784 : Had 784 := h392.double

lemma h788 : Had 788 :=
  haveI : Fact (Nat.Prime 787) := ⟨by norm_num⟩
  paley1 (p := 787) (by norm_num)

lemma h792 : Had 792 := h396.double

lemma h796 : Had 796 :=
  haveI : Fact (Nat.Prime 397) := ⟨by norm_num⟩
  paley2 (p := 397) (by norm_num)

lemma h800 : Had 800 := h400.double

lemma h804 : Had 804 :=
  haveI : Fact (Nat.Prime 401) := ⟨by norm_num⟩
  paley2 (p := 401) (by norm_num)

lemma h812 : Had 812 :=
  haveI : Fact (Nat.Prime 811) := ⟨by norm_num⟩
  paley1 (p := 811) (by norm_num)

lemma h816 : Had 816 := h408.double

lemma h820 : Had 820 :=
  haveI : Fact (Nat.Prime 409) := ⟨by norm_num⟩
  paley2 (p := 409) (by norm_num)

lemma h824 : Had 824 :=
  haveI : Fact (Nat.Prime 823) := ⟨by norm_num⟩
  paley1 (p := 823) (by norm_num)

lemma h828 : Had 828 :=
  haveI : Fact (Nat.Prime 827) := ⟨by norm_num⟩
  paley1 (p := 827) (by norm_num)

lemma h832 : Had 832 := h416.double

lemma h840 : Had 840 :=
  haveI : Fact (Nat.Prime 839) := ⟨by norm_num⟩
  paley1 (p := 839) (by norm_num)

lemma h844 : Had 844 :=
  haveI : Fact (Nat.Prime 421) := ⟨by norm_num⟩
  paley2 (p := 421) (by norm_num)

lemma h848 : Had 848 := h424.double

lemma h860 : Had 860 :=
  haveI : Fact (Nat.Prime 859) := ⟨by norm_num⟩
  paley1 (p := 859) (by norm_num)

lemma h864 : Had 864 :=
  haveI : Fact (Nat.Prime 863) := ⟨by norm_num⟩
  paley1 (p := 863) (by norm_num)

lemma h868 : Had 868 :=
  haveI : Fact (Nat.Prime 433) := ⟨by norm_num⟩
  paley2 (p := 433) (by norm_num)

lemma h880 : Had 880 := h440.double

lemma h884 : Had 884 :=
  haveI : Fact (Nat.Prime 883) := ⟨by norm_num⟩
  paley1 (p := 883) (by norm_num)

lemma h888 : Had 888 :=
  haveI : Fact (Nat.Prime 887) := ⟨by norm_num⟩
  paley1 (p := 887) (by norm_num)

lemma h896 : Had 896 := h448.double

lemma h900 : Had 900 :=
  haveI : Fact (Nat.Prime 449) := ⟨by norm_num⟩
  paley2 (p := 449) (by norm_num)

lemma h908 : Had 908 :=
  haveI : Fact (Nat.Prime 907) := ⟨by norm_num⟩
  paley1 (p := 907) (by norm_num)

lemma h912 : Had 912 :=
  haveI : Fact (Nat.Prime 911) := ⟨by norm_num⟩
  paley1 (p := 911) (by norm_num)

lemma h916 : Had 916 :=
  haveI : Fact (Nat.Prime 457) := ⟨by norm_num⟩
  paley2 (p := 457) (by norm_num)

lemma h920 : Had 920 :=
  haveI : Fact (Nat.Prime 919) := ⟨by norm_num⟩
  paley1 (p := 919) (by norm_num)

lemma h924 : Had 924 :=
  haveI : Fact (Nat.Prime 461) := ⟨by norm_num⟩
  paley2 (p := 461) (by norm_num)

lemma h928 : Had 928 := h464.double

lemma h936 : Had 936 := h468.double

lemma h948 : Had 948 :=
  haveI : Fact (Nat.Prime 947) := ⟨by norm_num⟩
  paley1 (p := 947) (by norm_num)

lemma h960 : Had 960 := h480.double

lemma h968 : Had 968 :=
  haveI : Fact (Nat.Prime 967) := ⟨by norm_num⟩
  paley1 (p := 967) (by norm_num)

lemma h972 : Had 972 :=
  haveI : Fact (Nat.Prime 971) := ⟨by norm_num⟩
  paley1 (p := 971) (by norm_num)

lemma h976 : Had 976 := h488.double

lemma h984 : Had 984 :=
  haveI : Fact (Nat.Prime 983) := ⟨by norm_num⟩
  paley1 (p := 983) (by norm_num)

lemma h992 : Had 992 :=
  haveI : Fact (Nat.Prime 991) := ⟨by norm_num⟩
  paley1 (p := 991) (by norm_num)

lemma h1000 : Had 1000 := h500.double

lemma h1008 : Had 1008 := h504.double

lemma h1020 : Had 1020 :=
  haveI : Fact (Nat.Prime 1019) := ⟨by norm_num⟩
  paley1 (p := 1019) (by norm_num)

lemma h1024 : Had 1024 := h512.double

lemma h1032 : Had 1032 :=
  haveI : Fact (Nat.Prime 1031) := ⟨by norm_num⟩
  paley1 (p := 1031) (by norm_num)

lemma h1040 : Had 1040 :=
  haveI : Fact (Nat.Prime 1039) := ⟨by norm_num⟩
  paley1 (p := 1039) (by norm_num)

lemma h1044 : Had 1044 :=
  haveI : Fact (Nat.Prime 521) := ⟨by norm_num⟩
  paley2 (p := 521) (by norm_num)

lemma h1048 : Had 1048 := h524.double

lemma h1052 : Had 1052 :=
  haveI : Fact (Nat.Prime 1051) := ⟨by norm_num⟩
  paley1 (p := 1051) (by norm_num)

lemma h1056 : Had 1056 := h528.double

lemma h1064 : Had 1064 :=
  haveI : Fact (Nat.Prime 1063) := ⟨by norm_num⟩
  paley1 (p := 1063) (by norm_num)

lemma h1080 : Had 1080 := h540.double

lemma h1092 : Had 1092 :=
  haveI : Fact (Nat.Prime 1091) := ⟨by norm_num⟩
  paley1 (p := 1091) (by norm_num)

lemma h1104 : Had 1104 :=
  haveI : Fact (Nat.Prime 1103) := ⟨by norm_num⟩
  paley1 (p := 1103) (by norm_num)

lemma h1116 : Had 1116 :=
  haveI : Fact (Nat.Prime 557) := ⟨by norm_num⟩
  paley2 (p := 557) (by norm_num)

lemma h1128 : Had 1128 := h564.double

lemma h1140 : Had 1140 :=
  haveI : Fact (Nat.Prime 569) := ⟨by norm_num⟩
  paley2 (p := 569) (by norm_num)

lemma h1152 : Had 1152 :=
  haveI : Fact (Nat.Prime 1151) := ⟨by norm_num⟩
  paley1 (p := 1151) (by norm_num)

lemma h1164 : Had 1164 :=
  haveI : Fact (Nat.Prime 1163) := ⟨by norm_num⟩
  paley1 (p := 1163) (by norm_num)

lemma h1176 : Had 1176 := h588.double

lemma h1188 : Had 1188 :=
  haveI : Fact (Nat.Prime 1187) := ⟨by norm_num⟩
  paley1 (p := 1187) (by norm_num)

lemma h1204 : Had 1204 :=
  haveI : Fact (Nat.Prime 601) := ⟨by norm_num⟩
  paley2 (p := 601) (by norm_num)

lemma h1216 : Had 1216 := h608.double

lemma h1232 : Had 1232 :=
  haveI : Fact (Nat.Prime 1231) := ⟨by norm_num⟩
  paley1 (p := 1231) (by norm_num)

lemma h1248 : Had 1248 := h624.double

lemma h1264 : Had 1264 := h632.double

lemma h1280 : Had 1280 :=
  haveI : Fact (Nat.Prime 1279) := ⟨by norm_num⟩
  paley1 (p := 1279) (by norm_num)

lemma h1296 : Had 1296 := h648.double

lemma h1312 : Had 1312 := h656.double

lemma h1328 : Had 1328 :=
  haveI : Fact (Nat.Prime 1327) := ⟨by norm_num⟩
  paley1 (p := 1327) (by norm_num)

lemma h1344 : Had 1344 := h672.double

lemma h1356 : Had 1356 :=
  haveI : Fact (Nat.Prime 677) := ⟨by norm_num⟩
  paley2 (p := 677) (by norm_num)

lemma h1368 : Had 1368 :=
  haveI : Fact (Nat.Prime 1367) := ⟨by norm_num⟩
  paley1 (p := 1367) (by norm_num)

lemma h1384 : Had 1384 := h692.double

lemma h1400 : Had 1400 :=
  haveI : Fact (Nat.Prime 1399) := ⟨by norm_num⟩
  paley1 (p := 1399) (by norm_num)

lemma h1416 : Had 1416 := h708.double

lemma h1428 : Had 1428 :=
  haveI : Fact (Nat.Prime 1427) := ⟨by norm_num⟩
  paley1 (p := 1427) (by norm_num)

lemma h1440 : Had 1440 :=
  haveI : Fact (Nat.Prime 1439) := ⟨by norm_num⟩
  paley1 (p := 1439) (by norm_num)

lemma h1460 : Had 1460 :=
  haveI : Fact (Nat.Prime 1459) := ⟨by norm_num⟩
  paley1 (p := 1459) (by norm_num)

lemma h1480 : Had 1480 := h740.double

lemma h1500 : Had 1500 :=
  haveI : Fact (Nat.Prime 1499) := ⟨by norm_num⟩
  paley1 (p := 1499) (by norm_num)

lemma h1520 : Had 1520 := h760.double

lemma h1540 : Had 1540 :=
  haveI : Fact (Nat.Prime 769) := ⟨by norm_num⟩
  paley2 (p := 769) (by norm_num)

lemma h1560 : Had 1560 :=
  haveI : Fact (Nat.Prime 1559) := ⟨by norm_num⟩
  paley1 (p := 1559) (by norm_num)

lemma h1580 : Had 1580 :=
  haveI : Fact (Nat.Prime 1579) := ⟨by norm_num⟩
  paley1 (p := 1579) (by norm_num)

lemma h1600 : Had 1600 := h800.double

lemma h1620 : Had 1620 :=
  haveI : Fact (Nat.Prime 1619) := ⟨by norm_num⟩
  paley1 (p := 1619) (by norm_num)

lemma h1640 : Had 1640 := h820.double

lemma h1660 : Had 1660 :=
  haveI : Fact (Nat.Prime 829) := ⟨by norm_num⟩
  paley2 (p := 829) (by norm_num)

lemma h1680 : Had 1680 := h840.double

lemma h1700 : Had 1700 :=
  haveI : Fact (Nat.Prime 1699) := ⟨by norm_num⟩
  paley1 (p := 1699) (by norm_num)

lemma h1720 : Had 1720 := h860.double

lemma h1736 : Had 1736 := h868.double

lemma h1760 : Had 1760 :=
  haveI : Fact (Nat.Prime 1759) := ⟨by norm_num⟩
  paley1 (p := 1759) (by norm_num)

lemma h1784 : Had 1784 :=
  haveI : Fact (Nat.Prime 1783) := ⟨by norm_num⟩
  paley1 (p := 1783) (by norm_num)

lemma h1800 : Had 1800 := h900.double

lemma h1824 : Had 1824 :=
  haveI : Fact (Nat.Prime 1823) := ⟨by norm_num⟩
  paley1 (p := 1823) (by norm_num)

lemma h1848 : Had 1848 :=
  haveI : Fact (Nat.Prime 1847) := ⟨by norm_num⟩
  paley1 (p := 1847) (by norm_num)

lemma h1872 : Had 1872 :=
  haveI : Fact (Nat.Prime 1871) := ⟨by norm_num⟩
  paley1 (p := 1871) (by norm_num)

lemma h1896 : Had 1896 := h948.double

lemma h1920 : Had 1920 := h960.double

lemma h1944 : Had 1944 := h972.double

lemma h1968 : Had 1968 := h984.double

lemma h1988 : Had 1988 :=
  haveI : Fact (Nat.Prime 1987) := ⟨by norm_num⟩
  paley1 (p := 1987) (by norm_num)

lemma h2012 : Had 2012 :=
  haveI : Fact (Nat.Prime 2011) := ⟨by norm_num⟩
  paley1 (p := 2011) (by norm_num)

lemma h2040 : Had 2040 :=
  haveI : Fact (Nat.Prime 2039) := ⟨by norm_num⟩
  paley1 (p := 2039) (by norm_num)

lemma h2068 : Had 2068 :=
  haveI : Fact (Nat.Prime 1033) := ⟨by norm_num⟩
  paley2 (p := 1033) (by norm_num)

lemma h2096 : Had 2096 := h1048.double

lemma h2124 : Had 2124 :=
  haveI : Fact (Nat.Prime 1061) := ⟨by norm_num⟩
  paley2 (p := 1061) (by norm_num)

lemma h2144 : Had 2144 :=
  haveI : Fact (Nat.Prime 2143) := ⟨by norm_num⟩
  paley1 (p := 2143) (by norm_num)

lemma q1 : Q 1 := Q.of s1 (by norm_num)

lemma q2 : Q 2 := Q.of s2 (by norm_num)

lemma q3 : Q 3 := Q.of s3 (by norm_num)

lemma q4 : Q 4 := h4.q (by norm_num)

lemma q5 : Q 5 := Q.of s5 (by norm_num)

lemma q6 : Q 6 := Q.of s6 (by norm_num)

lemma q7 : Q 7 := Q.of s7 (by norm_num)

lemma q8 : Q 8 := h8.q (by norm_num)

lemma q9 : Q 9 := Q.of s9 (by norm_num)

lemma q10 : Q 10 := Q.of s10 (by norm_num)

lemma q11 : Q 11 := Q.of s11 (by norm_num)

lemma q12 : Q 12 := h12.q (by norm_num)

lemma q13 : Q 13 := Q.of s13 (by norm_num)

lemma q14 : Q 14 := Fl.q (by norm_num) (haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩; conf (p := 13) (by norm_num)) (by norm_num)

lemma q15 : Q 15 := Q.of s15 (by norm_num)

lemma q16 : Q 16 := h16.q (by norm_num)

lemma q17 : Q 17 := Q.of s17 (by norm_num)

lemma q18 : Q 18 := Fl.q (by norm_num) (haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩; conf (p := 17) (by norm_num)) (by norm_num)

lemma q19 : Q 19 := f19.q (by norm_num) (by norm_num)

lemma q20 : Q 20 := h20.q (by norm_num)

lemma q21 : Q 21 := f21.q (by norm_num) (by norm_num)

lemma q22 : Q 22 := Fl.q (by norm_num) f22 (by norm_num)

lemma q23 : Q 23 := f23.q (by norm_num) (by norm_num)

lemma q24 : Q 24 := h24.q (by norm_num)

lemma q25 : Q 25 := f25.q (by norm_num) (by norm_num)

lemma q26 : Q 26 := Fl.q (by norm_num) f26 (by norm_num)

lemma q27 : Q 27 := f27.q (by norm_num) (by norm_num)

lemma q28 : Q 28 := h28.q (by norm_num)

lemma q29 : Q 29 := f29.q (by norm_num) (by norm_num)

lemma q30 : Q 30 := Fl.q (by norm_num) (haveI : Fact (Nat.Prime 29) := ⟨by norm_num⟩; conf (p := 29) (by norm_num)) (by norm_num)

lemma q31 : Q 31 := f31.q (by norm_num) (by norm_num)

lemma q32 : Q 32 := h32.q (by norm_num)

lemma q33 : Q 33 := f33.q (by norm_num) (by norm_num)

lemma q34 : Q 34 := Fl.q (by norm_num) f34 (by norm_num)

lemma q35 : Q 35 := f35.q (by norm_num) (by norm_num)

lemma q36 : Q 36 := h36.q (by norm_num)

lemma q37 : Q 37 := f37.q (by norm_num) (by norm_num)

lemma q38 : Q 38 := Fl.q (by norm_num) (haveI : Fact (Nat.Prime 37) := ⟨by norm_num⟩; conf (p := 37) (by norm_num)) (by norm_num)

lemma q39 : Q 39 := h40.core (by norm_num)

lemma q40 : Q 40 := h40.q (by norm_num)

lemma q41 : Q 41 := f41.q (by norm_num) (by norm_num)

lemma q42 : Q 42 := Fl.q (by norm_num) (haveI : Fact (Nat.Prime 41) := ⟨by norm_num⟩; conf (p := 41) (by norm_num)) (by norm_num)

lemma q43 : Q 43 := h44.core (by norm_num)

lemma q44 : Q 44 := h44.q (by norm_num)

lemma q45 : Q 45 := f45.q (by norm_num) (by norm_num)

lemma q46 : Q 46 := Fl.q (by norm_num) f46 (by norm_num)

lemma q47 : Q 47 := h48.core (by norm_num)

lemma q48 : Q 48 := h48.q (by norm_num)

lemma q49 : Q 49 := f49.q (by norm_num) (by norm_num)

lemma q50 : Q 50 := Fl.comb (m := 48) (k := 2) h48.fl (6929/1000) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q51 : Q 51 := f51.q (by norm_num) (by norm_num)

lemma q52 : Q 52 := h52.q (by norm_num)

lemma q53 : Q 53 := f53.q (by norm_num) (by norm_num)

lemma q54 : Q 54 := Fl.q (by norm_num) (haveI : Fact (Nat.Prime 53) := ⟨by norm_num⟩; conf (p := 53) (by norm_num)) (by norm_num)

lemma q55 : Q 55 := h56.core (by norm_num)

lemma q56 : Q 56 := h56.q (by norm_num)

lemma q57 : Q 57 := Fl.comb (m := 56) (k := 1) h56.fl (1871/250) s1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q58 : Q 58 := Fl.comb (m := 56) (k := 2) h56.fl (1871/250) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q59 : Q 59 := h60.core (by norm_num)

lemma q60 : Q 60 := h60.q (by norm_num)

lemma q61 : Q 61 := Fl.comb (m := 60) (k := 1) h60.fl (3873/500) s1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q62 : Q 62 := Fl.q (by norm_num) (haveI : Fact (Nat.Prime 61) := ⟨by norm_num⟩; conf (p := 61) (by norm_num)) (by norm_num)

lemma q63 : Q 63 := h64.core (by norm_num)

lemma q64 : Q 64 := h64.q (by norm_num)

lemma q65 : Q 65 := Fl.comb (m := 64) (k := 1) h64.fl (8) s1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q66 : Q 66 := Fl.comb (m := 64) (k := 2) h64.fl (8) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q67 : Q 67 := h68.core (by norm_num)

lemma q68 : Q 68 := h68.q (by norm_num)

lemma q69 : Q 69 := Fl.comb (m := 68) (k := 1) h68.fl (8247/1000) s1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q70 : Q 70 := Fl.comb (m := 68) (k := 2) h68.fl (8247/1000) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q71 : Q 71 := h72.core (by norm_num)

lemma q74 : Q 74 := Fl.q (by norm_num) (haveI : Fact (Nat.Prime 73) := ⟨by norm_num⟩; conf (p := 73) (by norm_num)) (by norm_num)

lemma q75 : Q 75 := h76.core (by norm_num)

lemma q78 : Q 78 := Fl.comb (m := 76) (k := 2) h76.fl (4359/500) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q79 : Q 79 := h80.core (by norm_num)

lemma q82 : Q 82 := Fl.comb (m := 80) (k := 2) h80.fl (1789/200) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q83 : Q 83 := h84.core (by norm_num)

lemma q86 : Q 86 := Fl.comb (m := 84) (k := 2) h84.fl (4583/500) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q87 : Q 87 := h88.core (by norm_num)

lemma q90 : Q 90 := Fl.q (by norm_num) (haveI : Fact (Nat.Prime 89) := ⟨by norm_num⟩; conf (p := 89) (by norm_num)) (by norm_num)

lemma q91 : Q 91 := h92.core (by norm_num)

lemma q94 : Q 94 := Fl.comb (m := 92) (k := 2) h92.fl (1199/125) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q95 : Q 95 := h96.core (by norm_num)

lemma q98 : Q 98 := Fl.q (by norm_num) (haveI : Fact (Nat.Prime 97) := ⟨by norm_num⟩; conf (p := 97) (by norm_num)) (by norm_num)

lemma q99 : Q 99 := h100.core (by norm_num)

lemma q102 : Q 102 := Fl.q (by norm_num) (haveI : Fact (Nat.Prime 101) := ⟨by norm_num⟩; conf (p := 101) (by norm_num)) (by norm_num)

lemma q103 : Q 103 := h104.core (by norm_num)

lemma q106 : Q 106 := Fl.comb (m := 104) (k := 2) h104.fl (10199/1000) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q107 : Q 107 := h108.core (by norm_num)

lemma q110 : Q 110 := Fl.q (by norm_num) (haveI : Fact (Nat.Prime 109) := ⟨by norm_num⟩; conf (p := 109) (by norm_num)) (by norm_num)

lemma q111 : Q 111 := h112.core (by norm_num)

lemma q114 : Q 114 := Fl.q (by norm_num) (haveI : Fact (Nat.Prime 113) := ⟨by norm_num⟩; conf (p := 113) (by norm_num)) (by norm_num)

lemma q115 : Q 115 := h116.core (by norm_num)

lemma q118 : Q 118 := Fl.comb (m := 116) (k := 2) h116.fl (10771/1000) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q119 : Q 119 := h120.core (by norm_num)

lemma q122 : Q 122 := Fl.comb (m := 120) (k := 2) h120.fl (2191/200) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q123 : Q 123 := h124.core (by norm_num)

lemma q126 : Q 126 := Fl.comb (m := 124) (k := 2) h124.fl (1392/125) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q127 : Q 127 := h128.core (by norm_num)

lemma q130 : Q 130 := Fl.comb (m := 128) (k := 2) h128.fl (5657/500) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q131 : Q 131 := h132.core (by norm_num)

lemma q134 : Q 134 := Fl.comb (m := 132) (k := 2) h132.fl (1149/100) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q135 : Q 135 := h136.core (by norm_num)

lemma q138 : Q 138 := Fl.q (by norm_num) (haveI : Fact (Nat.Prime 137) := ⟨by norm_num⟩; conf (p := 137) (by norm_num)) (by norm_num)

lemma q139 : Q 139 := h140.core (by norm_num)

lemma q142 : Q 142 := Fl.comb (m := 140) (k := 2) h140.fl (11833/1000) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q143 : Q 143 := h144.core (by norm_num)

lemma q147 : Q 147 := h148.core (by norm_num)

lemma q151 : Q 151 := h152.core (by norm_num)

lemma q155 : Q 155 := Fl.comb (m := 154) (k := 1) f154 (12939/1000) s1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q156 : Q 156 := Fl.q (by norm_num) f156 (by norm_num)

lemma q157 : Q 157 := Fl.comb (m := 156) (k := 1) f156 (6533/500) s1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q158 : Q 158 := Fl.q (by norm_num) (haveI : Fact (Nat.Prime 157) := ⟨by norm_num⟩; conf (p := 157) (by norm_num)) (by norm_num)

lemma q159 : Q 159 := h160.core (by norm_num)

lemma q163 : Q 163 := h164.core (by norm_num)

lemma q167 : Q 167 := h168.core (by norm_num)

lemma q171 : Q 171 := Fl.comb (m := 170) (k := 1) f170 (13677/1000) s1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q172 : Q 172 := Fl.q (by norm_num) f172 (by norm_num)

lemma q173 : Q 173 := Fl.comb (m := 172) (k := 1) f172 (13787/1000) s1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q174 : Q 174 := Fl.q (by norm_num) (haveI : Fact (Nat.Prime 173) := ⟨by norm_num⟩; conf (p := 173) (by norm_num)) (by norm_num)

lemma q175 : Q 175 := h176.core (by norm_num)

lemma q179 : Q 179 := h180.core (by norm_num)

lemma q183 : Q 183 := h184.core (by norm_num)

lemma q187 : Q 187 := Fl.comb (m := 184) (k := 3) h184.fl (2713/200) s3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q188 : Q 188 := Fl.q (by norm_num) f188 (by norm_num)

lemma q189 : Q 189 := Fl.comb (m := 188) (k := 1) f188 (7217/500) s1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q190 : Q 190 := Fl.comb (m := 188) (k := 2) f188 (7217/500) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q191 : Q 191 := h192.core (by norm_num)

lemma q195 : Q 195 := h196.core (by norm_num)

lemma q199 : Q 199 := h200.core (by norm_num)

lemma q203 : Q 203 := h204.core (by norm_num)

lemma q207 : Q 207 := h208.core (by norm_num)

lemma q211 : Q 211 := h212.core (by norm_num)

lemma q215 : Q 215 := h216.core (by norm_num)

lemma q236 : Q 236 := Fl.comb (m := 234) (k := 2) (haveI : Fact (Nat.Prime 233) := ⟨by norm_num⟩; conf (p := 233) (by norm_num)) (1533/100) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q237 : Q 237 := Fl.comb (m := 234) (k := 3) (haveI : Fact (Nat.Prime 233) := ⟨by norm_num⟩; conf (p := 233) (by norm_num)) (1533/100) s3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q238 : Q 238 := Fl.q (by norm_num) f238 (by norm_num)

lemma q239 : Q 239 := h240.core (by norm_num)

lemma q244 : Q 244 := Fl.comb (m := 242) (k := 2) (haveI : Fact (Nat.Prime 241) := ⟨by norm_num⟩; conf (p := 241) (by norm_num)) (15589/1000) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q245 : Q 245 := Fl.comb (m := 242) (k := 3) (haveI : Fact (Nat.Prime 241) := ⟨by norm_num⟩; conf (p := 241) (by norm_num)) (15589/1000) s3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q246 : Q 246 := Fl.comb (m := 242) (k := 4) (haveI : Fact (Nat.Prime 241) := ⟨by norm_num⟩; conf (p := 241) (by norm_num)) (15589/1000) s4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q247 : Q 247 := h248.core (by norm_num)

lemma q260 : Q 260 := Fl.comb (m := 258) (k := 2) (haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩; conf (p := 257) (by norm_num)) (8047/500) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q261 : Q 261 := Fl.comb (m := 258) (k := 3) (haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩; conf (p := 257) (by norm_num)) (8047/500) s3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q262 : Q 262 := Fl.comb (m := 258) (k := 4) (haveI : Fact (Nat.Prime 257) := ⟨by norm_num⟩; conf (p := 257) (by norm_num)) (8047/500) s4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q263 : Q 263 := h264.core (by norm_num)

lemma q268 : Q 268 := Fl.q (by norm_num) f268 (by norm_num)

lemma q269 : Q 269 := Fl.comb (m := 268) (k := 1) f268 (17369/1000) s1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q270 : Q 270 := Fl.q (by norm_num) (haveI : Fact (Nat.Prime 269) := ⟨by norm_num⟩; conf (p := 269) (by norm_num)) (by norm_num)

lemma q271 : Q 271 := h272.core (by norm_num)

lemma q293 : Q 293 := Fl.comb (m := 292) (k := 1) f146.double (2271/125) s1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q294 : Q 294 := Fl.q (by norm_num) (haveI : Fact (Nat.Prime 293) := ⟨by norm_num⟩; conf (p := 293) (by norm_num)) (by norm_num)

lemma q295 : Q 295 := h296.core (by norm_num)

lemma q325 : Q 325 := Fl.comb (m := 320) (k := 5) h320.fl (17889/1000) s5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q326 : Q 326 := Fl.comb (m := 320) (k := 6) h320.fl (17889/1000) s6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q327 : Q 327 := h328.core (by norm_num)

lemma q341 : Q 341 := Fl.comb (m := 338) (k := 3) (haveI : Fact (Nat.Prime 337) := ⟨by norm_num⟩; conf (p := 337) (by norm_num)) (18413/1000) s3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q342 : Q 342 := Fl.comb (m := 340) (k := 2) f170.double (9671/500) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q343 : Q 343 := Fl.comb (m := 338) (k := 5) (haveI : Fact (Nat.Prime 337) := ⟨by norm_num⟩; conf (p := 337) (by norm_num)) (18413/1000) s5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q344 : Q 344 := Fl.q (by norm_num) f172.double (by norm_num)

lemma q345 : Q 345 := Fl.comb (m := 344) (k := 1) f172.double (19497/1000) s1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q346 : Q 346 := Fl.comb (m := 344) (k := 2) f172.double (19497/1000) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q347 : Q 347 := h348.core (by norm_num)

lemma q357 : Q 357 := Fl.comb (m := 354) (k := 3) (haveI : Fact (Nat.Prime 353) := ⟨by norm_num⟩; conf (p := 353) (by norm_num)) (9421/500) s3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q358 : Q 358 := Fl.comb (m := 354) (k := 4) (haveI : Fact (Nat.Prime 353) := ⟨by norm_num⟩; conf (p := 353) (by norm_num)) (9421/500) s4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q359 : Q 359 := h360.core (by norm_num)

lemma q374 : Q 374 := Fl.q (by norm_num) (haveI : Fact (Nat.Prime 373) := ⟨by norm_num⟩; conf (p := 373) (by norm_num)) (by norm_num)

lemma q375 : Q 375 := Fl.comb (m := 374) (k := 1) (haveI : Fact (Nat.Prime 373) := ⟨by norm_num⟩; conf (p := 373) (by norm_num)) (3873/200) s1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q376 : Q 376 := Fl.q (by norm_num) f188.double (by norm_num)

lemma q377 : Q 377 := Fl.comb (m := 374) (k := 3) (haveI : Fact (Nat.Prime 373) := ⟨by norm_num⟩; conf (p := 373) (by norm_num)) (3873/200) s3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q378 : Q 378 := Fl.comb (m := 374) (k := 4) (haveI : Fact (Nat.Prime 373) := ⟨by norm_num⟩; conf (p := 373) (by norm_num)) (3873/200) s4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q379 : Q 379 := h380.core (by norm_num)

lemma q406 : Q 406 := Fl.comb (m := 402) (k := 4) (haveI : Fact (Nat.Prime 401) := ⟨by norm_num⟩; conf (p := 401) (by norm_num)) (803/40) s4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q407 : Q 407 := h408.core (by norm_num)

lemma q414 : Q 414 := Fl.comb (m := 410) (k := 4) (haveI : Fact (Nat.Prime 409) := ⟨by norm_num⟩; conf (p := 409) (by norm_num)) (10137/500) s4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q415 : Q 415 := h416.core (by norm_num)

lemma q430 : Q 430 := Fl.comb (m := 424) (k := 6) h424.fl (2574/125) s6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q431 : Q 431 := h432.core (by norm_num)

lemma q439 : Q 439 := h440.core (by norm_num)

lemma q455 : Q 455 := h456.core (by norm_num)

lemma q475 : Q 475 := Fl.comb (m := 468) (k := 7) h468.fl (10817/500) s7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q476 : Q 476 := Fl.q (by norm_num) f238.double (by norm_num)

lemma q477 : Q 477 := Fl.comb (m := 476) (k := 1) f238.double (23251/1000) s1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q478 : Q 478 := Fl.comb (m := 476) (k := 2) f238.double (23251/1000) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q479 : Q 479 := h480.core (by norm_num)

lemma q536 : Q 536 := Fl.q (by norm_num) f268.double (by norm_num)

lemma q537 : Q 537 := Fl.comb (m := 536) (k := 1) f268.double (24563/1000) s1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q538 : Q 538 := Fl.comb (m := 536) (k := 2) f268.double (24563/1000) s2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q539 : Q 539 := h540.core (by norm_num)

lemma q585 : Q 585 := Fl.comb (m := 578) (k := 7) (haveI : Fact (Nat.Prime 577) := ⟨by norm_num⟩; conf (p := 577) (by norm_num)) (24063/1000) s7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q586 : Q 586 := Fl.comb (m := 578) (k := 8) (haveI : Fact (Nat.Prime 577) := ⟨by norm_num⟩; conf (p := 577) (by norm_num)) (24063/1000) s8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q587 : Q 587 := h588.core (by norm_num)

lemma q718 : Q 718 := Fl.comb (m := 710) (k := 8) (haveI : Fact (Nat.Prime 709) := ⟨by norm_num⟩; conf (p := 709) (by norm_num)) (5333/200) s8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma q719 : Q 719 := h720.core (by norm_num)

lemma q1079 : Q 1079 := h1080.core (by norm_num)

lemma smallQ : ∀ u, 1 ≤ u → u ≤ 15 → Q u := by
  intro u h1 h2
  interval_cases u
  · exact q1
  · exact q2
  · exact q3
  · exact q4
  · exact q5
  · exact q6
  · exact q7
  · exact q8
  · exact q9
  · exact q10
  · exact q11
  · exact q12
  · exact q13
  · exact q14
  · exact q15

lemma r0 (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 24) : Q n := by
  · rcases Nat.lt_or_ge n 13 with h | h
    · rcases Nat.lt_or_ge n 7 with h | h
      · rcases Nat.lt_or_ge n 4 with h | h
        · rcases Nat.lt_or_ge n 2 with h | h
          · obtain rfl : n = 1 := by omega
            exact q1
          · rcases Nat.lt_or_ge n 3 with h | h
            · obtain rfl : n = 2 := by omega
              exact q2
            · obtain rfl : n = 3 := by omega
              exact q3
        · rcases Nat.lt_or_ge n 5 with h | h
          · obtain rfl : n = 4 := by omega
            exact q4
          · rcases Nat.lt_or_ge n 6 with h | h
            · obtain rfl : n = 5 := by omega
              exact q5
            · obtain rfl : n = 6 := by omega
              exact q6
      · rcases Nat.lt_or_ge n 10 with h | h
        · rcases Nat.lt_or_ge n 8 with h | h
          · obtain rfl : n = 7 := by omega
            exact q7
          · rcases Nat.lt_or_ge n 9 with h | h
            · obtain rfl : n = 8 := by omega
              exact q8
            · obtain rfl : n = 9 := by omega
              exact q9
        · rcases Nat.lt_or_ge n 11 with h | h
          · obtain rfl : n = 10 := by omega
            exact q10
          · rcases Nat.lt_or_ge n 12 with h | h
            · obtain rfl : n = 11 := by omega
              exact q11
            · obtain rfl : n = 12 := by omega
              exact q12
    · rcases Nat.lt_or_ge n 19 with h | h
      · rcases Nat.lt_or_ge n 16 with h | h
        · rcases Nat.lt_or_ge n 14 with h | h
          · obtain rfl : n = 13 := by omega
            exact q13
          · rcases Nat.lt_or_ge n 15 with h | h
            · obtain rfl : n = 14 := by omega
              exact q14
            · obtain rfl : n = 15 := by omega
              exact q15
        · rcases Nat.lt_or_ge n 17 with h | h
          · obtain rfl : n = 16 := by omega
            exact q16
          · rcases Nat.lt_or_ge n 18 with h | h
            · obtain rfl : n = 17 := by omega
              exact q17
            · obtain rfl : n = 18 := by omega
              exact q18
      · rcases Nat.lt_or_ge n 22 with h | h
        · rcases Nat.lt_or_ge n 20 with h | h
          · obtain rfl : n = 19 := by omega
            exact q19
          · rcases Nat.lt_or_ge n 21 with h | h
            · obtain rfl : n = 20 := by omega
              exact q20
            · obtain rfl : n = 21 := by omega
              exact q21
        · rcases Nat.lt_or_ge n 23 with h | h
          · obtain rfl : n = 22 := by omega
            exact q22
          · rcases Nat.lt_or_ge n 24 with h | h
            · obtain rfl : n = 23 := by omega
              exact q23
            · obtain rfl : n = 24 := by omega
              exact q24

lemma r1 (n : ℕ) (h1 : 25 ≤ n) (h2 : n ≤ 48) : Q n := by
  · rcases Nat.lt_or_ge n 37 with h | h
    · rcases Nat.lt_or_ge n 31 with h | h
      · rcases Nat.lt_or_ge n 28 with h | h
        · rcases Nat.lt_or_ge n 26 with h | h
          · obtain rfl : n = 25 := by omega
            exact q25
          · rcases Nat.lt_or_ge n 27 with h | h
            · obtain rfl : n = 26 := by omega
              exact q26
            · obtain rfl : n = 27 := by omega
              exact q27
        · rcases Nat.lt_or_ge n 29 with h | h
          · obtain rfl : n = 28 := by omega
            exact q28
          · rcases Nat.lt_or_ge n 30 with h | h
            · obtain rfl : n = 29 := by omega
              exact q29
            · obtain rfl : n = 30 := by omega
              exact q30
      · rcases Nat.lt_or_ge n 34 with h | h
        · rcases Nat.lt_or_ge n 32 with h | h
          · obtain rfl : n = 31 := by omega
            exact q31
          · rcases Nat.lt_or_ge n 33 with h | h
            · obtain rfl : n = 32 := by omega
              exact q32
            · obtain rfl : n = 33 := by omega
              exact q33
        · rcases Nat.lt_or_ge n 35 with h | h
          · obtain rfl : n = 34 := by omega
            exact q34
          · rcases Nat.lt_or_ge n 36 with h | h
            · obtain rfl : n = 35 := by omega
              exact q35
            · obtain rfl : n = 36 := by omega
              exact q36
    · rcases Nat.lt_or_ge n 43 with h | h
      · rcases Nat.lt_or_ge n 40 with h | h
        · rcases Nat.lt_or_ge n 38 with h | h
          · obtain rfl : n = 37 := by omega
            exact q37
          · rcases Nat.lt_or_ge n 39 with h | h
            · obtain rfl : n = 38 := by omega
              exact q38
            · obtain rfl : n = 39 := by omega
              exact q39
        · rcases Nat.lt_or_ge n 41 with h | h
          · obtain rfl : n = 40 := by omega
            exact q40
          · rcases Nat.lt_or_ge n 42 with h | h
            · obtain rfl : n = 41 := by omega
              exact q41
            · obtain rfl : n = 42 := by omega
              exact q42
      · rcases Nat.lt_or_ge n 46 with h | h
        · rcases Nat.lt_or_ge n 44 with h | h
          · obtain rfl : n = 43 := by omega
            exact q43
          · rcases Nat.lt_or_ge n 45 with h | h
            · obtain rfl : n = 44 := by omega
              exact q44
            · obtain rfl : n = 45 := by omega
              exact q45
        · rcases Nat.lt_or_ge n 47 with h | h
          · obtain rfl : n = 46 := by omega
            exact q46
          · rcases Nat.lt_or_ge n 48 with h | h
            · obtain rfl : n = 47 := by omega
              exact q47
            · obtain rfl : n = 48 := by omega
              exact q48

lemma r2 (n : ℕ) (h1 : 49 ≤ n) (h2 : n ≤ 73) : Q n := by
  · rcases Nat.lt_or_ge n 61 with h | h
    · rcases Nat.lt_or_ge n 55 with h | h
      · rcases Nat.lt_or_ge n 52 with h | h
        · rcases Nat.lt_or_ge n 50 with h | h
          · obtain rfl : n = 49 := by omega
            exact q49
          · rcases Nat.lt_or_ge n 51 with h | h
            · obtain rfl : n = 50 := by omega
              exact q50
            · obtain rfl : n = 51 := by omega
              exact q51
        · rcases Nat.lt_or_ge n 53 with h | h
          · obtain rfl : n = 52 := by omega
            exact q52
          · rcases Nat.lt_or_ge n 54 with h | h
            · obtain rfl : n = 53 := by omega
              exact q53
            · obtain rfl : n = 54 := by omega
              exact q54
      · rcases Nat.lt_or_ge n 58 with h | h
        · rcases Nat.lt_or_ge n 56 with h | h
          · obtain rfl : n = 55 := by omega
            exact q55
          · rcases Nat.lt_or_ge n 57 with h | h
            · obtain rfl : n = 56 := by omega
              exact q56
            · obtain rfl : n = 57 := by omega
              exact q57
        · rcases Nat.lt_or_ge n 59 with h | h
          · obtain rfl : n = 58 := by omega
            exact q58
          · rcases Nat.lt_or_ge n 60 with h | h
            · obtain rfl : n = 59 := by omega
              exact q59
            · obtain rfl : n = 60 := by omega
              exact q60
    · rcases Nat.lt_or_ge n 67 with h | h
      · rcases Nat.lt_or_ge n 64 with h | h
        · rcases Nat.lt_or_ge n 62 with h | h
          · obtain rfl : n = 61 := by omega
            exact q61
          · rcases Nat.lt_or_ge n 63 with h | h
            · obtain rfl : n = 62 := by omega
              exact q62
            · obtain rfl : n = 63 := by omega
              exact q63
        · rcases Nat.lt_or_ge n 65 with h | h
          · obtain rfl : n = 64 := by omega
            exact q64
          · rcases Nat.lt_or_ge n 66 with h | h
            · obtain rfl : n = 65 := by omega
              exact q65
            · obtain rfl : n = 66 := by omega
              exact q66
      · rcases Nat.lt_or_ge n 70 with h | h
        · rcases Nat.lt_or_ge n 68 with h | h
          · obtain rfl : n = 67 := by omega
            exact q67
          · rcases Nat.lt_or_ge n 69 with h | h
            · obtain rfl : n = 68 := by omega
              exact q68
            · obtain rfl : n = 69 := by omega
              exact q69
        · rcases Nat.lt_or_ge n 71 with h | h
          · obtain rfl : n = 70 := by omega
            exact q70
          · rcases Nat.lt_or_ge n 72 with h | h
            · obtain rfl : n = 71 := by omega
              exact q71
            · exact h72.range (by norm_num) smallQ (by omega) (by omega) (by omega)

lemma r3 (n : ℕ) (h1 : 74 ≤ n) (h2 : n ≤ 105) : Q n := by
  · rcases Nat.lt_or_ge n 90 with h | h
    · rcases Nat.lt_or_ge n 82 with h | h
      · rcases Nat.lt_or_ge n 78 with h | h
        · rcases Nat.lt_or_ge n 75 with h | h
          · obtain rfl : n = 74 := by omega
            exact q74
          · rcases Nat.lt_or_ge n 76 with h | h
            · obtain rfl : n = 75 := by omega
              exact q75
            · exact h76.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 79 with h | h
          · obtain rfl : n = 78 := by omega
            exact q78
          · rcases Nat.lt_or_ge n 80 with h | h
            · obtain rfl : n = 79 := by omega
              exact q79
            · exact h80.range (by norm_num) smallQ (by omega) (by omega) (by omega)
      · rcases Nat.lt_or_ge n 86 with h | h
        · rcases Nat.lt_or_ge n 83 with h | h
          · obtain rfl : n = 82 := by omega
            exact q82
          · rcases Nat.lt_or_ge n 84 with h | h
            · obtain rfl : n = 83 := by omega
              exact q83
            · exact h84.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 87 with h | h
          · obtain rfl : n = 86 := by omega
            exact q86
          · rcases Nat.lt_or_ge n 88 with h | h
            · obtain rfl : n = 87 := by omega
              exact q87
            · exact h88.range (by norm_num) smallQ (by omega) (by omega) (by omega)
    · rcases Nat.lt_or_ge n 98 with h | h
      · rcases Nat.lt_or_ge n 94 with h | h
        · rcases Nat.lt_or_ge n 91 with h | h
          · obtain rfl : n = 90 := by omega
            exact q90
          · rcases Nat.lt_or_ge n 92 with h | h
            · obtain rfl : n = 91 := by omega
              exact q91
            · exact h92.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 95 with h | h
          · obtain rfl : n = 94 := by omega
            exact q94
          · rcases Nat.lt_or_ge n 96 with h | h
            · obtain rfl : n = 95 := by omega
              exact q95
            · exact h96.range (by norm_num) smallQ (by omega) (by omega) (by omega)
      · rcases Nat.lt_or_ge n 102 with h | h
        · rcases Nat.lt_or_ge n 99 with h | h
          · obtain rfl : n = 98 := by omega
            exact q98
          · rcases Nat.lt_or_ge n 100 with h | h
            · obtain rfl : n = 99 := by omega
              exact q99
            · exact h100.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 103 with h | h
          · obtain rfl : n = 102 := by omega
            exact q102
          · rcases Nat.lt_or_ge n 104 with h | h
            · obtain rfl : n = 103 := by omega
              exact q103
            · exact h104.range (by norm_num) smallQ (by omega) (by omega) (by omega)

lemma r4 (n : ℕ) (h1 : 106 ≤ n) (h2 : n ≤ 137) : Q n := by
  · rcases Nat.lt_or_ge n 122 with h | h
    · rcases Nat.lt_or_ge n 114 with h | h
      · rcases Nat.lt_or_ge n 110 with h | h
        · rcases Nat.lt_or_ge n 107 with h | h
          · obtain rfl : n = 106 := by omega
            exact q106
          · rcases Nat.lt_or_ge n 108 with h | h
            · obtain rfl : n = 107 := by omega
              exact q107
            · exact h108.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 111 with h | h
          · obtain rfl : n = 110 := by omega
            exact q110
          · rcases Nat.lt_or_ge n 112 with h | h
            · obtain rfl : n = 111 := by omega
              exact q111
            · exact h112.range (by norm_num) smallQ (by omega) (by omega) (by omega)
      · rcases Nat.lt_or_ge n 118 with h | h
        · rcases Nat.lt_or_ge n 115 with h | h
          · obtain rfl : n = 114 := by omega
            exact q114
          · rcases Nat.lt_or_ge n 116 with h | h
            · obtain rfl : n = 115 := by omega
              exact q115
            · exact h116.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 119 with h | h
          · obtain rfl : n = 118 := by omega
            exact q118
          · rcases Nat.lt_or_ge n 120 with h | h
            · obtain rfl : n = 119 := by omega
              exact q119
            · exact h120.range (by norm_num) smallQ (by omega) (by omega) (by omega)
    · rcases Nat.lt_or_ge n 130 with h | h
      · rcases Nat.lt_or_ge n 126 with h | h
        · rcases Nat.lt_or_ge n 123 with h | h
          · obtain rfl : n = 122 := by omega
            exact q122
          · rcases Nat.lt_or_ge n 124 with h | h
            · obtain rfl : n = 123 := by omega
              exact q123
            · exact h124.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 127 with h | h
          · obtain rfl : n = 126 := by omega
            exact q126
          · rcases Nat.lt_or_ge n 128 with h | h
            · obtain rfl : n = 127 := by omega
              exact q127
            · exact h128.range (by norm_num) smallQ (by omega) (by omega) (by omega)
      · rcases Nat.lt_or_ge n 134 with h | h
        · rcases Nat.lt_or_ge n 131 with h | h
          · obtain rfl : n = 130 := by omega
            exact q130
          · rcases Nat.lt_or_ge n 132 with h | h
            · obtain rfl : n = 131 := by omega
              exact q131
            · exact h132.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 135 with h | h
          · obtain rfl : n = 134 := by omega
            exact q134
          · rcases Nat.lt_or_ge n 136 with h | h
            · obtain rfl : n = 135 := by omega
              exact q135
            · exact h136.range (by norm_num) smallQ (by omega) (by omega) (by omega)

lemma r5 (n : ℕ) (h1 : 138 ≤ n) (h2 : n ≤ 174) : Q n := by
  · rcases Nat.lt_or_ge n 157 with h | h
    · rcases Nat.lt_or_ge n 147 with h | h
      · rcases Nat.lt_or_ge n 142 with h | h
        · rcases Nat.lt_or_ge n 139 with h | h
          · obtain rfl : n = 138 := by omega
            exact q138
          · rcases Nat.lt_or_ge n 140 with h | h
            · obtain rfl : n = 139 := by omega
              exact q139
            · exact h140.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 143 with h | h
          · obtain rfl : n = 142 := by omega
            exact q142
          · rcases Nat.lt_or_ge n 144 with h | h
            · obtain rfl : n = 143 := by omega
              exact q143
            · exact h144.range (by norm_num) smallQ (by omega) (by omega) (by omega)
      · rcases Nat.lt_or_ge n 152 with h | h
        · rcases Nat.lt_or_ge n 148 with h | h
          · obtain rfl : n = 147 := by omega
            exact q147
          · rcases Nat.lt_or_ge n 151 with h | h
            · exact h148.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · obtain rfl : n = 151 := by omega
              exact q151
        · rcases Nat.lt_or_ge n 155 with h | h
          · exact h152.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 156 with h | h
            · obtain rfl : n = 155 := by omega
              exact q155
            · obtain rfl : n = 156 := by omega
              exact q156
    · rcases Nat.lt_or_ge n 167 with h | h
      · rcases Nat.lt_or_ge n 160 with h | h
        · rcases Nat.lt_or_ge n 158 with h | h
          · obtain rfl : n = 157 := by omega
            exact q157
          · rcases Nat.lt_or_ge n 159 with h | h
            · obtain rfl : n = 158 := by omega
              exact q158
            · obtain rfl : n = 159 := by omega
              exact q159
        · rcases Nat.lt_or_ge n 163 with h | h
          · exact h160.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 164 with h | h
            · obtain rfl : n = 163 := by omega
              exact q163
            · exact h164.range (by norm_num) smallQ (by omega) (by omega) (by omega)
      · rcases Nat.lt_or_ge n 172 with h | h
        · rcases Nat.lt_or_ge n 168 with h | h
          · obtain rfl : n = 167 := by omega
            exact q167
          · rcases Nat.lt_or_ge n 171 with h | h
            · exact h168.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · obtain rfl : n = 171 := by omega
              exact q171
        · rcases Nat.lt_or_ge n 173 with h | h
          · obtain rfl : n = 172 := by omega
            exact q172
          · rcases Nat.lt_or_ge n 174 with h | h
            · obtain rfl : n = 173 := by omega
              exact q173
            · obtain rfl : n = 174 := by omega
              exact q174

lemma r6 (n : ℕ) (h1 : 175 ≤ n) (h2 : n ≤ 219) : Q n := by
  · rcases Nat.lt_or_ge n 195 with h | h
    · rcases Nat.lt_or_ge n 187 with h | h
      · rcases Nat.lt_or_ge n 180 with h | h
        · rcases Nat.lt_or_ge n 176 with h | h
          · obtain rfl : n = 175 := by omega
            exact q175
          · rcases Nat.lt_or_ge n 179 with h | h
            · exact h176.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · obtain rfl : n = 179 := by omega
              exact q179
        · rcases Nat.lt_or_ge n 183 with h | h
          · exact h180.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 184 with h | h
            · obtain rfl : n = 183 := by omega
              exact q183
            · exact h184.range (by norm_num) smallQ (by omega) (by omega) (by omega)
      · rcases Nat.lt_or_ge n 190 with h | h
        · rcases Nat.lt_or_ge n 188 with h | h
          · obtain rfl : n = 187 := by omega
            exact q187
          · rcases Nat.lt_or_ge n 189 with h | h
            · obtain rfl : n = 188 := by omega
              exact q188
            · obtain rfl : n = 189 := by omega
              exact q189
        · rcases Nat.lt_or_ge n 191 with h | h
          · obtain rfl : n = 190 := by omega
            exact q190
          · rcases Nat.lt_or_ge n 192 with h | h
            · obtain rfl : n = 191 := by omega
              exact q191
            · exact h192.range (by norm_num) smallQ (by omega) (by omega) (by omega)
    · rcases Nat.lt_or_ge n 207 with h | h
      · rcases Nat.lt_or_ge n 200 with h | h
        · rcases Nat.lt_or_ge n 196 with h | h
          · obtain rfl : n = 195 := by omega
            exact q195
          · rcases Nat.lt_or_ge n 199 with h | h
            · exact h196.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · obtain rfl : n = 199 := by omega
              exact q199
        · rcases Nat.lt_or_ge n 203 with h | h
          · exact h200.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 204 with h | h
            · obtain rfl : n = 203 := by omega
              exact q203
            · exact h204.range (by norm_num) smallQ (by omega) (by omega) (by omega)
      · rcases Nat.lt_or_ge n 212 with h | h
        · rcases Nat.lt_or_ge n 208 with h | h
          · obtain rfl : n = 207 := by omega
            exact q207
          · rcases Nat.lt_or_ge n 211 with h | h
            · exact h208.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · obtain rfl : n = 211 := by omega
              exact q211
        · rcases Nat.lt_or_ge n 215 with h | h
          · exact h212.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 216 with h | h
            · obtain rfl : n = 215 := by omega
              exact q215
            · exact h216.range (by norm_num) smallQ (by omega) (by omega) (by omega)

lemma r7 (n : ℕ) (h1 : 220 ≤ n) (h2 : n ≤ 270) : Q n := by
  · rcases Nat.lt_or_ge n 247 with h | h
    · rcases Nat.lt_or_ge n 238 with h | h
      · rcases Nat.lt_or_ge n 232 with h | h
        · rcases Nat.lt_or_ge n 224 with h | h
          · exact h220.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 228 with h | h
            · exact h224.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h228.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 236 with h | h
          · exact h232.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 237 with h | h
            · obtain rfl : n = 236 := by omega
              exact q236
            · obtain rfl : n = 237 := by omega
              exact q237
      · rcases Nat.lt_or_ge n 244 with h | h
        · rcases Nat.lt_or_ge n 239 with h | h
          · obtain rfl : n = 238 := by omega
            exact q238
          · rcases Nat.lt_or_ge n 240 with h | h
            · obtain rfl : n = 239 := by omega
              exact q239
            · exact h240.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 245 with h | h
          · obtain rfl : n = 244 := by omega
            exact q244
          · rcases Nat.lt_or_ge n 246 with h | h
            · obtain rfl : n = 245 := by omega
              exact q245
            · obtain rfl : n = 246 := by omega
              exact q246
    · rcases Nat.lt_or_ge n 262 with h | h
      · rcases Nat.lt_or_ge n 256 with h | h
        · rcases Nat.lt_or_ge n 248 with h | h
          · obtain rfl : n = 247 := by omega
            exact q247
          · rcases Nat.lt_or_ge n 252 with h | h
            · exact h248.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h252.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 260 with h | h
          · exact h256.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 261 with h | h
            · obtain rfl : n = 260 := by omega
              exact q260
            · obtain rfl : n = 261 := by omega
              exact q261
      · rcases Nat.lt_or_ge n 268 with h | h
        · rcases Nat.lt_or_ge n 263 with h | h
          · obtain rfl : n = 262 := by omega
            exact q262
          · rcases Nat.lt_or_ge n 264 with h | h
            · obtain rfl : n = 263 := by omega
              exact q263
            · exact h264.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 269 with h | h
          · obtain rfl : n = 268 := by omega
            exact q268
          · rcases Nat.lt_or_ge n 270 with h | h
            · obtain rfl : n = 269 := by omega
              exact q269
            · obtain rfl : n = 270 := by omega
              exact q270

lemma r8 (n : ℕ) (h1 : 271 ≤ n) (h2 : n ≤ 342) : Q n := by
  · rcases Nat.lt_or_ge n 309 with h | h
    · rcases Nat.lt_or_ge n 293 with h | h
      · rcases Nat.lt_or_ge n 280 with h | h
        · rcases Nat.lt_or_ge n 272 with h | h
          · obtain rfl : n = 271 := by omega
            exact q271
          · rcases Nat.lt_or_ge n 276 with h | h
            · exact h272.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h276.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 284 with h | h
          · exact h280.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 288 with h | h
            · exact h284.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h288.range (by norm_num) smallQ (by omega) (by omega) (by omega)
      · rcases Nat.lt_or_ge n 296 with h | h
        · rcases Nat.lt_or_ge n 294 with h | h
          · obtain rfl : n = 293 := by omega
            exact q293
          · rcases Nat.lt_or_ge n 295 with h | h
            · obtain rfl : n = 294 := by omega
              exact q294
            · obtain rfl : n = 295 := by omega
              exact q295
        · rcases Nat.lt_or_ge n 301 with h | h
          · exact h296.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 305 with h | h
            · exact h300.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h304.range (by norm_num) smallQ (by omega) (by omega) (by omega)
    · rcases Nat.lt_or_ge n 327 with h | h
      · rcases Nat.lt_or_ge n 321 with h | h
        · rcases Nat.lt_or_ge n 313 with h | h
          · exact h308.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 317 with h | h
            · exact h312.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h316.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 325 with h | h
          · exact h320.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 326 with h | h
            · obtain rfl : n = 325 := by omega
              exact q325
            · obtain rfl : n = 326 := by omega
              exact q326
      · rcases Nat.lt_or_ge n 337 with h | h
        · rcases Nat.lt_or_ge n 328 with h | h
          · obtain rfl : n = 327 := by omega
            exact q327
          · rcases Nat.lt_or_ge n 333 with h | h
            · exact h328.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h332.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 341 with h | h
          · exact h336.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 342 with h | h
            · obtain rfl : n = 341 := by omega
              exact q341
            · obtain rfl : n = 342 := by omega
              exact q342

lemma r9 (n : ℕ) (h1 : 343 ≤ n) (h2 : n ≤ 400) : Q n := by
  · rcases Nat.lt_or_ge n 369 with h | h
    · rcases Nat.lt_or_ge n 353 with h | h
      · rcases Nat.lt_or_ge n 346 with h | h
        · rcases Nat.lt_or_ge n 344 with h | h
          · obtain rfl : n = 343 := by omega
            exact q343
          · rcases Nat.lt_or_ge n 345 with h | h
            · obtain rfl : n = 344 := by omega
              exact q344
            · obtain rfl : n = 345 := by omega
              exact q345
        · rcases Nat.lt_or_ge n 347 with h | h
          · obtain rfl : n = 346 := by omega
            exact q346
          · rcases Nat.lt_or_ge n 348 with h | h
            · obtain rfl : n = 347 := by omega
              exact q347
            · exact h348.range (by norm_num) smallQ (by omega) (by omega) (by omega)
      · rcases Nat.lt_or_ge n 359 with h | h
        · rcases Nat.lt_or_ge n 357 with h | h
          · exact h352.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 358 with h | h
            · obtain rfl : n = 357 := by omega
              exact q357
            · obtain rfl : n = 358 := by omega
              exact q358
        · rcases Nat.lt_or_ge n 360 with h | h
          · obtain rfl : n = 359 := by omega
            exact q359
          · rcases Nat.lt_or_ge n 365 with h | h
            · exact h360.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h364.range (by norm_num) smallQ (by omega) (by omega) (by omega)
    · rcases Nat.lt_or_ge n 379 with h | h
      · rcases Nat.lt_or_ge n 376 with h | h
        · rcases Nat.lt_or_ge n 374 with h | h
          · exact h368.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 375 with h | h
            · obtain rfl : n = 374 := by omega
              exact q374
            · obtain rfl : n = 375 := by omega
              exact q375
        · rcases Nat.lt_or_ge n 377 with h | h
          · obtain rfl : n = 376 := by omega
            exact q376
          · rcases Nat.lt_or_ge n 378 with h | h
            · obtain rfl : n = 377 := by omega
              exact q377
            · obtain rfl : n = 378 := by omega
              exact q378
      · rcases Nat.lt_or_ge n 389 with h | h
        · rcases Nat.lt_or_ge n 380 with h | h
          · obtain rfl : n = 379 := by omega
            exact q379
          · rcases Nat.lt_or_ge n 385 with h | h
            · exact h380.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h384.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 393 with h | h
          · exact h388.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 397 with h | h
            · exact h392.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h396.range (by norm_num) smallQ (by omega) (by omega) (by omega)

lemma r10 (n : ℕ) (h1 : 401 ≤ n) (h2 : n ≤ 477) : Q n := by
  · rcases Nat.lt_or_ge n 439 with h | h
    · rcases Nat.lt_or_ge n 416 with h | h
      · rcases Nat.lt_or_ge n 408 with h | h
        · rcases Nat.lt_or_ge n 406 with h | h
          · exact h400.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 407 with h | h
            · obtain rfl : n = 406 := by omega
              exact q406
            · obtain rfl : n = 407 := by omega
              exact q407
        · rcases Nat.lt_or_ge n 414 with h | h
          · exact h408.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 415 with h | h
            · obtain rfl : n = 414 := by omega
              exact q414
            · obtain rfl : n = 415 := by omega
              exact q415
      · rcases Nat.lt_or_ge n 430 with h | h
        · rcases Nat.lt_or_ge n 421 with h | h
          · exact h416.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 425 with h | h
            · exact h420.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h424.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 431 with h | h
          · obtain rfl : n = 430 := by omega
            exact q430
          · rcases Nat.lt_or_ge n 432 with h | h
            · obtain rfl : n = 431 := by omega
              exact q431
            · exact h432.range (by norm_num) smallQ (by omega) (by omega) (by omega)
    · rcases Nat.lt_or_ge n 461 with h | h
      · rcases Nat.lt_or_ge n 449 with h | h
        · rcases Nat.lt_or_ge n 440 with h | h
          · obtain rfl : n = 439 := by omega
            exact q439
          · rcases Nat.lt_or_ge n 445 with h | h
            · exact h440.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h444.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 455 with h | h
          · exact h448.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 456 with h | h
            · obtain rfl : n = 455 := by omega
              exact q455
            · exact h456.range (by norm_num) smallQ (by omega) (by omega) (by omega)
      · rcases Nat.lt_or_ge n 475 with h | h
        · rcases Nat.lt_or_ge n 465 with h | h
          · exact h460.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 469 with h | h
            · exact h464.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h468.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 476 with h | h
          · obtain rfl : n = 475 := by omega
            exact q475
          · rcases Nat.lt_or_ge n 477 with h | h
            · obtain rfl : n = 476 := by omega
              exact q476
            · obtain rfl : n = 477 := by omega
              exact q477

lemma r11 (n : ℕ) (h1 : 478 ≤ n) (h2 : n ≤ 568) : Q n := by
  · rcases Nat.lt_or_ge n 529 with h | h
    · rcases Nat.lt_or_ge n 497 with h | h
      · rcases Nat.lt_or_ge n 485 with h | h
        · rcases Nat.lt_or_ge n 479 with h | h
          · obtain rfl : n = 478 := by omega
            exact q478
          · rcases Nat.lt_or_ge n 480 with h | h
            · obtain rfl : n = 479 := by omega
              exact q479
            · exact h480.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 489 with h | h
          · exact h484.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 493 with h | h
            · exact h488.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h492.range (by norm_num) smallQ (by omega) (by omega) (by omega)
      · rcases Nat.lt_or_ge n 512 with h | h
        · rcases Nat.lt_or_ge n 501 with h | h
          · exact h496.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 505 with h | h
            · exact h500.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h504.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 517 with h | h
          · exact h512.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 524 with h | h
            · exact h516.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h524.range (by norm_num) smallQ (by omega) (by omega) (by omega)
    · rcases Nat.lt_or_ge n 545 with h | h
      · rcases Nat.lt_or_ge n 538 with h | h
        · rcases Nat.lt_or_ge n 536 with h | h
          · exact h528.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 537 with h | h
            · obtain rfl : n = 536 := by omega
              exact q536
            · obtain rfl : n = 537 := by omega
              exact q537
        · rcases Nat.lt_or_ge n 539 with h | h
          · obtain rfl : n = 538 := by omega
            exact q538
          · rcases Nat.lt_or_ge n 540 with h | h
            · obtain rfl : n = 539 := by omega
              exact q539
            · exact h540.range (by norm_num) smallQ (by omega) (by omega) (by omega)
      · rcases Nat.lt_or_ge n 557 with h | h
        · rcases Nat.lt_or_ge n 549 with h | h
          · exact h544.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 553 with h | h
            · exact h548.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h552.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 561 with h | h
          · exact h556.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 565 with h | h
            · exact h560.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h564.range (by norm_num) smallQ (by omega) (by omega) (by omega)

lemma r12 (n : ℕ) (h1 : 569 ≤ n) (h2 : n ≤ 684) : Q n := by
  · rcases Nat.lt_or_ge n 625 with h | h
    · rcases Nat.lt_or_ge n 588 with h | h
      · rcases Nat.lt_or_ge n 585 with h | h
        · rcases Nat.lt_or_ge n 573 with h | h
          · exact h568.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 577 with h | h
            · exact h572.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h576.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 586 with h | h
          · obtain rfl : n = 585 := by omega
            exact q585
          · rcases Nat.lt_or_ge n 587 with h | h
            · obtain rfl : n = 586 := by omega
              exact q586
            · obtain rfl : n = 587 := by omega
              exact q587
      · rcases Nat.lt_or_ge n 609 with h | h
        · rcases Nat.lt_or_ge n 593 with h | h
          · exact h588.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 601 with h | h
            · exact h592.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h600.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 617 with h | h
          · exact h608.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 621 with h | h
            · exact h616.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h620.range (by norm_num) smallQ (by omega) (by omega) (by omega)
    · rcases Nat.lt_or_ge n 649 with h | h
      · rcases Nat.lt_or_ge n 637 with h | h
        · rcases Nat.lt_or_ge n 629 with h | h
          · exact h624.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 633 with h | h
            · exact h628.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h632.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 641 with h | h
          · exact h636.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 645 with h | h
            · exact h640.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h644.range (by norm_num) smallQ (by omega) (by omega) (by omega)
      · rcases Nat.lt_or_ge n 665 with h | h
        · rcases Nat.lt_or_ge n 657 with h | h
          · exact h648.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 661 with h | h
            · exact h656.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h660.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 673 with h | h
          · exact h664.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 677 with h | h
            · exact h672.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h676.range (by norm_num) smallQ (by omega) (by omega) (by omega)

lemma r13 (n : ℕ) (h1 : 685 ≤ n) (h2 : n ≤ 804) : Q n := by
  · rcases Nat.lt_or_ge n 745 with h | h
    · rcases Nat.lt_or_ge n 718 with h | h
      · rcases Nat.lt_or_ge n 701 with h | h
        · rcases Nat.lt_or_ge n 693 with h | h
          · exact h684.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 697 with h | h
            · exact h692.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h696.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 705 with h | h
          · exact h700.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 709 with h | h
            · exact h704.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h708.range (by norm_num) smallQ (by omega) (by omega) (by omega)
      · rcases Nat.lt_or_ge n 729 with h | h
        · rcases Nat.lt_or_ge n 719 with h | h
          · obtain rfl : n = 718 := by omega
            exact q718
          · rcases Nat.lt_or_ge n 720 with h | h
            · obtain rfl : n = 719 := by omega
              exact q719
            · exact h720.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 737 with h | h
          · exact h728.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 741 with h | h
            · exact h736.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h740.range (by norm_num) smallQ (by omega) (by omega) (by omega)
    · rcases Nat.lt_or_ge n 781 with h | h
      · rcases Nat.lt_or_ge n 761 with h | h
        · rcases Nat.lt_or_ge n 749 with h | h
          · exact h744.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 753 with h | h
            · exact h748.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h752.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 769 with h | h
          · exact h760.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 777 with h | h
            · exact h768.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h776.range (by norm_num) smallQ (by omega) (by omega) (by omega)
      · rcases Nat.lt_or_ge n 793 with h | h
        · rcases Nat.lt_or_ge n 785 with h | h
          · exact h780.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 789 with h | h
            · exact h784.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h788.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 797 with h | h
          · exact h792.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 801 with h | h
            · exact h796.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h800.range (by norm_num) smallQ (by omega) (by omega) (by omega)

lemma r14 (n : ℕ) (h1 : 805 ≤ n) (h2 : n ≤ 936) : Q n := by
  · rcases Nat.lt_or_ge n 869 with h | h
    · rcases Nat.lt_or_ge n 833 with h | h
      · rcases Nat.lt_or_ge n 821 with h | h
        · rcases Nat.lt_or_ge n 813 with h | h
          · exact h804.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 817 with h | h
            · exact h812.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h816.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 825 with h | h
          · exact h820.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 829 with h | h
            · exact h824.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h828.range (by norm_num) smallQ (by omega) (by omega) (by omega)
      · rcases Nat.lt_or_ge n 849 with h | h
        · rcases Nat.lt_or_ge n 841 with h | h
          · exact h832.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 845 with h | h
            · exact h840.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h844.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 860 with h | h
          · exact h848.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 865 with h | h
            · exact h860.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h864.range (by norm_num) smallQ (by omega) (by omega) (by omega)
    · rcases Nat.lt_or_ge n 909 with h | h
      · rcases Nat.lt_or_ge n 889 with h | h
        · rcases Nat.lt_or_ge n 881 with h | h
          · exact h868.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 885 with h | h
            · exact h880.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h884.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 897 with h | h
          · exact h888.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 901 with h | h
            · exact h896.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h900.range (by norm_num) smallQ (by omega) (by omega) (by omega)
      · rcases Nat.lt_or_ge n 921 with h | h
        · rcases Nat.lt_or_ge n 913 with h | h
          · exact h908.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 917 with h | h
            · exact h912.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h916.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 925 with h | h
          · exact h920.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 929 with h | h
            · exact h924.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h928.range (by norm_num) smallQ (by omega) (by omega) (by omega)

lemma r15 (n : ℕ) (h1 : 937 ≤ n) (h2 : n ≤ 1079) : Q n := by
  · rcases Nat.lt_or_ge n 1021 with h | h
    · rcases Nat.lt_or_ge n 977 with h | h
      · rcases Nat.lt_or_ge n 961 with h | h
        · rcases Nat.lt_or_ge n 949 with h | h
          · exact h936.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · exact h948.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 969 with h | h
          · exact h960.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 973 with h | h
            · exact h968.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h972.range (by norm_num) smallQ (by omega) (by omega) (by omega)
      · rcases Nat.lt_or_ge n 993 with h | h
        · rcases Nat.lt_or_ge n 985 with h | h
          · exact h976.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · exact h984.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 1001 with h | h
          · exact h992.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 1009 with h | h
            · exact h1000.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h1008.range (by norm_num) smallQ (by omega) (by omega) (by omega)
    · rcases Nat.lt_or_ge n 1049 with h | h
      · rcases Nat.lt_or_ge n 1033 with h | h
        · rcases Nat.lt_or_ge n 1025 with h | h
          · exact h1020.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · exact h1024.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 1041 with h | h
          · exact h1032.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 1045 with h | h
            · exact h1040.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · exact h1044.range (by norm_num) smallQ (by omega) (by omega) (by omega)
      · rcases Nat.lt_or_ge n 1057 with h | h
        · rcases Nat.lt_or_ge n 1053 with h | h
          · exact h1048.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · exact h1052.range (by norm_num) smallQ (by omega) (by omega) (by omega)
        · rcases Nat.lt_or_ge n 1065 with h | h
          · exact h1056.range (by norm_num) smallQ (by omega) (by omega) (by omega)
          · rcases Nat.lt_or_ge n 1079 with h | h
            · exact h1064.range (by norm_num) smallQ (by omega) (by omega) (by omega)
            · obtain rfl : n = 1079 := by omega
              exact q1079

lemma finiteQ : ∀ n, 1 ≤ n → n < 1080 → Q n := by
  intro n h1 h2
  by_cases c0 : n ≤ 24
  · exact r0 n (by omega) c0
  by_cases c1 : n ≤ 48
  · exact r1 n (by omega) c1
  by_cases c2 : n ≤ 73
  · exact r2 n (by omega) c2
  by_cases c3 : n ≤ 105
  · exact r3 n (by omega) c3
  by_cases c4 : n ≤ 137
  · exact r4 n (by omega) c4
  by_cases c5 : n ≤ 174
  · exact r5 n (by omega) c5
  by_cases c6 : n ≤ 219
  · exact r6 n (by omega) c6
  by_cases c7 : n ≤ 270
  · exact r7 n (by omega) c7
  by_cases c8 : n ≤ 342
  · exact r8 n (by omega) c8
  by_cases c9 : n ≤ 400
  · exact r9 n (by omega) c9
  by_cases c10 : n ≤ 477
  · exact r10 n (by omega) c10
  by_cases c11 : n ≤ 568
  · exact r11 n (by omega) c11
  by_cases c12 : n ≤ 684
  · exact r12 n (by omega) c12
  by_cases c13 : n ≤ 804
  · exact r13 n (by omega) c13
  by_cases c14 : n ≤ 936
  · exact r14 n (by omega) c14
  exact r15 n (by omega) (by omega)

lemma cover (x : ℕ) (h1 : 1080 ≤ x) (h2 : x < 2 * 1080) :
    ∃ m, 0 < m ∧ Had m ∧ m ≤ x ∧ 20736 * (x + 1 - m) ≤ 289 * m := by
  by_cases c1092 : x < 1092
  · exact ⟨1080, by norm_num, h1080, by omega, by omega⟩
  by_cases c1104 : x < 1104
  · exact ⟨1092, by norm_num, h1092, by omega, by omega⟩
  by_cases c1116 : x < 1116
  · exact ⟨1104, by norm_num, h1104, by omega, by omega⟩
  by_cases c1128 : x < 1128
  · exact ⟨1116, by norm_num, h1116, by omega, by omega⟩
  by_cases c1140 : x < 1140
  · exact ⟨1128, by norm_num, h1128, by omega, by omega⟩
  by_cases c1152 : x < 1152
  · exact ⟨1140, by norm_num, h1140, by omega, by omega⟩
  by_cases c1164 : x < 1164
  · exact ⟨1152, by norm_num, h1152, by omega, by omega⟩
  by_cases c1176 : x < 1176
  · exact ⟨1164, by norm_num, h1164, by omega, by omega⟩
  by_cases c1188 : x < 1188
  · exact ⟨1176, by norm_num, h1176, by omega, by omega⟩
  by_cases c1204 : x < 1204
  · exact ⟨1188, by norm_num, h1188, by omega, by omega⟩
  by_cases c1216 : x < 1216
  · exact ⟨1204, by norm_num, h1204, by omega, by omega⟩
  by_cases c1232 : x < 1232
  · exact ⟨1216, by norm_num, h1216, by omega, by omega⟩
  by_cases c1248 : x < 1248
  · exact ⟨1232, by norm_num, h1232, by omega, by omega⟩
  by_cases c1264 : x < 1264
  · exact ⟨1248, by norm_num, h1248, by omega, by omega⟩
  by_cases c1280 : x < 1280
  · exact ⟨1264, by norm_num, h1264, by omega, by omega⟩
  by_cases c1296 : x < 1296
  · exact ⟨1280, by norm_num, h1280, by omega, by omega⟩
  by_cases c1312 : x < 1312
  · exact ⟨1296, by norm_num, h1296, by omega, by omega⟩
  by_cases c1328 : x < 1328
  · exact ⟨1312, by norm_num, h1312, by omega, by omega⟩
  by_cases c1344 : x < 1344
  · exact ⟨1328, by norm_num, h1328, by omega, by omega⟩
  by_cases c1356 : x < 1356
  · exact ⟨1344, by norm_num, h1344, by omega, by omega⟩
  by_cases c1368 : x < 1368
  · exact ⟨1356, by norm_num, h1356, by omega, by omega⟩
  by_cases c1384 : x < 1384
  · exact ⟨1368, by norm_num, h1368, by omega, by omega⟩
  by_cases c1400 : x < 1400
  · exact ⟨1384, by norm_num, h1384, by omega, by omega⟩
  by_cases c1416 : x < 1416
  · exact ⟨1400, by norm_num, h1400, by omega, by omega⟩
  by_cases c1428 : x < 1428
  · exact ⟨1416, by norm_num, h1416, by omega, by omega⟩
  by_cases c1440 : x < 1440
  · exact ⟨1428, by norm_num, h1428, by omega, by omega⟩
  by_cases c1460 : x < 1460
  · exact ⟨1440, by norm_num, h1440, by omega, by omega⟩
  by_cases c1480 : x < 1480
  · exact ⟨1460, by norm_num, h1460, by omega, by omega⟩
  by_cases c1500 : x < 1500
  · exact ⟨1480, by norm_num, h1480, by omega, by omega⟩
  by_cases c1520 : x < 1520
  · exact ⟨1500, by norm_num, h1500, by omega, by omega⟩
  by_cases c1540 : x < 1540
  · exact ⟨1520, by norm_num, h1520, by omega, by omega⟩
  by_cases c1560 : x < 1560
  · exact ⟨1540, by norm_num, h1540, by omega, by omega⟩
  by_cases c1580 : x < 1580
  · exact ⟨1560, by norm_num, h1560, by omega, by omega⟩
  by_cases c1600 : x < 1600
  · exact ⟨1580, by norm_num, h1580, by omega, by omega⟩
  by_cases c1620 : x < 1620
  · exact ⟨1600, by norm_num, h1600, by omega, by omega⟩
  by_cases c1640 : x < 1640
  · exact ⟨1620, by norm_num, h1620, by omega, by omega⟩
  by_cases c1660 : x < 1660
  · exact ⟨1640, by norm_num, h1640, by omega, by omega⟩
  by_cases c1680 : x < 1680
  · exact ⟨1660, by norm_num, h1660, by omega, by omega⟩
  by_cases c1700 : x < 1700
  · exact ⟨1680, by norm_num, h1680, by omega, by omega⟩
  by_cases c1720 : x < 1720
  · exact ⟨1700, by norm_num, h1700, by omega, by omega⟩
  by_cases c1736 : x < 1736
  · exact ⟨1720, by norm_num, h1720, by omega, by omega⟩
  by_cases c1760 : x < 1760
  · exact ⟨1736, by norm_num, h1736, by omega, by omega⟩
  by_cases c1784 : x < 1784
  · exact ⟨1760, by norm_num, h1760, by omega, by omega⟩
  by_cases c1800 : x < 1800
  · exact ⟨1784, by norm_num, h1784, by omega, by omega⟩
  by_cases c1824 : x < 1824
  · exact ⟨1800, by norm_num, h1800, by omega, by omega⟩
  by_cases c1848 : x < 1848
  · exact ⟨1824, by norm_num, h1824, by omega, by omega⟩
  by_cases c1872 : x < 1872
  · exact ⟨1848, by norm_num, h1848, by omega, by omega⟩
  by_cases c1896 : x < 1896
  · exact ⟨1872, by norm_num, h1872, by omega, by omega⟩
  by_cases c1920 : x < 1920
  · exact ⟨1896, by norm_num, h1896, by omega, by omega⟩
  by_cases c1944 : x < 1944
  · exact ⟨1920, by norm_num, h1920, by omega, by omega⟩
  by_cases c1968 : x < 1968
  · exact ⟨1944, by norm_num, h1944, by omega, by omega⟩
  by_cases c1988 : x < 1988
  · exact ⟨1968, by norm_num, h1968, by omega, by omega⟩
  by_cases c2012 : x < 2012
  · exact ⟨1988, by norm_num, h1988, by omega, by omega⟩
  by_cases c2040 : x < 2040
  · exact ⟨2012, by norm_num, h2012, by omega, by omega⟩
  by_cases c2068 : x < 2068
  · exact ⟨2040, by norm_num, h2040, by omega, by omega⟩
  by_cases c2096 : x < 2096
  · exact ⟨2068, by norm_num, h2068, by omega, by omega⟩
  by_cases c2124 : x < 2124
  · exact ⟨2096, by norm_num, h2096, by omega, by omega⟩
  by_cases c2144 : x < 2144
  · exact ⟨2124, by norm_num, h2124, by omega, by omega⟩
  exact ⟨2144, by norm_num, h2144, by omega, by omega⟩

theorem solution : Statement := by
  refine ⟨?_, fun n hn => bmDist_le (induct (by norm_num) finiteQ cover n hn)⟩
  have : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
  linarith

end Swarm
