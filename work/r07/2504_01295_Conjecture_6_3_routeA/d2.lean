import Mathlib
namespace Swarm
open Matrix Filter Topology
open scoped Kronecker

/-! ### Diagonalisation -/
theorem sum_eigenvalues_of_diag {ι : Type} [Fintype ι] [DecidableEq ι] {A U U' : Matrix ι ι ℝ}
    {d : ι → ℝ} (hA : A.IsHermitian) (hU : U * U' = 1) (h : A * U = U * diagonal d) (f : ℝ → ℝ) :
    ∑ i, f (hA.eigenvalues i) = ∑ i, f (d i) := by
  have hU2 : U' * U = 1 := mul_eq_one_comm.mp hU
  have e : A = U * (diagonal d * U') := by
    rw [← Matrix.mul_assoc, ← h, Matrix.mul_assoc, hU, Matrix.mul_one]
  have c : A.charpoly = (diagonal d).charpoly := by
    conv_lhs => rw [e]
    rw [Matrix.charpoly_mul_comm, Matrix.mul_assoc, hU2, Matrix.mul_one]
  have r1 := hA.roots_charpoly_eq_eigenvalues
  have r2 : (diagonal d).charpoly.roots = Finset.univ.val.map d := by
    rw [Matrix.charpoly_diagonal]
    exact Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map d) ▸ by
      simp [Finset.prod, Multiset.map_map, Function.comp_def]
  rw [c, r2] at r1
  have := congrArg (fun m => (m.map f).sum) r1
  simpa [Multiset.map_map, Function.comp_def, Finset.sum] using this.symm

/-- The columns of `U` are eigenvectors of `A` with eigenvalues `d`. -/
def Dg {ι : Type} [Fintype ι] [DecidableEq ι] (U A : Matrix ι ι ℝ) (d : ι → ℝ) : Prop :=
  A * U = U * diagonal d

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
theorem Dg.add {U A B : Matrix ι ι ℝ} {d e : ι → ℝ} (h : Dg U A d) (h' : Dg U B e) :
    Dg U (A + B) (fun i => d i + e i) := by
  unfold Dg at *
  rw [Matrix.add_mul, h, h', ← Matrix.mul_add, diagonal_add]
theorem Dg.smul {U A : Matrix ι ι ℝ} {d : ι → ℝ} (c : ℝ) (h : Dg U A d) :
    Dg U (c • A) (fun i => c * d i) := by
  unfold Dg at *
  rw [Matrix.smul_mul, h, ← Matrix.mul_smul, ← diagonal_smul]; rfl
theorem Dg.kron {U A : Matrix ι ι ℝ} {d : ι → ℝ} {V B : Matrix κ κ ℝ} {e : κ → ℝ}
    (h : Dg U A d) (h' : Dg V B e) : Dg (U ⊗ₖ V) (A ⊗ₖ B) (fun i => d i.1 * e i.2) := by
  unfold Dg at *
  rw [← Matrix.mul_kronecker_mul, h, h', Matrix.mul_kronecker_mul, diagonal_kronecker_diagonal]
theorem Dg.one (U : Matrix ι ι ℝ) : Dg U 1 (fun _ => 1) := by
  unfold Dg; rw [diagonal_one]; simp
theorem kron_inv {U U' : Matrix ι ι ℝ} {V V' : Matrix κ κ ℝ} (h : U * U' = 1) (h' : V * V' = 1) :
    (U ⊗ₖ V) * (U' ⊗ₖ V') = 1 := by
  rw [← Matrix.mul_kronecker_mul, h, h', one_kronecker_one]
/-- Tensor power of a matrix. -/
def pw (m : ℕ) (A : Matrix ι ι ℝ) : Matrix (Fin m → ι) (Fin m → ι) ℝ :=
  fun x y => ∏ i, A (x i) (y i)
theorem pw_mul (m : ℕ) (A B : Matrix ι ι ℝ) : pw m A * pw m B = pw m (A * B) := by
  ext x y
  simp only [pw, Matrix.mul_apply, Finset.prod_univ_sum, Finset.prod_mul_distrib, Fintype.piFinset_univ]
theorem pw_diag (m : ℕ) (d : ι → ℝ) : pw m (diagonal d) = diagonal (fun x => ∏ i, d (x i)) := by
  ext x y
  by_cases h : x = y
  · subst h; simp [pw]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [diagonal_apply_ne _ h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (diagonal_apply_ne _ hi)
theorem pw_inv (m : ℕ) {U U' : Matrix ι ι ℝ} (h : U * U' = 1) : pw m U * pw m U' = 1 := by
  rw [pw_mul, h, ← diagonal_one, pw_diag]; simp
theorem Dg.pw (m : ℕ) {U A : Matrix ι ι ℝ} {d : ι → ℝ} (h : Dg U A d) :
    Dg (pw m U) (pw m A) (fun x => ∏ i, d (x i)) := by
  unfold Dg at *
  rw [pw_mul, h, ← pw_mul, pw_diag]
theorem sum_pw (m : ℕ) (f : ι → ℝ) : ∑ x : Fin m → ι, ∏ i, f (x i) = (∑ i, f i) ^ m := by
  have := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset ι)) (fun _ j => f j)
  rw [Fintype.piFinset_univ] at this
  rw [← this]; simp
end

/-! ### The two multiplicative functions -/
/-- `|x|^(11/2)` -/
noncomputable def q (x : ℝ) : ℝ := |x| * |x| ^ (9/2 : ℝ)
/-- `sign x * |x|^(11/2)` -/
noncomputable def σ (x : ℝ) : ℝ := x * |x| ^ (9/2 : ℝ)
theorem q_mul (x y : ℝ) : q (x*y) = q x * q y := by
  unfold q; rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]; ring
theorem σ_mul (x y : ℝ) : σ (x*y) = σ x * σ y := by
  unfold σ; rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]; ring
theorem q_nonneg (x : ℝ) : 0 ≤ q x := by unfold q; positivity
theorem abs_σ (x : ℝ) : |σ x| = q x := by
  unfold q σ; rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
theorem abs_q (x : ℝ) : |q x| = q x := abs_of_nonneg (q_nonneg x)
theorem σ_eq_q {x : ℝ} (h : 0 ≤ x) : σ x = q x := by unfold q σ; rw [abs_of_nonneg h]
theorem q_abs (x : ℝ) : q |x| = q x := by unfold q; rw [abs_abs]
theorem q_cont : Continuous q := by
  unfold q; exact continuous_abs.mul (continuous_abs.rpow_const (fun _ => Or.inr (by norm_num)))
theorem σ_cont : Continuous σ := by
  unfold σ; exact continuous_id.mul (continuous_abs.rpow_const (fun _ => Or.inr (by norm_num)))
theorem q_zero : q 0 = 0 := by simp [q]
theorem σ_zero : σ 0 = 0 := by simp [σ]
theorem q_one : q 1 = 1 := by simp [q]
theorem σ_one : σ 1 = 1 := by simp [σ]
theorem q_prod {ι : Type} (s : Finset ι) (f : ι → ℝ) : q (∏ i ∈ s, f i) = ∏ i ∈ s, q (f i) :=
  map_prod (⟨⟨q, q_one⟩, q_mul⟩ : ℝ →* ℝ) f s
theorem σ_prod {ι : Type} (s : Finset ι) (f : ι → ℝ) : σ (∏ i ∈ s, f i) = ∏ i ∈ s, σ (f i) :=
  map_prod (⟨⟨σ, σ_one⟩, σ_mul⟩ : ℝ →* ℝ) f s
theorem q_nat (n : ℕ) : q n = n^5 * √n := by
  unfold q
  rw [Nat.abs_cast, show (9/2:ℝ) = (4:ℕ) + 1/2 by norm_num]
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · rw [Real.rpow_add (by positivity), Real.rpow_natCast, Real.sqrt_eq_rpow]; ring
theorem pos_part (x : ℝ) : (if 0 < x then x ^ (11/2:ℝ) else 0) = (q x + σ x)/2 := by
  split_ifs with h
  · rw [σ_eq_q h.le]; unfold q; rw [abs_of_pos h, show (11/2:ℝ) = 1 + 9/2 by norm_num, Real.rpow_add h]; simp
  · push_neg at h
    unfold q σ; rw [abs_of_nonpos h]; ring
theorem neg_part (x : ℝ) : (if x < 0 then |x| ^ (11/2:ℝ) else 0) = (q x - σ x)/2 := by
  split_ifs with h
  · unfold q σ; rw [abs_of_neg h, show (11/2:ℝ) = 1 + 9/2 by norm_num, Real.rpow_add (by linarith)]; simp; ring
  · push_neg at h
    rw [σ_eq_q h]; ring

/-! ### The dense quasi-random blocks -/
abbrev K (r : ℕ) := Fin r → Fin 4
def e4 (i : Fin 4) : ℝ := if i = 0 then 1 else 0
noncomputable def c4 (i : Fin 4) : ℝ := if i = 0 then 1/2 else -1/2
def U4 : Matrix (Fin 4) (Fin 4) ℝ := !![1,1,1,1;1,-1,1,-1;1,1,-1,-1;1,-1,-1,1]
def J4 : Matrix (Fin 4) (Fin 4) ℝ := fun _ _ => 1
def H4 : Matrix (Fin 4) (Fin 4) ℝ := fun i j => if i = j then -1 else 1
theorem U4_inv : U4 * ((1/4:ℝ) • U4) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [U4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
theorem J4_dg : Dg U4 J4 (fun i => 4 * e4 i) := by
  unfold Dg; ext i j
  rw [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [U4, J4, e4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
theorem H4_dg : Dg U4 H4 (fun i => 4 * c4 i) := by
  unfold Dg; ext i j
  rw [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [U4, H4, c4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
def jn {r : ℕ} (x : K r) : ℝ := ∏ i, e4 (x i)
noncomputable def ln {r : ℕ} (x : K r) : ℝ := (∏ i, e4 (x i) + ∏ i, c4 (x i))/2
noncomputable def D (r : ℕ) : Matrix (K r) (K r) ℝ := (1/2:ℝ) • (pw r J4 + pw r H4)
theorem Jr_dg (r : ℕ) : Dg (pw r U4) (pw r J4) (fun x => 4^r * jn x) := by
  have := J4_dg.pw r
  simpa [Finset.prod_mul_distrib, jn] using this
theorem D_dg (r : ℕ) : Dg (pw r U4) (D r) (fun x => 4^r * ln x) := by
  have := ((J4_dg.pw r).add (H4_dg.pw r)).smul (1/2)
  convert this using 2
  simp [Finset.prod_mul_distrib, ln]; ring
theorem D_01 {r : ℕ} (x y : K r) : D r x y = 0 ∨ D r x y = 1 := by
  have h : pw r H4 x y = 1 ∨ pw r H4 x y = -1 := by
    unfold pw
    refine Finset.prod_induction _ (fun z : ℝ => z = 1 ∨ z = -1) ?_ (Or.inl rfl) ?_
    · rintro a b (rfl|rfl) (rfl|rfl) <;> norm_num
    · intro i _; unfold H4; split_ifs <;> simp
  have h1 : pw r J4 x y = 1 := by simp [pw, J4]
  simp only [D, Matrix.smul_apply, Matrix.add_apply, h1, smul_eq_mul]
  rcases h with h | h <;> rw [h] <;> norm_num
theorem D_symm {r : ℕ} (x y : K r) : D r x y = D r y x := by
  simp only [D, pw, J4, H4, Matrix.smul_apply, Matrix.add_apply, eq_comm]

noncomputable def ar (r : ℕ) : ℝ := (1 + (1/2)^r)/2
theorem jn_zero {r : ℕ} : jn (0 : K r) = 1 := by simp [jn, e4]
theorem jn_ne {r : ℕ} {x : K r} (h : x ≠ 0) : jn x = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [e4] using hi)
theorem ln_zero {r : ℕ} : ln (0 : K r) = ar r := by simp [ln, e4, c4, ar]
theorem ln_ne {r : ℕ} {x : K r} (h : x ≠ 0) : |ln x| = (1/2)^r * (1/2) := by
  have h1 : ∏ i, e4 (x i) = 0 := jn_ne h
  have h2 : ∀ i : Fin 4, |c4 i| = 1/2 := by intro i; unfold c4; split_ifs <;> norm_num [abs_div]
  rw [ln, h1, zero_add, abs_div, Finset.abs_prod]
  simp [h2]; ring
theorem ar_lim : Tendsto ar atTop (𝓝 (1/2)) := by
  have : Tendsto (fun r : ℕ => (1 + (1/2:ℝ)^r)/2) atTop (𝓝 ((1+0)/2)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_add 1).div_const 2
  simpa using this
theorem q_half_lt : q (1/2) < 1/16 := by
  unfold q
  have : (1/2:ℝ) ^ (9/2:ℝ) < (1/2:ℝ)^(3:ℝ) :=
    Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by norm_num)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have h3 : (1/2:ℝ)^(3:ℝ) = 1/8 := by
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]; norm_num
  rw [h3] at this; linarith
theorem sum_ln (r : ℕ) : ∑ x : K r, q (ln x) = q (ar r) + (4^r - 1) * (q (1/2))^r * q (1/2) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K r)), ln_zero]
  congr 1
  have hp : q ((1/2)^r) = (q (1/2))^r := map_pow (⟨⟨q, q_one⟩, q_mul⟩ : ℝ →* ℝ) _ r
  rw [Finset.sum_congr rfl (g := fun _ => (q (1/2))^r * q (1/2))]
  · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), nsmul_eq_mul,
      Nat.cast_sub (Finset.card_pos.mpr ⟨0, Finset.mem_univ _⟩)]
    simp; ring
  · intro x hx
    rw [← q_abs, ln_ne (Finset.ne_of_mem_erase hx), q_mul, hp]
theorem sum_ln_lim : Tendsto (fun r => ∑ x : K r, q (ln x)) atTop (𝓝 (q (1/2))) := by
  simp_rw [sum_ln]
  have h0 := q_nonneg (1/2)
  have h1 := q_half_lt
  have a1 : Tendsto (fun r : ℕ => (4 * q (1/2))^r) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have a2 : Tendsto (fun r : ℕ => (q (1/2))^r) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have := ((q_cont.tendsto _).comp ar_lim).add ((a1.sub a2).mul_const (q (1/2)))
  simp only [sub_zero, zero_mul, add_zero] at this
  refine this.congr (fun r => ?_)
  simp only [Function.comp, mul_pow]; ring

abbrev K3 (r : ℕ) := K r × K r × K r
def jn3 {r : ℕ} (x : K3 r) : ℝ := jn x.1 * (jn x.2.1 * jn x.2.2)
noncomputable def ln3 {r : ℕ} (x : K3 r) : ℝ := ln x.1 * (ln x.2.1 * ln x.2.2)
theorem sum_ln3 (r : ℕ) : ∑ x : K3 r, q (ln3 x) = (∑ x : K r, q (ln x))^3 := by
  simp only [Fintype.sum_prod_type, ln3, q_mul, ← Finset.mul_sum, ← Finset.sum_mul]; ring
theorem key_lim (g : ℝ → ℝ) (hg : Continuous g) (hgq : ∀ x, |g x| = q x) (s : ℝ) :
    Tendsto (fun r => ∑ x : K3 r, g (jn3 x + s * ln3 x)) atTop (𝓝 (g (1 + s/8))) := by
  have split : ∀ r, ∑ x : K3 r, g (jn3 x + s * ln3 x) =
      g (1 + s * ar r^3) + ∑ x ∈ Finset.univ.erase (0 : K3 r), g (s * ln3 x) := by
    intro r
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K3 r))]
    congr 1
    · simp [jn3, ln3, jn_zero, ln_zero]; ring_nf
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hx := Finset.ne_of_mem_erase hx
      have : jn3 x = 0 := by
        obtain ⟨a, b, c⟩ := x
        by_cases ha : a = 0
        · by_cases hb : b = 0
          · by_cases hc : c = 0
            · exact absurd (by rw [ha, hb, hc]; rfl) hx
            · simp [jn3, jn_ne hc]
          · simp [jn3, jn_ne hb]
        · simp [jn3, jn_ne ha]
      rw [this, zero_add]
  simp_rw [split]
  have l1 : Tendsto (fun r => g (1 + s * ar r^3)) atTop (𝓝 (g (1 + s/8))) := by
    have : Tendsto (fun r => 1 + s * ar r^3) atTop (𝓝 (1 + s * (1/2)^3)) :=
      ((ar_lim.pow 3).const_mul s).const_add 1
    have h := (hg.tendsto _).comp this
    convert h using 3; ring
  have l2 : Tendsto (fun r => ∑ x ∈ Finset.univ.erase (0 : K3 r), g (s * ln3 x)) atTop (𝓝 0) := by
    have b : ∀ r, |∑ x ∈ Finset.univ.erase (0 : K3 r), g (s * ln3 x)| ≤
        q s * ((∑ x : K r, q (ln x))^3 - q (ar r)^3) := by
      intro r
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      simp_rw [hgq, q_mul s]
      rw [← Finset.mul_sum, ← sum_ln3, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K3 r))]
      have : q (ln3 (0 : K3 r)) = q (ar r)^3 := by
        simp [ln3, ln_zero, q_mul]; ring
      rw [this]; ring
    have l : Tendsto (fun r => q s * ((∑ x : K r, q (ln x))^3 - q (ar r)^3)) atTop (𝓝 0) := by
      have := ((sum_ln_lim.pow 3).sub (((q_cont.tendsto _).comp ar_lim).pow 3)).const_mul (q s)
      simpa using this
    exact squeeze_zero_norm b l
  simpa using l1.add l2
end Swarm
