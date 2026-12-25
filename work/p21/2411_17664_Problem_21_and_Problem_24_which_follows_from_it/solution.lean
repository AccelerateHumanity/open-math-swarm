import Mathlib

namespace Swarm

open Finset Filter Topology

open scoped InnerProductSpace ComplexConjugate LinearPMap

/-! ### Definitions -/

/-- The complex Hilbert space `ℓ²(ℕ)`. The paper indexes by `{1, 2, …}`; here the paper's basis
vector `e_{n+1}` has index `n`. -/
abbrev H : Type := lp (fun _ : ℕ => ℂ) 2

lemma mem2 (f : ℕ → ℂ) : Memℓp f 2 ↔ Summable fun n => ‖f n‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp

/-- The sequence `(0, g 0, g 1, …)`. -/
def shiftSeq (g : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => g n

lemma mem2_shift {g : ℕ → ℂ} (hg : Memℓp g 2) : Memℓp (shiftSeq g) 2 := by
  rw [mem2] at hg ⊢
  exact (summable_nat_add_iff (f := fun n => ‖shiftSeq g n‖ ^ 2) 1).1 hg

/-- The domain of the weighted shift `W_λ`: `{f ∈ ℓ² : ∑ |λ_n f(n)|² < ∞}`. -/
def shiftDomain (lam : ℕ → ℂ) : Submodule ℂ H where
  carrier := {f : H | Summable fun n => ‖lam n * (f : ℕ → ℂ) n‖ ^ 2}
  add_mem' := by
    intro f g hf hg
    have hf' := (mem2 _).2 hf
    have hg' := (mem2 _).2 hg
    refine (mem2 _).1 ?_
    have e : (fun n => lam n * ((f + g : H) : ℕ → ℂ) n) =
        (fun n => lam n * (f : ℕ → ℂ) n) + fun n => lam n * (g : ℕ → ℂ) n := by
      funext n
      exact mul_add _ _ _
    rw [e]
    exact hf'.add hg'
  zero_mem' := by
    refine (mem2 _).1 ?_
    have e : (fun n => lam n * ((0 : H) : ℕ → ℂ) n) = 0 := by
      funext n
      exact mul_zero _
    rw [e]
    exact zero_memℓp
  smul_mem' := by
    intro c f hf
    have hf' := (mem2 _).2 hf
    refine (mem2 _).1 ?_
    have e : (fun n => lam n * ((c • f : H) : ℕ → ℂ) n) =
        c • fun n => lam n * (f : ℕ → ℂ) n := by
      funext n
      exact mul_left_comm _ _ _
    rw [e]
    exact hf'.const_smul c

/-- The action of the weighted shift on its domain: `(W_λ f)(0) = 0`, `(W_λ f)(n+1) = λ_n f(n)`. -/
def shiftFun (lam : ℕ → ℂ) (f : shiftDomain lam) : H :=
  ⟨shiftSeq fun m => lam m * ((f : H) : ℕ → ℂ) m,
    mem2_shift ((mem2 fun m => lam m * ((f : H) : ℕ → ℂ) m).2 f.2)⟩

/-- The unilateral weighted shift `W_λ` with weights `λ : ℕ → ℂ`: its domain is
`{f ∈ ℓ² : ∑ |λ_n f(n)|² < ∞}`, and `(W_λ f)(0) = 0`, `(W_λ f)(n+1) = λ_n f(n)`,
so that `W_λ e_n = λ_n e_{n+1}`. -/
noncomputable def weightedShift (lam : ℕ → ℂ) : H →ₗ.[ℂ] H where
  domain := shiftDomain lam
  toFun :=
    { toFun := shiftFun lam
      map_add' := by
        intro f g
        refine lp.ext (funext fun n => ?_)
        rw [lp.coeFn_add, Pi.add_apply]
        cases n with
        | zero => exact (add_zero (0 : ℂ)).symm
        | succ n => exact mul_add _ _ _
      map_smul' := by
        intro c f
        refine lp.ext (funext fun n => ?_)
        rw [lp.coeFn_smul, Pi.smul_apply]
        cases n with
        | zero => exact (mul_zero c).symm
        | succ n => exact mul_left_comm _ _ _ }

/-- A conjugation on a complex Hilbert space: an antilinear map `C` with `C² = I` and
`⟨C f, C g⟩ = ⟨g, f⟩` for all `f, g`. -/
structure IsConjugation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (C : E → E) : Prop where
  map_add : ∀ f g, C (f + g) = C f + C g
  map_smul : ∀ (a : ℂ) f, C (a • f) = conj a • C f
  invol : ∀ f, C (C f) = f
  inner_map : ∀ f g, ⟪C f, C g⟫_ℂ = ⟪g, f⟫_ℂ

/-- `T` is `C`-symmetric: `T ⊆ C T* C`, i.e. for every `f` in the domain of `T` the vector `C f`
lies in the domain of the adjoint `T*` and `T f = C T* C f`. -/
def IsCSymmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (C : E → E) (T : E →ₗ.[ℂ] E) : Prop :=
  ∀ f : T.domain, ∃ hf : C f ∈ (T†).domain, T f = C (T† ⟨C f, hf⟩)

/-- A densely defined operator `T` is complex symmetric if it is `C`-symmetric for some
conjugation `C`. -/
def IsComplexSymmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T : E →ₗ.[ℂ] E) : Prop :=
  Dense (T.domain : Set E) ∧ ∃ C : E → E, IsConjugation C ∧ IsCSymmetric C T

/-- C. Benhida and P. Budzyński, *On complex symmetric weighted shifts*, arXiv:2411.17664,
Problems 21 and 24, answered in the affirmative.
Problem 21: there exists a unilateral weighted shift `W_λ` in `ℓ²(ℕ)` with positive weights `λ`
that is complex symmetric.
Problem 24: there exists a complex symmetric weighted shift with `Λ₀ = {i : λ_i = 0}` finite. -/
def Statement : Prop :=
  (∃ lam : ℕ → ℝ, (∀ n, 0 < lam n) ∧ IsComplexSymmetric (weightedShift fun n => (lam n : ℂ))) ∧
  (∃ lam : ℕ → ℂ, {i | lam i = 0}.Finite ∧ IsComplexSymmetric (weightedShift lam))

/-! ### The combinatorial core -/

/-- uniform strict contraction of the `N × N` block of `a` -/
def Contr (N : ℕ) (a : ℕ → ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x : ℕ → ℝ,
    ∑ i ∈ range N, (∑ j ∈ range N, a i j * x j) ^ 2 ≤ c * ∑ j ∈ range N, x j ^ 2

lemma sum_sq_expand (N : ℕ) (a : ℕ → ℕ → ℝ) (x : ℕ → ℝ) :
    ∑ i ∈ range N, (∑ j ∈ range N, a i j * x j) ^ 2 =
      ∑ j ∈ range N, ∑ k ∈ range N, (∑ i ∈ range N, a i j * a i k) * (x j * x k) := by
  simp_rw [sq, sum_mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring

/-- being a strict contraction is an open condition -/
lemma contr_eventually (N : ℕ) (a : ℝ → ℕ → ℕ → ℝ) (ha : ∀ i j, Continuous fun s => a s i j)
    (h0 : Contr N (a 0)) : ∀ᶠ s in 𝓝 (0 : ℝ), Contr N (a s) := by
  obtain ⟨c, hc0, hc1, hc⟩ := h0
  have hε : 0 < (1 - c) / (2 * (N + 1)) := by
    have : 0 < 1 - c := by linarith
    positivity
  set ε := (1 - c) / (2 * (N + 1)) with hεd
  have key : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ j ∈ range N, ∀ k ∈ range N,
      |(∑ i ∈ range N, a s i j * a s i k) - ∑ i ∈ range N, a 0 i j * a 0 i k| < ε := by
    rw [Filter.eventually_all_finset]
    intro j _
    rw [Filter.eventually_all_finset]
    intro k _
    have hcont : Continuous fun s =>
        |(∑ i ∈ range N, a s i j * a s i k) - ∑ i ∈ range N, a 0 i j * a 0 i k| := by
      have := ha
      fun_prop
    have := hcont.tendsto 0
    simp only [sub_self, abs_zero] at this
    exact this.eventually (gt_mem_nhds hε)
  filter_upwards [key] with s hs
  refine ⟨(1 + c) / 2, by linarith, by linarith, fun x => ?_⟩
  have h1 := hc x
  rw [sum_sq_expand] at h1 ⊢
  set X := ∑ j ∈ range N, x j ^ 2
  have hX : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  have h2 : ∑ j ∈ range N, ∑ k ∈ range N, (∑ i ∈ range N, a s i j * a s i k) * (x j * x k)
      ≤ ∑ j ∈ range N, ∑ k ∈ range N, ((∑ i ∈ range N, a 0 i j * a 0 i k) * (x j * x k)
        + ε * ((x j ^ 2 + x k ^ 2) / 2)) := by
    refine sum_le_sum fun j hj => sum_le_sum fun k hk => ?_
    have h3 := (hs j hj k hk).le
    set P := ∑ i ∈ range N, a s i j * a s i k
    set Q := ∑ i ∈ range N, a 0 i j * a 0 i k
    have h4 : (P - Q) * (x j * x k) ≤ ε * ((x j ^ 2 + x k ^ 2) / 2) := by
      calc (P - Q) * (x j * x k) ≤ |P - Q| * |x j * x k| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ ε * ((x j ^ 2 + x k ^ 2) / 2) := by
            refine mul_le_mul h3 ?_ (abs_nonneg _) hε.le
            rw [abs_le]
            constructor <;> nlinarith [sq_nonneg (x j + x k), sq_nonneg (x j - x k)]
    linarith
  have h5 : ∑ j ∈ range N, ∑ k ∈ range N, ε * ((x j ^ 2 + x k ^ 2) / 2) = ε * N * X := by
    simp_rw [← mul_sum, ← sum_div, sum_add_distrib]
    simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum]
    ring
  simp_rw [sum_add_distrib] at h2
  rw [h5] at h2
  have h6 : ε * N ≤ (1 - c) / 2 := by
    rw [hεd, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 0 < 1 - c := by linarith
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h6 hX]

section block
variable {N : ℕ} {a : ℕ → ℕ → ℝ}

/-- Cauchy–Schwarz for the positive form `|x|² - |a x|²` against a basis vector. -/
lemma cs_form (h : Contr N a) {k : ℕ} (hk : k < N) (x : ℕ → ℝ) :
    (∑ j ∈ range N, ((if j = k then 1 else 0) - ∑ i ∈ range N, a i j * a i k) * x j) ^ 2 ≤
      (1 - ∑ i ∈ range N, a i k ^ 2) *
      (∑ j ∈ range N, x j ^ 2 - ∑ i ∈ range N, (∑ j ∈ range N, a i j * x j) ^ 2) := by
  obtain ⟨c, hc0, hc1, hc⟩ := h
  have hk' : k ∈ range N := mem_range.2 hk
  have key : ∀ t : ℝ, 0 ≤ (1 - ∑ i ∈ range N, a i k ^ 2) * (t * t) +
      (2 * ∑ j ∈ range N, ((if j = k then 1 else 0) - ∑ i ∈ range N, a i j * a i k) * x j) * t +
      (∑ j ∈ range N, x j ^ 2 - ∑ i ∈ range N, (∑ j ∈ range N, a i j * x j) ^ 2) := by
    intro t
    have h1 := hc fun j => x j + t * (if j = k then 1 else 0)
    have e1 : ∀ i, ∑ j ∈ range N, a i j * (x j + t * (if j = k then 1 else 0)) =
        ∑ j ∈ range N, a i j * x j + t * a i k := by
      intro i
      simp_rw [mul_add, sum_add_distrib]
      congr 1
      rw [sum_eq_single_of_mem k hk' (by intro b _ hb; simp [hb])]
      simp; ring
    have e2 : ∑ j ∈ range N, (x j + t * (if j = k then 1 else 0)) ^ 2 =
        ∑ j ∈ range N, x j ^ 2 + 2 * t * x k + t * t := by
      have : ∀ j, (x j + t * (if j = k then 1 else 0)) ^ 2 =
          x j ^ 2 + (if j = k then 2 * t * x k + t * t else 0) := by
        intro j; split_ifs with hj
        · subst hj; ring
        · ring
      simp_rw [this, sum_add_distrib, sum_ite_eq' , ite_eq_left hk']
      ring
    have e3 : ∑ i ∈ range N, (∑ j ∈ range N, a i j * x j + t * a i k) ^ 2 =
        ∑ i ∈ range N, (∑ j ∈ range N, a i j * x j) ^ 2 +
        2 * t * ∑ i ∈ range N, (∑ j ∈ range N, a i j * x j) * a i k +
        t * t * ∑ i ∈ range N, a i k ^ 2 := by
      simp_rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      ring
    have e4 : ∑ j ∈ range N, ((if j = k then 1 else 0) - ∑ i ∈ range N, a i j * a i k) * x j =
        x k - ∑ i ∈ range N, (∑ j ∈ range N, a i j * x j) * a i k := by
      simp_rw [sub_mul, sum_sub_distrib]
      congr 1
      · simp [hk]
      · simp_rw [sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    simp_rw [e1] at h1
    rw [e2, e3] at h1
    have h0 : (0:ℝ) ≤ ∑ j ∈ range N, x j ^ 2 + 2 * t * x k + t * t := by
      rw [← e2]; exact sum_nonneg fun _ _ => sq_nonneg _
    rw [e4]
    nlinarith
  have := discrim_le_zero key
  rw [discrim] at this
  nlinarith

lemma diag_pos (h : Contr N a) {k : ℕ} (hk : k < N) : 0 < 1 - ∑ i ∈ range N, a i k ^ 2 := by
  obtain ⟨c, hc0, hc1, hc⟩ := h
  have := hc fun j => if j = k then 1 else 0
  simp [hk] at this
  linarith

/-- Adding one new row and column `v` with zero corner keeps the block a strict contraction,
if `v vᵀ ≤ (1 - a²)/4`. Here the new index is `M`, and the indices in `[N, M)` carry zeros. -/
lemma border (hs : ∀ i j, a i j = a j i) (h : Contr N a) {M : ℕ} (hM : N ≤ M)
    (v : ℕ → ℝ)
    (hv : ∀ x : ℕ → ℝ, (∑ j ∈ range N, v j * x j) ^ 2 ≤
      (∑ j ∈ range N, x j ^ 2 - ∑ i ∈ range N, (∑ j ∈ range N, a i j * x j) ^ 2) / 4)
    (b : ℕ → ℕ → ℝ)
    (h1 : ∀ i < N, ∀ j < N, b i j = a i j)
    (h2 : ∀ i j, N ≤ i → i < M → b i j = 0) (h2' : ∀ i j, N ≤ j → j < M → b i j = 0)
    (h3 : ∀ j < N, b M j = v j) (h3' : ∀ j < N, b j M = v j) (h4 : b M M = 0) :
    Contr (M + 1) b := by
  obtain ⟨c, hc0, hc1, hc⟩ := h
  refine ⟨1 - (1 - c) / 4, by linarith, by linarith, fun x => ?_⟩
  have split : ∀ f : ℕ → ℝ, (∀ i, N ≤ i → i < M → f i = 0) →
      ∑ i ∈ range (M + 1), f i = ∑ i ∈ range N, f i + f M := by
    intro f hf
    rw [sum_range_succ]
    congr 1
    symm
    refine sum_subset (by simpa using hM) fun i hi hi' => hf i (by simpa using hi') (by simpa using hi)
  have r1 : ∀ i, ∑ j ∈ range (M + 1), b i j * x j = ∑ j ∈ range N, b i j * x j + b i M * x M := by
    intro i
    exact split _ fun j hj hj' => by simp [h2' i j hj hj']
  simp_rw [r1]
  rw [split _ (fun i hi hi' => by simp [h2 i _ hi hi'])]
  have r2 : ∑ i ∈ range N, (∑ j ∈ range N, b i j * x j + b i M * x M) ^ 2 =
      ∑ i ∈ range N, (∑ j ∈ range N, a i j * x j + v i * x M) ^ 2 := by
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    rw [h3' i hi]
    congr 2
    exact sum_congr rfl fun j hj => by rw [h1 i hi j (mem_range.1 hj)]
  have r3 : ∑ j ∈ range N, b M j * x j = ∑ j ∈ range N, v j * x j :=
    sum_congr rfl fun j hj => by rw [h3 j (mem_range.1 hj)]
  rw [r2, r3, h4]
  have r4 : ∑ j ∈ range N, x j ^ 2 + x M ^ 2 ≤ ∑ j ∈ range (M + 1), x j ^ 2 := by
    rw [sum_range_succ]
    gcongr
  set y : ℕ → ℝ := fun i => ∑ j ∈ range N, a i j * x j with hy
  have r5 : ∑ i ∈ range N, (y i + v i * x M) ^ 2 = ∑ i ∈ range N, y i ^ 2 +
      2 * x M * ∑ i ∈ range N, v i * y i + x M ^ 2 * ∑ i ∈ range N, v i ^ 2 := by
    simp_rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have q1 := hv x
  have q2 := hv y
  have q3 := hv v
  have q4 := hc x
  -- |v|² ≤ 1/4
  have p0 : 0 ≤ ∑ i ∈ range N, v i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have p1 : ∑ i ∈ range N, v i ^ 2 ≤ 1 / 4 := by
    have : 0 ≤ ∑ i ∈ range N, (∑ j ∈ range N, a i j * v j) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have e : ∑ j ∈ range N, v j * v j = ∑ i ∈ range N, v i ^ 2 := sum_congr rfl fun _ _ => by ring
    rw [e] at q3
    nlinarith
  -- 2|ax|² ≤ |x|² + |a²x|²
  have p2 : 2 * ∑ i ∈ range N, y i ^ 2 ≤ ∑ j ∈ range N, x j ^ 2 +
      ∑ i ∈ range N, (∑ j ∈ range N, a i j * y j) ^ 2 := by
    have e : ∑ i ∈ range N, y i ^ 2 = ∑ i ∈ range N, x i * ∑ j ∈ range N, a i j * y j := by
      have : ∀ i, y i ^ 2 = ∑ j ∈ range N, x j * (a j i * y i) := by
        intro i
        rw [sq]; nth_rewrite 1 [hy]
        simp only [sum_mul]
        exact sum_congr rfl fun j _ => by rw [hs i j]; ring
      simp_rw [this, mul_sum]
      rw [sum_comm]
    rw [e, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - ∑ j ∈ range N, a i j * y j)]
  change ∑ i ∈ range N, (y i + v i * x M) ^ 2 + _ ≤ _
  rw [r5]
  change _ ≤ (∑ j ∈ range N, x j ^ 2 - ∑ i ∈ range N, y i ^ 2) / 4 at q1
  change ∑ i ∈ range N, y i ^ 2 ≤ _ at q4
  set X := ∑ j ∈ range N, x j ^ 2
  set Y := ∑ i ∈ range N, y i ^ 2
  set V := ∑ i ∈ range N, v i ^ 2
  set A := ∑ j ∈ range N, v j * x j
  set B := ∑ i ∈ range N, v i * y i
  set Z := ∑ i ∈ range N, (∑ j ∈ range N, a i j * y j) ^ 2
  have p3 : B ^ 2 ≤ (X - Y) / 4 := by linarith
  have p4 : 2 * x M * B ≤ (x M) ^ 2 / 2 + 2 * B ^ 2 := by nlinarith [sq_nonneg (x M - 2 * B)]
  have p5 : x M ^ 2 * V ≤ x M ^ 2 * (1 / 4) := mul_le_mul_of_nonneg_left p1 (sq_nonneg _)
  have p6 : (1 - (1 - c) / 4) * (X + x M ^ 2) ≤ (1 - (1 - c) / 4) * ∑ j ∈ range (M + 1), x j ^ 2 :=
    mul_le_mul_of_nonneg_left r4 (by linarith)
  have p7 : 0 ≤ c * x M ^ 2 := by positivity
  nlinarith
end block

/-- The scaled Hankel matrix. -/
def U (h d : ℕ → ℝ) (i j : ℕ) : ℝ := h (i + j) * d i * d j

lemma U_symm (h d : ℕ → ℝ) (i j : ℕ) : U h d i j = U h d j i := by
  simp [U, add_comm i j]; ring

/-- One step of the construction. -/
lemma step {N : ℕ} {h d : ℕ → ℝ} (hd : ∀ j, 0 < d j) (hc : Contr N (U h d)) {k : ℕ} (hk : k < N) :
    ∃ (N' : ℕ) (h' d' : ℕ → ℝ), N < N' ∧ (∀ j, 0 < d' j) ∧ Contr N' (U h' d') ∧
      (∀ j < N, d' j = d j) ∧ (∀ m < 2 * N, h' m = h m) ∧
      1 - ∑ i ∈ range N', U h' d' i k ^ 2 ≤ 3 / 4 * (1 - ∑ i ∈ range N, U h d i k ^ 2) := by
  have hD := diag_pos hc hk
  set D := 1 - ∑ i ∈ range N, U h d i k ^ 2 with hDdef
  set r := Real.sqrt D
  have hr : 0 < r := Real.sqrt_pos.2 hD
  have hr2 : r ^ 2 = D := Real.sq_sqrt hD.le
  set v : ℕ → ℝ := fun j =>
    ((if j = k then 1 else 0) - ∑ i ∈ range N, U h d i j * U h d i k) / (2 * r) with hv
  have hvk : v k = r / 2 := by
    have : (1:ℝ) - ∑ i ∈ range N, U h d i k * U h d i k = r ^ 2 := by
      rw [hr2, hDdef]; congr 1; exact sum_congr rfl fun _ _ => by ring
    simp only [hv, ite_true, this]
    field_simp
  let M := 2 * N
  let h' : ℕ → ℝ := fun m => if m < M then h m else if m < M + N then v (m - M) / d (m - M) else 0
  let e : ℝ → ℕ → ℝ := fun s j => if j < N then d j else if j < M then s else 1
  have hcont : ∀ i j, Continuous fun s => U h' (e s) i j := by
    intro i j
    have he : ∀ j, Continuous fun s => e s j := by
      intro j
      simp only [e]
      split_ifs <;> fun_prop
    have h1 := he i
    have h2 := he j
    simp only [U]
    fun_prop
  have hMk : ∀ s, ∀ j < N, U h' (e s) M j = v j := by
    intro s j hj
    have := (hd j).ne'
    have a1 : ¬ (M + j < M) := by omega
    have a2 : M + j < M + N := by omega
    have a3 : ¬ (M < N) := by omega
    simp only [U, h', e, a1, a2, a3, hj, ite_true, ite_false, lt_irrefl, Nat.add_sub_cancel_left]
    field_simp
  have hold : ∀ s, ∀ i < N, ∀ j < N, U h' (e s) i j = U h d i j := by
    intro s i hi j hj
    have : i + j < M := by omega
    simp only [U, h', e, hi, hj, this, ite_true]
  have h0 : Contr (M + 1) (U h' (e 0)) := by
    refine border (a := U h d) (U_symm h d) hc (by omega) v ?_ _ (hold 0) ?_ ?_ (hMk 0) ?_ ?_
    · intro x
      have := cs_form hc hk x
      have e1 : ∑ j ∈ range N, v j * x j = (∑ j ∈ range N,
          ((if j = k then 1 else 0) - ∑ i ∈ range N, U h d i j * U h d i k) * x j) / (2 * r) := by
        rw [sum_div]
        exact sum_congr rfl fun j _ => by simp only [hv]; ring
      rw [e1, div_pow, div_le_iff₀ (by positivity)]
      rw [mul_pow, hr2]
      linarith
    · intro i j hi hi'
      have : ¬ i < N := by omega
      simp [U, e, this, hi']
    · intro i j hi hi'
      have : ¬ j < N := by omega
      simp [U, e, this, hi']
    · intro j hj
      rw [U_symm]; exact hMk 0 j hj
    · have a1 : ¬ (M + M < M) := by omega
      have a2 : ¬ (M + M < M + N) := by omega
      simp only [U, h', a1, a2, ite_false]; ring
  have hev := contr_eventually (M + 1) _ hcont h0
  obtain ⟨s, hs, hs0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))).exists
  refine ⟨M + 1, h', e s, by omega, ?_, hs, ?_, ?_, ?_⟩
  · intro j
    simp only [e]
    split_ifs
    · exact hd j
    · exact hs0
    · exact one_pos
  · intro j hj; simp [e, hj]
  · intro m hm; simp only [h', M, hm, ite_true]
  · rw [sum_range_succ, hMk s k hk, hvk]
    have : ∑ i ∈ range N, U h d i k ^ 2 ≤ ∑ i ∈ range M, U h' (e s) i k ^ 2 := by
      calc _ = ∑ i ∈ range N, U h' (e s) i k ^ 2 :=
            sum_congr rfl fun i hi => by rw [hold s i (mem_range.1 hi) k hk]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by simp; omega) fun _ _ _ => sq_nonneg _
    have : (r / 2) ^ 2 = D / 4 := by rw [div_pow, hr2]; norm_num
    rw [this]
    linarith

/-- State of the construction. -/
structure St where
  N : ℕ
  h : ℕ → ℝ
  d : ℕ → ℝ
  pos : ∀ j, 0 < d j
  contr : Contr N (U h d)

lemma step' (S : St) (k : ℕ) (hk : k < S.N) : ∃ T : St, S.N < T.N ∧ (∀ j < S.N, T.d j = S.d j) ∧
    (∀ m < 2 * S.N, T.h m = S.h m) ∧
    1 - ∑ i ∈ range T.N, U T.h T.d i k ^ 2 ≤ 3 / 4 * (1 - ∑ i ∈ range S.N, U S.h S.d i k ^ 2) := by
  obtain ⟨N', h', d', h1, h2, h3, h4, h5, h6⟩ := step S.pos S.contr hk
  exact ⟨⟨N', h', d', h2, h3⟩, h1, h4, h5, h6⟩

/-- initial state: the 1 × 1 zero block -/
def S0 : St := ⟨1, fun _ => 0, fun _ => 1, fun _ => one_pos, 0, le_refl _, zero_lt_one, by simp [U]⟩

open Classical in
noncomputable def nxt (S : St) (k : ℕ) : St := if hk : k < S.N then (step' S k hk).choose else S

noncomputable def stg : ℕ → St
  | 0 => S0
  | n + 1 => nxt (stg n) (Nat.unpair n).1

lemma stg_N (n : ℕ) : n < (stg n).N := by
  induction n with
  | zero => simp [stg, S0]
  | succ n ih =>
    have hk : (Nat.unpair n).1 < (stg n).N := lt_of_le_of_lt (Nat.unpair_left_le n) ih
    have := (step' (stg n) _ hk).choose_spec.1
    rw [stg, nxt, dite_eq_left hk]
    omega

lemma stg_step (n : ℕ) : (stg n).N < (stg (n + 1)).N ∧
    (∀ j < (stg n).N, (stg (n + 1)).d j = (stg n).d j) ∧
    (∀ m < 2 * (stg n).N, (stg (n + 1)).h m = (stg n).h m) ∧
    1 - ∑ i ∈ range (stg (n + 1)).N, U (stg (n + 1)).h (stg (n + 1)).d i (Nat.unpair n).1 ^ 2 ≤
      3 / 4 * (1 - ∑ i ∈ range (stg n).N, U (stg n).h (stg n).d i (Nat.unpair n).1 ^ 2) := by
  have hk : (Nat.unpair n).1 < (stg n).N := lt_of_le_of_lt (Nat.unpair_left_le n) (stg_N n)
  have := (step' (stg n) _ hk).choose_spec
  rw [stg, nxt, dite_eq_left hk]
  exact this

/-- **Combinatorial core**: a Hankel matrix scaled by a positive diagonal whose rows are
orthonormal. -/
theorem exists_hankel : ∃ h d : ℕ → ℝ, (∀ j, 0 < d j) ∧ (∀ k, HasSum (fun i => U h d i k ^ 2) 1) ∧
    ∀ k l, k ≠ l → HasSum (fun i => U h d i k * U h d i l) 0 := by
  have mono : StrictMono fun n => (stg n).N := strictMono_nat_of_lt_succ fun n => (stg_step n).1
  have dst : ∀ n m, n ≤ m → ∀ j < (stg n).N, (stg m).d j = (stg n).d j := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => intros; rfl
    | succ m hm ih =>
      intro j hj
      rw [(stg_step m).2.1 j (lt_of_lt_of_le hj (mono.monotone hm)), ih j hj]
  have hst : ∀ n m, n ≤ m → ∀ j < 2 * (stg n).N, (stg m).h j = (stg n).h j := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => intros; rfl
    | succ m hm ih =>
      intro j hj
      have : (stg n).N ≤ (stg m).N := mono.monotone hm
      rw [(stg_step m).2.2.1 j (by omega), ih j hj]
  let h : ℕ → ℝ := fun m => (stg m).h m
  let d : ℕ → ℝ := fun j => (stg j).d j
  have hd : ∀ n, ∀ j < (stg n).N, d j = (stg n).d j := by
    intro n j hj
    rcases le_total n j with hnj | hnj
    · exact dst n j hnj j hj
    · exact (dst j n hnj j (stg_N j)).symm
  have hh : ∀ n, ∀ j < 2 * (stg n).N, h j = (stg n).h j := by
    intro n j hj
    rcases le_total n j with hnj | hnj
    · exact hst n j hnj j hj
    · exact (hst j n hnj j (by have := stg_N j; omega)).symm
  have hU : ∀ n, ∀ i < (stg n).N, ∀ j < (stg n).N, U h d i j = U (stg n).h (stg n).d i j := by
    intro n i hi j hj
    simp only [U]
    rw [hd n i hi, hd n j hj, hh n (i + j) (by omega)]
  have hC : ∀ n, Contr (stg n).N (U h d) := by
    intro n
    obtain ⟨c, h0, h1, h2⟩ := (stg n).contr
    refine ⟨c, h0, h1, fun x => ?_⟩
    convert h2 x using 1
    exact sum_congr rfl fun i hi => by
      congr 1
      exact sum_congr rfl fun j hj => by rw [hU n i (mem_range.1 hi) j (mem_range.1 hj)]
  let D : ℕ → ℕ → ℝ := fun k n => 1 - ∑ i ∈ range (stg n).N, U h d i k ^ 2
  have hDanti : ∀ k, Antitone (D k) := by
    intro k n m hnm
    have : ∑ i ∈ range (stg n).N, U h d i k ^ 2 ≤ ∑ i ∈ range (stg m).N, U h d i k ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (by simpa using mono.monotone hnm) fun _ _ _ => sq_nonneg _
    simp only [D]; linarith
  have hDpos : ∀ k n, k ≤ n → 0 < D k n := fun k n hkn =>
    diag_pos (hC n) (lt_of_le_of_lt hkn (stg_N n))
  have hDstep : ∀ k m, D k (Nat.pair k m + 1) ≤ 3 / 4 * D k (Nat.pair k m) := by
    intro k m
    set n := Nat.pair k m with hn
    have hkn : k ≤ n := Nat.left_le_pair k m
    have := (stg_step n).2.2.2
    rw [hn, Nat.unpair_pair, ← hn] at this
    have k1 : k < (stg n).N := lt_of_le_of_lt hkn (stg_N n)
    have k2 : k < (stg (n + 1)).N := lt_trans k1 (stg_step n).1
    simp only [D]
    have e1 : ∑ i ∈ range (stg n).N, U h d i k ^ 2 =
        ∑ i ∈ range (stg n).N, U (stg n).h (stg n).d i k ^ 2 :=
      sum_congr rfl fun i hi => by rw [hU n i (mem_range.1 hi) k k1]
    have e2 : ∑ i ∈ range (stg (n + 1)).N, U h d i k ^ 2 =
        ∑ i ∈ range (stg (n + 1)).N, U (stg (n + 1)).h (stg (n + 1)).d i k ^ 2 :=
      sum_congr rfl fun i hi => by rw [hU (n + 1) i (mem_range.1 hi) k k2]
    rw [e1, e2]
    exact this
  have hDlim : ∀ k, Tendsto (D k) atTop (𝓝 0) := by
    intro k
    have hDnn : ∀ n, 0 ≤ D k n := fun n =>
      le_trans (hDpos k (max k n) (le_max_left _ _)).le (hDanti k (le_max_right _ _))
    obtain ⟨L, hL⟩ : ∃ L, Tendsto (D k) atTop (𝓝 L) :=
      ⟨_, tendsto_atTop_ciInf (hDanti k) ⟨0, by rintro _ ⟨n, rfl⟩; exact hDnn n⟩⟩
    have hp : Tendsto (fun m => Nat.pair k m) atTop atTop :=
      tendsto_atTop_mono (fun m => Nat.right_le_pair k m) tendsto_id
    have l1 : Tendsto (fun m => D k (Nat.pair k m + 1)) atTop (𝓝 L) :=
      hL.comp ((tendsto_add_atTop_nat 1).comp hp)
    have l2 : Tendsto (fun m => 3 / 4 * D k (Nat.pair k m)) atTop (𝓝 (3 / 4 * L)) :=
      (hL.comp hp).const_mul _
    have := le_of_tendsto_of_tendsto' l1 l2 (hDstep k)
    have h0 : 0 ≤ L := ge_of_tendsto' hL hDnn
    have : L = 0 := by linarith
    rwa [this] at hL
  have hsq : ∀ k, HasSum (fun i => U h d i k ^ 2) 1 := by
    intro k
    rw [hasSum_iff_tendsto_nat_of_nonneg fun _ => sq_nonneg _]
    have hm : Monotone fun n => ∑ i ∈ range n, U h d i k ^ 2 := fun a b hab =>
      sum_le_sum_of_subset_of_nonneg (by simpa using hab) fun _ _ _ => sq_nonneg _
    refine (tendsto_iff_tendsto_subseq_of_monotone hm mono.tendsto_atTop).2 ?_
    have := (hDlim k).const_sub 1
    simpa [D, Function.comp_def] using this
  refine ⟨h, d, fun j => (stg j).pos j, hsq, fun k l hkl => ?_⟩
  have hsum : Summable fun i => U h d i k * U h d i l := by
    refine Summable.of_norm_bounded ((hsq k).summable.add (hsq l).summable) fun i => ?_
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (U h d i k + U h d i l), sq_nonneg (U h d i k - U h d i l)]
  have l1 : Tendsto (fun n => ∑ i ∈ range (stg n).N, U h d i k * U h d i l) atTop
      (𝓝 (∑' i, U h d i k * U h d i l)) :=
    hsum.hasSum.tendsto_sum_nat.comp mono.tendsto_atTop
  have l2 : Tendsto (fun n => ∑ i ∈ range (stg n).N, U h d i k * U h d i l) atTop (𝓝 0) := by
    have l3 : Tendsto (fun n => (∑ i ∈ range (stg n).N, U h d i k * U h d i l) ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using (hDlim l).mul (hDlim k)) (Eventually.of_forall fun _ => sq_nonneg _) ?_
      filter_upwards [eventually_ge_atTop (max k l)] with n hn
      have k1 : k < (stg n).N := lt_of_le_of_lt (le_trans (le_max_left _ _) hn) (stg_N n)
      have k2 : l < (stg n).N := lt_of_le_of_lt (le_trans (le_max_right _ _) hn) (stg_N n)
      have := cs_form (hC n) k2 fun j => if j = k then 1 else 0
      simpa [D, k1, hkl] using this
    have := l3.sqrt
    simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at this
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 this
  rw [tendsto_nhds_unique l2 l1]
  exact hsum.hasSum

/-! ### From the matrix to the operator -/

lemma mem_dom (lam : ℕ → ℂ) (f : H) :
    f ∈ (weightedShift lam).domain ↔ Summable fun n => ‖lam n * f n‖ ^ 2 := Iff.rfl

lemma shift_zero (lam : ℕ → ℂ) (f : (weightedShift lam).domain) :
    (weightedShift lam f : H) 0 = 0 := rfl

lemma shift_succ (lam : ℕ → ℂ) (f : (weightedShift lam).domain) (n : ℕ) :
    (weightedShift lam f : H) (n + 1) = lam n * (f : H) n := rfl

/-- Sanity check: `W_λ e_n = λ_n e_{n+1}`. -/
lemma shift_basis (lam : ℕ → ℂ) (n : ℕ) :
    ∃ hn : (lp.single 2 n (1 : ℂ) : H) ∈ (weightedShift lam).domain,
      weightedShift lam ⟨lp.single 2 n (1 : ℂ), hn⟩ = lam n • (lp.single 2 (n + 1) (1 : ℂ) : H) := by
  refine ⟨?_, ?_⟩
  · rw [mem_dom]
    refine summable_of_ne_finset_zero (s := {n}) fun m hm => ?_
    have : m ≠ n := by simpa using hm
    simp [lp.single_apply, this]
  · ext m
    cases m with
    | zero => rw [shift_zero]; simp [lp.single_apply]
    | succ m =>
      rw [shift_succ]
      by_cases hm : m = n
      · subst hm; simp [lp.single_apply]
      · simp [lp.single_apply, hm]

lemma dense_dom (lam : ℕ → ℂ) : Dense ((weightedShift lam).domain : Set H) := by
  intro f
  have := lp.hasSum_single (E := fun _ : ℕ => ℂ) (p := 2) (by norm_num) f
  refine mem_closure_of_tendsto this (Eventually.of_forall fun s => ?_)
  refine Submodule.sum_mem _ fun i _ => ?_
  have h1 := (weightedShift lam).domain.smul_mem (f i) (shift_basis lam i).1
  convert h1 using 1
  rw [← lp.single_smul]; simp

/-- drop a vanishing zeroth term -/
lemma hasSum_shift {F : ℕ → ℂ} {a : ℂ} (h : HasSum F a) (h0 : F 0 = 0) :
    HasSum (fun n => F (n + 1)) a := by
  have := (hasSum_nat_add_iff' (f := F) (g := a) 1).2 h
  simpa [h0] using this

set_option maxHeartbeats 1000000 in
theorem main_symmetric (h d : ℕ → ℝ) (hd : ∀ j, 0 < d j) (h1 : ∀ k, HasSum (fun i => U h d i k ^ 2) 1)
    (h2 : ∀ k l, k ≠ l → HasSum (fun i => U h d i k * U h d i l) 0) :
    IsComplexSymmetric (weightedShift fun n => ((d n / d (n + 1) : ℝ) : ℂ)) := by
  refine ⟨dense_dom _, ?_⟩
  let u : ℕ → H := fun k => ⟨fun i => (U h d i k : ℂ), (mem2 _).2 (by
    simpa [Complex.norm_real] using (h1 k).summable)⟩
  have hu : ∀ k i, (u k) i = (U h d i k : ℂ) := fun _ _ => rfl
  have hon : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro k l
    have a1 := lp.hasSum_inner (𝕜 := ℂ) (u k) (u l)
    have a2 : (fun i => ⟪(u k) i, (u l) i⟫_ℂ) =
        fun i => ((U h d i k * U h d i l : ℝ) : ℂ) := by
      ext i
      simp [hu, mul_comm]
    rw [a2] at a1
    by_cases hkl : k = l
    · subst hkl
      have := Complex.hasSum_ofReal.2 (h1 k)
      simp only [_root_.sq] at this
      simpa using a1.unique this
    · have := Complex.hasSum_ofReal.2 (h2 k l hkl)
      simpa [hkl] using a1.unique this
  let V : H →ₗᵢ[ℂ] H := hon.orthogonalFamily.linearIsometry
  have hV : ∀ x : H, HasSum (fun i => x i • u i) (V x) := fun x => by
    simpa using hon.orthogonalFamily.hasSum_linearIsometry x
  have hVs : ∀ i, V (lp.single 2 i (1 : ℂ)) = u i := fun i => by
    have := hon.orthogonalFamily.linearIsometry_apply_single (i := i) (1 : ℂ)
    exact this.trans (by simp)
  have hin : ∀ (i : ℕ) (x : H), ⟪(lp.single 2 i (1 : ℂ) : H), x⟫_ℂ = x i := fun i x => by
    rw [lp.inner_single_left]; simp
  -- pairing with `u i`
  have hui : ∀ (i : ℕ) (x : H), HasSum (fun k => x k * (U h d k i : ℂ)) ⟪u i, x⟫_ℂ := fun i x => by
    have := lp.hasSum_inner (𝕜 := ℂ) (u i) x
    simpa [hu] using this
  have hVc : ∀ (x : H) (i : ℕ), (V x) i = ⟪u i, x⟫_ℂ := by
    intro x i
    have a1 := (hV x).mapL (innerSL ℂ (lp.single 2 i (1 : ℂ) : H))
    simp only [innerSL_apply_apply, hin] at a1
    refine a1.unique ?_
    have := hui i x
    convert this using 2 with k
    rw [U_symm]
    simp [hu]
  have hVstar : ∀ x : H, star (V x) = V (star x) := by
    intro x
    ext i
    rw [lp.star_apply, hVc, hVc]
    have a1 := (hui i x).star
    refine a1.unique ?_
    convert hui i (star x) using 2 with k
    simp
  have hVV : ∀ x : H, V (V x) = x := by
    intro x
    ext i
    rw [hVc, ← hVs, V.inner_map_map, hin]
  refine ⟨fun f : H => V (star f), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro f g; simp
  · intro a f; simp
  · intro f; simp [hVstar, hVV]
  · intro f g
    rw [V.inner_map_map, lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun i => ?_
    simp [mul_comm]
  -- C-symmetry
  set lam : ℕ → ℂ := fun n => ((d n / d (n + 1) : ℝ) : ℂ) with hlam
  have hrel : ∀ j k, lam j * (U h d (j + 1) k : ℂ) = lam k * (U h d j (k + 1) : ℂ) := by
    intro j k
    have a1 := (hd (j + 1)).ne'
    have a2 := (hd (k + 1)).ne'
    rw [hlam]
    simp only
    norm_cast
    simp only [U]
    rw [show j + 1 + k = j + (k + 1) by ring]
    field_simp
  have hC : ∀ x y : H, HasSum (fun i => x i * ⟪u i, y⟫_ℂ) ⟪V (star x), y⟫_ℂ := by
    intro x y
    have a1 := ((hV (star x)).mapL (innerSL ℂ y)).star
    simp only [innerSL_apply_apply] at a1
    convert a1 using 1
    · ext i
      simp [inner_smul_right]
    · simp
  have hstep : ∀ (k : ℕ) (g : (weightedShift lam).domain),
      lam k * ⟪u (k + 1), (g : H)⟫_ℂ = ⟪u k, weightedShift lam g⟫_ℂ := by
    intro k g
    have a1 := (hui (k + 1) (g : H)).mul_left (lam k)
    have a2 := hasSum_shift (hui k (weightedShift lam g)) (by rw [shift_zero]; simp)
    refine a1.unique ?_
    convert a2 using 2 with j
    rw [shift_succ]
    linear_combination -((g : H) j) * hrel j k
  have key : ∀ f g : (weightedShift lam).domain,
      ⟪V (star (weightedShift lam f)), (g : H)⟫_ℂ = ⟪V (star (f : H)), weightedShift lam g⟫_ℂ := by
    intro f g
    have a1 := hasSum_shift (hC (weightedShift lam f) g) (by rw [shift_zero]; simp)
    refine a1.unique ?_
    convert hC (f : H) (weightedShift lam g) using 2 with k
    rw [shift_succ, ← hstep]
    ring
  intro f
  have hf : V (star (f : H)) ∈ (weightedShift lam)†.domain :=
    LinearPMap.mem_adjoint_domain_of_exists _ ⟨V (star (weightedShift lam f)), fun g => key f g⟩
  refine ⟨hf, ?_⟩
  have := LinearPMap.adjoint_apply_eq (dense_dom lam) ⟨_, hf⟩ (fun g => key f g)
  simp only
  rw [this, hVstar, hVV, star_star]

/-- Affirmative answer to Problems 21 and 24 of arXiv:2411.17664. -/
theorem solution : Statement := by
  obtain ⟨h, d, hd, h1, h2⟩ := exists_hankel
  have hm := main_symmetric h d hd h1 h2
  have hpos : ∀ n, 0 < d n / d (n + 1) := fun n => div_pos (hd n) (hd (n + 1))
  have hfin : {i | (fun n => ((d n / d (n + 1) : ℝ) : ℂ)) i = 0}.Finite := by
    have : {i | (fun n => ((d n / d (n + 1) : ℝ) : ℂ)) i = 0} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun i hi =>
        (hpos i).ne' (Complex.ofReal_eq_zero.1 hi)
    rw [this]
    exact Set.finite_empty
  exact ⟨⟨fun n => d n / d (n + 1), hpos, hm⟩, ⟨_, hfin, hm⟩⟩

end Swarm
