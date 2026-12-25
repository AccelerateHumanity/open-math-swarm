import Mathlib

namespace Swarm

open Finset

/-- A finite undirected graph in the convention of the paper (Section 2): multiple edges, whole-loops
and half-loops are allowed. `E` is the set of directed edges, `tail` gives the tail of a directed
edge and `inv` is the involution `e ↦ e⁻¹`; the head of `e` is the tail of `e⁻¹`. A half-loop is a
directed edge with `inv e = e`. -/
structure Graph where
  /-- vertices -/
  V : Type
  /-- directed edges -/
  E : Type
  [fV : Fintype V]
  [fE : Fintype E]
  [dV : DecidableEq V]
  [dE : DecidableEq E]
  /-- tail of a directed edge -/
  tail : E → V
  /-- inverse of a directed edge -/
  inv : E → E
  inv_inv : ∀ e, inv (inv e) = e

attribute [instance] Graph.fV Graph.fE Graph.dV Graph.dE

/-- The head of a directed edge. -/
def Graph.head (G : Graph) (e : G.E) : G.V := G.tail (G.inv e)

/-- The degree of `v`: the number of directed edges with tail `v` (a half-loop counts once, a
whole-loop twice). -/
def Graph.deg (G : Graph) (v : G.V) : ℕ := #{e : G.E | G.tail e = v}

/-- Connectedness: there is a vertex, and any two vertices are joined by a walk. -/
def Graph.Connected (G : Graph) : Prop :=
  Nonempty G.V ∧ ∀ u v : G.V,
    Relation.ReflTransGen (fun a b => ∃ e : G.E, G.tail e = a ∧ G.head e = b) u v

/-- The non-backtracking matrix: `B f e = 1` if `head f = tail e` and `e ≠ f⁻¹`, else `0`. -/
def Graph.nbMatrix (G : Graph) : Matrix G.E G.E ℂ :=
  Matrix.of fun f e => if G.head f = G.tail e ∧ e ≠ G.inv f then 1 else 0

/-- `ρ(G)`, the spectral radius of the non-backtracking matrix. By Corollary 2.5 of the paper it is
the growth rate of the universal covering tree of `G`. -/
noncomputable def Graph.rho (G : Graph) : ENNReal := spectralRadius ℂ G.nbMatrix

/-- The family `D(H)` of the paper: connected graphs with the same proportion of vertices of each
degree as `H`, i.e. `#{v ∈ G : deg v = k} / |V(G)| = #{v ∈ H : deg v = k} / |V(H)|` for all `k`. -/
def InD (H G : Graph) : Prop :=
  G.Connected ∧ ∀ k : ℕ,
    #{v : G.V | G.deg v = k} * Fintype.card H.V = #{v : H.V | H.deg v = k} * Fintype.card G.V

/-- The graph `H₂₃` of the paper: a degree 2 vertex `0` joined by two edges to a degree 3 vertex `1`
which carries a half-loop. Directed edges `0, 1` go from `0` to `1`, their inverses are `2, 3`,
and `4` is the half-loop. -/
def H23 : Graph where
  V := Fin 2
  E := Fin 5
  tail := ![0, 0, 1, 1, 1]
  inv := ![2, 3, 0, 1, 4]
  inv_inv := by decide

/-- Conjecture 2 of Section 6 of "On the Girth of Graph Lifts" (arXiv:2401.01238): the minimal
possible `ρ` for a graph in `D(H₂₃)` (connected graphs with half of the vertices of degree 2 and
half of degree 3) is `ρ(H₂₃)`. -/
def Statement : Prop :=
  IsLeast {r : ENNReal | ∃ G : Graph, InD H23 G ∧ G.rho = r} H23.rho

/-! ### Constants -/

/-- The real root of `x^3 = x + 2`. -/
lemma exists_root : ∃ r : ℝ, 1.52137 ≤ r ∧ r ≤ 1.52138 ∧ r ^ 3 = r + 2 := by
  have h := intermediate_value_Icc (a := (1.52137 : ℝ)) (b := 1.52138) (by norm_num)
    (f := fun x => x ^ 3 - x - 2) (by fun_prop)
  obtain ⟨r, hr, h0⟩ := h (show (0 : ℝ) ∈ _ by constructor <;> norm_num)
  exact ⟨r, hr.1, hr.2, by simp only at h0; linarith⟩

lemma log_le_of_pow {w q : ℝ} (m n : ℕ) (hn : 0 < n) (hw : 0 < w) (hq : w ≤ q)
    (h : q ^ n * 2 ^ m ≤ 1) : Real.log w ≤ -((m : ℝ) / n) * Real.log 2 := by
  have h1 : w ^ n * 2 ^ m ≤ 1 := le_trans (by gcongr) h
  have h2 := Real.log_nonpos (by positivity) h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : Real.log w ≤ -(m * Real.log 2) / n := by
    rw [le_div_iff₀ hn']; linarith
  calc _ ≤ _ := this
    _ = _ := by ring

/-- `t log t`. -/
noncomputable def xl (t : ℝ) : ℝ := t * Real.log t

lemma xl_le {w q : ℝ} (m n : ℕ) (hn : 0 < n) (hw : 0 < w) (hq : w ≤ q)
    (h : q ^ n * 2 ^ m ≤ 1) : xl w ≤ w * (-((m : ℝ) / n) * Real.log 2) :=
  mul_le_mul_of_nonneg_left (log_le_of_pow m n hn hw hq h) hw.le

/-- The three weights. -/
noncomputable def P (r : ℝ) : Fin 3 → ℝ := ![4 / r ^ 3, 1, 3 / 4]

/-- The three charges, `K = 13/10 log 2`. -/
noncomputable def Q (r : ℝ) : Fin 3 → ℝ :=
  ![0, 13 / 20 * Real.log 2 - Real.log r, 13 / 10 * Real.log 2 - 3 / 2 * Real.log r]

/-- Entropy at a vertex of degree three. -/
noncomputable def ent (x y z : ℝ) : ℝ :=
  xl x + xl y + xl z - 2 * (xl ((x + y - z) / 2) + xl ((x + z - y) / 2) + xl ((y + z - x) / 2))

lemma P_bounds {r : ℝ} (h1 : 1.52137 ≤ r) (h2 : r ≤ 1.52138) (h3 : r ^ 3 = r + 2) :
    1.1359 ≤ 4 / r ^ 3 ∧ 4 / r ^ 3 ≤ 1.13593 := by
  rw [h3]
  constructor
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]; linarith

lemma P_tri {r : ℝ} (h1 : 1.52137 ≤ r) (h2 : r ≤ 1.52138) (h3 : r ^ 3 = r + 2) (i j k : Fin 3) :
    0 < P r i + P r j - P r k := by
  obtain ⟨a1, a2⟩ := P_bounds h1 h2 h3
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [P] <;> linarith

lemma P_pos {r : ℝ} (h1 : 1.52137 ≤ r) (i : Fin 3) : 0 < P r i := by
  have : 0 < r := by linarith
  fin_cases i <;> simp [P]
  positivity

set_option maxHeartbeats 4000000 in
lemma ent_bound {r : ℝ} (h1 : 1.52137 ≤ r) (h2 : r ≤ 1.52138) (h3 : r ^ 3 = r + 2)
    (i j k : Fin 3) :
    Real.log r * (P r i + P r j + P r k) + 13 / 10 * Real.log 2 - (Q r i + Q r j + Q r k)
      ≤ ent (P r i) (P r j) (P r k) := by
  obtain ⟨a1, a2⟩ := P_bounds h1 h2 h3
  have r0 : 0 < r := by linarith
  have hla : Real.log (4 / r ^ 3) = 2 * Real.log 2 - 3 * Real.log r := by
    rw [Real.log_div (by norm_num) (by positivity), Real.log_pow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  have hla2 : Real.log (4 / r ^ 3 / 2) = Real.log 2 - 3 * Real.log r := by
    rw [Real.log_div (by positivity) (by norm_num), hla]; ring
  have hs : 1 - 4 / r ^ 3 / 2 = (r ^ 2)⁻¹ := by
    field_simp; nlinarith
  have hls : Real.log (1 - 4 / r ^ 3 / 2) = - (2 * Real.log r) := by
    rw [hs, Real.log_inv, Real.log_pow]; push_cast; ring
  have l0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hh : Real.log (1 / 2) = - Real.log 2 := by
    rw [one_div, Real.log_inv]
  have hq : Real.log (1 / 4) = - (2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  -- bounds for log r
  have L1 : Real.log r ≤ 66 / 109 * Real.log 2 := by
    have : r ^ 109 ≤ 2 ^ 66 := le_trans (pow_le_pow_left₀ r0.le h2 _) (by norm_num)
    have := Real.log_le_log (by positivity) this
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this; linarith
  have L2 : 3 / 5 * Real.log 2 ≤ Real.log r := by
    have : (2 : ℝ) ^ 3 ≤ r ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 _)
    have := Real.log_le_log (by positivity) this
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this; linarith
  -- bounds for log (3/4)
  have T : -(21 / 50) * Real.log 2 ≤ Real.log (3 / 4) := by
    have : (1 : ℝ) ≤ (3 / 4) ^ 50 * 2 ^ 21 := by norm_num
    have := Real.log_nonneg this
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at this
    push_cast at this; linarith
  have eP : ∀ i, P r i = ![4 / r ^ 3, 1, 3 / 4] i := fun _ => rfl
  generalize 4 / r ^ 3 = a at *
  have e1 := xl_le (w := a - 1 / 2) (q := 0.63593) 13 20 (by norm_num) (by linarith) (by linarith)
    (by norm_num)
  have e2 := xl_le (w := 3 / 8) (q := 3 / 8) 7 5 (by norm_num) (by linarith) (by linarith)
    (by norm_num)
  have e3 := xl_le (w := 5 / 8) (q := 5 / 8) 2 3 (by norm_num) (by linarith) (by linarith)
    (by norm_num)
  have e4 := xl_le (w := a - 3 / 8) (q := 0.76093) 3 8 (by norm_num) (by linarith) (by linarith)
    (by norm_num)
  have e5 := xl_le (w := (a + 1 / 4) / 2) (q := 0.692965) 1 2 (by norm_num) (by linarith)
    (by linarith) (by norm_num)
  have e6 := xl_le (w := (a - 1 / 4) / 2) (q := 0.442965) 7 6 (by norm_num) (by linarith)
    (by linarith) (by norm_num)
  have e7 := xl_le (w := (7 / 4 - a) / 2) (q := 0.30705) 17 10 (by norm_num) (by linarith)
    (by linarith) (by norm_num)
  have e8 := xl_le (w := 3 / 4 - a / 2) (q := 0.18205) 12 5 (by norm_num) (by linarith)
    (by linarith) (by norm_num)
  push_cast at e1 e2 e3 e4 e5 e6 e7 e8
  have x1 : xl a = 2 * (a * Real.log 2) - 3 * (a * Real.log r) := by
    unfold xl; rw [hla]; ring
  have x2 : xl (a / 2) = (a * Real.log 2) / 2 - 3 / 2 * (a * Real.log r) := by
    unfold xl; rw [hla2]; ring
  have x3 : xl (1 - a / 2) = - (2 * Real.log r) + a * Real.log r := by
    unfold xl; rw [hls]; ring
  have x4 : xl (1 / 2) = - Real.log 2 / 2 := by unfold xl; rw [hh]; ring
  have x5 : xl (1 / 4) = - Real.log 2 / 2 := by unfold xl; rw [hq]; ring
  have x6 : xl 1 = 0 := by simp [xl]
  have x7 : -(63 / 200) * Real.log 2 ≤ xl (3 / 4) := by unfold xl; linarith
  have m1 : 1.1359 * Real.log 2 ≤ a * Real.log 2 := mul_le_mul_of_nonneg_right a1 l0.le
  have m2 : a * Real.log 2 ≤ 1.13593 * Real.log 2 := mul_le_mul_of_nonneg_right a2 l0.le
  have m3 : a * Real.log r ≤ 66 / 109 * (a * Real.log 2) := by
    have := mul_le_mul_of_nonneg_left L1 (show 0 ≤ a by linarith); linarith
  have m4 : 3 / 5 * (a * Real.log 2) ≤ a * Real.log r := by
    have := mul_le_mul_of_nonneg_left L2 (show 0 ≤ a by linarith); linarith
  ring_nf at e1 e2 e3 e4 e5 e6 e7 e8 x1 x2 x3 x4 x5 x6 x7 m1 m2 m3 m4 L1 L2
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [eP, Q, ent] <;> ring_nf <;> linarith

/-! ### From the spectral radius to a sub-eigenvector and back -/

section spec
variable {n : Type} [Fintype n] [DecidableEq n]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

lemma exists_subeigen (M : Matrix n n ℂ) (N : Matrix n n ℝ) (hN : ∀ i j, 0 ≤ N i j)
    (hM : M = N.map (fun x : ℝ => (x : ℂ))) (s : ℝ) (hs : 0 < s)
    (h : spectralRadius ℂ M < ENNReal.ofReal s) :
    ∃ x : n → ℝ, (∀ i, 0 < x i) ∧ ∀ i, ∑ j, N i j * x j ≤ s * x i := by
  have hg := spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius M
  obtain ⟨k, hk, hk1⟩ := ((hg.eventually_lt_const h).and (Filter.eventually_ge_atTop 1)).exists
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hnorm : ‖M ^ k‖ ≤ s ^ k := by
    have h1 := ENNReal.rpow_lt_rpow hk hk0
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hk0.ne', ENNReal.rpow_one, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow hs.le] at h1
    have h2 : ENNReal.ofReal ‖M ^ k‖ < ENNReal.ofReal (s ^ k) := by
      rwa [ofReal_norm]
    exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 h2).le
  have hpow : ∀ m, M ^ m = (N ^ m).map (fun x : ℝ => (x : ℂ)) := by
    intro m
    have := map_pow (Complex.ofRealHom.mapMatrix (m := n)) N m
    rw [hM]; exact this.symm
  have hNn : ∀ m i j, 0 ≤ (N ^ m) i j := by
    intro m
    induction m with
    | zero => intro i j; simp [Matrix.one_apply]; split_ifs <;> norm_num
    | succ m ih =>
      intro i j; rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg fun l _ => mul_nonneg (ih _ _) (hN _ _)
  have hrow : ∀ i, ∑ j, (N ^ k) i j ≤ s ^ k := by
    intro i
    refine le_trans ?_ hnorm
    have h1 : ∑ j, ‖(M ^ k) i j‖₊ ≤ ‖M ^ k‖₊ := by
      rw [Matrix.linfty_opNNNorm_def]
      exact Finset.le_sup (f := fun i => ∑ j, ‖(M ^ k) i j‖₊) (mem_univ i)
    have h2 : ∑ j, ‖(M ^ k) i j‖ ≤ ‖M ^ k‖ := by
      have h3 := NNReal.coe_le_coe.2 h1
      rw [NNReal.coe_sum] at h3; exact h3
    refine le_trans (le_of_eq ?_) h2
    refine sum_congr rfl fun j _ => ?_
    rw [hpow, Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (hNn _ _ _)]
  let y : ℕ → n → ℝ := fun m i => (∑ j, (N ^ m) i j) / s ^ m
  have hy0 : ∀ m i, 0 ≤ y m i := fun m i => div_nonneg (sum_nonneg fun j _ => hNn _ _ _)
    (by positivity)
  have hy1 : ∀ i, y 0 i = 1 := by intro i; simp [y, Matrix.one_apply]
  have hyk : ∀ i, y k i ≤ 1 := fun i => (div_le_one (by positivity)).2 (hrow i)
  have hys : ∀ m i, ∑ j, N i j * y m j = s * y (m + 1) i := by
    intro m i
    have : ∑ j, (N ^ (m + 1)) i j = ∑ j, N i j * ∑ l, (N ^ m) j l := by
      simp_rw [pow_succ', Matrix.mul_apply, mul_sum]
      rw [sum_comm]
    simp only [y]
    rw [this, pow_succ, sum_div, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    field_simp
  refine ⟨fun i => ∑ m ∈ range k, y m i, fun i => ?_, fun i => ?_⟩
  · refine lt_of_lt_of_le (by rw [hy1 i]; norm_num : 0 < y 0 i) ?_
    exact single_le_sum (f := fun m => y m i) (fun m _ => hy0 m i) (mem_range.2 hk1)
  · have : ∑ j, N i j * ∑ m ∈ range k, y m j = s * ∑ m ∈ range k, y (m + 1) i := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun m _ => by rw [hys, ]
    rw [this]
    refine mul_le_mul_of_nonneg_left ?_ hs.le
    have h1 := sum_range_succ (fun m => y m i) k
    have h2 := sum_range_succ' (fun m => y m i) k
    have := hyk i; have := hy1 i
    linarith

lemma spectralRadius_le_of_supereigen (M : Matrix n n ℂ) (N : Matrix n n ℝ)
    (hN : ∀ i j, 0 ≤ N i j) (hM : M = N.map (fun x : ℝ => (x : ℂ))) (s : ℝ)
    (x : n → ℝ) (hx : ∀ i, 0 < x i) (h : ∀ i, ∑ j, N i j * x j ≤ s * x i) :
    spectralRadius ℂ M ≤ ENNReal.ofReal s := by
  refine iSup₂_le fun μ hμ => ?_
  rw [quasispectrum_eq_spectrum_union_zero] at hμ
  rcases hμ with hμ | hμ
  swap
  · rw [Set.mem_singleton_iff.1 hμ]; simp
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv1 : M.mulVec v = μ • v := by
    have := hv.apply_eq_smul; rwa [Matrix.toLin'_apply] at this
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hv.2
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => ‖v i‖ / x i) ⟨i0, mem_univ _⟩
  have hpos : 0 < ‖v i‖ / x i :=
    lt_of_lt_of_le (div_pos (norm_pos_iff.2 hi0) (hx _)) (hi i0 (mem_univ _))
  have hvi : 0 < ‖v i‖ := by
    have := mul_pos hpos (hx i); rwa [div_mul_cancel₀ _ (hx i).ne'] at this
  have hb : ∀ j, ‖v j‖ ≤ ‖v i‖ / x i * x j := fun j =>
    (div_le_iff₀ (hx j)).1 (hi j (mem_univ _))
  have h1 : ‖μ‖ * ‖v i‖ ≤ s * ‖v i‖ := by
    calc ‖μ‖ * ‖v i‖ = ‖∑ j, M i j * v j‖ := by
          rw [← norm_mul]; congr 1
          have := congrFun hv1 i
          simp only [Pi.smul_apply, smul_eq_mul] at this
          rw [← this]; rfl
      _ ≤ ∑ j, N i j * (‖v i‖ / x i * x j) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
          rw [norm_mul, hM, Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (hN _ _)]
          exact mul_le_mul_of_nonneg_left (hb j) (hN _ _)
      _ = ‖v i‖ / x i * ∑ j, N i j * x j := by
          rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      _ ≤ ‖v i‖ / x i * (s * x i) := mul_le_mul_of_nonneg_left (h i) hpos.le
      _ = s * ‖v i‖ := by have := (hx i).ne'; field_simp
  have h2 : ‖μ‖ ≤ s := le_of_mul_le_mul_right h1 hvi
  rw [← eNorm_eq_nnNorm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h2

end spec

/-- The real non-backtracking matrix. -/
def Graph.nbR (G : Graph) : Matrix G.E G.E ℝ :=
  Matrix.of fun f e => if G.head f = G.tail e ∧ e ≠ G.inv f then 1 else 0

lemma nbR_apply (G : Graph) (i j : G.E) :
    G.nbR i j = if G.head i = G.tail j ∧ j ≠ G.inv i then 1 else 0 := rfl

lemma nbR_nonneg (G : Graph) (i j : G.E) : 0 ≤ G.nbR i j := by
  simp only [Graph.nbR, Matrix.of_apply]; split_ifs <;> norm_num

lemma nb_eq (G : Graph) : G.nbMatrix = G.nbR.map (fun x : ℝ => (x : ℂ)) := by
  ext i j
  simp only [Graph.nbR, Graph.nbMatrix, Matrix.of_apply, Matrix.map_apply]
  split_ifs <;> simp

/-! ### The local inequality -/

/-- Weighted Jensen (log-sum) inequality for two terms. -/
lemma jensen2 {u v x y s z : ℝ} (hu : 0 < u) (hv : 0 < v) (hx : 0 < x) (hy : 0 < y)
    (hs : 0 < s) (hz : 0 < z) (h : x + y ≤ s * z) :
    u * Real.log x + v * Real.log y + xl (u + v) - xl u - xl v
      ≤ (u + v) * (Real.log s + Real.log z) := by
  have huv : 0 < u + v := by linarith
  have key : ∀ {w t : ℝ}, 0 < w → 0 < t →
      w * Real.log t - xl w ≤ w * (Real.log (s * z) - Real.log (u + v))
        + (t * (u + v) / (s * z) - w) := by
    intro w t hw ht
    have h1 := Real.log_le_sub_one_of_pos (show 0 < t * (u + v) / (s * z * w) by positivity)
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul ht.ne' huv.ne',
      Real.log_mul (by positivity) hw.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hw.le
    have h3 : w * (t * (u + v) / (s * z * w) - 1) = t * (u + v) / (s * z) - w := by
      field_simp
    rw [h3] at h2
    unfold xl; linarith
  have k1 := key hu hx
  have k2 := key hv hy
  have h4 : x * (u + v) / (s * z) + y * (u + v) / (s * z) ≤ u + v := by
    rw [← add_div, ← add_mul, div_le_iff₀ (by positivity)]
    nlinarith
  rw [Real.log_mul hs.ne' hz.ne'] at k1 k2
  have e : xl (u + v) = (u + v) * Real.log (u + v) := rfl
  rw [e]; linarith

lemma local3 {p q t x y z x' y' z' s : ℝ} (h1 : 0 < p + q - t) (h2 : 0 < p + t - q)
    (h3 : 0 < q + t - p) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hx' : 0 < x') (hy' : 0 < y')
    (hz' : 0 < z') (hs : 0 < s) (e1 : y + z ≤ s * x') (e2 : x + z ≤ s * y')
    (e3 : x + y ≤ s * z') :
    ent p q t ≤ p * (Real.log x' - Real.log x + Real.log s)
      + q * (Real.log y' - Real.log y + Real.log s)
      + t * (Real.log z' - Real.log z + Real.log s) := by
  have j1 := jensen2 (half_pos h1) (half_pos h2) hy hz hs hx' e1
  have j2 := jensen2 (half_pos h1) (half_pos h3) hx hz hs hy' e2
  have j3 := jensen2 (half_pos h2) (half_pos h3) hx hy hs hz' e3
  rw [show (p + q - t) / 2 + (p + t - q) / 2 = p by ring] at j1
  rw [show (p + q - t) / 2 + (q + t - p) / 2 = q by ring] at j2
  rw [show (p + t - q) / 2 + (q + t - p) / 2 = t by ring] at j3
  unfold ent
  linarith

/-! ### The graph argument -/

section graph
variable (G : Graph)

/-- `e` starts at a vertex of degree two whose two neighbours both have degree three. -/
def Good (e : G.E) : Prop :=
  G.deg (G.tail e) = 2 ∧ ∀ f, G.tail f = G.tail e → G.deg (G.head f) = 3

open Classical in
/-- Class of a directed edge by the length (1, 2, or at least 3) of the path of degree two vertices
that contains it. -/
noncomputable def cls (e : G.E) : Fin 3 :=
  if G.deg (G.tail e) = 3 ∧ G.deg (G.head e) = 3 then 0
  else if Good G e ∨ Good G (G.inv e) then 1 else 2

lemma head_inv (e : G.E) : G.head (G.inv e) = G.tail e := by
  simp [Graph.head, G.inv_inv]

lemma tail_inv (e : G.E) : G.tail (G.inv e) = G.head e := rfl

open Classical in
lemma cls_inv (e : G.E) : cls G (G.inv e) = cls G e := by
  unfold cls
  refine ite_congr (propext ?_) (fun _ => rfl)
    (fun _ => ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl))
  · rw [head_inv, tail_inv, and_comm]
  · rw [G.inv_inv, or_comm]

open Classical in
/-- Charge sent along `e` from a degree two head to a degree three tail. -/
noncomputable def chg (r : ℝ) (e : G.E) : ℝ :=
  if G.deg (G.tail e) = 3 ∧ G.deg (G.head e) = 2 then Q r (cls G e) else 0

lemma sum_inv (F : G.E → ℝ) : ∑ e, F (G.inv e) = ∑ e, F e :=
  Fintype.sum_bijective G.inv (Function.Involutive.bijective G.inv_inv) _ _ (fun _ => rfl)

/-- The sub-eigenvector inequality, seen from a vertex. -/
lemma sub_vertex {x : G.E → ℝ} {s : ℝ}
    (h : ∀ i, ∑ j, G.nbR i j * x j ≤ s * x i) (d : G.E) :
    ∑ e ∈ ({e | G.tail e = G.tail d} : Finset G.E).erase d, x e ≤ s * x (G.inv d) := by
  refine le_trans (le_of_eq ?_) (h (G.inv d))
  simp only [Graph.nbR, Matrix.of_apply, ite_mul, one_mul, zero_mul, head_inv, G.inv_inv]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext e; simp [eq_comm, and_comm]

lemma vertex2 {r s : ℝ} {x : G.E → ℝ} (h1 : 1.52137 ≤ r)
    (h2 : r ≤ 1.52138) (hs : 0 < s) (hx : ∀ i, 0 < x i)
    (h : ∀ i, ∑ j, G.nbR i j * x j ≤ s * x i) (v : G.V) (hv : G.deg v = 2) :
    -(13 / 10 * Real.log 2) ≤ ∑ e with G.tail e = v,
      (P r (cls G e) * (Real.log (x (G.inv e)) - Real.log (x e) + Real.log s - Real.log r)
        + chg G r e - chg G r (G.inv e)) := by
  obtain ⟨a, b, hab, hS⟩ := card_eq_two.1 hv
  have ha : G.tail a = v := by
    have : a ∈ ({e | G.tail e = v} : Finset G.E) := by rw [hS]; simp
    simpa using this
  have hb : G.tail b = v := by
    have : b ∈ ({e | G.tail e = v} : Finset G.E) := by rw [hS]; simp
    simpa using this
  have hmem : ∀ f, G.tail f = v → f = a ∨ f = b := by
    intro f hf
    have : f ∈ ({e | G.tail e = v} : Finset G.E) := by simpa using hf
    rw [hS] at this; simpa using this
  have ea := sub_vertex G h a
  have eb := sub_vertex G h b
  rw [ha, hS, show ({a, b} : Finset G.E).erase a = {b} by
    ext e; simp only [mem_erase, mem_insert, mem_singleton]; grind, sum_singleton] at ea
  rw [hb, hS, show ({a, b} : Finset G.E).erase b = {a} by
    ext e; simp only [mem_erase, mem_insert, mem_singleton]; grind, sum_singleton] at eb
  have la : Real.log (x b) ≤ Real.log s + Real.log (x (G.inv a)) := by
    rw [← Real.log_mul hs.ne' (hx _).ne']; exact Real.log_le_log (hx _) ea
  have lb : Real.log (x a) ≤ Real.log s + Real.log (x (G.inv b)) := by
    rw [← Real.log_mul hs.ne' (hx _).ne']; exact Real.log_le_log (hx _) eb
  have ca : chg G r a = 0 := by unfold chg; rw [ha, hv]; simp
  have cb : chg G r b = 0 := by unfold chg; rw [hb, hv]; simp
  have r0 : 0 < r := by linarith
  have l0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have L1 : Real.log r ≤ 13 / 20 * Real.log 2 := by
    have : r ^ 20 ≤ 2 ^ 13 := le_trans (pow_le_pow_left₀ r0.le h2 _) (by norm_num)
    have := Real.log_le_log (by positivity) this
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this; linarith
  rw [hS, sum_pair hab, ca, cb]
  by_cases hg : G.deg (G.head a) = 3 ∧ G.deg (G.head b) = 3
  · have ga : Good G a := ⟨by rw [ha, hv], fun f hf => by
      rcases hmem f (hf.trans ha) with rfl | rfl
      exacts [hg.1, hg.2]⟩
    have gb : Good G b := ⟨by rw [hb, hv], fun f hf => by
      rcases hmem f (hf.trans hb) with rfl | rfl
      exacts [hg.1, hg.2]⟩
    have ka : cls G a = 1 := by unfold cls; rw [ha, hv]; simp [ga]
    have kb : cls G b = 1 := by unfold cls; rw [hb, hv]; simp [gb]
    have c1 : chg G r (G.inv a) = 13 / 20 * Real.log 2 - Real.log r := by
      unfold chg; rw [cls_inv, ka, tail_inv, head_inv, ha, hv, hg.1]; simp [Q]
    have c2 : chg G r (G.inv b) = 13 / 20 * Real.log 2 - Real.log r := by
      unfold chg; rw [cls_inv, kb, tail_inv, head_inv, hb, hv, hg.2]; simp [Q]
    rw [c1, c2, ka, kb]
    simp only [P, Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith
  · have key : ∀ d, G.tail d = v → cls G d = 2 := by
      intro d hdv
      have n1 : ¬ Good G d := fun hh => hg ⟨hh.2 a (ha.trans hdv.symm), hh.2 b (hb.trans hdv.symm)⟩
      have n2 : ¬ Good G (G.inv d) := fun hh => by
        have := hh.2 (G.inv d) rfl
        rw [head_inv, hdv, hv] at this; omega
      unfold cls; rw [hdv, hv]; simp [n1, n2]
    have ka := key a ha
    have kb := key b hb
    have q0 : 0 ≤ 13 / 10 * Real.log 2 - 3 / 2 * Real.log r := by linarith
    have c1 : chg G r (G.inv a) = if G.deg (G.head a) = 3 then
        13 / 10 * Real.log 2 - 3 / 2 * Real.log r else 0 := by
      unfold chg; rw [cls_inv, ka, tail_inv, head_inv, ha, hv]; simp [Q]
    have c2 : chg G r (G.inv b) = if G.deg (G.head b) = 3 then
        13 / 10 * Real.log 2 - 3 / 2 * Real.log r else 0 := by
      unfold chg; rw [cls_inv, kb, tail_inv, head_inv, hb, hv]; simp [Q]
    have c3 : chg G r (G.inv a) + chg G r (G.inv b)
        ≤ 13 / 10 * Real.log 2 - 3 / 2 * Real.log r := by
      rw [c1, c2]
      split_ifs with i1 i2 i2
      · exact absurd ⟨i1, i2⟩ hg
      all_goals linarith
    rw [ka, kb]
    have p2 : P r 2 = 3 / 4 := rfl
    rw [p2]
    linarith

lemma vertex3 {r s : ℝ} {x : G.E → ℝ} (h1 : 1.52137 ≤ r)
    (h2 : r ≤ 1.52138) (h3 : r ^ 3 = r + 2) (hs : 0 < s) (hx : ∀ i, 0 < x i)
    (h : ∀ i, ∑ j, G.nbR i j * x j ≤ s * x i) (hd : ∀ v, G.deg v = 2 ∨ G.deg v = 3)
    (v : G.V) (hv : G.deg v = 3) :
    13 / 10 * Real.log 2 ≤ ∑ e with G.tail e = v,
      (P r (cls G e) * (Real.log (x (G.inv e)) - Real.log (x e) + Real.log s - Real.log r)
        + chg G r e - chg G r (G.inv e)) := by
  obtain ⟨a, b, c, hab, hac, hbc, hS⟩ := card_eq_three.1 hv
  have hT : ∀ d ∈ ({a, b, c} : Finset G.E), G.tail d = v := by
    intro d hd'; rw [← hS] at hd'; simpa using hd'
  have ha := hT a (by simp)
  have hb := hT b (by simp)
  have hc := hT c (by simp)
  have ea := sub_vertex G h a
  have eb := sub_vertex G h b
  have ec := sub_vertex G h c
  rw [ha, hS, show ({a, b, c} : Finset G.E).erase a = {b, c} by
    ext e; simp only [mem_erase, mem_insert, mem_singleton]; grind, sum_pair hbc] at ea
  rw [hb, hS, show ({a, b, c} : Finset G.E).erase b = {a, c} by
    ext e; simp only [mem_erase, mem_insert, mem_singleton]; grind, sum_pair hac] at eb
  rw [hc, hS, show ({a, b, c} : Finset G.E).erase c = {a, b} by
    ext e; simp only [mem_erase, mem_insert, mem_singleton]; grind, sum_pair hab] at ec
  have key : ∀ d, G.tail d = v → chg G r d = Q r (cls G d) ∧ chg G r (G.inv d) = 0 := by
    intro d hdv
    constructor
    · unfold chg
      rcases hd (G.head d) with hh | hh
      · rw [hdv, hv, hh]; simp
      · have : cls G d = 0 := by unfold cls; rw [hdv, hv, hh]; simp
        rw [this, hdv, hv, hh]; simp [Q]
    · unfold chg; rw [head_inv, hdv, hv]; simp
  have L := local3 (P_tri h1 h2 h3 (cls G a) (cls G b) (cls G c))
    (P_tri h1 h2 h3 (cls G a) (cls G c) (cls G b)) (P_tri h1 h2 h3 (cls G b) (cls G c) (cls G a))
    (hx a) (hx b) (hx c) (hx (G.inv a)) (hx (G.inv b)) (hx (G.inv c)) hs ea eb ec
  have M := ent_bound h1 h2 h3 (cls G a) (cls G b) (cls G c)
  rw [hS, sum_insert (by simp [hab, hac]), sum_pair hbc, (key a ha).1, (key a ha).2, (key b hb).1,
    (key b hb).2, (key c hc).1, (key c hc).2]
  linarith

/-- The lower bound for all graphs with as many vertices of degree 2 as of degree 3. -/
theorem lower_bound {r : ℝ} (h1 : 1.52137 ≤ r) (h2 : r ≤ 1.52138) (h3 : r ^ 3 = r + 2)
    (hd : ∀ v, G.deg v = 2 ∨ G.deg v = 3) (hne : Nonempty G.V)
    (hc : #{v : G.V | G.deg v = 2} = #{v : G.V | G.deg v = 3}) :
    ENNReal.ofReal r ≤ G.rho := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨t, ht1, ht2⟩ := exists_between hcon
  have htop : t ≠ ⊤ := ne_top_of_lt ht2
  obtain ⟨s, hs0, rfl⟩ : ∃ s : ℝ, 0 < s ∧ ENNReal.ofReal s = t :=
    ⟨t.toReal, ENNReal.toReal_pos (ne_bot_of_gt ht1) htop, ENNReal.ofReal_toReal htop⟩
  have hsr : s < r := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 ht2
  obtain ⟨x, hx, h⟩ := exists_subeigen G.nbMatrix G.nbR (nbR_nonneg G) (nb_eq G) s hs0 ht1
  let F : G.E → ℝ := fun e =>
    P r (cls G e) * (Real.log (x (G.inv e)) - Real.log (x e) + Real.log s - Real.log r)
        + chg G r e - chg G r (G.inv e)
  have hv : ∀ v : G.V, (if G.deg v = 3 then 13 / 10 * Real.log 2 else 0)
      - (if G.deg v = 2 then 13 / 10 * Real.log 2 else 0) ≤ ∑ e with G.tail e = v, F e := by
    intro v
    rcases hd v with hh | hh
    · have := vertex2 G h1 h2 hs0 hx h v hh
      rw [hh, ite_eq_right (by norm_num), ite_eq_left rfl, zero_sub]; exact this
    · have := vertex3 G h1 h2 h3 hs0 hx h hd v hh
      rw [hh, ite_eq_left rfl, ite_eq_right (by norm_num), sub_zero]; exact this
  have hsum := sum_le_sum fun v (_ : v ∈ (univ : Finset G.V)) => hv v
  rw [sum_sub_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, hc, sub_self,
    sum_fiberwise] at hsum
  have hF : ∑ e, F e = (Real.log s - Real.log r) * ∑ e, P r (cls G e) := by
    have i1 := sum_inv G (fun e => P r (cls G e) * Real.log (x e))
    have i2 := sum_inv G (chg G r)
    simp only [cls_inv] at i1
    have : ∑ e, F e = (∑ e, P r (cls G e) * Real.log (x (G.inv e))
        - ∑ e, P r (cls G e) * Real.log (x e))
        + (Real.log s - Real.log r) * ∑ e, P r (cls G e)
        + (∑ e, chg G r e - ∑ e, chg G r (G.inv e)) := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun e _ => by simp only [F]; ring
    rw [this, i1, i2]; ring
  obtain ⟨v⟩ := hne
  have hE : (univ : Finset G.E).Nonempty := by
    have : 0 < G.deg v := by rcases hd v with hh | hh <;> omega
    obtain ⟨e, -⟩ := card_pos.1 this
    exact ⟨e, mem_univ _⟩
  have hP : 0 < ∑ e, P r (cls G e) := sum_pos (fun e _ => P_pos h1 _) hE
  have hl : Real.log s - Real.log r < 0 := sub_neg.2 (Real.log_lt_log hs0 hsr)
  rw [hF] at hsum
  exact absurd hsum (not_le.2 (mul_neg_of_neg_of_pos hl hP))

end graph

lemma H23_connected : H23.Connected := by
  refine ⟨⟨(0 : Fin 2)⟩, ?_⟩
  have h01 : ∃ e : H23.E, H23.tail e = (0 : Fin 2) ∧ H23.head e = (1 : Fin 2) :=
    ⟨(0 : Fin 5), rfl, rfl⟩
  have h10 : ∃ e : H23.E, H23.tail e = (1 : Fin 2) ∧ H23.head e = (0 : Fin 2) :=
    ⟨(2 : Fin 5), rfl, rfl⟩
  intro u v
  change Fin 2 at u v
  fin_cases u <;> fin_cases v
  · exact .refl
  · exact .single h01
  · exact .single h10
  · exact .refl

lemma H23_deg0 : H23.deg (0 : Fin 2) = 2 := by decide
lemma H23_deg1 : H23.deg (1 : Fin 2) = 3 := by decide

lemma H23_count (k : ℕ) : #{v : H23.V | H23.deg v = k} = if k = 2 ∨ k = 3 then 1 else 0 := by
  have : #{v : H23.V | H23.deg v = k} = ∑ v : Fin 2, if H23.deg v = k then 1 else 0 :=
    card_filter _ _
  rw [this, Fin.sum_univ_two, H23_deg0, H23_deg1]
  split_ifs <;> omega

/-- The entries of the non-backtracking matrix of `H₂₃`. -/
def T23 : Fin 5 → Fin 5 → ℕ :=
  ![![0, 0, 0, 1, 1], ![0, 0, 1, 0, 1], ![0, 1, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 0, 1, 1, 0]]

lemma nbR_H23 (i j : Fin 5) : H23.nbR i j = (T23 i j : ℝ) := by
  have h : ∀ i j : Fin 5,
      (((![0, 0, 1, 1, 1] : Fin 5 → Fin 2) ((![2, 3, 0, 1, 4] : Fin 5 → Fin 5) i)
        = (![0, 0, 1, 1, 1] : Fin 5 → Fin 2) j ∧ j ≠ (![2, 3, 0, 1, 4] : Fin 5 → Fin 5) i)
        ↔ T23 i j = 1) ∧ (T23 i j = 0 ∨ T23 i j = 1) := by decide
  obtain ⟨h1, h2⟩ := h i j
  rw [show H23.nbR i j = _ from nbR_apply H23 i j]
  split_ifs with c
  · rw [h1.1 c]; simp
  · rcases h2 with h2 | h2
    · rw [h2]; simp
    · exact absurd (h1.2 h2) c

lemma H23_upper {r : ℝ} (h1 : 1.52137 ≤ r) (h3 : r ^ 3 = r + 2) :
    H23.rho ≤ ENNReal.ofReal r := by
  have r0 : 0 < r := by linarith
  refine spectralRadius_le_of_supereigen (n := Fin 5) _ H23.nbR (nbR_nonneg H23) (nb_eq H23) r
    ![r ^ 2, r ^ 2, r, r, 2] ?_ ?_
  · intro i; fin_cases i <;> simp <;> positivity
  · intro i
    rw [Fin.sum_univ_five]
    simp only [nbR_H23]
    fin_cases i <;> simp [T23] <;> nlinarith

/-- `ρ(H₂₃)` is the real root `1.5213...` of `x^3 = x + 2`. -/
theorem rho_H23 : ∃ r : ℝ, 1.52137 ≤ r ∧ r ≤ 1.52138 ∧ r ^ 3 = r + 2 ∧
    H23.rho = ENNReal.ofReal r := by
  obtain ⟨r, h1, h2, h3⟩ := exists_root
  refine ⟨r, h1, h2, h3, le_antisymm (H23_upper h1 h3) (lower_bound H23 h1 h2 h3 ?_ ⟨(0 : Fin 2)⟩ ?_)⟩
  · intro v
    change Fin 2 at v
    fin_cases v
    · exact Or.inl H23_deg0
    · exact Or.inr H23_deg1
  · rw [H23_count, H23_count]; simp

theorem solution : Statement := by
  refine ⟨⟨H23, ⟨H23_connected, fun _ => rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨G, ⟨hG, hD⟩, rfl⟩
  obtain ⟨r, h1, h2, h3⟩ := exists_root
  refine (H23_upper h1 h3).trans (lower_bound G h1 h2 h3 ?_ hG.1 ?_)
  · intro v
    by_contra hv
    have := hD (G.deg v)
    rw [H23_count, ite_eq_right hv, zero_mul] at this
    have h0 : #{w : G.V | G.deg w = G.deg v} = 0 := by
      rcases Nat.mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h (by decide)
    have : v ∈ ({w : G.V | G.deg w = G.deg v} : Finset G.V) := by simp
    rw [card_eq_zero.1 h0] at this
    simp at this
  · have a2 := hD 2
    have a3 := hD 3
    rw [H23_count] at a2 a3
    simp only [true_or, or_true, ite_true] at a2 a3
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < Fintype.card H23.V) (a2.trans a3.symm)

end Swarm
