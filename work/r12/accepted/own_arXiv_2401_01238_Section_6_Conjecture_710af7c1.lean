import Mathlib

namespace Swarm

open Finset

/-- A finite undirected graph in the sense of Section 2 of arXiv:2401.01238: a tuple
`(V, E, h, t, ι)` with vertex set `V`, *directed* edge set `E`, head and tail maps `h, t : E → V`,
and an involution `ι` sending each directed edge to its inverse. Multiple edges are allowed, and
so are loops of both kinds: half-loops (`ι e = e`) and whole-loops (`h e = t e`, `ι e ≠ e`). -/
structure Graph where
  /-- vertices -/
  V : Type
  /-- directed edges -/
  E : Type
  [fintypeV : Fintype V]
  [fintypeE : Fintype E]
  [decEqV : DecidableEq V]
  [decEqE : DecidableEq E]
  /-- head of a directed edge -/
  h : E → V
  /-- tail of a directed edge -/
  t : E → V
  /-- inverse of a directed edge -/
  ι : E → E
  ι_ι : ∀ e, ι (ι e) = e
  h_ι : ∀ e, h (ι e) = t e

attribute [instance] Graph.fintypeV Graph.fintypeE Graph.decEqV Graph.decEqE

namespace Graph

/-- The degree of `v`: the number of directed edges whose tail is `v`. -/
def deg (G : Graph) (v : G.V) : ℕ := (univ.filter fun e : G.E => G.t e = v).card

/-- `G` is connected: it has a vertex, and any vertex can be reached from any other by a walk. -/
def Connected (G : Graph) : Prop :=
  Nonempty G.V ∧
    ∀ u v : G.V, Relation.ReflTransGen (fun a b => ∃ e : G.E, G.t e = a ∧ G.h e = b) u v

/-- The number of vertices of degree `d`. -/
def numDeg (G : Graph) (d : ℕ) : ℕ := (univ.filter fun v : G.V => G.deg v = d).card

/-- `G` and `H` have the same proportion of vertices of each degree:
`numDeg G d / |V(G)| = numDeg H d / |V(H)|` for every `d` (written without division). -/
def SameDegreeProportions (G H : Graph) : Prop :=
  ∀ d : ℕ, G.numDeg d * Fintype.card H.V = H.numDeg d * Fintype.card G.V

/-- The family `D(H)` of Section 4 of the paper: the connected graphs having the same proportion
of each degree as `H`. -/
def D (H : Graph) : Set Graph := {G | G.Connected ∧ G.SameDegreeProportions H}

/-- The non-backtracking adjacency matrix: the 0-1 matrix `B` indexed by directed edges with
`B f e = 1` iff `h f = t e` and `e ≠ f⁻¹` (complex entries, as eigenvalues are complex). -/
def B (G : Graph) : Matrix G.E G.E ℂ :=
  Matrix.of fun f e => if G.h f = G.t e ∧ e ≠ G.ι f then 1 else 0

/-- `ρ(G)`: the spectral radius (maximum absolute value of a complex eigenvalue) of the
non-backtracking adjacency matrix of `G`. By Corollary 2.5 of the paper this is the growth rate of
the balls of the universal cover of `G`. -/
noncomputable def rho (G : Graph) : ENNReal := spectralRadius ℂ G.B

end Graph

/-- The graph `H₂₃` of Figure 3(b) of the paper: a vertex `0` of degree 2 joined by two parallel
edges to a vertex `1` of degree 3 that carries a half-loop. The directed edges are the half-loop
`0`, the edges `1, 3` from vertex `0` to vertex `1`, and their inverses `2, 4`. -/
def H23 : Graph where
  V := Fin 2
  E := Fin 5
  t := ![1, 0, 1, 0, 1]
  h := ![1, 1, 0, 1, 0]
  ι := ![0, 2, 1, 4, 3]
  ι_ι := by decide
  h_ι := by decide

/-- Conjecture 2 in Section 6 of S. Hoory, "On the Girth of Graph Lifts" (arXiv:2401.01238):
"The minimal possible `ρ` for a graph in `D(H₂₃)` is `ρ(H₂₃)`." Here `D(H₂₃)` is the family of
finite connected graphs (multiple edges, half-loops and whole-loops allowed) with half of the
vertices of degree 2 and the other half of degree 3. -/
def Statement : Prop := IsLeast (Graph.rho '' Graph.D H23) (Graph.rho H23)

/-! ### Real inequalities -/

/-- The root of `x ^ 3 = x + 2`. -/
lemma exists_root : ∃ p : ℝ, 1.5213 ≤ p ∧ p ≤ 1.5214 ∧ p ^ 3 = p + 2 := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 3 - x) (Set.Icc 1.5213 1.5214) := by fun_prop
  have := intermediate_value_Icc (by norm_num : (1.5213 : ℝ) ≤ 1.5214) hc
  obtain ⟨p, hp, h⟩ := this (show (2 : ℝ) ∈ _ by constructor <;> norm_num)
  exact ⟨p, hp.1, hp.2, by simp only at h; linarith⟩

/-- Weighted Jensen inequality for the logarithm, two terms. -/
lemma log_add_ge {y z p q : ℝ} (hy : 0 < y) (hz : 0 < z) (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q = 1) :
    p * (Real.log y - Real.log p) + q * (Real.log z - Real.log q) ≤ Real.log (y + z) := by
  have hs : 0 < y + z := by positivity
  have h1 := Real.log_le_sub_one_of_pos (show 0 < y / p / (y + z) by positivity)
  have h2 := Real.log_le_sub_one_of_pos (show 0 < z / q / (y + z) by positivity)
  rw [Real.log_div (by positivity) hs.ne', Real.log_div hy.ne' hp.ne'] at h1
  rw [Real.log_div (by positivity) hs.ne', Real.log_div hz.ne' hq.ne'] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 hp.le
  have h4 := mul_le_mul_of_nonneg_left h2 hq.le
  have h5 : p * (y / p / (y + z) - 1) + q * (z / q / (y + z) - 1) = 0 := by
    have : p * (y / p / (y + z) - 1) + q * (z / q / (y + z) - 1)
        = (y + z) / (y + z) - (p + q) := by field_simp; ring
    rw [this, hpq, div_self hs.ne', sub_self]
  have h6 : p = 1 - q := by linarith
  subst h6
  nlinarith

lemma log_half {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    (Real.log y + Real.log z) / 2 + Real.log 2 ≤ Real.log (y + z) := by
  have := log_add_ge hy hz (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Real.log (1 / 2) = - Real.log 2 := by rw [one_div, Real.log_inv]
  rw [h2] at this
  linarith

/-- Weight of a directed edge: `a` if both ends have degree 3 (`c = 1`), `1` otherwise. -/
def wt (a c : ℝ) : ℝ := 1 + (a - 1) * c

section numeric

variable {p a : ℝ} (hp1 : 1.5213 ≤ p) (hp2 : p ≤ 1.5214) (hp : p ^ 3 = p + 2)
  (ha : a = 4 / p ^ 3)

include hp1 hp2 in
lemma log_p_bounds : 0.4195 ≤ Real.log p ∧ Real.log p ≤ 0.4198 := by
  have h0 : 0 < p := by linarith
  have h5l : (8.148 : ℝ) ≤ p ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hp1 5)
  have h5u : p ^ 5 ≤ (8.153 : ℝ) := le_trans (pow_le_pow_left₀ h0.le hp2 5) (by norm_num)
  have e : Real.log (p ^ 5 / 8) = 5 * Real.log p - 3 * Real.log 2 := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow,
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast; ring
  have u := Real.log_le_sub_one_of_pos (show 0 < p ^ 5 / 8 by positivity)
  have l := Real.one_sub_inv_le_log_of_pos (show 0 < p ^ 5 / 8 by positivity)
  have l' : (p ^ 5 / 8)⁻¹ ≤ 0.9819 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    refine le_trans ?_ (div_le_div_of_nonneg_right h5l (by norm_num))
    norm_num
  rw [e] at u l
  have := Real.log_two_gt_d9
  have := Real.log_two_lt_d9
  constructor <;> linarith

include hp1 hp2 hp ha in
lemma a_bounds : 1.1358 ≤ a ∧ a ≤ 1.1360 := by
  have h0 : 0 < p := by linarith
  rw [ha, hp]
  constructor
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]; linarith

variable {L x y z X Y Z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
  (hX : Real.log (y + z) ≤ L + X) (hY : Real.log (x + z) ≤ L + Y)
  (hZ : Real.log (x + y) ≤ L + Z)

include hp1 hp2 hx hy hz hX hY hZ in
lemma case0 : 5 * Real.log p - 0.03 ≤
    (L + X - Real.log x) + (L + Y - Real.log y) + (L + Z - Real.log z) := by
  have := log_half hy hz
  have := log_half hx hz
  have := log_half hx hy
  have := (log_p_bounds hp1 hp2).2
  have := Real.log_two_gt_d9
  linarith

include hp1 hp2 hp ha hx hy hz hX hY hZ in
lemma case3 : (2 + 3 * a) * Real.log p + 0.06 ≤
    a * (L + X - Real.log x) + a * (L + Y - Real.log y) + a * (L + Z - Real.log z) := by
  have h1 := log_half hy hz
  have h2 := log_half hx hz
  have h3 := log_half hx hy
  have ⟨s1, s2⟩ := log_p_bounds hp1 hp2
  have ⟨a1, a2⟩ := a_bounds hp1 hp2 hp ha
  have l2 := Real.log_two_gt_d9
  have key : 3 * Real.log 2 ≤
      (L + X - Real.log x) + (L + Y - Real.log y) + (L + Z - Real.log z) := by linarith
  have := mul_le_mul_of_nonneg_left key (show 0 ≤ a by linarith)
  nlinarith

include hp1 hp2 hp ha hx hy hz hX hY hZ in
/-- The extremal local type: equality is attained. -/
lemma case1 : (4 + a) * Real.log p ≤
    a * (L + X - Real.log x) + (L + Y - Real.log y) + (L + Z - Real.log z) := by
  have h0 : 0 < p := by linarith
  have ⟨a1, a2⟩ := a_bounds hp1 hp2 hp ha
  have hpq : a / 2 + 1 / p ^ 2 = 1 := by
    rw [ha]; field_simp; linarith
  have la : Real.log (a / 2) = Real.log 2 - 3 * Real.log p := by
    rw [ha, show 4 / p ^ 3 / 2 = 2 / p ^ 3 by ring, Real.log_div (by norm_num) (by positivity),
      Real.log_pow]
    push_cast; ring
  have lq : Real.log (1 / p ^ 2) = - (2 * Real.log p) := by
    rw [one_div, Real.log_inv, Real.log_pow]; push_cast; ring
  have h1 := mul_le_mul_of_nonneg_left ((log_half hy hz).trans hX) (show 0 ≤ a by linarith)
  have h2 := (log_add_ge hx hz (show 0 < a / 2 by linarith)
    (show 0 < 1 / p ^ 2 by positivity) hpq).trans hY
  have h3 := (log_add_ge hx hy (show 0 < a / 2 by linarith)
    (show 0 < 1 / p ^ 2 by positivity) hpq).trans hZ
  rw [la, lq] at h2 h3
  have hq : 1 / p ^ 2 = 1 - a / 2 := by linarith
  rw [hq] at h2 h3
  linarith

include hp1 hp2 hp ha hx hy hz hX hY hZ in
lemma case2 : (3 + 2 * a) * Real.log p + 0.03 ≤
    a * (L + X - Real.log x) + a * (L + Y - Real.log y) + (L + Z - Real.log z) := by
  have h0 : 0 < p := by linarith
  have ⟨s1, s2⟩ := log_p_bounds hp1 hp2
  have ⟨a1, a2⟩ := a_bounds hp1 hp2 hp ha
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have a0 : 0 < a := by linarith
  -- probabilities
  have hq0 : 0 < 1 - p ^ 3 / 8 := by rw [hp]; linarith
  have hap : a * (p ^ 3 / 8) = 1 / 2 := by rw [ha]; field_simp; norm_num
  have lp : Real.log (p ^ 3 / 8) = 3 * Real.log p - 3 * Real.log 2 := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow,
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast; ring
  have lq : Real.log (1 - p ^ 3 / 8) ≤ -0.579 := by
    have hu : 1 - p ^ 3 / 8 ≤ 0.55984 := by rw [hp]; linarith
    have h6 : (1 - p ^ 3 / 8) ^ 6 ≤ 0.0309 :=
      le_trans (pow_le_pow_left₀ hq0.le hu 6) (by norm_num)
    have := Real.log_le_sub_one_of_pos (show 0 < (1 - p ^ 3 / 8) ^ 6 * 32 by positivity)
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow,
      show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow] at this
    push_cast at this
    linarith
  have hX' : Real.log (z + y) ≤ L + X := by rwa [add_comm]
  have hY' : Real.log (z + x) ≤ L + Y := by rwa [add_comm]
  have h1 := (log_add_ge hz hy (show 0 < p ^ 3 / 8 by positivity) hq0 (by ring)).trans hX'
  have h2 := (log_add_ge hz hx (show 0 < p ^ 3 / 8 by positivity) hq0 (by ring)).trans hY'
  have h3 := (log_half hx hy).trans hZ
  have h1' := mul_le_mul_of_nonneg_left h1 a0.le
  have h2' := mul_le_mul_of_nonneg_left h2 a0.le
  rw [lp] at h1' h2'
  set q := Real.log (1 - p ^ 3 / 8)
  set P := p ^ 3 / 8
  have e1 : ∀ u v : ℝ, a * (P * u + (1 - P) * v) = u / 2 + (a - 1 / 2) * v := by
    intro u v
    linear_combination (u - v) * hap
  rw [e1] at h1' h2'
  have hqa : (a - 1 / 2) * q ≤ (a - 1 / 2) * (-0.579) :=
    mul_le_mul_of_nonneg_left lq (by linarith)
  nlinarith

include hp1 hp2 hp ha hx hy hz hX hY hZ in
/-- The local inequality at a vertex of degree 3; `c₁, c₂, c₃ ∈ {0, 1}` tell which neighbours have
degree 3. -/
lemma vertex3 {c₁ c₂ c₃ : ℝ} (h₁ : c₁ = 0 ∨ c₁ = 1) (h₂ : c₂ = 0 ∨ c₂ = 1)
    (h₃ : c₃ = 0 ∨ c₃ = 1) :
    2 * Real.log p + 0.06 ≤
      (wt a c₁ * (L - Real.log p + X - Real.log x) - 0.03 * (c₁ - 1)) +
      (wt a c₂ * (L - Real.log p + Y - Real.log y) - 0.03 * (c₂ - 1)) +
      (wt a c₃ * (L - Real.log p + Z - Real.log z) - 0.03 * (c₃ - 1)) := by
  have hX' : Real.log (z + y) ≤ L + X := by rwa [add_comm]
  have hY' : Real.log (z + x) ≤ L + Y := by rwa [add_comm]
  have hZ' : Real.log (y + x) ≤ L + Z := by rwa [add_comm]
  unfold wt
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl
  · have := case0 hp1 hp2 hx hy hz hX hY hZ; linarith
  · have := case1 hp1 hp2 hp ha hz hx hy hZ hX' hY'; linarith
  · have := case1 hp1 hp2 hp ha hy hx hz hY hX hZ'; linarith
  · have := case2 hp1 hp2 hp ha hy hz hx hY' hZ' hX; linarith
  · have := case1 hp1 hp2 hp ha hx hy hz hX hY hZ; linarith
  · have := case2 hp1 hp2 hp ha hx hz hy hX' hZ hY; linarith
  · have := case2 hp1 hp2 hp ha hx hy hz hX hY hZ; linarith
  · have := case3 hp1 hp2 hp ha hx hy hz hX hY hZ; linarith

end numeric

/-! ### Linear algebra -/

section linalg

variable {n : Type} [Fintype n] [DecidableEq n]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- If the spectral radius of a nonnegative matrix `A` is less than `r`, there is a positive
vector `x` with `A x ≤ r x`. -/
lemma exists_subinvariant (A : Matrix n n ℝ) (hA : ∀ i j, 0 ≤ A i j) {r : ℝ} (hr : 0 < r)
    (h : spectralRadius ℂ (A.map ((↑) : ℝ → ℂ)) < ENNReal.ofReal r) :
    ∃ x : n → ℝ, (∀ i, 0 < x i) ∧ ∀ i, ∑ j, A i j * x j ≤ r * x i := by
  have hk : ∃ k : ℕ, 1 ≤ k ∧ ‖(A.map ((↑) : ℝ → ℂ)) ^ k‖ ≤ r ^ k := by
    have ht := spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius
      (A.map ((↑) : ℝ → ℂ))
    obtain ⟨k, hk, hk1⟩ := ((ht.eventually_lt_const h).and
      (Filter.eventually_ge_atTop 1)).exists
    refine ⟨k, hk1, ?_⟩
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have h1 := ENNReal.rpow_lt_rpow hk hk0
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hk0.ne', ENNReal.rpow_one,
      ENNReal.rpow_natCast, ← ENNReal.ofReal_pow hr.le] at h1
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1.le
    rwa [ENNReal.toReal_ofReal (by positivity)] at h2
  obtain ⟨k, hk1, hk⟩ := hk
  have hpow : ∀ (m : ℕ) i j, 0 ≤ (A ^ m) i j := by
    intro m
    induction m with
    | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ m ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hA l j)
  have hrow : ∀ i, ∑ j, (A ^ k) i j ≤ r ^ k := by
    intro i
    have hm : (A.map ((↑) : ℝ → ℂ)) ^ k = (A ^ k).map ((↑) : ℝ → ℂ) :=
      ((Complex.ofRealHom.mapMatrix).map_pow A k).symm
    rw [hm, Matrix.linfty_opNorm_def] at hk
    refine le_trans ?_ hk
    have := Finset.le_sup (f := fun i => ∑ j, ‖((A ^ k).map ((↑) : ℝ → ℂ)) i j‖₊)
      (Finset.mem_univ i)
    refine le_trans (le_of_eq ?_) (NNReal.coe_le_coe.2 this)
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [abs_of_nonneg (hpow k i j)]
  let y : ℕ → n → ℝ := fun m i => (r⁻¹) ^ m * ∑ j, (A ^ m) i j
  have hy0 : ∀ i, y 0 i = 1 := by intro i; simp [y, Matrix.one_apply]
  have hyn : ∀ m i, 0 ≤ y m i := fun m i =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hpow m i j)
  have hys : ∀ m i, ∑ j, A i j * y m j = r * y (m + 1) i := by
    intro m i
    simp only [y]
    rw [pow_succ' A m]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [pow_succ]; field_simp
  have hyk : ∀ i, y k i ≤ 1 := by
    intro i
    have := mul_le_mul_of_nonneg_left (hrow i) (show 0 ≤ (r⁻¹) ^ k by positivity)
    rwa [← mul_pow, inv_mul_cancel₀ hr.ne', one_pow] at this
  refine ⟨fun i => ∑ m ∈ range k, y m i, fun i => ?_, fun i => ?_⟩
  · have := Finset.single_le_sum (f := fun m => y m i) (fun m _ => hyn m i)
      (Finset.mem_range.2 hk1)
    simp only [hy0] at this
    linarith
  · have e : ∑ j, A i j * ∑ m ∈ range k, y m j = r * ∑ m ∈ range k, y (m + 1) i := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hys]
    rw [e]
    have h1 := Finset.sum_range_succ (fun m => y m i) k
    have h2 := Finset.sum_range_succ' (fun m => y m i) k
    refine mul_le_mul_of_nonneg_left ?_ hr.le
    have := hyk i
    have := hy0 i
    linarith

/-- If `A x ≤ r x` for a positive vector `x`, the spectral radius of the nonnegative matrix `A`
is at most `r`. -/
lemma spectralRadius_le_of_subinvariant (A : Matrix n n ℝ) (hA : ∀ i j, 0 ≤ A i j) {r : ℝ}
    (x : n → ℝ) (hx : ∀ i, 0 < x i) (h : ∀ i, ∑ j, A i j * x j ≤ r * x i) :
    spectralRadius ℂ (A.map ((↑) : ℝ → ℂ)) ≤ ENNReal.ofReal r := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun μ hμ => ?_
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv1 := hv.apply_eq_smul
  rw [Matrix.toLin'_apply] at hv1
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hv.2
  have : Nonempty n := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖v i‖ / x i
  have hpos : 0 < ‖v i‖ / x i :=
    lt_of_lt_of_le (div_pos (norm_pos_iff.2 hi₀) (hx i₀)) (hi i₀)
  have hvj : ∀ j, ‖v j‖ ≤ ‖v i‖ / x i * x j := fun j => (div_le_iff₀ (hx j)).1 (hi j)
  have h1 : ‖μ‖ * ‖v i‖ ≤ ‖v i‖ / x i * (r * x i) := by
    have := congrFun hv1 i
    rw [← norm_mul, ← smul_eq_mul, ← Pi.smul_apply, ← this, Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum (g := fun j => A i j * (‖v i‖ / x i * x j)) fun j _ => ?_)
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h i) hpos.le))
    · rw [norm_mul, Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (hA i j)]
      exact mul_le_mul_of_nonneg_left (hvj j) (hA i j)
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have hvi : 0 < ‖v i‖ := by
    by_contra hc
    have : ‖v i‖ = 0 := le_antisymm (not_lt.1 hc) (norm_nonneg _)
    rw [this, zero_div] at hpos
    exact lt_irrefl _ hpos
  have h2 : ‖μ‖ ≤ r := by
    have e : ‖v i‖ / x i * (r * x i) = r * ‖v i‖ := by have := (hx i).ne'; field_simp
    rw [e] at h1
    exact le_of_mul_le_mul_right h1 hvi
  rw [ENNReal.le_ofReal_iff_toReal_le ENNReal.coe_ne_top ((norm_nonneg _).trans h2)]
  exact h2

end linalg

/-! ### Graphs -/

/-- Real version of the non-backtracking matrix. -/
def BR (G : Graph) : Matrix G.E G.E ℝ :=
  Matrix.of fun f e => if G.h f = G.t e ∧ e ≠ G.ι f then 1 else 0

lemma BR_nonneg (G : Graph) (i j : G.E) : 0 ≤ BR G i j := by
  simp only [BR, Matrix.of_apply]; split_ifs <;> norm_num

lemma B_eq (G : Graph) : G.B = (BR G).map ((↑) : ℝ → ℂ) := by
  ext i j
  simp only [BR, Graph.B, Matrix.of_apply, Matrix.map_apply]
  split_ifs <;> simp

lemma rho_H23_le {p : ℝ} (h0 : 0 < p) (hp : p ^ 3 = p + 2) :
    H23.rho ≤ ENNReal.ofReal p := by
  rw [Graph.rho, B_eq]
  refine spectralRadius_le_of_subinvariant (n := Fin 5) (BR H23) (BR_nonneg H23)
    ![2, p ^ 2, p, p ^ 2, p] ?_ ?_
  · intro i; fin_cases i <;> simp <;> positivity
  · intro i
    have key : ∀ i j : Fin 5, BR H23 i j =
        (!![0, 0, 1, 0, 1; 1, 0, 0, 0, 1; 0, 0, 0, 1, 0; 1, 0, 1, 0, 0; 0, 1, 0, 0, 0] :
          Matrix (Fin 5) (Fin 5) ℝ) i j := by
      intro i j
      have e : BR H23 i j = if (![1, 1, 0, 1, 0] : Fin 5 → Fin 2) i =
          (![1, 0, 1, 0, 1] : Fin 5 → Fin 2) j ∧ j ≠ (![0, 2, 1, 4, 3] : Fin 5 → Fin 5) i
          then 1 else 0 := rfl
      rw [e]
      fin_cases i <;> fin_cases j <;> simp
    simp only [key]
    rw [Fin.sum_univ_five]
    fin_cases i <;> simp <;> nlinarith

section main

variable (G : Graph)

/-- indicator of degree 3 -/
def c3 (v : G.V) : ℝ := if G.deg v = 3 then 1 else 0

lemma c3_cases (v : G.V) : c3 G v = 0 ∨ c3 G v = 1 := by
  unfold c3; split_ifs <;> simp

lemma t_ι (e : G.E) : G.t (G.ι e) = G.h e := by
  rw [← G.h_ι (G.ι e), G.ι_ι]

lemma sum_ι (f : G.E → ℝ) : ∑ e, f (G.ι e) = ∑ e, f e :=
  Equiv.sum_comp (Function.Involutive.toPerm G.ι G.ι_ι) f

/-- the row sum of `B` at the inverse of an edge `e` leaving `v` -/
lemma row_eq (x : G.E → ℝ) {v : G.V} {e : G.E} (he : G.t e = v) :
    ∑ f, BR G (G.ι e) f * x f = ∑ f ∈ (univ.filter fun f => G.t f = v).erase e, x f := by
  simp only [BR, Matrix.of_apply, G.h_ι, G.ι_ι, he, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext f
  simp only [mem_filter, mem_univ, true_and, mem_erase]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1.symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2.symm, h1⟩

/-- The main inequality: a positive subinvariant vector forces `r ≥ p`. -/
lemma main_ineq (hdeg : ∀ v, G.deg v = 2 ∨ G.deg v = 3)
    (hnum : G.numDeg 2 = G.numDeg 3) [Nonempty G.V]
    {p : ℝ} (hp1 : 1.5213 ≤ p) (hp2 : p ≤ 1.5214) (hp : p ^ 3 = p + 2)
    {r : ℝ} (hr : 0 < r) (x : G.E → ℝ) (hx : ∀ e, 0 < x e)
    (hxr : ∀ e, ∑ f, BR G e f * x f ≤ r * x e) : Real.log p ≤ Real.log r := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 4 / p ^ 3 := ⟨_, rfl⟩
  have ⟨a1, a2⟩ := a_bounds hp1 hp2 hp ha
  let w : G.E → ℝ := fun e => wt a (c3 G (G.t e) * c3 G (G.h e))
  have hw : ∀ e, 0 < w e := by
    intro e
    simp only [w, wt]
    rcases c3_cases G (G.t e) with h | h <;> rcases c3_cases G (G.h e) with h' | h' <;>
      rw [h, h'] <;> linarith
  let F : G.E → ℝ := fun e =>
    w e * (Real.log r - Real.log p + Real.log (x (G.ι e)) - Real.log (x e))
      - 0.03 * (c3 G (G.h e) - c3 G (G.t e))
  -- local inequality
  have hloc : ∀ v, (2 * Real.log p + 0.06) * (2 * c3 G v - 1) ≤
      ∑ e ∈ univ.filter (fun e => G.t e = v), F e := by
    intro v
    have hrow : ∀ e, G.t e = v →
        ∑ f ∈ (univ.filter fun f => G.t f = v).erase e, x f ≤ r * x (G.ι e) := by
      intro e he
      rw [← row_eq G x he]; exact hxr _
    have hlog : ∀ e s, 0 < s → s ≤ r * x (G.ι e) →
        Real.log s ≤ Real.log r + Real.log (x (G.ι e)) := by
      intro e s hs h
      rw [← Real.log_mul hr.ne' (hx _).ne']
      exact Real.log_le_log hs h
    rcases hdeg v with h2 | h3
    · have hc : c3 G v = 0 := by simp [c3, h2]
      obtain ⟨e, f, hef, hs⟩ := Finset.card_eq_two.1 h2
      have he : G.t e = v := by
        have : e ∈ univ.filter (fun e => G.t e = v) := by rw [hs]; simp
        simpa using this
      have hf : G.t f = v := by
        have : f ∈ univ.filter (fun e => G.t e = v) := by rw [hs]; simp
        simpa using this
      have r1 := hrow e he
      have r2 := hrow f hf
      rw [hs, show ({e, f} : Finset G.E).erase e = {f} by grind, sum_singleton] at r1
      rw [hs, show ({e, f} : Finset G.E).erase f = {e} by grind, sum_singleton] at r2
      have l1 := hlog _ _ (hx _) r1
      have l2 := hlog _ _ (hx _) r2
      rw [hs, sum_pair hef]
      simp only [F, w, he, hf, hc, wt]
      have k1 : c3 G (G.h e) ≤ 1 := by rcases c3_cases G (G.h e) with h | h <;> rw [h] <;> norm_num
      have k2 : c3 G (G.h f) ≤ 1 := by rcases c3_cases G (G.h f) with h | h <;> rw [h] <;> norm_num
      linarith
    · have hc : c3 G v = 1 := by simp [c3, h3]
      obtain ⟨e, f, g, hef, heg, hfg, hs⟩ := Finset.card_eq_three.1 h3
      have hm : ∀ e' ∈ ({e, f, g} : Finset G.E), G.t e' = v := by
        intro e' h'
        rw [← hs] at h'
        simpa using h'
      have he := hm e (by simp)
      have hf := hm f (by simp)
      have hg := hm g (by simp)
      have r1 := hrow e he
      have r2 := hrow f hf
      have r3 := hrow g hg
      rw [hs, show ({e, f, g} : Finset G.E).erase e = {f, g} by grind, sum_pair hfg] at r1
      rw [hs, show ({e, f, g} : Finset G.E).erase f = {e, g} by grind, sum_pair heg] at r2
      rw [hs, show ({e, f, g} : Finset G.E).erase g = {e, f} by grind, sum_pair hef] at r3
      have l1 := hlog _ _ (add_pos (hx _) (hx _)) r1
      have l2 := hlog _ _ (add_pos (hx _) (hx _)) r2
      have l3 := hlog _ _ (add_pos (hx _) (hx _)) r3
      have := vertex3 hp1 hp2 hp ha (hx e) (hx f) (hx g) l1 l2 l3
        (c3_cases G (G.h e)) (c3_cases G (G.h f)) (c3_cases G (G.h g))
      rw [hs, sum_insert (by simp [hef, heg]), sum_pair hfg]
      simp only [F, w, he, hf, hg, hc, one_mul]
      linarith
  -- sum over the vertices
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ (univ : Finset G.V)) => hloc v
  rw [Finset.sum_fiberwise, ← Finset.mul_sum] at hsum
  have hzero : ∑ v, (2 * c3 G v - 1) = 0 := by
    have h1 : ∀ v, 2 * c3 G v - 1
        = (if G.deg v = 3 then (1 : ℝ) else 0) - (if G.deg v = 2 then (1 : ℝ) else 0) := by
      intro v
      rcases hdeg v with h | h <;> simp [c3, h] <;> norm_num
    simp only [h1]
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
    have : ((G.numDeg 2 : ℕ) : ℝ) = G.numDeg 3 := by rw [hnum]
    simp only [Graph.numDeg] at this
    linarith
  rw [hzero, mul_zero] at hsum
  have hF : ∑ e, F e = (Real.log r - Real.log p) * ∑ e, w e := by
    have hwι : ∀ e, w (G.ι e) = w e := by
      intro e; simp only [w, t_ι, G.h_ι, mul_comm]
    have e1 : ∑ e, w e * Real.log (x (G.ι e)) = ∑ e, w e * Real.log (x e) := by
      rw [← sum_ι G (fun e => w e * Real.log (x e))]
      simp only [hwι]
    have e2 : ∑ e, c3 G (G.h e) = ∑ e, c3 G (G.t e) := by
      rw [← sum_ι G (fun e => c3 G (G.t e))]
      simp only [t_ι]
    have e3 : ∀ e, F e = (Real.log r - Real.log p) * w e + w e * Real.log (x (G.ι e))
        - w e * Real.log (x e) - 0.03 * c3 G (G.h e) + 0.03 * c3 G (G.t e) := by
      intro e; simp only [F]; ring
    simp only [e3, sum_add_distrib, sum_sub_distrib, ← mul_sum, e1, e2]
    ring
  rw [hF] at hsum
  -- positivity of the total weight
  have hE : (univ : Finset G.E).Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty G.V›
    have : 0 < G.deg v := by rcases hdeg v with h | h <;> omega
    obtain ⟨e, _⟩ := Finset.card_pos.1 this
    exact ⟨e, mem_univ e⟩
  have hW : 0 < ∑ e, w e := Finset.sum_pos (fun e _ => hw e) hE
  have := nonneg_of_mul_nonneg_left hsum hW
  linarith

end main

lemma H23_numDeg (d : ℕ) : H23.numDeg d = if d = 2 ∨ d = 3 then 1 else 0 := by
  have h0 : H23.deg (0 : Fin 2) = 2 := by decide
  have h1 : H23.deg (1 : Fin 2) = 3 := by decide
  split_ifs with h
  · rcases h with rfl | rfl <;> decide
  · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun v _ hv => h ?_)
    have key : ∀ v : Fin 2, H23.deg v = 2 ∨ H23.deg v = 3 := Fin.forall_fin_two.2
      ⟨Or.inl h0, Or.inr h1⟩
    rw [← hv]
    exact key v

lemma H23_mem : H23 ∈ Graph.D H23 := by
  refine ⟨⟨⟨(0 : Fin 2)⟩, ?_⟩, fun d => rfl⟩
  have key : ∀ u v : Fin 2, ∃ e : Fin 5, ((![1, 0, 1, 0, 1] : Fin 5 → Fin 2) e = u ∧
      (![1, 1, 0, 1, 0] : Fin 5 → Fin 2) e = v) ∨ u = v := by decide
  intro u v
  obtain ⟨e, he | he⟩ := key u v
  · exact Relation.ReflTransGen.single ⟨e, he⟩
  · rw [show u = v from he]

/-- The conjecture is true. -/
theorem solution : Statement := by
  refine ⟨⟨H23, H23_mem, rfl⟩, ?_⟩
  rintro _ ⟨G, ⟨⟨hne, -⟩, hD⟩, rfl⟩
  obtain ⟨p, hp1, hp2, hp⟩ := exists_root
  have h0 : 0 < p := by linarith
  refine (rho_H23_le h0 hp).trans ?_
  by_contra hlt
  rw [not_le] at hlt
  have hcard : Fintype.card H23.V = 2 := rfl
  simp only [Graph.SameDegreeProportions, H23_numDeg, hcard] at hD
  have hG : 0 < Fintype.card G.V := Fintype.card_pos
  have h2 := hD 2
  have h3 := hD 3
  norm_num at h2 h3
  have hdeg : ∀ v, G.deg v = 2 ∨ G.deg v = 3 := by
    intro v
    by_contra hv
    have h := hD (G.deg v)
    simp only [hv, ite_false, zero_mul] at h
    have : 0 < G.numDeg (G.deg v) := Finset.card_pos.2 ⟨v, by simp⟩
    omega
  obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
  have hrp : (r : ℝ) < p := by
    rw [← ENNReal.ofReal_coe_nnreal] at hr2
    exact (ENNReal.ofReal_lt_ofReal_iff h0).1 hr2
  have hr0 : (0 : ℝ) < r := by
    have : (0 : ENNReal) < r := lt_of_le_of_lt (bot_le) hr1
    exact_mod_cast this
  rw [Graph.rho, B_eq, ← ENNReal.ofReal_coe_nnreal] at hr1
  obtain ⟨x, hx, hxr⟩ := exists_subinvariant (BR G) (BR_nonneg G) hr0 hr1
  have := main_ineq G hdeg (by omega) hp1 hp2 hp hr0 x hx hxr
  exact absurd (Real.log_lt_log hr0 hrp) (not_lt.2 this)

end Swarm
