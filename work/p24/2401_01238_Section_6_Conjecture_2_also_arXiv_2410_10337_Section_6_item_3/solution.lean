import Mathlib

namespace Swarm

open Finset

/-- A finite graph in the sense of Hoory and Friedman: a finite vertex set `V`, a finite set `D` of
directed edges, the tail of a directed edge, and the involution sending a directed edge to its
inverse. Multiple edges, whole-loops (`inv e ≠ e`, same head and tail) and half-loops
(`inv e = e`) are allowed. -/
structure Graph where
  /-- vertices -/
  V : Type
  /-- directed edges -/
  D : Type
  [fV : Fintype V]
  [fD : Fintype D]
  [dV : DecidableEq V]
  [dD : DecidableEq D]
  /-- tail of a directed edge -/
  tail : D → V
  /-- inverse of a directed edge -/
  inv : D → D
  inv_inv : ∀ e, inv (inv e) = e

attribute [instance] Graph.fV Graph.fD Graph.dV Graph.dD

namespace Graph

/-- The head of a directed edge is the tail of its inverse. -/
def head (G : Graph) (e : G.D) : G.V := G.tail (G.inv e)

/-- The degree of `v`: the number of directed edges with tail `v` (a half-loop contributes one,
a whole-loop contributes two). -/
def deg (G : Graph) (v : G.V) : ℕ := (univ.filter fun e : G.D => G.tail e = v).card

/-- The graph is connected: it has a vertex, and any two vertices are joined by a walk. -/
def Connected (G : Graph) : Prop :=
  Nonempty G.V ∧
    ∀ u v : G.V, Relation.ReflTransGen (fun a b => ∃ e : G.D, G.tail e = a ∧ G.head e = b) u v

/-- The non-backtracking adjacency matrix, indexed by directed edges: `B f e = 1` if the head of
`f` is the tail of `e` and `e` is not the inverse of `f`, and `B f e = 0` otherwise. -/
def nonBacktracking (G : Graph) : Matrix G.D G.D ℂ :=
  Matrix.of fun f e => if G.head f = G.tail e ∧ e ≠ G.inv f then 1 else 0

/-- `ρ(G)`: the spectral radius (largest absolute value of a complex eigenvalue) of the
non-backtracking matrix of `G`. -/
noncomputable def rho (G : Graph) : ENNReal := spectralRadius ℂ G.nonBacktracking

/-- `D(H)`: the finite connected graphs having the same proportion of vertices of each degree
as `H`. -/
def sameDegrees (H : Graph) : Set Graph :=
  {G | G.Connected ∧ ∀ d : ℕ,
    (univ.filter fun v : G.V => G.deg v = d).card * Fintype.card H.V =
      (univ.filter fun v : H.V => H.deg v = d).card * Fintype.card G.V}

end Graph

/-- The graph `H₂₃`: a vertex `0` of degree two, joined by two parallel edges to a vertex `1` of
degree three, which carries a half-loop. Directed edges `0, 1` go from `0` to `1`, their inverses
are `2, 3`, and `4` is the half-loop. -/
abbrev H23 : Graph where
  V := Fin 2
  D := Fin 5
  tail := ![0, 0, 1, 1, 1]
  inv := ![2, 3, 0, 1, 4]
  inv_inv := by decide

/-- S. Hoory, On the Girth of Graph Lifts, arXiv:2401.01238, Section 6, Conjecture 2:
"The minimal possible ρ for a graph in D(H₂₃) is ρ(H₂₃)." -/
def Statement : Prop := IsLeast (Graph.rho '' Graph.sameDegrees H23) (Graph.rho H23)

/-! ### The number ρ₀ -/

lemma exists_root : ∃ r : ℝ, 1.5213 < r ∧ r < 1.5214 ∧ r ^ 3 = r + 2 := by
  have h : ContinuousOn (fun x : ℝ => x ^ 3 - x) (Set.Icc 1.5213 1.5214) := by fun_prop
  have := intermediate_value_Ioo (by norm_num : (1.5213 : ℝ) ≤ 1.5214) h
  have h2 : (2 : ℝ) ∈ Set.Ioo ((fun x : ℝ => x ^ 3 - x) 1.5213)
      ((fun x : ℝ => x ^ 3 - x) 1.5214) := by constructor <;> norm_num
  obtain ⟨r, hr, h3⟩ := this h2
  exact ⟨r, hr.1, hr.2, by simp only at h3; linarith⟩

/-! ### Entropy inequality at a vertex of degree three -/

/-- flow-entropy term -/
noncomputable def et (a x : ℝ) : ℝ := x * Real.log (a / x)

/-- total entropy at a vertex of degree three with dart weights `a, b, c` -/
noncomputable def F (a b c : ℝ) : ℝ :=
  et a (a + b - (a + b + c) / 2) + et a (a + c - (a + b + c) / 2) +
  et b (b + a - (a + b + c) / 2) + et b (b + c - (a + b + c) / 2) +
  et c (c + a - (a + b + c) / 2) + et c (c + b - (a + b + c) / 2)

lemma F_swap12 (a b c : ℝ) : F a b c = F b a c := by
  unfold F; rw [show b + a + c = a + b + c by ring]; ring
lemma F_swap23 (a b c : ℝ) : F a b c = F a c b := by
  unfold F; rw [show a + c + b = a + b + c by ring]; ring

section num
variable {r : ℝ} (h1 : 1.5213 < r) (h2 : r < 1.5214) (h3 : r ^ 3 = r + 2)
include h1 h2 h3

lemma alpha_bd : 1.1358 < 4 / r ^ 3 ∧ 4 / r ^ 3 < 1.136 := by
  rw [h3]
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

lemma c_bd : 0 ≤ 5 * Real.log r - 3 * Real.log 2 ∧
    5 * Real.log r - 3 * Real.log 2 ≤ 0.0189 := by
  have e : 5 * Real.log r - 3 * Real.log 2 = Real.log (r ^ 5 / 8) := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow,
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have h5 : r ^ 5 = 2 * r ^ 2 + r + 2 := by
    have : r ^ 5 = r ^ 2 * r ^ 3 := by ring
    rw [this, h3]; nlinarith
  rw [e]
  constructor
  · apply Real.log_nonneg; rw [h5]; nlinarith
  · have := Real.log_le_sub_one_of_pos (show 0 < r ^ 5 / 8 by positivity)
    refine this.trans ?_
    rw [h5]; nlinarith

lemma log_alpha : Real.log (4 / r ^ 3) = 2 * Real.log 2 - 3 * Real.log r := by
  rw [Real.log_div (by norm_num) (by positivity), Real.log_pow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num

lemma F0 : F 1 1 1 - Real.log r * 3 ≥
    2 * Real.log r + (5 * Real.log r - 3 * Real.log 2) * (2 - 3) := by
  unfold F et; norm_num; linarith

lemma F1 : F (4 / r ^ 3) 1 1 - Real.log r * (4 / r ^ 3 + 2) ≥
    2 * Real.log r + (5 * Real.log r - 3 * Real.log 2) * (2 - 2) := by
  have hla := log_alpha h1 h2 h3
  have hab := alpha_bd h1 h2 h3
  have hx : 1 - 4 / r ^ 3 / 2 = (r ^ 2)⁻¹ := by
    have : r ≠ 0 := by positivity
    field_simp; linarith
  have hlx : Real.log (1 / (1 - 4 / r ^ 3 / 2)) = 2 * Real.log r := by
    rw [hx, one_div, inv_inv, Real.log_pow]; norm_num
  generalize 4 / r ^ 3 = α at *
  have l1 : Real.log (α / (α / 2)) = Real.log 2 := by
    have h0 : α ≠ 0 := by linarith
    congr 1; rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ h0]
  have l2 : Real.log (1 / (α / 2)) = Real.log 2 - Real.log α := by
    rw [← Real.log_div (by norm_num) (by linarith)]; congr 1; field_simp
  have e1 : α + 1 - (α + 1 + 1) / 2 = α / 2 := by ring
  have e2 : 1 + α - (α + 1 + 1) / 2 = α / 2 := by ring
  have e3 : 1 + 1 - (α + 1 + 1) / 2 = 1 - α / 2 := by ring
  unfold F et
  rw [e1, e2, e3, l1, l2, hlx, hla]
  apply le_of_eq; ring

lemma F2 : F (4 / r ^ 3) (4 / r ^ 3) 1 - Real.log r * (2 * (4 / r ^ 3) + 1) ≥
    2 * Real.log r + (5 * Real.log r - 3 * Real.log 2) * (2 - 1) := by
  have hla := log_alpha h1 h2 h3
  have hab := alpha_bd h1 h2 h3
  have hc := c_bd h1 h2 h3
  generalize 4 / r ^ 3 = α at *
  have hl := Real.log_two_gt_d9
  have hl' := Real.log_two_lt_d9
  have l1 : Real.log (α / (α - 1 / 2)) ≥ Real.log 2 - (1 - 1 / α) := by
    have e : Real.log (α / (α - 1 / 2)) = Real.log 2 - Real.log (2 - 1 / α) := by
      have p : 0 < 2 - 1 / α := by
        have : 1 / α < 1 := by rw [div_lt_one (by linarith)]; linarith
        linarith
      rw [← Real.log_div (by norm_num) p.ne']; congr 1
      have : α ≠ 0 := by linarith
      have : α - 1 / 2 ≠ 0 := by linarith
      have := p.ne'
      field_simp
    have p : 0 < 2 - 1 / α := by
      have : 1 / α < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    have := Real.log_le_sub_one_of_pos p
    rw [e]; linarith
  have hia : 0.88 < 1 / α := by rw [lt_div_iff₀ (by linarith)]; linarith
  have l2 : Real.log (α / (1 / 2)) = Real.log 2 + Real.log α := by
    rw [← Real.log_mul (by norm_num) (by linarith)]; congr 1; ring
  have l3 : Real.log (1 / (1 / 2) : ℝ) = Real.log 2 := by norm_num
  have e1 : α + α - (α + α + 1) / 2 = α - 1 / 2 := by ring
  have e2 : α + 1 - (α + α + 1) / 2 = 1 / 2 := by ring
  have e3 : 1 + α - (α + α + 1) / 2 = 1 / 2 := by ring
  unfold F et
  rw [e1, e2, e3, l2, l3, hla]
  have hq : Real.log (α / (α - 1 / 2)) ≥ 0.5731 := by linarith
  generalize Real.log (α / (α - 1 / 2)) = q at *
  generalize Real.log r = L at *
  generalize Real.log 2 = l at *
  have k1 : (α - 1 / 2) * q ≥ 0.6358 * 0.5731 := by nlinarith
  have hL : L ≤ 0.41967 := by linarith
  have hL0 : 0 ≤ L := by linarith
  have k2 : L * α ≤ 0.41967 * 1.136 := by nlinarith
  linarith

lemma F3 : F (4 / r ^ 3) (4 / r ^ 3) (4 / r ^ 3) - Real.log r * (3 * (4 / r ^ 3)) ≥
    2 * Real.log r + (5 * Real.log r - 3 * Real.log 2) * (2 - 0) := by
  have hab := alpha_bd h1 h2 h3
  have hc := c_bd h1 h2 h3
  generalize 4 / r ^ 3 = α at *
  have hl := Real.log_two_gt_d9
  have hl' := Real.log_two_lt_d9
  have l1 : Real.log (α / (α / 2)) = Real.log 2 := by
    have h0 : α ≠ 0 := by linarith
    congr 1; rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ h0]
  have e1 : α + α - (α + α + α) / 2 = α / 2 := by ring
  unfold F et
  rw [e1, l1]
  generalize Real.log r = L at *
  generalize Real.log 2 = l at *
  have k1 : α * (l - L) ≥ 1.1358 * (l - L) := by
    apply mul_le_mul_of_nonneg_right <;> linarith
  nlinarith

/-- The vertex inequality for all weight patterns; `t = 1` marks weight `1`, `t = 0` marks
weight `α`. -/
lemma F_all (a b c ta tb tc : ℝ) (ha : (a = 4 / r ^ 3 ∧ ta = 0) ∨ (a = 1 ∧ ta = 1))
    (hb : (b = 4 / r ^ 3 ∧ tb = 0) ∨ (b = 1 ∧ tb = 1))
    (hc : (c = 4 / r ^ 3 ∧ tc = 0) ∨ (c = 1 ∧ tc = 1)) :
    F a b c - Real.log r * (a + b + c) ≥
      2 * Real.log r + (5 * Real.log r - 3 * Real.log 2) * (2 - (ta + tb + tc)) := by
  have f0 := F0 h1 h2 h3
  have f1 := F1 h1 h2 h3
  have f2 := F2 h1 h2 h3
  have f3 := F3 h1 h2 h3
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · linarith
  · linarith
  · rw [F_swap23]; linarith
  · linarith
  · rw [F_swap12, F_swap23]; linarith
  · rw [F_swap12]; linarith
  · rw [F_swap23, F_swap12]; linarith
  · linarith

end num

/-! ### Growth of walk counts from a stationary flow -/

/-- number of walks with `k` steps from `f` along the relation `A` -/
noncomputable def walks {D : Type} [Fintype D] (A : D → D → Prop) [∀ a b, Decidable (A a b)] :
    ℕ → D → ℝ
  | 0, _ => 1
  | k + 1, f => ∑ e, if A f e then walks A k e else 0

lemma jensen {D : Type} [Fintype D] (A : D → D → Prop) [∀ a b, Decidable (A a b)]
    (w : D → ℝ) (q : D → D → ℝ) (hw : ∀ f, 0 < w f)
    (hq : ∀ f e, A f e → 0 < q f e) (hq0 : ∀ f e, ¬ A f e → q f e = 0)
    (hrow : ∀ f, ∑ e, q f e = w f) (x : D → ℝ) (hx : ∀ e, 0 < x e) (f : D) :
    0 < (∑ e, if A f e then x e else 0) ∧
    ∑ e, (q f e * Real.log (x e) + et (w f) (q f e)) ≤
      w f * Real.log (∑ e, if A f e then x e else 0) := by
  set X := ∑ e, if A f e then x e else 0 with hX
  have hXpos : 0 < X := by
    by_contra hcon
    have hall : ∀ e, ¬ A f e := by
      intro e he
      apply hcon
      apply Finset.sum_pos' (fun e _ => by split_ifs; exacts [(hx e).le, le_rfl])
      exact ⟨e, mem_univ _, by rw [ite_eq_left he]; exact hx e⟩
    have := hrow f
    rw [Finset.sum_eq_zero (fun e _ => hq0 f e (hall e))] at this
    exact (hw f).ne this
  refine ⟨hXpos, ?_⟩
  have key : ∀ e, q f e * Real.log (x e) + et (w f) (q f e) ≤
      q f e * Real.log X + (w f * ((if A f e then x e else 0) / X) - q f e) := by
    intro e
    by_cases he : A f e
    · have hqe := hq f e he
      have hxe := hx e
      have hwf := hw f
      rw [ite_eq_left he]
      unfold et
      have hl := Real.log_le_sub_one_of_pos
        (show 0 < (w f / q f e) * (x e / X) by positivity)
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_div hxe.ne' hXpos.ne'] at hl
      have := mul_le_mul_of_nonneg_left hl hqe.le
      have e2 : q f e * (w f / q f e * (x e / X) - 1) = w f * (x e / X) - q f e := by
        field_simp
      rw [e2] at this
      linarith
    · rw [ite_eq_right he, hq0 f e he]; simp [et]
  refine (Finset.sum_le_sum fun e _ => key e).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.sum_div, ← hX, hrow, div_self hXpos.ne']
  linarith

lemma walks_growth {D : Type} [Fintype D] (A : D → D → Prop) [∀ a b, Decidable (A a b)]
    (w : D → ℝ) (q : D → D → ℝ) (hw : ∀ f, 0 < w f)
    (hq : ∀ f e, A f e → 0 < q f e) (hq0 : ∀ f e, ¬ A f e → q f e = 0)
    (hrow : ∀ f, ∑ e, q f e = w f) (hcol : ∀ e, ∑ f, q f e = w e) (L : ℝ)
    (hL : L * ∑ f, w f ≤ ∑ f, ∑ e, et (w f) (q f e)) (k : ℕ) :
    (∀ f, 0 < walks A k f) ∧
      k * (L * ∑ f, w f) ≤ ∑ f, w f * Real.log (walks A k f) := by
  induction k with
  | zero => simp [walks]
  | succ k ih =>
    obtain ⟨hpos, hs⟩ := ih
    have J := fun f => jensen A w q hw hq hq0 hrow (walks A k) hpos f
    refine ⟨fun f => (J f).1, ?_⟩
    have h1 := Finset.sum_le_sum fun f (_ : f ∈ univ) => (J f).2
    simp only [Finset.sum_add_distrib] at h1
    rw [Finset.sum_comm] at h1
    simp only [← Finset.sum_mul, hcol] at h1
    push_cast
    simp only [walks]
    linarith

lemma exists_large {D : Type} [Fintype D] [Nonempty D] (A : D → D → Prop)
    [∀ a b, Decidable (A a b)]
    (w : D → ℝ) (hw : ∀ f, 0 < w f) (L : ℝ) (k : ℕ) (hpos : ∀ f, 0 < walks A k f)
    (h : k * (L * ∑ f, w f) ≤ ∑ f, w f * Real.log (walks A k f)) :
    ∃ f, Real.exp L ^ k ≤ walks A k f := by
  by_contra hcon
  push Not at hcon
  have : ∑ f, w f * Real.log (walks A k f) < ∑ f, w f * (k * L) := by
    apply Finset.sum_lt_sum_of_nonempty univ_nonempty
    intro f _
    apply mul_lt_mul_of_pos_left _ (hw f)
    have := Real.log_lt_log (hpos f) (hcon f)
    rwa [Real.log_pow, Real.log_exp] at this
  rw [← Finset.sum_mul] at this
  linarith

/-! ### From walk counts to the spectral radius -/

section spec
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

lemma pow_row {D : Type} [Fintype D] [DecidableEq D] (A : D → D → Prop)
    [∀ a b, Decidable (A a b)] (k : ℕ) (f : D) :
    ∑ e, ((Matrix.of fun f e => if A f e then (1 : ℂ) else 0) ^ k) f e = (walks A k f : ℂ) := by
  induction k generalizing f with
  | zero => simp [walks, Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ']
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ih, walks]
    push_cast
    apply Finset.sum_congr rfl
    intro e _
    simp only [Matrix.of_apply]
    split_ifs <;> simp

lemma walks_le_norm {D : Type} [Fintype D] [DecidableEq D] (A : D → D → Prop)
    [∀ a b, Decidable (A a b)] (k : ℕ) (f : D) :
    walks A k f ≤ ‖(Matrix.of fun f e => if A f e then (1 : ℂ) else 0) ^ k‖ := by
  set M := (Matrix.of fun f e => if A f e then (1 : ℂ) else 0) ^ k with hM
  have h1 : walks A k f ≤ ∑ e, ‖M f e‖ := by
    calc walks A k f ≤ ‖(walks A k f : ℂ)‖ := by
          rw [Complex.norm_real]; exact Real.le_norm_self _
      _ = ‖∑ e, M f e‖ := by rw [hM, pow_row]
      _ ≤ _ := norm_sum_le _ _
  refine h1.trans ?_
  rw [Matrix.linfty_opNorm_def]
  have := Finset.le_sup (f := fun i => ∑ j, ‖M i j‖₊) (mem_univ f)
  have h2 : ((∑ j, ‖M f j‖₊ : NNReal) : ℝ) ≤ _ := NNReal.coe_le_coe.mpr this
  push_cast at h2 ⊢
  exact h2

lemma le_spectralRadius {D : Type} [Fintype D] [DecidableEq D] (A : D → D → Prop)
    [∀ a b, Decidable (A a b)] (r : ℝ) (hr : 0 < r)
    (h : ∀ k, ∃ f, r ^ k ≤ walks A k f) :
    ENNReal.ofReal r ≤
      spectralRadius ℂ (Matrix.of fun f e : D => if A f e then (1 : ℂ) else 0) := by
  set M := (Matrix.of fun f e : D => if A f e then (1 : ℂ) else 0) with hM
  have T := spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius M
  refine ge_of_tendsto T ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  obtain ⟨f, hf⟩ := h k
  have h1 : r ^ k ≤ ‖M ^ k‖ := hf.trans (walks_le_norm A k f)
  have h2 : ENNReal.ofReal r ^ k ≤ (‖M ^ k‖₊ : ENNReal) := by
    rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal h1
  calc ENNReal.ofReal r = (ENNReal.ofReal r ^ k) ^ (1 / k : ℝ) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        rw [mul_one_div_cancel (by positivity), ENNReal.rpow_one]
    _ ≤ _ := ENNReal.rpow_le_rpow h2 (by positivity)

end spec

/-! ### The flow on a graph with degrees two and three -/

namespace Graph
variable (G : Graph)

/-- directed edges leaving `v` -/
def out (v : G.V) : Finset G.D := univ.filter fun e : G.D => G.tail e = v

/-- the weight of a directed edge -/
noncomputable def wt (α : ℝ) (e : G.D) : ℝ :=
  if G.deg (G.tail e) = 3 ∧ G.deg (G.head e) = 3 then α else 1

/-- total weight leaving `v` -/
noncomputable def S (α : ℝ) (v : G.V) : ℝ := ∑ e ∈ G.out v, G.wt α e

/-- the symmetric flow between two directed edges with the same tail -/
noncomputable def fl (α : ℝ) (a e : G.D) : ℝ :=
  if G.tail a = G.tail e ∧ e ≠ a then G.wt α a + G.wt α e - G.S α (G.tail a) / 2 else 0

lemma head_inv (e : G.D) : G.head (G.inv e) = G.tail e := by unfold head; rw [G.inv_inv]

lemma wt_inv (α : ℝ) (e : G.D) : G.wt α (G.inv e) = G.wt α e := by
  unfold wt; rw [head_inv]; unfold head; simp only [and_comm]

lemma fl_symm (α : ℝ) (a e : G.D) : G.fl α a e = G.fl α e a := by
  unfold fl
  by_cases h : G.tail a = G.tail e ∧ e ≠ a
  · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm, h.2.symm⟩, h.1]; ring
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.1.symm, h'.2.symm⟩)]

lemma sum_fl (α : ℝ) (a : G.D) (g : ℝ → ℝ) (hg : g 0 = 0) :
    ∑ e, g (G.fl α a e) = ∑ e ∈ (G.out (G.tail a)).erase a,
      g (G.wt α a + G.wt α e - G.S α (G.tail a) / 2) := by
  have hs : (G.out (G.tail a)).erase a = univ.filter fun e => G.tail a = G.tail e ∧ e ≠ a := by
    ext e; simp [out, and_comm, eq_comm]
  rw [hs, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  unfold fl
  split_ifs <;> simp [hg]

lemma mem_out {v : G.V} {e : G.D} : e ∈ G.out v ↔ G.tail e = v := by simp [out]

lemma wt_deg2 (α : ℝ) (e : G.D) (h : G.deg (G.tail e) = 2) : G.wt α e = 1 := by
  unfold wt; rw [ite_eq_right]; omega

lemma S_deg2 (α : ℝ) (v : G.V) (h : G.deg v = 2) : G.S α v = 2 := by
  unfold S
  rw [Finset.sum_congr rfl (fun e he => G.wt_deg2 α e (by rw [(G.mem_out).1 he]; exact h))]
  have : (G.out v).card = 2 := h
  simp [this]

lemma row (α : ℝ) (hd : ∀ v, G.deg v = 2 ∨ G.deg v = 3) (a : G.D) :
    ∑ e, G.fl α a e = G.wt α a := by
  rw [G.sum_fl α a (fun x => x) rfl]
  have ha : a ∈ G.out (G.tail a) := G.mem_out.2 rfl
  have hsum : ∑ e ∈ (G.out (G.tail a)).erase a, G.wt α e = G.S α (G.tail a) - G.wt α a := by
    unfold S; rw [← Finset.sum_erase_add _ _ ha]; ring
  have hcard : ((G.out (G.tail a)).erase a).card = G.deg (G.tail a) - 1 :=
    Finset.card_erase_of_mem ha
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, hsum, hcard,
    nsmul_eq_mul]
  rcases hd (G.tail a) with h | h
  · rw [h, G.S_deg2 α _ h, G.wt_deg2 α a h]; norm_num
  · rw [h]; push_cast; ring

/-- marks directed edges from degree three to degree two -/
noncomputable def tt (e : G.D) : ℝ :=
  if G.deg (G.tail e) = 3 ∧ G.deg (G.head e) = 2 then 1 else 0

lemma wt_deg3 (α : ℝ) (hd : ∀ v, G.deg v = 2 ∨ G.deg v = 3) (e : G.D)
    (h : G.deg (G.tail e) = 3) :
    (G.wt α e = α ∧ G.tt e = 0) ∨ (G.wt α e = 1 ∧ G.tt e = 1) := by
  unfold wt tt
  rcases hd (G.head e) with h' | h' <;> simp [h, h']

/-- entropy at a vertex -/
noncomputable def T (α : ℝ) (v : G.V) : ℝ :=
  ∑ a ∈ G.out v, ∑ e ∈ (G.out v).erase a,
    et (G.wt α a) (G.wt α a + G.wt α e - G.S α v / 2)

lemma T_deg2 (α : ℝ) (v : G.V) (h : G.deg v = 2) : G.T α v = 0 := by
  unfold T
  apply Finset.sum_eq_zero; intro a ha
  apply Finset.sum_eq_zero; intro e he
  rw [G.S_deg2 α v h, G.wt_deg2 α a (by rw [G.mem_out.1 ha]; exact h),
    G.wt_deg2 α e (by rw [G.mem_out.1 (Finset.mem_of_mem_erase he)]; exact h)]
  norm_num [et]

/-- The three-element description at a vertex of degree three. -/
lemma deg3_data (α : ℝ) (v : G.V) (h : G.deg v = 3) :
    ∃ a b c : G.D, G.tail a = v ∧ G.tail b = v ∧ G.tail c = v ∧ G.out v = {a, b, c} ∧
      (∑ e ∈ G.out v, G.tt e = G.tt a + G.tt b + G.tt c) ∧
      G.S α v = G.wt α a + G.wt α b + G.wt α c ∧
      G.T α v = F (G.wt α a) (G.wt α b) (G.wt α c) := by
  obtain ⟨a, b, c, hab, hac, hbc, hs⟩ := Finset.card_eq_three.1 (show (G.out v).card = 3 from h)
  have hsum : ∀ g : G.D → ℝ, ∑ e ∈ G.out v, g e = g a + g b + g c := by
    intro g; rw [hs, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]; ring
  have hS : G.S α v = G.wt α a + G.wt α b + G.wt α c := hsum _
  refine ⟨a, b, c, G.mem_out.1 (by simp [hs]), G.mem_out.1 (by simp [hs]),
    G.mem_out.1 (by simp [hs]), hs, hsum _, hS, ?_⟩
  have ea : (G.out v).erase a = {b, c} := by
    rw [hs]; ext x; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · tauto
    · rintro (rfl | rfl) <;> simp [hab.symm, hac.symm]
  have eb : (G.out v).erase b = {a, c} := by
    rw [hs]; ext x; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · tauto
    · rintro (rfl | rfl) <;> simp [hab, hbc.symm]
  have ec : (G.out v).erase c = {a, b} := by
    rw [hs]; ext x; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · tauto
    · rintro (rfl | rfl) <;> simp [hac, hbc]
  unfold T
  rw [hsum, ea, eb, ec, Finset.sum_pair hbc, Finset.sum_pair hac, Finset.sum_pair hab, hS]
  unfold F; ring

lemma fl_pos (α : ℝ) (h1 : 1 < α) (h2 : α < 2) (hd : ∀ v, G.deg v = 2 ∨ G.deg v = 3)
    (a e : G.D) (h : G.tail a = G.tail e ∧ e ≠ a) : 0 < G.fl α a e := by
  unfold fl
  rw [ite_eq_left h]
  rcases hd (G.tail a) with h' | h'
  · rw [G.S_deg2 α _ h', G.wt_deg2 α a h', G.wt_deg2 α e (h.1 ▸ h')]; norm_num
  · obtain ⟨x, y, z, hx, hy, hz, hs, -, hS, -⟩ := G.deg3_data α _ h'
    rw [hS]
    have ha : a ∈ G.out (G.tail a) := G.mem_out.2 rfl
    have he : e ∈ G.out (G.tail a) := G.mem_out.2 h.1.symm
    rw [hs] at ha he
    simp only [mem_insert, mem_singleton] at ha he
    have wx := G.wt_deg3 α hd x (hx ▸ h')
    have wy := G.wt_deg3 α hd y (hy ▸ h')
    have wz := G.wt_deg3 α hd z (hz ▸ h')
    have hne := h.2
    clear hS hs
    have key : ∀ p q s : ℝ, (p = α ∨ p = 1) → (q = α ∨ q = 1) → (s = α ∨ s = 1) →
        0 < p + q - (p + q + s) / 2 := by
      rintro p q s (rfl | rfl) (rfl | rfl) (rfl | rfl) <;> linarith
    have wx' := wx.imp And.left And.left
    have wy' := wy.imp And.left And.left
    have wz' := wz.imp And.left And.left
    have k1 := key _ _ _ wx' wy' wz'
    have k2 := key _ _ _ wx' wz' wy'
    have k3 := key _ _ _ wy' wz' wx'
    rcases ha with rfl | rfl | rfl <;> rcases he with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hne
        | linarith

lemma sum_by_vertex (g : G.D → ℝ) : ∑ e, g e = ∑ v, ∑ e ∈ G.out v, g e := by
  unfold out; exact (Finset.sum_fiberwise univ G.tail g).symm

lemma sum_inv (g : G.D → ℝ) : ∑ e, g (G.inv e) = ∑ e, g e :=
  Equiv.sum_comp (Function.Involutive.toPerm G.inv G.inv_inv) g

lemma count_tt : ∑ e, G.tt e ≤ ∑ v, if G.deg v = 2 then (2 : ℝ) else 0 := by
  rw [← G.sum_inv]
  have h1 : ∀ e, G.tt (G.inv e) ≤ if G.deg (G.tail e) = 2 then (1 : ℝ) else 0 := by
    intro e
    unfold tt; rw [head_inv]
    split_ifs with h h' h' <;> first | exact absurd h.2 h' | norm_num
  refine (Finset.sum_le_sum fun e _ => h1 e).trans ?_
  rw [G.sum_by_vertex]
  apply Finset.sum_le_sum
  intro v _
  rw [Finset.sum_congr rfl (fun e he => by rw [G.mem_out.1 he])]
  have : (G.out v).card = G.deg v := rfl
  rw [Finset.sum_const, this]
  split_ifs with h <;> simp [h]

lemma entropy {r : ℝ} (h1 : 1.5213 < r) (h2 : r < 1.5214) (h3 : r ^ 3 = r + 2)
    (hd : ∀ v, G.deg v = 2 ∨ G.deg v = 3)
    (hn : ∑ v, (if G.deg v = 2 then (1 : ℝ) else 0) = ∑ v, if G.deg v = 3 then (1 : ℝ) else 0) :
    Real.log r * ∑ e, G.wt (4 / r ^ 3) e ≤
      ∑ a, ∑ e, et (G.wt (4 / r ^ 3) a) (G.fl (4 / r ^ 3) a e) := by
  set α := 4 / r ^ 3 with hα
  set L := Real.log r
  set c := 5 * Real.log r - 3 * Real.log 2 with hc
  have hc0 : 0 ≤ c := (c_bd h1 h2 h3).1
  have hT : ∑ a, ∑ e, et (G.wt α a) (G.fl α a e) = ∑ v, G.T α v := by
    rw [G.sum_by_vertex]
    apply Finset.sum_congr rfl; intro v _
    unfold T
    apply Finset.sum_congr rfl; intro a ha
    rw [G.sum_fl α a (et (G.wt α a)) (by simp [et]), G.mem_out.1 ha]
  rw [hT]
  have key : ∀ v, L * (∑ e ∈ G.out v, G.wt α e) +
      ((2 * L + 2 * c) * (if G.deg v = 3 then (1 : ℝ) else 0)
        - 2 * L * (if G.deg v = 2 then (1 : ℝ) else 0) - c * ∑ e ∈ G.out v, G.tt e)
      ≤ G.T α v := by
    intro v
    rcases hd v with h | h
    · rw [G.T_deg2 α v h, show ∑ e ∈ G.out v, G.wt α e = 2 from G.S_deg2 α v h,
        Finset.sum_eq_zero (fun e he => by
          unfold tt; rw [ite_eq_right]; rw [G.mem_out.1 he, h]; omega)]
      simp [h]; linarith
    · obtain ⟨x, y, z, hx, hy, hz, -, ht, hS, hTv⟩ := G.deg3_data α v h
      have := F_all h1 h2 h3 _ _ _ _ _ _ (G.wt_deg3 α hd x (hx ▸ h)) (G.wt_deg3 α hd y (hy ▸ h))
        (G.wt_deg3 α hd z (hz ▸ h))
      rw [hTv, ht, show ∑ e ∈ G.out v, G.wt α e = _ from hS]
      simp only [h, ite_true]
      norm_num
      linarith
  have hs := Finset.sum_le_sum fun v (_ : v ∈ univ) => key v
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← G.sum_by_vertex,
    ← G.sum_by_vertex, hn] at hs
  have ht := G.count_tt
  have e2 : ∑ v, (if G.deg v = 2 then (2 : ℝ) else 0) =
      2 * ∑ v, if G.deg v = 2 then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> simp
  rw [e2, hn] at ht
  have := mul_le_mul_of_nonneg_left ht hc0
  linarith

theorem rho_ge {r : ℝ} (h1 : 1.5213 < r) (h2 : r < 1.5214) (h3 : r ^ 3 = r + 2)
    (hne : Nonempty G.V) (hd : ∀ v, G.deg v = 2 ∨ G.deg v = 3)
    (hn : ∑ v, (if G.deg v = 2 then (1 : ℝ) else 0) = ∑ v, if G.deg v = 3 then (1 : ℝ) else 0) :
    ENNReal.ofReal r ≤ G.rho := by
  have hab := alpha_bd h1 h2 h3
  have hent := G.entropy h1 h2 h3 hd hn
  set α := 4 / r ^ 3
  have hneD : Nonempty G.D := by
    obtain ⟨v⟩ := hne
    have : 0 < (univ.filter fun e : G.D => G.tail e = v).card := by
      rcases hd v with h | h <;> (unfold deg at h; omega)
    obtain ⟨e, -⟩ := Finset.card_pos.1 this
    exact ⟨e⟩
  have hw : ∀ f, 0 < G.wt α f := by
    intro f; unfold wt; split_ifs <;> linarith
  have hr0 : 0 < r := by linarith
  apply le_spectralRadius (fun f e => G.head f = G.tail e ∧ e ≠ G.inv f) r hr0
  intro k
  have hg := walks_growth (fun f e => G.head f = G.tail e ∧ e ≠ G.inv f) (G.wt α)
    (fun f e => G.fl α (G.inv f) e) hw
    (fun f e h => G.fl_pos α (by linarith) (by linarith) hd _ _ h)
    (fun f e h => by unfold fl; exact ite_eq_right h)
    (fun f => by rw [G.row α hd, G.wt_inv])
    (fun e => by
      rw [G.sum_inv (fun a => G.fl α a e)]
      simp only [G.fl_symm α _ e]
      exact G.row α hd e)
    (Real.log r)
    (by
      refine hent.trans (le_of_eq ?_)
      rw [← G.sum_inv]
      simp only [G.wt_inv]) k
  obtain ⟨f, hf⟩ := exists_large _ (G.wt α) hw (Real.log r) k hg.1 hg.2
  exact ⟨f, by rwa [Real.exp_log hr0] at hf⟩

end Graph

/-! ### The graph `H₂₃` itself -/

/-- A positive vector `u` with `B u ≤ r u` bounds the spectral radius by `r`. -/
lemma spectralRadius_le {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] (A : D → D → Prop)
    [∀ a b, Decidable (A a b)] (r : ℝ) (u : D → ℝ) (hu : ∀ i, 0 < u i)
    (h : ∀ i, ∑ j, (if A i j then u j else 0) ≤ r * u i) :
    spectralRadius ℂ (Matrix.of fun f e : D => if A f e then (1 : ℂ) else 0) ≤
      ENNReal.ofReal r := by
  unfold spectralRadius
  refine iSup₂_le fun μ hμ => ?_
  rw [quasispectrum_eq_spectrum_union_zero ℂ] at hμ
  rcases hμ with hμ | hμ
  swap
  · rw [Set.mem_singleton_iff.1 hμ]; simp
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have he := hv.apply_eq_smul
  have hv0 := hv.2
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ (fun i => ‖v i‖ / u i) univ_nonempty
  have hi' : ∀ j, ‖v j‖ ≤ ‖v i‖ / u i * u j := by
    intro j; have := hi j (mem_univ _); rwa [div_le_iff₀ (hu j)] at this
  have hvi : 0 < ‖v i‖ := by
    by_contra hc
    have h0 : ‖v i‖ = 0 := le_antisymm (not_lt.1 hc) (norm_nonneg _)
    apply hv0; ext j
    have := hi' j
    rw [h0] at this
    simpa using this
  have hrow := congrFun he i
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul] at hrow
  have hb : ‖μ‖ * ‖v i‖ ≤ r * ‖v i‖ := by
    rw [← norm_mul, ← hrow]
    refine (norm_sum_le _ _).trans ?_
    have hle : ∀ j, ‖(if A i j then (1 : ℂ) else 0) * v j‖ ≤
        ‖v i‖ / u i * (if A i j then u j else 0) := by
      intro j
      split_ifs
      · simpa using hi' j
      · simp
    refine (Finset.sum_le_sum fun j _ => hle j).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (h i) (div_nonneg hvi.le (hu i).le)).trans (le_of_eq ?_)
    have := (hu i).ne'
    field_simp
  have hμr : ‖μ‖ ≤ r := le_of_mul_le_mul_right hb hvi
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hμr

lemma rho_H23_le {r : ℝ} (h1 : 1.5213 < r) (h3 : r ^ 3 = r + 2) :
    H23.rho ≤ ENNReal.ofReal r := by
  have : Nonempty H23.D := ⟨(0 : Fin 5)⟩
  have hr : 0 < r := by linarith
  refine spectralRadius_le (fun f e : H23.D => H23.head f = H23.tail e ∧ e ≠ H23.inv f) r
    (![r ^ 2, r ^ 2, r, r, 2] : Fin 5 → ℝ) ?_ ?_
  · intro i
    change Fin 5 at i
    fin_cases i <;> simp <;> positivity
  · intro i
    change Fin 5 at i
    change ∑ j : Fin 5, _ ≤ _
    fin_cases i <;> simp [Fin.sum_univ_five, H23, Graph.head] <;> nlinarith

lemma H23_mem : H23 ∈ Graph.sameDegrees H23 := by
  refine ⟨⟨⟨(0 : Fin 2)⟩, ?_⟩, fun d => rfl⟩
  intro u v
  have h : ∀ u v : Fin 2, u = v ∨ ∃ e : Fin 5, H23.tail e = u ∧ H23.head e = v := by decide
  rcases h u v with h | h
  · exact h ▸ Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h

lemma H23_deg : ∀ v : Fin 2, H23.deg v = if v = 0 then 2 else 3 := by decide

lemma H23_count (d : ℕ) : (univ.filter fun v : H23.V => H23.deg v = d).card =
    (if d = 2 then 1 else 0) + (if d = 3 then 1 else 0) := by
  change (univ.filter fun v : Fin 2 => H23.deg v = d).card = _
  simp only [H23_deg, Finset.card_filter, Fin.sum_univ_two]
  simp [eq_comm]

theorem solution : Statement := by
  obtain ⟨r, h1, h2, h3⟩ := exists_root
  refine ⟨⟨H23, H23_mem, rfl⟩, ?_⟩
  rintro _ ⟨G, ⟨hconn, hdeg0⟩, rfl⟩
  refine (rho_H23_le h1 h3).trans ?_
  have hV : Fintype.card H23.V = 2 := rfl
  have hdeg : ∀ d : ℕ, (univ.filter fun v : G.V => G.deg v = d).card * 2 =
      ((if d = 2 then 1 else 0) + (if d = 3 then 1 else 0)) * Fintype.card G.V := by
    intro d
    have h := hdeg0 d
    rw [H23_count, hV] at h
    exact h
  have hd : ∀ v, G.deg v = 2 ∨ G.deg v = 3 := by
    intro v
    by_contra hc
    push Not at hc
    have := hdeg (G.deg v)
    rw [ite_eq_right hc.1, ite_eq_right hc.2] at this
    have hpos : 0 < (univ.filter fun w : G.V => G.deg w = G.deg v).card :=
      Finset.card_pos.2 ⟨v, by simp⟩
    omega
  apply G.rho_ge h1 h2 h3 hconn.1 hd
  have e2 := hdeg 2
  have e3 := hdeg 3
  rw [ite_eq_left rfl, ite_eq_right (by norm_num)] at e2
  rw [ite_eq_right (by norm_num), ite_eq_left rfl] at e3
  rw [Finset.sum_boole, Finset.sum_boole]
  congr 1
  omega

end Swarm
