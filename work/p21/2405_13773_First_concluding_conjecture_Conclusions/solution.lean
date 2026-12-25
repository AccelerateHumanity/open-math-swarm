import Mathlib

open Finset

namespace Swarm

/-- Arcs of the complete digraph on the node set `Fin n`: ordered pairs of distinct nodes.
Node `i : Fin n` stands for node `i+1` of the paper, so the root `r = 1` is `0` and the
terminals `T = {1,…,t}` are the nodes `i` with `i.val < t`. -/
abbrev Arc (n : ℕ) := {p : Fin n × Fin n // p.1 ≠ p.2}

/-- `δ⁻(W)`: the arcs entering the node set `W`. -/
def inArcs (n : ℕ) (W : Finset (Fin n)) : Finset (Arc n) :=
  univ.filter (fun a => a.1.1 ∉ W ∧ a.1.2 ∈ W)

/-- `δ⁺(W)`: the arcs leaving the node set `W`. -/
def outArcs (n : ℕ) (W : Finset (Fin n)) : Finset (Arc n) :=
  univ.filter (fun a => a.1.1 ∈ W ∧ a.1.2 ∉ W)

/-- The Complete Metric polytope `P_CM(n,t)` of Bernardelli–Vercesi–Gualandi–Mastrolilli–Gambardella,
(15a)–(15e): `x ∈ [0,1]^A`, `x(δ⁻(W)) ≥ 1` for all `W ⊆ V \ {r}` meeting `T`, `x(δ⁻(r)) = 0`,
`x(δ⁻(v)) ≤ 1` for `v ≠ r`, and `2 x(δ⁻(v)) ≤ x(δ⁺(v))` for every Steiner node `v ∉ T`. -/
def PCM (n t : ℕ) : Set (Arc n → ℝ) :=
  {x | (∀ a, 0 ≤ x a ∧ x a ≤ 1) ∧
    (∀ W : Finset (Fin n), (∀ v ∈ W, v.val ≠ 0) → (∃ v ∈ W, v.val < t) →
        1 ≤ ∑ a ∈ inArcs n W, x a) ∧
    (∀ v : Fin n, v.val = 0 → ∑ a ∈ inArcs n {v}, x a = 0) ∧
    (∀ v : Fin n, v.val ≠ 0 → ∑ a ∈ inArcs n {v}, x a ≤ 1) ∧
    (∀ v : Fin n, t ≤ v.val →
        2 * ∑ a ∈ inArcs n {v}, x a ≤ ∑ a ∈ outArcs n {v}, x a)}

/-- The cost `∑_{(i,j) ∈ A} c_ij x_ij` of a point `x` for a cost function `c` on node pairs. -/
def cost (n : ℕ) (c : Fin n → Fin n → ℝ) (x : Arc n → ℝ) : ℝ := ∑ a, c a.1.1 a.1.2 * x a

/-- A symmetric `{1,2}`-cost: `c_ij = c_ji` and `c_ij ∈ {1,2}` for all distinct `i, j`
(such costs are automatically metric). -/
def IsOneTwoCost (n : ℕ) (c : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, c i j = c j i) ∧ ∀ i j, i ≠ j → (c i j = 1 ∨ c i j = 2)

/-- First concluding conjecture of arXiv:2405.13773 (Bernardelli, Vercesi, Gualandi, Mastrolilli,
Gambardella, "Lower bounds for the integrality gap of the bi-directed cut formulation of the
Steiner Tree Problem", Section 6): for all `n > t ≥ 2`, every vertex `x` of `P_CM(n,t)` is an
optimal solution of `min c^T y` over `P_CM(n,t)` for some symmetric cost `c` with all
`c_ij ∈ {1,2}`. -/
def Statement : Prop :=
  ∀ n t : ℕ, 2 ≤ t → t < n →
    ∀ x ∈ Set.extremePoints ℝ (PCM n t),
      ∃ c : Fin n → Fin n → ℝ, IsOneTwoCost n c ∧ ∀ y ∈ PCM n t, cost n c x ≤ cost n c y

/-! ## The counterexample: `n = 6`, `t = 5`, value `1/2` on ten arcs; Steiner node `5` has
in-degree `2`. -/

/-- Support of the counterexample. -/
def S : Finset (Fin 6 × Fin 6) :=
  {(0,1), (0,5), (1,4), (2,3), (3,5), (4,2), (5,1), (5,2), (5,3), (5,4)}

/-- The counterexample point. -/
noncomputable def x0 : Arc 6 → ℝ := fun a => if a.1 ∈ S then 1 / 2 else 0

lemma sum_x0 (s : Finset (Arc 6)) :
    ∑ a ∈ s, x0 a = ((s.filter (fun a => a.1 ∈ S)).card : ℝ) / 2 := by
  unfold x0
  rw [Finset.sum_ite]
  simp
  ring

lemma cut_card : ∀ W : Finset (Fin 6), (∀ v ∈ W, v.val ≠ 0) → (∃ v ∈ W, v.val < 5) →
    2 ≤ ((inArcs 6 W).filter (fun a => a.1 ∈ S)).card := by decide

lemma in_card : ∀ v : Fin 6, v.val ≠ 0 → ((inArcs 6 {v}).filter (fun a => a.1 ∈ S)).card ≤ 2 := by
  decide

lemma root_card : ∀ v : Fin 6, v.val = 0 → ((inArcs 6 {v}).filter (fun a => a.1 ∈ S)).card = 0 := by
  decide

lemma steiner_card : ∀ v : Fin 6, 5 ≤ v.val →
    2 * ((inArcs 6 {v}).filter (fun a => a.1 ∈ S)).card ≤
      ((outArcs 6 {v}).filter (fun a => a.1 ∈ S)).card := by
  decide

lemma span_card : ∀ v : Fin 6, 0 < ((inArcs 6 {v}).filter (fun a => a.1 ∈ S)).card +
      ((outArcs 6 {v}).filter (fun a => a.1 ∈ S)).card := by
  decide

lemma x0_mem : x0 ∈ PCM 6 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a; unfold x0; split_ifs <;> norm_num
  · intro W h1 h2
    rw [sum_x0]
    have := cut_card W h1 h2
    have : (2:ℝ) ≤ ((inArcs 6 W).filter (fun a => a.1 ∈ S)).card := by exact_mod_cast this
    linarith
  · intro v hv
    rw [sum_x0, root_card v hv]; simp
  · intro v hv
    rw [sum_x0]
    have := in_card v hv
    have : (((inArcs 6 {v}).filter (fun a => a.1 ∈ S)).card : ℝ) ≤ 2 := by exact_mod_cast this
    linarith
  · intro v hv
    rw [sum_x0, sum_x0]
    have := steiner_card v hv
    have : 2 * (((inArcs 6 {v}).filter (fun a => a.1 ∈ S)).card : ℝ) ≤
        ((outArcs 6 {v}).filter (fun a => a.1 ∈ S)).card := by exact_mod_cast this
    linarith

lemma x0_span : IsSpanning 6 x0 := by
  intro v
  rw [sum_x0, sum_x0]
  have := span_card v
  have : (0:ℝ) < ((inArcs 6 {v}).filter (fun a => a.1 ∈ S)).card +
      ((outArcs 6 {v}).filter (fun a => a.1 ∈ S)).card := by exact_mod_cast this
  linarith

lemma x0_vals : ∀ a, x0 a = 0 ∨ x0 a = 1 / ((2:ℕ) : ℝ) := by
  intro a; unfold x0; split_ifs <;> norm_num

lemma x0_bad : ((inArcs 6 {(5 : Fin 6)}).filter (fun a => x0 a ≠ 0)).card = 2 := by
  have : (inArcs 6 {(5 : Fin 6)}).filter (fun a => x0 a ≠ 0) =
      (inArcs 6 {(5 : Fin 6)}).filter (fun a => a.1 ∈ S) := by
    apply Finset.filter_congr
    intro a _
    unfold x0; split_ifs with h <;> simp [h]
  rw [this]; decide

/-! ### Extremality -/

lemma conv_eq {a b p q c : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hp : c ≤ p) (hq : c ≤ q) (h : a * p + b * q = c) : p = c := by
  have h1 : 0 ≤ b * (q - c) := mul_nonneg hb.le (by linarith)
  have h2 : a * (p - c) + b * (q - c) = 0 := by linear_combination h - c * hab
  have h3 : a * (p - c) ≤ 0 := by linarith
  have h4 : p - c ≤ 0 := by
    by_contra hc; push Not at hc; have := mul_pos ha hc; linarith
  linarith

lemma comb_sum {a b : ℝ} {y z : Arc 6 → ℝ} (hc : ∀ e, a * y e + b * z e = x0 e)
    (s : Finset (Arc 6)) :
    a * ∑ e ∈ s, y e + b * ∑ e ∈ s, z e = ∑ e ∈ s, x0 e := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun e _ => hc e)

lemma sum_supp {y : Arc 6 → ℝ} (hy : ∀ e : Arc 6, e.1 ∉ S → y e = 0) (s : Finset (Arc 6)) :
    ∑ e ∈ s, y e = ∑ e ∈ s.filter (fun a => a.1 ∈ S), y e := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  split_ifs with h
  · rfl
  · exact hy e h

/-- The ten arcs of the support. -/
def a01 : Arc 6 := ⟨(0, 1), by decide⟩
def a05 : Arc 6 := ⟨(0, 5), by decide⟩
def a14 : Arc 6 := ⟨(1, 4), by decide⟩
def a23 : Arc 6 := ⟨(2, 3), by decide⟩
def a35 : Arc 6 := ⟨(3, 5), by decide⟩
def a42 : Arc 6 := ⟨(4, 2), by decide⟩
def a51 : Arc 6 := ⟨(5, 1), by decide⟩
def a52 : Arc 6 := ⟨(5, 2), by decide⟩
def a53 : Arc 6 := ⟨(5, 3), by decide⟩
def a54 : Arc 6 := ⟨(5, 4), by decide⟩

lemma supp_cases : ∀ p : Fin 6 × Fin 6, p ∈ S →
    p = (0, 1) ∨ p = (0, 5) ∨ p = (1, 4) ∨ p = (2, 3) ∨ p = (3, 5) ∨ p = (4, 2) ∨
    p = (5, 1) ∨ p = (5, 2) ∨ p = (5, 3) ∨ p = (5, 4) := by decide

lemma pair_sum {y : Arc 6 → ℝ} (hy : ∀ e : Arc 6, e.1 ∉ S → y e = 0) (W : Finset (Fin 6))
    (e1 e2 : Arc 6) (hW : (inArcs 6 W).filter (fun a => a.1 ∈ S) = {e1, e2}) (hne : e1 ≠ e2) :
    ∑ e ∈ inArcs 6 W, y e = y e1 + y e2 := by
  rw [sum_supp hy, hW, Finset.sum_pair hne]

lemma left_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) {y z : Arc 6 → ℝ}
    (hy : y ∈ PCM 6 5) (hz : z ∈ PCM 6 5) (hc : ∀ e, a * y e + b * z e = x0 e) : y = x0 := by
  obtain ⟨yb, ycut, -, yin, yst⟩ := hy
  obtain ⟨zb, zcut, -, zin, zst⟩ := hz
  -- zero coordinates
  have h0 : ∀ e : Arc 6, e.1 ∉ S → y e = 0 := by
    intro e he
    have hx : x0 e = 0 := by unfold x0; simp [he]
    exact conv_eq ha hb hab (yb e).1 (zb e).1 (by rw [hc e, hx])
  -- tight cut constraints
  have tcut : ∀ W : Finset (Fin 6), (∀ v ∈ W, v.val ≠ 0) → (∃ v ∈ W, v.val < 5) →
      ∑ e ∈ inArcs 6 W, x0 e = 1 → ∑ e ∈ inArcs 6 W, y e = 1 := by
    intro W h1 h2 hx
    exact conv_eq ha hb hab (ycut W h1 h2) (zcut W h1 h2) (by rw [comb_sum hc, hx])
  have tin : ∀ v : Fin 6, v.val ≠ 0 → ∑ e ∈ inArcs 6 {v}, x0 e = 1 →
      ∑ e ∈ inArcs 6 {v}, y e = 1 := by
    intro v hv hx
    have := conv_eq (c := -1) ha hb hab (neg_le_neg (yin v hv)) (neg_le_neg (zin v hv))
      (by linear_combination -(comb_sum hc (inArcs 6 {v})) - hx)
    linarith
  have tst : ∑ e ∈ outArcs 6 {(5 : Fin 6)}, y e - 2 * ∑ e ∈ inArcs 6 {(5 : Fin 6)}, y e = 0 := by
    have hx : ∑ e ∈ outArcs 6 {(5 : Fin 6)}, x0 e - 2 * ∑ e ∈ inArcs 6 {(5 : Fin 6)}, x0 e = 0 := by
      rw [sum_x0, sum_x0]
      have h1 : ((outArcs 6 {(5 : Fin 6)}).filter (fun a => a.1 ∈ S)).card = 4 := by decide
      have h2 : ((inArcs 6 {(5 : Fin 6)}).filter (fun a => a.1 ∈ S)).card = 2 := by decide
      rw [h1, h2]; norm_num
    refine conv_eq (c := 0)
      (q := ∑ e ∈ outArcs 6 {(5 : Fin 6)}, z e - 2 * ∑ e ∈ inArcs 6 {(5 : Fin 6)}, z e) ha hb hab (by linarith [yst 5 (by decide)]) (by linarith [zst 5 (by decide)]) ?_
    linear_combination comb_sum hc (outArcs 6 {(5 : Fin 6)}) -
      2 * comb_sum hc (inArcs 6 {(5 : Fin 6)}) + hx
  have q0 := tcut {1} (by decide) (by decide) (by rw [sum_x0]; norm_num [show ((inArcs 6 {1}).filter (fun a => a.1 ∈ S)).card = 2 by decide])
  rw [pair_sum h0 {1} a01 a51 (by decide) (by decide)] at q0
  have q1 := tcut {2} (by decide) (by decide) (by rw [sum_x0]; norm_num [show ((inArcs 6 {2}).filter (fun a => a.1 ∈ S)).card = 2 by decide])
  rw [pair_sum h0 {2} a42 a52 (by decide) (by decide)] at q1
  have q2 := tcut {3} (by decide) (by decide) (by rw [sum_x0]; norm_num [show ((inArcs 6 {3}).filter (fun a => a.1 ∈ S)).card = 2 by decide])
  rw [pair_sum h0 {3} a23 a53 (by decide) (by decide)] at q2
  have q3 := tcut {4} (by decide) (by decide) (by rw [sum_x0]; norm_num [show ((inArcs 6 {4}).filter (fun a => a.1 ∈ S)).card = 2 by decide])
  rw [pair_sum h0 {4} a14 a54 (by decide) (by decide)] at q3
  have q4 := tcut {3,5} (by decide) (by decide) (by rw [sum_x0]; norm_num [show ((inArcs 6 {3,5}).filter (fun a => a.1 ∈ S)).card = 2 by decide])
  rw [pair_sum h0 {3,5} a05 a23 (by decide) (by decide)] at q4
  have q5 := tcut {2,3,5} (by decide) (by decide) (by rw [sum_x0]; norm_num [show ((inArcs 6 {2,3,5}).filter (fun a => a.1 ∈ S)).card = 2 by decide])
  rw [pair_sum h0 {2,3,5} a05 a42 (by decide) (by decide)] at q5
  have q6 := tcut {2,3,4,5} (by decide) (by decide) (by rw [sum_x0]; norm_num [show ((inArcs 6 {2,3,4,5}).filter (fun a => a.1 ∈ S)).card = 2 by decide])
  rw [pair_sum h0 {2,3,4,5} a05 a14 (by decide) (by decide)] at q6
  have q7 := tcut {1,2,3,4,5} (by decide) (by decide) (by rw [sum_x0]; norm_num [show ((inArcs 6 {1,2,3,4,5}).filter (fun a => a.1 ∈ S)).card = 2 by decide])
  rw [pair_sum h0 {1,2,3,4,5} a01 a05 (by decide) (by decide)] at q7
  have q8 := tin 5 (by decide) (by rw [sum_x0]; norm_num [show ((inArcs 6 {5}).filter (fun a => a.1 ∈ S)).card = 2 by decide])
  rw [pair_sum h0 {5} a05 a35 (by decide) (by decide)] at q8
  rw [sum_supp h0 (outArcs 6 {(5 : Fin 6)}), sum_supp h0 (inArcs 6 {(5 : Fin 6)}),
    show (outArcs 6 {(5 : Fin 6)}).filter (fun a => a.1 ∈ S) = {a51, a52, a53, a54} by decide,
    show (inArcs 6 {(5 : Fin 6)}).filter (fun a => a.1 ∈ S) = {a05, a35} by decide] at tst
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    Finset.sum_pair (by decide)] at tst
  funext e
  by_cases he : e.1 ∈ S
  · have hx : x0 e = 1 / 2 := by unfold x0; simp [he]
    rw [hx]
    rcases supp_cases e.1 he with h | h | h | h | h | h | h | h | h | h
    · rw [show e = a01 from Subtype.ext h]; linarith
    · rw [show e = a05 from Subtype.ext h]; linarith
    · rw [show e = a14 from Subtype.ext h]; linarith
    · rw [show e = a23 from Subtype.ext h]; linarith
    · rw [show e = a35 from Subtype.ext h]; linarith
    · rw [show e = a42 from Subtype.ext h]; linarith
    · rw [show e = a51 from Subtype.ext h]; linarith
    · rw [show e = a52 from Subtype.ext h]; linarith
    · rw [show e = a53 from Subtype.ext h]; linarith
    · rw [show e = a54 from Subtype.ext h]; linarith
  · have hx : x0 e = 0 := by unfold x0; simp [he]
    rw [hx, h0 e he]


/-! ### The cheaper feasible point: delete the arc `(3,5)`. -/

/-- Support of `x0` without the arc `(3,5)`. -/
def S2 : Finset (Fin 6 × Fin 6) :=
  {(0,1), (0,5), (1,4), (2,3), (4,2), (5,1), (5,2), (5,3), (5,4)}

/-- `x0` with the arc `(3,5)` set to zero. -/
noncomputable def y0 : Arc 6 → ℝ := fun a => if a.1 ∈ S2 then 1 / 2 else 0

lemma sum_y0 (s : Finset (Arc 6)) :
    ∑ a ∈ s, y0 a = ((s.filter (fun a => a.1 ∈ S2)).card : ℝ) / 2 := by
  unfold y0
  rw [Finset.sum_ite]
  simp
  ring

lemma cut_card2 : ∀ W : Finset (Fin 6), (∀ v ∈ W, v.val ≠ 0) → (∃ v ∈ W, v.val < 5) →
    2 ≤ ((inArcs 6 W).filter (fun a => a.1 ∈ S2)).card := by decide

lemma in_card2 : ∀ v : Fin 6, v.val ≠ 0 → ((inArcs 6 {v}).filter (fun a => a.1 ∈ S2)).card ≤ 2 := by
  decide

lemma root_card2 : ∀ v : Fin 6, v.val = 0 → ((inArcs 6 {v}).filter (fun a => a.1 ∈ S2)).card = 0 := by
  decide

lemma steiner_card2 : ∀ v : Fin 6, 5 ≤ v.val →
    2 * ((inArcs 6 {v}).filter (fun a => a.1 ∈ S2)).card ≤
      ((outArcs 6 {v}).filter (fun a => a.1 ∈ S2)).card := by
  decide

lemma y0_mem : y0 ∈ PCM 6 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a; unfold y0; split_ifs <;> norm_num
  · intro W h1 h2
    rw [sum_y0]
    have := cut_card2 W h1 h2
    have : (2:ℝ) ≤ ((inArcs 6 W).filter (fun a => a.1 ∈ S2)).card := by exact_mod_cast this
    linarith
  · intro v hv
    rw [sum_y0, root_card2 v hv]; simp
  · intro v hv
    rw [sum_y0]
    have := in_card2 v hv
    have : (((inArcs 6 {v}).filter (fun a => a.1 ∈ S2)).card : ℝ) ≤ 2 := by exact_mod_cast this
    linarith
  · intro v hv
    rw [sum_y0, sum_y0]
    have := steiner_card2 v hv
    have : 2 * (((inArcs 6 {v}).filter (fun a => a.1 ∈ S2)).card : ℝ) ≤
        ((outArcs 6 {v}).filter (fun a => a.1 ∈ S2)).card := by exact_mod_cast this
    linarith

lemma diff_x0_y0 (a : Arc 6) : x0 a - y0 a = if a = a35 then 1 / 2 else 0 := by
  by_cases h : a = a35
  · subst h; simp [x0, y0, a35, S, S2]
  · have h' : a.1 ≠ (3, 5) := fun h'' => h (Subtype.ext h'')
    have : (a.1 ∈ S) ↔ (a.1 ∈ S2) := by
      constructor
      · intro hS; rcases supp_cases a.1 hS with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1 <;>
          first | exact absurd h1 h' | (rw [h1]; decide)
      · intro hS; unfold S2 at hS; unfold S
        simp only [Finset.mem_insert, Finset.mem_singleton] at hS ⊢; tauto
    simp only [x0, y0, if_neg h]
    by_cases hS : a.1 ∈ S
    · rw [if_pos hS, if_pos (this.1 hS)]; ring
    · rw [if_neg hS, if_neg (fun h2 => hS (this.2 h2))]; ring

lemma cost_gap (c : Fin 6 → Fin 6 → ℝ) :
    cost 6 c x0 - cost 6 c y0 = c 3 5 * (1 / 2) := by
  unfold cost
  rw [← Finset.sum_sub_distrib]
  have : ∀ a : Arc 6, c a.1.1 a.1.2 * x0 a - c a.1.1 a.1.2 * y0 a =
      if a = a35 then c 3 5 * (1 / 2) else 0 := by
    intro a
    rw [← mul_sub, diff_x0_y0]
    split_ifs with h
    · subst h; rfl
    · ring
  rw [Finset.sum_congr rfl (fun a _ => this a), Finset.sum_ite_eq']
  simp

theorem x0_extreme : x0 ∈ Set.extremePoints ℝ (PCM 6 5) := by
  rw [mem_extremePoints]
  refine ⟨x0_mem, fun y hy z hz hseg => ?_⟩
  obtain ⟨a, b, ha, hb, hab, hxyz⟩ := hseg
  have hc : ∀ e, a * y e + b * z e = x0 e := fun e => by
    have := congrFun hxyz e; simpa using this
  exact ⟨left_eq ha hb hab hy hz hc, left_eq hb ha (by linarith) hz hy (fun e => by linarith [hc e])⟩

theorem solution : ¬ Statement := by
  intro h
  obtain ⟨c, ⟨-, hc12⟩, hopt⟩ := h 6 5 (by norm_num) (by norm_num) x0 x0_extreme
  have h1 := hopt y0 y0_mem
  have h2 := cost_gap c
  have h3 : 0 < c 3 5 := by
    rcases hc12 3 5 (by decide) with h | h <;> rw [h] <;> norm_num
  linarith

end Swarm
