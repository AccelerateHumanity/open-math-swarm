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

/-- A point is spanning if every node has positive total in- plus out-value
(Definition 3 of the paper). -/
def IsSpanning (n : ℕ) (x : Arc n → ℝ) : Prop :=
  ∀ v : Fin n, 0 < ∑ a ∈ inArcs n {v}, x a + ∑ a ∈ outArcs n {v}, x a

/-- Second concluding conjecture of arXiv:2405.13773 (Bernardelli, Vercesi, Gualandi, Mastrolilli,
Gambardella, "Lower bounds for the integrality gap of the bi-directed cut formulation of the
Steiner Tree Problem", Section 6; also Section 4.2.2 and Appendix A.2): for `n > t ≥ 2` and
`m ≥ 2`, every spanning vertex `x` of `P_CM(n,t)` with all `x_ij ∈ {0, 1/m}` has in-degree
exactly one (exactly one entering arc in the support of `x`) at every Steiner node. -/
def Statement : Prop :=
  ∀ n t m : ℕ, 2 ≤ t → t < n → 2 ≤ m →
    ∀ x ∈ Set.extremePoints ℝ (PCM n t), IsSpanning n x →
      (∀ a, x a = 0 ∨ x a = 1 / (m : ℝ)) →
      ∀ v : Fin n, t ≤ v.val → ((inArcs n {v}).filter (fun a => x a ≠ 0)).card = 1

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

theorem solution : ¬ Statement := by
  intro h
  have hx : x0 ∈ Set.extremePoints ℝ (PCM 6 5) := by
    rw [mem_extremePoints]
    refine ⟨x0_mem, fun y hy z hz hseg => ?_⟩
    obtain ⟨a, b, ha, hb, hab, hxyz⟩ := hseg
    have hc : ∀ e, a * y e + b * z e = x0 e := fun e => by
      have := congrFun hxyz e; simpa using this
    refine ⟨left_eq ha hb hab hy hz hc, left_eq hb ha (by linarith) hz hy (fun e => by linarith [hc e])⟩
  have := h 6 5 2 (by norm_num) (by norm_num) (le_refl 2) x0 hx x0_span x0_vals 5 (by decide)
  rw [x0_bad] at this
  exact absurd this (by norm_num)

end Swarm
