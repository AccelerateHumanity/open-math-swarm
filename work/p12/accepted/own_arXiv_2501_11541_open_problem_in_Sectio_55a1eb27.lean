import Mathlib

namespace Swarm

open Finset Filter Topology

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `d_{σ,α}(v)`: the number of edges at the vertex `v` that receive the colour `α` in the (not
necessarily proper) `k`-edge-colouring `σ`, counted through the neighbours `u` of `v`. -/
def colorDegree {k : ℕ} (σ : G.EdgeLabeling (Fin k)) (v : V) (α : Fin k) : ℕ :=
  (univ.filter fun u : V => ∃ h : G.Adj v u, σ ⟨s(v, u), h⟩ = α).card

/-- The potential `ψ(σ) = ∑_v ∑_α binom(d_{σ,α}(v), 2)`. -/
def potential {k : ℕ} (σ : G.EdgeLabeling (Fin k)) : ℕ :=
  ∑ v : V, ∑ α : Fin k, (colorDegree σ v α).choose 2

/-- An edge-colouring is proper if distinct edges sharing a vertex get different colours. -/
def IsProper {k : ℕ} (σ : G.EdgeLabeling (Fin k)) : Prop :=
  ∀ e f : G.edgeSet, G.lineGraph.Adj e f → σ e ≠ σ f

/-- `τ` is an allowed move of the mild hill-climbing walk from `σ`: it differs from `σ` on
exactly one edge and its potential is not larger. -/
def IsMove {k : ℕ} (σ τ : G.EdgeLabeling (Fin k)) : Prop :=
  (∃! e : G.edgeSet, τ e ≠ σ e) ∧ potential τ ≤ potential σ

open scoped Classical in
/-- The transition matrix of the mild hill-climbing random walk on `k`-edge-colourings.
The walk stops at a proper colouring; from a non-proper colouring `σ` it goes to a uniformly random
allowed move of `σ` (and stays where it is should there be no allowed move). -/
noncomputable def transition (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    Matrix (G.EdgeLabeling (Fin k)) (G.EdgeLabeling (Fin k)) ℝ := fun σ τ =>
  if IsProper σ ∨ ¬ ∃ ρ, IsMove σ ρ then (if τ = σ then 1 else 0)
  else if IsMove σ τ then ((univ.filter fun ρ => IsMove σ ρ).card : ℝ)⁻¹ else 0

open scoped Classical in
/-- The probability that the walk started at `σ` has reached a proper colouring within `t` steps
(proper colourings are absorbing, so this is the probability of being at one at time `t`). -/
noncomputable def probProper {k : ℕ} (σ : G.EdgeLabeling (Fin k)) (t : ℕ) : ℝ :=
  ∑ τ ∈ univ.filter (fun τ : G.EdgeLabeling (Fin k) => IsProper τ), (transition G k ^ t) σ τ

/-- `G` is of Class I: its chromatic index (the chromatic number of its line graph) equals its
maximum degree. -/
def IsClassOne (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.lineGraph.chromaticNumber = G.maxDegree

/-- The positive answer to the open problem on Class I graphs of De Meyer, Kardoš, Lagoutte and
Perarnau, "An algorithmic Vizing's theorem" (arXiv:2501.11541, remark after Theorem 1.1 and
Section 3, "Class I graphs"): for every finite Class I graph `G` with maximum degree `Δ`, the mild
hill-climbing walk on `Δ`-edge-colourings, started at an arbitrary `Δ`-edge-colouring, almost surely
reaches a proper `Δ`-edge-colouring, i.e. the probability of having reached one within `t` steps
tends to `1` as `t → ∞`. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsClassOne G → ∀ σ : G.EdgeLabeling (Fin G.maxDegree),
      Tendsto (fun t : ℕ => probProper σ t) atTop (𝓝 1)

/-- A set of colourings closed under allowed moves and without proper colourings is never left. -/
lemma probProper_eq_zero {k : ℕ} (S : Set (G.EdgeLabeling (Fin k)))
    (hS : ∀ σ ∈ S, ∀ τ, IsMove σ τ → τ ∈ S) (hP : ∀ σ ∈ S, ¬ IsProper σ)
    (σ : G.EdgeLabeling (Fin k)) (hσ : σ ∈ S) (t : ℕ) : probProper σ t = 0 := by
  classical
  have key : ∀ t : ℕ, ∀ τ, τ ∉ S → (transition G k ^ t) σ τ = 0 := by
    intro t
    induction t with
    | zero =>
      intro τ hτ
      have : σ ≠ τ := fun h => hτ (h ▸ hσ)
      simp [this]
    | succ t ih =>
      intro τ hτ
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun ρ _ => ?_
      by_cases hρ : ρ ∈ S
      · have h1 : τ ≠ ρ := fun h => hτ (h ▸ hρ)
        have h2 : ¬ IsMove ρ τ := fun h => hτ (hS ρ hρ τ h)
        have : transition G k ρ τ = 0 := by
          unfold transition
          simp [h1, h2]
        rw [this, mul_zero]
      · rw [ih ρ hρ, zero_mul]
  unfold probProper
  refine Finset.sum_eq_zero fun τ hτ => key t τ fun h => hP τ h ?_
  simpa using hτ

/-- Adjacency of the counterexample: the triangle `0 1 2`, the path `6 3 4 5 7` and the three edges
`03`, `14`, `25`. -/
def adjB (u v : Fin 8) : Bool :=
  (u, v) ∈ [((0 : Fin 8), (1 : Fin 8)), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5), (3, 6), (3, 4),
    (4, 5), (5, 7)]

/-- The counterexample graph, on 8 vertices with 10 edges. -/
def H : SimpleGraph (Fin 8) where
  Adj u v := (adjB u v || adjB v u) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel H.Adj := fun u v => inferInstanceAs (Decidable ((adjB u v || adjB v u) = true))

/-- Colour (as a function of the endpoints) of the edges in the trapped colouring in which both
triangle edges at the vertex `i` have colour `a`, and the third one has the colour `1 - a`. -/
def trapFun (i : Fin 3) (a : Fin 2) (u v : Fin 8) : Fin 3 :=
  if u.val < 3 ∧ v.val < 3 then
    (if u.val = i.val ∨ v.val = i.val then a.castSucc else (1 - a).castSucc)
  else if u.val < 3 ∨ v.val < 3 then 2
  else if u.val + v.val = 9 then 0
  else if (u.val = 3 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 3) then 1
  else if u.val = 7 ∨ v.val = 7 then 1 else 0

lemma trapFun_symm : ∀ i a u v, trapFun i a u v = trapFun i a v u := by decide +kernel

/-- The six trapped colourings: vertex `i` of the triangle sees colour `a` on both triangle edges. -/
def trapE (i : Fin 3) (a : Fin 2) (e : H.edgeSet) : Fin 3 :=
  Sym2.lift ⟨trapFun i a, trapFun_symm i a⟩ e.1

/-- The six trapped colourings, as edge labelings. -/
def trap (i : Fin 3) (a : Fin 2) : H.EdgeLabeling (Fin 3) := trapE i a

/-- Recolour one edge. -/
def recolor (σ : H.edgeSet → Fin 3) (e : H.edgeSet) (c : Fin 3) (f : H.edgeSet) : Fin 3 :=
  if f = e then c else σ f

lemma trap_closed : ∀ (i : Fin 3) (a : Fin 2) (e : H.edgeSet) (c : Fin 3),
    potential (G := H) (k := 3) (recolor (trapE i a) e c) ≤
        potential (G := H) (k := 3) (trapE i a) →
      ∃ (j : Fin 3) (b : Fin 2), ∀ f : H.edgeSet, recolor (trapE i a) e c f = trapE j b f := by
  decide +kernel

lemma trap_not_proper : ∀ (i : Fin 3) (a : Fin 2), ∃ e f : H.edgeSet,
    (e ≠ f ∧ ∃ v, v ∈ (e : Sym2 (Fin 8)) ∧ v ∈ (f : Sym2 (Fin 8))) ∧ trapE i a e = trapE i a f := by
  decide +kernel

/-- A proper 3-edge-colouring of `H`. -/
def goodFun (u v : Fin 8) : Fin 3 :=
  if (min u v, max u v) ∈ [((0 : Fin 8), (1 : Fin 8)), (2, 5), (3, 4)] then 2
  else if (min u v, max u v) ∈ [((1 : Fin 8), (2 : Fin 8)), (0, 3), (4, 5)] then 0 else 1

lemma good_symm : ∀ u v, goodFun u v = goodFun v u := by decide +kernel

lemma good_proper : ∀ e f : H.edgeSet,
    (e ≠ f ∧ ∃ v, v ∈ (e : Sym2 (Fin 8)) ∧ v ∈ (f : Sym2 (Fin 8))) →
      Sym2.lift ⟨goodFun, good_symm⟩ e.1 ≠ Sym2.lift ⟨goodFun, good_symm⟩ f.1 := by
  decide +kernel

lemma maxDegree_H : H.maxDegree = 3 := by decide +kernel

lemma classOne_H : IsClassOne H := by
  unfold IsClassOne
  rw [maxDegree_H]
  apply le_antisymm
  · have C : H.lineGraph.Coloring (Fin 3) :=
      SimpleGraph.Coloring.mk (fun e => Sym2.lift ⟨goodFun, good_symm⟩ e.1) (by
        intro e f h
        exact good_proper e f (SimpleGraph.lineGraph_adj_iff_exists.1 h))
    have := C.colorable.chromaticNumber_le
    simpa using this
  · let q : Fin 3 → H.edgeSet := ![⟨s(0, 1), by decide⟩, ⟨s(0, 2), by decide⟩, ⟨s(1, 2), by decide⟩]
    have hq : ∀ i j : Fin 3, i ≠ j →
        (q i ≠ q j ∧ ∃ v, v ∈ (q i : Sym2 (Fin 8)) ∧ v ∈ (q j : Sym2 (Fin 8))) := by
      decide +kernel
    refine le_iInf₂ fun n hn => ?_
    obtain ⟨C⟩ := hn
    have hinj : Function.Injective fun i => C (q i) := by
      intro i j hij
      by_contra hne
      exact C.valid (SimpleGraph.lineGraph_adj_iff_exists.2 (hq i j hne)) hij
    simpa using Fintype.card_le_of_injective _ hinj

lemma not_tendsto (k : ℕ) (hk : k = 3) :
    ∃ σ : H.EdgeLabeling (Fin k), ¬ Tendsto (fun t : ℕ => probProper σ t) atTop (𝓝 1) := by
  subst hk
  refine ⟨trap 0 0, fun h => ?_⟩
  have h0 : (fun t : ℕ => probProper (trap 0 0) t) = fun _ => (0 : ℝ) := by
    funext t
    refine probProper_eq_zero {σ | ∃ i a, σ = trap i a} ?_ ?_ _ ⟨0, 0, rfl⟩ t
    · rintro _ ⟨i, a, rfl⟩ τ ⟨⟨e, -, he⟩, hle⟩
      have hτ : τ = recolor (trapE i a) e (τ e) := by
        funext f
        by_cases hf : f = e
        · subst hf
          exact (ite_eq_left rfl).symm
        · refine Eq.trans ?_ (ite_eq_right hf).symm
          by_contra hne
          exact hf (he f hne)
      rw [hτ] at hle
      obtain ⟨j, b, hj⟩ := trap_closed i a e (τ e) hle
      exact ⟨j, b, hτ.trans (funext hj)⟩
    · rintro _ ⟨i, a, rfl⟩ hp
      obtain ⟨e, f, hef, heq⟩ := trap_not_proper i a
      exact hp e f (SimpleGraph.lineGraph_adj_iff_exists.2 hef) heq
  rw [h0] at h
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)

/-- The answer to the open problem is negative. -/
theorem solution : ¬ Statement := by
  intro h
  obtain ⟨σ, hσ⟩ := not_tendsto H.maxDegree maxDegree_H
  exact hσ (h (Fin 8) H classOne_H σ)

end Swarm
