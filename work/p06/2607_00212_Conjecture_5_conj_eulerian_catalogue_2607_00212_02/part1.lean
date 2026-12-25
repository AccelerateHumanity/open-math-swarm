import Mathlib

namespace Swarm

open Finset

/-- `c` is a strong majority edge-colouring of the finite graph `G` with `k` colours: for every edge
`uv` and every colour `i`, the number of edges `f` with `|{u, v} ∩ f| = 1` (exactly one of `u`, `v`
is an end of `f`, that is, `f` is adjacent to `uv`) that have colour `i` is at most `(d(u) + d(v)) / 2 - 1`.
The colouring is not required to be proper. -/
def IsStrongMajorityEdgeColoring {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (c : G.edgeSet → Fin k) : Prop :=
  ∀ u v : V, G.Adj u v → ∀ i : Fin k,
    (Set.ncard {f : G.edgeSet | ¬(u ∈ (f : Sym2 V) ↔ v ∈ (f : Sym2 V)) ∧ c f = i} : ℚ)
      ≤ ((Set.ncard (G.neighborSet u) : ℚ) + (Set.ncard (G.neighborSet v) : ℚ)) / 2 - 1

/-- `Maj'(G)`: the least number of colours in a strong majority edge-colouring of `G`
(`⊤` if there is no such colouring). -/
noncomputable def strongMajorityIndex {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : ∃ c : G.edgeSet → Fin k, IsStrongMajorityEdgeColoring G c), (k : ℕ∞)

/-- An Eulerian graph: a connected graph in which every vertex has even degree. -/
def IsEulerianGraph {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ v : V, Even (Set.ncard (G.neighborSet v))

/-- Conjecture 5 of S. Antoniuk, M. Prorok and N. Salia, "Strong Majority Edge-Coloring",
arXiv:2607.00212: every (finite, simple) Eulerian graph `G` satisfies `Maj'(G) ≤ 3`. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsEulerianGraph G → strongMajorityIndex G ≤ 3

variable {V : Type}

/-- A closed Euler tour, as the sequence `x 0, x 1, …, x m = x 0` of visited vertices. Edge number
`t` (for `t < m`) joins `x t` to `x (t+1)`; every edge of `G` occurs exactly once. -/
structure Tour (G : SimpleGraph V) (x : ℕ → V) (m : ℕ) : Prop where
  closed : x m = x 0
  adj : ∀ t < m, G.Adj (x t) (x (t + 1))
  inj : ∀ s < m, ∀ t < m, s(x s, x (s + 1)) = s(x t, x (t + 1)) → s = t
  surj : ∀ u v, G.Adj u v → ∃ t < m, s(x t, x (t + 1)) = s(u, v)

/-- the edge preceding time `t` -/
def prv (m t : ℕ) : ℕ := if t = 0 then m - 1 else t - 1
/-- the time following time `t` -/
def nxt (m t : ℕ) : ℕ := if t + 1 = m then 0 else t + 1

lemma Tour.nxt_eq {G : SimpleGraph V} {x m} (T : Tour G x m) (t : ℕ) : x (nxt m t) = x (t + 1) := by
  unfold nxt; split_ifs with h
  · rw [h, T.closed]
  · rfl

/-- excess of colour `i` at the transition at time `t` -/
def tau (m : ℕ) (c : ℕ → ℕ) (i t : ℕ) : ℤ :=
  (if c (prv m t) = i then 1 else 0) + (if c t = i then 1 else 0) - 1

lemma prv_lt {m t : ℕ} (h : t < m) : prv m t < m := by unfold prv; split_ifs <;> omega
lemma nxt_lt {m t : ℕ} (h : t < m) : nxt m t < m := by unfold nxt; split_ifs <;> omega
lemma prv_nxt {m t : ℕ} (h : t < m) : prv m (nxt m t) = t := by
  unfold nxt prv
  by_cases h1 : t + 1 = m
  · simp only [if_pos h1, if_true]; omega
  · simp only [if_neg h1]; rw [if_neg (by omega)]; omega
lemma nxt_prv {m t : ℕ} (h : t < m) : nxt m (prv m t) = t := by
  unfold nxt prv
  by_cases h1 : t = 0
  · simp only [if_pos h1]; rw [if_pos (by omega)]; omega
  · simp only [if_neg h1]; rw [if_neg (by omega)]; omega

lemma sum_shift (m : ℕ) (f : ℕ → ℕ → ℤ) :
    ∑ t ∈ range m, f t (nxt m t) = ∑ t ∈ range m, f (prv m t) t := by
  apply Finset.sum_bij' (fun t _ => nxt m t) (fun t _ => prv m t)
  · intro t ht; exact mem_range.2 (nxt_lt (mem_range.1 ht))
  · intro t ht; exact mem_range.2 (prv_lt (mem_range.1 ht))
  · intro t ht; exact prv_nxt (mem_range.1 ht)
  · intro t ht; exact nxt_prv (mem_range.1 ht)
  · intro t ht
    simp only [prv_nxt (mem_range.1 ht)]

section count
open Classical

variable [Fintype V] {G : SimpleGraph V} {x : ℕ → V} {m : ℕ}

/-- the edge number `t` as an element of the edge set -/
noncomputable def Tour.idx (T : Tour G x m) (f : G.edgeSet) : ℕ :=
  Nat.find (p := fun t => t < m ∧ s(x t, x (t + 1)) = (f : Sym2 V)) (by
    obtain ⟨f, hf⟩ := f
    induction f with
    | _ u v => exact T.surj u v hf)

lemma Tour.idx_spec (T : Tour G x m) (f : G.edgeSet) :
    T.idx f < m ∧ s(x (T.idx f), x (T.idx f + 1)) = (f : Sym2 V) := by
  unfold Tour.idx
  exact Nat.find_spec (p := fun t => t < m ∧ s(x t, x (t + 1)) = (f : Sym2 V)) _

lemma Tour.idx_eq (T : Tour G x m) (f : G.edgeSet) {t} (ht : t < m)
    (h : s(x t, x (t + 1)) = (f : Sym2 V)) : T.idx f = t :=
  T.inj _ (T.idx_spec f).1 _ ht ((T.idx_spec f).2.trans h.symm)

lemma Tour.ncard_edges (T : Tour G x m) (P : ℕ → Sym2 V → Prop) :
    Set.ncard {f : G.edgeSet | P (T.idx f) f} =
      ((range m).filter (fun t => P t s(x t, x (t + 1)))).card := by
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun f _ => T.idx f)
  · intro f hf
    have := T.idx_spec f
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at *
    exact ⟨this.1, by rw [this.2]; exact hf⟩
  · intro f g _ _ h
    apply Subtype.ext
    rw [← (T.idx_spec f).2, ← (T.idx_spec g).2, h]
  · intro t ht
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ht
    have h := T.idx_eq ⟨s(x t, x (t + 1)), T.adj t ht.1⟩ ht.1 rfl
    exact ⟨⟨s(x t, x (t + 1)), T.adj t ht.1⟩, by simpa [h] using ht.2, h⟩

lemma Tour.degree (T : Tour G x m) (v : V) :
    (Set.ncard (G.neighborSet v) : ℤ) = ∑ t ∈ range m, if x t = v then 2 else 0 := by
  have h1 : Set.ncard (G.neighborSet v) = Set.ncard {f : G.edgeSet | v ∈ (f : Sym2 V)} := by
    apply Set.ncard_congr (fun w hw => (⟨s(v, w), hw⟩ : G.edgeSet))
    · intro w hw; simp
    · intro a b _ _ h
      have h' := congrArg Subtype.val h
      simpa using h'
    · rintro ⟨f, hf⟩ hv
      simp only [Set.mem_ofPred_eq] at hv
      obtain ⟨w, rfl⟩ := hv
      exact ⟨w, hf, rfl⟩
  rw [h1, T.ncard_edges (fun _ f => v ∈ f), card_filter]
  push_cast
  have h2 : ∀ t ∈ range m, (if v ∈ s(x t, x (t + 1)) then (1:ℤ) else 0)
      = (if x t = v then 1 else 0) + (if x (nxt m t) = v then 1 else 0) := by
    intro t ht
    have := (T.adj t (mem_range.1 ht)).ne
    rw [T.nxt_eq]
    by_cases ha : x t = v <;> by_cases hb : x (t + 1) = v <;>
      simp [ha, hb, eq_comm (a := v)]
    exact this (ha.trans hb.symm)
  rw [sum_congr rfl h2, sum_shift m (fun a b => (if x a = v then (1:ℤ) else 0) + (if x b = v then 1 else 0)),
    sum_add_distrib, ← sum_shift m (fun a b => (if x a = v then (1:ℤ) else 0)), ← sum_add_distrib]
  apply sum_congr rfl
  intro t _; split_ifs <;> rfl

lemma Tour.adjCount (T : Tour G x m) (c : ℕ → ℕ) (i : ℕ) {t₀ : ℕ} (ht₀ : t₀ < m) :
    (Set.ncard {f : G.edgeSet | ¬(x t₀ ∈ (f : Sym2 V) ↔ x (t₀ + 1) ∈ (f : Sym2 V)) ∧
        c (T.idx f) = i} : ℤ) =
      (∑ t ∈ range m, if x t = x t₀ ∨ x t = x (t₀ + 1) then tau m c i t + 1 else 0)
        - 2 * (if c t₀ = i then 1 else 0) := by
  rw [T.ncard_edges (fun t f => ¬(x t₀ ∈ f ↔ x (t₀ + 1) ∈ f) ∧ c t = i), card_filter]
  push_cast
  have huv := (T.adj t₀ ht₀).ne
  have h2 : ∀ t ∈ range m,
      (if ¬(x t₀ ∈ s(x t, x (t + 1)) ↔ x (t₀ + 1) ∈ s(x t, x (t + 1))) ∧ c t = i then (1:ℤ) else 0)
      = ((if x t = x t₀ ∨ x t = x (t₀ + 1) then (if c t = i then 1 else 0) else 0)
        + (if x (nxt m t) = x t₀ ∨ x (nxt m t) = x (t₀ + 1) then (if c t = i then 1 else 0) else 0))
        - (if t = t₀ then 2 * (if c t₀ = i then 1 else 0) else 0) := by
    intro t ht
    have hne := (T.adj t (mem_range.1 ht)).ne
    rw [T.nxt_eq]
    by_cases h : t = t₀
    · subst h
      by_cases hc : c t = i <;> simp [hc]
    · have hno : ¬ ((x t = x t₀ ∧ x (t + 1) = x (t₀ + 1)) ∨ (x t = x (t₀ + 1) ∧ x (t + 1) = x t₀)) := by
        intro h'
        exact h (T.inj _ (mem_range.1 ht) _ ht₀ (by rw [Sym2.eq_iff]; exact h'))
      by_cases hc : c t = i
      · simp only [hc, h, if_true, if_false, and_true, sub_zero, Sym2.mem_iff,
          eq_comm (a := x t₀) , eq_comm (a := x (t₀ + 1))]
        generalize x t = a at *
        generalize x (t + 1) = b at *
        generalize x t₀ = u at *
        generalize x (t₀ + 1) = v at *
        by_cases h1 : a = u <;> by_cases h2 : a = v <;> by_cases h3 : b = u <;> by_cases h4 : b = v <;>
          simp_all
      · simp [hc, h]
  rw [sum_congr rfl h2, sum_sub_distrib, sum_ite_eq' (range m) t₀, if_pos (mem_range.2 ht₀)]
  congr 1
  rw [sum_shift m (fun a b => (if x a = x t₀ ∨ x a = x (t₀ + 1) then (if c a = i then (1:ℤ) else 0) else 0)
        + (if x b = x t₀ ∨ x b = x (t₀ + 1) then (if c a = i then 1 else 0) else 0)),
    sum_add_distrib, ← sum_shift m (fun a b => (if x a = x t₀ ∨ x a = x (t₀ + 1) then (if c a = i then (1:ℤ) else 0) else 0)),
    ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  unfold tau
  split_ifs <;> simp

/-- The strong majority condition, checked transition by transition. -/
lemma Tour.colorable_of (T : Tour G x m) (c : ℕ → ℕ) (hc : ∀ t < m, c t < 3)
    (H : ∀ t < m, ∀ i < 3, ∃ S ⊆ range m,
      (∀ s < m, s ∉ S → (x s = x t ∨ x s = x (t + 1)) → tau m c i s ≤ 0) ∧
      (∑ s ∈ S, if x s = x t ∨ x s = x (t + 1) then tau m c i s else 0)
        ≤ 2 * (if c t = i then 1 else 0) - 1) :
    ∃ c : G.edgeSet → Fin 3, IsStrongMajorityEdgeColoring G c := by
  refine ⟨fun f => ⟨c (T.idx f), hc _ (T.idx_spec f).1⟩, ?_⟩
  have key : ∀ t < m, ∀ i : Fin 3,
      2 * (Set.ncard {f : G.edgeSet | ¬(x t ∈ (f : Sym2 V) ↔ x (t + 1) ∈ (f : Sym2 V)) ∧
        c (T.idx f) = i} : ℤ) + 2 ≤ Set.ncard (G.neighborSet (x t)) +
          Set.ncard (G.neighborSet (x (t + 1))) := by
    intro t ht i
    obtain ⟨S, hS, h1, h2⟩ := H t ht i i.2
    rw [T.adjCount c i ht, T.degree, T.degree, ← sum_add_distrib]
    have hne := (T.adj t ht).ne
    have e1 : ∀ s ∈ range m, ((if x s = x t then (2:ℤ) else 0) + if x s = x (t + 1) then 2 else 0)
        = if x s = x t ∨ x s = x (t + 1) then 2 else 0 := by
      intro s _
      by_cases h3 : x s = x t
      · have : x s ≠ x (t + 1) := by rw [h3]; exact hne
        simp [h3, hne]
      · simp [h3]
    rw [sum_congr rfl e1]
    have e2 : ∀ s ∈ range m, (if x s = x t ∨ x s = x (t + 1) then tau m c i s + 1 else 0)
        = (if x s = x t ∨ x s = x (t + 1) then tau m c i s else 0)
          + (if x s = x t ∨ x s = x (t + 1) then 1 else 0) := by
      intro s _; split_ifs <;> simp
    have e3 : ∀ s ∈ range m, (if x s = x t ∨ x s = x (t + 1) then (2:ℤ) else 0)
        = 2 * (if x s = x t ∨ x s = x (t + 1) then 1 else 0) := by
      intro s _; split_ifs <;> simp
    rw [sum_congr rfl e2, sum_congr rfl e3, sum_add_distrib, ← mul_sum]
    have e4 : (∑ s ∈ range m, if x s = x t ∨ x s = x (t + 1) then tau m c i s else 0)
        ≤ ∑ s ∈ S, if x s = x t ∨ x s = x (t + 1) then tau m c i s else 0 := by
      rw [← sum_sdiff hS]
      have : ∑ s ∈ range m \ S, (if x s = x t ∨ x s = x (t + 1) then tau m c i s else 0) ≤ 0 := by
        apply sum_nonpos
        intro s hs
        rw [mem_sdiff, mem_range] at hs
        split_ifs with h3
        · exact h1 s hs.1 hs.2 h3
        · exact le_refl _
      linarith
    linarith
  intro u v huv i
  obtain ⟨t, ht, he⟩ := T.surj u v huv
  have hk := key t ht i
  rw [Sym2.eq_iff] at he
  have hset : ∀ f : G.edgeSet, ((⟨c (T.idx f), hc _ (T.idx_spec f).1⟩ : Fin 3) = i) ↔ c (T.idx f) = i := by
    intro f; rw [Fin.ext_iff]
  simp only [hset]
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have : (2 * (Set.ncard {f : G.edgeSet | ¬(x t ∈ (f : Sym2 V) ↔ x (t + 1) ∈ (f : Sym2 V)) ∧
        c (T.idx f) = i} : ℚ) + 2 ≤ Set.ncard (G.neighborSet (x t)) +
          Set.ncard (G.neighborSet (x (t + 1)))) := by exact_mod_cast hk
    linarith
  · have : (2 * (Set.ncard {f : G.edgeSet | ¬(x t ∈ (f : Sym2 V) ↔ x (t + 1) ∈ (f : Sym2 V)) ∧
        c (T.idx f) = i} : ℚ) + 2 ≤ Set.ncard (G.neighborSet (x t)) +
          Set.ncard (G.neighborSet (x (t + 1)))) := by exact_mod_cast hk
    have hx : ∀ f : G.edgeSet, ¬(x (t+1) ∈ (f : Sym2 V) ↔ x t ∈ (f : Sym2 V)) ↔
        ¬(x t ∈ (f : Sym2 V) ↔ x (t + 1) ∈ (f : Sym2 V)) := by
      intro f; rw [iff_comm]
    simp only [hx]
    linarith

end count
