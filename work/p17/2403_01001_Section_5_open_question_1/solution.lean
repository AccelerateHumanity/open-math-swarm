import Mathlib

namespace Swarm

/-! A hypergraph on the vertex type `V` is given by an indexed family `E : ι → Set V` of edges, so
parallel edges, singleton edges and the empty edge are allowed, as in the paper. -/

variable {V ι : Type}

/-- The vertices to which fire propagates in one round when exactly the vertices of `F` are on
fire: `v` catches fire if there is a non-singleton edge `{v, u₁, …, u_k}`, `k ≥ 1`, all of whose
vertices `u₁, …, u_k` other than `v` are in `F`. -/
def spread (E : ι → Set V) (F : Set V) : Set V :=
  {v | ∃ i, v ∈ E i ∧ (E i).Nontrivial ∧ ∀ u ∈ E i, u ≠ v → u ∈ F}

/-- `fire E S r` is the set `F_r` of vertices on fire at the end of round `r` when the arsonist
burns the sources `S = (x₁, x₂, …)` in this order. `F_0 = ∅`; in round `r + 1` the fire propagates
from `F_r` and simultaneously the source `x_{r+1}` (the entry of `S` with index `r`, counting from
`0`) is set on fire. -/
def fire (E : ι → Set V) (S : List V) : ℕ → Set V
  | 0 => ∅
  | r + 1 => fire E S r ∪ spread E (fire E S r) ∪ {v | S[r]? = some v}

/-- `S` is a burning sequence: it is valid, i.e. each source `x_{r+1}` is not in `F_r`, and all
vertices are on fire at the end of the last round. -/
def IsBurningSequence (E : ι → Set V) (S : List V) : Prop :=
  (∀ (r : ℕ) (h : r < S.length), S[r] ∉ fire E S r) ∧ fire E S S.length = Set.univ

/-- `S` is an optimal burning sequence: a burning sequence of minimum possible length. -/
def IsOptimalBurningSequence (E : ι → Set V) (S : List V) : Prop :=
  IsBurningSequence E S ∧ ∀ T : List V, IsBurningSequence E T → S.length ≤ T.length

/-- The vertices on fire after `r` rounds of propagation, when the vertices of `L` are initially
set on fire simultaneously and no further sources are burned. -/
def lazyFire (E : ι → Set V) (L : Set V) : ℕ → Set V
  | 0 => L
  | r + 1 => lazyFire E L r ∪ spread E (lazyFire E L r)

/-- `L` is a lazy burning set: eventually all vertices are on fire. -/
def IsLazyBurningSet (E : ι → Set V) (L : Set V) : Prop :=
  ∃ r, lazyFire E L r = Set.univ

/-- `L` is a minimum lazy burning set: a lazy burning set of smallest size. -/
def IsMinimumLazyBurningSet (E : ι → Set V) (L : Set V) : Prop :=
  IsLazyBurningSet E L ∧ ∀ L' : Set V, IsLazyBurningSet E L' → L.ncard ≤ L'.ncard

/-- Open question 1 in Section 5 of A. Burgess, C. Jones, D. Pike, "Extending Graph Burning to
Hypergraphs", arXiv:2403.01001: "Given an optimal burning sequence `S = (x_1, x_2, …, x_{b(H)})`,
does there always exist a subset of `{x_1, x_2, …, x_{b(H)}}` that is a minimum lazy burning set?"
The statement is the affirmative answer, for all finite hypergraphs with non-empty vertex set. -/
def Statement : Prop :=
  ∀ (V ι : Type) [Finite V] [Nonempty V] [Finite ι] (E : ι → Set V) (S : List V),
    IsOptimalBurningSequence E S →
      ∃ L : Set V, L ⊆ {v | v ∈ S} ∧ IsMinimumLazyBurningSet E L

/-! ### The counterexample

A connected simple 3-uniform hypergraph with 6 vertices `0, …, 5` and the 4 edges
`{1,2,3}, {0,2,4}, {0,3,4}, {0,1,5}`. The sequence `(1, 5, 2, 3)` is optimal, `{0, 2}` is a lazy
burning set, and no subset of `{1, 2, 3, 5}` with at most two elements is one. -/

/-- The edges of the counterexample, as finite sets. -/
def Ed : Fin 4 → Finset (Fin 6) := ![{1, 2, 3}, {0, 2, 4}, {0, 3, 4}, {0, 1, 5}]

/-- The edges of the counterexample. -/
def EE (i : Fin 4) : Set (Fin 6) := (Ed i : Set (Fin 6))

/-- One round of propagation in the counterexample, computably. -/
def stepF (F : Finset (Fin 6)) : Finset (Fin 6) :=
  Finset.univ.filter fun v => v ∈ F ∨ ∃ i, v ∈ Ed i ∧ ∀ u ∈ Ed i, u ≠ v → u ∈ F

lemma Ed_nontrivial (i : Fin 4) : (EE i).Nontrivial := by
  have h : (Ed i).Nontrivial := by
    rw [← Finset.one_lt_card_iff_nontrivial]
    revert i; decide
  exact h

lemma coe_stepF (F : Finset (Fin 6)) :
    ((stepF F : Finset (Fin 6)) : Set (Fin 6)) = (F : Set (Fin 6)) ∪ spread EE F := by
  ext v
  simp only [stepF, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_union,
    Finset.mem_coe, spread]
  constructor
  · rintro (h | ⟨i, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, h1, Ed_nontrivial i, h2⟩
  · rintro (h | ⟨i, h1, -, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, h1, h2⟩

/-- The fire of a sequence of sources, computably. -/
def fireF (S : List (Fin 6)) : ℕ → Finset (Fin 6)
  | 0 => ∅
  | r + 1 => stepF (fireF S r) ∪ (S[r]?).toFinset

lemma coe_fireF (S : List (Fin 6)) (r : ℕ) :
    ((fireF S r : Finset (Fin 6)) : Set (Fin 6)) = fire EE S r := by
  induction r with
  | zero => simp [fireF, fire]
  | succ r ih =>
    rw [fireF, fire, Finset.coe_union, coe_stepF, ih]
    congr 1
    ext v
    simp

lemma coe_iter (L : Finset (Fin 6)) (r : ℕ) :
    ((stepF^[r] L : Finset (Fin 6)) : Set (Fin 6)) = lazyFire EE L r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', coe_stepF, ih, lazyFire]

lemma burning_iff (S : List (Fin 6)) :
    IsBurningSequence EE S ↔
      (∀ (r : ℕ) (h : r < S.length), S[r] ∉ fireF S r) ∧ fireF S S.length = Finset.univ := by
  unfold IsBurningSequence
  simp only [← coe_fireF, Finset.mem_coe, Finset.coe_eq_univ]

lemma no_short : (fireF [] 0 ≠ Finset.univ) ∧ (∀ a, fireF [a] 1 ≠ Finset.univ) ∧
    (∀ a b, fireF [a, b] 2 ≠ Finset.univ) ∧ (∀ a b c, fireF [a, b, c] 3 ≠ Finset.univ) := by
  decide +kernel

lemma optimal : IsOptimalBurningSequence EE [1, 5, 2, 3] := by
  refine ⟨(burning_iff _).2 (by decide +kernel), fun T hT => ?_⟩
  have h := ((burning_iff T).1 hT).2
  obtain ⟨h0, h1, h2, h3⟩ := no_short
  match T, h with
  | [], h => exact absurd h h0
  | [a], h => exact absurd h (h1 a)
  | [a, b], h => exact absurd h (h2 a b)
  | [a, b, c], h => exact absurd h (h3 a b c)
  | _ :: _ :: _ :: _ :: _, _ => simp

lemma lazy_two : IsLazyBurningSet EE (({0, 2} : Finset (Fin 6)) : Set (Fin 6)) := by
  refine ⟨4, ?_⟩
  rw [← coe_iter, Finset.coe_eq_univ]
  decide +kernel

/-- For every candidate `L`, six rounds of propagation reach a fixed set that is not everything. -/
lemma stuck : ∀ L : Finset (Fin 6), L ⊆ {1, 2, 3, 5} → L.card ≤ 2 →
    stepF (stepF^[6] L) = stepF^[6] L ∧ stepF^[6] L ≠ Finset.univ := by
  decide +kernel

lemma subset_stepF (F : Finset (Fin 6)) : F ⊆ stepF F := by
  intro v hv
  simp [stepF, hv]

lemma not_lazy (L : Finset (Fin 6)) (h : L ⊆ {1, 2, 3, 5}) (hc : L.card ≤ 2) :
    ¬ IsLazyBurningSet EE (L : Set (Fin 6)) := by
  rintro ⟨r, hr⟩
  rw [← coe_iter, Finset.coe_eq_univ] at hr
  obtain ⟨h1, h2⟩ := stuck L h hc
  have h3 : stepF^[r + 6] L = stepF^[6] L := by
    rw [Function.iterate_add_apply]
    exact Function.iterate_fixed h1 r
  have h4 : stepF^[r] L ⊆ stepF^[r + 6] L :=
    monotone_nat_of_le_succ (f := fun n => stepF^[n] L)
      (fun n => by
        simp only [Function.iterate_succ_apply']
        exact subset_stepF _) (Nat.le_add_right r 6)
  rw [hr, h3] at h4
  exact h2 (Finset.univ_subset_iff.1 h4)

/-- The answer to the question is negative. -/
theorem solution : ¬ Statement := by
  intro H
  obtain ⟨L, hL, hlazy, hmin⟩ := H (Fin 6) (Fin 4) EE [1, 5, 2, 3] optimal
  have hc := hmin _ lazy_two
  rw [Set.ncard_coe_finset] at hc
  classical
  have hfin : ((L.toFinset : Finset (Fin 6)) : Set (Fin 6)) = L := Set.coe_toFinset L
  rw [← hfin] at hlazy hc
  rw [Set.ncard_coe_finset] at hc
  refine not_lazy L.toFinset ?_ (hc.trans (by decide)) hlazy
  intro v hv
  have := hL (Set.mem_toFinset.1 hv)
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at this
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

end Swarm
