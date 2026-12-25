import FormalConjectures.Wikipedia.SelfAvoidingWalk

namespace Swarm

open SelfAvoidingWalk

/-- Self-avoiding vertex lists of length `n + 1` ending at `v`, stored newest vertex first,
built by brute-force extension through a neighbour function. -/
def sawLists {V : Type*} [DecidableEq V] (nbrs : V → Finset V) (v : V) : ℕ → Finset (List V)
  | 0 => {[v]}
  | n + 1 => (sawLists nbrs v n).biUnion
      (fun l => ((nbrs (l.headD v)).filter (fun w => w ∉ l)).image (fun w => w :: l))

/-- The `2d` lattice neighbours of a point of `ℤ^d`. -/
def latticeNbrs (d : ℕ) (u : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (Finset.univ : Finset (Fin d × Bool)).image
    (fun s => u + Pi.single s.1 (if s.2 then (1 : ℤ) else -1))

/-- Brute-force count of self-avoiding walks of length `n` in `ℤ^d`. -/
def answer (d n : ℕ) : ℕ := (sawLists (latticeNbrs d) 0 n).card

lemma mem_latticeNbrs {d : ℕ} (u w : Fin d → ℤ) :
    w ∈ latticeNbrs d u ↔ (integerLattice d).Adj u w := by
  rw [integerLattice_adj]
  simp only [latticeNbrs, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨i, b, rfl⟩
    cases b
    · exact ⟨i, -1, by simp⟩
    · exact ⟨i, 1, by simp⟩
  · rintro ⟨i, s, rfl⟩
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact ⟨i, true, by simp⟩
    · exact ⟨i, false, by simp⟩

lemma support_injective {V : Type*} (G : SimpleGraph V) (v : V) :
    Function.Injective (fun p : Σ u, G.Walk u v => p.2.support) := by
  rintro ⟨u, p⟩ ⟨u', q⟩ h
  simp only at h
  have hu : u = u' := by
    have h1 := p.support_eq_cons
    have h2 := q.support_eq_cons
    rw [h, h2] at h1
    exact (List.cons.inj h1).1.symm
  subst hu
  rw [SimpleGraph.Walk.ext_support h]

lemma headD_support {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (x : V) :
    p.support.headD x = u := by
  rw [p.support_eq_cons]; rfl

lemma mem_sawLists {V : Type*} [DecidableEq V] (G : SimpleGraph V) (nbrs : V → Finset V)
    (hn : ∀ u w, w ∈ nbrs u ↔ G.Adj u w) (v : V) (n : ℕ) (l : List V) :
    l ∈ sawLists nbrs v n ↔
      ∃ p : Σ u, G.Walk u v, (p.2.IsPath ∧ p.2.length = n) ∧ p.2.support = l := by
  induction n generalizing l with
  | zero =>
    simp only [sawLists, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨⟨v, SimpleGraph.Walk.nil⟩, ⟨SimpleGraph.Walk.IsPath.nil, rfl⟩, rfl⟩
    · rintro ⟨⟨u, p⟩, ⟨-, hl⟩, rfl⟩
      cases p with
      | nil => rfl
      | cons h q => simp at hl
  | succ n ih =>
    simp only [sawLists, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨l', hl', w, ⟨hw, hwl⟩, rfl⟩
      obtain ⟨⟨u, p⟩, ⟨hp, hlen⟩, rfl⟩ := (ih l').1 hl'
      rw [headD_support, hn] at hw
      refine ⟨⟨w, SimpleGraph.Walk.cons hw p⟩, ⟨?_, ?_⟩, ?_⟩
      · exact (SimpleGraph.Walk.cons_isPath_iff hw p).2 ⟨hp, hwl⟩
      · simp [hlen]
      · simp
    · rintro ⟨⟨u, p⟩, ⟨hp, hlen⟩, rfl⟩
      cases p with
      | nil => simp at hlen
      | @cons _ u' _ h q =>
        rw [SimpleGraph.Walk.cons_isPath_iff] at hp
        simp only [SimpleGraph.Walk.length_cons, Nat.add_right_cancel_iff] at hlen
        refine ⟨q.support, (ih _).2 ⟨⟨u', q⟩, ⟨hp.1, hlen⟩, rfl⟩, u, ⟨?_, hp.2⟩, ?_⟩
        · rw [headD_support, hn]; exact h
        · simp

lemma ncard_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V) (nbrs : V → Finset V)
    (hn : ∀ u w, w ∈ nbrs u ↔ G.Adj u w) (v : V) (n : ℕ) :
    numSAWFrom G v n = (sawLists nbrs v n).card := by
  have h1 : numSAWFrom G v n =
      Set.ncard {p : Σ u, G.Walk u v | p.2.IsPath ∧ p.2.length = n} := by
    refine Set.ncard_congr (fun p _ => ⟨p.1, p.2.reverse⟩) ?_ ?_ ?_
    · rintro ⟨u, p⟩ ⟨hp, hl⟩
      exact ⟨(SimpleGraph.Walk.isPath_reverse_iff p).2 hp, by simp [hl]⟩
    · rintro ⟨u, p⟩ ⟨u', q⟩ - - h
      simp only [Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have := congrArg SimpleGraph.Walk.reverse (eq_of_heq h)
      simp only [SimpleGraph.Walk.reverse_reverse] at this
      rw [this]
    · rintro ⟨u, p⟩ ⟨hp, hl⟩
      exact ⟨⟨u, p.reverse⟩, ⟨(SimpleGraph.Walk.isPath_reverse_iff p).2 hp, by simp [hl]⟩,
        by simp⟩
  have h2 : (fun p : Σ u, G.Walk u v => p.2.support) ''
      {p : Σ u, G.Walk u v | p.2.IsPath ∧ p.2.length = n} = ↑(sawLists nbrs v n) := by
    ext l
    simp only [Set.mem_image, Set.mem_setOf_eq, Finset.mem_coe]
    exact (mem_sawLists G nbrs hn v n l).symm
  rw [h1, ← Set.ncard_image_of_injective _ (support_injective G v), h2, Set.ncard_coe_finset]

theorem solution : SelfAvoidingWalk.cN = answer := by
  funext d n
  exact ncard_eq (integerLattice d) (latticeNbrs d) mem_latticeNbrs 0 n

example : answer 2 2 = 12 := by decide

end Swarm
