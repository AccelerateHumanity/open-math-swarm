import Mathlib

namespace Swarm

/-- Conjecture 5.8 (with Question 5.7) of Karandikar and Dutta, "Improved lower bounds for
Queen's Domination via an exactly-solvable relaxation", arXiv:2304.06620.
Let `e ≥ p ≥ 2` and let `0 = C_0 < ... < C_p = e`, `0 = R_0 < ... < R_p = e` be integers such
that for every `(i, j)` either (i) `C_i + R_j mod e` lies in `C' ∩ R'`, or (ii) `C_i - R_j mod e`
lies in `C'` and `R_j - C_i mod e` lies in `R'` (here `C' = {C_0, ..., C_p}`, and the residues
are taken in `[0, e)`, with integer subtraction). Then for odd `p`: `C_i = R_i` for all `i` and
`C_i + R_{p-i} = e` for all `i`; for even `p` at least one of these two holds. -/
def Statement : Prop :=
  ∀ (e p : ℕ), 2 ≤ p → p ≤ e → ∀ (C R : Fin (p + 1) → ℕ), StrictMono C → StrictMono R →
    C 0 = 0 → C (Fin.last p) = e → R 0 = 0 → R (Fin.last p) = e →
    (∀ i j : Fin (p + 1),
      ((C i + R j) % e ∈ Set.range C ∧ (C i + R j) % e ∈ Set.range R) ∨
      (((C i : ℤ) - R j) % e ∈ Set.range (fun k => (C k : ℤ)) ∧
        ((R j : ℤ) - C i) % e ∈ Set.range (fun k => (R k : ℤ)))) →
    (Odd p → (∀ i, C i = R i) ∧ (∀ i, C i + R (Fin.rev i) = e)) ∧
    (Even p → (∀ i, C i = R i) ∨ (∀ i, C i + R (Fin.rev i) = e))

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The hypothesis of Question 5.7, written in an abelian group: for all `c ∈ C`, `r ∈ R`,
either `c + r ∈ C ∩ R`, or `c - r ∈ C` and `r - c ∈ R`. -/
def PairCond (C R : Finset G) : Prop :=
  ∀ c ∈ C, ∀ r ∈ R, (c + r ∈ C ∧ c + r ∈ R) ∨ (c - r ∈ C ∧ r - c ∈ R)

/-- The condition of Question 5.9 in an abelian group. -/
def SingleCond (S : Finset G) : Prop := ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S ∨ x - y ∈ S

theorem pairCond_swap {C R : Finset G} (h : PairCond C R) : PairCond R C := by
  intro r hr c hc
  rcases h c hc r hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [add_comm]; exact ⟨h2, h1⟩
  · right; exact ⟨h2, h1⟩

/-- Taking `r = 0`: every element of `C` lies in `R` or in `-R`. -/
theorem mem_or_neg_mem {C R : Finset G} (h : PairCond C R) (hR0 : (0 : G) ∈ R)
    {c : G} (hc : c ∈ C) : c ∈ R ∨ -c ∈ R := by
  rcases h c hc 0 hR0 with ⟨_, h2⟩ | ⟨_, h2⟩
  · left; simpa using h2
  · right; simpa using h2

/-- Each set of a solution of Question 5.7 is a solution of Question 5.9. -/
theorem singleCond_left {C R : Finset G} (h : PairCond C R) (hR0 : (0 : G) ∈ R) :
    SingleCond C := by
  intro x hx y hy
  rcases mem_or_neg_mem h hR0 hy with hyR | hyR
  · rcases h x hx y hyR with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
  · rcases h x hx (-y) hyR with ⟨h1, _⟩ | ⟨h1, _⟩
    · right; simpa [sub_eq_add_neg] using h1
    · left; simpa [sub_eq_add_neg] using h1

/-- If `C` is symmetric and `|C| = |R|`, then `R = C`. -/
theorem eq_of_symm {C R : Finset G} (h : PairCond C R) (hC0 : (0 : G) ∈ C)
    (hcard : C.card = R.card) (hsym : ∀ x ∈ C, -x ∈ C) : R = C := by
  have hsub : R ⊆ C := by
    intro r hr
    rcases mem_or_neg_mem (pairCond_swap h) hC0 hr with h1 | h1
    · exact h1
    · simpa using hsym _ h1
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- Reduction: if every odd-size solution of Question 5.9 containing `0` is symmetric
(Conjecture 5.10 (ii)), then every solution of Question 5.7 with `|C| = |R|` odd has
`C = R = -C`. -/
theorem odd_reduction
    (h510 : ∀ S : Finset G, (0 : G) ∈ S → Odd S.card → SingleCond S → ∀ x ∈ S, -x ∈ S)
    {C R : Finset G} (h : PairCond C R) (hC0 : (0 : G) ∈ C) (hR0 : (0 : G) ∈ R)
    (hcard : C.card = R.card) (hodd : Odd C.card) :
    R = C ∧ ∀ x ∈ C, -x ∈ C := by
  have hsym := h510 C hC0 hodd (singleCond_left h hR0)
  exact ⟨eq_of_symm h hC0 hcard hsym, hsym⟩

/-- Even case when one set is symmetric. -/
theorem even_case_of_symm {C R : Finset G} (h : PairCond C R) (hC0 : (0 : G) ∈ C)
    (hR0 : (0 : G) ∈ R) (hcard : C.card = R.card)
    (hsym : (∀ x ∈ C, -x ∈ C) ∨ (∀ x ∈ R, -x ∈ R)) : R = C := by
  rcases hsym with hs | hs
  · exact eq_of_symm h hC0 hcard hs
  · exact (eq_of_symm (pairCond_swap h) hR0 hcard.symm hs).symm

/-- Open: the main statement. Proved here only in reduced form (see `odd_reduction`,
`even_case_of_symm`); the remaining gaps are Conjecture 5.10 (ii) and the even case with both
sets asymmetric. -/
theorem solution : Statement := by
  sorry

end Swarm
