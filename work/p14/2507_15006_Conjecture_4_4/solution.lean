import Mathlib

namespace Swarm

/-- The set of gaps of `L`: the non-negative integers that are not in `L`. -/
def gaps (L : AddSubmonoid ℕ) : Set ℕ := {x | x ∉ L}

/-- A numerical semigroup is a submonoid of `(ℕ, +)` (a subset containing `0` and closed under
addition) with finite complement. -/
def IsNumericalSemigroup (L : AddSubmonoid ℕ) : Prop := (gaps L).Finite

/-- The genus: the number of gaps. -/
noncomputable def genus (L : AddSubmonoid ℕ) : ℕ := (gaps L).ncard

/-- The Frobenius number: the largest gap (for semigroups with at least one gap, in particular
for those of genus at least `2`, the only ones used below). -/
noncomputable def frobenius (L : AddSubmonoid ℕ) : ℕ := sSup (gaps L)

/-- The pseudo-Frobenius numbers: the integers `x ∉ L` such that `x + l ∈ L` for every nonzero
`l ∈ L`. Membership of an integer in `L` means that it is the cast of an element of `L`. -/
def pseudoFrobenius (L : AddSubmonoid ℕ) : Set ℤ :=
  {x | x ∉ ((↑) : ℕ → ℤ) '' (L : Set ℕ) ∧
    ∀ l ∈ L, l ≠ 0 → x + (l : ℤ) ∈ ((↑) : ℕ → ℤ) '' (L : Set ℕ)}

/-- The type: the number of pseudo-Frobenius numbers. -/
noncomputable def type (L : AddSubmonoid ℕ) : ℕ := (pseudoFrobenius L).ncard

/-- `x` is a minimal generator of `L` (an element of its unique minimal system of generators):
a nonzero element of `L` that is not the sum of two nonzero elements of `L`. -/
def IsMinimalGenerator (L : AddSubmonoid ℕ) (x : ℕ) : Prop :=
  x ∈ L ∧ x ≠ 0 ∧ ¬ ∃ a ∈ L, ∃ b ∈ L, a ≠ 0 ∧ b ≠ 0 ∧ a + b = x

/-- `L` is a leaf of the numerical semigroup tree: it has no descendants, that is, no minimal
generator of `L` is larger than its Frobenius number. -/
def IsLeaf (L : AddSubmonoid ℕ) : Prop :=
  ¬ ∃ x, IsMinimalGenerator L x ∧ frobenius L < x

/-- Conjecture 4.4 of "Numerical semigroup tree: type-representation" (arXiv:2507.15006):
let `g ≥ 2` be an integer with `g = 4q + r`, `0 ≤ r < 4`, `q ≥ 0`. If a numerical semigroup `L` of
genus `g` is a leaf, then `t(L) ≤ 2q - 1` if `r = 0, 1`, `t(L) ≤ 2q` if `r = 2`, and
`t(L) ≤ 2q + 1` if `r = 3`. (The inequalities are between integers.) -/
def Statement : Prop :=
  ∀ g q r : ℕ, 2 ≤ g → g = 4 * q + r → r < 4 →
    ∀ L : AddSubmonoid ℕ, IsNumericalSemigroup L → genus L = g → IsLeaf L →
      ((r = 0 ∨ r = 1) → (type L : ℤ) ≤ 2 * (q : ℤ) - 1) ∧
      (r = 2 → (type L : ℤ) ≤ 2 * (q : ℤ)) ∧
      (r = 3 → (type L : ℤ) ≤ 2 * (q : ℤ) + 1)

/-- The gaps of the counterexample that exceed its multiplicity `26`. -/
def highGap (x : ℕ) : Prop :=
  x = 28 ∨ x = 30 ∨ (33 ≤ x ∧ x ≤ 38) ∨ x = 51

/-- The counterexample, of multiplicity `26`, genus `34`, Frobenius number `51` and type `17`. -/
def ex : AddSubmonoid ℕ where
  carrier := {x | x = 0 ∨ (26 ≤ x ∧ ¬ highGap x)}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, highGap] at *
    omega

lemma mem_ex (x : ℕ) : x ∈ ex ↔ x = 0 ∨ (26 ≤ x ∧ ¬ highGap x) := Iff.rfl

/-- The gaps of `ex` as a finite set. -/
def gapSet : Finset ℕ := Finset.Icc 1 25 ∪ {28, 30, 33, 34, 35, 36, 37, 38, 51}

lemma gaps_ex : gaps ex = (gapSet : Set ℕ) := by
  ext x
  simp only [gaps, Set.mem_ofPred_eq, mem_ex, highGap, gapSet, Finset.coe_union, Set.mem_union,
    Finset.mem_coe, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  omega

lemma frob_ex : frobenius ex = 51 := by
  apply IsGreatest.csSup_eq
  rw [gaps_ex]
  refine ⟨by decide, ?_⟩
  intro x hx
  simp only [gapSet, Finset.mem_coe, Finset.mem_union, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_singleton] at hx
  omega

lemma mem_cast (z : ℤ) : z ∈ ((↑) : ℕ → ℤ) '' (ex : Set ℕ) ↔ 0 ≤ z ∧ z.toNat ∈ ex := by
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨by positivity, by simpa using hn⟩
  · rintro ⟨h0, h⟩
    exact ⟨z.toNat, h, Int.toNat_of_nonneg h0⟩

lemma leaf_ex : IsLeaf ex := by
  rintro ⟨x, ⟨-, -, hx⟩, hF⟩
  rw [frob_ex] at hF
  apply hx
  have key : ∀ a b : ℕ, 26 ≤ a → 26 ≤ b → ¬ highGap a → ¬ highGap b → a + b = x →
      ∃ a ∈ ex, ∃ b ∈ ex, a ≠ 0 ∧ b ≠ 0 ∧ a + b = x := fun a b ha hb ha' hb' h =>
    ⟨a, Or.inr ⟨ha, ha'⟩, b, Or.inr ⟨hb, hb'⟩, by omega, by omega, h⟩
  by_cases h : highGap (x - 26)
  · have h' : x = 54 ∨ x = 56 ∨ x = 59 ∨ x = 60 ∨ x = 61 ∨ x = 62 ∨ x = 63 ∨ x = 64 ∨ x = 77 := by
      unfold highGap at h; omega
    rcases h' with h' | h' | h' | h' | h' | h' | h' | h' | h'
    · exact key 27 27 (by omega) (by omega) (by unfold highGap; omega) (by unfold highGap; omega) (by omega)
    · exact key 27 29 (by omega) (by omega) (by unfold highGap; omega) (by unfold highGap; omega) (by omega)
    · exact key 27 32 (by omega) (by omega) (by unfold highGap; omega) (by unfold highGap; omega) (by omega)
    · exact key 29 31 (by omega) (by omega) (by unfold highGap; omega) (by unfold highGap; omega) (by omega)
    · exact key 29 32 (by omega) (by omega) (by unfold highGap; omega) (by unfold highGap; omega) (by omega)
    · exact key 31 31 (by omega) (by omega) (by unfold highGap; omega) (by unfold highGap; omega) (by omega)
    · exact key 31 32 (by omega) (by omega) (by unfold highGap; omega) (by unfold highGap; omega) (by omega)
    · exact key 32 32 (by omega) (by omega) (by unfold highGap; omega) (by unfold highGap; omega) (by omega)
    · exact key 27 50 (by omega) (by omega) (by unfold highGap; omega) (by unfold highGap; omega) (by omega)
  · exact key 26 (x - 26) (by omega) (by omega) (by unfold highGap; omega) h (by omega)

/-- The seventeen pseudo-Frobenius numbers of `ex`. -/
def pfSet : Finset ℤ :=
  {13, 14, 15, 16, 17, 18, 21, 23, 28, 30, 33, 34, 35, 36, 37, 38, 51}

lemma pf_sub : (pfSet : Set ℤ) ⊆ pseudoFrobenius ex := by
  intro z hz
  simp only [pfSet, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hz
  refine ⟨?_, ?_⟩
  · rw [mem_cast, mem_ex]
    unfold highGap
    omega
  · intro l hl hl0
    rw [mem_ex] at hl
    rw [mem_cast, mem_ex]
    unfold highGap at *
    omega

lemma pf_finite : (pseudoFrobenius ex).Finite := by
  apply (Set.finite_Icc (-26 : ℤ) 51).subset
  rintro z ⟨h1, h2⟩
  have h3 := h2 26 (by rw [mem_ex]; unfold highGap; omega) (by norm_num)
  rw [mem_cast] at h1 h3
  rw [mem_ex] at h1
  unfold highGap at h1
  refine ⟨?_, ?_⟩
  · have := h3.1
    push_cast at this
    omega
  · by_contra h
    apply h1
    omega

lemma type_ex : 17 ≤ type ex := by
  have h := Set.ncard_le_ncard pf_sub pf_finite
  rw [Set.ncard_coe_finset] at h
  exact h

/-- Conjecture 4.4 is false: `ex` is a leaf of genus `34 = 4 * 8 + 2` and type at least
`17 > 16`. -/
theorem solution : ¬ Statement := by
  intro H
  have hg : genus ex = 34 := by
    unfold genus
    rw [gaps_ex, Set.ncard_coe_finset]
    decide
  have hn : IsNumericalSemigroup ex := by
    unfold IsNumericalSemigroup
    rw [gaps_ex]
    exact gapSet.finite_toSet
  have h := (H 34 8 2 (by norm_num) (by norm_num) (by norm_num) ex hn hg leaf_ex).2.1 rfl
  have := type_ex
  omega

end Swarm
