import Mathlib

namespace Swarm

/-- The order sequence of a finite group: the orders of its elements in non-decreasing order. -/
noncomputable def orderSeq (G : Type) [Group G] [Fintype G] : List ℕ :=
  ((Finset.univ : Finset G).val.map orderOf).sort (· ≤ ·)

/-- `os(G)` dominates `os(H)`: the sequences have the same length and each entry of `os(G)` is at
least the corresponding entry of `os(H)`. -/
def Dominates (G H : Type) [Group G] [Fintype G] [Group H] [Fintype H] : Prop :=
  List.Forall₂ (fun a b => b ≤ a) (orderSeq G) (orderSeq H)

/-- Cameron and Dey, "On the order sequence of a group", arXiv:2310.06516, Question 8.5, in the
affirmative: if `G` and `H` are non-isomorphic non-abelian finite simple groups of the same order,
then `os(G)` dominates `os(H)` or `os(H)` dominates `os(G)`. -/
def Statement : Prop :=
  ∀ (G H : Type) [Group G] [Fintype G] [Group H] [Fintype H],
    IsSimpleGroup G → IsSimpleGroup H →
    (¬ ∀ a b : G, a * b = b * a) → (¬ ∀ a b : H, a * b = b * a) →
    Fintype.card G = Fintype.card H → ¬ Nonempty (G ≃* H) →
    Dominates G H ∨ Dominates H G

/-- The number of elements of order at most `m`. -/
noncomputable def numLE (G : Type) [Group G] [Fintype G] (m : ℕ) : ℕ :=
  (orderSeq G).countP (fun a => decide (a ≤ m))

theorem countP_le_of_forall₂ (m : ℕ) {l₁ l₂ : List ℕ}
    (h : List.Forall₂ (fun a b => b ≤ a) l₁ l₂) :
    l₁.countP (fun a => decide (a ≤ m)) ≤ l₂.countP (fun a => decide (a ≤ m)) := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    split_ifs <;> omega

theorem numLE_eq (G : Type) [Group G] [Fintype G] (m : ℕ) :
    numLE G m = Fintype.card {g : G // orderOf g ≤ m} := by
  classical
  unfold numLE orderSeq
  rw [← Multiset.coe_countP, Multiset.sort_eq, Multiset.countP_map, Fintype.card_subtype]
  simp [Finset.card_def, Finset.filter_val]

/-- Two groups of the same order are incomparable as soon as `H` has more elements of order at
most `2` than `G`... and `H` has an element whose order exceeds all element orders of `G`. -/
theorem incomparable {G H : Type} [Group G] [Fintype G] [Group H] [Fintype H] (M : ℕ)
    (hcard : Fintype.card G = Fintype.card H)
    (hinv : Fintype.card {g : G // orderOf g ≤ 2} < Fintype.card {h : H // orderOf h ≤ 2})
    (hG : ∀ g : G, orderOf g ≤ M) (hH : ∃ h : H, M < orderOf h) :
    ¬ (Dominates G H ∨ Dominates H G) := by
  rintro (h | h)
  · have h1 := countP_le_of_forall₂ M h
    change numLE G M ≤ numLE H M at h1
    rw [numLE_eq, numLE_eq] at h1
    obtain ⟨x, hx⟩ := hH
    have h2 : Fintype.card {h : H // orderOf h ≤ M} < Fintype.card H :=
      Fintype.card_subtype_lt (x := x) (by omega)
    have h3 : Fintype.card {g : G // orderOf g ≤ M} = Fintype.card G :=
      Fintype.card_congr (Equiv.subtypeUnivEquiv hG)
    omega
  · have h1 := countP_le_of_forall₂ 2 h
    change numLE H 2 ≤ numLE G 2 at h1
    rw [numLE_eq, numLE_eq] at h1
    omega

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- `Sp(6,5)`. -/
abbrev Sp65 : Type := Matrix.symplecticGroup (Fin 3) (ZMod 5)

/-- `PSp(6,5)`. -/
abbrev PSp65 : Type := Sp65 ⧸ Subgroup.center Sp65

/-- `Ω(7,5)`, the commutator subgroup of the orthogonal group of the standard form. -/
abbrev Om75 : Type := commutator (Matrix.orthogonalGroup (Fin 7) (ZMod 5))

noncomputable instance : Fintype PSp65 := Fintype.ofFinite _
noncomputable instance : Fintype Om75 := Fintype.ofFinite _

/-! The remaining facts, proved on paper in `writeup.md`. -/

theorem simple_PSp : IsSimpleGroup PSp65 := sorry
theorem simple_Om : IsSimpleGroup Om75 := sorry
theorem card_PSp : Fintype.card PSp65 = 228501000000000 := sorry
theorem card_Om : Fintype.card Om75 = 228501000000000 := sorry
theorem inv_PSp : 153969376 ≤ Fintype.card {g : PSp65 // orderOf g ≤ 2} := sorry
theorem inv_Om : Fintype.card {g : Om75 // orderOf g ≤ 2} ≤ 138345376 := sorry
theorem exists_big : ∃ g : PSp65, orderOf g = 130 := sorry
theorem order_Om (g : Om75) : orderOf g ≤ 129 := sorry

theorem not_comm_of_card {G : Type} [Group G] [Fintype G] (hs : IsSimpleGroup G)
    (hc : Fintype.card G = 228501000000000) : ¬ ∀ a b : G, a * b = b * a := by
  intro h
  let _ : CommGroup G := { ‹Group G› with mul_comm := h }
  have hp : (Nat.card G).Prime := IsSimpleGroup.prime_card
  rw [Nat.card_eq_fintype_card, hc] at hp
  exact absurd hp (by norm_num)

theorem solution : ¬ Statement := by
  intro S
  have hc : Fintype.card Om75 = Fintype.card PSp65 := by rw [card_Om, card_PSp]
  obtain ⟨x, hx⟩ := exists_big
  refine incomparable 129 hc ?_ order_Om ⟨x, by omega⟩
    (S Om75 PSp65 simple_Om simple_PSp (not_comm_of_card simple_Om card_Om)
      (not_comm_of_card simple_PSp card_PSp) hc ?_)
  · have := inv_PSp
    have := inv_Om
    omega
  · rintro ⟨e⟩
    have h1 := order_Om (e.symm x)
    rw [MulEquiv.orderOf_eq] at h1
    omega

end Swarm
