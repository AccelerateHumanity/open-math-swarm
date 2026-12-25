import Mathlib

namespace Swarm

open scoped Nat

/-- A class of finite labelled graphs: for each `n`, a set of graphs on `Fin n`. -/
abbrev GraphClass := ∀ n : ℕ, Set (SimpleGraph (Fin n))

/-- `C` is hereditary: closed under induced subgraphs and isomorphism, that is, under
pulling back along injections of the vertex sets. -/
def Hereditary (C : GraphClass) : Prop :=
  ∀ (m n : ℕ) (f : Fin m ↪ Fin n) (G : SimpleGraph (Fin n)), G ∈ C n → G.comap f ∈ C m

/-- `C` is small: `|C_n| ≤ n! c^n` for some constant `c` and all `n ≥ 1`. -/
def Small (C : GraphClass) : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, 1 ≤ n → (C n).ncard ≤ n ! * c ^ n

/-- The `r`-th power of `G`: distinct vertices are adjacent iff their distance is at most `r`
(`edist` is infinite between different components). -/
def power {V : Type*} (G : SimpleGraph V) (r : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ G.edist u v ≤ r
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [SimpleGraph.edist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `C^(r)`: the hereditary closure of the class of `r`-th powers of graphs in `C`. -/
def powerClass (C : GraphClass) (r : ℕ) : GraphClass := fun m =>
  {H | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (f : Fin m ↪ Fin n), G ∈ C n ∧ H = (power G r).comap f}

/-- Problem 8 of arXiv:2611.15299 (Sylvester, Zamaraev, Zhukovskii), answered affirmatively: for
every small hereditary class `C` and every `r`, the class `C^(r)` is small. -/
def Statement : Prop :=
  ∀ C : GraphClass, Hereditary C → Small C → ∀ r : ℕ, Small (powerClass C r)

/-- Theorem 1 of arXiv:2611.15299: every small hereditary class has linear neighbourhood
complexity. -/
def LinearNC : Prop :=
  ∀ C : GraphClass, Hereditary C → Small C → ∃ K : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G ∈ C n → ∀ A : Finset (Fin n), A.Nonempty →
      (Set.range fun v : Fin n => {a | a ∈ A ∧ G.Adj v a}).ncard ≤ K * A.card

section NC
open scoped Classical

/-- Weighted one-inclusion inequality. -/
lemma edge_sum {α : Type*} (U : Finset α) : ∀ (d : ℕ) (W : Finset α → ℕ),
    (∀ T ⊆ U, (∀ S ⊆ T, ∃ X ⊆ U, W X ≠ 0 ∧ X ∩ T = S) → T.card ≤ d) →
    ∑ a ∈ U, ∑ S ∈ (U.erase a).powerset, min (W S) (W (insert a S))
      ≤ d * ∑ S ∈ U.powerset, W S := by
  induction U using Finset.induction_on with
  | empty => intro d W _; simp
  | insert a U ha ih =>
    intro d W hW
    let W1 : Finset α → ℕ := fun S => max (W S) (W (insert a S))
    let W2 : Finset α → ℕ := fun S => min (W S) (W (insert a S))
    have h1 : ∑ x ∈ U, ∑ S ∈ (U.erase x).powerset, min (W1 S) (W1 (insert x S))
        ≤ d * ∑ S ∈ U.powerset, W1 S := by
      apply ih
      intro T hT hsh
      apply hW T (hT.trans (Finset.subset_insert _ _))
      intro S hS
      obtain ⟨X, hX, hne, hXS⟩ := hsh S hS
      have haT : a ∉ T := fun h => ha (hT h)
      by_cases h0 : W X = 0
      · refine ⟨insert a X, Finset.insert_subset_insert _ hX, ?_, ?_⟩
        · intro h; apply hne; simp [W1, h0, h]
        · rw [Finset.insert_inter_of_notMem haT, hXS]
      · exact ⟨X, hX.trans (Finset.subset_insert _ _), h0, hXS⟩
    have h2 : ∑ x ∈ U, ∑ S ∈ (U.erase x).powerset, min (W2 S) (W2 (insert x S))
        + ∑ S ∈ U.powerset, W2 S ≤ d * ∑ S ∈ U.powerset, W2 S := by
      by_cases hz : ∀ S ∈ U.powerset, W2 S = 0
      · have h3 := ih 0 W2 (by
          intro T hT hsh
          obtain ⟨X, hX, hne, -⟩ := hsh ∅ (Finset.empty_subset _)
          exact absurd (hz X (Finset.mem_powerset.2 hX)) hne)
        rw [Finset.sum_eq_zero hz] at h3 ⊢
        simpa using h3
      · push Not at hz
        have key : ∀ T ⊆ U, (∀ S ⊆ T, ∃ X ⊆ U, W2 X ≠ 0 ∧ X ∩ T = S) → T.card + 1 ≤ d := by
          intro T hT hsh
          have haT : a ∉ T := fun h => ha (hT h)
          rw [← Finset.card_insert_of_notMem haT]
          apply hW _ (Finset.insert_subset_insert _ hT)
          intro S hS
          have hS' : S.erase a ⊆ T := by
            intro x hx
            have := hS (Finset.mem_of_mem_erase hx)
            exact (Finset.mem_insert.1 this).resolve_left (Finset.ne_of_mem_erase hx)
          obtain ⟨X, hX, hne, hXS⟩ := hsh _ hS'
          have haX : a ∉ X := fun h => ha (hX h)
          have hne1 : W X ≠ 0 := fun h => hne (by simp [W2, h])
          have hne2 : W (insert a X) ≠ 0 := fun h => hne (by simp [W2, h])
          by_cases haS : a ∈ S
          · refine ⟨insert a X, Finset.insert_subset_insert _ hX, hne2, ?_⟩
            rw [← Finset.insert_inter_distrib, hXS, Finset.insert_erase haS]
          · refine ⟨X, hX.trans (Finset.subset_insert _ _), hne1, ?_⟩
            rw [Finset.inter_insert_of_notMem haX, hXS, Finset.erase_eq_of_notMem haS]
        obtain ⟨X0, hX0, hne0⟩ := hz
        have hd : 1 ≤ d := by
          have := key ∅ (Finset.empty_subset _) (fun S hS =>
            ⟨X0, Finset.mem_powerset.1 hX0, hne0, by
              rw [Finset.subset_empty.1 hS]; simp⟩)
          simpa using this
        have h3 := ih (d - 1) W2 (fun T hT hsh => by have := key T hT hsh; omega)
        obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at h3
        rw [add_mul, one_mul]; omega
    have h3 : ∑ S ∈ (insert a U).powerset, W S = ∑ S ∈ U.powerset, W1 S + ∑ S ∈ U.powerset, W2 S := by
      rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun S _ => (by simp only [W1, W2]; omega)
    rw [Finset.sum_insert ha, h3, mul_add, Finset.erase_insert ha]
    have h4 : ∑ x ∈ U, ∑ S ∈ ((insert a U).erase x).powerset, min (W S) (W (insert x S))
        ≤ ∑ x ∈ U, ∑ S ∈ (U.erase x).powerset, min (W1 S) (W1 (insert x S))
          + ∑ x ∈ U, ∑ S ∈ (U.erase x).powerset, min (W2 S) (W2 (insert x S)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x hx => ?_
      have hxa : a ≠ x := fun h => ha (h ▸ hx)
      rw [Finset.erase_insert_of_ne hxa, Finset.sum_powerset_insert
        (fun h => ha (Finset.mem_of_mem_erase h)), ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun S _ => ?_
      simp only [W1, W2]
      rw [Finset.insert_comm x a S]
      omega
    have h5 : ∑ S ∈ U.powerset, min (W S) (W (insert a S)) = ∑ S ∈ U.powerset, W2 S := rfl
    rw [h5]
    omega

/-- The weight in direction `a` of the partition of `β` by traces on `Q`. -/
noncomputable def gg {α β : Type*} [Fintype β] (N : β → Finset α) (Q : Finset α) (a : α) : ℕ :=
  ∑ S ∈ Q.powerset, min (Finset.univ.filter fun v => N v ∩ Q = S ∧ a ∉ N v).card
    (Finset.univ.filter fun v => N v ∩ Q = S ∧ a ∈ N v).card

lemma gg_sum {α β : Type*} [Fintype β] (N : β → Finset α) (d : ℕ)
    (hd : ∀ T : Finset α, (∀ S ⊆ T, ∃ v, N v ∩ T = S) → T.card ≤ d) (U : Finset α) :
    ∑ a ∈ U, gg N (U.erase a) a ≤ d * Fintype.card β := by
  have h := edge_sum U d (fun S => (Finset.univ.filter fun v => N v ∩ U = S).card) (by
    intro T hT hsh
    apply hd
    intro S hS
    obtain ⟨X, hX, hne, hXS⟩ := hsh S hS
    obtain ⟨v, hv⟩ := Finset.card_ne_zero.1 hne
    refine ⟨v, ?_⟩
    have hv := (Finset.mem_filter.1 hv).2
    rw [← hXS, ← hv, Finset.inter_assoc, Finset.inter_eq_right.2 hT])
  have h2 : ∑ S ∈ U.powerset, (Finset.univ.filter fun v => N v ∩ U = S).card = Fintype.card β := by
    rw [← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise (fun v _ => by
      simp)).symm
  rw [h2] at h
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun S hS => ?_
  have hS := Finset.mem_powerset.1 hS
  have haS : a ∉ S := fun h => absurd rfl (Finset.ne_of_mem_erase (hS h))
  congr 2
  · ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      rw [← h1]; ext x
      simp only [Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro ⟨h3, h4⟩; exact ⟨h3, fun h => h2 (h ▸ h3), h4⟩
      · rintro ⟨h3, -, h4⟩; exact ⟨h3, h4⟩
    · intro h1
      have hav : a ∉ N v := fun h => haS (h1 ▸ Finset.mem_inter.2 ⟨h, ha⟩)
      refine ⟨?_, hav⟩
      rw [← h1]; ext x
      simp only [Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro ⟨h3, -, h4⟩; exact ⟨h3, h4⟩
      · rintro ⟨h3, h4⟩; exact ⟨h3, fun h => hav (h ▸ h3), h4⟩
  · ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      rw [← h1]; ext x
      simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨h3, h4⟩
        by_cases hx : x = a
        · exact Or.inl hx
        · exact Or.inr ⟨h3, hx, h4⟩
      · rintro (rfl | ⟨h3, -, h4⟩)
        · exact ⟨h2, ha⟩
        · exact ⟨h3, h4⟩
    · intro h1
      have hav : a ∈ N v := (Finset.mem_inter.1 (h1 ▸ Finset.mem_insert_self a S)).1
      refine ⟨?_, hav⟩
      have : N v ∩ U.erase a = (N v ∩ U).erase a := by
        ext x; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
      rw [this, h1, Finset.erase_insert haS]

/-- A good set `Q` of size `j` exists by averaging. -/
lemma exists_Q {α β : Type*} [Fintype α] [Fintype β] (N : β → Finset α) (d : ℕ)
    (hd : ∀ T : Finset α, (∀ S ⊆ T, ∃ v, N v ∩ T = S) → T.card ≤ d) (j : ℕ)
    (hj : j ≤ Fintype.card α) :
    ∃ Q : Finset α, Q.card = j ∧
      (j + 1) * ∑ a, gg N Q a ≤ d * Fintype.card α * Fintype.card β := by
  by_contra hcon
  push Not at hcon
  have hz : ∀ Q : Finset α, ∀ a ∈ Q, gg N Q a = 0 := by
    intro Q a ha
    refine Finset.sum_eq_zero fun S _ => ?_
    by_cases haS : a ∈ S
    · have : (Finset.univ.filter fun v => N v ∩ Q = S ∧ a ∉ N v) = ∅ := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and, not_not]
        intro h; exact (Finset.mem_inter.1 (h ▸ haS)).1
      rw [this]; simp
    · have : (Finset.univ.filter fun v => N v ∩ Q = S ∧ a ∈ N v) = ∅ := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro h h2; exact haS (h ▸ Finset.mem_inter.2 ⟨h2, ha⟩)
      rw [this]; simp
  have hdc : ∑ Q ∈ (Finset.univ : Finset α).powersetCard j, ∑ a, gg N Q a
      = ∑ U ∈ (Finset.univ : Finset α).powersetCard (j + 1), ∑ a ∈ U, gg N (U.erase a) a := by
    have : ∀ Q ∈ (Finset.univ : Finset α).powersetCard j, ∑ a, gg N Q a = ∑ a ∈ Qᶜ, gg N Q a := by
      intro Q _
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha
      exact hz Q a (by simpa using ha)
    rw [Finset.sum_congr rfl this, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun x _ => ⟨insert x.2 x.1, x.2⟩) (fun x _ => ⟨x.1.erase x.2, x.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨Q, a⟩ h
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_compl] at h ⊢
      exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem h.2, h.1.2]⟩,
        Finset.mem_insert_self _ _⟩
    · rintro ⟨U, a⟩ h
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_compl] at h ⊢
      exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem h.2, h.1.2]; rfl⟩,
        Finset.notMem_erase _ _⟩
    · rintro ⟨Q, a⟩ h
      simp only [Finset.mem_sigma, Finset.mem_compl] at h
      simp [Finset.erase_insert h.2]
    · rintro ⟨U, a⟩ h
      simp only [Finset.mem_sigma] at h
      simp [Finset.insert_erase h.2]
    · rintro ⟨Q, a⟩ h
      simp only [Finset.mem_sigma, Finset.mem_compl] at h
      simp [Finset.erase_insert h.2]
  have hub : ∑ U ∈ (Finset.univ : Finset α).powersetCard (j + 1), ∑ a ∈ U, gg N (U.erase a) a
      ≤ (Fintype.card α).choose (j + 1) * (d * Fintype.card β) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun U _ => gg_sum N d hd U).trans ?_
    rw [Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]
  have hlb : (Fintype.card α).choose j * (d * Fintype.card α * Fintype.card β) <
      (j + 1) * ∑ Q ∈ (Finset.univ : Finset α).powersetCard j, ∑ a, gg N Q a := by
    rw [Finset.mul_sum]
    have hne : ((Finset.univ : Finset α).powersetCard j).Nonempty :=
      Finset.powersetCard_nonempty.2 (by simpa using hj)
    have := Finset.sum_lt_sum_of_nonempty hne (f := fun _ => d * Fintype.card α * Fintype.card β)
      (g := fun Q => (j + 1) * ∑ a, gg N Q a)
      (fun Q hQ => hcon Q (Finset.mem_powersetCard.1 hQ).2)
    simpa [Finset.card_powersetCard, Finset.card_univ] using this
  rw [hdc] at hlb
  have h1 := hlb.trans_le (Nat.mul_le_mul_left (j + 1) hub)
  have h2 := Nat.choose_succ_right_eq (Fintype.card α) j
  have h3 : (j + 1) * ((Fintype.card α).choose (j + 1) * (d * Fintype.card β))
      = (Fintype.card α).choose j * (d * (Fintype.card α - j) * Fintype.card β) := by
    calc _ = ((Fintype.card α).choose (j + 1) * (j + 1)) * (d * Fintype.card β) := by ring
      _ = _ := by rw [h2]; ring
  rw [h3] at h1
  refine absurd h1 (not_lt.2 ?_)
  gcongr
  omega

/-- Choice of representatives of the trace classes on `Q`. -/
lemma exists_rep {α β : Type*} [Fintype α] [Fintype β] (N : β → Finset α) (Q : Finset α) :
    ∃ rep : β → β, (∀ v, N (rep v) ∩ Q = N v ∩ Q) ∧
      (∀ v w, N v ∩ Q = N w ∩ Q → rep v = rep w) ∧
      ∑ v, (symmDiff (N v) (N (rep v))).card ≤ 2 * ∑ a, gg N Q a := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · exact ⟨id, fun v => hβ.elim v, fun v => hβ.elim v, by simp⟩
  let K : Finset α → Finset β := fun S => Finset.univ.filter fun v => N v ∩ Q = S
  let m : Finset α → α → ℕ := fun S a =>
    min (Finset.univ.filter fun v => N v ∩ Q = S ∧ a ∉ N v).card
      (Finset.univ.filter fun v => N v ∩ Q = S ∧ a ∈ N v).card
  have hsd : ∀ v w : β, (symmDiff (N v) (N w)).card
      = ∑ a, ((if a ∈ N v ∧ a ∉ N w then 1 else 0) + (if a ∉ N v ∧ a ∈ N w then 1 else 0)) := by
    intro v w
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter_add_sum_filter_not (symmDiff (N v) (N w)) (· ∈ N v),
      Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    congr 1
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext a; simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_univ, true_and]; tauto
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext a; simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_univ, true_and]; tauto
  have hw : ∀ S, (K S).Nonempty → ∃ w ∈ K S,
      ∑ v ∈ K S, (symmDiff (N v) (N w)).card ≤ 2 * ∑ a, m S a := by
    intro S hS
    apply Finset.exists_le_of_sum_le hS
    rw [Finset.sum_const, smul_eq_mul]
    simp only [hsd]
    have : ∑ w ∈ K S, ∑ v ∈ K S, ∑ a : α, ((if a ∈ N v ∧ a ∉ N w then 1 else 0)
        + (if a ∉ N v ∧ a ∈ N w then 1 else 0))
        = ∑ a, 2 * (((K S).filter fun v => a ∉ N v).card * ((K S).filter fun v => a ∈ N v).card) := by
      calc _ = ∑ w ∈ K S, ∑ a : α, ∑ v ∈ K S, ((if a ∈ N v ∧ a ∉ N w then 1 else 0)
        + (if a ∉ N v ∧ a ∈ N w then 1 else 0)) :=
            Finset.sum_congr rfl fun w _ => Finset.sum_comm
        _ = ∑ a : α, ∑ w ∈ K S, ∑ v ∈ K S, ((if a ∈ N v ∧ a ∉ N w then 1 else 0)
        + (if a ∉ N v ∧ a ∈ N w then 1 else 0)) := Finset.sum_comm
        _ = _ := by
          refine Finset.sum_congr rfl fun a _ => ?_
          have e1 : ∀ w v, (if a ∈ N v ∧ a ∉ N w then 1 else 0)
              = (if a ∉ N w then 1 else 0) * (if a ∈ N v then 1 else 0) := by
            intro w v; by_cases h1 : a ∈ N v <;> by_cases h2 : a ∈ N w <;> simp [h1, h2]
          have e2 : ∀ w v, (if a ∉ N v ∧ a ∈ N w then 1 else 0)
              = (if a ∈ N w then 1 else 0) * (if a ∉ N v then 1 else 0) := by
            intro w v; by_cases h1 : a ∈ N v <;> by_cases h2 : a ∈ N w <;> simp [h1, h2]
          simp only [Finset.sum_add_distrib, e1, e2]
          rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum, Finset.card_filter, Finset.card_filter]
          ring
    rw [this, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have hc : ((K S).filter fun v => a ∈ N v).card + ((K S).filter fun v => a ∉ N v).card
        = (K S).card := Finset.card_filter_add_card_filter_not _
    have hm : m S a = min ((K S).filter fun v => a ∉ N v).card ((K S).filter fun v => a ∈ N v).card := by
      simp only [m, K, Finset.filter_filter]
    rw [hm, ← hc]
    generalize ((K S).filter fun v => a ∉ N v).card = x
    generalize ((K S).filter fun v => a ∈ N v).card = y
    rcases le_total x y with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  have hne : ∀ v, (K (N v ∩ Q)).Nonempty := fun v => ⟨v, by simp [K]⟩
  choose! w hwm hws using hw
  refine ⟨fun v => w (N v ∩ Q), fun v => ?_, fun v u h => by simp only [h], ?_⟩
  · have := hwm _ (hne v)
    simpa [K] using this
  · have h1 : ∑ v, (symmDiff (N v) (N (w (N v ∩ Q)))).card
        = ∑ S ∈ Q.powerset, ∑ v ∈ K S, (symmDiff (N v) (N (w (N v ∩ Q)))).card :=
      (Finset.sum_fiberwise_of_maps_to (fun v _ => by simp) _).symm
    rw [h1]
    have h2 : ∑ a, gg N Q a = ∑ S ∈ Q.powerset, ∑ a, m S a := Finset.sum_comm
    rw [h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hS : (K S).Nonempty
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun v hv => ?_)) (hws S hS)
      have : N v ∩ Q = S := (Finset.mem_filter.1 hv).2
      rw [this]
    · rw [Finset.not_nonempty_iff_eq_empty.1 hS]; simp

/-- Hall-type selection: a set `X1` of nodes each owning `Δ` private hyperedges. -/
lemma exists_child {ξ β : Type*} (e : β → Finset ξ) (key : β → ξ) (hkey : ∀ v, key v ∈ e v)
    (Bg : Finset β) (V0 : Finset ξ) (hV0 : V0.Nonempty) (hinj : Set.InjOn e Bg)
    (hsub : ∀ v ∈ Bg, e v ⊆ V0) (Δ : ℕ) (hc : Δ * V0.card ≤ Bg.card) :
    ∃ X1 ⊆ V0, X1.Nonempty ∧ ∃ child : X1 → Fin Δ → β,
      (∀ x i, child x i ∈ Bg ∧ (x : ξ) ∈ e (child x i) ∧ key (child x i) ∈ X1) ∧
      ∀ x i x' i', e (child x i) ∩ X1 = e (child x' i') ∩ X1 → x = x' ∧ i = i' := by
  let F : Finset ξ → Finset (Finset ξ) := fun X => (Bg.filter fun v => key v ∈ X).image (e · ∩ X)
  let cand := V0.powerset.filter fun X => X.Nonempty ∧ Δ * X.card ≤ (F X).card
  have hcand : cand.Nonempty := by
    refine ⟨V0, Finset.mem_filter.2 ⟨Finset.mem_powerset_self _, hV0, hc.trans (le_of_eq ?_)⟩⟩
    have h1 : Bg.filter (fun v => key v ∈ V0) = Bg :=
      Finset.filter_true_of_mem fun v hv => hsub v hv (hkey v)
    simp only [F, h1]
    rw [Finset.card_image_of_injOn]
    intro v hv w hw h
    simp only [Finset.inter_eq_left.2 (hsub v hv), Finset.inter_eq_left.2 (hsub w hw)] at h
    exact hinj hv hw h
  obtain ⟨X1, hX1, hmin⟩ := Finset.exists_min_image cand Finset.card hcand
  obtain ⟨hX1V, hX1n, hX1c⟩ := Finset.mem_filter.1 hX1
  have hX1V := Finset.mem_powerset.1 hX1V
  have hF : ∀ Y ⊂ X1, (F Y).card ≤ Δ * Y.card := by
    intro Y hY
    rcases Y.eq_empty_or_nonempty with rfl | hYn
    · simp [F]
    · by_contra h
      have := hmin Y (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hY.1.trans hX1V), hYn, by omega⟩)
      exact absurd (Finset.card_lt_card hY) (by omega)
  have hall : ∀ s : Finset (X1 × Fin Δ),
      s.card ≤ (s.biUnion fun p => (F X1).filter fun τ => (p.1 : ξ) ∈ τ).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    let P : Finset ξ := s.image fun p => (p.1 : ξ)
    have hP : P ⊆ X1 := by
      intro x hx
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
      exact p.1.2
    have hPn : P.Nonempty := hs.image _
    have h1 : s.card ≤ P.card * Δ := by
      have : s.card ≤ (P ×ˢ (Finset.univ : Finset (Fin Δ))).card := by
        apply Finset.card_le_card_of_injOn (fun p => ((p.1 : ξ), p.2))
        · intro p hp
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_univ, and_true]
          exact Finset.mem_image_of_mem _ hp
        · rintro ⟨x, i⟩ _ ⟨y, k⟩ _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (Subtype.ext h.1) h.2
      simpa using this
    have h2 : (F X1) ⊆ (s.biUnion fun p => (F X1).filter fun τ => (p.1 : ξ) ∈ τ) ∪ F (X1 \ P) := by
      intro τ hτ
      by_cases h : ∃ x ∈ P, x ∈ τ
      · obtain ⟨x, hx, hxτ⟩ := h
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
        exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_filter.2 ⟨hτ, hxτ⟩⟩)
      · push Not at h
        apply Finset.mem_union_right
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hτ
        obtain ⟨hvB, hvk⟩ := Finset.mem_filter.1 hv
        refine Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨hvB, Finset.mem_sdiff.2 ⟨hvk, fun hk =>
          h _ hk (Finset.mem_inter.2 ⟨hkey v, hvk⟩)⟩⟩, ?_⟩
        ext x
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro ⟨a, b, -⟩; exact ⟨a, b⟩
        · rintro ⟨a, b⟩; exact ⟨a, b, fun hx => h x hx (Finset.mem_inter.2 ⟨a, b⟩)⟩
    have h3 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
    have h4 := hF (X1 \ P) (Finset.sdiff_ssubset hP hPn)
    have h5 := Finset.card_sdiff_add_card_eq_card hP
    have h6 : Δ * X1.card = Δ * (X1 \ P).card + P.card * Δ := by rw [← h5]; ring
    omega
  obtain ⟨f, hfi, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).1 hall
  have hv : ∀ p : X1 × Fin Δ, ∃ v ∈ Bg, key v ∈ X1 ∧ e v ∩ X1 = f p := by
    intro p
    obtain ⟨v, hv, h⟩ := Finset.mem_image.1 (Finset.mem_filter.1 (hf p)).1
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
    exact ⟨v, h1, h2, h⟩
  choose g hg1 hg2 hg3 using hv
  refine ⟨X1, hX1V, hX1n, fun x i => g (x, i), fun x i => ⟨hg1 _, ?_, hg2 _⟩, ?_⟩
  · have := (Finset.mem_filter.1 (hf (x, i))).2
    rw [← hg3] at this
    exact (Finset.mem_inter.1 this).1
  · intro x i x' i' h
    rw [hg3, hg3] at h
    have := hfi h
    simpa using this

/-- Growing a connected set of nodes; `J` records the connecting (node, child) pairs. -/
inductive Grow {ξ ι : Type*} (r : ξ → ι → ξ → Prop) (x0 : ξ) : Finset ξ → Finset (ξ × ι) → Prop
  | base : Grow r x0 {x0} ∅
  | step (S : Finset ξ) (J : Finset (ξ × ι)) (x : ξ) (i : ι) (y : ξ) :
      Grow r x0 S J → x ∈ S → y ∉ S → r x i y → Grow r x0 (insert y S) (insert (x, i) J)

lemma Grow.card_le {ξ ι : Type*} {r : ξ → ι → ξ → Prop} {x0 : ξ} {S J} (h : Grow r x0 S J) :
    J.card ≤ S.card := by
  induction h with
  | base => simp
  | step S J x i y _ _ hy _ ih =>
    rw [Finset.card_insert_of_notMem hy]
    exact (Finset.card_insert_le _ _).trans (by omega)

lemma Grow.mem {ξ ι : Type*} {r : ξ → ι → ξ → Prop} {x0 : ξ} {S J} (h : Grow r x0 S J) :
    x0 ∈ S ∧ ∀ p ∈ J, p.1 ∈ S := by
  induction h with
  | base => simp
  | step S J x i y _ hx _ _ ih =>
    refine ⟨Finset.mem_insert_of_mem ih.1, fun p hp => ?_⟩
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact Finset.mem_insert_of_mem hx
    · exact Finset.mem_insert_of_mem (ih.2 p hp)

/-- A maximal grown set inside a finite set is closed. -/
lemma exists_grow {ξ ι : Type*} (r : ξ → ι → ξ → Prop) (X1 : Finset ξ) (x0 : ξ) (h0 : x0 ∈ X1)
    (hr : ∀ x i y, r x i y → y ∈ X1) :
    ∃ U J, Grow r x0 U J ∧ U ⊆ X1 ∧ ∀ x ∈ U, ∀ i y, r x i y → y ∈ U := by
  let cand := X1.powerset.filter fun S => ∃ J, Grow r x0 S J
  obtain ⟨U, hU, hmax⟩ := Finset.exists_max_image cand Finset.card
    ⟨{x0}, Finset.mem_filter.2 ⟨by simpa using h0, ∅, Grow.base⟩⟩
  obtain ⟨hU1, J, hJ⟩ := Finset.mem_filter.1 hU
  have hU1 := Finset.mem_powerset.1 hU1
  refine ⟨U, J, hJ, hU1, fun x hx i y hxy => ?_⟩
  by_contra hy
  have := hmax (insert y U) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2
    (Finset.insert_subset (hr _ _ _ hxy) hU1), _, Grow.step U J x i y hJ hx hy hxy⟩)
  rw [Finset.card_insert_of_notMem hy] at this
  omega

/-- Counting homomorphisms along a grown set. -/
lemma grow_count {ξ ι Y κ : Type*} [Fintype Y] {r : ξ → ι → ξ → Prop} {x0 : ξ} {S J}
    (h : Grow r x0 S J) (T : Y → Finset Y) (D : ℕ) (hD : 1 ≤ D) (hT : ∀ y, (T y).card ≤ D)
    (ph : κ → ξ → Y) : ∀ Φ : Finset κ,
    (∀ q ∈ Φ, ∀ p ∈ J, ∀ y, r p.1 p.2 y → ph q y ∈ T (ph q p.1)) →
    (∀ q ∈ Φ, ∀ q' ∈ Φ, (∀ x ∈ S, ph q x = ph q' x) → q = q') →
    Φ.card ≤ Fintype.card Y * D ^ S.card := by
  induction h with
  | base =>
    intro Φ _ hdet
    have : Φ.card ≤ (Finset.univ : Finset Y).card :=
      Finset.card_le_card_of_injOn (fun q => ph q x0) (fun _ _ => by simp)
        (fun q hq q' hq' h => hdet q hq q' hq' (by simpa using h))
    rw [Finset.card_univ] at this
    exact this.trans (Nat.le_mul_of_pos_right _ (by positivity))
  | step S J x i y _ hx hy hxy ih =>
    intro Φ hhom hdet
    have hidx : ∀ z, ∃ g : Y → Fin D, Set.InjOn g (T z) := by
      intro z
      refine ⟨fun y => if h : y ∈ T z then Fin.castLE (hT z) ((T z).equivFin ⟨y, h⟩) else ⟨0, hD⟩, ?_⟩
      intro y hy y' hy' h
      have hy := Finset.mem_coe.1 hy
      have hy' := Finset.mem_coe.1 hy'
      simp only [hy, hy', dite_true] at h
      have := (T z).equivFin.injective (Fin.castLE_injective _ h)
      simpa using this
    choose idx hidx using hidx
    have h1 := Finset.card_le_mul_card_image_of_maps_to (s := Φ)
      (t := (Finset.univ : Finset (Fin D))) (f := fun q => idx (ph q x) (ph q y))
      (fun _ _ => Finset.mem_univ _) (Fintype.card Y * D ^ S.card) (by
        intro k _
        apply ih
        · intro q hq p hp
          exact hhom q (Finset.mem_filter.1 hq).1 p (Finset.mem_insert_of_mem hp)
        · intro q hq q' hq' hag
          obtain ⟨hqa, hk⟩ := Finset.mem_filter.1 hq
          obtain ⟨hqb, hk'⟩ := Finset.mem_filter.1 hq'
          apply hdet q hqa q' hqb
          intro z hz
          rcases Finset.mem_insert.1 hz with rfl | hz
          · have m1 := hhom q hqa _ (Finset.mem_insert_self _ _) _ hxy
            have m2 := hhom q' hqb _ (Finset.mem_insert_self _ _) _ hxy
            simp only at m1 m2
            rw [← hag x hx] at m2 hk'
            exact hidx _ m1 m2 (hk.trans hk'.symm)
          · exact hag z hz)
    rw [Finset.card_insert_of_notMem hy, pow_succ]
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    calc _ ≤ _ := h1
      _ = _ := by ring

/-- A set of rows distinguished by the columns is distinguished by few columns (Bondy), and
these columns are in turn pairwise distinguished. -/
lemma exists_distinguish {α β : Type*} (N : β → Finset α) (R0 : Finset β) (Q : Finset α)
    (h : ∀ r ∈ R0, ∀ r' ∈ R0, N r ∩ Q = N r' ∩ Q → r = r') :
    ∃ Q0 ⊆ Q, Q0.card ≤ R0.card ∧ (∀ r ∈ R0, ∀ r' ∈ R0, N r ∩ Q0 = N r' ∩ Q0 → r = r') ∧
      ∀ q ∈ Q0, ∀ q' ∈ Q0, (∀ r ∈ R0, q ∈ N r ↔ q' ∈ N r) → q = q' := by
  -- a minimal distinguishing subset
  let good : Finset α → Prop := fun X => ∀ r ∈ R0, ∀ r' ∈ R0, N r ∩ X = N r' ∩ X → r = r'
  -- grow: `X` together with at least `|X|+1` traces
  let cand := Q.powerset.filter fun X => X.card ≤ (R0.image fun r => N r ∩ X).card ∧
    ∀ q ∈ X, ∀ q' ∈ X, (∀ r ∈ R0, q ∈ N r ↔ q' ∈ N r) → q = q'
  obtain ⟨X, hX, hmax⟩ := Finset.exists_max_image cand Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨by simp, by simp, by simp⟩⟩
  obtain ⟨hXQ, hXc, hXd⟩ := Finset.mem_filter.1 hX
  have hXQ := Finset.mem_powerset.1 hXQ
  refine ⟨X, hXQ, hXc.trans Finset.card_image_le, ?_, hXd⟩
  intro r hr r' hr' hrr
  by_contra hne
  have h1 : N r ∩ Q ≠ N r' ∩ Q := fun h' => hne (h r hr r' hr' h')
  obtain ⟨q, hq⟩ : ∃ q ∈ Q, ¬ (q ∈ N r ↔ q ∈ N r') := by
    by_contra hcon
    push Not at hcon
    apply h1
    ext x
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨a, b⟩; exact ⟨(hcon x b).1 a, b⟩
    · rintro ⟨a, b⟩; exact ⟨(hcon x b).2 a, b⟩
  obtain ⟨hqQ, hq⟩ := hq
  have hsep : ∀ z ∈ X, (z ∈ N r ↔ z ∈ N r') := by
    intro z hz
    have := Finset.ext_iff.1 hrr z
    simpa [hz] using this
  have hqX : q ∉ X := fun h' => hq (hsep q h')
  have := hmax (insert q X) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2
    (Finset.insert_subset hqQ hXQ), ?_, ?_⟩)
  · rw [Finset.card_insert_of_notMem hqX] at this; omega
  · rw [Finset.card_insert_of_notMem hqX]
    -- the trace map to `X` is not injective on traces on `insert q X`
    have himg : (R0.image fun r => N r ∩ X) = (R0.image fun r => N r ∩ insert q X).image (· ∩ X) := by
      rw [Finset.image_image]
      apply Finset.image_congr
      intro z _
      simp only [Function.comp]
      rw [Finset.inter_assoc, Finset.inter_eq_right.2 (Finset.subset_insert q X)]
    have hlt : (R0.image fun r => N r ∩ X).card < (R0.image fun r => N r ∩ insert q X).card := by
      rw [himg]
      refine lt_of_le_of_ne Finset.card_image_le fun heq => ?_
      have hi := Finset.card_image_iff.1 heq
      have := hi (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hr))
        (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hr')) (by
          simp only
          rw [Finset.inter_assoc, Finset.inter_assoc,
            Finset.inter_eq_right.2 (Finset.subset_insert q X), hrr])
      have := Finset.ext_iff.1 this q
      simp only [Finset.mem_inter, Finset.mem_insert_self, and_true] at this
      exact hq this
    omega
  · intro z hz z' hz' hzz
    rcases Finset.mem_insert.1 hz with rfl | hzX <;> rcases Finset.mem_insert.1 hz' with rfl | hzX'
    · rfl
    · exact absurd ((hzz r hr).trans ((hsep z' hzX').trans (hzz r' hr').symm)) hq
    · exact absurd ((hzz r hr).symm.trans ((hsep z hzX).trans (hzz r' hr'))) hq
    · exact hXd z hzX z' hzX' hzz

/-- The hyperedge of `v`: its representative together with its defect. -/
noncomputable def nod {α β : Type*} (N : β → Finset α) (rep : β → β) (v : β) : Finset (β ⊕ α) :=
  insert (Sum.inl (rep v)) ((symmDiff (N v) (N (rep v))).image Sum.inr)

lemma inl_mem_nod {α β : Type*} (N : β → Finset α) (rep : β → β) (v r : β) :
    Sum.inl r ∈ nod N rep v ↔ r = rep v := by simp [nod]

lemma inr_mem_nod {α β : Type*} (N : β → Finset α) (rep : β → β) (v : β) (a : α) :
    Sum.inr a ∈ nod N rep v ↔ ¬ (a ∈ N v ↔ a ∈ N (rep v)) := by
  simp [nod, Finset.mem_symmDiff]; tauto

/-- The decoding of hyperedges from a labelled bipartite graph and a few marked sets. -/
noncomputable def ed {a b : ℕ} (ρ : Fin a → Fin b → Prop) (SR : Finset (Fin b))
    (SQ SA : Finset (Fin a)) (j : Fin b) : Finset (Fin b ⊕ Fin a) :=
  ((SR.filter fun j' => ∀ i ∈ SQ, (ρ i j' ↔ ρ i j)).image Sum.inl) ∪
  ((SA.filter fun i => ∃ j' ∈ SR, (∀ i' ∈ SQ, (ρ i' j' ↔ ρ i' j)) ∧ ¬ (ρ i j ↔ ρ i j')).image Sum.inr)

/-- Labelled copies of a bipartite graph extending a core number at most exponentially many. -/
lemma embed {α β : Type*} [Fintype α] [Fintype β] (N : β → Finset α) (rep : β → β)
    (Q : Finset α) (hrep : ∀ v, N (rep v) ∩ Q = N v ∩ Q)
    (Δ t : ℕ) (hΔ : 1 ≤ Δ) (ht : 1 ≤ t) (X1 U : Finset (β ⊕ α)) (J : Finset ((β ⊕ α) × Fin Δ))
    (x0 : β ⊕ α) (ch : β ⊕ α → Fin Δ → β)
    (hgrow : Grow (fun x i y => y ∈ nod N rep (ch x i) ∩ X1) x0 U J)
    (hcl : ∀ x ∈ U, ∀ i, ∀ y ∈ nod N rep (ch x i) ∩ X1, y ∈ U) (hUX : U ⊆ X1)
    (hchm : ∀ x ∈ U, ∀ i, x ∈ nod N rep (ch x i))
    (hkey : ∀ x ∈ U, ∀ i, Sum.inl (rep (ch x i)) ∈ X1)
    (hinj : ∀ x ∈ U, ∀ i, ∀ x' ∈ U, ∀ i',
      nod N rep (ch x i) ∩ X1 = nod N rep (ch x' i') ∩ X1 → x = x' ∧ i = i')
    (htb : ∀ x ∈ U, ∀ i, (nod N rep (ch x i)).card ≤ t)
    (R0 : Finset β) (hR0 : ∀ r, r ∈ R0 ↔ Sum.inl r ∈ U)
    (A0 : Finset α) (hA0 : ∀ u, u ∈ A0 ↔ Sum.inr u ∈ U)
    (Q0 : Finset α) (hQ0 : Q0 ⊆ Q)
    (hdis : ∀ r ∈ R0, ∀ r' ∈ R0, N r ∩ Q0 = N r' ∩ Q0 → r = r')
    (hdual : ∀ q ∈ Q0, ∀ q' ∈ Q0, (∀ r ∈ R0, q ∈ N r ↔ q' ∈ N r) → q = q')
    (a b : ℕ) (hb : 0 < b) (ρ : Fin a → Fin b → Prop)
    (Φ : Finset ((Fin a → α) × (Fin b → β)))
    (h1 : ∀ q ∈ Φ, Function.Injective q.1) (h2 : ∀ q ∈ Φ, Function.Injective q.2)
    (h3 : ∀ q ∈ Φ, ∀ u, u ∈ A0 ∪ Q0 ↔ ∃ i, q.1 i = u)
    (h4 : ∀ q ∈ Φ, ∀ j, q.2 j ∈ ((U ×ˢ Finset.univ).image fun p => ch p.1 p.2) ∪ R0)
    (h5 : ∀ q ∈ Φ, ∀ v ∈ (J.image fun p => ch p.1 p.2) ∪ R0, ∃ j, q.2 j = v)
    (h6 : ∀ q ∈ Φ, ∀ i j, ρ i j ↔ q.1 i ∈ N (q.2 j)) :
    Φ.card ≤ t ^ U.card * ((b + a) * (Δ * t) ^ U.card) * (2 ^ b * (2 ^ a * (2 ^ a * 2 ^ b))) := by
  have hYne : Nonempty (Fin b ⊕ Fin a) := ⟨Sum.inl ⟨0, hb⟩⟩
  let val : (Fin a → α) × (Fin b → β) → Fin b ⊕ Fin a → β ⊕ α := fun q => Sum.map q.2 q.1
  have hvali : ∀ q ∈ Φ, Function.Injective (val q) := fun q hq =>
    Sum.map_injective.2 ⟨h2 q hq, h1 q hq⟩
  let ph : (Fin a → α) × (Fin b → β) → β ⊕ α → Fin b ⊕ Fin a := fun q => Function.invFun (val q)
  have hph : ∀ q ∈ Φ, ∀ x ∈ U, val q (ph q x) = x := by
    intro q hq x hx
    apply Function.invFun_eq
    rcases x with r | u
    · obtain ⟨j, hj⟩ := h5 q hq r (Finset.mem_union_right _ ((hR0 r).2 hx))
      exact ⟨Sum.inl j, by simp [val, hj]⟩
    · obtain ⟨i, hi⟩ := (h3 q hq u).1 (Finset.mem_union_left _ ((hA0 u).2 hx))
      exact ⟨Sum.inr i, by simp [val, hi]⟩
  have hrepR : ∀ x ∈ U, ∀ i, rep (ch x i) ∈ R0 := fun x hx i =>
    (hR0 _).2 (hcl x hx i _ (Finset.mem_inter.2 ⟨(inl_mem_nod _ _ _ _).2 rfl, hkey x hx i⟩))
  have hQ0tr : ∀ v, N (rep v) ∩ Q0 = N v ∩ Q0 := by
    intro v
    have := congrArg (· ∩ Q0) (hrep v)
    simpa only [Finset.inter_assoc, Finset.inter_eq_right.2 hQ0] using this
  -- decoding of the hyperedges
  have hed : ∀ q ∈ Φ, ∀ j, ∀ x ∈ U, ∀ i0, q.2 j = ch x i0 → ∀ y,
      y ∈ ed ρ (Finset.univ.filter fun j => q.2 j ∈ R0) (Finset.univ.filter fun i => q.1 i ∈ Q0)
        (Finset.univ.filter fun i => q.1 i ∈ A0) j ↔ val q y ∈ nod N rep (q.2 j) ∩ U := by
    intro q hq j x hx i0 hj y
    have hrj : rep (q.2 j) ∈ R0 := hj ▸ hrepR x hx i0
    have hdec : ∀ j', (q.2 j' ∈ R0 ∧ ∀ i, q.1 i ∈ Q0 → (ρ i j' ↔ ρ i j)) ↔ q.2 j' = rep (q.2 j) := by
      intro j'
      constructor
      · rintro ⟨hj', hall⟩
        apply hdis _ hj' _ hrj
        rw [hQ0tr]
        ext u
        simp only [Finset.mem_inter]
        have : u ∈ Q0 → (u ∈ N (q.2 j') ↔ u ∈ N (q.2 j)) := by
          intro hu
          obtain ⟨i, rfl⟩ := (h3 q hq u).1 (Finset.mem_union_right _ hu)
          rw [← h6 q hq, ← h6 q hq]; exact hall i hu
        tauto
      · intro h
        refine ⟨h ▸ hrj, fun i hi => ?_⟩
        rw [h6 q hq, h6 q hq, h]
        have := Finset.ext_iff.1 (hQ0tr (q.2 j)) (q.1 i)
        simpa [hi] using this
    rcases y with j' | i
    · simp only [ed, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Sum.inl.injEq, exists_eq_right, reduceCtorEq, and_false, exists_false, or_false,
        val, Sum.map_inl, Finset.mem_inter, inl_mem_nod]
      rw [hdec j']
      constructor
      · intro h; exact ⟨h, by rw [h]; exact (hR0 _).1 hrj⟩
      · exact fun h => h.1
    · simp only [ed, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Sum.inr.injEq, exists_eq_right, reduceCtorEq, and_false, exists_false, false_or,
        val, Sum.map_inr, Finset.mem_inter, inr_mem_nod]
      rw [← hA0]
      constructor
      · rintro ⟨hi, j', hj', hall, hne⟩
        have := (hdec j').1 ⟨hj', hall⟩
        rw [h6 q hq, h6 q hq, this] at hne
        exact ⟨hne, hi⟩
      · rintro ⟨hne, hi⟩
        obtain ⟨j', hj'⟩ := h5 q hq _ (Finset.mem_union_right _ hrj)
        have := (hdec j').2 hj'
        refine ⟨hi, j', this.1, this.2, ?_⟩
        rw [h6 q hq, h6 q hq, hj']; exact hne
  -- the bipartite traces determine the reservoir
  have hdiv : ∀ x ∈ U, ∀ i, ∀ x' ∈ U, ∀ i',
      (∀ u ∈ A0 ∪ Q0, u ∈ N (ch x i) ↔ u ∈ N (ch x' i')) → ch x i = ch x' i' := by
    intro x hx i x' hx' i' h
    have hr : rep (ch x i) = rep (ch x' i') := by
      apply hdis _ (hrepR x hx i) _ (hrepR x' hx' i')
      rw [hQ0tr, hQ0tr]
      ext u
      simp only [Finset.mem_inter]
      have := fun hu => h u (Finset.mem_union_right _ hu)
      tauto
    have hn : ∀ y ∈ U, (y ∈ nod N rep (ch x i) ↔ y ∈ nod N rep (ch x' i')) := by
      rintro (r | u) hy
      · rw [inl_mem_nod, inl_mem_nod, hr]
      · rw [inr_mem_nod, inr_mem_nod, hr, h u (Finset.mem_union_left _ ((hA0 u).2 hy))]
    have := hinj x hx i x' hx' i' (by
      ext y
      constructor
      · intro hy
        have hyU := hcl x hx i y hy
        exact Finset.mem_inter.2 ⟨(hn y hyU).1 (Finset.mem_inter.1 hy).1, hUX hyU⟩
      · intro hy
        have hyU := hcl x' hx' i' y hy
        exact Finset.mem_inter.2 ⟨(hn y hyU).2 (Finset.mem_inter.1 hy).1, hUX hyU⟩)
    rw [this.1, this.2]
  have hgm := hgrow.mem
  -- parents
  have hpar : ∃ par : β → β ⊕ α, ∀ x ∈ U, ∀ i, par (ch x i) = x := by
    refine ⟨fun v => if h : ∃ x ∈ U, ∃ i, ch x i = v then h.choose else x0, fun x hx i => ?_⟩
    have h : ∃ x' ∈ U, ∃ i', ch x' i' = ch x i := ⟨x, hx, i, rfl⟩
    simp only [h, dite_true]
    obtain ⟨hm, i', hi'⟩ := h.choose_spec
    exact (hinj _ hm i' x hx i (by rw [hi'])).1
  obtain ⟨par, hpar⟩ := hpar
  -- stage 1: the marked sets
  let key : (Fin a → α) × (Fin b → β) →
      Finset (Fin b) × Finset (Fin a) × Finset (Fin a) × Finset (Fin b) := fun q =>
    (Finset.univ.filter fun j => q.2 j ∈ R0, Finset.univ.filter fun i => q.1 i ∈ Q0,
      Finset.univ.filter fun i => q.1 i ∈ A0,
      Finset.univ.filter fun j => q.2 j ∈ J.image fun p => ch p.1 p.2)
  have hst1 := Finset.card_le_mul_card_image_of_maps_to (s := Φ) (t := Finset.univ) (f := key)
    (fun _ _ => Finset.mem_univ _) (t ^ U.card * ((b + a) * (Δ * t) ^ U.card)) ?_
  · refine hst1.trans (le_of_eq ?_)
    simp [Finset.card_univ, Fintype.card_prod, Fintype.card_finset]
  rintro ⟨SR, SQ, SA, SB⟩ -
  set Φ1 := Φ.filter fun q => key q = (SR, SQ, SA, SB) with hΦ1
  have hk : ∀ q ∈ Φ1, q ∈ Φ ∧ (Finset.univ.filter fun j => q.2 j ∈ R0) = SR ∧
      (Finset.univ.filter fun i => q.1 i ∈ Q0) = SQ ∧
      (Finset.univ.filter fun i => q.1 i ∈ A0) = SA ∧
      (Finset.univ.filter fun j => q.2 j ∈ J.image fun p => ch p.1 p.2) = SB := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
    simp only [key, Prod.mk.injEq] at hq2
    exact ⟨hq1, hq2⟩
  rcases Φ1.eq_empty_or_nonempty with he | ⟨q0, hq0⟩
  · rw [he]; simp
  have hSB : ∀ q ∈ Φ1, ∀ j ∈ SB, ∃ p ∈ J, q.2 j = ch p.1 p.2 := by
    intro q hq j hj
    obtain ⟨-, -, -, -, h⟩ := hk q hq
    rw [← h] at hj
    obtain ⟨p, hp, hpj⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hj).2
    exact ⟨p, hp, hpj.symm⟩
  have hed1 : ∀ q ∈ Φ1, ∀ j ∈ SB, ∀ y,
      y ∈ ed ρ SR SQ SA j ↔ val q y ∈ nod N rep (q.2 j) ∩ U := by
    intro q hq j hj y
    obtain ⟨p, hp, hpj⟩ := hSB q hq j hj
    obtain ⟨hqΦ, e1, e2, e3, -⟩ := hk q hq
    have := hed q hqΦ j p.1 (hgm.2 p hp) p.2 hpj y
    rwa [e1, e2, e3] at this
  have hedc : ∀ j ∈ SB, (ed ρ SR SQ SA j).card ≤ t := by
    intro j hj
    obtain ⟨p, hp, hpj⟩ := hSB q0 hq0 j hj
    refine le_trans ?_ (htb p.1 (hgm.2 p hp) p.2)
    rw [← hpj]
    exact Finset.card_le_card_of_injOn (val q0)
      (fun y hy => (Finset.mem_inter.1 ((hed1 q0 hq0 j hj y).1 hy)).1)
      ((hvali q0 (hk q0 hq0).1).injOn)
  have hSBc : SB.card ≤ U.card := by
    refine le_trans ?_ hgrow.card_le
    refine le_trans ?_ (Finset.card_image_le (s := J) (f := fun p => ch p.1 p.2))
    refine Finset.card_le_card_of_injOn q0.2 (fun j hj => ?_) (h2 q0 (hk q0 hq0).1).injOn
    obtain ⟨p, hp, hpj⟩ := hSB q0 hq0 j hj
    rw [hpj]
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨p, hp, rfl⟩)
  -- stage 2: the parents of the connectors
  let pi : (Fin a → α) × (Fin b → β) → Fin b → Option (Fin b ⊕ Fin a) := fun q j =>
    if j ∈ SB then some (ph q (par (q.2 j))) else none
  let P : Finset (Fin b → Option (Fin b ⊕ Fin a)) :=
    Fintype.piFinset fun j => if j ∈ SB then (ed ρ SR SQ SA j).image some else {none}
  have hPc : P.card ≤ t ^ U.card := by
    rw [Fintype.card_piFinset]
    calc _ ≤ ∏ j : Fin b, if j ∈ SB then t else 1 := by
          refine Finset.prod_le_prod fun j _ => ?_
          by_cases hj : j ∈ SB
          · simp only [hj, ite_true]; exact Finset.card_image_le.trans (hedc j hj)
          · simp [hj]
      _ = t ^ SB.card := by simp [Finset.prod_ite]
      _ ≤ _ := Nat.pow_le_pow_right ht hSBc
  have hst2 := Finset.card_le_mul_card_image_of_maps_to (s := Φ1) (t := P) (f := pi) (by
    intro q hq
    refine Fintype.mem_piFinset.2 fun j => ?_
    by_cases hj : j ∈ SB
    · simp only [pi, hj, ite_true]
      obtain ⟨p, hp, hpj⟩ := hSB q hq j hj
      have hpU := hgm.2 p hp
      apply Finset.mem_image_of_mem
      rw [hed1 q hq j hj, hpj, hpar _ hpU, hph q (hk q hq).1 _ hpU]
      exact Finset.mem_inter.2 ⟨hchm _ hpU _, hpU⟩
    · simp [pi, hj]) ((b + a) * (Δ * t) ^ U.card) ?_
  · calc _ ≤ _ := hst2
      _ ≤ ((b + a) * (Δ * t) ^ U.card) * t ^ U.card := by gcongr
      _ = _ := by ring
  intro pi0 _
  set Φ2 := Φ1.filter fun q => pi q = pi0 with hΦ2
  rcases Φ2.eq_empty_or_nonempty with he | ⟨q1, hq1⟩
  · rw [he]; simp
  let T : Fin b ⊕ Fin a → Finset (Fin b ⊕ Fin a) := fun y =>
    (SB.filter fun j => pi0 j = some y).biUnion fun j => ed ρ SR SQ SA j
  have hT : ∀ y, (T y).card ≤ Δ * t := by
    intro y
    refine (Finset.card_biUnion_le_card_mul _ _ t fun j hj =>
      hedc j (Finset.mem_filter.1 hj).1).trans ?_
    gcongr
    obtain ⟨hq1', hq1p⟩ := Finset.mem_filter.1 hq1
    have : (Finset.univ.image (ch (val q1 y))).card ≤ Δ :=
      Finset.card_image_le.trans (by simp)
    refine le_trans ?_ this
    refine Finset.card_le_card_of_injOn q1.2 (fun j hj => ?_) (h2 q1 (hk q1 hq1').1).injOn
    obtain ⟨hj, hjy⟩ := Finset.mem_filter.1 hj
    obtain ⟨p, hp, hpj⟩ := hSB q1 hq1' j hj
    have hpU := hgm.2 p hp
    rw [← hq1p] at hjy
    simp only [pi, hj, ite_true, Option.some.injEq, hpj, hpar _ hpU] at hjy
    rw [← hjy, hph q1 (hk q1 hq1').1 _ hpU, hpj]
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hfin := grow_count hgrow T (Δ * t) (Nat.mul_pos hΔ ht) hT ph Φ2 ?_ ?_
  · simpa using hfin
  · intro q hq p hp y hy
    obtain ⟨hq', hqp⟩ := Finset.mem_filter.1 hq
    obtain ⟨hqΦ, -, -, -, e4⟩ := hk q hq'
    have hpU := hgm.2 p hp
    have hyU := hcl _ hpU _ y hy
    obtain ⟨j, hj⟩ := h5 q hqΦ (ch p.1 p.2)
      (Finset.mem_union_left _ (Finset.mem_image.2 ⟨p, hp, rfl⟩))
    have hjS : j ∈ SB := by
      rw [← e4]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_image.2 ⟨p, hp, hj.symm⟩⟩
    refine Finset.mem_biUnion.2 ⟨j, Finset.mem_filter.2 ⟨hjS, ?_⟩, ?_⟩
    · rw [← hqp]; simp only [pi, hjS, ite_true, hj, hpar _ hpU]
    · rw [hed1 q hq' j hjS, hph q hqΦ y hyU, hj]
      exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hy).1, hyU⟩
  · intro q hq q' hq' hag
    obtain ⟨hqa, -⟩ := Finset.mem_filter.1 hq
    obtain ⟨hqb, -⟩ := Finset.mem_filter.1 hq'
    obtain ⟨hqΦ, e1, e2, e3, -⟩ := hk q hqa
    obtain ⟨hqΦ', e1', e2', e3', -⟩ := hk q' hqb
    have hgen : ∀ x ∈ U, ∀ y, val q y = x → val q' y = x := by
      intro x hx y hy
      have : ph q x = y := hvali q hqΦ (by rw [hph q hqΦ x hx, hy])
      rw [← this, hag x hx, hph q' hqΦ' x hx]
    have hR : ∀ j, q.2 j ∈ R0 → q'.2 j = q.2 j := by
      intro j hj
      have := hgen _ ((hR0 _).1 hj) (Sum.inl j) rfl
      simpa [val] using this
    have hA : ∀ i, q'.1 i = q.1 i := by
      intro i
      rcases Finset.mem_union.1 ((h3 q hqΦ _).2 ⟨i, rfl⟩) with hi | hi
      · have := hgen _ ((hA0 _).1 hi) (Sum.inr i) rfl
        simpa [val] using this
      · have hi' : q'.1 i ∈ Q0 := by
          have : i ∈ SQ := by rw [← e2]; simpa using hi
          rw [← e2'] at this; simpa using this
        apply hdual _ hi' _ hi
        intro r hr
        obtain ⟨j, rfl⟩ := h5 q hqΦ r (Finset.mem_union_right _ hr)
        rw [← h6 q hqΦ, h6 q' hqΦ', hR j hr]
    have hB : ∀ j, q'.2 j = q.2 j := by
      intro j
      by_cases hj : q.2 j ∈ R0
      · exact hR j hj
      · have hj' : q'.2 j ∉ R0 := by
          intro h
          have : j ∈ SR := by rw [← e1']; simpa using h
          rw [← e1] at this; exact hj (by simpa using this)
        have m1 := (Finset.mem_union.1 (h4 q hqΦ j)).resolve_right hj
        have m2 := (Finset.mem_union.1 (h4 q' hqΦ' j)).resolve_right hj'
        obtain ⟨⟨x, i⟩, hx, hxj⟩ := Finset.mem_image.1 m1
        obtain ⟨⟨x', i'⟩, hx', hxj'⟩ := Finset.mem_image.1 m2
        simp only at hxj hxj'
        rw [← hxj, ← hxj']
        apply hdiv x' (Finset.mem_product.1 hx').1 i' x (Finset.mem_product.1 hx).1 i
        intro u hu
        obtain ⟨k, rfl⟩ := (h3 q hqΦ u).1 hu
        rw [hxj, hxj', ← h6 q hqΦ, h6 q' hqΦ', hA]
    exact Prod.ext (funext fun i => (hA i).symm) (funext fun j => (hB j).symm)

/-- The labelled bipartite graphs induced by a relation. -/
def FewB {α β : Type*} (N : β → Finset α) (c : ℕ) : Prop := ∀ a b : ℕ,
  {ρ : Fin a → Fin b → Prop | ∃ (f : Fin a → α) (g : Fin b → β), Function.Injective f ∧
    Function.Injective g ∧ ∀ i j, ρ i j ↔ f i ∈ N (g j)}.ncard ≤ (a + b) ! * c ^ (a + b)

lemma total {α β : Type*} [Fintype α] [Fintype β] (A' : Finset α) (B' B'' : Finset β) (m : ℕ) :
    ∃ Ω : Finset ((Fin A'.card → α) × (Fin (m + B''.card) → β)),
      (∀ q ∈ Ω, Function.Injective q.1) ∧ (∀ q ∈ Ω, Function.Injective q.2) ∧
      (∀ q ∈ Ω, ∀ u, u ∈ A' ↔ ∃ i, q.1 i = u) ∧ (∀ q ∈ Ω, ∀ j, q.2 j ∈ B' ∪ B'') ∧
      (∀ q ∈ Ω, ∀ v ∈ B'', ∃ j, q.2 j = v) ∧
      A'.card ! * ((m + B''.card) ! * (B' \ B'').card.choose m) ≤ Ω.card := by
  let I := {S // S ∈ (B' \ B'').powersetCard m}
  have hd : ∀ S : I, Disjoint S.1 B'' := fun S =>
    Finset.disjoint_of_subset_left (Finset.mem_powersetCard.1 S.2).1 Finset.sdiff_disjoint
  have hS : ∀ S : I, (S.1 ∪ B'').card = m + B''.card := by
    intro S
    rw [Finset.card_union_of_disjoint (hd S), (Finset.mem_powersetCard.1 S.2).2]
  let eA := A'.equivFin.symm
  let eS : ∀ S : I, Fin (m + B''.card) ≃ {x // x ∈ S.1 ∪ B''} := fun S =>
    (Finset.equivFinOfCardEq (hS S)).symm
  let F : Equiv.Perm (Fin A'.card) × Equiv.Perm (Fin (m + B''.card)) × I →
      (Fin A'.card → α) × (Fin (m + B''.card) → β) := fun x =>
    (fun i => (eA (x.1 i) : α), fun j => (eS x.2.2 (x.2.1 j) : β))
  have hF : Function.Injective F := by
    rintro ⟨τ, σ, S⟩ ⟨τ', σ', S'⟩ h
    simp only [F, Prod.mk.injEq] at h
    have h1 : τ = τ' := by
      ext i
      have := congrFun h.1 i
      simp only at this
      rw [eA.injective (Subtype.ext this)]
    have hU : S.1 ∪ B'' = S'.1 ∪ B'' := by
      ext x
      constructor
      · intro hx
        have h2 := congrFun h.2 (σ.symm ((eS S).symm ⟨x, hx⟩))
        simp only [Equiv.apply_symm_apply] at h2
        rw [h2]; exact Subtype.coe_prop _
      · intro hx
        have h2 := congrFun h.2 (σ'.symm ((eS S').symm ⟨x, hx⟩))
        simp only [Equiv.apply_symm_apply] at h2
        rw [← h2]; exact Subtype.coe_prop _
    have hSS : S = S' := by
      apply Subtype.ext
      have := congrArg (· \ B'') hU
      simpa [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint (hd S),
        Finset.sdiff_eq_self_of_disjoint (hd S')] using this
    subst hSS
    have h3 : σ = σ' := by
      ext i
      have := congrFun h.2 i
      simp only at this
      rw [(eS S).injective (Subtype.ext this)]
    rw [h1, h3]
  refine ⟨Finset.univ.image F, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hq
    exact Subtype.val_injective.comp (eA.injective.comp x.1.injective)
  · intro q hq
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hq
    exact Subtype.val_injective.comp ((eS x.2.2).injective.comp x.2.1.injective)
  · intro q hq u
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hq
    constructor
    · intro hu
      exact ⟨x.1.symm (eA.symm ⟨u, hu⟩), by simp [F]⟩
    · rintro ⟨i, rfl⟩; exact Subtype.coe_prop _
  · intro q hq j
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hq
    have h1 : (eS x.2.2 (x.2.1 j) : β) ∈ x.2.2.1 ∪ B'' := Subtype.coe_prop _
    rcases Finset.mem_union.1 h1 with h | h
    · exact Finset.mem_union_left _
        (Finset.mem_sdiff.1 ((Finset.mem_powersetCard.1 x.2.2.2).1 h)).1
    · exact Finset.mem_union_right _ h
  · intro q hq v hv
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨x.2.1.symm ((eS x.2.2).symm ⟨v, Finset.mem_union_right _ hv⟩), by simp [F]⟩
  · rw [Finset.card_image_of_injective _ hF, Finset.card_univ, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_coe, Finset.card_powersetCard]

/-- The large constant. -/
def Zc (c : ℕ) : ℕ := 24 ^ 12 * 65 ^ 2 * (16 * c) ^ 15

lemma numerics (c u a k M Δ : ℕ) (hc : 1 ≤ c) (hu : 1 ≤ u) (ha : a ≤ u) (hk : k ≤ 2 * u)
    (hM : Δ * u ≤ M + 2 * u) (hΔ : Δ = Zc c + 28)
    (H : a ! * ((12 * u + k) ! * M.choose (12 * u)) ≤
      ((64 * Δ ^ 2 + 1) ^ u * (((12 * u + k) + a) * (Δ * (64 * Δ ^ 2 + 1)) ^ u) *
        (2 ^ (12 * u + k) * (2 ^ a * (2 ^ a * 2 ^ (12 * u + k))))) *
        ((a + (12 * u + k)) ! * c ^ (a + (12 * u + k)))) : False := by
  set t := 64 * Δ ^ 2 + 1 with ht
  set b := 12 * u + k with hb
  have hs : a + b ≤ 15 * u := by omega
  have hfac : (a + b) ! ≤ 2 ^ (a + b) * (a ! * b !) := by
    rw [← Nat.add_choose_mul_factorial_mul_factorial a b, mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)
  have hlin : b + a ≤ 2 ^ (a + b) := by rw [add_comm b a]; exact Nat.lt_two_pow_self.le
  have h1 : (a ! * b !) * M.choose (12 * u) ≤
      (a ! * b !) * ((t * (Δ * t)) ^ u * (16 * c) ^ (15 * u)) := by
    calc (a ! * b !) * M.choose (12 * u) = a ! * (b ! * M.choose (12 * u)) := by ring
      _ ≤ _ := H
      _ ≤ (t ^ u * (2 ^ (a + b) * (Δ * t) ^ u) * (2 ^ b * (2 ^ a * (2 ^ a * 2 ^ b)))) *
          ((2 ^ (a + b) * (a ! * b !)) * c ^ (a + b)) := by gcongr
      _ = (a ! * b !) * ((t * (Δ * t)) ^ u * (16 * c) ^ (a + b)) := by
          have : (16 : ℕ) ^ (a + b) = 2 ^ (a + b) * 2 ^ (a + b) * (2 ^ (a + b) * 2 ^ (a + b)) := by
            rw [← mul_pow, ← mul_pow]; norm_num
          rw [mul_pow 16 c, this, mul_pow t]; ring
      _ ≤ _ := by
          gcongr
          omega
  have h2 := Nat.le_of_mul_le_mul_left h1 (by positivity)
  have h3 : (M + 1 - 12 * u) ^ (12 * u) ≤ (12 * u) ! * M.choose (12 * u) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.pow_sub_le_descFactorial _ _
  have h4 : (Δ - 14) * u ≤ M + 1 - 12 * u := by
    rw [Nat.sub_mul]; omega
  have h5 : ((Δ - 14) * u) ^ (12 * u) ≤
      (12 * u) ^ (12 * u) * ((t * (Δ * t)) ^ u * (16 * c) ^ (15 * u)) := by
    refine (Nat.pow_le_pow_left h4 _).trans (h3.trans ?_)
    gcongr
    exact Nat.factorial_le_pow _
  have h6 : u ^ (12 * u) * ((Δ - 14) ^ 12) ^ u ≤
      u ^ (12 * u) * (12 ^ 12 * (t * (Δ * t)) * (16 * c) ^ 15) ^ u := by
    calc _ = ((Δ - 14) * u) ^ (12 * u) := by rw [mul_pow, pow_mul (Δ - 14)]; ring
      _ ≤ _ := h5
      _ = _ := by rw [mul_pow 12 u, pow_mul 12, pow_mul (16 * c), mul_pow, mul_pow]; ring
  have h7 := Nat.le_of_mul_le_mul_left h6 (by positivity)
  have h8 := (Nat.pow_le_pow_iff_left (by omega)).1 h7
  have h9 : t ≤ 65 * Δ ^ 2 := by
    have : 1 ≤ Δ ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have h10 : Δ ^ 12 ≤ Δ ^ 5 * Zc c := by
    calc Δ ^ 12 ≤ (2 * (Δ - 14)) ^ 12 := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ 12 * (Δ - 14) ^ 12 := by rw [mul_pow]
      _ ≤ 2 ^ 12 * (12 ^ 12 * (t * (Δ * t)) * (16 * c) ^ 15) := by gcongr
      _ ≤ 2 ^ 12 * (12 ^ 12 * (65 * Δ ^ 2 * (Δ * (65 * Δ ^ 2))) * (16 * c) ^ 15) := by gcongr
      _ = _ := by unfold Zc; ring
  have h11 : Δ ^ 5 * Δ ^ 7 ≤ Δ ^ 5 * Zc c := by rw [← pow_add]; exact h10
  have h12 := Nat.le_of_mul_le_mul_left h11 (Nat.pow_pos (by omega))
  have h13 : Δ ≤ Δ ^ 7 := Nat.le_self_pow (by norm_num) _
  omega

/-- No diverse bipartite graph with few labelled restrictions is unbalanced. -/
theorem no_unbalanced {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (N : β → Finset α)
    (hN : Function.Injective N) (c Δ : ℕ) (hc : 1 ≤ c) (hΔ : Δ = Zc c + 28) (hfew : FewB N c)
    (hcard : Fintype.card β = 4 * Δ * Fintype.card α)
    (htr : ∀ T : Finset α, T.Nonempty →
      (Finset.univ.image fun v => N v ∩ T).card ≤ 4 * Δ * T.card) : False := by
  have hn : 0 < Fintype.card α := Fintype.card_pos
  have hΔ1 : 28 ≤ Δ := by omega
  set n := Fintype.card α with hndef
  set C := 4 * Δ with hC
  have hβne : Nonempty β := Fintype.card_pos_iff.1 (by rw [hcard]; positivity)
  have hd : ∀ T : Finset α, (∀ S ⊆ T, ∃ v, N v ∩ T = S) → T.card ≤ C := by
    intro T hT
    by_contra hlt
    push Not at hlt
    have hTn : T.Nonempty := Finset.card_pos.1 (by omega)
    have h1 : T.powerset ⊆ Finset.univ.image fun v => N v ∩ T := by
      intro S hS
      obtain ⟨v, hv⟩ := hT S (Finset.mem_powerset.1 hS)
      exact Finset.mem_image.2 ⟨v, Finset.mem_univ _, hv⟩
    have h2 := (Finset.card_le_card h1).trans (htr T hTn)
    rw [Finset.card_powerset] at h2
    have h3 : C * T.card < T.card ^ 2 := by rw [sq]; gcongr
    have h4 : ∀ x : ℕ, 4 ≤ x → x ^ 2 ≤ 2 ^ x := by
      intro x hx
      induction x, hx using Nat.le_induction with
      | base => norm_num
      | succ x hx ih => rw [pow_succ 2]; nlinarith
    have := h4 T.card (by omega)
    omega
  obtain ⟨Q, hQc, hQ⟩ := exists_Q N C hd (n / C) (Nat.div_le_self _ _)
  obtain ⟨rep, hrep1, hrep2, hrep3⟩ := exists_rep N Q
  have hsum : ∑ v, (symmDiff (N v) (N (rep v))).card ≤ 2 * C ^ 2 * Fintype.card β := by
    have h1 : n < C * (n / C + 1) := by
      have := Nat.lt_mul_div_succ n (show 0 < C by omega)
      simpa using this
    have h2 : (n / C + 1) * ∑ v, (symmDiff (N v) (N (rep v))).card
        ≤ (n / C + 1) * (2 * C ^ 2 * Fintype.card β) := by
      calc _ ≤ (n / C + 1) * (2 * ∑ a, gg N Q a) := by gcongr
        _ = 2 * ((n / C + 1) * ∑ a, gg N Q a) := by ring
        _ ≤ 2 * (C * n * Fintype.card β) := by gcongr
        _ ≤ 2 * (C * (C * (n / C + 1)) * Fintype.card β) := by gcongr
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h2 (by positivity)
  let Bg : Finset β := Finset.univ.filter fun v => (symmDiff (N v) (N (rep v))).card ≤ 4 * C ^ 2
  have hBg : Fintype.card β ≤ 2 * Bg.card := by
    let Bb : Finset β := Finset.univ.filter fun v => ¬ (symmDiff (N v) (N (rep v))).card ≤ 4 * C ^ 2
    have h1 : Bg.card + Bb.card = Fintype.card β := Finset.card_filter_add_card_filter_not _
    have h2 : Bb.card * (4 * C ^ 2) ≤ ∑ v, (symmDiff (N v) (N (rep v))).card := by
      refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ Bb))
      rw [← smul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun v hv => by
        have := (Finset.mem_filter.1 hv).2; omega
    have h3 : (2 * C ^ 2) * (2 * Bb.card) ≤ (2 * C ^ 2) * Fintype.card β := by
      calc _ = Bb.card * (4 * C ^ 2) := by ring
        _ ≤ _ := h2.trans hsum
    have := Nat.le_of_mul_le_mul_left h3 (by positivity)
    omega
  let V0 : Finset (β ⊕ α) := (Finset.univ.image fun v => Sum.inl (rep v)) ∪ Finset.univ.image Sum.inr
  have hV0 : V0.Nonempty := ⟨Sum.inl (rep (Classical.arbitrary β)),
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  have hV0c : V0.card ≤ 2 * n := by
    have h1 : (Finset.univ.image fun v => (Sum.inl (rep v) : β ⊕ α)).card ≤ n := by
      have h2 : (Finset.univ.image fun v => (Sum.inl (rep v) : β ⊕ α)).card
          ≤ (Finset.univ.image fun v => N v ∩ Q).card := by
        choose! w hw using fun S (hS : S ∈ Finset.univ.image fun v => N v ∩ Q) =>
          Finset.mem_image.1 hS
        refine le_trans (Finset.card_le_card ?_)
          (Finset.card_image_le (f := fun S => (Sum.inl (rep (w S)) : β ⊕ α)))
        intro x hx
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
        have hm : N v ∩ Q ∈ Finset.univ.image fun v => N v ∩ Q :=
          Finset.mem_image_of_mem (fun v => N v ∩ Q) (Finset.mem_univ v)
        exact Finset.mem_image.2 ⟨N v ∩ Q, hm, by rw [hrep2 _ _ (hw _ hm).2]⟩
      refine h2.trans ?_
      rcases Q.eq_empty_or_nonempty with hQe | hQn
      · rw [hQe]
        refine le_trans (Finset.card_le_one.2 ?_) hn
        intro x hx y hy
        obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 hy
        simp
      · refine (htr Q hQn).trans ?_
        rw [hQc]; exact Nat.mul_div_le _ _
    have h2 : (Finset.univ.image (Sum.inr : α → β ⊕ α)).card ≤ n :=
      Finset.card_image_le.trans (by simp [hndef])
    have := Finset.card_union_le (Finset.univ.image fun v => (Sum.inl (rep v) : β ⊕ α))
      (Finset.univ.image (Sum.inr : α → β ⊕ α))
    show (_ ∪ _ : Finset (β ⊕ α)).card ≤ _
    omega
  have hnodinj : Function.Injective (nod N rep) := by
    intro v w h
    have hr : rep v = rep w := (inl_mem_nod N rep w _).1 (h ▸ (inl_mem_nod N rep v _).2 rfl)
    apply hN
    ext a
    have := Finset.ext_iff.1 h (Sum.inr a)
    rw [inr_mem_nod, inr_mem_nod, hr] at this
    tauto
  have hsize : Δ * V0.card ≤ Bg.card := by
    have h1 : Δ * V0.card ≤ Δ * (2 * n) := by gcongr
    have h2 : 4 * Δ * n = 2 * (Δ * (2 * n)) := by ring
    omega
  obtain ⟨X1, hX1V, ⟨x0, hx0⟩, child, hch1, hch2⟩ := exists_child (nod N rep)
    (fun v => Sum.inl (rep v)) (fun v => (inl_mem_nod _ _ _ _).2 rfl) Bg V0 hV0
    hnodinj.injOn (by
      rintro v - (r | a) hx
      · rw [inl_mem_nod] at hx
        exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨v, Finset.mem_univ _, by rw [hx]⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))) Δ hsize
  let ch : β ⊕ α → Fin Δ → β := fun x i =>
    if h : x ∈ X1 then child ⟨x, h⟩ i else Classical.arbitrary β
  have hch : ∀ x (h : x ∈ X1) i, ch x i = child ⟨x, h⟩ i := fun x h i => by simp [ch, h]
  obtain ⟨U, J, hgrow, hUX, hcl⟩ := exists_grow
    (fun x i y => y ∈ nod N rep (ch x i) ∩ X1) X1 x0 hx0 (fun x i y h => (Finset.mem_inter.1 h).2)
  have hgm := hgrow.mem
  let R0 : Finset β := Finset.univ.filter fun r => Sum.inl r ∈ U
  let A0 : Finset α := Finset.univ.filter fun a => Sum.inr a ∈ U
  have hR0 : ∀ r, r ∈ R0 ↔ Sum.inl r ∈ U := fun r => by simp [R0]
  have hA0 : ∀ r, r ∈ A0 ↔ Sum.inr r ∈ U := fun r => by simp [A0]
  have hRA : R0.card + A0.card ≤ U.card := by
    have h1 : (R0.disjSum A0).card = R0.card + A0.card := Finset.card_disjSum _ _
    rw [← h1]
    apply Finset.card_le_card
    rintro (r | a) hx
    · exact (hR0 r).1 (by simpa using hx)
    · exact (hA0 a).1 (by simpa using hx)
  obtain ⟨Q0, hQ0, hQ0c, hdis, hdual⟩ := exists_distinguish N R0 Q (by
    have hR : ∀ r ∈ R0, ∃ v, r = rep v := by
      intro r hr
      have := hX1V (hUX ((hR0 r).1 hr))
      simp only [V0, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Sum.inl.injEq, reduceCtorEq, exists_false, or_false] at this
      obtain ⟨v, hv⟩ := this
      exact ⟨v, hv.symm⟩
    intro r hr r' hr' h
    obtain ⟨v, rfl⟩ := hR r hr
    obtain ⟨v', rfl⟩ := hR r' hr'
    rw [hrep1, hrep1] at h
    exact hrep2 _ _ h)
  have hchinj : ∀ x ∈ U, ∀ i, ∀ x' ∈ U, ∀ i',
      nod N rep (ch x i) ∩ X1 = nod N rep (ch x' i') ∩ X1 → x = x' ∧ i = i' := by
    intro x hx i x' hx' i' h
    rw [hch x (hUX hx), hch x' (hUX hx')] at h
    have := hch2 _ _ _ _ h
    exact ⟨congrArg Subtype.val this.1, this.2⟩
  let BU : Finset β := (U ×ˢ (Finset.univ : Finset (Fin Δ))).image fun p => ch p.1 p.2
  let BJ : Finset β := J.image fun p => ch p.1 p.2
  have hBU : BU.card = Δ * U.card := by
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    rintro ⟨x, i⟩ hx ⟨x', i'⟩ hx' h
    have hx := (Finset.mem_product.1 (Finset.mem_coe.1 hx)).1
    have hx' := (Finset.mem_product.1 (Finset.mem_coe.1 hx')).1
    simp only at h hx hx'
    have := hchinj x hx i x' hx' i' (by rw [h])
    rw [this.1, this.2]
  have hBJ : BJ ⊆ BU := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
    exact Finset.mem_image.2 ⟨p, Finset.mem_product.2 ⟨hgm.2 p hp, Finset.mem_univ _⟩, rfl⟩
  have hBJc : BJ.card ≤ U.card := Finset.card_image_le.trans hgrow.card_le
  have hUpos : 1 ≤ U.card := Finset.card_pos.2 ⟨x0, hgm.1⟩
  have hkc : (BJ ∪ R0).card ≤ 2 * U.card := by
    have := Finset.card_union_le BJ R0; omega
  have hac : (A0 ∪ Q0).card ≤ U.card := by
    have := Finset.card_union_le A0 Q0; omega
  have hMc : Δ * U.card ≤ (BU \ (BJ ∪ R0)).card + 2 * U.card := by
    have := Finset.le_card_sdiff (BJ ∪ R0) BU
    omega
  obtain ⟨Ω, o1, o2, o3, o4, o5, o6⟩ := total (A0 ∪ Q0) BU (BJ ∪ R0) (12 * U.card)
  let G : Set (Fin (A0 ∪ Q0).card → Fin (12 * U.card + (BJ ∪ R0).card) → Prop) :=
    {ρ | ∃ (f : _ → α) (g : _ → β), Function.Injective f ∧
      Function.Injective g ∧ ∀ i j, ρ i j ↔ f i ∈ N (g j)}
  have hG : G.ncard ≤ _ := hfew _ _
  have hcount := Finset.card_le_mul_card_image_of_maps_to (s := Ω) (t := G.toFinset)
    (f := fun q i j => q.1 i ∈ N (q.2 j))
    (fun q hq => Set.mem_toFinset.2 ⟨q.1, q.2, o1 q hq, o2 q hq, fun i j => Iff.rfl⟩) _
    (fun ρ _ => embed N rep Q hrep1 Δ (64 * Δ ^ 2 + 1) (by omega) (by omega) X1 U J x0 ch hgrow
      (fun x hx i y hy => hcl x hx i y hy) hUX
      (fun x hx i => by rw [hch x (hUX hx)]; exact (hch1 ⟨x, hUX hx⟩ i).2.1)
      (fun x hx i => by rw [hch x (hUX hx)]; exact (hch1 ⟨x, hUX hx⟩ i).2.2)
      hchinj
      (fun x hx i => by
        have h1 : ch x i ∈ Bg := by rw [hch x (hUX hx)]; exact (hch1 ⟨x, hUX hx⟩ i).1
        have h2 := (Finset.mem_filter.1 h1).2
        refine (Finset.card_insert_le _ _).trans ?_
        have h3 := Finset.card_image_le (s := symmDiff (N (ch x i)) (N (rep (ch x i))))
          (f := (Sum.inr : α → β ⊕ α))
        have h4 : 4 * C ^ 2 = 64 * Δ ^ 2 := by rw [hC]; ring
        omega)
      R0 hR0 A0 hA0 Q0 hQ0 hdis hdual _ _ (by omega) ρ (Ω.filter fun q => _ = ρ)
      (fun q hq => o1 q (Finset.mem_filter.1 hq).1)
      (fun q hq => o2 q (Finset.mem_filter.1 hq).1)
      (fun q hq => o3 q (Finset.mem_filter.1 hq).1)
      (fun q hq j => by
        rcases Finset.mem_union.1 (o4 q (Finset.mem_filter.1 hq).1 j) with h | h
        · exact Finset.mem_union_left _ h
        · rcases Finset.mem_union.1 h with h | h
          · exact Finset.mem_union_left _ (hBJ h)
          · exact Finset.mem_union_right _ h)
      (fun q hq => o5 q (Finset.mem_filter.1 hq).1)
      (fun q hq i j => by rw [← (Finset.mem_filter.1 hq).2]))
  rw [← Set.ncard_eq_toFinset_card'] at hcount
  exact numerics c U.card (A0 ∪ Q0).card (BJ ∪ R0).card (BU \ (BJ ∪ R0)).card Δ hc hUpos hac hkc
    hMc hΔ (o6.trans (hcount.trans (Nat.mul_le_mul_left _ hG)))

lemma exists_reps {V : Type*} (s : Finset V) (tr : V → Finset V) :
    ∃ B ⊆ s, Set.InjOn tr B ∧ B.card = (s.image tr).card := by
  obtain ⟨B, hBs, hB⟩ := (Set.surjOn_image tr (s : Set V)).exists_bijOn_subset
  have hfin : B.Finite := s.finite_toSet.subset hBs
  refine ⟨hfin.toFinset, by simpa using hBs, by simpa using hB.injOn, ?_⟩
  rw [← Finset.card_image_of_injOn (s := hfin.toFinset) (f := tr) (by simpa using hB.injOn)]
  congr 1
  apply Finset.coe_injective
  rw [Finset.coe_image, Finset.coe_image, hfin.coe_toFinset]
  exact hB.image_eq

/-- Theorem 1 of the paper: small classes have linear neighbourhood complexity. -/
theorem linearNC : LinearNC := by
  rintro C hC ⟨c0, hc0⟩
  by_contra hcon
  push Not at hcon
  set c := c0 + 1 with hcdef
  set Δ := Zc c + 28 with hΔ
  obtain ⟨n, G, hG, A, hA, hbig⟩ := hcon (4 * Δ + 1)
  let tr : Finset (Fin n) → Fin n → Finset (Fin n) := fun A v => A.filter fun a => G.Adj v a
  let good : Finset (Fin n) → Prop := fun A => A.Nonempty ∧ ∃ B : Finset (Fin n), Disjoint A B ∧
    Set.InjOn (tr A) B ∧ 4 * Δ * A.card ≤ B.card
  have hgA : good A := by
    refine ⟨hA, ?_⟩
    obtain ⟨B, hB1, hB2, hB3⟩ := exists_reps Aᶜ (tr A)
    refine ⟨B, Finset.disjoint_of_subset_right hB1 disjoint_compl_right, hB2, ?_⟩
    rw [hB3]
    have h1 : (Set.range fun v : Fin n => {a | a ∈ A ∧ G.Adj v a}).ncard
        ≤ (Finset.univ.image (tr A)).card := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn (fun s => (Set.toFinite s).toFinset) ?_ ?_ (Set.toFinite _)
      · rintro _ ⟨v, rfl⟩
        refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨v, Finset.mem_univ _, ?_⟩)
        ext a; simp [tr]
      · intro s _ s' _ h
        simpa using h
    have h2 : Finset.univ.image (tr A) ⊆ A.image (tr A) ∪ Aᶜ.image (tr A) := by
      rw [← Finset.image_union, Finset.union_compl]
    have h3 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
    have h4 : (A.image (tr A)).card ≤ A.card := Finset.card_image_le
    have h5 : (4 * Δ + 1) * A.card = 4 * Δ * A.card + A.card := by ring
    omega
  obtain ⟨A1, hA1, hmin⟩ := Finset.exists_min_image (Finset.univ.filter good) Finset.card
    ⟨A, Finset.mem_filter.2 ⟨Finset.mem_univ _, hgA⟩⟩
  obtain ⟨hA1n, B2, hdj2, hinj2, hc2⟩ := (Finset.mem_filter.1 hA1).2
  obtain ⟨B1, hB12, hB1c⟩ := Finset.exists_subset_card_eq hc2
  have hdj : Disjoint A1 B1 := Finset.disjoint_of_subset_right hB12 hdj2
  have hinj : Set.InjOn (tr A1) B1 := hinj2.mono (Finset.coe_subset.2 hB12)
  let N : {x // x ∈ B1} → Finset {x // x ∈ A1} := fun v => Finset.univ.filter fun a => G.Adj v a
  have hNe : Nonempty {x // x ∈ A1} := ⟨⟨_, hA1n.choose_spec⟩⟩
  refine no_unbalanced N ?_ c Δ (by omega) hΔ ?_ (by simpa using hB1c) ?_
  · intro v w h
    apply Subtype.ext
    apply hinj v.2 w.2
    ext a
    simp only [tr, Finset.mem_filter]
    refine and_congr_right fun ha => ?_
    have := Finset.ext_iff.1 h ⟨a, ha⟩
    simpa [N] using this
  · intro a b
    rcases Nat.eq_zero_or_pos (a + b) with h0 | hpos
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      simpa using Set.ncard_le_one_of_subsingleton _
    let F : SimpleGraph (Fin (a + b)) → Fin a → Fin b → Prop := fun H i j =>
      H.Adj (Fin.natAdd a j) (Fin.castAdd b i)
    refine (Set.ncard_le_ncard (t := F '' C (a + b)) ?_ (Set.toFinite _)).trans
      ((Set.ncard_image_le (Set.toFinite _)).trans ((hc0 _ hpos).trans ?_))
    · rintro ρ ⟨f, g, hf, hg, hρ⟩
      let h : Fin (a + b) → Fin n := Fin.addCases (fun i => (f i : Fin n)) (fun j => (g j : Fin n))
      have hh : Function.Injective h := by
        intro x y
        refine Fin.addCases (fun i => ?_) (fun i => ?_) x <;>
          refine Fin.addCases (fun j => ?_) (fun j => ?_) y <;>
          simp only [h, Fin.addCases_left, Fin.addCases_right] <;> intro hxy
        · rw [hf (Subtype.ext hxy)]
        · exact absurd hxy (Finset.disjoint_iff_ne.1 hdj _ (f i).2 _ (g j).2)
        · exact absurd hxy.symm (Finset.disjoint_iff_ne.1 hdj _ (f j).2 _ (g i).2)
        · rw [hg (Subtype.ext hxy)]
      refine ⟨G.comap h, hC _ _ ⟨h, hh⟩ G hG, ?_⟩
      funext i j
      apply propext
      rw [hρ]
      simp [F, h, N]
    · gcongr; omega
  · intro T hT
    rcases eq_or_ne T Finset.univ with rfl | hne
    · refine Finset.card_image_le.trans ?_
      simp only [Finset.card_univ, Fintype.card_coe]
      exact hB1c.le
    by_contra hlt
    push Not at hlt
    let T' : Finset (Fin n) := T.image Subtype.val
    have hT'A : T' ⊆ A1 := by
      intro x hx
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
      exact y.2
    have hT'c : T'.card = T.card := Finset.card_image_of_injective _ Subtype.val_injective
    obtain ⟨B, hB1, hB2, hB3⟩ := exists_reps B1 (tr T')
    have hcc : (Finset.univ.image fun v => N v ∩ T).card ≤ (B1.image (tr T')).card := by
      refine Finset.card_le_card_of_injOn (fun S => S.image Subtype.val) ?_
        (Finset.image_injective Subtype.val_injective).injOn
      intro S hS
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hS)
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨v, v.2, ?_⟩)
      ext x
      simp only [tr, T', N, Finset.mem_filter, Finset.mem_image, Finset.mem_inter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, h⟩; exact ⟨y, ⟨h, hy⟩, rfl⟩
      · rintro ⟨y, ⟨h, hy⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, h⟩
    have hgT : good T' := ⟨hT.image _, B, Finset.disjoint_of_subset_left hT'A
      (Finset.disjoint_of_subset_right hB1 hdj), hB2, by rw [hB3, hT'c]; omega⟩
    have h1 := hmin T' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgT⟩)
    have h2 : T.card < Fintype.card {x // x ∈ A1} := by
      rw [← Finset.card_univ]; exact Finset.card_lt_card (Finset.ssubset_univ_iff.2 hne)
    simp only [Fintype.card_coe] at h2
    omega

end NC

/-- Two binary relations on `Fin n`. -/
abbrev Q (n : ℕ) := Bool → Fin n → Fin n → Prop

/-- Induced substructure / relabelling. -/
def pull {m n : ℕ} (f : Fin m → Fin n) (p : Q n) : Q m := fun i a b => p i (f a) (f b)

/-- The orbit count. -/
lemma count {α T : Type*} [Finite α] [Fintype T] (n M c : ℕ) (E : Set α)
    (D : ∀ N, Set (Q N)) (hD : ∀ N, (D N).ncard ≤ N ! * c ^ N)
    (hDinv : ∀ N (σ : Equiv.Perm (Fin N)) p, p ∈ D N → pull σ p ∈ D N)
    (dec : ∀ N, (Fin n → Fin N) → T → Q N → α)
    (hdec : ∀ N (σ : Equiv.Perm (Fin N)) h t p, dec N (σ.symm ∘ h) t (pull σ p) = dec N h t p)
    (hE : ∀ H ∈ E, ∃ N ≤ M, ∃ h t, ∃ p ∈ D N,
      (∀ σ : Equiv.Perm (Fin N), σ ∘ h = h → pull σ p = p → σ = 1) ∧ dec N h t p = H) :
    E.ncard ≤ ∑ N ∈ Finset.range (M + 1), N ^ n * Fintype.card T * c ^ N := by
  classical
  let EN : ℕ → Set α := fun N => {H | ∃ h t, ∃ p ∈ D N,
      (∀ σ : Equiv.Perm (Fin N), σ ∘ h = h → pull σ p = p → σ = 1) ∧ dec N h t p = H}
  have hsub : E ⊆ ⋃ N ∈ Finset.range (M + 1), EN N := by
    intro H hH
    obtain ⟨N, hN, h⟩ := hE H hH
    simp only [Set.mem_iUnion]
    exact ⟨N, Finset.mem_range.2 (by omega), h⟩
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    ((Finset.set_ncard_biUnion_le _ _).trans (Finset.sum_le_sum fun N _ => ?_))
  have key : (EN N).ncard * N ! ≤ (N ^ n * Fintype.card T * c ^ N) * N ! := by
    choose h t p hp hfree hH using fun H : EN N => H.2
    let Φ : EN N × Equiv.Perm (Fin N) → (Fin n → Fin N) × T × D N := fun x =>
      (x.2.symm ∘ h x.1, t x.1, ⟨pull x.2 (p x.1), hDinv N x.2 _ (hp x.1)⟩)
    have hΦ : Function.Injective Φ := by
      rintro ⟨H, σ⟩ ⟨H', τ⟩ hxy
      simp only [Φ, Prod.mk.injEq, Subtype.mk.injEq] at hxy
      obtain ⟨h1, h2, h3⟩ := hxy
      have hHH : H = H' := by
        apply Subtype.ext
        rw [← hH H, ← hH H', ← hdec N σ (h H), ← hdec N τ (h H'), h1, h2, h3]
      subst hHH
      have hs : (τ * σ⁻¹ : Equiv.Perm (Fin N)) = 1 := by
        apply hfree H
        · funext a
          have := congrFun h1 a
          simp only [Function.comp] at this ⊢
          show τ (σ.symm (h H a)) = h H a
          rw [this]; simp
        · funext i a b
          have := congrFun (congrFun (congrFun h3 i) (σ.symm a)) (σ.symm b)
          simp only [pull, Equiv.apply_symm_apply] at this ⊢
          exact this.symm
      have : σ = τ := (mul_inv_eq_one.1 hs).symm
      rw [this]
    have hc := Nat.card_le_card_of_injective Φ hΦ
    rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_perm] at hc
    simp only [Nat.card_eq_fintype_card (α := T), Nat.card_eq_fintype_card (α := Fin N),
      Nat.card_eq_fintype_card (α := Fin n → Fin N), Fintype.card_fun, Fintype.card_fin] at hc
    have h2 : Nat.card (D N) ≤ N ! * c ^ N := hD N
    calc (EN N).ncard * N ! ≤ N ^ n * (Fintype.card T * Nat.card (D N)) := hc
      _ ≤ N ^ n * (Fintype.card T * (N ! * c ^ N)) := by gcongr
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right key (Nat.factorial_pos N)

lemma pow_self_le (n : ℕ) : n ^ n ≤ n ! * 3 ^ n := by
  have h1 := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  have h2 : Real.exp n ≤ 3 ^ n := by
    have : Real.exp n = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul]; simp
    rw [this]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) n
  have h3 : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have h4 := (div_le_iff₀ h3).1 (h1.trans h2)
  have : ((n ^ n : ℕ) : ℝ) ≤ ((n ! * 3 ^ n : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

lemma sum_bound (n L t c : ℕ) (_hn : 1 ≤ n) (hc : 1 ≤ c) :
    ∑ N ∈ Finset.range (L * n + 1), N ^ n * t ^ n * c ^ N
      ≤ n ! * (2 ^ L * 2 * L * 3 * t * c ^ L) ^ n := by
  have h1 : ∀ N ∈ Finset.range (L * n + 1),
      N ^ n * t ^ n * c ^ N ≤ (L * n) ^ n * t ^ n * c ^ (L * n) := by
    intro N hN
    have : N ≤ L * n := by have := Finset.mem_range.1 hN; omega
    gcongr
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h2 : L * n + 1 ≤ 2 ^ (L * n) := Nat.lt_two_pow_self
  have h3 := pow_self_le n
  calc (L * n + 1) * ((L * n) ^ n * t ^ n * c ^ (L * n))
      ≤ 2 ^ (L * n) * ((L ^ n * (n ! * 3 ^ n)) * t ^ n * c ^ (L * n)) := by
        rw [mul_pow L n n]; gcongr
    _ ≤ 2 ^ (L * n) * ((L ^ n * (n ! * 3 ^ n)) * t ^ n * c ^ (L * n)) * 2 ^ n :=
        Nat.le_mul_of_pos_right _ (by positivity)
    _ = _ := by simp only [mul_pow, pow_mul]; ring

/-- Smallness for classes of pairs of relations, for all `n`. -/
def SmallQ (D : ∀ N, Set (Q N)) : Prop := ∃ c : ℕ, 1 ≤ c ∧ ∀ N, (D N).ncard ≤ N ! * c ^ N

/-- The distance structure `(dist ≤ 1, dist ≤ m)` of a graph. -/
def S {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) : Q n :=
  fun i u v => G.edist u v ≤ ((if i then m else 1 : ℕ) : ℕ∞)

/-- Hereditary closure of the structures `(dist ≤ 1, dist ≤ m)`. -/
def D (C : GraphClass) (m : ℕ) : ∀ N, Set (Q N) := fun N =>
  {q | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (f : Fin N ↪ Fin n), G ∈ C n ∧ q = pull f (S G m)}

lemma D_pull {C : GraphClass} {m M N : ℕ} (f : Fin M ↪ Fin N) {p : Q N} (hp : p ∈ D C m N) :
    pull f p ∈ D C m M := by
  obtain ⟨n, G, g, hG, rfl⟩ := hp
  exact ⟨n, G, f.trans g, hG, rfl⟩

lemma S_symm {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) (i : Bool) (u v : Fin n) :
    S G m i u v ↔ S G m i v u := by unfold S; rw [SimpleGraph.edist_comm]

/-- The doubling graph: a first-copy vertex sees the first copy by relation `false` and the
second copy by relation `true`. -/
def Gam {n N : ℕ} (p : Q N) (h : Fin n → Fin N) (t : Fin n → Bool) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ((t x = false ∧ p (t y) (h x) (h y)) ∨ (t y = false ∧ p (t x) (h y) (h x)))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The class of doubling graphs. -/
def E (C : GraphClass) (m : ℕ) : GraphClass := fun n =>
  {H | ∃ N, ∃ p ∈ D C m N, ∃ h t, H = Gam (n := n) p h t}

lemma E_her (C : GraphClass) (m : ℕ) : Hereditary (E C m) := by
  rintro a b f G ⟨N, p, hp, h, t, rfl⟩
  refine ⟨N, p, hp, h ∘ f, t ∘ f, ?_⟩
  ext x y
  simp [Gam]

lemma exists_enum {n : ℕ} (s : Set (Fin n)) :
    ∃ e : Fin s.ncard ↪ Fin n, Set.range e = s := by
  classical
  have e0 : Fin s.ncard ≃ s := (Finite.equivFinOfCardEq (α := s) rfl).symm
  exact ⟨e0.toEmbedding.trans (Function.Embedding.subtype _), by
    ext x; constructor
    · rintro ⟨a, rfl⟩; exact (e0 a).2
    · intro hx; exact ⟨e0.symm ⟨x, hx⟩, by simp⟩⟩

lemma E_small (C : GraphClass) (m : ℕ) (hD : SmallQ (D C m)) : Small (E C m) := by
  obtain ⟨c, hc, hD⟩ := hD
  refine ⟨2 ^ 1 * 2 * 1 * 3 * 2 * c ^ 1, fun n hn => ?_⟩
  have := count (T := Fin n → Bool) n (1 * n) c (E C m n) (D C m) hD
    (fun N σ p hp => D_pull σ.toEmbedding hp) (fun N h t p => Gam p h t)
    (by intro N σ h t p; ext x y; simp [Gam, pull]) (by
      rintro H ⟨N, p, hp, h, t, rfl⟩
      obtain ⟨e, he⟩ := exists_enum (Set.range h)
      have hx : ∀ x, ∃ y, e y = h x := fun x => by
        have : h x ∈ Set.range e := by rw [he]; exact ⟨x, rfl⟩
        exact this
      choose h' hh' using hx
      refine ⟨_, ?_, h', t, pull e p, D_pull e hp, ?_, ?_⟩
      · rw [← Set.image_univ, one_mul]
        refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
        simp [Set.ncard_univ]
      · intro σ hσ _
        ext y
        have : e y ∈ Set.range h := he.le ⟨y, rfl⟩
        obtain ⟨x, hx⟩ := this
        have hy : h' x = y := e.injective (by rw [hh', hx])
        have := congrFun hσ x
        simp only [Function.comp, hy] at this
        simp [this]
      · ext x y; simp [Gam, pull, hh'])
  have h2 := sum_bound n 1 2 c hn hc
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
  exact this.trans h2

/-- Splitting a distance bound. -/
lemma edist_succ {V : Type*} (G : SimpleGraph V) (m : ℕ) (a b : V) :
    G.edist a b ≤ ((m + 1 : ℕ) : ℕ∞) ↔ ∃ w, G.edist a w ≤ (m : ℕ∞) ∧ G.edist w b ≤ ((1 : ℕ) : ℕ∞) := by
  constructor
  · intro h
    have hr : G.Reachable a b := by
      apply SimpleGraph.reachable_of_edist_ne_top
      intro h'; rw [h'] at h; exact absurd h (by simp)
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
    have hl : p.length ≤ m + 1 := by rw [← hp] at h; exact_mod_cast h
    refine ⟨p.getVert m, ?_, ?_⟩
    · refine (SimpleGraph.edist_le (p.take m)).trans ?_
      have : (p.take m).length ≤ m := by simp [SimpleGraph.Walk.take_length]
      exact_mod_cast this
    · refine (SimpleGraph.edist_le (p.drop m)).trans ?_
      have : (p.drop m).length ≤ 1 := by simp [SimpleGraph.Walk.drop_length]; omega
      exact_mod_cast this
  · rintro ⟨w, h1, h2⟩
    refine (SimpleGraph.edist_triangle (v := w)).trans ?_
    push_cast
    exact add_le_add h1 (by simpa using h2)

/-- Decoding one more step of distance. -/
def dec (n N : ℕ) (h : Fin n → Fin N) (_ : Unit) (p : Q N) : Q n := fun i a b =>
  if i then ∃ w, p true (h a) w ∧ p false w (h b) else p false (h a) (h b)

lemma D_step (hNC : LinearNC) (C : GraphClass) (m : ℕ) (hD : SmallQ (D C m)) :
    SmallQ (D C (m + 1)) := by
  classical
  obtain ⟨K, hK⟩ := hNC (E C m) (E_her C m) (E_small C m hD)
  obtain ⟨c, hc, hD⟩ := hD
  refine ⟨2 ^ (2 * K + 1) * 2 * (2 * K + 1) * 3 * 1 * c ^ (2 * K + 1),
    Nat.succ_le_of_lt (by positivity), fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (Q 0) := ⟨fun a b => by funext i x; exact x.elim0⟩
    simpa using Set.ncard_le_one_of_subsingleton (D C (m + 1) 0)
  have := count (T := Unit) n ((2 * K + 1) * n) c (D C (m + 1) n) (D C m) hD
    (fun N σ p hp => D_pull σ.toEmbedding hp) (dec n)
    (by
      intro N σ h t p; funext i a b
      cases i
      · simp [dec, pull]
      · simp only [dec, pull, ite_true, Function.comp, Equiv.apply_symm_apply]
        exact propext ⟨fun ⟨w, hw⟩ => ⟨σ w, hw⟩, fun ⟨w, hw⟩ => ⟨σ.symm w, by simpa using hw⟩⟩)
    (by
      rintro H ⟨N, G, f, hG, rfl⟩
      -- representatives of the joint traces
      let tr : Fin N → Bool → Fin n → Prop := fun w i a => S G m i w (f a)
      obtain ⟨W, hWs, hWb⟩ := (Set.surjOn_image tr (Set.range f)ᶜ).exists_bijOn_subset
      have hWcard : W.ncard ≤ 2 * K * n := by
        let e : Fin (N * 2) ≃ Fin N × Bool :=
          finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)
        let Γ := Gam (S G m) (fun x => (e x).1) (fun x => (e x).2)
        have hΓ : Γ ∈ E C m (N * 2) :=
          ⟨N, S G m, ⟨N, G, Function.Embedding.refl _, hG, rfl⟩, _, _, rfl⟩
        let A : Finset (Fin (N * 2)) :=
          Finset.univ.image fun x : Fin n × Bool => e.symm (f x.1, x.2)
        have hA : A.Nonempty := ⟨_, Finset.mem_image_of_mem _
          (Finset.mem_univ ((⟨0, hn⟩ : Fin n), true))⟩
        have hAc : A.card ≤ n * 2 := by
          refine Finset.card_image_le.trans ?_
          simp [Finset.card_univ]
        have h1 := hK _ Γ hΓ A hA
        have h2 : W.ncard ≤ (Set.range fun v => {a | a ∈ A ∧ Γ.Adj v a}).ncard := by
          refine Set.ncard_le_ncard_of_injOn (fun w => {a | a ∈ A ∧ Γ.Adj (e.symm (w, false)) a})
            (fun w _ => ⟨_, rfl⟩) ?_ (Set.toFinite _)
          intro w hw w' hw' hww
          apply hWb.injOn hw hw'
          have aux : ∀ w ∈ W, ∀ i a, tr w i a ↔
              e.symm (f a, i) ∈ {a | a ∈ A ∧ Γ.Adj (e.symm (w, false)) a} := by
            intro w hw i a
            have hne : w ≠ f a := fun h => hWs hw ⟨a, h.symm⟩
            have hmem : e.symm (f a, i) ∈ A :=
              Finset.mem_image_of_mem (fun x : Fin n × Bool => e.symm (f x.1, x.2))
                (Finset.mem_univ (a, i))
            simp only [Set.mem_ofPred_eq, hmem, true_and, Γ, Gam, Equiv.apply_symm_apply, tr, ne_eq,
              EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, hne, false_and, not_false_eq_true]
            constructor
            · exact Or.inl
            · rintro (h | ⟨h, h'⟩)
              · exact h
              · subst h; exact (S_symm _ _ _ _ _).1 h'
          funext i a
          have hww' : {a | a ∈ A ∧ Γ.Adj (e.symm (w, false)) a}
            = {a | a ∈ A ∧ Γ.Adj (e.symm (w', false)) a} := hww
          exact propext ((aux w hw i a).trans (by rw [hww']; exact (aux w' hw' i a).symm))
        calc W.ncard ≤ K * A.card := h2.trans h1
          _ ≤ K * (n * 2) := by gcongr
          _ = _ := by ring
      obtain ⟨e, he⟩ := exists_enum (Set.range f ∪ W)
      have hx : ∀ a, ∃ y, e y = f a := fun a => by
        have : f a ∈ Set.range e := by rw [he]; exact Or.inl ⟨a, rfl⟩
        exact this
      choose h hh using hx
      refine ⟨_, ?_, h, (), pull e (S G m), ⟨N, G, e, hG, rfl⟩, ?_, ?_⟩
      · refine (Set.ncard_union_le _ _).trans ?_
        have : (Set.range f).ncard ≤ n := by
          rw [← Set.image_univ]
          refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
          simp [Set.ncard_univ]
        calc _ ≤ n + 2 * K * n := by gcongr
          _ = _ := by ring
      · intro σ hσ hp
        have hfix : ∀ a, σ (h a) = h a := fun a => congrFun hσ a
        ext y
        by_cases hy : e y ∈ Set.range f
        · obtain ⟨a, ha⟩ := hy
          have : h a = y := e.injective (by rw [hh, ha])
          rw [← this, hfix]; rfl
        · have hyW : e y ∈ W := by
            have : e y ∈ Set.range f ∪ W := he.le ⟨y, rfl⟩
            exact this.resolve_left hy
          have hsy : e (σ y) ∉ Set.range f := by
            rintro ⟨a, ha⟩
            have h1 : h a = σ y := e.injective (by rw [hh, ha])
            have h2 : y = h a := σ.injective (by rw [hfix, h1])
            exact hy ⟨a, by rw [← hh, ← h2]⟩
          have hsW : e (σ y) ∈ W := by
            have : e (σ y) ∈ Set.range f ∪ W := he.le ⟨σ y, rfl⟩
            exact this.resolve_left hsy
          have : e (σ y) = e y := by
            apply hWb.injOn hsW hyW
            funext i a
            have h1 := congrFun (congrFun (congrFun hp i) y) (h a)
            simp only [pull, hfix, hh] at h1
            exact h1
          simp [e.injective this]
      · funext i a b
        cases i
        · simp [dec, pull, hh, S]
        · simp only [dec, pull, hh, ite_true, S]
          apply propext
          simp only [Bool.false_eq_true, ite_false]
          rw [edist_succ]
          constructor
          · rintro ⟨w, h1, h2⟩; exact ⟨e w, h1, h2⟩
          · rintro ⟨w, h1, h2⟩
            by_cases hw : w ∈ Set.range f
            · obtain ⟨x, rfl⟩ := hw
              exact ⟨h x, by rw [hh]; exact ⟨h1, h2⟩⟩
            · have : tr w ∈ tr '' (Set.range f)ᶜ := ⟨w, hw, rfl⟩
              rw [← hWb.image_eq] at this
              obtain ⟨w', hw', htr⟩ := this
              have : w' ∈ Set.range e := by rw [he]; exact Or.inr hw'
              obtain ⟨y, rfl⟩ := this
              have t1 := congrFun (congrFun htr true) a
              have t2 := congrFun (congrFun htr false) b
              simp only [tr, S, ite_true, Bool.false_eq_true, ite_false] at t1 t2
              refine ⟨y, ?_, ?_⟩
              · rw [SimpleGraph.edist_comm] at h1 ⊢; rw [t1]; exact h1
              · rw [t2]; exact h2)
  have h2 := sum_bound n (2 * K + 1) 1 c hn hc
  simp only [Fintype.card_unit, one_pow] at this h2
  exact this.trans h2

lemma edist_le_one {V : Type*} (G : SimpleGraph V) (a b : V) :
    G.edist a b ≤ ((1 : ℕ) : ℕ∞) ↔ a = b ∨ G.Adj a b := by
  constructor
  · intro h
    by_cases hab : a = b
    · exact Or.inl hab
    · right
      have h0 : G.edist a b ≠ 0 := by simpa [SimpleGraph.edist_eq_zero_iff] using hab
      apply SimpleGraph.edist_eq_one_iff_adj.1
      exact le_antisymm (by simpa using h) (Order.one_le_iff_ne_zero.2 h0)
  · rintro (rfl | h)
    · simp
    · exact (SimpleGraph.edist_eq_one_iff_adj.2 h).le

lemma D_zero (C : GraphClass) (hC : Hereditary C) (hs : Small C) : SmallQ (D C 0) := by
  obtain ⟨c, hc⟩ := hs
  refine ⟨c + 1, by omega, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (Q 0) := ⟨fun a b => by funext i x; exact x.elim0⟩
    simpa using Set.ncard_le_one_of_subsingleton (D C 0 0)
  have hsub : D C 0 n ⊆ (fun G => S G 0) '' C n := by
    rintro q ⟨N, G, f, hG, rfl⟩
    refine ⟨G.comap f, hC _ _ f G hG, ?_⟩
    funext i a b
    cases i
    · simp only [S, pull, Bool.false_eq_true, ite_false]
      rw [edist_le_one, edist_le_one]; simp
    · simp [S, pull, SimpleGraph.edist_eq_zero_iff]
  calc _ ≤ ((fun G => S G 0) '' C n).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (C n).ncard := Set.ncard_image_le (Set.toFinite _)
    _ ≤ n ! * c ^ n := hc n hn
    _ ≤ _ := by gcongr; omega

lemma D_small (hNC : LinearNC) (C : GraphClass) (hC : Hereditary C) (hs : Small C) (m : ℕ) :
    SmallQ (D C m) := by
  induction m with
  | zero => exact D_zero C hC hs
  | succ m ih => exact D_step hNC C m ih

/-- Theorem 1 of the paper implies a positive answer to Problem 8. -/
theorem reduction (hNC : LinearNC) : Statement := by
  intro C hC hs r
  obtain ⟨c, -, hc⟩ := D_small hNC C hC hs r
  refine ⟨c, fun n _ => ?_⟩
  have hsub : powerClass C r n ⊆ (fun q : Q n => SimpleGraph.fromRel (q true)) '' D C r n := by
    rintro H ⟨N, G, f, hG, rfl⟩
    refine ⟨pull f (S G r), ⟨N, G, f, hG, rfl⟩, ?_⟩
    ext a b
    simp only [SimpleGraph.fromRel_adj, pull, S, ite_true, SimpleGraph.comap_adj, power]
    rw [G.edist_comm (u := f b)]
    simp
  exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    (Set.ncard_image_le (Set.toFinite _))).trans (hc n)

/-- Problem 8 of arXiv:2611.15299 has a positive answer. -/
theorem solution : Statement := reduction linearNC

end Swarm
