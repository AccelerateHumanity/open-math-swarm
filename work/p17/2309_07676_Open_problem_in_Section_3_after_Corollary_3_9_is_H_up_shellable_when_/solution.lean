import Mathlib

namespace Swarm

/-- A simplicial complex `(V, H)` as in Section 2 of arXiv:2309.07676: a family `H` of subsets of
the finite set `V` which contains all subsets with at most one element (`P_{≤ 1}(V) ⊆ H`; in
particular the empty set is a face) and is closed under taking subsets. -/
structure Complex (V : Type) where
  /-- The faces. -/
  faces : Set (Finset V)
  /-- `P_{≤ 1}(V) ⊆ H`. -/
  small_mem : ∀ X : Finset V, X.card ≤ 1 → X ∈ faces
  /-- If `X ⊆ I ∈ H` then `X ∈ H`. -/
  down_closed : ∀ X I : Finset V, X ⊆ I → I ∈ faces → X ∈ faces

/-- The up operator: `H^up = H ∪ {I ∪ {p} | I ∈ H, p ∈ V \ I}`. -/
def Complex.up {V : Type} [DecidableEq V] (H : Complex V) : Complex V where
  faces := H.faces ∪ {X | ∃ I ∈ H.faces, ∃ p, p ∉ I ∧ X = I ∪ {p}}
  small_mem X hX := Or.inl (H.small_mem X hX)
  down_closed X Y hXY hY := by
    rcases hY with hY | ⟨I, hI, p, hp, rfl⟩
    · exact Or.inl (H.down_closed X Y hXY hY)
    · by_cases h : p ∈ X
      · refine Or.inr ⟨X.erase p, H.down_closed _ I ?_ hI, p, by simp, ?_⟩
        · intro x hx
          have h1 := hXY (Finset.mem_of_mem_erase hx)
          have h2 := Finset.ne_of_mem_erase hx
          simpa [h2] using h1
        · ext x
          by_cases hx : x = p <;> simp [hx, h]
      · refine Or.inl (H.down_closed _ I ?_ hI)
        intro x hx
        have h1 := hXY hx
        have h2 : x ≠ p := fun e => h (e ▸ hx)
        simpa [h2] using h1

/-- A facet is a face which is maximal with respect to inclusion. -/
def Complex.IsFacet {V : Type} (H : Complex V) (F : Finset V) : Prop :=
  Maximal (· ∈ H.faces) F

/-- For a list `B` of sets, `prevInter B k` is the family
`I(B_k) = (⋃_{i < k} 2^{B_i}) ∩ 2^{B_k}`. -/
def prevInter {V : Type} (B : List (Finset V)) (k : Fin B.length) : Set (Finset V) :=
  {X | (∃ i : Fin B.length, i < k ∧ X ⊆ B.get i) ∧ X ⊆ B.get k}

/-- (Nonpure) shellability in the sense of Björner and Wachs, as used by Margolis, Rhodes and
Silva: the facets can be ordered as `B_1, ..., B_t` (each facet listed exactly once) so that for
every `k` from the second on with `|B_k| ≥ 2`, the family `I(B_k)` is pure of dimension
`|B_k| - 2`, i.e. all its maximal members have exactly `|B_k| - 1` elements. -/
def Complex.Shellable {V : Type} (H : Complex V) : Prop :=
  ∃ B : List (Finset V), B.Nodup ∧ (∀ F, F ∈ B ↔ H.IsFacet F) ∧
    ∀ k : Fin B.length, 0 < k.val → 2 ≤ (B.get k).card →
      ∀ X, Maximal (· ∈ prevInter B k) X → X.card = (B.get k).card - 1

/-- The question left open after Corollary 3.9 of S. Margolis, J. Rhodes, P. V. Silva, *Topics in
Boolean Representable Simplicial Complexes*, arXiv:2309.07676, read as an assertion: for every
simplicial complex `H` on a finite nonempty set, if `H` is shellable then `H^up` is shellable. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (H : Complex V),
    H.Shellable → H.up.Shellable

/-- The complex on `{0,...,5}` with facets `015, 012, 023, 234` (a strip of four triangles). -/
def strip : Complex (Fin 6) where
  faces := {X | X ⊆ {0, 1, 5} ∨ X ⊆ {0, 1, 2} ∨ X ⊆ {0, 2, 3} ∨ X ⊆ {2, 3, 4}}
  small_mem := by
    simp only [Set.mem_ofPred_eq]
    decide
  down_closed X I h hI := by
    rcases hI with hI | hI | hI | hI
    · exact Or.inl (h.trans hI)
    · exact Or.inr (Or.inl (h.trans hI))
    · exact Or.inr (Or.inr (Or.inl (h.trans hI)))
    · exact Or.inr (Or.inr (Or.inr (h.trans hI)))

/-- The strip is shellable, in the order `015, 012, 023, 234`. -/
theorem strip_shellable : strip.Shellable := by
  refine ⟨[{0, 1, 5}, {0, 1, 2}, {0, 2, 3}, {2, 3, 4}], by decide, ?_, ?_⟩
  · intro F
    simp only [Complex.IsFacet, Maximal, strip, Set.mem_ofPred_eq]
    constructor
    · intro hF
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl | rfl | rfl <;> decide
    · rintro ⟨h, hm⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases h with h | h | h | h
      · exact Or.inl (h.antisymm (hm (Or.inl subset_rfl) h))
      · exact Or.inr (Or.inl (h.antisymm (hm (Or.inr (Or.inl subset_rfl)) h)))
      · exact Or.inr (Or.inr (Or.inl (h.antisymm
          (hm (Or.inr (Or.inr (Or.inl subset_rfl))) h))))
      · exact Or.inr (Or.inr (Or.inr (h.antisymm
          (hm (Or.inr (Or.inr (Or.inr subset_rfl))) h))))
  · -- `E k` is the unique maximal member of `I(B_k)`
    have key : ∀ (S : Set (Finset (Fin 6))) (E X : Finset (Fin 6)), E ∈ S →
        (∀ Y ∈ S, Y ⊆ E) → Maximal (· ∈ S) X → X = E := by
      intro S E X hE hS hX
      exact (hS X hX.1).antisymm (hX.2 hE (hS X hX.1))
    intro k hk _ X hX
    fin_cases k
    · exact absurd hk (by decide)
    · rw [key _ {0, 1} X ?_ ?_ hX]
      · decide
      · exact ⟨⟨⟨0, by decide⟩, by decide, by decide⟩, by decide⟩
      · simp only [prevInter, Set.mem_ofPred_eq]; decide
    · rw [key _ {0, 2} X ?_ ?_ hX]
      · decide
      · exact ⟨⟨⟨1, by decide⟩, by decide, by decide⟩, by decide⟩
      · simp only [prevInter, Set.mem_ofPred_eq]; decide
    · rw [key _ {2, 3} X ?_ ?_ hX]
      · decide
      · exact ⟨⟨⟨2, by decide⟩, by decide, by decide⟩, by decide⟩
      · simp only [prevInter, Set.mem_ofPred_eq]; decide

/-- Every face of `strip.up` containing `4` and `5` lies in `0145` or in `2345`. -/
theorem up_faces : ∀ X ∈ strip.up.faces, 4 ∈ X → 5 ∈ X →
    X ⊆ {0, 1, 4, 5} ∨ X ⊆ {2, 3, 4, 5} := by
  have h : ∀ I : Finset (Fin 6), (I ⊆ {0, 1, 5} ∨ I ⊆ {0, 1, 2} ∨ I ⊆ {0, 2, 3} ∨ I ⊆ {2, 3, 4}) →
      ∀ p : Fin 6, 4 ∈ I ∪ {p} → 5 ∈ I ∪ {p} →
        I ∪ {p} ⊆ {0, 1, 4, 5} ∨ I ∪ {p} ⊆ {2, 3, 4, 5} := by decide
  rintro X (hX | ⟨I, hI, p, -, rfl⟩) h4 h5
  · have := h X hX 4
    have e : X ∪ {4} = X := by
      rw [Finset.union_eq_left]; simpa using h4
    rw [e] at this
    exact this h4 h5
  · exact h I hI p h4 h5

theorem mem_A : ({0, 1, 4, 5} : Finset (Fin 6)) ∈ strip.up.faces :=
  Or.inr ⟨{0, 1, 5}, Or.inl subset_rfl, 4, by decide, by decide⟩

theorem mem_B : ({2, 3, 4, 5} : Finset (Fin 6)) ∈ strip.up.faces :=
  Or.inr ⟨{2, 3, 4}, Or.inr (Or.inr (Or.inr subset_rfl)), 5, by decide, by decide⟩

theorem facet_A : strip.up.IsFacet {0, 1, 4, 5} := by
  refine ⟨mem_A, fun Y hY h => ?_⟩
  rcases up_faces Y hY (h (by decide)) (h (by decide)) with h' | h'
  · exact h'
  · exact absurd (h.trans h') (by decide)

theorem facet_B : strip.up.IsFacet {2, 3, 4, 5} := by
  refine ⟨mem_B, fun Y hY h => ?_⟩
  rcases up_faces Y hY (h (by decide)) (h (by decide)) with h' | h'
  · exact absurd (h.trans h') (by decide)
  · exact h'

/-- `0145` and `2345` are the only facets of `strip.up` containing `4` and `5`. -/
theorem facet_cases (F : Finset (Fin 6)) (hF : strip.up.IsFacet F) (h : {4, 5} ⊆ F) :
    F = {0, 1, 4, 5} ∨ F = {2, 3, 4, 5} := by
  rcases up_faces F hF.1 (h (by decide)) (h (by decide)) with h' | h'
  · exact Or.inl (h'.antisymm (hF.2 mem_A h'))
  · exact Or.inr (h'.antisymm (hF.2 mem_B h'))

/-- In a shelling, the later of the two facets `P`, `Q` containing `45` gives a contradiction. -/
theorem no_order (B : List (Finset (Fin 6))) (hn : B.Nodup) (P Q : Finset (Fin 6))
    (hPQ : Q ∩ P = {4, 5}) (hQ : Q.card = 4)
    (hB : ∀ F ∈ B, {4, 5} ⊆ F → F = P ∨ F = Q)
    (hs : ∀ k : Fin B.length, 0 < k.val → 2 ≤ (B.get k).card →
      ∀ X, Maximal (· ∈ prevInter B k) X → X.card = (B.get k).card - 1)
    (i k : Fin B.length) (hik : i < k) (hi : B.get i = P) (hk : B.get k = Q) : False := by
  have hmem : ({4, 5} : Finset (Fin 6)) ∈ prevInter B k := by
    refine ⟨⟨i, hik, ?_⟩, ?_⟩
    · rw [hi, ← hPQ]; exact Finset.inter_subset_right
    · rw [hk, ← hPQ]; exact Finset.inter_subset_left
  obtain ⟨Y, hY, hmax⟩ := (Set.toFinite (prevInter B k)).exists_le_maximal hmem
  have hc := hs k (lt_of_le_of_lt (Nat.zero_le _) hik) (by rw [hk, hQ]; norm_num) Y hmax
  rw [hk, hQ] at hc
  obtain ⟨⟨j, hjk, hj⟩, hYk⟩ := hmax.1
  rw [hk] at hYk
  have hjP : B.get j = P := by
    rcases hB (B.get j) (List.get_mem B j) (hY.trans hj) with h | h
    · exact h
    · exact absurd (hn.injective_get (h.trans hk.symm)) (ne_of_lt hjk)
  rw [hjP] at hj
  have hle := Finset.card_le_card (Finset.subset_inter hYk hj)
  rw [hPQ, hc] at hle
  exact absurd hle (by decide)

theorem up_not_shellable : ¬ strip.up.Shellable := by
  rintro ⟨B, hn, hB, hs⟩
  obtain ⟨a, ha⟩ := List.get_of_mem ((hB _).2 facet_A)
  obtain ⟨b, hb⟩ := List.get_of_mem ((hB _).2 facet_B)
  have hc : ∀ F ∈ B, {4, 5} ⊆ F → F = {0, 1, 4, 5} ∨ F = {2, 3, 4, 5} :=
    fun F hF h => facet_cases F ((hB F).1 hF) h
  rcases lt_trichotomy a b with h | h | h
  · exact no_order B hn _ _ (by decide) (by decide) hc hs a b h ha hb
  · subst h
    exact absurd (ha.symm.trans hb) (by decide)
  · exact no_order B hn _ _ (by decide) (by decide) (fun F hF h => (hc F hF h).symm) hs b a h hb ha

/-- The answer to the question is negative. -/
theorem solution : ¬ Statement := fun h =>
  up_not_shellable (h (Fin 6) strip strip_shellable)

end Swarm
