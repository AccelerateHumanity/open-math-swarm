
theorem check_tree : check [mk ([2], [4]), mk ([2], [6]), mk ([2], [9]), mk ([2], [10]),
    mk ([4], [9])] tree = true := by decide +kernel

/-! ### Reduction to weights vanishing on a 5-cycle -/

/-- an involution of the codes given by its table -/
def tab (l : List (Fin 16)) (x : Fin 16) : Fin 16 := l.getD x.val 0

theorem Step.tab {c : Fin 16 → ℕ} (l : List (Fin 16)) (h1 : ∀ x, tab l (tab l x) = x)
    (h2 : ∀ x y, A (tab l x) (tab l y) = A x y) (h : Step (fun x => c (tab l x))) : Step c :=
  Step.transport (Function.Involutive.toPerm (Swarm.tab l) h1) h2 h

/-- the reflections of the 5-cycle `0, 1, 3, 7, 15` -/
def r4 : List (Fin 16) := [0, 15, 8, 7, 4, 11, 12, 3, 2, 13, 10, 5, 6, 9, 14, 1]
/-- see `r4` -/
def r6 : List (Fin 16) := [7, 3, 5, 1, 6, 2, 4, 0, 8, 12, 10, 14, 9, 13, 11, 15]
/-- see `r4` -/
def r9 : List (Fin 16) := [1, 0, 14, 15, 9, 8, 6, 7, 5, 4, 10, 11, 13, 12, 2, 3]
/-- see `r4` -/
def r12 : List (Fin 16) := [3, 1, 2, 0, 12, 14, 13, 15, 11, 9, 10, 8, 4, 6, 5, 7]
/-- see `r4` -/
def r13 : List (Fin 16) := [15, 7, 11, 3, 13, 5, 9, 1, 14, 6, 10, 2, 12, 4, 8, 0]
/-- flips one vertex of the 5-cycle -/
def f0 : List (Fin 16) := [14, 1, 12, 3, 10, 5, 8, 7, 6, 9, 4, 11, 2, 13, 0, 15]
/-- flips one vertex of the 5-cycle -/
def f1 : List (Fin 16) := [0, 2, 1, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 14, 13, 15]
/-- flips one vertex of the 5-cycle -/
def f2 : List (Fin 16) := [0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 12, 13, 10, 11, 14, 15]
/-- flips one vertex of the 5-cycle -/
def f3 : List (Fin 16) := [0, 1, 2, 3, 8, 9, 10, 11, 4, 5, 6, 7, 12, 13, 14, 15]
/-- flips one vertex of the 5-cycle -/
def f4 : List (Fin 16) := [0, 1, 2, 3, 4, 5, 6, 7, 15, 14, 13, 12, 11, 10, 9, 8]

theorem step_zero0 {c : Fin 16 → ℕ} (h0 : c 0 = 0) (h1 : c 1 = 0) (h3 : c 3 = 0) (h7 : c 7 = 0)
    (h15 : c 15 = 0) (a1 : c 6 ≤ c 4) (a2 : c 9 ≤ c 4) (a3 : c 12 ≤ c 4) (a4 : c 13 ≤ c 4)
    (a5 : c 12 ≤ c 6) : Step c := by
  refine check_sound (dot_urow h0 h1 h3 h7 h15) tree _ check_tree ?_
  have e1 : mk ([2], [4]) = [0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0] := by decide
  have e2 : mk ([2], [6]) = [0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0] := by decide
  have e3 : mk ([2], [9]) = [0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0] := by decide
  have e4 : mk ([2], [10]) = [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0] := by decide
  have e5 : mk ([4], [9]) = [0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0] := by decide
  simp only [e1, e2, e3, e4, e5, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [dot, vals, U] <;> omega

theorem step_zero1 {c : Fin 16 → ℕ} (h0 : c 0 = 0) (h1 : c 1 = 0) (h3 : c 3 = 0) (h7 : c 7 = 0)
    (h15 : c 15 = 0) (a1 : c 6 ≤ c 4) (a2 : c 9 ≤ c 4) (a3 : c 12 ≤ c 4) (a4 : c 13 ≤ c 4) :
    Step c := by
  by_cases h : c 12 ≤ c 6
  · exact step_zero0 h0 h1 h3 h7 h15 a1 a2 a3 a4 h
  · exact Step.tab r4 (by decide +kernel) (by decide +kernel)
      (step_zero0 h0 h15 h7 h3 h1 a3 a4 a1 a2 (by change c 6 ≤ c 12; omega))

theorem step_zero {c : Fin 16 → ℕ} (h0 : c 0 = 0) (h1 : c 1 = 0) (h3 : c 3 = 0) (h7 : c 7 = 0)
    (h15 : c 15 = 0) : Step c := by
  have : (c 6 ≤ c 4 ∧ c 9 ≤ c 4 ∧ c 12 ≤ c 4 ∧ c 13 ≤ c 4) ∨
      (c 4 ≤ c 6 ∧ c 9 ≤ c 6 ∧ c 12 ≤ c 6 ∧ c 13 ≤ c 6) ∨
      (c 6 ≤ c 9 ∧ c 4 ≤ c 9 ∧ c 12 ≤ c 9 ∧ c 13 ≤ c 9) ∨
      (c 6 ≤ c 12 ∧ c 9 ≤ c 12 ∧ c 4 ≤ c 12 ∧ c 13 ≤ c 12) ∨
      (c 6 ≤ c 13 ∧ c 9 ≤ c 13 ∧ c 12 ≤ c 13 ∧ c 4 ≤ c 13) := by omega
  have key : ∀ l : List (Fin 16), (∀ x, tab l (tab l x) = x) →
      (∀ x y, A (tab l x) (tab l y) = A x y) →
      c (tab l 0) = 0 → c (tab l 1) = 0 → c (tab l 3) = 0 → c (tab l 7) = 0 → c (tab l 15) = 0 →
      c (tab l 6) ≤ c (tab l 4) → c (tab l 9) ≤ c (tab l 4) → c (tab l 12) ≤ c (tab l 4) →
      c (tab l 13) ≤ c (tab l 4) → Step c := by
    intro l i1 i2 b0 b1 b3 b7 b15 d1 d2 d3 d4
    exact Step.tab l i1 i2 (step_zero1 (c := fun x => c (tab l x)) b0 b1 b3 b7 b15 d1 d2 d3 d4)
  rcases this with h | h | h | h | h
  · exact step_zero1 h0 h1 h3 h7 h15 h.1 h.2.1 h.2.2.1 h.2.2.2
  · refine key r6 (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [tab, r6, h0, h1, h3, h7, h15, h]
  · refine key r9 (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [tab, r9, h0, h1, h3, h7, h15, h]
  · refine key r12 (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [tab, r12, h0, h1, h3, h7, h15, h]
  · refine key r13 (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [tab, r13, h0, h1, h3, h7, h15, h]

/-- if the 5-cycle `0, 1, 3, 7, 15` is not heavier than its five flips, then either it has weight
zero or its vertices can be matched to their flips -/
theorem step_min {c : Fin 16 → ℕ} (a0 : c 0 ≤ c 14) (a1 : c 1 ≤ c 2) (a2 : c 3 ≤ c 5)
    (a3 : c 7 ≤ c 11) (a4 : c 15 ≤ c 8) : Step c := by
  by_cases h : c 0 = 0 ∧ c 1 = 0 ∧ c 3 = 0 ∧ c 7 = 0 ∧ c 15 = 0
  · exact step_zero h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  refine Or.inr ⟨[(0, 14, c 0), (1, 2, c 1), (3, 5, c 3), (7, 11, c 7), (15, 8, c 15)],
    ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    decide
  · have hs : ∀ z, z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 7 ∨ z = 15 →
        load [(0, 14, c 0), (1, 2, c 1), (3, 5, c 3), (7, 11, c 7), (15, 8, c 15)] z = c z := by
      rintro z (rfl | rfl | rfl | rfl | rfl) <;> simp [load]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro z h1 h2 <;> apply hs <;> revert z <;> decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    decide
  · intro x
    fin_cases x <;> simp [load] <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    omega

theorem step (c : Fin 16 → ℕ) : Step c := by
  classical
  let w : Equiv.Perm (Fin 16) → ℕ := fun g => c (g 0) + c (g 1) + c (g 3) + c (g 7) + c (g 15)
  obtain ⟨g, hg, hmin⟩ := Finset.exists_min_image
    ((Finset.univ : Finset (Equiv.Perm (Fin 16))).filter (fun g => ∀ x y, A (g x) (g y) = A x y))
    w ⟨1, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg hmin
  have key : ∀ l : List (Fin 16), (∀ x, tab l (tab l x) = x) →
      (∀ x y, A (tab l x) (tab l y) = A x y) →
      w g ≤ c (g (tab l 0)) + c (g (tab l 1)) + c (g (tab l 3)) + c (g (tab l 7)) +
        c (g (tab l 15)) := by
    intro l h1 h2
    exact hmin ((Function.Involutive.toPerm (tab l) h1).trans g)
      (fun x y => (hg _ _).trans (h2 x y))
  refine Step.transport g hg (step_min ?_ ?_ ?_ ?_ ?_)
  · have := key f0 (by decide +kernel) (by decide +kernel)
    simp [tab, f0, w] at this; exact this
  · have := key f1 (by decide +kernel) (by decide +kernel)
    simp [tab, f1, w] at this; exact this
  · have := key f2 (by decide +kernel) (by decide +kernel)
    simp [tab, f2, w] at this; exact this
  · have := key f3 (by decide +kernel) (by decide +kernel)
    simp [tab, f3, w] at this; exact this
  · have := key f4 (by decide +kernel) (by decide +kernel)
    simp [tab, f4, w] at this; exact this

