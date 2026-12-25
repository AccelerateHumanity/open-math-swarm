
lemma hL_of {L : FirstOrder.Language.{0,0}} [L.Structure ℤ]
    (h : ∀ (k : ℕ) (s : Set (Fin k → ℤ)), (∅ : Set ℤ).Definable L s →
      (∅ : Set ℤ).Definable Language.order s) {α : Type} [Finite α] {P : (α → ℤ) → Prop}
    (hP : Df L P) : Df Language.order P := by
  have e := Finite.equivFin α
  have h1 := h _ _ (hP.re e)
  have h2 := Df.re (P := fun v => P fun i => v (e i)) h1 e.symm
  refine h2.congr fun v => ?_
  simp

/-- test -/
theorem dichotomy (L : FirstOrder.Language.{0,0}) [L.Structure ℤ]
    (h : ∀ (k : ℕ) (s : Set (Fin k → ℤ)), (∅ : Set ℤ).Definable L s →
      (∅ : Set ℤ).Definable Language.order s) :
    (∅ : Set ℤ).Definable L {v : Fin 2 → ℤ | |v 0 - v 1| = 1} ∨
    ∀ (k : ℕ) (s : Set (Fin k → ℤ)), (∅ : Set ℤ).Definable L s → (∅ : Set ℤ).Definable succLang s := by
  by_cases h1 : D0 L 1
  · left; exact dist_of one_pos h1 fun k _ => one_dvd k
  · right
    intro k s hs
    obtain ⟨m, hm⟩ := order_free (P := fun v => v ∈ s) (hL_of h) hs h1
    exact df_succ_of hm
#print axioms dichotomy
