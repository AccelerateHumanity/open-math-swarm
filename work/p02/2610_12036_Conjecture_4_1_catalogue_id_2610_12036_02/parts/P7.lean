/-! ### Coning -/

section Cone

set_option linter.unusedSectionVars false

variable {C U : Type} [DecidableEq C] [Fintype C] [DecidableEq U] [Fintype U]
  {κ : Type} [DecidableEq κ] [Fintype κ]

/-- The iterated cone over the graph `H` with set of cone vertices `C`: all the edges on `C ⊕ U`
except those edges on `U` which are not in `H`. -/
def cone (C : Type) [DecidableEq C] [Fintype C] (H : Finset (Sym2 U)) : Finset (Sym2 (C ⊕ U)) :=
  (cliqueFin Finset.univ).filter fun e => ∀ u w : U, e = s(Sum.inr u, Sum.inr w) → s(u, w) ∈ H

lemma mem_cone_inr {H : Finset (Sym2 U)} (hH : (H : Set (Sym2 U)) ⊆ cliqueEdges Finset.univ)
    {u w : U} : s((Sum.inr u : C ⊕ U), Sum.inr w) ∈ cone C H ↔ s(u, w) ∈ H := by
  simp only [cone, Finset.mem_filter, mem_cliqueFin, mem_clique]
  constructor
  · exact fun h => h.2 u w rfl
  · intro h
    refine ⟨⟨fun h' => (mem_clique.1 (hH h)).1 (Sum.inr_injective h'), by simp, by simp⟩, ?_⟩
    intro u' w' h'
    rcases Sym2.eq_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← Sum.inr_injective h1, ← Sum.inr_injective h2]; exact h
    · rw [← Sum.inr_injective h1, ← Sum.inr_injective h2, Sym2.eq_swap]; exact h

lemma mem_cone_inl {H : Finset (Sym2 U)} {i : C} {y : C ⊕ U} :
    s(Sum.inl i, y) ∈ cone C H ↔ Sum.inl i ≠ y := by
  simp only [cone, Finset.mem_filter, mem_cliqueFin, mem_clique]
  constructor
  · exact fun h => h.1.1
  · intro h
    refine ⟨⟨h, by simp, by simp⟩, fun u w h' => ?_⟩
    rcases Sym2.eq_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1

lemma cone_mono {H H' : Finset (Sym2 U)} (h : H ⊆ H') : cone C H ⊆ cone C H' := by
  intro e he
  rw [cone, Finset.mem_filter] at he ⊢
  exact ⟨he.1, fun u w h' => h (he.2 u w h')⟩

/-- the position of the cone: the cone vertices are the first basis vectors -/
def conePt (Q : U → κ → ℚ) (T : U → C → ℚ) : C ⊕ U → C ⊕ κ → ℚ
  | Sum.inl i, Sum.inl j => if i = j then 1 else 0
  | Sum.inl _, Sum.inr _ => 0
  | Sum.inr u, Sum.inl j => T u j
  | Sum.inr u, Sum.inr k => Q u k

/-- the restriction of a stress to the base graph -/
def base (c : Sym2 (C ⊕ U) → ℚ) : Sym2 U → ℚ := fun e => c (Sym2.map Sum.inr e)

lemma base_stress {Q : U → κ → ℚ} {T : U → C → ℚ} {H : Finset (Sym2 U)}
    {c : Sym2 (C ⊕ U) → ℚ} (hc : IsStress (conePt Q T) (cone C H) c) :
    IsStress Q H (base c) := by
  constructor
  · intro e he
    induction e with | _ u w =>
    rcases hc.1 _ he with h | h
    · left
      exact (Finset.mem_filter.1 (Finset.mem_coe.1 h)).2 u w rfl
    · right
      simpa using h
  · intro u k
    have := hc.2 (Sum.inr u) (Sum.inr k)
    simp only [Fintype.sum_sum_type, conePt, mul_zero, Finset.sum_const_zero, zero_add] at this
    exact this

/-- the coefficients at a cone vertex are determined by the others -/
lemma cone_coeff {Q : U → κ → ℚ} {T : U → C → ℚ} {F : Set (Sym2 (C ⊕ U))}
    {c : Sym2 (C ⊕ U) → ℚ} (hc : IsStress (conePt Q T) F c) (x : C ⊕ U) (j : C) :
    c s(x, Sum.inl j) + ∑ w, c s(x, Sum.inr w) * T w j = 0 := by
  have := hc.2 x (Sum.inl j)
  simpa [Fintype.sum_sum_type, conePt] using this

lemma base_zero {Q : U → κ → ℚ} {T : U → C → ℚ} {F : Set (Sym2 (C ⊕ U))}
    {c : Sym2 (C ⊕ U) → ℚ} (hc : IsStress (conePt Q T) F c) (h0 : base c = 0) : c = 0 := by
  have h1 : ∀ u w, c s(Sum.inr u, Sum.inr w) = 0 := fun u w => congrFun h0 s(u, w)
  have h2 : ∀ u j, c s(Sum.inr u, Sum.inl j) = 0 := by
    intro u j
    have := cone_coeff hc (Sum.inr u) j
    simpa [h1] using this
  have h3 : ∀ i j, c s(Sum.inl i, Sum.inl j) = 0 := by
    intro i j
    have := cone_coeff hc (Sum.inl i) j
    have h4 : ∀ w, c s(Sum.inl i, Sum.inr w) = 0 := fun w => by rw [Sym2.eq_swap]; exact h2 w i
    simpa [h4] using this
  ext e
  induction e with | _ x y =>
  rcases x with i | u <;> rcases y with j | w
  · exact h3 i j
  · rw [Sym2.eq_swap]; exact h2 w i
  · exact h2 u j
  · exact h1 u w

/-- cones of independent graphs are independent -/
lemma GI_cone {H : Finset (Sym2 U)} (h : GI κ (H : Set (Sym2 U))) :
    GI (C ⊕ κ) (cone C H : Set (Sym2 (C ⊕ U))) := by
  obtain ⟨Q, hQ⟩ := h
  exact ⟨conePt Q 0, fun c hc => base_zero hc (hQ _ (base_stress hc))⟩

/-- If deleting any edge of `H` gives an independent graph, then so does deleting any edge of the
cone over `H`. -/
lemma GI_cone_del {H : Finset (Sym2 U)} (hH : (H : Set (Sym2 U)) ⊆ cliqueEdges Finset.univ)
    (h : ∀ g ∈ H, GI κ (H.erase g : Set (Sym2 U))) (ht : ∀ u : U, (nb H u).Nonempty)
    (hHn : H.Nonempty)
    {e : Sym2 (C ⊕ U)} (he : e ∈ cone C H) :
    GI (C ⊕ κ) ((cone C H : Set (Sym2 (C ⊕ U))) \ {e}) := by
  classical
  obtain ⟨Q, hQ⟩ := exists_generic (V := U) (κ := κ)
  by_cases hdep : PI Q (H : Set (Sym2 U))
  · exact (GI_cone ⟨Q, hdep⟩).mono Set.sdiff_subset
  -- the stress of `H`
  unfold PI at hdep
  push Not at hdep
  obtain ⟨c0, hc0, hne⟩ := hdep
  have hfull : ∀ b, IsStress Q H b → ∀ g ∈ H, b g = 0 → b = 0 := by
    intro b hb g hg h0
    refine hQ _ (h g hg) b ⟨fun e he => ?_, hb.2⟩
    rcases hb.1 e he with h1 | h1
    · left
      exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨by rintro rfl; exact he h0, h1⟩)
    · exact Or.inr h1
  have hnz : ∀ g ∈ H, c0 g ≠ 0 := fun g hg h0 => hne (hfull c0 hc0 g hg h0)
  have mult : ∀ b, IsStress Q H b → ∀ g ∈ H, ∃ t : ℚ, ∀ e, b e = t * c0 e := by
    intro b hb g hg
    refine ⟨b g / c0 g, fun e => ?_⟩
    have := hfull (fun e => b e - b g / c0 g * c0 e) ⟨fun e he => ?_, fun x k => ?_⟩ g hg (by
      field_simp [hnz g hg]; ring)
    · have := congrFun this e
      simp only [Pi.zero_apply] at this
      linarith
    · by_contra hcon
      have h1 : b e = 0 := by by_contra h1; exact hcon (hb.1 e h1)
      have h2 : c0 e = 0 := by by_contra h2; exact hcon (hc0.1 e h2)
      exact he (by simp [h1, h2])
    · have h1 := hb.2 x k
      have h2 := hc0.2 x k
      calc ∑ y, (b s(x, y) - b g / c0 g * c0 s(x, y)) * Q y k
          = ∑ y, b s(x, y) * Q y k - b g / c0 g * ∑ y, c0 s(x, y) * Q y k := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun y _ => by ring
        _ = 0 := by rw [h1, h2]; ring
  -- it is enough to choose `T` such that the coefficient at `e` sees the multiple
  have fin : ∀ T : U → C → ℚ, (∀ c, IsStress (conePt Q T) (cone C H) c → c e = 0 →
      ∀ t : ℚ, (∀ e, base c e = t * c0 e) → t = 0) →
      GI (C ⊕ κ) ((cone C H : Set (Sym2 (C ⊕ U))) \ {e}) := by
    intro T hT
    refine ⟨conePt Q T, fun c hc => ?_⟩
    have hc' : IsStress (conePt Q T) (cone C H) c := ⟨fun e he => (hc.1 e he).imp_left
      (fun h => h.1), hc.2⟩
    have hce : c e = 0 := by
      by_contra h1
      rcases hc.1 e h1 with h2 | h2
      · exact h2.2 rfl
      · exact (mem_cliqueFin.1 (Finset.mem_filter.1 he).1).1 h2
    refine base_zero hc ?_
    obtain ⟨g, hg⟩ := hHn
    obtain ⟨t, ht⟩ := mult _ (base_stress hc') g hg
    have := hT c hc' hce t ht
    ext e; rw [ht e, this, zero_mul]; rfl
  have caseA : ∀ (i : C) (u : U), GI (C ⊕ κ) ((cone C H : Set (Sym2 (C ⊕ U))) \
      {s(Sum.inr u, Sum.inl i)}) ∨ e ≠ s(Sum.inr u, Sum.inl i) := by
    intro i u
    by_cases heq : e = s(Sum.inr u, Sum.inl i)
    · left
      rw [← heq]
      obtain ⟨w0, hw0⟩ := ht u
      refine fin (fun w _ => if w = w0 then 1 else 0) fun c hc hce t htc => ?_
      have h1 := cone_coeff hc (Sum.inr u) i
      rw [heq] at hce
      have h2 : ∀ w, c s(Sum.inr u, Sum.inr w) = t * c0 s(u, w) := fun w => htc s(u, w)
      simp only [hce, h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, zero_add] at h1
      exact (mul_eq_zero.1 h1).resolve_right (hnz _ (mem_nb.1 hw0))
    · exact Or.inr heq
  induction e with | _ x y =>
  rcases x with i | u <;> rcases y with j | w
  · have hij : i ≠ j := by
      have := mem_cone_inl.1 he
      exact fun h => this (by rw [h])
    obtain ⟨g, hg⟩ := hHn
    induction g with | _ w0 z0 =>
    refine fin (fun w j' => if j' = j then (if w = w0 then 1 else 0) else
      (if w = z0 then 1 else 0)) fun c hc hce t htc => ?_
    have h1 := cone_coeff hc (Sum.inl i) j
    simp only [hce, ite_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        zero_add] at h1
    have h2 := cone_coeff hc (Sum.inr w0) i
    rw [Sym2.eq_swap] at h1
    have h3 : ∀ w, c s(Sum.inr w0, Sum.inr w) = t * c0 s(w0, w) := fun w => htc s(w0, w)
    simp only [h1, h3, hij, ite_false, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, zero_add] at h2
    exact (mul_eq_zero.1 h2).resolve_right (hnz _ hg)
  · rcases caseA i w with h1 | h1
    · rw [Sym2.eq_swap]; exact h1
    · exact absurd Sym2.eq_swap h1
  · exact (caseA j u).resolve_right (fun h => h rfl)
  · have hg : s(u, w) ∈ H := (mem_cone_inr hH).1 he
    refine fin 0 fun c hc hce t htc => ?_
    have h1 : c s(Sum.inr u, Sum.inr w) = t * c0 s(u, w) := htc s(u, w)
    rw [hce] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right (hnz _ hg)

end Cone

