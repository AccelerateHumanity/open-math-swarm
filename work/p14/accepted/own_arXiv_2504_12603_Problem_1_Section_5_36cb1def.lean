import Mathlib

open Cardinal

namespace Swarm

/-- A Mazurkiewicz set: a subset of the plane that meets every straight line (a one-dimensional
real affine subspace) in exactly two points. -/
def IsMazurkiewicz (M : Set (ℝ × ℝ)) : Prop :=
  ∀ L : AffineSubspace ℝ (ℝ × ℝ), (L : Set (ℝ × ℝ)).Nonempty →
    Module.finrank ℝ L.direction = 1 → (M ∩ (L : Set (ℝ × ℝ))).ncard = 2

/-- The graph of a function `h : ℝ → ℝ`. -/
def graph (h : ℝ → ℝ) : Set (ℝ × ℝ) := {p | p.2 = h p.1}

/-- A Hamel function in the sense of Plotka: the graph is a basis of `ℝ²` over `ℚ`. -/
def IsHamelFunction (h : ℝ → ℝ) : Prop :=
  LinearIndependent ℚ (fun p : graph h => (p : ℝ × ℝ)) ∧ Submodule.span ℚ (graph h) = ⊤

/-- The rotation of the plane about the origin by the angle `θ`. -/
noncomputable def rot (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * p.1 - Real.sin θ * p.2, Real.sin θ * p.1 + Real.cos θ * p.2)

/-- Problem 1 (Section 5) of C.-H. Pan, "Mazurkiewicz sets and containment of
Sierpiński-Zygmund functions under rotations", arXiv:2504.12603, answered affirmatively:
there is a Mazurkiewicz set containing no graph of a Hamel function in every direction, i.e.
no rotation of it about the origin contains the graph of a Hamel function. -/
def Statement : Prop :=
  ∃ M : Set (ℝ × ℝ), IsMazurkiewicz M ∧
    ∀ θ : ℝ, ∀ h : ℝ → ℝ, IsHamelFunction h → ¬ graph h ⊆ rot θ '' M

/-- Twice the signed area of the triangle `p q r`. -/
def D (p q r : ℝ × ℝ) : ℝ := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- The invariant of the recursion: no origin and no three collinear points. -/
def Good (A : Set (ℝ × ℝ)) : Prop :=
  (0 : ℝ × ℝ) ∉ A ∧ ∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A, p ≠ q → p ≠ r → q ≠ r → D p q r ≠ 0

/-- `x` lies on the line through `p` in direction `d`. -/
def On (p d x : ℝ × ℝ) : Prop := (x.1 - p.1) * d.2 - (x.2 - p.2) * d.1 = 0

/-- The six-point configuration. -/
def C : Finset (ℤ × ℤ) := {(1,0),(1,1),(2,0),(2,1),(3,3),(3,4)}

/-- The point `n a + q u`. -/
def P (a u : ℝ × ℝ) (c : ℤ × ℤ) : ℝ × ℝ := (c.1 * a.1 + c.2 * u.1, c.1 * a.2 + c.2 * u.2)

/-- The requirement attached to a point `p` and a direction `d`. -/
def Sat (t : (ℝ × ℝ) × (ℝ × ℝ)) (A : Set (ℝ × ℝ)) : Prop :=
  t.2 ≠ 0 → (∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ On t.1 t.2 x ∧ On t.1 t.2 y) ∧
    ∃ a : ℝ × ℝ, ∃ l : ℝ, l ≠ 0 ∧ a.1 * t.2.2 - a.2 * t.2.1 ≠ 0 ∧ ∀ c ∈ C, P a (l • t.2) c ∈ A

lemma exists_avoid {J : Type} (hJ : #J < 𝔠) (B : J → Set ℝ) (hB : ∀ j, (B j).Countable) :
    ∃ t : ℝ, ∀ j, t ∉ B j := by
  by_contra hcon
  push Not at hcon
  have h1 : (⋃ j, B j) = Set.univ := by
    ext t; simpa using hcon t
  have h2 : #(⋃ j, B j) ≤ #J * ℵ₀ := by
    refine (mk_iUnion_le B).trans ?_
    gcongr
    exact ciSup_le' fun j => (hB j).le_aleph0
  rw [h1, mk_univ_real] at h2
  exact absurd h2 (not_le.2 (mul_lt_of_lt aleph0_le_continuum hJ aleph0_lt_continuum))

lemma quad_countable (α β γ : ℝ) (h : α ≠ 0 ∨ β ≠ 0) :
    {t : ℝ | α * t ^ 2 + β * t + γ = 0}.Countable := by
  have hp : (Polynomial.C α * Polynomial.X ^ 2 + Polynomial.C β * Polynomial.X +
      Polynomial.C γ : Polynomial ℝ) ≠ 0 := by
    intro h0
    have e0 := congrArg (Polynomial.eval 0) h0
    have e1 := congrArg (Polynomial.eval 1) h0
    have e2 := congrArg (Polynomial.eval (-1)) h0
    simp at e0 e1 e2
    rcases h with h | h
    · exact h (by linarith)
    · exact h (by linarith)
  refine ((Polynomial.finite_setOfPred_isRoot hp).subset ?_).countable
  intro t ht
  simpa [Polynomial.IsRoot] using ht

lemma D_rot (p q r : ℝ × ℝ) : D p q r = D q r p := by unfold D; ring
lemma D_swap (p q r : ℝ × ℝ) : D p q r = - D q p r := by unfold D; ring

lemma mk_prod_lt {A B : Type} (hA : #A < 𝔠) (hB : #B < 𝔠) : #(A × B) < 𝔠 := by
  rw [mk_prod, lift_id, lift_id]
  exact mul_lt_of_lt aleph0_le_continuum hA hB

lemma mk_sum_lt {A B : Type} (hA : #A < 𝔠) (hB : #B < 𝔠) : #(A ⊕ B) < 𝔠 := by
  rw [mk_sum, lift_id, lift_id]
  exact add_lt_of_lt aleph0_le_continuum hA hB

lemma mk_fin_lt {A : Type} [Finite A] : #A < 𝔠 := (lt_aleph0_of_finite A).trans aleph0_lt_continuum

/-- Union of an old good set with new points. -/
lemma good_union {A N : Set (ℝ × ℝ)} (hA : Good A) (h0 : (0 : ℝ × ℝ) ∉ N)
    (h1 : ∀ s ∈ A, ∀ s' ∈ A, s ≠ s' → ∀ x ∈ N, D s s' x ≠ 0)
    (h2 : ∀ s ∈ A, ∀ x ∈ N, ∀ y ∈ N, x ≠ y → D x y s ≠ 0)
    (h3 : ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, x ≠ y → x ≠ z → y ≠ z → D x y z ≠ 0) :
    Good (A ∪ N) := by
  refine ⟨by rintro (h | h); exacts [hA.1 h, h0 h], ?_⟩
  rintro p (hp | hp) q (hq | hq) r (hr | hr) hpq hpr hqr
  · exact hA.2 p hp q hq r hr hpq hpr hqr
  · exact h1 p hp q hq hpq r hr
  · rw [← D_rot]; exact h1 r hr p hp hpr.symm q hq
  · rw [D_rot]; exact h2 p hp q hq r hr hqr
  · rw [D_rot]; exact h1 q hq r hr hqr p hp
  · rw [← D_rot]; exact h2 q hq r hr p hp hpr.symm
  · exact h2 r hr p hp q hq hpq
  · exact h3 p hp q hq r hr hpq hpr hqr

lemma add_point {A : Set (ℝ × ℝ)} (hA : Good A) (hc : #A < 𝔠) (p d : ℝ × ℝ) (hd : d ≠ 0)
    (hs : ∀ x ∈ A, ∀ y ∈ A, On p d x → On p d y → x = y) :
    ∃ z, z ∉ A ∧ On p d z ∧ Good (A ∪ {z}) := by
  have hd' : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
    by_contra h; push Not at h; exact hd (Prod.ext h.1 h.2)
  have key : ∀ s : ℝ × ℝ, {t : ℝ | (p.1 + t * d.1, p.2 + t * d.2) = s}.Countable := by
    intro s
    rcases hd' with h | h
    · refine (quad_countable 0 d.1 (p.1 - s.1) (Or.inr h)).mono ?_
      intro t ht
      have := congrArg Prod.fst ht
      simp only [Set.mem_ofPred_eq] at this ⊢
      linarith
    · refine (quad_countable 0 d.2 (p.2 - s.2) (Or.inr h)).mono ?_
      intro t ht
      have := congrArg Prod.snd ht
      simp only [Set.mem_ofPred_eq] at this ⊢
      linarith
  obtain ⟨t, ht⟩ := exists_avoid (J := (A × A) ⊕ (A ⊕ Unit))
    (mk_sum_lt (mk_prod_lt hc hc) (mk_sum_lt hc mk_fin_lt))
    (Sum.elim (fun s => {t : ℝ | (s.1 : ℝ × ℝ) ≠ s.2 ∧
        D s.1 s.2 (p.1 + t * d.1, p.2 + t * d.2) = 0})
      (Sum.elim (fun s => {t : ℝ | (p.1 + t * d.1, p.2 + t * d.2) = (s : ℝ × ℝ)})
        (fun _ => {t : ℝ | (p.1 + t * d.1, p.2 + t * d.2) = (0 : ℝ × ℝ)}))) (by
      rintro (⟨⟨s, hs1⟩, ⟨s', hs2⟩⟩ | s | _)
      · simp only [Sum.elim_inl]
        by_cases hne : s = s'
        · simp [hne]
        by_cases hk : (s'.1 - s.1) * d.2 - (s'.2 - s.2) * d.1 = 0
        · refine Set.Countable.mono (s₂ := ∅) ?_ Set.countable_empty
          rintro t ⟨-, h0⟩
          exfalso
          apply hne
          have e : (s'.1 - s.1) * (p.2 - s.2) - (s'.2 - s.2) * (p.1 - s.1) = 0 := by
            unfold D at h0
            simp only at h0
            linear_combination h0 - t * hk
          have hne' : s'.1 - s.1 ≠ 0 ∨ s'.2 - s.2 ≠ 0 := by
            by_contra h; push Not at h
            exact hne (Prod.ext (by linarith [h.1]) (by linarith [h.2]))
          have e1 : On p d s := by
            unfold On
            rcases hne' with h | h
            · apply mul_left_cancel₀ h
              linear_combination (s.1 - p.1) * hk + d.1 * e
            · apply mul_left_cancel₀ h
              linear_combination (s.2 - p.2) * hk + d.2 * e
          refine hs s hs1 s' hs2 e1 ?_
          unfold On at e1 ⊢
          linear_combination e1 + hk
        · refine (quad_countable 0 ((s'.1 - s.1) * d.2 - (s'.2 - s.2) * d.1)
            ((s'.1 - s.1) * (p.2 - s.2) - (s'.2 - s.2) * (p.1 - s.1)) (Or.inr hk)).mono ?_
          rintro t ⟨-, h0⟩
          unfold D at h0
          simp only [Set.mem_ofPred_eq] at h0 ⊢
          linear_combination h0
      · exact key s
      · exact key 0)
  refine ⟨(p.1 + t * d.1, p.2 + t * d.2), fun h => ht (Sum.inr (Sum.inl ⟨_, h⟩)) rfl,
    by unfold On; ring, good_union hA ?_ ?_ ?_ ?_⟩
  · intro h; exact ht (Sum.inr (Sum.inr ())) (Set.mem_singleton_iff.1 h).symm
  · rintro s h s' h' hne x rfl h0
    exact ht (Sum.inl (⟨s, h⟩, ⟨s', h'⟩)) ⟨hne, h0⟩
  · rintro s h x rfl y rfl hne; exact absurd rfl hne
  · rintro x rfl y rfl z rfl hne; exact absurd rfl hne

lemma mk_union_fin {A F : Set (ℝ × ℝ)} (hc : #A < 𝔠) (hF : F.Finite) : #(A ∪ F : Set _) < 𝔠 :=
  (mk_union_le A F).trans_lt
    (add_lt_of_lt aleph0_le_continuum hc (hF.lt_aleph0.trans aleph0_lt_continuum))

lemma line_step {A : Set (ℝ × ℝ)} (hA : Good A) (hc : #A < 𝔠) (p d : ℝ × ℝ) (hd : d ≠ 0) :
    ∃ F : Set (ℝ × ℝ), F.Finite ∧ Good (A ∪ F) ∧
      ∃ x ∈ A ∪ F, ∃ y ∈ A ∪ F, x ≠ y ∧ On p d x ∧ On p d y := by
  by_cases h : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ On p d x ∧ On p d y
  · exact ⟨∅, Set.finite_empty, by simpa using hA, by simpa using h⟩
  have hs : ∀ x ∈ A, ∀ y ∈ A, On p d x → On p d y → x = y := by
    intro x hx y hy h1 h2
    by_contra hne
    exact h ⟨x, hx, y, hy, hne, h1, h2⟩
  obtain ⟨z, hz, hz1, hz2⟩ := add_point hA hc p d hd hs
  by_cases h' : ∃ x ∈ A ∪ {z}, ∃ y ∈ A ∪ {z}, x ≠ y ∧ On p d x ∧ On p d y
  · exact ⟨{z}, Set.finite_singleton z, hz2, h'⟩
  have hs' : ∀ x ∈ A ∪ {z}, ∀ y ∈ A ∪ {z}, On p d x → On p d y → x = y := by
    intro x hx y hy h1 h2
    by_contra hne
    exact h' ⟨x, hx, y, hy, hne, h1, h2⟩
  obtain ⟨w, hw, hw1, hw2⟩ :=
    add_point hz2 (mk_union_fin hc (Set.finite_singleton z)) p d hd hs'
  refine ⟨{z} ∪ {w}, (Set.finite_singleton z).union (Set.finite_singleton w), ?_, ?_⟩
  · rw [← Set.union_assoc]; exact hw2
  · refine ⟨z, by simp, w, by simp, ?_, hz1, hw1⟩
    rintro rfl
    exact hw (by simp)

lemma C_det : ∀ i ∈ C, ∀ j ∈ C, ∀ k ∈ C, i ≠ j → i ≠ k → j ≠ k →
    (j.1 - i.1) * (k.2 - i.2) - (j.2 - i.2) * (k.1 - i.1) ≠ 0 := by decide

lemma C_pos : ∀ i ∈ C, i.1 ≠ 0 := by decide

lemma config_step {A : Set (ℝ × ℝ)} (hA : Good A) (hc : #A < 𝔠) (d : ℝ × ℝ) (hd : d ≠ 0) :
    ∃ F : Set (ℝ × ℝ), F.Finite ∧ Good (A ∪ F) ∧
      ∃ a : ℝ × ℝ, ∃ l : ℝ, l ≠ 0 ∧ a.1 * d.2 - a.2 * d.1 ≠ 0 ∧ ∀ c ∈ C, P a (l • d) c ∈ A ∪ F := by
  have hd' : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
    by_contra h; push Not at h; exact hd (Prod.ext h.1 h.2)
  -- choice of the scale
  obtain ⟨l, hl⟩ := exists_avoid (J := A ⊕ Unit) (mk_sum_lt hc mk_fin_lt)
    (Sum.elim (fun s => ⋃ q : ℚ, {l : ℝ | (s : ℝ × ℝ) = ((q * l) * d.1, (q * l) * d.2)})
      (fun _ => {0})) (by
      rintro (⟨s, hs⟩ | _)
      · simp only [Sum.elim_inl]
        refine Set.countable_iUnion fun q => ?_
        by_cases hq : (q : ℝ) = 0
        · refine Set.Countable.mono (s₂ := ∅) ?_ Set.countable_empty
          intro l h
          exfalso
          simp only [Set.mem_ofPred_eq] at h
          apply hA.1
          rw [hq] at h
          simp only [zero_mul] at h
          rw [h] at hs
          exact hs
        · rcases hd' with h | h
          · refine (quad_countable 0 (q * d.1) (- s.1) (Or.inr (mul_ne_zero hq h))).mono ?_
            intro l hl
            have := congrArg Prod.fst hl
            simp only [Set.mem_ofPred_eq] at this ⊢
            linarith
          · refine (quad_countable 0 (q * d.2) (- s.2) (Or.inr (mul_ne_zero hq h))).mono ?_
            intro l hl
            have := congrArg Prod.snd hl
            simp only [Set.mem_ofPred_eq] at this ⊢
            linarith
      · exact Set.countable_singleton 0)
  have hl0 : l ≠ 0 := fun h => hl (Sum.inr ()) (by simp [h])
  have hlq : ∀ s ∈ A, ∀ q : ℚ, s ≠ ((q * l) * d.1, (q * l) * d.2) := by
    intro s hs q h
    exact hl (Sum.inl ⟨s, hs⟩) (Set.mem_iUnion.2 ⟨q, h⟩)
  obtain ⟨u, hu⟩ : ∃ u : ℝ × ℝ, u = l • d := ⟨_, rfl⟩
  have hu1 : u.1 = l * d.1 := by rw [hu]; rfl
  have hu2 : u.2 = l * d.2 := by rw [hu]; rfl
  have hu' : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
    rw [hu1, hu2]
    exact hd'.imp (mul_ne_zero hl0) (mul_ne_zero hl0)
  have hsq : ∀ s ∈ A, ∀ m k : ℤ, m ≠ 0 → ¬ (m * s.1 = k * u.1 ∧ m * s.2 = k * u.2) := by
    rintro s hs m k hm ⟨h1, h2⟩
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    refine hlq s hs ((k : ℚ) / m) (Prod.ext ?_ ?_)
    · push_cast
      field_simp
      rw [hu1] at h1; linarith
    · push_cast
      field_simp
      rw [hu2] at h2; linarith
  obtain ⟨t, ht⟩ := exists_avoid (J := ((A × A) × C) ⊕ ((A × (C × C)) ⊕ Unit))
    (mk_sum_lt (mk_prod_lt (mk_prod_lt hc hc) mk_fin_lt)
      (mk_sum_lt (mk_prod_lt hc mk_fin_lt) mk_fin_lt))
    (Sum.elim (fun j => {t : ℝ | (j.1.1 : ℝ × ℝ) ≠ j.1.2 ∧ D j.1.1 j.1.2 (P (t, t ^ 2) u j.2) = 0})
      (Sum.elim (fun j => {t : ℝ | j.2.1 ≠ j.2.2 ∧
          D (P (t, t ^ 2) u j.2.1) (P (t, t ^ 2) u j.2.2) j.1 = 0})
        (fun _ => {t : ℝ | t * u.2 - t ^ 2 * u.1 = 0}))) (by
      rintro (⟨⟨⟨s, hs⟩, ⟨s', hs'⟩⟩, ⟨c, hcC⟩⟩ | ⟨⟨s, hs⟩, ⟨⟨c, hcC⟩, ⟨c', hcC'⟩⟩⟩ | _)
      · simp only [Sum.elim_inl]
        by_cases hne : s = s'
        · simp [hne]
        have hn : (c.1 : ℝ) ≠ 0 := by exact_mod_cast C_pos c hcC
        have hne' : c.1 * (s'.1 - s.1) ≠ 0 ∨ -(c.1 * (s'.2 - s.2)) ≠ 0 := by
          by_contra h; push Not at h
          have h1 := (mul_eq_zero.1 h.1).resolve_left hn
          have h2 := (mul_eq_zero.1 (neg_eq_zero.1 h.2)).resolve_left hn
          exact hne (Prod.ext (by linarith) (by linarith))
        refine (quad_countable _ _ ((s'.1 - s.1) * (c.2 * u.2 - s.2)
          - (s'.2 - s.2) * (c.2 * u.1 - s.1)) hne').mono ?_
        rintro t ⟨-, h0⟩
        unfold D P at h0
        simp only [Set.mem_ofPred_eq] at h0 ⊢
        linear_combination h0
      · simp only [Sum.elim_inl, Sum.elim_inr]
        by_cases hne : c = c'
        · simp [hne]
        have hn : (c.1 : ℝ) ≠ 0 := by exact_mod_cast C_pos c hcC
        have hne' : -((c'.1 - c.1) * s.1 - ((c'.1 - c.1) * c.2 - (c'.2 - c.2) * c.1) * u.1) ≠ 0 ∨
            ((c'.1 - c.1) * s.2 - ((c'.1 - c.1) * c.2 - (c'.2 - c.2) * c.1) * u.2) ≠ 0 := by
          by_contra h; push Not at h
          obtain ⟨h1, h2⟩ := h
          by_cases hm : c'.1 - c.1 = 0
          · have hm' : (c'.1 : ℝ) - c.1 = 0 := by exact_mod_cast hm
            have hq : c'.2 - c.2 ≠ 0 := by
              intro hq
              exact hne (Prod.ext (by omega) (by omega))
            have hq' : (c'.2 : ℝ) - c.2 ≠ 0 := by exact_mod_cast hq
            rw [hm'] at h1 h2
            rcases hu' with h | h
            · exact mul_ne_zero (mul_ne_zero hq' hn) h (by linear_combination -h1)
            · exact mul_ne_zero (mul_ne_zero hq' hn) h (by linear_combination h2)
          · refine hsq s hs (c'.1 - c.1) ((c'.1 - c.1) * c.2 - (c'.2 - c.2) * c.1) hm ⟨?_, ?_⟩
            · push_cast; linear_combination -h1
            · push_cast; linear_combination h2
        refine (quad_countable _ _ ((c'.2 - c.2) * u.1 * (s.2 - c.2 * u.2)
          - (c'.2 - c.2) * u.2 * (s.1 - c.2 * u.1)) hne').mono ?_
        rintro t ⟨-, h0⟩
        unfold D P at h0
        simp only [Set.mem_ofPred_eq] at h0 ⊢
        linear_combination h0
      · simp only [Sum.elim_inr]
        have hne' : -u.1 ≠ 0 ∨ u.2 ≠ 0 := hu'.imp neg_ne_zero.2 id
        refine (quad_countable _ _ 0 hne').mono ?_
        intro t h0
        simp only [Set.mem_ofPred_eq] at h0 ⊢
        linear_combination h0)
  have hdet : t * u.2 - t ^ 2 * u.1 ≠ 0 := fun h => ht (Sum.inr (Sum.inr ())) h
  refine ⟨P (t, t ^ 2) u '' (C : Set (ℤ × ℤ)), C.finite_toSet.image _, good_union hA ?_ ?_ ?_ ?_,
    (t, t ^ 2), l, hl0, ?_, ?_⟩
  · rintro ⟨c, hcC, h⟩
    have h1 : (c.1 : ℝ) * t + c.2 * u.1 = 0 := congrArg Prod.fst h
    have h2 : (c.1 : ℝ) * t ^ 2 + c.2 * u.2 = 0 := congrArg Prod.snd h
    have hn : (c.1 : ℝ) ≠ 0 := by exact_mod_cast C_pos c hcC
    exact mul_ne_zero hn hdet (by linear_combination u.2 * h1 - u.1 * h2)
  · rintro s hs s' hs' hne _ ⟨c, hcC, rfl⟩ h0
    exact ht (Sum.inl ((⟨s, hs⟩, ⟨s', hs'⟩), ⟨c, hcC⟩)) ⟨hne, h0⟩
  · rintro s hs _ ⟨c, hcC, rfl⟩ _ ⟨c', hcC', rfl⟩ hne h0
    refine ht (Sum.inr (Sum.inl (⟨s, hs⟩, (⟨c, hcC⟩, ⟨c', hcC'⟩)))) ⟨?_, h0⟩
    intro h
    exact hne (by rw [Subtype.mk.inj h])
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ _ ⟨k, hk, rfl⟩ h1 h2 h3 h0
    have := C_det i hi j hj k hk (fun h => h1 (by rw [h])) (fun h => h2 (by rw [h]))
      (fun h => h3 (by rw [h]))
    have h' : (((j.1 - i.1) * (k.2 - i.2) - (j.2 - i.2) * (k.1 - i.1) : ℤ) : ℝ) ≠ 0 := by
      exact_mod_cast this
    refine mul_ne_zero h' hdet ?_
    unfold D P at h0
    simp only at h0
    push_cast
    linear_combination h0
  · intro h
    apply hdet
    simp only at h
    rw [hu1, hu2]
    linear_combination l * h
  · intro c hcC
    rw [← hu]
    exact Or.inr ⟨c, hcC, rfl⟩

lemma sat_mono (t) {A B : Set (ℝ × ℝ)} (h : A ⊆ B) (hs : Sat t A) : Sat t B := by
  intro hd
  obtain ⟨⟨x, hx, y, hy, h1⟩, a, l, h2, h3, h4⟩ := hs hd
  exact ⟨⟨x, h hx, y, h hy, h1⟩, a, l, h2, h3, fun c hc => h (h4 c hc)⟩

lemma ext_step (t) (A : Set (ℝ × ℝ)) (hA : Good A) (hc : #A < 𝔠) :
    ∃ F : Set (ℝ × ℝ), F.Finite ∧ Good (A ∪ F) ∧ Sat t (A ∪ F) := by
  by_cases hd : t.2 = 0
  · exact ⟨∅, Set.finite_empty, by simpa using hA, fun h => absurd hd h⟩
  obtain ⟨F, hF, hG, x, hx, y, hy, hxy⟩ := line_step hA hc t.1 t.2 hd
  obtain ⟨F', hF', hG', h'⟩ := config_step hG (mk_union_fin hc hF) t.2 hd
  refine ⟨F ∪ F', hF.union hF', ?_, ?_⟩
  · rw [← Set.union_assoc]; exact hG'
  · rw [← Set.union_assoc]
    exact fun _ => ⟨⟨x, Or.inl hx, y, Or.inl hy, hxy⟩, h'⟩

/-- The transfinite recursion. -/
lemma exists_set : ∃ M : Set (ℝ × ℝ), Good M ∧ ∀ t, Sat t M := by
  classical
  obtain ⟨r, wo, hr⟩ := exists_ord_eq ((ℝ × ℝ) × (ℝ × ℝ))
  have hT : #((ℝ × ℝ) × (ℝ × ℝ)) = 𝔠 := by simp [mk_prod, mk_real]
  let ch : (t : (ℝ × ℝ) × (ℝ × ℝ)) → Set (ℝ × ℝ) → Set (ℝ × ℝ) := fun t A =>
    if h : Good A ∧ #A < 𝔠 then (ext_step t A h.1 h.2).choose else ∅
  let F : (ℝ × ℝ) × (ℝ × ℝ) → Set (ℝ × ℝ) :=
    wo.wf.fix fun t ih => ch t (⋃ s : {s // r s t}, ih s.1 s.2)
  let U : (ℝ × ℝ) × (ℝ × ℝ) → Set (ℝ × ℝ) := fun t => ⋃ s : {s // r s t}, F s.1
  have hF : ∀ t, F t = ch t (U t) := fun t => wo.wf.fix_eq _ t
  have hfin : ∀ t, (F t).Finite := by
    intro t
    rw [hF]
    by_cases h : Good (U t) ∧ #(U t) < 𝔠
    · simp only [ch, dite_eq_left h]
      exact (ext_step t _ h.1 h.2).choose_spec.1
    · simp only [ch, dite_eq_right h]
      exact Set.finite_empty
  have hcard : ∀ t, #(U t) < 𝔠 := by
    intro t
    have h1 : #{s // r s t} < 𝔠 := by
      have := card_typein_lt t hr
      rw [hT] at this
      exact this
    refine lt_of_le_of_lt ?_ (mul_lt_of_lt aleph0_le_continuum h1 aleph0_lt_continuum)
    refine (mk_iUnion_le fun s : {s // r s t} => F s.1).trans ?_
    gcongr
    exact ciSup_le' fun s => (hfin s.1).lt_aleph0.le
  have hstep : ∀ t, Good (U t) → Good (U t ∪ F t) ∧ Sat t (U t ∪ F t) := by
    intro t h
    rw [hF]
    simp only [ch, dite_eq_left (And.intro h (hcard t))]
    exact (ext_step t _ h (hcard t)).choose_spec.2
  have hsub : ∀ s t, r s t → U s ∪ F s ⊆ U t := by
    intro s t hst x hx
    rcases hx with hx | hx
    · obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hx
      exact Set.mem_iUnion.2 ⟨⟨w.1, _root_.trans w.2 hst⟩, hw⟩
    · exact Set.mem_iUnion.2 ⟨⟨s, hst⟩, hx⟩
  have hle : ∀ s t, r s t ∨ s = t → U s ∪ F s ⊆ U t ∪ F t := by
    rintro s t (h | rfl)
    · exact (hsub s t h).trans Set.subset_union_left
    · exact subset_rfl
  -- two stages are contained in the later one
  have hmax : ∀ s t, ∃ m, (m = s ∨ m = t) ∧ (r s m ∨ s = m) ∧ (r t m ∨ t = m) := by
    intro s t
    rcases trichotomous_of r s t with h | h | h
    · exact ⟨t, Or.inr rfl, Or.inl h, Or.inr rfl⟩
    · exact ⟨t, Or.inr rfl, Or.inr h, Or.inr rfl⟩
    · exact ⟨s, Or.inl rfl, Or.inr rfl, Or.inl h⟩
  have hunion : ∀ Q : Set ((ℝ × ℝ) × (ℝ × ℝ)), (∀ s ∈ Q, Good (U s ∪ F s)) →
      Good (⋃ s : Q, F s.1) := by
    intro Q hQ
    constructor
    · intro h
      obtain ⟨s, hs⟩ := Set.mem_iUnion.1 h
      exact (hQ s.1 s.2).1 (Or.inr hs)
    · intro p hp q hq w hw
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hp
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hq
      obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hw
      obtain ⟨m, hm, him, hjm⟩ := hmax i.1 j.1
      obtain ⟨n, hn, hmn, hkn⟩ := hmax m k.1
      have hmQ : m ∈ Q := by rcases hm with rfl | rfl; exacts [i.2, j.2]
      have hnQ : n ∈ Q := by rcases hn with rfl | rfl; exacts [hmQ, k.2]
      exact (hQ n hnQ).2 p (hle _ _ hmn (hle _ _ him (Or.inr hi)))
        q (hle _ _ hmn (hle _ _ hjm (Or.inr hj))) w (hle _ _ hkn (Or.inr hk))
  have hgood : ∀ t, Good (U t) := by
    intro t
    induction t using wo.wf.induction with
    | _ t ih => exact hunion {s | r s t} fun s hs => (hstep s (ih s hs)).1
  refine ⟨⋃ s : (Set.univ : Set ((ℝ × ℝ) × (ℝ × ℝ))), F s.1,
    hunion Set.univ fun s _ => (hstep s (hgood s)).1, fun t => ?_⟩
  refine sat_mono t ?_ (hstep t (hgood t)).2
  rintro x (hx | hx)
  · obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_iUnion.2 ⟨⟨w.1, trivial⟩, hw⟩
  · exact Set.mem_iUnion.2 ⟨⟨t, trivial⟩, hx⟩

/-- Three points on a common line have zero area. -/
lemma D_of_on {p d x y z : ℝ × ℝ} (hd : d ≠ 0) (hx : On p d x) (hy : On p d y) (hz : On p d z) :
    D x y z = 0 := by
  unfold On at hx hy hz
  unfold D
  have hd' : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
    by_contra h; push Not at h; exact hd (Prod.ext h.1 h.2)
  rcases hd' with h | h
  · apply mul_left_cancel₀ h
    linear_combination (y.1 - x.1) * (hx - hz) - (z.1 - x.1) * (hx - hy)
  · apply mul_left_cancel₀ h
    linear_combination (y.2 - x.2) * (hx - hz) - (z.2 - x.2) * (hx - hy)

/-- A good set has at most two points on a line. -/
lemma third {M : Set (ℝ × ℝ)} (hM : Good M) {p d x y z : ℝ × ℝ} (hd : d ≠ 0) (hxM : x ∈ M)
    (hyM : y ∈ M) (hzM : z ∈ M) (hxy : x ≠ y) (hx : On p d x) (hy : On p d y) (hz : On p d z) :
    z = x ∨ z = y := by
  by_contra h
  push Not at h
  exact hM.2 x hxM y hyM z hzM hxy h.1.symm h.2.symm (D_of_on hd hx hy hz)

lemma maz {M : Set (ℝ × ℝ)} (hM : Good M) (hS : ∀ t, Sat t M) : IsMazurkiewicz M := by
  rintro L ⟨p, hp⟩ hL
  obtain ⟨⟨d, hdL⟩, hd0, hd⟩ := finrank_eq_one_iff'.1 hL
  have hd0' : d ≠ 0 := fun h => hd0 (Subtype.ext h)
  have hd' : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
    by_contra h; push Not at h; exact hd0' (Prod.ext h.1 h.2)
  have hmem : ∀ x, x ∈ L ↔ On p d x := by
    intro x
    constructor
    · intro hx
      obtain ⟨c, hc⟩ := hd ⟨x -ᵥ p, AffineSubspace.vsub_mem_direction hx hp⟩
      have hc' : c • d = x - p := congrArg Subtype.val hc
      have h1 : c * d.1 = x.1 - p.1 := congrArg Prod.fst hc'
      have h2 : c * d.2 = x.2 - p.2 := congrArg Prod.snd hc'
      unfold On
      rw [← h1, ← h2]; ring
    · intro hx
      unfold On at hx
      have : ∃ c : ℝ, x = c • d + p := by
        rcases hd' with h | h
        · refine ⟨(x.1 - p.1) / d.1, Prod.ext ?_ ?_⟩
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            field_simp; ring
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            field_simp; linear_combination -hx
        · refine ⟨(x.2 - p.2) / d.2, Prod.ext ?_ ?_⟩
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            field_simp; linear_combination hx
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            field_simp; ring
      obtain ⟨c, rfl⟩ := this
      exact AffineSubspace.vadd_mem_of_mem_direction (L.direction.smul_mem c hdL) hp
  obtain ⟨⟨x, hx, y, hy, hxy, h1, h2⟩, -⟩ := hS (p, d) hd0'
  rw [Set.ncard_eq_two]
  refine ⟨x, y, hxy, ?_⟩
  ext z
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hzM, hzL⟩
    exact third hM hd0' hx hy hzM hxy h1 h2 ((hmem z).1 hzL)
  · rintro (rfl | rfl)
    exacts [⟨hx, (hmem _).2 h1⟩, ⟨hy, (hmem _).2 h2⟩]

/-- On each of the three lines, a graph contained in the rotated set passes through one of the
two configuration points. -/
lemma pick {M : Set (ℝ × ℝ)} (hM : Good M) {θ : ℝ} {h : ℝ → ℝ} (hh : graph h ⊆ rot θ '' M)
    {a u : ℝ × ℝ} (hu : u ≠ 0) (hur : Real.cos θ * u.1 - Real.sin θ * u.2 = 0) (n q q' : ℤ)
    (hq : q ≠ q') (h1 : P a u (n, q) ∈ M) (h2 : P a u (n, q') ∈ M) :
    rot θ (P a u (n, q)) ∈ graph h ∨ rot θ (P a u (n, q')) ∈ graph h := by
  have hu' : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
    by_contra h; push Not at h; exact hu (Prod.ext h.1 h.2)
  have hqr : (q : ℝ) - q' ≠ 0 := by
    have : q - q' ≠ 0 := sub_ne_zero.2 hq
    exact_mod_cast this
  have hne : P a u (n, q) ≠ P a u (n, q') := by
    intro e
    have e1 : (n : ℝ) * a.1 + q * u.1 = n * a.1 + q' * u.1 := congrArg Prod.fst e
    have e2 : (n : ℝ) * a.2 + q * u.2 = n * a.2 + q' * u.2 := congrArg Prod.snd e
    rcases hu' with h | h
    · exact mul_ne_zero hqr h (by linear_combination e1)
    · exact mul_ne_zero hqr h (by linear_combination e2)
  obtain ⟨m, hm, hmx⟩ := hh (show ((rot θ (P a u (n, q))).1, h (rot θ (P a u (n, q))).1) ∈ graph h
    from rfl)
  have hon : On (P a u (n, q)) u m := by
    have e : Real.cos θ * m.1 - Real.sin θ * m.2
        = Real.cos θ * (n * a.1 + q * u.1) - Real.sin θ * (n * a.2 + q * u.2) :=
      congrArg Prod.fst hmx
    have hcs := Real.sin_sq_add_cos_sq θ
    unfold On P
    simp only
    linear_combination (-(m.1 - (n * a.1 + q * u.1)) * u.2 + (m.2 - (n * a.2 + q * u.2)) * u.1) * hcs
      + (Real.cos θ * u.2 + Real.sin θ * u.1) * e
      - ((m.1 - (n * a.1 + q * u.1)) * Real.sin θ + (m.2 - (n * a.2 + q * u.2)) * Real.cos θ) * hur
  have hg : rot θ m ∈ graph h := by rw [hmx]; rfl
  rcases third hM hu h1 h2 hm hne (by unfold On; ring) (by unfold On P; simp only; ring) hon
    with e | e
  · left; rw [← e]; exact hg
  · right; rw [← e]; exact hg

lemma no_hamel {M : Set (ℝ × ℝ)} (hM : Good M) (hS : ∀ t, Sat t M) (θ : ℝ) (h : ℝ → ℝ)
    (hH : IsHamelFunction h) : ¬ graph h ⊆ rot θ '' M := by
  intro hh
  have hcs := Real.sin_sq_add_cos_sq θ
  have hd : ((Real.sin θ, Real.cos θ) : ℝ × ℝ) ≠ 0 := by
    intro e
    have e1 : Real.sin θ = 0 := congrArg Prod.fst e
    have e2 : Real.cos θ = 0 := congrArg Prod.snd e
    rw [e1, e2] at hcs
    norm_num at hcs
  obtain ⟨-, a, l, hl, hdet, hC⟩ := hS (0, (Real.sin θ, Real.cos θ)) hd
  simp only at hdet hC
  obtain ⟨u, hu⟩ : ∃ u : ℝ × ℝ, u = l • ((Real.sin θ, Real.cos θ) : ℝ × ℝ) := ⟨_, rfl⟩
  rw [← hu] at hC
  have hu1 : u.1 = l * Real.sin θ := by rw [hu]; rfl
  have hu2 : u.2 = l * Real.cos θ := by rw [hu]; rfl
  have hu0 : u ≠ 0 := by rw [hu]; exact smul_ne_zero hl hd
  have hur : Real.cos θ * u.1 - Real.sin θ * u.2 = 0 := by rw [hu1, hu2]; ring
  have t1 := pick hM hh hu0 hur 1 0 1 (by decide) (hC _ (by decide)) (hC _ (by decide))
  have t2 := pick hM hh hu0 hur 2 0 1 (by decide) (hC _ (by decide)) (hC _ (by decide))
  have t3 := pick hM hh hu0 hur 3 3 4 (by decide) (hC _ (by decide)) (hC _ (by decide))
  have hX : ∀ n q : ℤ, (rot θ (P a u (n, q))).1 = n * (a.1 * Real.cos θ - a.2 * Real.sin θ) := by
    intro n q
    unfold rot P
    simp only
    linear_combination q * hur
  -- the three points are linearly independent, being distinct members of the graph
  have indep : ∀ q₁ q₂ q₃ : ℤ, rot θ (P a u (1, q₁)) ∈ graph h → rot θ (P a u (2, q₂)) ∈ graph h →
      rot θ (P a u (3, q₃)) ∈ graph h → 3 * q₁ - q₃ = 0 ∧ q₂ - 2 * q₁ = 0 := by
    intro q₁ q₂ q₃ g1 g2 g3
    have hinj : Function.Injective
        (![⟨_, g1⟩, ⟨_, g2⟩, ⟨_, g3⟩] : Fin 3 → graph h) := by
      have key : ∀ n m q q' : ℤ, n ≠ m → rot θ (P a u (n, q)) ≠ rot θ (P a u (m, q')) := by
        intro n m q q' hnm e
        have e' := congrArg Prod.fst e
        rw [hX, hX] at e'
        exact hnm (by exact_mod_cast mul_right_cancel₀ hdet e')
      intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd (congrArg Subtype.val hij) (key _ _ _ _ (by decide))
    have li := hH.1.comp _ hinj
    rw [Fintype.linearIndependent_iff] at li
    have := li ![(2 * q₃ - 3 * q₂ : ℤ), (3 * q₁ - q₃ : ℤ), (q₂ - 2 * q₁ : ℤ)] (by
      simp only [Fin.sum_univ_three, Function.comp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      unfold rot P
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, Rat.smul_def, Prod.fst_zero]
        push_cast; ring
      · simp only [Prod.snd_add, Prod.smul_snd, Rat.smul_def, Prod.snd_zero]
        push_cast; ring)
    have a1 := this 1
    have a2 := this 2
    simp only [Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_zero] at a1 a2
    exact ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩
  rcases t1 with t1 | t1 <;> rcases t2 with t2 | t2 <;> rcases t3 with t3 | t3 <;>
    · have := indep _ _ _ t1 t2 t3
      omega

theorem solution : Statement := by
  obtain ⟨M, hM, hS⟩ := exists_set
  exact ⟨M, maz hM hS, fun θ h hH => no_hamel hM hS θ h hH⟩

end Swarm
