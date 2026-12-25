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

/-- Problem 2 of C.-H. Pan, "Mazurkiewicz sets and containment of Sierpiński-Zygmund functions
under rotations", arXiv:2504.12603, Section 5, answered affirmatively: there is a Mazurkiewicz set
containing the graph of a Hamel function in every direction, i.e. every rotation of it about the
origin contains the graph of a Hamel function. -/
def Problem2 : Prop :=
  ∃ M : Set (ℝ × ℝ), IsMazurkiewicz M ∧
    ∀ θ : ℝ, ∃ h : ℝ → ℝ, IsHamelFunction h ∧ graph h ⊆ rot θ '' M

/-- Problem 3 of the same section, answered affirmatively: there is a Mazurkiewicz set that is a
union of two Hamel functions in every direction, i.e. every rotation of it about the origin is the
union of the graphs of two Hamel functions. -/
def Problem3 : Prop :=
  ∃ M : Set (ℝ × ℝ), IsMazurkiewicz M ∧
    ∀ θ : ℝ, ∃ f g : ℝ → ℝ, IsHamelFunction f ∧ IsHamelFunction g ∧
      rot θ '' M = graph f ∪ graph g

/-- Problems 2 and 3 (Section 5) of C.-H. Pan, "Mazurkiewicz sets and containment of
Sierpiński-Zygmund functions under rotations", arXiv:2504.12603: both have a positive answer. -/
def Statement : Prop := Problem2 ∧ Problem3

/-- Twice the signed area of the triangle `p q r`. -/
def D (p q r : ℝ × ℝ) : ℝ := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- `x` lies on the line through `p` in direction `d`. -/
def On (p d x : ℝ × ℝ) : Prop := (x.1 - p.1) * d.2 - (x.2 - p.2) * d.1 = 0

/-- The centrally symmetric set `B ∪ -B`. -/
def N (B : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := {x | x ∈ B ∨ -x ∈ B}

/-- The invariant of the recursion: `B` is `ℚ`-independent and no three points of `B ∪ -B` are
collinear. -/
def Good (B : Set (ℝ × ℝ)) : Prop :=
  LinearIndepOn ℚ id B ∧
    ∀ p ∈ N B, ∀ q ∈ N B, ∀ r ∈ N B, p ≠ q → p ≠ r → q ≠ r → D p q r ≠ 0

/-- The requirement attached to a point `p` and a direction `d`. -/
def Sat (t : (ℝ × ℝ) × (ℝ × ℝ)) (B : Set (ℝ × ℝ)) : Prop :=
  t.1 ∈ Submodule.span ℚ B ∧
  (t.2 ≠ 0 → ∃ x ∈ N B, ∃ y ∈ N B, x ≠ y ∧ On t.1 t.2 x ∧ On t.1 t.2 y)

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

lemma N_neg {B : Set (ℝ × ℝ)} {x : ℝ × ℝ} (h : x ∈ N B) : -x ∈ N B := by
  rcases h with h | h
  · exact Or.inr (by rwa [neg_neg])
  · exact Or.inl h

lemma N_mono {A B : Set (ℝ × ℝ)} (h : A ⊆ B) : N A ⊆ N B := fun _ hx => hx.imp (@h _) (@h _)

lemma N_span {B : Set (ℝ × ℝ)} {x : ℝ × ℝ} (h : x ∈ N B) : x ∈ Submodule.span ℚ B := by
  rcases h with h | h
  · exact Submodule.subset_span h
  · have := Submodule.neg_mem _ (Submodule.subset_span (R := ℚ) h)
    rwa [neg_neg] at this

lemma N_insert {B : Set (ℝ × ℝ)} {x y : ℝ × ℝ} (h : y ∈ N (insert x B)) :
    y ∈ N B ∨ y = x ∨ y = -x := by
  rcases h with (h | h) | (h | h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inr (by rw [← h, neg_neg]))
  · exact Or.inl (Or.inr h)

lemma Good.zero {B : Set (ℝ × ℝ)} (hB : Good B) : (0 : ℝ × ℝ) ∉ N B := by
  intro h
  have : (0 : ℝ × ℝ) ∈ B := by rcases h with h | h <;> simpa using h
  exact hB.1.ne_zero this rfl

lemma ne_neg {x : ℝ × ℝ} (h : x ≠ 0) : x ≠ -x := by
  intro e
  apply h
  have e1 : x.1 = -x.1 := congrArg Prod.fst e
  have e2 : x.2 = -x.2 := congrArg Prod.snd e
  exact Prod.ext (by simp only [Prod.fst_zero]; linarith) (by simp only [Prod.snd_zero]; linarith)

lemma D_neg (p q r : ℝ × ℝ) : D (-p) (-q) (-r) = D p q r := by
  unfold D; simp only [Prod.fst_neg, Prod.snd_neg]; ring

/-- Adding one point (and its negative) to a good set. -/
lemma good_insert {B : Set (ℝ × ℝ)} (hB : Good B) {x : ℝ × ℝ} (hx : x ∉ Submodule.span ℚ B)
    (h : ∀ s ∈ N B, ∀ s' ∈ N B, s ≠ s' → D s s' x ≠ 0) : Good (insert x B) := by
  have h1 : ∀ s ∈ N B, ∀ s' ∈ N B, ∀ y, y = x ∨ y = -x → s ≠ s' → D s s' y ≠ 0 := by
    rintro s hs s' hs' y (rfl | rfl) hne
    · exact h s hs s' hs' hne
    · rw [← D_neg, neg_neg]
      exact h _ (N_neg hs) _ (N_neg hs') (fun e => hne (neg_injective e))
  have h2 : ∀ s ∈ N B, ∀ y, y = x ∨ y = -x → ∀ z, z = x ∨ z = -x → y ≠ z → D y z s ≠ 0 := by
    intro s hs y hy z hz hne e
    have hs0 : s ≠ 0 := fun e => hB.zero (e ▸ hs)
    apply h s hs (-s) (N_neg hs) (ne_neg hs0)
    unfold D at e ⊢
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    · exact absurd rfl hne
    · simp only [Prod.fst_neg, Prod.snd_neg] at e ⊢; linear_combination -e
    · simp only [Prod.fst_neg, Prod.snd_neg] at e ⊢; linear_combination e
    · exact absurd rfl hne
  refine ⟨hB.1.id_insert hx, ?_⟩
  intro p hp q hq r hr hpq hpr hqr
  rcases N_insert hp with hp | hp <;> rcases N_insert hq with hq | hq <;>
    rcases N_insert hr with hr | hr
  · exact hB.2 p hp q hq r hr hpq hpr hqr
  · exact h1 p hp q hq r hr hpq
  · rw [← D_rot]; exact h1 r hr p hp q hq hpr.symm
  · rw [D_rot]; exact h2 p hp q hq r hr hqr
  · rw [D_rot]; exact h1 q hq r hr p hp hqr
  · rw [← D_rot]; exact h2 q hq r hr p hp hpr.symm
  · exact h2 r hr p hp q hq hpq
  · exfalso
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;>
      first | exact hpq rfl | exact hpr rfl | exact hqr rfl

lemma mk_span_lt {B : Set (ℝ × ℝ)} (hc : #B < 𝔠) : #(Submodule.span ℚ B) < 𝔠 := by
  have h1 : #(Submodule.span ℚ B) ≤ #(B →₀ ℚ) := by
    have : Function.Surjective (fun f : B →₀ ℚ =>
        (⟨Finsupp.linearCombination ℚ ((↑) : B → ℝ × ℝ) f, by
          rw [Finsupp.span_eq_range_linearCombination]; exact ⟨f, rfl⟩⟩ :
          Submodule.span ℚ B)) := by
      rintro ⟨y, hy⟩
      rw [Finsupp.span_eq_range_linearCombination] at hy
      obtain ⟨f, hf⟩ := hy
      exact ⟨f, Subtype.ext hf⟩
    exact mk_le_of_surjective this
  refine h1.trans_lt ?_
  rcases isEmpty_or_nonempty B with h | h
  · exact mk_fin_lt
  · rw [mk_finsupp_of_infinite']
    exact max_lt hc (by simpa using aleph0_lt_continuum)

lemma mk_N_lt {B : Set (ℝ × ℝ)} (hc : #B < 𝔠) : #(N B) < 𝔠 :=
  (mk_le_mk_of_subset (fun _ hx => N_span hx : N B ⊆ (Submodule.span ℚ B : Set (ℝ × ℝ)))).trans_lt
    (mk_span_lt hc)

lemma mk_insert_lt {B : Set (ℝ × ℝ)} (hc : #B < 𝔠) (x : ℝ × ℝ) :
    #(insert x B : Set (ℝ × ℝ)) < 𝔠 :=
  mk_insert_le.trans_lt (add_lt_of_lt aleph0_le_continuum hc (one_lt_aleph0.trans
    aleph0_lt_continuum))

lemma add_point {A : Set (ℝ × ℝ)} (hA : Good A) (hc : #A < 𝔠) (p d : ℝ × ℝ) (hd : d ≠ 0)
    (hs : ∀ x ∈ N A, ∀ y ∈ N A, On p d x → On p d y → x = y) :
    ∃ z, z ∉ N A ∧ On p d z ∧ Good (insert z A) := by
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
  obtain ⟨t, ht⟩ := exists_avoid (J := (N A × N A) ⊕ Submodule.span ℚ A)
    (mk_sum_lt (mk_prod_lt (mk_N_lt hc) (mk_N_lt hc)) (mk_span_lt hc))
    (Sum.elim (fun s => {t : ℝ | (s.1 : ℝ × ℝ) ≠ s.2 ∧
        D s.1 s.2 (p.1 + t * d.1, p.2 + t * d.2) = 0})
      (fun s => {t : ℝ | (p.1 + t * d.1, p.2 + t * d.2) = (s : ℝ × ℝ)})) (by
      rintro (⟨⟨s, hs1⟩, ⟨s', hs2⟩⟩ | s)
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
      · exact key s)
  have hz : (p.1 + t * d.1, p.2 + t * d.2) ∉ Submodule.span ℚ A :=
    fun h => ht (Sum.inr ⟨_, h⟩) rfl
  refine ⟨(p.1 + t * d.1, p.2 + t * d.2), fun h => hz (N_span h), by unfold On; ring,
    good_insert hA hz ?_⟩
  intro s h s' h' hne h0
  exact ht (Sum.inl (⟨s, h⟩, ⟨s', h'⟩)) ⟨hne, h0⟩

lemma line_step {A : Set (ℝ × ℝ)} (hA : Good A) (hc : #A < 𝔠) (p d : ℝ × ℝ) (hd : d ≠ 0) :
    ∃ F : Set (ℝ × ℝ), F.Finite ∧ Good (F ∪ A) ∧
      ∃ x ∈ N (F ∪ A), ∃ y ∈ N (F ∪ A), x ≠ y ∧ On p d x ∧ On p d y := by
  by_cases h : ∃ x ∈ N A, ∃ y ∈ N A, x ≠ y ∧ On p d x ∧ On p d y
  · exact ⟨∅, Set.finite_empty, by simpa using hA, by simpa using h⟩
  have hs : ∀ x ∈ N A, ∀ y ∈ N A, On p d x → On p d y → x = y := by
    intro x hx y hy h1 h2
    by_contra hne
    exact h ⟨x, hx, y, hy, hne, h1, h2⟩
  obtain ⟨z, hz, hz1, hz2⟩ := add_point hA hc p d hd hs
  by_cases h' : ∃ x ∈ N (insert z A), ∃ y ∈ N (insert z A), x ≠ y ∧ On p d x ∧ On p d y
  · exact ⟨{z}, Set.finite_singleton z, hz2, h'⟩
  have hs' : ∀ x ∈ N (insert z A), ∀ y ∈ N (insert z A), On p d x → On p d y → x = y := by
    intro x hx y hy h1 h2
    by_contra hne
    exact h' ⟨x, hx, y, hy, hne, h1, h2⟩
  obtain ⟨w, hw, hw1, hw2⟩ := add_point hz2 (mk_insert_lt hc z) p d hd hs'
  have e : ({w, z} : Set (ℝ × ℝ)) ∪ A = insert w (insert z A) := by
    rw [Set.insert_union, Set.singleton_union]
  refine ⟨{w, z}, Set.toFinite _, ?_, ?_⟩
  · rw [e]; exact hw2
  · rw [e]
    refine ⟨z, Or.inl (by simp), w, Or.inl (by simp), ?_, hz1, hw1⟩
    rintro rfl
    exact hw (Or.inl (by simp))

lemma span_step {A : Set (ℝ × ℝ)} (hA : Good A) (hc : #A < 𝔠) (p : ℝ × ℝ) :
    ∃ F : Set (ℝ × ℝ), F.Finite ∧ Good (F ∪ A) ∧ p ∈ Submodule.span ℚ (F ∪ A) := by
  by_cases hp : p ∈ Submodule.span ℚ A
  · exact ⟨∅, Set.finite_empty, by simpa using hA, by simpa using hp⟩
  have hp0 : p ≠ 0 := fun h => hp (h ▸ Submodule.zero_mem _)
  have hp' : -p.1 ≠ 0 ∨ p.2 ≠ 0 := by
    by_contra h; push Not at h; exact hp0 (Prod.ext (neg_eq_zero.1 h.1) h.2)
  have hp2 : ∀ s ∈ N A, -(p.1 - 2 * s.1) ≠ 0 ∨ p.2 - 2 * s.2 ≠ 0 := by
    intro s hs
    by_contra h; push Not at h
    apply hp
    have : p = (2 : ℚ) • s := Prod.ext
      (by simp only [Prod.smul_fst, Rat.smul_def]; push_cast; linarith [h.1])
      (by simp only [Prod.smul_snd, Rat.smul_def]; push_cast; linarith [h.2])
    rw [this]
    exact Submodule.smul_mem _ _ (N_span hs)
  have hdiff : ∀ s s' : ℝ × ℝ, s ≠ s' → -(s'.2 - s.2) ≠ 0 ∨ s'.1 - s.1 ≠ 0 := by
    intro s s' hne
    by_contra h; push Not at h
    exact hne (Prod.ext (by linarith [h.2]) (by linarith [h.1]))
  obtain ⟨t, ht⟩ := exists_avoid
    (J := (N A × N A) ⊕ ((N A × N A) ⊕ (N A ⊕ (Unit ⊕ Submodule.span ℚ (insert p A)))))
    (mk_sum_lt (mk_prod_lt (mk_N_lt hc) (mk_N_lt hc))
      (mk_sum_lt (mk_prod_lt (mk_N_lt hc) (mk_N_lt hc))
        (mk_sum_lt (mk_N_lt hc) (mk_sum_lt mk_fin_lt (mk_span_lt (mk_insert_lt hc p))))))
    (Sum.elim (fun j => {t : ℝ | (j.1 : ℝ × ℝ) ≠ j.2 ∧ D j.1 j.2 (t, t ^ 2) = 0})
      (Sum.elim (fun j => {t : ℝ | (j.1 : ℝ × ℝ) ≠ j.2 ∧ D j.1 j.2 (p - (t, t ^ 2)) = 0})
        (Sum.elim (fun s => {t : ℝ | D s (t, t ^ 2) (p - (t, t ^ 2)) = 0} ∪
            {t : ℝ | D s (-(t, t ^ 2)) (p - (t, t ^ 2)) = 0})
          (Sum.elim (fun _ => {t : ℝ | -p.1 * t ^ 2 + p.2 * t + 0 = 0})
            (fun s => {t : ℝ | (t, t ^ 2) = (s : ℝ × ℝ)}))))) (by
      rintro (⟨s, s'⟩ | ⟨s, s'⟩ | s | _ | s)
      · simp only [Sum.elim_inl]
        by_cases hne : (s : ℝ × ℝ) = s'
        · simp [hne]
        refine (quad_countable (s'.1.1 - s.1.1) (-(s'.1.2 - s.1.2))
          (-(s'.1.1 - s.1.1) * s.1.2 + (s'.1.2 - s.1.2) * s.1.1) (hdiff _ _ hne).symm).mono ?_
        rintro t ⟨-, h0⟩
        unfold D at h0
        simp only [Set.mem_ofPred_eq] at h0 ⊢
        linear_combination h0
      · simp only [Sum.elim_inl, Sum.elim_inr]
        by_cases hne : (s : ℝ × ℝ) = s'
        · simp [hne]
        refine (quad_countable (s'.1.1 - s.1.1) (-(s'.1.2 - s.1.2))
          (-(s'.1.1 - s.1.1) * (p.2 - s.1.2) + (s'.1.2 - s.1.2) * (p.1 - s.1.1))
          (hdiff _ _ hne).symm).mono ?_
        rintro t ⟨-, h0⟩
        unfold D at h0
        simp only [Set.mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub] at h0 ⊢
        linear_combination -h0
      · simp only [Sum.elim_inl, Sum.elim_inr]
        refine Set.Countable.union
          ((quad_countable _ _ (-(s.1.1 * p.2 - s.1.2 * p.1)) (hp2 s s.2)).mono ?_)
          ((quad_countable _ _ (s.1.1 * p.2 - s.1.2 * p.1) hp').mono ?_)
        · intro t h0
          unfold D at h0
          simp only [Set.mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub] at h0 ⊢
          linear_combination h0
        · intro t h0
          unfold D at h0
          simp only [Set.mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg,
            Prod.snd_neg] at h0 ⊢
          linear_combination -h0
      · simp only [Sum.elim_inl, Sum.elim_inr]
        exact quad_countable _ _ _ hp'
      · simp only [Sum.elim_inr]
        refine (Set.countable_singleton s.1.1).mono ?_
        intro t h0
        exact congrArg Prod.fst h0)
  have a1 : ∀ s ∈ N A, ∀ s' ∈ N A, s ≠ s' → D s s' (t, t ^ 2) ≠ 0 :=
    fun s hs s' hs' hne h0 => ht (Sum.inl (⟨s, hs⟩, ⟨s', hs'⟩)) ⟨hne, h0⟩
  have a2 : ∀ s ∈ N A, ∀ s' ∈ N A, s ≠ s' → D s s' (p - (t, t ^ 2)) ≠ 0 :=
    fun s hs s' hs' hne h0 => ht (Sum.inr (Sum.inl (⟨s, hs⟩, ⟨s', hs'⟩))) ⟨hne, h0⟩
  have a3 : ∀ s ∈ N A, D s (t, t ^ 2) (p - (t, t ^ 2)) ≠ 0 :=
    fun s hs h0 => ht (Sum.inr (Sum.inr (Sum.inl ⟨s, hs⟩))) (Or.inl h0)
  have a6 : ∀ s ∈ N A, D s (-(t, t ^ 2)) (p - (t, t ^ 2)) ≠ 0 :=
    fun s hs h0 => ht (Sum.inr (Sum.inr (Sum.inl ⟨s, hs⟩))) (Or.inr h0)
  have a4 : -p.1 * t ^ 2 + p.2 * t ≠ 0 :=
    fun h0 => ht (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) (by
      simp only [Sum.elim_inl, Sum.elim_inr, Set.mem_ofPred_eq]; linarith)
  have a5 : ((t, t ^ 2) : ℝ × ℝ) ∉ Submodule.span ℚ (insert p A) :=
    fun h => ht (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨_, h⟩)))) rfl
  obtain ⟨x, hx⟩ : ∃ x : ℝ × ℝ, x = (t, t ^ 2) := ⟨_, rfl⟩
  have hx4 : x.1 * p.2 - x.2 * p.1 ≠ 0 := by
    rw [hx]; intro h; apply a4; simp only at h; linarith
  rw [← hx] at a1 a2 a3 a5 a6
  have hxA : x ∉ Submodule.span ℚ A :=
    fun h => a5 (Submodule.span_mono (Set.subset_insert _ _) h)
  have G1 := good_insert hA hxA a1
  have hy : p - x ∉ Submodule.span ℚ (insert x A) := by
    intro h
    obtain ⟨a, z, hz, e⟩ := Submodule.mem_span_insert.1 h
    have e1 : (1 + a) • x = p - z := by
      rw [add_smul, one_smul, eq_sub_iff_add_eq, add_assoc, ← e]; abel
    by_cases ha : 1 + a = 0
    · rw [ha, zero_smul] at e1
      exact hp (by rw [sub_eq_zero.1 e1.symm]; exact hz)
    · apply a5
      have e2 : x = (1 + a)⁻¹ • (p - z) := by rw [← e1, smul_smul, inv_mul_cancel₀ ha, one_smul]
      rw [e2]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.span_mono (Set.subset_insert _ _) hz))
  have a7 : D x (-x) (p - x) ≠ 0 := by
    intro h
    apply hx4
    unfold D at h
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] at h
    linear_combination (-1 / 2) * h
  have G2 : Good (insert (p - x) (insert x A)) := by
    refine good_insert G1 hy ?_
    intro s hs s' hs' hne
    rcases N_insert hs with hs | rfl | rfl <;> rcases N_insert hs' with hs' | hs' | hs'
    · exact a2 s hs s' hs' hne
    · rw [hs']; exact a3 s hs
    · rw [hs']; exact a6 s hs
    · rw [D_swap]; exact neg_ne_zero.2 (a3 s' hs')
    · exact absurd hs'.symm hne
    · rw [hs']; exact a7
    · rw [D_swap]; exact neg_ne_zero.2 (a6 s' hs')
    · rw [hs', D_swap]; exact neg_ne_zero.2 a7
    · exact absurd hs'.symm hne
  have e : ({p - x, x} : Set (ℝ × ℝ)) ∪ A = insert (p - x) (insert x A) := by
    rw [Set.insert_union, Set.singleton_union]
  refine ⟨{p - x, x}, Set.toFinite _, by rw [e]; exact G2, ?_⟩
  have h1 : p - x ∈ Submodule.span ℚ ({p - x, x} ∪ A) := Submodule.subset_span (by simp)
  have h2 : x ∈ Submodule.span ℚ ({p - x, x} ∪ A) := Submodule.subset_span (by simp)
  simpa using Submodule.add_mem _ h1 h2

lemma mk_union_fin {A F : Set (ℝ × ℝ)} (hc : #A < 𝔠) (hF : F.Finite) : #(F ∪ A : Set _) < 𝔠 :=
  (mk_union_le F A).trans_lt
    (add_lt_of_lt aleph0_le_continuum (hF.lt_aleph0.trans aleph0_lt_continuum) hc)

lemma sat_mono (t) {A B : Set (ℝ × ℝ)} (h : A ⊆ B) (hs : Sat t A) : Sat t B := by
  refine ⟨Submodule.span_mono h hs.1, fun hd => ?_⟩
  obtain ⟨x, hx, y, hy, h1⟩ := hs.2 hd
  exact ⟨x, N_mono h hx, y, N_mono h hy, h1⟩

lemma ext_step (t) (A : Set (ℝ × ℝ)) (hA : Good A) (hc : #A < 𝔠) :
    ∃ F : Set (ℝ × ℝ), F.Finite ∧ Good (A ∪ F) ∧ Sat t (A ∪ F) := by
  obtain ⟨F, hF, hG, hp⟩ := span_step hA hc t.1
  by_cases hd : t.2 = 0
  · refine ⟨F, hF, by rwa [Set.union_comm], ?_⟩
    rw [Set.union_comm]
    exact ⟨hp, fun h => absurd hd h⟩
  obtain ⟨F', hF', hG', h'⟩ := line_step hG (mk_union_fin hc hF) t.1 t.2 hd
  have e : A ∪ (F' ∪ F) = F' ∪ (F ∪ A) := by rw [Set.union_comm, Set.union_assoc]
  refine ⟨F' ∪ F, hF'.union hF, by rwa [e], ?_⟩
  rw [e]
  exact ⟨Submodule.span_mono Set.subset_union_right hp, fun _ => h'⟩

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
    · have hdir : DirectedOn (· ⊆ ·) ((fun s => U s ∪ F s) '' Q) := by
        rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
        obtain ⟨m, hm, h1, h2⟩ := hmax s t
        have hmQ : m ∈ Q := by rcases hm with rfl | rfl <;> assumption
        exact ⟨_, ⟨m, hmQ, rfl⟩, hle _ _ h1, hle _ _ h2⟩
      refine (linearIndepOn_sUnion_of_directed hdir ?_).mono ?_
      · rintro _ ⟨s, hs, rfl⟩
        exact (hQ s hs).1
      · intro x hx
        obtain ⟨s, hs⟩ := Set.mem_iUnion.1 hx
        exact Set.mem_sUnion.2 ⟨_, ⟨s.1, s.2, rfl⟩, Or.inr hs⟩
    · intro p hp q hq w hw
      have hN : ∀ x ∈ N (⋃ s : Q, F s.1), ∃ s : Q, x ∈ N (F s.1) := by
        rintro x (hx | hx)
        · obtain ⟨s, hs⟩ := Set.mem_iUnion.1 hx
          exact ⟨s, Or.inl hs⟩
        · obtain ⟨s, hs⟩ := Set.mem_iUnion.1 hx
          exact ⟨s, Or.inr hs⟩
      obtain ⟨i, hi⟩ := hN p hp
      obtain ⟨j, hj⟩ := hN q hq
      obtain ⟨k, hk⟩ := hN w hw
      obtain ⟨m, hm, him, hjm⟩ := hmax i.1 j.1
      obtain ⟨n, hn, hmn, hkn⟩ := hmax m k.1
      have hmQ : m ∈ Q := by rcases hm with rfl | rfl; exacts [i.2, j.2]
      have hnQ : n ∈ Q := by rcases hn with rfl | rfl; exacts [hmQ, k.2]
      have hF' : ∀ s, F s ⊆ U s ∪ F s := fun s => Set.subset_union_right
      exact (hQ n hnQ).2 p (N_mono (((hF' _).trans (hle _ _ him)).trans (hle _ _ hmn)) hi)
        q (N_mono (((hF' _).trans (hle _ _ hjm)).trans (hle _ _ hmn)) hj)
        w (N_mono ((hF' _).trans (hle _ _ hkn)) hk)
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
lemma third {M : Set (ℝ × ℝ)} (hM : Good M) {p d x y z : ℝ × ℝ} (hd : d ≠ 0) (hxM : x ∈ N M)
    (hyM : y ∈ N M) (hzM : z ∈ N M) (hxy : x ≠ y) (hx : On p d x) (hy : On p d y) (hz : On p d z) :
    z = x ∨ z = y := by
  by_contra h
  push Not at h
  exact hM.2 x hxM y hyM z hzM hxy h.1.symm h.2.symm (D_of_on hd hx hy hz)

lemma maz {M : Set (ℝ × ℝ)} (hM : Good M) (hS : ∀ t, Sat t M) : IsMazurkiewicz (N M) := by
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
  obtain ⟨x, hx, y, hy, hxy, h1, h2⟩ := (hS (p, d)).2 hd0'
  rw [Set.ncard_eq_two]
  refine ⟨x, y, hxy, ?_⟩
  ext z
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hzM, hzL⟩
    exact third hM hd0' hx hy hzM hxy h1 h2 ((hmem z).1 hzL)
  · rintro (rfl | rfl)
    exacts [⟨hx, (hmem _).2 h1⟩, ⟨hy, (hmem _).2 h2⟩]

/-- A selector of the pairs `±b` of a basis `B` is again a basis. -/
lemma selector_basis {B S : Set (ℝ × ℝ)} (hB : LinearIndepOn ℚ id B)
    (hsp : Submodule.span ℚ B = ⊤) (hS : S ⊆ N B) (h : ∀ x ∈ N B, (x ∈ S ↔ -x ∉ S)) :
    LinearIndependent ℚ (fun p : S => (p : ℝ × ℝ)) ∧ Submodule.span ℚ S = ⊤ := by
  classical
  constructor
  · let w : S → ℚˣ := fun s => if (s : ℝ × ℝ) ∈ B then 1 else -1
    have he : ∀ s : S, (w s : ℚ) • (s : ℝ × ℝ) ∈ B := by
      intro s
      by_cases hs : (s : ℝ × ℝ) ∈ B
      · simp [w, hs]
      · simpa [w, hs] using (hS s.2).resolve_left hs
    let e : S → B := fun s => ⟨(w s : ℚ) • (s : ℝ × ℝ), he s⟩
    have hinj : Function.Injective e := by
      intro s s' hss
      have h1 : (w s : ℚ) • (s : ℝ × ℝ) = (w s' : ℚ) • (s' : ℝ × ℝ) := congrArg Subtype.val hss
      by_cases hs : (s : ℝ × ℝ) ∈ B <;> by_cases hs' : (s' : ℝ × ℝ) ∈ B
      · exact Subtype.ext (by simpa [w, hs, hs'] using h1)
      · exfalso
        have h2 : (s : ℝ × ℝ) = -s' := by simpa [w, hs, hs'] using h1
        exact (h _ (hS s'.2)).1 s'.2 (h2 ▸ s.2)
      · exfalso
        have h2 : -(s : ℝ × ℝ) = s' := by simpa [w, hs, hs'] using h1
        exact (h _ (hS s.2)).1 s.2 (h2 ▸ s'.2)
      · exact Subtype.ext (by simpa [w, hs, hs'] using h1)
    have li : LinearIndependent ℚ (fun s : S => ((e s : B) : ℝ × ℝ)) :=
      LinearIndependent.comp (v := fun b : B => (b : ℝ × ℝ)) hB e hinj
    have li2 := li.units_smul w
    convert li2 using 1
    funext s
    by_cases hs : (s : ℝ × ℝ) ∈ B <;> simp [w, e, hs]
  · rw [eq_top_iff, ← hsp, Submodule.span_le]
    intro b hb
    by_cases hbS : b ∈ S
    · exact Submodule.subset_span hbS
    · have : -b ∈ S := by
        by_contra h'
        exact hbS ((h b (Or.inl hb)).2 h')
      have := Submodule.neg_mem _ (Submodule.subset_span (R := ℚ) this)
      rwa [neg_neg] at this

/-- The key step: a centrally symmetric set `B ∪ -B`, with `B` a basis, that has exactly two points
on every vertical line is the union of its upper and its lower half, and both are bases. -/
lemma split {B : Set (ℝ × ℝ)} (hB : LinearIndepOn ℚ id B) (hsp : Submodule.span ℚ B = ⊤)
    (hv : ∀ v : ℝ, ∃ a b : ℝ, a < b ∧ ∀ y, (v, y) ∈ N B ↔ y = a ∨ y = b) :
    ∃ f g : ℝ → ℝ, IsHamelFunction f ∧ IsHamelFunction g ∧ N B = graph f ∪ graph g := by
  choose f g hlt hfg using hv
  have hsymm : ∀ v, f (-v) = -g v ∧ g (-v) = -f v := by
    intro v
    have h1 : ((-v, -f v) : ℝ × ℝ) ∈ N B := N_neg ((hfg v (f v)).2 (Or.inl rfl))
    have h2 : ((-v, -g v) : ℝ × ℝ) ∈ N B := N_neg ((hfg v (g v)).2 (Or.inr rfl))
    have l1 := hlt v
    have l2 := hlt (-v)
    rcases (hfg _ _).1 h1 with h1 | h1 <;> rcases (hfg _ _).1 h2 with h2 | h2 <;>
      constructor <;> linarith
  have key : ∀ x ∈ N B, (x.2 = f x.1 ∧ x.2 ≠ g x.1) ∨ (x.2 = g x.1 ∧ x.2 ≠ f x.1) := by
    intro x hx
    have := hlt x.1
    rcases (hfg x.1 x.2).1 hx with h | h
    · exact Or.inl ⟨h, by rw [h]; exact this.ne⟩
    · exact Or.inr ⟨h, by rw [h]; exact this.ne'⟩
  refine ⟨f, g, ?_, ?_, ?_⟩
  · refine selector_basis hB hsp (fun x hx => (hfg x.1 x.2).2 (Or.inl hx)) fun x hx => ?_
    change x.2 = f x.1 ↔ ¬ (-x.2 = f (-x.1))
    rw [(hsymm x.1).1, neg_inj]
    rcases key x hx with h | h <;> simp [h.1] <;> [exact h.1 ▸ h.2; exact h.1 ▸ h.2]
  · refine selector_basis hB hsp (fun x hx => (hfg x.1 x.2).2 (Or.inr hx)) fun x hx => ?_
    change x.2 = g x.1 ↔ ¬ (-x.2 = g (-x.1))
    rw [(hsymm x.1).2, neg_inj]
    rcases key x hx with h | h <;> simp [h.1] <;> [exact h.1 ▸ h.2; exact h.1 ▸ h.2]
  · ext x
    exact hfg x.1 x.2

/-- The rotation as a `ℚ`-linear map. -/
noncomputable def rotL (θ : ℝ) : (ℝ × ℝ) →ₗ[ℚ] (ℝ × ℝ) where
  toFun := rot θ
  map_add' x y := by
    unfold rot; ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c x := by
    unfold rot
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Rat.smul_def, RingHom.id_apply] <;> ring

lemma rot_inv (θ : ℝ) (x : ℝ × ℝ) : rot (-θ) (rot θ x) = x := by
  have hcs := Real.sin_sq_add_cos_sq θ
  unfold rot
  simp only [Real.cos_neg, Real.sin_neg]
  ext
  · simp only; linear_combination x.1 * hcs
  · simp only; linear_combination x.2 * hcs

lemma rot_inv' (θ : ℝ) (x : ℝ × ℝ) : rot θ (rot (-θ) x) = x := by
  simpa using rot_inv (-θ) x

lemma rot_neg (θ : ℝ) (x : ℝ × ℝ) : rot θ (-x) = -rot θ x := (rotL θ).map_neg x

lemma rot_N (θ : ℝ) (B : Set (ℝ × ℝ)) : rot θ '' N B = N (rot θ '' B) := by
  ext y
  constructor
  · rintro ⟨x, hx | hx, rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨-x, hx, rot_neg θ x⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, h⟩)
    · exact ⟨x, Or.inl hx, rfl⟩
    · exact ⟨-x, Or.inr (by rwa [neg_neg]), by rw [rot_neg, h, neg_neg]⟩

lemma directions {B : Set (ℝ × ℝ)} (hB : Good B) (hS : ∀ t, Sat t B) (θ : ℝ) :
    ∃ f g : ℝ → ℝ, IsHamelFunction f ∧ IsHamelFunction g ∧
      rot θ '' N B = graph f ∪ graph g := by
  have hcs := Real.sin_sq_add_cos_sq θ
  have hinj : Function.Injective (rot θ) := Function.LeftInverse.injective (rot_inv θ)
  have hsp : Submodule.span ℚ B = ⊤ := eq_top_iff.2 fun p _ => (hS (p, 0)).1
  rw [rot_N]
  refine split ?_ ?_ ?_
  · have h1 : LinearIndependent ℚ (fun b : B => rotL θ b) :=
      LinearIndependent.map' (v := fun b : B => (b : ℝ × ℝ)) hB.1 (rotL θ)
        (LinearMap.ker_eq_bot.2 hinj)
    have h2 := h1.linearIndepOn_id
    have e : Set.range (fun b : B => rotL θ b) = rot θ '' B := by
      ext y; simp [rotL]
    rwa [e] at h2
  · have : Submodule.span ℚ (rotL θ '' B) = ⊤ := by
      rw [← Submodule.map_span, hsp, Submodule.map_top, LinearMap.range_eq_top]
      exact fun y => ⟨rot (-θ) y, rot_inv' θ y⟩
    exact this
  · intro v
    have hd : ((Real.sin θ, Real.cos θ) : ℝ × ℝ) ≠ 0 := by
      intro e
      have e1 : Real.sin θ = 0 := congrArg Prod.fst e
      have e2 : Real.cos θ = 0 := congrArg Prod.snd e
      rw [e1, e2] at hcs
      norm_num at hcs
    have hon : ∀ x : ℝ × ℝ,
        On (Real.cos θ * v, -(Real.sin θ * v)) (Real.sin θ, Real.cos θ) x ↔ (rot θ x).1 = v := by
      intro x
      unfold On rot
      simp only
      constructor <;> intro h
      · linear_combination h + v * hcs
      · linear_combination h - v * hcs
    obtain ⟨x, hx, y, hy, hxy, h1, h2⟩ :=
      (hS ((Real.cos θ * v, -(Real.sin θ * v)), (Real.sin θ, Real.cos θ))).2 hd
    simp only at h1 h2
    have hne : (rot θ x).2 ≠ (rot θ y).2 := fun e =>
      hxy (hinj (Prod.ext (((hon x).1 h1).trans ((hon y).1 h2).symm) e))
    have hall : ∀ z, (v, z) ∈ N (rot θ '' B) ↔ z = (rot θ x).2 ∨ z = (rot θ y).2 := by
      intro z
      rw [← rot_N]
      constructor
      · rintro ⟨w, hw, e⟩
        have h3 := (hon w).2 (congrArg Prod.fst e)
        rcases third hB hd hx hy hw hxy h1 h2 h3 with rfl | rfl
        · exact Or.inl (congrArg Prod.snd e).symm
        · exact Or.inr (congrArg Prod.snd e).symm
      · rintro (rfl | rfl)
        · exact ⟨x, hx, Prod.ext ((hon x).1 h1) rfl⟩
        · exact ⟨y, hy, Prod.ext ((hon y).1 h2) rfl⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨_, _, h, hall⟩
    · exact ⟨_, _, h, fun z => (hall z).trans or_comm⟩

theorem solution : Statement := by
  obtain ⟨B, hB, hS⟩ := exists_set
  refine ⟨⟨N B, maz hB hS, fun θ => ?_⟩, ⟨N B, maz hB hS, fun θ => directions hB hS θ⟩⟩
  obtain ⟨f, g, hf, -, h⟩ := directions hB hS θ
  exact ⟨f, hf, h ▸ Set.subset_union_left⟩

end Swarm
