import Mathlib
namespace Swarm
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
open Finset

section S3
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Number of points where two permutations differ. -/
def pd (x y : Equiv.Perm α) : ℕ := (univ.filter fun i => x i ≠ y i).card

lemma piv (g : Equiv.Perm α) (a : α) : g⁻¹ (g a) = a := g.symm_apply_apply a

lemma pvi (g : Equiv.Perm α) (a : α) : g (g⁻¹ a) = a := g.apply_symm_apply a

/-- `c` is the 3-cycle `a → b → d → a`. -/
def C3 (c : Equiv.Perm α) (a b d : α) : Prop :=
  a ≠ b ∧ b ≠ d ∧ a ≠ d ∧ c a = b ∧ c b = d ∧ c d = a ∧ ∀ l, l ≠ a → l ≠ b → l ≠ d → c l = l

def N3 (c : Equiv.Perm α) : Prop := ∃ a b d, C3 c a b d

lemma C3.rot {c : Equiv.Perm α} {a b d : α} (h : C3 c a b d) : C3 c b d a := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h2, h3.symm, h1.symm, h5, h6, h4, fun l a b c => h7 l c a b⟩

lemma C3.inv {c : Equiv.Perm α} {a b d : α} (h : C3 c a b d) : C3 c⁻¹ b a d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1.symm, h3, h2, ?_, ?_, ?_, fun l a b c => ?_⟩ <;> rw [Equiv.Perm.inv_eq_iff_eq]
  · exact h4.symm
  · exact h6.symm
  · exact h5.symm
  · exact (h7 l b a c).symm

lemma C3.uniq {c c' : Equiv.Perm α} {a b d : α} (h : C3 c a b d) (h' : C3 c' a b d) : c = c' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨-, -, -, k4, k5, k6, k7⟩ := h'
  ext l
  by_cases e1 : l = a
  · rw [e1, h4, k4]
  by_cases e2 : l = b
  · rw [e2, h5, k5]
  by_cases e3 : l = d
  · rw [e3, h6, k6]
  rw [h7 l e1 e2 e3, k7 l e1 e2 e3]

lemma C3.mem {c : Equiv.Perm α} {a b d l : α} (h : C3 c a b d) (hl : c l ≠ l) : l = a ∨ l = b ∨ l = d := by
  by_contra hh
  push Not at hh
  exact hl (h.2.2.2.2.2.2 l hh.1 hh.2.1 hh.2.2)

/-- a 3-cycle through a given arc -/
lemma N3.arc {c : Equiv.Perm α} (h : N3 c) {a b : α} (hab : a ≠ b) (hc : c a = b) : ∃ d, C3 c a b d := by
  obtain ⟨p, q, s, h⟩ := h
  have hm := h.mem (l := a) (by rw [hc]; exact hab.symm)
  rcases hm with rfl | rfl | rfl
  · have : b = q := by rw [← hc, h.2.2.2.1]
    exact ⟨s, this ▸ h⟩
  · have : b = s := by rw [← hc, h.2.2.2.2.1]
    exact ⟨p, this ▸ h.rot⟩
  · have : b = p := by rw [← hc, h.2.2.2.2.2.1]
    exact ⟨q, this ▸ h.rot.rot⟩

lemma C3.exists {a b d : α} (h1 : a ≠ b) (h2 : b ≠ d) (h3 : a ≠ d) : ∃ c, C3 c a b d := by
  refine ⟨Equiv.swap a b * Equiv.swap b d, h1, h2, h3, ?_, ?_, ?_, fun l e1 e2 e3 => ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h3, Equiv.swap_apply_left]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h3.symm h2.symm]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne e2 e3, Equiv.swap_apply_of_ne_of_ne e1 e2]

lemma card3_of {s : Finset α} {a b d : α} (h1 : a ≠ b) (h2 : b ≠ d) (h3 : a ≠ d)
    (h : ∀ l, l ∈ s ↔ l = a ∨ l = b ∨ l = d) : s.card = 3 := by
  have : s = {a, b, d} := by ext l; simp [h]
  rw [this, card_eq_three]
  exact ⟨a, b, d, h1, h3, h2, rfl⟩

lemma mem_pd1 {c : Equiv.Perm α} {l : α} :
    l ∈ (univ.filter fun i => (1 : Equiv.Perm α) i ≠ c i) ↔ c l ≠ l := by
  rw [mem_filter]
  exact ⟨fun h e => h.2 e.symm, fun h => ⟨mem_univ _, fun e => h e.symm⟩⟩

lemma pd_one_iff {c : Equiv.Perm α} : pd 1 c = 3 ↔ N3 c := by
  constructor
  · intro h
    obtain ⟨p, q, s, h1, h2, h3, h4⟩ := card_eq_three.1 h
    have hm : ∀ l, c l ≠ l ↔ l = p ∨ l = q ∨ l = s := fun l => by
      rw [← mem_pd1, h4]; simp
    have hc : ∀ l, c l ≠ l → c (c l) ≠ c l := fun l hl h => hl (c.injective h)
    have mp := (hm p).2 (Or.inl rfl)
    have mq := (hm q).2 (Or.inr (Or.inl rfl))
    have ms := (hm s).2 (Or.inr (Or.inr rfl))
    have hf : ∀ l, l ≠ p → l ≠ q → l ≠ s → c l = l := fun l a b d => by
      by_contra h; rcases (hm l).1 h with h | h | h <;> contradiction
    have ip : c p ≠ c q := c.injective.ne h1
    have iq : c q ≠ c s := c.injective.ne h3
    have is : c p ≠ c s := c.injective.ne h2
    have cp := (hm _).1 (hc p mp)
    have cq := (hm _).1 (hc q mq)
    have cs := (hm _).1 (hc s ms)
    rcases cp with cp | cp | cp
    · exact absurd cp mp
    · refine ⟨p, q, s, h1, h3, h2, cp, ?_, ?_, hf⟩ <;> grind
    · refine ⟨p, s, q, h2, h3.symm, h1, cp, ?_, ?_, fun l a b d => hf l a d b⟩ <;> grind
  · rintro ⟨a, b, d, h⟩
    refine card3_of h.1 h.2.1 h.2.2.1 fun l => ?_
    rw [mem_pd1]
    constructor
    · exact fun hl => h.mem hl
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      rintro (rfl | rfl | rfl)
      · rw [h4]; exact h1.symm
      · rw [h5]; exact h2.symm
      · rw [h6]; exact h3

/-- the two permutations share an arc -/
def Shr (c c' : Equiv.Perm α) : Prop := ∃ a, c a ≠ a ∧ c' a = c a

lemma Shr.symm {c c' : Equiv.Perm α} (h : Shr c c') : Shr c' c := by
  obtain ⟨a, h1, h2⟩ := h
  exact ⟨a, by rwa [h2], h2.symm⟩

lemma pd3_iff {c c' : Equiv.Perm α} (hc : N3 c) (hc' : N3 c') (hne : c ≠ c') :
    pd c c' = 3 ↔ Shr c c' ∨ c' = c⁻¹ := by
  constructor
  · intro h
    by_contra hh
    push Not at hh
    obtain ⟨hs, hi⟩ := hh
    have hd : ∀ a, c a ≠ a ∨ c' a ≠ a → c a ≠ c' a := by
      rintro a h1 h2
      rcases h1 with h1 | h1
      · exact hs ⟨a, h1, h2.symm⟩
      · exact hs ⟨a, by rwa [h2], h2.symm⟩
    have s1 : univ.filter (fun i => (1 : Equiv.Perm α) i ≠ c i) = univ.filter fun i => c i ≠ c' i := by
      apply eq_of_subset_of_card_le
      · intro i hi
        exact mem_filter.2 ⟨mem_univ _, hd i (Or.inl (mem_pd1.1 hi))⟩
      · have := pd_one_iff.2 hc; unfold pd at this h; omega
    have s2 : univ.filter (fun i => (1 : Equiv.Perm α) i ≠ c' i) = univ.filter fun i => c i ≠ c' i := by
      apply eq_of_subset_of_card_le
      · intro i hi
        exact mem_filter.2 ⟨mem_univ _, hd i (Or.inr (mem_pd1.1 hi))⟩
      · have := pd_one_iff.2 hc'; unfold pd at this h; omega
    have s3 : ∀ l, c l ≠ l ↔ c' l ≠ l := fun l => by
      rw [← mem_pd1, ← mem_pd1, s1, s2]
    obtain ⟨a, b, d, h⟩ := hc
    obtain ⟨p, q, s, h'⟩ := hc'
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    have ma : c' a ≠ a := (s3 a).1 (by rw [h4]; exact h1.symm)
    have mb : c' b ≠ b := (s3 b).1 (by rw [h5]; exact h2.symm)
    have md : c' d ≠ d := (s3 d).1 (by rw [h6]; exact h3)
    have na := hd a (Or.inr ma)
    have nb := hd b (Or.inr mb)
    have nd := hd d (Or.inr md)
    have hmem : ∀ l, c' l ≠ l → l = a ∨ l = b ∨ l = d := fun l hl => by
      by_contra hh; push Not at hh
      exact (s3 l).2 hl (h7 l hh.1 hh.2.1 hh.2.2)
    have hc : ∀ l, c' l ≠ l → c' (c' l) ≠ c' l := fun l hl h => hl (c'.injective h)
    have ra := hmem _ (hc a ma)
    have rb := hmem _ (hc b mb)
    have rd := hmem _ (hc d md)
    have ka : c' a = d := by grind
    have kb : c' b = a := by grind
    have kd : c' d = b := by grind
    apply hi
    have hk : C3 c' b a d := ⟨h1.symm, h3, h2, kb, ka, kd, fun l e1 e2 e3 => by
      by_contra hl; rcases hmem l hl with e | e | e <;> contradiction⟩
    exact hk.uniq (C3.inv ⟨h1, h2, h3, h4, h5, h6, h7⟩)
  · rintro (⟨a, h1, h2⟩ | rfl)
    · obtain ⟨x, hx⟩ := hc.arc h1.symm rfl
      obtain ⟨y, hy⟩ := hc'.arc h1.symm h2
      have hxy : x ≠ y := by rintro rfl; exact hne (hx.uniq hy)
      obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hx
      obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hy
      refine card3_of (a := c a) (b := x) (d := y) p2 hxy q2 fun l => ?_
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hl
        by_contra hh; push Not at hh
        by_cases hla : l = a
        · rw [hla, q4] at hl; exact hl rfl
        · rw [p7 l hla hh.1 hh.2.1, q7 l hla hh.1 hh.2.2] at hl; exact hl rfl
      · rintro (rfl | rfl | rfl)
        · rw [p5, q5]; exact hxy
        · rw [p6, q7 l p3.symm p2.symm hxy]; exact p3
        · rw [q6, p7 l q3.symm q2.symm hxy.symm]; exact q3.symm
    · obtain ⟨a, b, d, h⟩ := hc
      have hi := h.inv
      obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h
      obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hi
      refine card3_of p1 p2 p3 fun l => ?_
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hl
        by_contra hh; push Not at hh
        rw [p7 l hh.1 hh.2.1 hh.2.2, q7 l hh.2.1 hh.1 hh.2.2] at hl; exact hl rfl
      · rintro (rfl | rfl | rfl)
        · rw [p4, q5]; exact p2
        · rw [p5, q4]; exact p3.symm
        · rw [p6, q6]; exact p1

lemma pd_self (c : Equiv.Perm α) : pd c c = 0 := by simp [pd]

lemma pd_mul_left (g x y : Equiv.Perm α) : pd (g * x) (g * y) = pd x y := by
  unfold pd; congr 1; ext i; simp

lemma pd_mul_right (g x y : Equiv.Perm α) : pd (x * g) (y * g) = pd x y := by
  unfold pd
  refine card_bij (fun l _ => g l) ?_ (fun a _ b _ h => g.injective h) ?_
  · intro l hl
    rw [mem_filter] at hl ⊢
    exact ⟨mem_univ _, hl.2⟩
  · intro l hl
    refine ⟨g⁻¹ l, ?_, pvi _ _⟩
    rw [mem_filter] at hl ⊢
    refine ⟨mem_univ _, ?_⟩
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, pvi]
    exact hl.2

lemma pd_inv (x y : Equiv.Perm α) : pd x⁻¹ y⁻¹ = pd x y := by
  unfold pd
  refine card_bij (fun l _ => x⁻¹ l) ?_ (fun a _ b _ h => x⁻¹.injective h) ?_
  · intro l hl
    simp only [mem_filter, mem_univ, true_and] at hl ⊢
    intro h
    apply hl
    rw [Equiv.Perm.eq_inv_iff_eq, ← h, pvi]
  · intro l hl
    simp only [mem_filter, mem_univ, true_and] at hl ⊢
    refine ⟨x l, ?_, piv _ _⟩
    intro h
    apply hl
    rw [piv, Equiv.Perm.eq_inv_iff_eq] at h
    exact h.symm

lemma N3.ne_inv {c : Equiv.Perm α} (h : N3 c) : c ≠ c⁻¹ := by
  obtain ⟨a, b, d, h⟩ := h
  intro e
  have h' := h.inv
  rw [← e] at h'
  have := h'.2.2.2.1
  rw [h.2.2.2.2.1] at this
  exact h.2.2.1 this.symm

lemma not_shr_inv {c : Equiv.Perm α} (h : N3 c) : ¬ Shr c c⁻¹ := by
  rintro ⟨a, h1, h2⟩
  obtain ⟨d, hd⟩ := h.arc h1.symm rfl
  have := hd.inv.2.2.2.2.1
  rw [h2] at this
  exact hd.2.1 this

lemma exists_not_mem_of (hn : 5 ≤ Fintype.card α) (a b c d : α) : ∃ e, e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d := by
  have : ({a, b, c, d} : Finset α).card < Fintype.card α := lt_of_le_of_lt card_le_four (by omega)
  obtain ⟨e, he⟩ := exists_mem_notMem_of_card_lt_card (s := {a, b, c, d}) (t := univ) (by simpa using this)
  refine ⟨e, ?_⟩
  simpa using he

lemma shr_iff (hn : 5 ≤ Fintype.card α) {c c' : Equiv.Perm α} (hc : N3 c) (hc' : N3 c') (hne : c ≠ c') :
    Shr c c' ↔ pd c c' = 3 ∧ ∃ e, N3 e ∧ pd c e = 3 ∧ pd c' e = 3 := by
  constructor
  · intro h
    refine ⟨(pd3_iff hc hc' hne).2 (Or.inl h), ?_⟩
    obtain ⟨a, h1, h2⟩ := h
    obtain ⟨x, hx⟩ := hc.arc h1.symm rfl
    obtain ⟨y, hy⟩ := hc'.arc h1.symm h2
    obtain ⟨z, z1, z2, z3, z4⟩ := exists_not_mem_of hn a (c a) x y
    obtain ⟨e, he⟩ := C3.exists h1.symm z2.symm z1.symm
    have e3 : N3 e := ⟨_, _, _, he⟩
    refine ⟨e, e3, (pd3_iff hc e3 ?_).2 (Or.inl ⟨a, h1, he.2.2.2.1⟩), (pd3_iff hc' e3 ?_).2 (Or.inl ⟨a, by rwa [h2], he.2.2.2.1.trans h2.symm⟩)⟩
    · rintro rfl; exact z3 (he.2.2.2.2.1.symm.trans hx.2.2.2.2.1)
    · rintro rfl; exact z4 (he.2.2.2.2.1.symm.trans hy.2.2.2.2.1)
  · rintro ⟨h, e, he, h1, h2⟩
    by_contra hs
    have hi : c' = c⁻¹ := ((pd3_iff hc hc' hne).1 h).resolve_left hs
    have n1 : c ≠ e := by rintro rfl; rw [pd_self] at h1; omega
    have n2 : c' ≠ e := by rintro rfl; rw [pd_self] at h2; omega
    have s1 := ((pd3_iff hc he n1).1 h1).resolve_right (fun h => n2 (hi.trans h.symm))
    have s2 := ((pd3_iff hc' he n2).1 h2).resolve_right (fun h => n1 (by rw [h, hi, inv_inv]))
    obtain ⟨a, a1, a2⟩ := s1
    obtain ⟨p, p1, p2⟩ := s2
    obtain ⟨d, hd⟩ := hc.arc a1.symm rfl
    obtain ⟨t, ht⟩ := he.arc a1.symm a2
    have hd' := hd.inv
    rw [← hi] at hd'
    have m1 := hd'.mem p1
    obtain ⟨_, q2, q3, q4, q5, q6, q7⟩ := hd
    obtain ⟨_, r2, r3, r4, r5, r6, r7⟩ := hd'
    obtain ⟨_, t2, t3, t4, t5, t6, t7⟩ := ht
    rcases m1 with rfl | rfl | rfl
    · rw [r4, t5] at p2; exact t3 p2.symm
    · rw [r5, a2] at p2; exact q2 p2
    · rw [r6] at p2
      have : p ≠ t → False := fun h => by
        rw [t7 p q3.symm q2.symm h] at p2; exact q2 p2.symm
      have h3 : p = t := by by_contra h; exact this h
      rw [h3, t6] at p2; exact a1 p2.symm

lemma triangle {c1 c2 c3 : Equiv.Perm α} (h1 : N3 c1) (h2 : N3 c2) (h3 : N3 c3) (h12 : c1 ≠ c2)
    (s1 : Shr c1 c3) (s2 : Shr c2 c3) {a b : α} (hab : a ≠ b) (e1 : c1 a = b) (e2 : c2 a = b) : c3 a = b := by
  obtain ⟨x, hx⟩ := h1.arc hab e1
  obtain ⟨y, hy⟩ := h2.arc hab e2
  have hxy : x ≠ y := by rintro rfl; exact h12 (hx.uniq hy)
  obtain ⟨p, p1, p2⟩ := s1
  obtain ⟨q, q1, q2⟩ := s2
  have mp := hx.mem p1
  have mq := hy.mem q1
  obtain ⟨u, v, w, hc⟩ := h3
  have hm : ∀ l, c3 l ≠ l → l = u ∨ l = v ∨ l = w := fun l => hc.mem
  obtain ⟨_, x2, x3, x4, x5, x6, x7⟩ := hx
  obtain ⟨_, y2, y3, y4, y5, y6, y7⟩ := hy
  have key : ∀ l, c3 l ≠ l → c3 (c3 l) ≠ c3 l := fun l hl h => hl (c3.injective h)
  rcases mp with rfl | rfl | rfl
  · rw [p2, e1]
  · rcases mq with rfl | rfl | rfl
    · rw [q2, e2]
    · rw [x5] at p2; rw [y5, p2] at q2; exact absurd q2 hxy
    · rw [x5] at p2; rw [y6] at q2
      exfalso
      have k1 := hm p (by rw [p2]; exact x2.symm)
      have k2 := hm q (by rw [q2]; exact y3)
      have k3 := hm x (by have := key p (by rw [p2]; exact x2.symm); rwa [p2] at this)
      have k4 := hm a (by have := key q (by rw [q2]; exact y3); rwa [q2] at this)
      grind
  · rcases mq with rfl | rfl | rfl
    · rw [q2, e2]
    · rw [x6] at p2; rw [y5] at q2
      exfalso
      have k1 := hm p (by rw [p2]; exact x3)
      have k2 := hm q (by rw [q2]; exact y2.symm)
      have k3 := hm y (by have := key q (by rw [q2]; exact y2.symm); rwa [q2] at this)
      have k4 := hm a (by have := key p (by rw [p2]; exact x3); rwa [p2] at this)
      grind
    · rw [x6] at p2; rw [y6] at q2
      exact absurd (c3.injective (p2.trans q2.symm)) hxy

lemma arc_uniq {c c' : Equiv.Perm α} (h : N3 c) (h' : N3 c') (hne : c ≠ c') {p q : α}
    (hp : c p ≠ p) (hp' : c' p = c p) (hq : c q ≠ q) (hq' : c' q = c q) : p = q := by
  obtain ⟨x, hx⟩ := h.arc hp.symm rfl
  obtain ⟨y, hy⟩ := h'.arc hp.symm hp'
  have hxy : x ≠ y := by rintro rfl; exact hne (hx.uniq hy)
  have m1 := hx.mem hq
  have m2 := hy.mem (l := q) (by rwa [hq'])
  obtain ⟨_, x2, x3, x4, x5, x6, x7⟩ := hx
  obtain ⟨_, y2, y3, y4, y5, y6, y7⟩ := hy
  grind


/-- K-form maps. -/
def Kf (f : Equiv.Perm α → Equiv.Perm α) : Prop :=
  ∃ g h : Equiv.Perm α, (∀ x, f x = g * x * h) ∨ (∀ x, f x = g * x⁻¹ * h)

section loc
variable (hn : 5 ≤ Fintype.card α) (φ : Equiv.Perm α ≃ Equiv.Perm α)
  (hφ : ∀ x y, pd x y = 3 ↔ pd (φ x) (φ y) = 3) (h1 : φ 1 = 1)
include hn hφ h1

lemma loc_N (c : Equiv.Perm α) : N3 c ↔ N3 (φ c) := by
  rw [← pd_one_iff, ← pd_one_iff, hφ, h1]

lemma loc_shr {c c' : Equiv.Perm α} (hc : N3 c) (hc' : N3 c') (hne : c ≠ c') : Shr c c' ↔ Shr (φ c) (φ c') := by
  rw [shr_iff hn hc hc' hne, shr_iff hn ((loc_N hn φ hφ h1 c).1 hc) ((loc_N hn φ hφ h1 c').1 hc') (φ.injective.ne hne),
    hφ c c']
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨e, h, h2, h3⟩
    exact ⟨φ e, (loc_N hn φ hφ h1 e).1 h, (hφ _ _).1 h2, (hφ _ _).1 h3⟩
  · rintro ⟨e, h, h2, h3⟩
    exact ⟨φ.symm e, (loc_N hn φ hφ h1 _).2 (by simpa using h), (hφ _ _).2 (by simpa using h2),
      (hφ _ _).2 (by simpa using h3)⟩

lemma N3.inv' {c : Equiv.Perm α} (h : N3 c) : N3 c⁻¹ := by
  obtain ⟨a, b, d, h⟩ := h; exact ⟨_, _, _, h.inv⟩

lemma loc_inv {c : Equiv.Perm α} (hc : N3 c) : φ c⁻¹ = (φ c)⁻¹ := by
  have hi : N3 c⁻¹ := by obtain ⟨a, b, d, h⟩ := hc; exact ⟨_, _, _, h.inv⟩
  have h3 := (hφ _ _).1 ((pd3_iff hc hi hc.ne_inv).2 (Or.inr rfl))
  refine ((pd3_iff ((loc_N hn φ hφ h1 _).1 hc) ((loc_N hn φ hφ h1 _).1 hi) (φ.injective.ne hc.ne_inv)).1 h3).resolve_left ?_
  exact fun h => not_shr_inv hc ((loc_shr hn φ hφ h1 hc hi hc.ne_inv).2 h)

lemma loc_arc (a b : α) (hab : a ≠ b) : ∃ p : α × α, p.1 ≠ p.2 ∧ ∀ c, N3 c → c a = b → φ c p.1 = p.2 := by
  obtain ⟨x, x1, x2, -, -⟩ := exists_not_mem_of hn a b a b
  obtain ⟨y, y1, y2, y3, -⟩ := exists_not_mem_of hn a b x x
  obtain ⟨c1, hc1⟩ := C3.exists hab x2.symm x1.symm
  obtain ⟨c2, hc2⟩ := C3.exists hab y2.symm y1.symm
  have n1 : N3 c1 := ⟨_, _, _, hc1⟩
  have n2 : N3 c2 := ⟨_, _, _, hc2⟩
  have hne : c1 ≠ c2 := by rintro rfl; exact y3 (hc2.2.2.2.2.1.symm.trans hc1.2.2.2.2.1)
  have e1 := hc1.2.2.2.1
  have e2 := hc2.2.2.2.1
  have sh : ∀ c c', N3 c → N3 c' → c ≠ c' → c a = b → c' a = b → Shr (φ c) (φ c') := fun c c' h h' hn' e e' =>
    (loc_shr hn φ hφ h1 h h' hn').1 ⟨a, by rw [e]; exact hab.symm, by rw [e, e']⟩
  obtain ⟨p, p1, p2⟩ := sh c1 c2 n1 n2 hne e1 e2
  refine ⟨(p, φ c1 p), p1.symm, fun c hc hca => ?_⟩
  by_cases k1 : c = c1
  · rw [k1]
  by_cases k2 : c = c2
  · rw [k2]; exact p2
  exact triangle ((loc_N hn φ hφ h1 _).1 n1) ((loc_N hn φ hφ h1 _).1 n2) ((loc_N hn φ hφ h1 _).1 hc)
    (φ.injective.ne hne) (sh c1 c n1 hc (Ne.symm k1) e1 hca) (sh c2 c n2 hc (Ne.symm k2) e2 hca) p1.symm rfl p2

/-- Local structure of an automorphism of the 3-cycle graph fixing the identity. -/
lemma local3 : ∃ g : Equiv.Perm α, (∀ c, N3 c → φ c = g * c * g⁻¹) ∨ (∀ c, N3 c → φ c = g * c⁻¹ * g⁻¹) := by
  classical
  have key := loc_arc hn φ hφ h1
  have : Nonempty (α × α) := by
    have : 0 < Fintype.card α := by omega
    obtain ⟨a⟩ := Fintype.card_pos_iff.1 this
    exact ⟨(a, a)⟩
  choose! R hR0 hR using key
  -- existence of 3-cycles
  have ex : ∀ a b d : α, a ≠ b → b ≠ d → a ≠ d → ∃ c, N3 c ∧ c a = b ∧ c b = d ∧ c d = a := by
    intro a b d x y z
    obtain ⟨c, hc⟩ := C3.exists x y z
    exact ⟨c, ⟨_, _, _, hc⟩, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩
  -- reversal
  have rev : ∀ a b, a ≠ b → (R b a).1 = (R a b).2 ∧ (R b a).2 = (R a b).1 := by
    intro a b hab
    obtain ⟨x, x1, x2, -, -⟩ := exists_not_mem_of hn a b a b
    obtain ⟨y, y1, y2, y3, -⟩ := exists_not_mem_of hn a b x x
    obtain ⟨c1, n1, e1, e1', e1''⟩ := ex a b x hab x2.symm x1.symm
    obtain ⟨c2, n2, e2, e2', e2''⟩ := ex a b y hab y2.symm y1.symm
    have hne : c1 ≠ c2 := by rintro rfl; exact y3 (e2'.symm.trans e1')
    have inv : ∀ c, N3 c → c a = b → φ c (R b a).2 = (R b a).1 := by
      intro c hc hca
      have hi : N3 c⁻¹ := by obtain ⟨a, b, d, h⟩ := hc; exact ⟨_, _, _, h.inv⟩
      have := hR b a hab.symm c⁻¹ hi (by rw [Equiv.Perm.inv_eq_iff_eq, hca])
      rw [loc_inv hn φ hφ h1 hc, Equiv.Perm.inv_eq_iff_eq] at this
      exact this.symm
    have i1 := inv c1 n1 e1
    have i2 := inv c2 n2 e2
    have j1 := hR a b hab c1 n1 e1
    have j2 := hR a b hab c2 n2 e2
    have r1 := hR0 a b hab
    have r2 := hR0 b a hab.symm
    have := arc_uniq ((loc_N hn φ hφ h1 _).1 n1) ((loc_N hn φ hφ h1 _).1 n2) (φ.injective.ne hne)
      (p := (R b a).2) (q := (R a b).1) (by rw [i1]; exact r2) (by rw [i1, i2]) (by rw [j1]; exact r1.symm) (by rw [j1, j2])
    exact ⟨by rw [← i1, this, j1], this⟩
  -- consecutive arcs are distinct, as are two arcs out of a point
  have dis : ∀ a b d, a ≠ b → b ≠ d → a ≠ d → R a b ≠ R b d := by
    intro a b d x y z h
    obtain ⟨u, u1, u2, u3, -⟩ := exists_not_mem_of hn a b d d
    obtain ⟨v, v1, v2, v3, v4⟩ := exists_not_mem_of hn a b d u
    obtain ⟨c, n, e, e', e''⟩ := C3.exists x u2.symm u1.symm
    have hc : C3 c a b u := ⟨n, e, e', e''⟩
    obtain ⟨c', hc'⟩ := C3.exists y v3.symm v2.symm
    have m1 : N3 c := ⟨_, _, _, hc⟩
    have m2 : N3 c' := ⟨_, _, _, hc'⟩
    have hne : c ≠ c' := by
      rintro rfl; exact u3 (hc.2.2.2.2.1.symm.trans hc'.2.2.2.1)
    have j1 := hR a b x c m1 hc.2.2.2.1
    have j2 := hR b d y c' m2 hc'.2.2.2.1
    rw [← h] at j2
    have r := hR0 a b x
    obtain ⟨p, p1, p2⟩ := (loc_shr hn φ hφ h1 m1 m2 hne).2 ⟨_, by rw [j1]; exact r.symm, by rw [j1, j2]⟩
    have mp := hc.mem p1
    obtain ⟨-, -, -, c1, c2, c3, c4⟩ := hc
    obtain ⟨-, -, -, d1, d2, d3, d4⟩ := hc'
    rcases mp with rfl | rfl | rfl
    · rw [d4 p x z v1.symm] at p2; exact p1 p2.symm
    · rw [d1, c2] at p2; exact u3 p2.symm
    · rw [d4 p u2 u3 v4.symm] at p2; exact p1 p2.symm
  have dis2 : ∀ a b d, a ≠ b → b ≠ d → a ≠ d → R a b ≠ R a d := by
    intro a b d x y z h
    obtain ⟨u, u1, u2, u3, -⟩ := exists_not_mem_of hn a b d d
    obtain ⟨v, v1, v2, v3, v4⟩ := exists_not_mem_of hn a b d u
    obtain ⟨c, hc⟩ := C3.exists x u2.symm u1.symm
    obtain ⟨c', hc'⟩ := C3.exists z v3.symm v1.symm
    have m1 : N3 c := ⟨_, _, _, hc⟩
    have m2 : N3 c' := ⟨_, _, _, hc'⟩
    have hne : c ≠ c' := by
      rintro rfl; exact y (hc.2.2.2.1.symm.trans hc'.2.2.2.1)
    have j1 := hR a b x c m1 hc.2.2.2.1
    have j2 := hR a d z c' m2 hc'.2.2.2.1
    rw [← h] at j2
    have r := hR0 a b x
    obtain ⟨p, p1, p2⟩ := (loc_shr hn φ hφ h1 m1 m2 hne).2 ⟨_, by rw [j1]; exact r.symm, by rw [j1, j2]⟩
    have mp := hc.mem p1
    obtain ⟨-, -, -, c1, c2, c3, c4⟩ := hc
    obtain ⟨-, -, -, d1, d2, d3, d4⟩ := hc'
    rcases mp with rfl | rfl | rfl
    · rw [d1, c1] at p2; exact y p2.symm
    · rw [d4 p x.symm y v2.symm] at p2; exact p1 p2.symm
    · rw [d4 p u1 u3 v4.symm] at p2; exact p1 p2.symm
  -- tail type and head type
  let T : α → α → α → Prop := fun a b d => (R a b).1 = (R a d).1 ∧ (R b a).1 = (R b d).1 ∧ (R d a).1 = (R d b).1
  let H : α → α → α → Prop := fun a b d => (R a b).2 = (R a d).2 ∧ (R b a).2 = (R b d).2 ∧ (R d a).2 = (R d b).2
  have TH : ∀ a b d, a ≠ b → b ≠ d → a ≠ d → T a b d ∨ H a b d := by
    intro a b d x y z
    obtain ⟨c, n, e1, e2, e3⟩ := ex a b d x y z
    have j1 := hR a b x c n e1
    have j2 := hR b d y c n e2
    have j3 := hR d a z.symm c n e3
    have r1 := hR0 a b x
    have r2 := hR0 b d y
    have r3 := hR0 d a z.symm
    have t1 : (R a b).1 ≠ (R b d).1 := fun h => dis a b d x y z (Prod.ext h (by rw [← j1, ← j2, h]))
    have t2 : (R b d).1 ≠ (R d a).1 := fun h => dis b d a y z.symm x.symm (Prod.ext h (by rw [← j2, ← j3, h]))
    have t3 : (R d a).1 ≠ (R a b).1 := fun h => dis d a b z.symm x y.symm (Prod.ext h (by rw [← j3, ← j1, h]))
    obtain ⟨w, hw⟩ := ((loc_N hn φ hφ h1 _).1 n).arc r1 j1
    have m2 := hw.mem (l := (R b d).1) (by rw [j2]; exact r2.symm)
    have m3 := hw.mem (l := (R d a).1) (by rw [j3]; exact r3.symm)
    obtain ⟨-, w2, w3, w4, w5, w6, -⟩ := hw
    have v1 := rev a b x
    have v2 := rev b d y
    have v3 := rev d a z.symm
    simp only [T, H]
    rw [v1.1, v1.2, v2.1, v2.2, v3.1, v3.2]
    rcases m2 with m2 | m2 | m2
    · exact absurd m2.symm t1
    · have m3' : (R d a).1 = w := by
        rcases m3 with m3 | m3 | m3
        · exact absurd m3 t3
        · exact absurd (m2.trans m3.symm) t2
        · exact m3
      left
      rw [m3', w6] at j3
      rw [m2, w5] at j2
      exact ⟨j3, m2.symm, by rw [m3', ← j2]⟩
    · have m3' : (R d a).1 = (R a b).2 := by
        rcases m3 with m3 | m3 | m3
        · exact absurd m3 t3
        · exact m3
        · exact absurd (m2.trans m3.symm) t2
      right
      rw [m3', w5] at j3
      rw [m2, w6] at j2
      exact ⟨m3'.symm, j2, by rw [← j3, m2]⟩
  have Text : ∀ a b d e, a ≠ b → b ≠ d → a ≠ d → e ≠ a → e ≠ b → T a b d → T a b e := by
    intro a b d e x y z u v t
    refine (TH a b e x v.symm u.symm).resolve_right fun h => ?_
    by_cases hde : d = e
    · subst hde
      exact dis2 a b d x y z (Prod.ext t.1 h.1)
    rcases TH a d e z hde u.symm with k | k
    · exact dis2 a b e x v.symm u.symm (Prod.ext (t.1.trans k.1) h.1)
    · exact dis2 a b d x y z (Prod.ext t.1 (h.1.trans k.1.symm))
  have Ts1 : ∀ a b d, T a b d → T b a d := fun a b d h => ⟨h.2.1, h.1, h.2.2.symm⟩
  have Ts2 : ∀ a b d, T a b d → T a d b := fun a b d h => ⟨h.1.symm, h.2.2, h.2.1⟩
  have glob : (∀ a b d, a ≠ b → b ≠ d → a ≠ d → T a b d) ∨ (∀ a b d, a ≠ b → b ≠ d → a ≠ d → H a b d) := by
    by_cases hh : ∃ a b d, a ≠ b ∧ b ≠ d ∧ a ≠ d ∧ T a b d
    · left
      obtain ⟨a, b, d, x, y, z, t⟩ := hh
      have s1 : ∀ p, ∃ q r, p ≠ q ∧ q ≠ r ∧ p ≠ r ∧ T p q r := by
        intro p
        by_cases k1 : p = a
        · subst k1; exact ⟨b, d, x, y, z, t⟩
        by_cases k2 : p = b
        · subst k2; exact ⟨a, d, x.symm, z, y, Ts1 _ _ _ t⟩
        exact ⟨a, b, k1, x, k2, Ts1 _ _ _ (Ts2 _ _ _ (Text a b d p x y z k1 k2 t))⟩
      have s2 : ∀ p q, p ≠ q → ∃ r, q ≠ r ∧ p ≠ r ∧ T p q r := by
        intro p q hpq
        obtain ⟨u, v, k1, k2, k3, t⟩ := s1 p
        by_cases l1 : q = u
        · subst l1; exact ⟨v, k2, k3, t⟩
        exact ⟨u, l1, k1, Ts2 _ _ _ (Text p u v q k1 k2 k3 hpq.symm l1 t)⟩
      intro p q r k1 k2 k3
      obtain ⟨u, l1, l2, t⟩ := s2 p q k1
      exact Text p q u r k1 l1 l2 k3.symm k2.symm t
    · right
      push Not at hh
      exact fun a b d x y z => (TH a b d x y z).resolve_left (hh a b d x y z)
  have other : ∀ a : α, ∃ b, a ≠ b := fun a => by
    obtain ⟨x, x1, -⟩ := exists_not_mem_of hn a a a a; exact ⟨x, x1.symm⟩
  choose o ho using other
  have mk : ∀ g : Equiv.Perm α, (∀ c, N3 c → ∀ a, c a ≠ a → φ c (g a) = g (c a)) → ∀ c, N3 c → φ c = g * c * g⁻¹ := by
    intro g hg c hc
    obtain ⟨a, b, d, h⟩ := hc
    have hc : N3 c := ⟨_, _, _, h⟩
    obtain ⟨x1, x2, x3, x4, x5, x6, x7⟩ := id h
    have e1 := hg c hc a (by rw [x4]; exact x1.symm)
    have e2 := hg c hc b (by rw [x5]; exact x2.symm)
    have e3 := hg c hc d (by rw [x6]; exact x3)
    rw [x4] at e1; rw [x5] at e2; rw [x6] at e3
    obtain ⟨w, hw⟩ := ((loc_N hn φ hφ h1 _).1 hc).arc (g.injective.ne x1) e1
    have hwd : w = g d := by rw [← hw.2.2.2.2.1, e2]
    rw [hwd] at hw
    refine hw.uniq ⟨g.injective.ne x1, g.injective.ne x2, g.injective.ne x3, by simp [x4], by simp [x5], by simp [x6], ?_⟩
    intro l l1 l2 l3
    have : c (g⁻¹ l) = g⁻¹ l := x7 _ (fun h => l1 (by rw [← h]; simp)) (fun h => l2 (by rw [← h]; simp)) (fun h => l3 (by rw [← h]; simp))
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, this]; simp
  rcases glob with t | t
  · have hg : ∀ a b, a ≠ b → (R a b).1 = (R a (o a)).1 := by
      intro a b hab
      by_cases h : b = o a
      · rw [← h]
      exact (t a b (o a) hab h (ho a)).1
    let g0 : α → α := fun a => (R a (o a)).1
    have hinj : Function.Injective g0 := by
      intro a b hab
      by_contra hne
      have k1 := hg a b hne
      have k2 := hg b a (Ne.symm hne)
      have k3 := (rev a b hne).1
      have k4 := hR0 a b hne
      exact k4 (by rw [← k3, k1, k2]; exact hab)
    let g : Equiv.Perm α := Equiv.ofBijective g0 (Finite.injective_iff_bijective.1 hinj)
    refine ⟨g, Or.inl (mk g fun c hc a hca => ?_)⟩
    have k := hR a (c a) hca.symm c hc rfl
    have k1 := hg a (c a) hca.symm
    have k2 := hg (c a) a hca
    have k3 := (rev a (c a) hca.symm).1
    change φ c (g0 a) = g0 (c a)
    rw [show g0 a = (R a (c a)).1 from k1.symm, k, ← k3, k2]
  · have hg : ∀ a b, a ≠ b → (R a b).2 = (R a (o a)).2 := by
      intro a b hab
      by_cases h : b = o a
      · rw [← h]
      exact (t a b (o a) hab h (ho a)).1
    let g0 : α → α := fun a => (R a (o a)).2
    have hinj : Function.Injective g0 := by
      intro a b hab
      by_contra hne
      have k1 := hg a b hne
      have k2 := hg b a (Ne.symm hne)
      have k3 := (rev a b hne).2
      have k4 := hR0 a b hne
      exact k4 (by rw [← k3, k1, k2]; exact hab.symm)
    let g : Equiv.Perm α := Equiv.ofBijective g0 (Finite.injective_iff_bijective.1 hinj)
    have main : ∀ c, N3 c → ∀ a, c a ≠ a → φ c (g (c a)) = g a := by
      intro c hc a hca
      have k := hR a (c a) hca.symm c hc rfl
      have k1 := hg a (c a) hca.symm
      have k2 := hg (c a) a hca
      have k3 := (rev a (c a) hca.symm).2
      change φ c (g0 (c a)) = g0 a
      rw [show g0 (c a) = (R a (c a)).1 by rw [← k3, k2], k, k1]
    refine ⟨g, Or.inr fun c hc => ?_⟩
    have hi : N3 c⁻¹ := by obtain ⟨a, b, d, h⟩ := hc; exact ⟨_, _, _, h.inv⟩
    obtain ⟨a, b, d, h⟩ := hi
    obtain ⟨x1, x2, x3, x4, x5, x6, x7⟩ := id h
    have cv : ∀ p q, c⁻¹ p = q → c q = p := fun p q h => by rw [← h]; simp
    have e1 := main c hc b (by rw [cv _ _ x4]; exact x1)
    have e2 := main c hc d (by rw [cv _ _ x5]; exact x2)
    have e3 := main c hc a (by rw [cv _ _ x6]; exact x3.symm)
    rw [cv _ _ x4] at e1; rw [cv _ _ x5] at e2; rw [cv _ _ x6] at e3
    obtain ⟨w, hw⟩ := ((loc_N hn φ hφ h1 _).1 hc).arc (g.injective.ne x1) e1
    have hwd : w = g d := by rw [← hw.2.2.2.2.1, e2]
    rw [hwd] at hw
    refine hw.uniq ⟨g.injective.ne x1, g.injective.ne x2, g.injective.ne x3, by rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, piv, x4], by rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, piv, x5], by rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, piv, x6], ?_⟩
    intro l l1 l2 l3
    have : c⁻¹ (g⁻¹ l) = g⁻¹ l := x7 _ (fun h => l1 (by rw [← h]; simp)) (fun h => l2 (by rw [← h]; simp)) (fun h => l3 (by rw [← h]; simp))
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, this]; simp
end loc

lemma transl (φ : Equiv.Perm α ≃ Equiv.Perm α) (hφ : ∀ x y, pd x y = 3 ↔ pd (φ x) (φ y) = 3) (a b : Equiv.Perm α) :
    ∃ ψ : Equiv.Perm α ≃ Equiv.Perm α, (∀ z, ψ z = b * φ (a * z)) ∧ ∀ x y, pd x y = 3 ↔ pd (ψ x) (ψ y) = 3 := by
  refine ⟨((Equiv.mulLeft a).trans φ).trans (Equiv.mulLeft b), fun z => rfl, fun x y => ?_⟩
  change _ ↔ pd (b * φ (a * x)) (b * φ (a * y)) = 3
  rw [pd_mul_left, ← hφ, pd_mul_left]

lemma rigid3 (hn : 5 ≤ Fintype.card α) (φ : Equiv.Perm α ≃ Equiv.Perm α)
    (hφ : ∀ x y, pd x y = 3 ↔ pd (φ x) (φ y) = 3) (h1 : φ 1 = 1) (h2 : ∀ c, N3 c → φ c = c)
    (y : Equiv.Perm α) (hy : Equiv.Perm.sign y = 1) : φ y = y := by
  have step : ∀ x c, N3 c → (φ x = x ∧ ∀ c, N3 c → φ (x * c) = x * c) →
      (φ (x * c) = x * c ∧ ∀ c', N3 c' → φ (x * c * c') = x * c * c') := by
    rintro x c hc ⟨h1, h2⟩
    have h3 := h2 c hc
    refine ⟨h3, ?_⟩
    obtain ⟨ψ, hψ, hψ'⟩ := transl φ hφ (x * c) (x * c)⁻¹
    have p1 : ψ 1 = 1 := by rw [hψ, mul_one, h3, inv_mul_cancel]
    obtain ⟨g, hg⟩ := local3 hn ψ hψ' p1
    have fixw : ψ c⁻¹ = c⁻¹ := by rw [hψ]; simp [h1]
    have fixs : ∀ e, N3 e → pd c⁻¹ e = 3 → ψ e = e := by
      intro e he hd
      have : N3 (c * e) := by
        rw [← pd_one_iff, ← pd_mul_left c⁻¹, mul_one, inv_mul_cancel_left]; exact hd
      rw [hψ, mul_assoc x c e, h2 _ this]; simp [mul_assoc]
    have hi : N3 c⁻¹ := by obtain ⟨a, b, d, h⟩ := hc; exact ⟨_, _, _, h.inv⟩
    have sup : ∀ e, N3 e → ψ e = e → ∀ l, e l ≠ l → e (g l) ≠ g l := by
      intro e he hf l hl h
      rcases hg with hg | hg
      · have := hg e he
        rw [hf] at this
        rw [this] at h
        apply hl
        simpa using h
      · have := hg e he
        rw [hf] at this
        rw [this] at h
        apply hl
        have : e⁻¹ l = l := by simpa using h
        rw [Equiv.Perm.inv_eq_iff_eq] at this
        exact this.symm
    have g1 : g = 1 := by
      obtain ⟨p, q, s, hw⟩ := hi
      have hi : N3 c⁻¹ := ⟨_, _, _, hw⟩
      have fixp : ∀ p q s, C3 c⁻¹ p q s → g p = p := by
        intro p q s hw
        have a1 := hw.mem (sup _ hi fixw p (by rw [hw.2.2.2.1]; exact hw.1.symm))
        obtain ⟨y, y1, y2, y3, -⟩ := exists_not_mem_of hn p q s s
        obtain ⟨e, he⟩ := C3.exists hw.2.1 y3.symm y2.symm
        have he' : N3 e := ⟨_, _, _, he⟩
        have hne : c⁻¹ ≠ e := by
          rintro h; have := he.2.2.2.2.1; rw [← h, hw.2.2.2.2.2.1] at this; exact y1 this.symm
        have fe := fixs e he' ((pd3_iff hi he' hne).2 (Or.inl ⟨q, by rw [hw.2.2.2.2.1]; exact hw.2.1.symm, by
          rw [hw.2.2.2.2.1, he.2.2.2.1]⟩))
        -- e does not move p, hence does not move g p
        have : e (g p) = g p := by
          have hep := he.2.2.2.2.2.2 p hw.1 hw.2.2.1 y1.symm
          rcases hg with hg | hg
          · have h := hg e he'; rw [fe] at h
            rw [h, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, piv, hep]
          · have h := hg e he'; rw [fe] at h
            have hep' : e⁻¹ p = p := by rw [Equiv.Perm.inv_eq_iff_eq, hep]
            rw [h, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, piv, hep']
        rcases a1 with a1 | a1 | a1
        · exact a1
        · rw [a1, he.2.2.2.1] at this; exact absurd this.symm hw.2.1
        · rw [a1, he.2.2.2.2.1] at this; exact absurd this y3
      have gp := fixp p q s hw
      have gq := fixp q s p hw.rot
      have gs := fixp s p q hw.rot.rot
      ext y
      rw [Equiv.Perm.one_apply]
      by_cases y1 : y = p
      · rw [y1, gp]
      by_cases y2 : y = q
      · rw [y2, gq]
      by_cases y3 : y = s
      · rw [y3, gs]
      obtain ⟨e, he⟩ := C3.exists hw.1 (Ne.symm y2) (Ne.symm y1)
      have he' : N3 e := ⟨_, _, _, he⟩
      have hne : c⁻¹ ≠ e := by
        rintro h; have := he.2.2.2.2.1; rw [← h, hw.2.2.2.2.1] at this; exact y3 this.symm
      have fe := fixs e he' ((pd3_iff hi he' hne).2 (Or.inl ⟨p, by rw [hw.2.2.2.1]; exact hw.1.symm, by
          rw [hw.2.2.2.1, he.2.2.2.1]⟩))
      rcases he.mem (sup e he' fe y (by rw [he.2.2.2.2.2.1]; exact Ne.symm y1)) with h | h | h
      · exact absurd (g.injective (h.trans gp.symm)) y1
      · exact absurd (g.injective (h.trans gq.symm)) y2
      · exact h
    intro c' hc'
    have : ψ c' = c' := by
      rcases hg with hg | hg
      · rw [hg c' hc', g1]; simp
      · have := hg c⁻¹ hi
        rw [fixw, g1] at this
        exact absurd (by simpa using this) hi.ne_inv
    rw [hψ, inv_mul_eq_iff_eq_mul] at this
    exact this
  have hmem : y ∈ Subgroup.closure {σ : Equiv.Perm α | σ.IsThreeCycle} := by
    rw [Equiv.Perm.closure_three_cycles_eq_alternating]; exact Equiv.Perm.mem_alternatingGroup.2 hy
  have n3 : ∀ c : Equiv.Perm α, c.IsThreeCycle → N3 c := by
    intro c hc
    rw [← pd_one_iff, ← Equiv.Perm.IsThreeCycle.card_support hc]
    unfold pd
    congr 1; ext l
    rw [mem_pd1, Equiv.Perm.mem_support]
  suffices h : φ y = y ∧ ∀ c, N3 c → φ (y * c) = y * c from h.1
  induction hmem using Subgroup.closure_induction_right with
  | one => exact ⟨h1, fun c hc => by rw [one_mul, h2 c hc]⟩
  | mul_right x hx z hz ih =>
    have hs : Equiv.Perm.sign x = 1 := by
      rw [Equiv.Perm.closure_three_cycles_eq_alternating] at hx; exact Equiv.Perm.mem_alternatingGroup.1 hx
    exact step x z (n3 z hz) (ih hs)
  | mul_inv_cancel x hx z hz ih =>
    have hs : Equiv.Perm.sign x = 1 := by
      rw [Equiv.Perm.closure_three_cycles_eq_alternating] at hx; exact Equiv.Perm.mem_alternatingGroup.1 hx
    exact step x z⁻¹ (by obtain ⟨a, b, d, h⟩ := n3 z hz; exact ⟨_, _, _, h.inv⟩) (ih hs)

/-- (Huang, Huang) Automorphisms of the 3-cycle graph, on each parity class. -/
theorem struct3 (hn : 5 ≤ Fintype.card α) (φ : Equiv.Perm α ≃ Equiv.Perm α)
    (hφ : ∀ x y, pd x y = 3 ↔ pd (φ x) (φ y) = 3) (x0 : Equiv.Perm α) :
    ∃ κ : Equiv.Perm α → Equiv.Perm α, Kf κ ∧ ∀ y, Equiv.Perm.sign y = Equiv.Perm.sign x0 → φ y = κ y := by
  obtain ⟨ψ, hψ, hψ'⟩ := transl φ hφ x0 (φ x0)⁻¹
  have p1 : ψ 1 = 1 := by rw [hψ, mul_one, inv_mul_cancel]
  obtain ⟨g, hg⟩ := local3 hn ψ hψ' p1
  have hz : ∀ y : Equiv.Perm α, Equiv.Perm.sign y = Equiv.Perm.sign x0 → Equiv.Perm.sign (x0⁻¹ * y) = 1 := by
    intro y hy
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, hy]; exact Int.units_mul_self _
  have back : ∀ y, φ y = φ x0 * ψ (x0⁻¹ * y) := by intro y; rw [hψ]; simp
  rcases hg with hg | hg
  · let κ : Equiv.Perm α ≃ Equiv.Perm α := (MulAut.conj g⁻¹).toEquiv
    have hκ : ∀ z, κ z = g⁻¹ * z * g := fun z => by simp [κ, MulAut.conj_apply]
    have r := rigid3 hn (ψ.trans κ) (fun x y => by
        rw [hψ' x y]
        simp only [Equiv.trans_apply, hκ]
        rw [pd_mul_right, pd_mul_left])
      (by simp [p1, hκ]) (fun c hc => by rw [Equiv.trans_apply, hκ, hg c hc]; group)
    refine ⟨fun y => φ x0 * g * x0⁻¹ * y * g⁻¹, ⟨φ x0 * g * x0⁻¹, g⁻¹, Or.inl fun x => rfl⟩, fun y hy => ?_⟩
    have := r _ (hz y hy)
    rw [Equiv.trans_apply, hκ] at this
    rw [back y]
    have : ψ (x0⁻¹ * y) = g * (x0⁻¹ * y) * g⁻¹ := by
      have := congrArg (fun t => g * t * g⁻¹) this
      simpa [mul_assoc] using this
    rw [this]; group
  · let κ : Equiv.Perm α ≃ Equiv.Perm α := ((MulAut.conj g⁻¹).toEquiv).trans (Equiv.inv _)
    have hκ : ∀ z, κ z = (g⁻¹ * z * g)⁻¹ := fun z => by simp [κ, MulAut.conj_apply, mul_assoc]
    have r := rigid3 hn (ψ.trans κ) (fun x y => by
        rw [hψ' x y]
        simp only [Equiv.trans_apply, hκ]
        rw [pd_inv, pd_mul_right, pd_mul_left])
      (by simp [p1, hκ]) (fun c hc => by rw [Equiv.trans_apply, hκ, hg c hc]; group)
    refine ⟨fun y => φ x0 * g * y⁻¹ * (x0 * g⁻¹), ⟨φ x0 * g, x0 * g⁻¹, Or.inr fun x => rfl⟩, fun y hy => ?_⟩
    have := r _ (hz y hy)
    rw [Equiv.trans_apply, hκ, inv_eq_iff_eq_inv] at this
    rw [back y]
    have : ψ (x0⁻¹ * y) = g * (x0⁻¹ * y)⁻¹ * g⁻¹ := by
      have := congrArg (fun t => g * t * g⁻¹) this
      simpa [mul_assoc] using this
    rw [this]; group
end S3
section S2
variable {α : Type*} [Fintype α] [DecidableEq α]

lemma pd_eq_support (c : Equiv.Perm α) : pd 1 c = c.support.card := by
  unfold pd; congr 1; ext l; rw [mem_pd1, Equiv.Perm.mem_support]

lemma pd_symm (x y : Equiv.Perm α) : pd x y = pd y x := by
  unfold pd; congr 1; ext l; simp only [mem_filter, mem_univ, true_and]; exact ne_comm

lemma pd_eq_one (x y : Equiv.Perm α) : pd x y = pd 1 (x⁻¹ * y) := by
  rw [← pd_mul_left x⁻¹ x y, inv_mul_cancel]

lemma pd_conj (g c : Equiv.Perm α) : pd 1 (g * c * g⁻¹) = pd 1 c := by
  rw [← pd_mul_left g 1 c, ← pd_mul_right g⁻¹ (g * 1) (g * c), mul_one, mul_inv_cancel]

lemma sgn_mul {x y : Equiv.Perm α} : Equiv.Perm.sign (x * y) = Equiv.Perm.sign x * Equiv.Perm.sign y :=
  Equiv.Perm.sign_mul x y

/-- A nontrivial even permutation does not preserve the odd permutations with `r` moved points. -/
lemma no_period (hn : 5 ≤ Fintype.card α) (r : ℕ) (c0 c1 : Equiv.Perm α)
    (h0 : Equiv.Perm.sign c0 = -1) (h0' : pd 1 c0 = r) (h1 : Equiv.Perm.sign c1 = -1) (h1' : pd 1 c1 ≠ r)
    (h : Equiv.Perm α) (hh : Equiv.Perm.sign h = 1)
    (hp : ∀ c, Equiv.Perm.sign c = -1 → (pd 1 c = r ↔ pd 1 (h * c) = r)) : h = 1 := by
  let H : Subgroup (alternatingGroup α) :=
    { carrier := {g | ∀ c, Equiv.Perm.sign c = -1 → (pd 1 c = r ↔ pd 1 ((g : Equiv.Perm α) * c) = r)}
      one_mem' := fun c _ => by simp
      mul_mem' := by
        intro a b ha hb c hc
        have hbs : Equiv.Perm.sign (b : Equiv.Perm α) = 1 := Equiv.Perm.mem_alternatingGroup.1 b.2
        rw [hb c hc, ha _ (by rw [sgn_mul, hbs, hc, one_mul]), Subgroup.coe_mul, mul_assoc]
      inv_mem' := by
        intro a ha c hc
        have has : Equiv.Perm.sign (a : Equiv.Perm α) = 1 := Equiv.Perm.mem_alternatingGroup.1 a.2
        have := ha ((a : Equiv.Perm α)⁻¹ * c) (by rw [sgn_mul, Equiv.Perm.sign_inv, has, hc, one_mul])
        rw [mul_inv_cancel_left] at this
        rw [← this, Subgroup.coe_inv] }
  have hN : H.Normal := by
    constructor
    intro a ha g c hc
    have hg : Equiv.Perm.sign (g : Equiv.Perm α) = 1 := Equiv.Perm.mem_alternatingGroup.1 g.2
    have := ha ((g : Equiv.Perm α)⁻¹ * c * (g : Equiv.Perm α)) (by rw [sgn_mul, sgn_mul, Equiv.Perm.sign_inv, hg, hc]; simp)
    have e1 : pd 1 ((g : Equiv.Perm α)⁻¹ * c * (g : Equiv.Perm α)) = pd 1 c := by
      have := pd_conj (g : Equiv.Perm α)⁻¹ c; rwa [inv_inv] at this
    rw [e1, ← pd_conj (g : Equiv.Perm α) ((a : Equiv.Perm α) * ((g : Equiv.Perm α)⁻¹ * c * (g : Equiv.Perm α)))] at this
    rw [this]
    simp [mul_assoc]
  have : IsSimpleGroup (alternatingGroup α) := by
    apply alternatingGroup.isSimpleGroup
    rw [Nat.card_eq_fintype_card]; exact hn
  rcases hN.eq_bot_or_eq_top with hb | ht
  · have : (⟨h, Equiv.Perm.mem_alternatingGroup.2 hh⟩ : alternatingGroup α) ∈ H := hp
    rw [hb, Subgroup.mem_bot] at this
    exact congrArg Subtype.val this
  · exfalso
    have hs : Equiv.Perm.sign (c1 * c0⁻¹) = 1 := by rw [sgn_mul, Equiv.Perm.sign_inv, h0, h1]; simp
    have : (⟨c1 * c0⁻¹, Equiv.Perm.mem_alternatingGroup.2 hs⟩ : alternatingGroup α) ∈ H := by rw [ht]; trivial
    have := (this c0 h0).1 h0'
    apply h1'
    simpa using this

/-- K-form maps, as equivalences, preserve all distances. -/
lemma Kf.equiv {κ : Equiv.Perm α → Equiv.Perm α} (h : Kf κ) :
    ∃ e : Equiv.Perm α ≃ Equiv.Perm α, (∀ x, e x = κ x) ∧ ∀ x y, pd (e x) (e y) = pd x y := by
  obtain ⟨g, h, hk | hk⟩ := h
  · refine ⟨(Equiv.mulLeft g).trans (Equiv.mulRight h), fun x => (hk x).symm, fun x y => ?_⟩
    change pd (g * x * h) (g * y * h) = _
    rw [pd_mul_right, pd_mul_left]
  · refine ⟨((Equiv.inv _).trans (Equiv.mulLeft g)).trans (Equiv.mulRight h), fun x => (hk x).symm, fun x y => ?_⟩
    change pd (g * x⁻¹ * h) (g * y⁻¹ * h) = _
    rw [pd_mul_right, pd_mul_left, pd_inv]

lemma finish3 (hn : 5 ≤ Fintype.card α) (r : ℕ) (c0 c1 : Equiv.Perm α)
    (h0 : Equiv.Perm.sign c0 = -1) (h0' : pd 1 c0 = r) (h1 : Equiv.Perm.sign c1 = -1) (h1' : pd 1 c1 ≠ r)
    (φ : Equiv.Perm α ≃ Equiv.Perm α) (h3 : ∀ x y, pd x y = 3 ↔ pd (φ x) (φ y) = 3)
    (hr : ∀ x y, pd x y = r ↔ pd (φ x) (φ y) = r) : Kf φ := by
  obtain ⟨κ, hκ, hk⟩ := struct3 hn φ h3 1
  obtain ⟨e, he, hd⟩ := hκ.equiv
  have id1 : ∀ x, Equiv.Perm.sign x = 1 → e.symm (φ x) = x := by
    intro x hx
    rw [Equiv.symm_apply_eq, he, hk x (by rw [hx, Equiv.Perm.sign_one])]
  have hr' : ∀ x y, pd x y = r ↔ pd (e.symm (φ x)) (e.symm (φ y)) = r := by
    intro x y
    rw [hr x y, ← hd (e.symm (φ x)), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have id2 : ∀ y, e.symm (φ y) = y := by
    intro y
    rcases Int.units_eq_one_or (Equiv.Perm.sign y) with hy | hy
    · exact id1 y hy
    set z := e.symm (φ y) with hz
    have hzs : Equiv.Perm.sign z = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign z) with h | h
      · have h2 := id1 z h
        have : z = y := by
          have h3 : e.symm (φ z) = e.symm (φ y) := h2.trans hz
          exact φ.injective (e.symm.injective h3)
        rw [this, hy] at h; exact absurd h (by decide)
      · exact h
    have hp := no_period hn r c0 c1 h0 h0' h1 h1' (z⁻¹ * y) (by rw [sgn_mul, Equiv.Perm.sign_inv, hzs, hy]; simp) (by
      intro c hc
      have e1 : Equiv.Perm.sign (y * c) = 1 := by rw [sgn_mul, hy, hc]; simp
      have := hr' y (y * c)
      rw [id1 _ e1, ← hz, pd_eq_one y, pd_eq_one z, inv_mul_cancel_left, ← mul_assoc] at this
      exact this)
    exact (inv_mul_eq_one.1 hp)
  obtain ⟨g, h, hk⟩ := hκ
  refine ⟨g, h, ?_⟩
  have : ∀ x, φ x = κ x := fun x => by rw [← he, ← Equiv.symm_apply_eq]; exact id2 x
  rcases hk with hk | hk
  · exact Or.inl fun x => by rw [this, hk]
  · exact Or.inr fun x => by rw [this, hk]

lemma odd4 (hn : 5 ≤ Fintype.card α) : ∃ c : Equiv.Perm α, Equiv.Perm.sign c = -1 ∧ pd 1 c = 4 := by
  have : 0 < Fintype.card α := by omega
  obtain ⟨a⟩ := Fintype.card_pos_iff.1 this
  obtain ⟨b, b1, -⟩ := exists_not_mem_of hn a a a a
  obtain ⟨c, c1, c2, -⟩ := exists_not_mem_of hn a b b b
  obtain ⟨d, d1, d2, d3, -⟩ := exists_not_mem_of hn a b c c
  have hnd : [a, b, c, d].Nodup := by simp [b1.symm, c1.symm, c2.symm, d1.symm, d2.symm, d3.symm]
  refine ⟨[a, b, c, d].formPerm, ?_, ?_⟩
  · simp only [List.formPerm_cons_cons, List.formPerm_singleton, sgn_mul, mul_one, Equiv.Perm.sign_swap b1.symm,
      Equiv.Perm.sign_swap c2.symm, Equiv.Perm.sign_swap d3.symm, Equiv.Perm.sign_one]
    decide
  · rw [pd_eq_support, List.support_formPerm_of_nodup _ hnd (by simp), List.toFinset_card_of_nodup hnd]; rfl

lemma odd5 (hn : 5 ≤ Fintype.card α) : ∃ c : Equiv.Perm α, Equiv.Perm.sign c = -1 ∧ pd 1 c = 5 := by
  have : 0 < Fintype.card α := by omega
  obtain ⟨a⟩ := Fintype.card_pos_iff.1 this
  obtain ⟨b, b1, -⟩ := exists_not_mem_of hn a a a a
  obtain ⟨c, c1, c2, -⟩ := exists_not_mem_of hn a b b b
  obtain ⟨d, d1, d2, d3, -⟩ := exists_not_mem_of hn a b c c
  obtain ⟨e, e1, e2, e3, e4⟩ := exists_not_mem_of hn a b c d
  have hnd : [c, d, e].Nodup := by simp [d3.symm, e3.symm, e4.symm]
  have hs : ([c, d, e].formPerm).support = {c, d, e} := by
    rw [List.support_formPerm_of_nodup _ hnd (by simp)]; simp
  have hdis : (Equiv.swap a b).Disjoint [c, d, e].formPerm := by
    rw [Equiv.Perm.disjoint_iff_disjoint_support, hs, Equiv.Perm.support_swap b1.symm]
    simp [c1, c2, d1, d2, e1, e2]
  refine ⟨Equiv.swap a b * [c, d, e].formPerm, ?_, ?_⟩
  · simp only [List.formPerm_cons_cons, List.formPerm_singleton, sgn_mul, mul_one, Equiv.Perm.sign_swap b1.symm,
      Equiv.Perm.sign_swap d3.symm, Equiv.Perm.sign_swap e4.symm, Equiv.Perm.sign_one]
    decide
  · rw [pd_eq_support, hdis.card_support_mul, Equiv.Perm.card_support_swap b1.symm, hs]
    rw [card_eq_three.2 ⟨c, d, e, d3.symm, e3.symm, e4.symm, rfl⟩]

lemma pd2_iff {c : Equiv.Perm α} : pd 1 c = 2 ↔ ∃ a b, a ≠ b ∧ c = Equiv.swap a b := by
  rw [pd_eq_support, Equiv.Perm.card_support_eq_two]; rfl

/-- pairs at distance 3 are the distinct pairs with at least three common neighbours at distance 2 -/
lemma pd3_via2 (y : Equiv.Perm α) :
    pd 1 y = 3 ↔ y ≠ 1 ∧ ∃ t1 t2 t3 : Equiv.Perm α, t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 ∧
      (pd 1 t1 = 2 ∧ pd t1 y = 2) ∧ (pd 1 t2 = 2 ∧ pd t2 y = 2) ∧ (pd 1 t3 = 2 ∧ pd t3 y = 2) := by
  constructor
  · intro h
    refine ⟨by rintro rfl; rw [pd_self] at h; omega, ?_⟩
    obtain ⟨a, b, d, h⟩ := pd_one_iff.1 h
    have one : ∀ a b d, C3 y a b d → pd 1 (Equiv.swap a b) = 2 ∧ pd (Equiv.swap a b) y = 2 := by
      intro a b d h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      refine ⟨pd2_iff.2 ⟨a, b, h1, rfl⟩, ?_⟩
      unfold pd
      rw [card_eq_two]
      refine ⟨b, d, h2, ?_⟩
      ext l
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      by_cases l1 : l = a
      · subst l1; rw [h4, Equiv.swap_apply_left]; simp [h1, h3]
      by_cases l2 : l = b
      · subst l2; rw [h5, Equiv.swap_apply_right]; simp [h3]
      by_cases l3 : l = d
      · subst l3; rw [h6, Equiv.swap_apply_of_ne_of_ne l1 l2]; simp [l1]
      · rw [h7 l l1 l2 l3, Equiv.swap_apply_of_ne_of_ne l1 l2]; simp [l2, l3]
    refine ⟨Equiv.swap a b, Equiv.swap b d, Equiv.swap d a, ?_, ?_, ?_, one a b d h, one b d a h.rot, one d a b h.rot.rot⟩ <;>
      intro he
    · have := congrArg (fun p => p a) he
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h.1 h.2.2.1] at this; exact h.1 this.symm
    · have := congrArg (fun p => p a) he
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at this; exact h.2.1 this
    · have := congrArg (fun p => p b) he
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h.2.1 h.1.symm] at this; exact h.2.1 this.symm
  · rintro ⟨hy, t1, t2, t3, n12, n13, n23, ⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩
    obtain ⟨p, q, hpq, rfl⟩ := pd2_iff.1 a1
    have a3 := a2
    rw [pd_eq_one] at a2
    obtain ⟨r, s, hrs, h⟩ := pd2_iff.1 a2
    have hy' : y = Equiv.swap p q * Equiv.swap r s := by rw [← h]; simp
    by_cases hd : r ≠ p ∧ r ≠ q ∧ s ≠ p ∧ s ≠ q
    · exfalso
      obtain ⟨d1, d2, d3, d4⟩ := hd
      have yp : y p = q := by rw [hy', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne d1.symm d3.symm, Equiv.swap_apply_left]
      have yq : y q = p := by rw [hy', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne d2.symm d4.symm, Equiv.swap_apply_right]
      have yr : y r = s := by rw [hy', Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne d3 d4]
      have ys : y s = r := by rw [hy', Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne d1 d2]
      have only : ∀ t, pd 1 t = 2 → pd t y = 2 → t = Equiv.swap p q ∨ t = Equiv.swap r s := by
        intro t ht hty
        obtain ⟨u, v, huv, rfl⟩ := pd2_iff.1 ht
        have key : ∀ l m : α, l ≠ m → Equiv.swap u v l = m → Equiv.swap u v = Equiv.swap l m := by
          intro l m hlm h
          by_cases h1 : l = u
          · rw [h1, Equiv.swap_apply_left] at h; rw [h1, h]
          by_cases h2 : l = v
          · rw [h2, Equiv.swap_apply_right] at h; rw [h2, h, Equiv.swap_comm]
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at h; exact absurd h hlm
        by_contra hh
        push Not at hh
        have sub : ({p, q, r} : Finset α) ⊆ univ.filter fun i => Equiv.swap u v i ≠ y i := by
          intro l hl
          simp only [mem_insert, mem_singleton] at hl
          simp only [mem_filter, mem_univ, true_and]
          rcases hl with rfl | rfl | rfl
          · rw [yp]; exact fun h => hh.1 (key _ _ hpq h)
          · rw [yq]; exact fun h => hh.1 ((key _ _ hpq.symm h).trans (Equiv.swap_comm _ _))
          · rw [yr]; exact fun h => hh.2 (key _ _ hrs h)
        have := card_le_card sub
        rw [card_eq_three.2 ⟨p, q, r, hpq, d1.symm, d2.symm, rfl⟩] at this
        unfold pd at hty; omega
      rcases only _ b1 b2 with h | h
      · exact n12 h.symm
      rcases only _ c1 c2 with h' | h'
      · exact n13 h'.symm
      · exact n23 (h.trans h'.symm)
    · have gen : ∀ a b d : α, a ≠ b → a ≠ d → b ≠ d → pd 1 (Equiv.swap a b * Equiv.swap a d) = 3 := by
        intro a b d x y z
        rw [pd_eq_support]
        exact (Equiv.Perm.isThreeCycle_swap_mul_swap_same x y z).card_support
      by_cases e1 : r = p
      · subst e1
        by_cases e2 : s = q
        · subst e2; exact absurd (by rw [hy']; simp) hy
        rw [hy']; exact gen _ _ _ hpq hrs (Ne.symm e2)
      by_cases e2 : r = q
      · subst e2
        by_cases e3 : s = p
        · subst e3; exact absurd (by rw [hy', Equiv.swap_comm]; simp) hy
        rw [hy', Equiv.swap_comm p]; exact gen _ _ _ hpq.symm hrs (Ne.symm e3)
      by_cases e3 : s = p
      · subst e3
        rw [hy', Equiv.swap_comm r]; exact gen _ _ _ hpq hrs.symm (Ne.symm e2)
      by_cases e4 : s = q
      · subst e4
        rw [hy', Equiv.swap_comm r, Equiv.swap_comm p]; exact gen _ _ _ hpq.symm hrs.symm (Ne.symm e1)
      exact absurd ⟨e1, e2, e3, e4⟩ hd

/-- (Ganesan) Automorphisms of the transposition graph, `n ≥ 5`. -/
theorem struct2 (hn : 5 ≤ Fintype.card α) (φ : Equiv.Perm α ≃ Equiv.Perm α)
    (hφ : ∀ x y, pd x y = 2 ↔ pd (φ x) (φ y) = 2) : Kf φ := by
  have char : ∀ x y : Equiv.Perm α, pd x y = 3 ↔ y ≠ x ∧ ∃ t1 t2 t3 : Equiv.Perm α, t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 ∧
      (pd x t1 = 2 ∧ pd t1 y = 2) ∧ (pd x t2 = 2 ∧ pd t2 y = 2) ∧ (pd x t3 = 2 ∧ pd t3 y = 2) := by
    intro x y
    rw [pd_eq_one x y, pd3_via2]
    refine and_congr (by rw [Ne, inv_mul_eq_one]; exact ne_comm) ⟨?_, ?_⟩
    · rintro ⟨t1, t2, t3, a, b, c, ⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩⟩
      refine ⟨x * t1, x * t2, x * t3, by simpa using a, by simpa using b, by simpa using c, ?_⟩
      have q1 : ∀ t, pd x (x * t) = pd 1 t := fun t => by rw [pd_eq_one, inv_mul_cancel_left]
      have q2 : ∀ t, pd (x * t) y = pd t (x⁻¹ * y) := fun t => by rw [← pd_mul_left x⁻¹, inv_mul_cancel_left]
      simp only [q1, q2]
      exact ⟨⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩⟩
    · rintro ⟨t1, t2, t3, a, b, c, ⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩⟩
      refine ⟨x⁻¹ * t1, x⁻¹ * t2, x⁻¹ * t3, by simpa using a, by simpa using b, by simpa using c, ?_⟩
      simp only [pd_mul_left, ← pd_eq_one x]
      exact ⟨⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩⟩
  obtain ⟨c1, h1, h1'⟩ := odd4 hn
  have : 0 < Fintype.card α := by omega
  obtain ⟨a⟩ := Fintype.card_pos_iff.1 this
  obtain ⟨b, b1, -⟩ := exists_not_mem_of hn a a a a
  refine finish3 hn 2 (Equiv.swap a b) c1 (Equiv.Perm.sign_swap b1.symm) (pd2_iff.2 ⟨a, b, b1.symm, rfl⟩) h1 (by omega) φ ?_ hφ
  intro x y
  rw [char x y, char (φ x) (φ y)]
  constructor
  · rintro ⟨h, t1, t2, t3, a, b, c, ⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩⟩
    exact ⟨φ.injective.ne h, φ t1, φ t2, φ t3, φ.injective.ne a, φ.injective.ne b, φ.injective.ne c,
      ⟨(hφ _ _).1 d1, (hφ _ _).1 d2⟩, ⟨(hφ _ _).1 e1, (hφ _ _).1 e2⟩, ⟨(hφ _ _).1 f1, (hφ _ _).1 f2⟩⟩
  · rintro ⟨h, t1, t2, t3, a, b, c, ⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩⟩
    refine ⟨fun h' => h (by rw [h']), φ.symm t1, φ.symm t2, φ.symm t3, φ.symm.injective.ne a, φ.symm.injective.ne b,
      φ.symm.injective.ne c, ?_⟩
    have q1 : ∀ v, pd (φ x) v = 2 → pd x (φ.symm v) = 2 := fun v h => (hφ _ _).2 (by simpa using h)
    have q2 : ∀ v, pd v (φ y) = 2 → pd (φ.symm v) y = 2 := fun v h => (hφ _ _).2 (by simpa using h)
    exact ⟨⟨q1 _ d1, q2 _ d2⟩, ⟨q1 _ e1, q2 _ e2⟩, ⟨q1 _ f1, q2 _ f2⟩⟩
end S2
end Swarm
