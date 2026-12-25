import Mathlib
set_option linter.unusedSectionVars false
namespace Swarm

/-- three points at positions `x a, x b, x c` on a circle are met in this order clockwise -/
def Cyc {V : Type*} (x : V → ℕ) (a b c : V) : Prop :=
  (x a < x b ∧ x b < x c) ∨ (x b < x c ∧ x c < x a) ∨ (x c < x a ∧ x a < x b)

/-- the chords `pq` and `rs` cross -/
def Cross {V : Type*} (x : V → ℕ) (p q r s : V) : Prop :=
  (Cyc x p r q ∧ Cyc x q s p) ∨ (Cyc x p s q ∧ Cyc x q r p)

/-- triangulation -/
structure IsTri {V : Type*} (x : V → ℕ) (E : V → V → Prop) : Prop where
  symm : ∀ p q, E p q → E q p
  irrefl : ∀ p, ¬ E p p
  noncross : ∀ p q r s, E p q → E r s → ¬ Cross x p q r s
  maximal : ∀ p q, p ≠ q → (∀ r s, E r s → ¬ Cross x p q r s) → E p q

section core
variable {V : Type*} [Finite V] {x : V → ℕ} {E T T' t t' : V → V → Prop}

/-- half-open clockwise interval `[a, b)` -/
def Ico' (x : V → ℕ) (a b u : V) : Prop := x u = x a ∨ Cyc x a u b

/-- `T` has a chord from `[p,q)` to `[r,s)` -/
def Wit (x : V → ℕ) (T : V → V → Prop) (p q r s : V) : Prop :=
  ∃ u v, T u v ∧ Ico' x p q u ∧ Ico' x r s v

/-- `p q r s` are met in this order clockwise -/
def Quad (x : V → ℕ) (p q r s : V) : Prop := Cyc x p q r ∧ Cyc x r s p

lemma cross_lin {p q r s : V} (h : Cross x p q r s) :
    (x p < x r ∧ x r < x q ∧ x q < x s) ∨ (x p < x s ∧ x s < x q ∧ x q < x r) ∨
    (x q < x r ∧ x r < x p ∧ x p < x s) ∨ (x q < x s ∧ x s < x p ∧ x p < x r) ∨
    (x r < x p ∧ x p < x s ∧ x s < x q) ∨ (x r < x q ∧ x q < x s ∧ x s < x p) ∨
    (x s < x p ∧ x p < x r ∧ x r < x q) ∨ (x s < x q ∧ x q < x r ∧ x r < x p) := by
  rcases h with ⟨h1 | h1 | h1, h2 | h2 | h2⟩ | ⟨h1 | h1 | h1, h2 | h2 | h2⟩ <;> omega

lemma cross_of {p q r s : V}
    (h : (x p < x r ∧ x r < x q ∧ x q < x s) ∨ (x p < x s ∧ x s < x q ∧ x q < x r) ∨
    (x q < x r ∧ x r < x p ∧ x p < x s) ∨ (x q < x s ∧ x s < x p ∧ x p < x r) ∨
    (x r < x p ∧ x p < x s ∧ x s < x q) ∨ (x r < x q ∧ x q < x s ∧ x s < x p) ∨
    (x s < x p ∧ x p < x r ∧ x r < x q) ∨ (x s < x q ∧ x q < x r ∧ x r < x p)) :
    Cross x p q r s := by
  unfold Cross Cyc
  rcases h with h | h | h | h | h | h | h | h <;> simp [h, h.1.trans h.2.1, h.2.1.trans h.2.2]

lemma nc (hE : IsTri x E) {p q r s : V} (h1 : E p q) (h2 : E r s) :
    ¬ (x p < x r ∧ x r < x q ∧ x q < x s) ∧ ¬ (x p < x s ∧ x s < x q ∧ x q < x r) ∧
    ¬ (x q < x r ∧ x r < x p ∧ x p < x s) ∧ ¬ (x q < x s ∧ x s < x p ∧ x p < x r) ∧
    ¬ (x r < x p ∧ x p < x s ∧ x s < x q) ∧ ¬ (x r < x q ∧ x q < x s ∧ x s < x p) ∧
    ¬ (x s < x p ∧ x p < x r ∧ x r < x q) ∧ ¬ (x s < x q ∧ x q < x r ∧ x r < x p) := by
  have := mt cross_of (hE.noncross _ _ _ _ h1 h2)
  simpa only [not_or] using this

lemma cyc_congr {x' : V → ℕ} (h : ∀ a b c, Cyc x' a b c ↔ Cyc x a b c) (hT : IsTri x E) :
    IsTri x' E :=
  ⟨hT.symm, hT.irrefl, fun p q r s h1 h2 => by
    have := hT.noncross p q r s h1 h2; simpa [Cross, h] using this,
   fun p q h0 h1 => hT.maximal p q h0 (by simpa [Cross, h] using h1)⟩

/-- the position function can be rotated so that `p` comes first -/
lemma rebase (x : V → ℕ) (hx : Function.Injective x) (p : V) : ∃ x' : V → ℕ, Function.Injective x' ∧
    (∀ a b c, Cyc x' a b c ↔ Cyc x a b c) ∧ ∀ u, x' p ≤ x' u := by
  obtain ⟨K, hK⟩ : ∃ K, ∀ u, x u < K := by
    obtain ⟨K, hK⟩ := (Set.finite_range x).bddAbove
    exact ⟨K + 1, fun u => Nat.lt_succ_of_le (hK ⟨u, rfl⟩)⟩
  refine ⟨fun u => if x p ≤ x u then x u else x u + K, ?_, ?_, ?_⟩
  · intro a b h
    apply hx
    have := hK a; have := hK b
    simp only at h
    split_ifs at h <;> omega
  · intro a b c
    have := hK a; have := hK b; have := hK c
    unfold Cyc
    simp only
    split_ifs <;> omega
  · intro u
    have := hK p
    simp only
    split_ifs <;> omega

lemma ico_congr {x' : V → ℕ} (hx : Function.Injective x) (hx' : Function.Injective x')
    (h : ∀ a b c, Cyc x' a b c ↔ Cyc x a b c) (a b u : V) : Ico' x' a b u ↔ Ico' x a b u := by
  simp only [Ico', h, hx.eq_iff, hx'.eq_iff]

lemma apex (hx : Function.Injective x) (hE : IsTri x E) {u v z : V} (h : E u v) (hz : Cyc x u v z) :
    ∃ w, Cyc x u v w ∧ E u w ∧ E v w := by
  obtain ⟨x', hx', hc, hm⟩ := rebase x hx u
  have hE' := cyc_congr hc hE
  rw [← hc] at hz
  simp only [← hc]
  clear hE hc hx
  have : Fintype V := Fintype.ofFinite V
  classical
  have hzv : x' v < x' z := by have := hm z; have := hm v; unfold Cyc at hz; omega
  have huv : x' u < x' v := by
    refine lt_of_le_of_ne (hm v) fun h' => ?_
    rw [hx' h'] at h; exact hE'.irrefl _ h
  have hne : (Finset.univ.filter fun w => x' v < x' w ∧ E u w).Nonempty := by
    obtain ⟨m, -, hmax⟩ := Finset.exists_max_image Finset.univ x' ⟨u, Finset.mem_univ u⟩
    have hz' := hmax z (Finset.mem_univ z)
    refine ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega, ?_⟩⟩
    refine hE'.maximal u m (fun h' => ?_) fun r s hrs hcr => ?_
    · rw [← h'] at hz'; omega
    · have := hm r; have := hm s
      have := hmax r (Finset.mem_univ r); have := hmax s (Finset.mem_univ s)
      have := cross_lin hcr; omega
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image _ x' hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw hmin
  refine ⟨w, by unfold Cyc; omega, hw.2, ?_⟩
  refine hE'.maximal v w (fun h' => ?_) fun r s hrs hcr => ?_
  · rw [h'] at hw; omega
  have h1 := nc hE' h hrs
  have h2 := nc hE' hw.2 hrs
  have hcr := cross_lin hcr
  have := hm r; have := hm s
  have key : (r = u ∧ x' v < x' s ∧ x' s < x' w) ∨ (s = u ∧ x' v < x' r ∧ x' r < x' w) := by
    have h3 : (x' r = x' u ∧ x' v < x' s ∧ x' s < x' w) ∨
        (x' s = x' u ∧ x' v < x' r ∧ x' r < x' w) := by
      rcases hcr with hcr | hcr | hcr | hcr | hcr | hcr | hcr | hcr <;> omega
    rcases h3 with h3 | h3
    · exact Or.inl ⟨hx' h3.1, h3.2⟩
    · exact Or.inr ⟨hx' h3.1, h3.2⟩
  rcases key with ⟨rfl, h3, h4⟩ | ⟨rfl, h3, h4⟩
  · have := hmin s ⟨h3, hrs⟩; omega
  · have := hmin r ⟨h3, hE'.symm _ _ hrs⟩; omega

/-- linear form of the four intervals of a quadrilateral, after a rotation of the positions -/
lemma quad_lin (hx : Function.Injective x) {p q r s : V} (hQ : Quad x p q r s) :
    ∃ x' : V → ℕ, Function.Injective x' ∧ (∀ a b c, Cyc x' a b c ↔ Cyc x a b c) ∧
    (∀ u, x' p ≤ x' u) ∧ (x' p < x' q ∧ x' q < x' r ∧ x' r < x' s) ∧
    (∀ u, Ico' x p q u ↔ x' u < x' q) ∧ (∀ u, Ico' x q r u ↔ x' q ≤ x' u ∧ x' u < x' r) ∧
    (∀ u, Ico' x r s u ↔ x' r ≤ x' u ∧ x' u < x' s) ∧ (∀ u, Ico' x s p u ↔ x' s ≤ x' u) := by
  obtain ⟨x', hx', hc, hm⟩ := rebase x hx p
  have hq := hm q; have hr := hm r; have hs := hm s
  have h : x' p < x' q ∧ x' q < x' r ∧ x' r < x' s := by
    have h1 := (hc _ _ _).2 hQ.1
    have h2 := (hc _ _ _).2 hQ.2
    unfold Cyc at h1 h2; omega
  refine ⟨x', hx', hc, hm, h, ?_, ?_, ?_, ?_⟩ <;> intro u <;> have := hm u <;>
    rw [← ico_congr hx hx' hc] <;> unfold Ico' Cyc <;> omega

lemma coherent (hx : Function.Injective x) (hE : IsTri x E) {p q r s : V} (hQ : Quad x p q r s)
    (h1 : Wit x E p q r s) (h2 : Wit x E q r s p) : False := by
  obtain ⟨x', hx', hc, hm, hl, l1, l2, l3, l4⟩ := quad_lin hx hQ
  obtain ⟨u, v, h, hu, hv⟩ := h1
  obtain ⟨u', v', h', hu', hv'⟩ := h2
  rw [l1] at hu; rw [l3] at hv; rw [l2] at hu'; rw [l4] at hv'
  have := nc (cyc_congr hc hE) h h'
  omega

lemma exists_wit (hx : Function.Injective x) (hE : IsTri x E) {p q r s : V} (hQ : Quad x p q r s) :
    Wit x E p q r s ∨ Wit x E q r s p := by
  obtain ⟨x', hx', hc, hm⟩ := rebase x hx p
  have hE' := cyc_congr hc hE
  simp only [Wit, ← ico_congr hx hx' hc]
  simp only [Quad, ← hc] at hQ
  clear hE hc hx
  have : Fintype V := Fintype.ofFinite V
  classical
  have hq := hm q; have hr := hm r; have hs := hm s
  have hQ' : x' p < x' q ∧ x' q < x' r ∧ x' r < x' s := by unfold Cyc at hQ; omega
  have hne : (Finset.univ.filter fun e : V × V => E e.1 e.2 ∧ x' e.1 < x' q ∧ x' q ≤ x' e.2 ∧
      x' e.2 < x' r).Nonempty := by
    obtain ⟨m, hm1, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun w => x' w < x' q) x'
      ⟨p, by simpa using hQ'.1⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm1 hmax
    refine ⟨(m, q), ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hE'.maximal _ _ (fun h' => ?_) fun a b hab hcr => ?_, hm1, le_refl _, hQ'.2.1⟩
    · rw [h'] at hm1; omega
    · have h1 := hmax a; have h2 := hmax b
      have := cross_lin hcr; omega
  obtain ⟨⟨u, v⟩, hw, hmax⟩ := Finset.exists_max_image _ (fun e : V × V => (x' e.2 : ℤ) - x' e.1) hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.forall] at hw hmax
  obtain ⟨w, hw1, hw2, hw3⟩ := apex hx' hE' (z := s) hw.1 (by unfold Cyc; omega)
  have hwm := hm w
  by_cases c1 : x' w < x' q
  · have := hmax w v ⟨hE'.symm _ _ hw3, c1, hw.2.2⟩
    unfold Cyc at hw1; omega
  by_cases c2 : x' w < x' r
  · have := hmax u w ⟨hw2, hw.2.1, by omega, c2⟩
    unfold Cyc at hw1; omega
  have := hm u
  by_cases c3 : x' w < x' s
  · exact Or.inl ⟨u, w, hw2, by unfold Ico' Cyc; omega, by unfold Ico' Cyc; omega⟩
  · exact Or.inr ⟨v, w, hw3, by unfold Ico' Cyc; omega, by unfold Ico' Cyc; omega⟩

/-- descent step for the uniqueness of the source -/
lemma descent (hx : Function.Injective x) (ht : IsTri x t) (hT : IsTri x T)
    (H : ∀ p q r s, Quad x p q r s → t p q → t q r → t r s → t s p → t p r → Wit x T p q r s)
    {p q r u v : V} (hc : Cyc x p q r) (h1 : t p q) (h2 : t q r) (h3 : t r p) (huv : T u v)
    (hu : Cyc x p u q) (hv : Ico' x r p v) : False := by
  obtain ⟨x', hx', hc', hm⟩ := rebase x hx p
  have ht' := cyc_congr hc' ht
  have hT' := cyc_congr hc' hT
  simp only [Quad, Wit, ← ico_congr hx hx' hc', ← hc'] at *
  clear ht hT hc' hx
  induction hn : x' q using Nat.strong_induction_on generalizing q r u v with
  | _ n ih =>
    subst hn
    have lin : ∀ b c, Cyc x' p b c ↔ x' p < x' b ∧ x' b < x' c := fun b c => by
      have := hm b; have := hm c; unfold Cyc; omega
    have hu1 := (lin _ _).1 hu
    have hc1 := (lin _ _).1 hc
    have hv1 : x' r ≤ x' v := by
      have := hm v; unfold Ico' Cyc at hv; omega
    obtain ⟨w, hw1, hw2, hw3⟩ := apex hx' ht' (z := u) (ht'.symm _ _ h1)
      (by unfold Cyc; omega)
    have hw : x' p < x' w ∧ x' w < x' q := by
      have := hm w; unfold Cyc at hw1; omega
    obtain ⟨u', v', h', hu', hv'⟩ := H p w q r ⟨by unfold Cyc; omega, by unfold Cyc; omega⟩ hw3
      (ht'.symm _ _ hw2) h2 h3 h1
    have hu2 : x' u' < x' w := by
      have := hm u'; unfold Ico' Cyc at hu'; omega
    have hv2 : x' q ≤ x' v' ∧ x' v' < x' r := by
      have := hm v'; unfold Ico' Cyc at hv'; omega
    have hcr := nc hT' huv h'
    have := hm u'
    refine ih (x' w) hw.2 hw3 (ht'.symm _ _ hw2) (ht'.symm _ _ h1) h' ((lin _ _).2 hw)
      ((lin _ _).2 ⟨by omega, hu2⟩) ?_ rfl
    unfold Ico' Cyc; omega

lemma tri_eq (ht : IsTri x t) (hT : IsTri x T) (h : ∀ p q, t p q → T p q) : t = T := by
  funext p q
  refine propext ⟨h p q, fun h' => ?_⟩
  refine ht.maximal p q (fun e => hT.irrefl q (e ▸ h')) fun r s hrs => hT.noncross _ _ _ _ h' (h _ _ hrs)

/-- uniqueness of the source -/
lemma source_unique (hx : Function.Injective x) (ht : IsTri x t) (hT : IsTri x T)
    (H : ∀ p q r s, Quad x p q r s → t p q → t q r → t r s → t s p → t p r → Wit x T p q r s) :
    t = T := by
  refine tri_eq ht hT fun p r hpr => ?_
  have hne : p ≠ r := fun e => ht.irrefl r (e ▸ hpr)
  by_cases h1 : ∃ z, Cyc x p r z
  · by_cases h2 : ∃ z, Cyc x r p z
    · obtain ⟨z, hz⟩ := h1
      obtain ⟨z', hz'⟩ := h2
      obtain ⟨s, hs1, hs2, hs3⟩ := apex hx ht hpr hz
      obtain ⟨q, hq1, hq2, hq3⟩ := apex hx ht (ht.symm _ _ hpr) hz'
      obtain ⟨u, v, h, hu, hv⟩ := H p q r s (by unfold Quad Cyc at *; omega) hq3
        (ht.symm _ _ hq2) hs3 (ht.symm _ _ hs2) hpr
      have hup : x u = x p := by
        by_contra hc
        refine descent hx ht hT H (p := p) (q := q) (r := r) (u := u) (v := v) ?_ hq3
          (ht.symm _ _ hq2) (ht.symm _ _ hpr) h ?_ ?_ <;> unfold Ico' Cyc at * <;> omega
      have hvr : x v = x r := by
        by_contra hc
        refine descent hx ht hT H (p := r) (q := s) (r := p) (u := v) (v := u) ?_ hs3
          (ht.symm _ _ hs2) hpr (hT.symm _ _ h) ?_ ?_ <;> unfold Ico' Cyc at * <;> omega
      rwa [hx hup, hx hvr] at h
    · refine hT.maximal _ _ hne fun a b _ hcr => h2 ?_
      rcases hcr with hcr | hcr
      · exact ⟨a, by have := hcr.1; unfold Cyc at *; omega⟩
      · exact ⟨b, by have := hcr.1; unfold Cyc at *; omega⟩
  · refine hT.maximal _ _ hne fun a b _ hcr => h1 ?_
    rcases hcr with hcr | hcr
    · exact ⟨b, by have := hcr.2; unfold Cyc at *; omega⟩
    · exact ⟨a, by have := hcr.2; unfold Cyc at *; omega⟩

/-- equality of unordered pairs -/
def Same (a b c d : V) : Prop := (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- `t'` arises from `t` by replacing the diagonal `pr` of the quadrilateral `pqrs` by `qs` -/
structure Flip (x : V → ℕ) (t t' : V → V → Prop) (p q r s : V) : Prop where
  quad : Quad x p q r s
  pq : t p q
  qr : t q r
  rs : t r s
  sp : t s p
  pr : t p r
  qs : t' q s
  other : ∀ u v, ¬ Same u v p r → ¬ Same u v q s → (t u v ↔ t' u v)

lemma quad_rot {p q r s : V} (h : Quad x p q r s) : Quad x q r s p := by
  unfold Quad Cyc at *; omega

lemma quad_ne {p q r s : V} (h : Quad x p q r s) : p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> unfold Quad Cyc at h <;> omega

lemma Flip.sides {p q r s : V} (h : Flip x t t' p q r s) : t' p q ∧ t' q r ∧ t' r s ∧ t' s p := by
  have := quad_ne h.quad
  refine ⟨(h.other _ _ ?_ ?_).1 h.pq, (h.other _ _ ?_ ?_).1 h.qr, (h.other _ _ ?_ ?_).1 h.rs,
    (h.other _ _ ?_ ?_).1 h.sp⟩ <;> unfold Same <;> grind

lemma Flip.reverse (ht : IsTri x t) {p q r s : V} (h : Flip x t t' p q r s) :
    Flip x t' t q r s p := by
  obtain ⟨h1, h2, h3, h4⟩ := h.sides
  refine ⟨quad_rot h.quad, h2, h3, h4, h1, h.qs, ht.symm _ _ h.pr, fun u v h5 h6 => ?_⟩
  refine (h.other u v (fun h7 => h6 ?_) h5).symm
  unfold Same at *; tauto

lemma quad_cross {p q r s : V} (h : Quad x p q r s) : Cross x p r q s := by
  have h2 := quad_rot h
  have h3 := quad_rot h2
  refine Or.inl ⟨h.1, ?_⟩
  exact h.2

lemma Flip.not_pr (ht' : IsTri x t') {p q r s : V} (h : Flip x t t' p q r s) : ¬ t' p r :=
  fun h' => ht'.noncross _ _ _ _ h' h.qs (quad_cross h.quad)

lemma cross_swap {a b c d : V} (h : Cross x a b c d) : Cross x a b d c := h.symm

lemma cross_symm {a b c d : V} (h : Cross x a b c d) : Cross x c d a b := by
  apply cross_of
  rcases cross_lin h with h | h | h | h | h | h | h | h <;> simp only [h, true_and, and_true, true_or, or_true, and_self]

lemma lin1 {p q r s a b : ℕ} (hl : p < q ∧ q < r ∧ r < s) (hb : p ≤ b) (ha : q < a ∧ a < s)
    (hb' : b < q ∨ s < b) (c1 : ¬ (b < q ∧ q < a ∧ a < r)) (c2 : ¬ (q < a ∧ a < r ∧ r < b))
    (c3 : ¬ (b < r ∧ r < a ∧ a < s)) (c4 : ¬ (r < a ∧ a < s ∧ s < b))
    (c5 : ¬ (p < b ∧ b < q ∧ q < a)) (c6 : ¬ (p < a ∧ a < s ∧ s < b)) : a = r ∧ b = p := by
  omega

/-- a chord crossing a diagonal of a quadrilateral but no side is the other diagonal -/
lemma cross_only (hx : Function.Injective x) {p q r s : V} (hQ : Quad x p q r s) {a b : V}
    (h : Cross x a b q s) (h6 : ¬ Cross x p q a b) (h7 : ¬ Cross x q r a b)
    (h8 : ¬ Cross x r s a b) (h9 : ¬ Cross x s p a b) : Same a b p r := by
  obtain ⟨x', hx', hc, hm, hl, -⟩ := quad_lin hx hQ
  have hcr : ∀ a b c d, Cross x a b c d ↔ Cross x' a b c d := by
    intro a b c d; simp only [Cross, hc]
  rw [hcr] at *
  have key : ∀ a b, ¬ Cross x' p q a b → ¬ Cross x' q r a b → ¬ Cross x' r s a b →
      ¬ Cross x' s p a b → (x' q < x' a ∧ x' a < x' s) → (x' b < x' q ∨ x' s < x' b) →
      a = r ∧ b = p := by
    intro a b h6 h7 h8 h9 h1 h2
    have n1 := mt cross_of h6; have n2 := mt cross_of h7
    have n3 := mt cross_of h8; have n4 := mt cross_of h9
    simp only [not_or] at n1 n2 n3 n4
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := n1
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := n2
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := n3
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := n4
    have := lin1 hl (hm b) h1 h2 (fun h => by tauto) (fun h => by tauto) (fun h => by tauto)
      (fun h => by tauto) (fun h => by tauto) (fun h => by tauto)
    exact ⟨hx' this.1, hx' this.2⟩
  have h := cross_lin h
  by_cases h1 : x' q < x' a ∧ x' a < x' s
  · exact Or.inr (key a b h6 h7 h8 h9 h1 (by clear h6 h7 h8 h9 key; omega))
  · have := key b a (mt cross_swap h6) (mt cross_swap h7) (mt cross_swap h8) (mt cross_swap h9)
      (by clear h6 h7 h8 h9 key; omega) (by clear h6 h7 h8 h9 key; omega)
    exact Or.inl ⟨this.2, this.1⟩

/-- every inner diagonal can be flipped -/
lemma flip_exists (hx : Function.Injective x) (ht : IsTri x t) {p q r s : V} (hQ : Quad x p q r s)
    (h1 : t p q) (h2 : t q r) (h3 : t r s) (h4 : t s p) (h5 : t p r) :
    ∃ t', IsTri x t' ∧ Flip x t t' p q r s := by
  have hne := quad_ne hQ
  have csymm : ∀ a b c d, Cross x a b c d → Cross x c d a b := fun a b c d => cross_symm
  have cswap : ∀ a b c d, Cross x a b c d → Cross x a b d c := fun a b c d => cross_swap
  have cswap' : ∀ a b c d, Cross x a b c d → Cross x b a c d := fun a b c d h =>
    cross_symm (cross_swap (cross_symm h))
  have cself : ∀ a b, ¬ Cross x a b a b := by
    intro a b h; have := cross_lin h; omega
  have good : ∀ a b, t a b → ¬ Same a b p r → ¬ Cross x a b q s := fun a b hab hns hcr =>
    hns (cross_only hx hQ hcr (ht.noncross _ _ _ _ h1 hab) (ht.noncross _ _ _ _ h2 hab)
      (ht.noncross _ _ _ _ h3 hab) (ht.noncross _ _ _ _ h4 hab))
  have hsym : ∀ a b c d : V, Same a b c d → Same b a c d := by unfold Same; tauto
  refine ⟨fun u v => (t u v ∧ ¬ Same u v p r) ∨ Same u v q s, ⟨?_, ?_, ?_, ?_⟩,
    ⟨hQ, h1, h2, h3, h4, h5, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩⟩
  · rintro u v (⟨h, h'⟩ | h)
    · exact Or.inl ⟨ht.symm _ _ h, fun h'' => h' (hsym _ _ _ _ h'')⟩
    · exact Or.inr (hsym _ _ _ _ h)
  · rintro u (⟨h, h'⟩ | h)
    · exact ht.irrefl _ h
    · unfold Same at h; grind
  · rintro a b c d (⟨h, h'⟩ | h) (⟨g, g'⟩ | g)
    · exact ht.noncross _ _ _ _ h g
    · rcases g with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact good _ _ h h'
      · exact fun hc => good _ _ h h' (cswap _ _ _ _ hc)
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact fun hc => good _ _ g g' (csymm _ _ _ _ hc)
      · exact fun hc => good _ _ g g' (cswap _ _ _ _ (csymm _ _ _ _ hc))
    · intro hc
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases g with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        have := cross_lin hc <;> omega
  · intro a b hab H
    by_cases hs : Same a b q s
    · exact Or.inr hs
    left
    have side : ∀ c d, t c d → ¬ Same c d p r → ¬ Cross x a b c d := fun c d h h' =>
      H c d (Or.inl ⟨h, h'⟩)
    have key : ¬ Cross x a b p r := by
      intro hc
      apply hs
      -- the pair `a b` crosses `pr` and no side, so it is `q s`
      have hQ2 := quad_rot hQ
      have s1 := side _ _ h1 (by unfold Same; grind)
      have s2 := side _ _ h2 (by unfold Same; grind)
      have s3 := side _ _ h3 (by unfold Same; grind)
      have s4 := side _ _ h4 (by unfold Same; grind)
      exact cross_only hx hQ2 (cswap _ _ _ _ hc) (fun h => s2 (csymm _ _ _ _ h))
        (fun h => s3 (csymm _ _ _ _ h)) (fun h => s4 (csymm _ _ _ _ h))
        (fun h => s1 (csymm _ _ _ _ h))
    have hns : ¬ Same a b p r := by
      intro h
      have hc := H q s (Or.inr (Or.inl ⟨rfl, rfl⟩))
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hc (quad_cross hQ)
      · exact hc (cswap' _ _ _ _ (quad_cross hQ))
    refine ⟨ht.maximal _ _ hab fun c d h => ?_, hns⟩
    by_cases h' : Same c d p r
    · rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact key
      · exact fun hc => key (cswap _ _ _ _ hc)
    · exact side _ _ h h'
  · intro u v h6 h7; tauto

/-- half-open clockwise interval `(a, b]` -/
def Ioc' (x : V → ℕ) (a b u : V) : Prop := x u = x b ∨ Cyc x a u b

/-- `t` has a chord from `(p,q]` to `(r,s]` -/
def Wit' (x : V → ℕ) (T : V → V → Prop) (p q r s : V) : Prop :=
  ∃ u v, T u v ∧ Ioc' x p q u ∧ Ioc' x r s v

/-- the reversed position function -/
lemma mirror (x : V → ℕ) (hx : Function.Injective x) : ∃ x' : V → ℕ, Function.Injective x' ∧
    (∀ a b c, Cyc x' a b c ↔ Cyc x c b a) := by
  obtain ⟨K, hK⟩ : ∃ K, ∀ u, x u < K := by
    obtain ⟨K, hK⟩ := (Set.finite_range x).bddAbove
    exact ⟨K + 1, fun u => Nat.lt_succ_of_le (hK ⟨u, rfl⟩)⟩
  refine ⟨fun u => K - x u, fun a b h => hx ?_, fun a b c => ?_⟩
  · have := hK a; have := hK b; simp only at h; omega
  · have := hK a; have := hK b; have := hK c
    unfold Cyc; simp only; omega

lemma cross_mirror {x' : V → ℕ} (h : ∀ a b c, Cyc x' a b c ↔ Cyc x c b a) (p q r s : V) :
    Cross x' p q r s ↔ Cross x p q r s := by
  simp only [Cross, h]; tauto

lemma tri_mirror {x' : V → ℕ} (h : ∀ a b c, Cyc x' a b c ↔ Cyc x c b a) (hT : IsTri x E) :
    IsTri x' E :=
  ⟨hT.symm, hT.irrefl, fun p q r s h1 h2 => by
    rw [cross_mirror h]; exact hT.noncross p q r s h1 h2,
   fun p q h0 h1 => hT.maximal p q h0 fun r s h2 => by rw [← cross_mirror h]; exact h1 r s h2⟩

lemma quad_mirror {x' : V → ℕ} (h : ∀ a b c, Cyc x' a b c ↔ Cyc x c b a) {p q r s : V}
    (hQ : Quad x p q r s) : Quad x' p s r q := by
  unfold Quad at *; rw [h, h]; unfold Cyc at *; omega

lemma wit_mirror (hx : Function.Injective x) {x' : V → ℕ} (hx' : Function.Injective x')
    (h : ∀ a b c, Cyc x' a b c ↔ Cyc x c b a) (hE : ∀ a b, E a b → E b a) {p q r s : V} :
    Wit x' E p s r q ↔ Wit' x E q r s p := by
  have e1 : ∀ a b u, Ico' x' a b u ↔ Ioc' x b a u := by
    intro a b u; simp only [Ico', Ioc', h, hx.eq_iff, hx'.eq_iff]
  unfold Wit Wit'
  simp only [e1]
  constructor
  · rintro ⟨u, v, h1, h2, h3⟩; exact ⟨v, u, hE _ _ h1, h3, h2⟩
  · rintro ⟨u, v, h1, h2, h3⟩; exact ⟨v, u, hE _ _ h1, h3, h2⟩

lemma exists_wit' (hx : Function.Injective x) (hE : IsTri x E) {p q r s : V} (hQ : Quad x p q r s) :
    Wit' x E p q r s ∨ Wit' x E q r s p := by
  obtain ⟨x', hx', h⟩ := mirror x hx
  have h2 := exists_wit hx' (tri_mirror h hE) (quad_mirror h hQ)
  rw [wit_mirror hx hx' h hE.symm] at h2
  rcases h2 with h2 | ⟨u, v, h1, h2, h3⟩
  · exact Or.inr h2
  · left
    have e1 : ∀ a b u, Ico' x' a b u ↔ Ioc' x b a u := by
      intro a b u; simp only [Ico', Ioc', h, hx.eq_iff, hx'.eq_iff]
    rw [e1] at h2 h3
    exact ⟨v, u, hE.symm _ _ h1, h3, h2⟩

lemma coherent' (hx : Function.Injective x) (hE : IsTri x E) {p q r s : V} (hQ : Quad x p q r s)
    (h1 : Wit' x E p q r s) (h2 : Wit' x E q r s p) : False := by
  obtain ⟨x', hx', h⟩ := mirror x hx
  refine coherent hx' (tri_mirror h hE) (quad_mirror h hQ) ((wit_mirror hx hx' h hE.symm).2 h2) ?_
  have e1 : ∀ a b u, Ico' x' a b u ↔ Ioc' x b a u := by
    intro a b u; simp only [Ico', Ioc', h, hx.eq_iff, hx'.eq_iff]
  obtain ⟨u, v, h1, h2, h3⟩ := h1
  exact ⟨v, u, hE.symm _ _ h1, (e1 _ _ _).2 h3, (e1 _ _ _).2 h2⟩

/-- uniqueness of the sink -/
lemma sink_unique (hx : Function.Injective x) (ht : IsTri x t) (hT : IsTri x T)
    (H : ∀ p q r s, Quad x p q r s → t p q → t q r → t r s → t s p → t p r → Wit' x T q r s p) :
    t = T := by
  obtain ⟨x', hx', h⟩ := mirror x hx
  refine source_unique hx' (tri_mirror h ht) (tri_mirror h hT) fun p q r s hQ h1 h2 h3 h4 h5 => ?_
  rw [wit_mirror hx hx' h hT.symm]
  refine H p s r q ?_ (ht.symm _ _ h4) (ht.symm _ _ h3) (ht.symm _ _ h2) (ht.symm _ _ h1) h5
  have h' : ∀ a b c, Cyc x a b c ↔ Cyc x' c b a := fun a b c => (h c b a).symm
  exact quad_mirror h' hQ

end core
section symmetric
variable {V : Type*} [Finite V] {x : V → ℕ} {T T1 t t' : V → V → Prop}

lemma key1 (hx : Function.Injective x) (hT : IsTri x T) (hT1 : IsTri x T1) (ht : IsTri x t)
    (ht' : IsTri x t') {a b c d p q r s : V} (hK : Flip x T T1 a b c d) (hQ : Flip x t t' p q r s)
    (h1 : Wit x T p q r s) (h2 : ¬ Wit x T1 p q r s) :
    Wit' x t' a b c d ∧ ¬ Wit' x t a b c d := by
  have h3 : Wit x T1 q r s p := (exists_wit hx hT1 hQ.quad).resolve_left h2
  have h4 : ¬ Wit x T q r s p := fun h => coherent hx hT hQ.quad h1 h
  suffices h : Wit' x t' a b c d ∧ Wit' x t b c d a from
    ⟨h.1, fun h' => coherent' hx ht hK.quad h' h.2⟩
  obtain ⟨u, v, huv, hu, hv⟩ := h1
  obtain ⟨u', v', huv', hu', hv'⟩ := h3
  have e1 : Same u v a c := by
    by_contra hc
    by_cases hd : Same u v b d
    · refine h2 ⟨u, v, ?_, hu, hv⟩
      rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hK.qs
      · exact hT1.symm _ _ hK.qs
    · exact h2 ⟨u, v, (hK.other _ _ hc hd).1 huv, hu, hv⟩
  have e2 : Same u' v' b d := by
    by_contra hd
    by_cases hc : Same u' v' a c
    · refine h4 ⟨u', v', ?_, hu', hv'⟩
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hK.pr
      · exact hT.symm _ _ hK.pr
    · exact h4 ⟨u', v', (hK.other _ _ hc hd).2 huv', hu', hv'⟩
  obtain ⟨x', hx', hc, hm, hl, l1, l2, l3, l4⟩ := quad_lin hx hQ.quad
  rw [l1] at hu; rw [l3] at hv; rw [l2] at hu'; rw [l4] at hv'
  have hk1 := (hc _ _ _).2 hK.quad.1
  have hk2 := (hc _ _ _).2 hK.quad.2
  have ec : ∀ a b u, Ioc' x a b u ↔ Ioc' x' a b u := by
    intro a b u; simp only [Ioc', hc, hx.eq_iff, hx'.eq_iff]
  simp only [Wit', ec]
  have ma := hm a; have mb := hm b; have mc := hm c; have md := hm d
  rcases e1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases e2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨q, s, hQ.qs, by unfold Ioc' Cyc; omega, by unfold Ioc' Cyc; omega⟩,
      ⟨r, p, ht.symm _ _ hQ.pr, by unfold Ioc' Cyc; omega, by unfold Ioc' Cyc; omega⟩⟩
  · exfalso; unfold Cyc at hk1 hk2; omega
  · exfalso; unfold Cyc at hk1 hk2; omega
  · exact ⟨⟨s, q, ht'.symm _ _ hQ.qs, by unfold Ioc' Cyc; omega, by unfold Ioc' Cyc; omega⟩,
      ⟨p, r, hQ.pr, by unfold Ioc' Cyc; omega, by unfold Ioc' Cyc; omega⟩⟩

lemma Flip.mirror (ht : IsTri x t) (ht' : IsTri x t') {x' : V → ℕ}
    (h : ∀ a b c, Cyc x' a b c ↔ Cyc x c b a) {p q r s : V}
    (hQ : Flip x t t' p q r s) : Flip x' t t' p s r q :=
  ⟨quad_mirror h hQ.quad, ht.symm _ _ hQ.sp, ht.symm _ _ hQ.rs, ht.symm _ _ hQ.qr,
    ht.symm _ _ hQ.pq, hQ.pr, ht'.symm _ _ hQ.qs, fun u v h1 h2 => hQ.other u v h1 fun h3 =>
      h2 (by unfold Same at *; tauto)⟩

lemma key2 (hx : Function.Injective x) (hT : IsTri x T) (hT1 : IsTri x T1) (ht : IsTri x t)
    (ht' : IsTri x t') {a b c d p q r s : V} (hK : Flip x T T1 a b c d) (hQ : Flip x t t' p q r s)
    (h1 : Wit' x t' a b c d) (h2 : ¬ Wit' x t a b c d) :
    Wit x T p q r s ∧ ¬ Wit x T1 p q r s := by
  obtain ⟨x', hx', h⟩ := mirror x hx
  have f1 := (hQ.reverse ht).mirror ht' ht h
  have f2 : Flip x' T1 T d c b a := by
    have := ((((hK.reverse hT).mirror hT1 hT h).reverse (tri_mirror h hT1)).reverse
      (tri_mirror h hT)).reverse (tri_mirror h hT1)
    have := this.reverse (tri_mirror h hT)
    -- the diagonal `bd` read from `d`
    have g := (hK.reverse hT)
    exact ⟨quad_mirror h (quad_rot (quad_rot (quad_rot hK.quad))), hT1.symm _ _ g.qr,
      hT1.symm _ _ g.pq, hT1.symm _ _ g.sp, hT1.symm _ _ g.rs, hT1.symm _ _ hK.qs,
      hT.symm _ _ hK.pr, fun u v h1 h2 => g.other u v (fun h3 => h1 (by unfold Same at *; tauto))
        (fun h3 => h2 (by unfold Same at *; tauto))⟩
  have e1 : ∀ a b u, Ico' x' a b u ↔ Ioc' x b a u := by
    intro a b u; simp only [Ico', Ioc', h, hx.eq_iff, hx'.eq_iff]
  have e2 : ∀ a b u, Ioc' x' a b u ↔ Ico' x b a u := by
    intro a b u; simp only [Ico', Ioc', h, hx.eq_iff, hx'.eq_iff]
  have w1 : ∀ E, IsTri x E → (Wit x' E d c b a ↔ Wit' x E a b c d) := by
    intro E hE; simp only [Wit, Wit', e1]
    constructor <;> rintro ⟨u, v, h1, h2, h3⟩ <;> exact ⟨v, u, hE.symm _ _ h1, h3, h2⟩
  have w2 : ∀ E, Wit' x' E q p s r ↔ Wit x E p q r s := by
    intro E; simp only [Wit, Wit', e2]
  have := key1 hx' (tri_mirror h ht') (tri_mirror h ht) (tri_mirror h hT1) (tri_mirror h hT) f1 f2
    ((w1 _ ht').2 h1) (fun h => h2 ((w1 _ ht).1 h))
  rwa [w2, w2] at this

/-- indicator of a proposition -/
noncomputable def ind (P : Prop) : ℤ := open Classical in if P then 1 else 0

lemma ind_pos {P : Prop} (h : P) : ind P = 1 := by simp [ind, h]
lemma ind_neg {P : Prop} (h : ¬ P) : ind P = 0 := by simp [ind, h]
lemma ind_bd (P : Prop) : 0 ≤ ind P ∧ ind P ≤ 1 := by unfold ind; split_ifs <;> simp
lemma ind_iff {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := by rw [propext h]

lemma diff (hx : Function.Injective x) (hT : IsTri x T) (hT1 : IsTri x T1) (ht : IsTri x t)
    (ht' : IsTri x t') {a b c d p q r s : V} (hK : Flip x T T1 a b c d)
    (hQ : Flip x t t' p q r s) :
    ind (Wit x T p q r s) - ind (Wit x T1 p q r s) =
      ind (Wit' x t' a b c d) - ind (Wit' x t a b c d) := by
  have hR := hQ.reverse ht
  have f : ∀ E, IsTri x E → (Wit x E q r s p ↔ ¬ Wit x E p q r s) := fun E hE =>
    ⟨fun h h' => coherent hx hE hQ.quad h' h, fun h => (exists_wit hx hE hQ.quad).resolve_left h⟩
  have k1 := key1 hx hT hT1 ht ht' hK hQ
  have k2 := key2 hx hT hT1 ht ht' hK hQ
  have k3 := key1 hx hT hT1 ht' ht hK hR
  have k4 := key2 hx hT hT1 ht' ht hK hR
  rw [f T hT, f T1 hT1] at k3 k4
  by_cases c1 : Wit x T p q r s <;> by_cases c2 : Wit x T1 p q r s <;>
    by_cases c3 : Wit' x t' a b c d <;> by_cases c4 : Wit' x t a b c d <;>
    first
    | (simp [ind, c1, c2, c3, c4]; done)
    | (exfalso; simp [c1, c2, c3, c4] at k1; done)
    | (exfalso; simp [c1, c2, c3, c4] at k2; done)
    | (exfalso; simp [c1, c2, c3, c4] at k3; done)
    | (exfalso; simp [c1, c2, c3, c4] at k4; done)

/-- the symmetry: the identity (type A) or the central symmetry (type B) -/
structure IsSym (x : V → ℕ) (ν : V → V) : Prop where
  inv : ∀ v, ν (ν v) = v
  cyc : ∀ a b c, Cyc x (ν a) (ν b) (ν c) ↔ Cyc x a b c
  free : (∀ v, ν v = v) ∨ ∀ v, ν v ≠ v

/-- invariance of a set of chords -/
def Inv (ν : V → V) (E : V → V → Prop) : Prop := ∀ p q, E (ν p) (ν q) ↔ E p q

/-- `t'` arises from `t` by replacing the diagonal `pr` of the quadrilateral `pqrs`, and its image
under `ν`, by `qs` and its image under `ν` -/
structure BFlip (x : V → ℕ) (ν : V → V) (t t' : V → V → Prop) (p q r s : V) : Prop where
  quad : Quad x p q r s
  pq : t p q
  qr : t q r
  rs : t r s
  sp : t s p
  pr : t p r
  qs : t' q s
  other : ∀ u v, ¬ Same u v p r → ¬ Same u v (ν p) (ν r) → ¬ Same u v q s →
    ¬ Same u v (ν q) (ν s) → (t u v ↔ t' u v)

variable {ν : V → V}

lemma same_nu (hν : IsSym x ν) (a b c d : V) : Same (ν a) (ν b) (ν c) (ν d) ↔ Same a b c d := by
  have : ∀ a b, ν a = ν b ↔ a = b := fun a b =>
    ⟨fun h => by rw [← hν.inv a, h, hν.inv], fun h => by rw [h]⟩
  simp only [Same, this]

lemma quad_nu (hν : IsSym x ν) {p q r s : V} (h : Quad x p q r s) :
    Quad x (ν p) (ν q) (ν r) (ν s) := by
  unfold Quad at *; rwa [hν.cyc, hν.cyc]

lemma wit_nu (hx : Function.Injective x) (hν : IsSym x ν) {E : V → V → Prop} (hE : Inv ν E)
    (p q r s : V) : Wit x E (ν p) (ν q) (ν r) (ν s) ↔ Wit x E p q r s := by
  have h1 : ∀ a b, ν a = ν b ↔ a = b := fun a b =>
    ⟨fun h => by rw [← hν.inv a, h, hν.inv], fun h => by rw [h]⟩
  have h2 : ∀ a b u, Ico' x (ν a) (ν b) (ν u) ↔ Ico' x a b u := by
    intro a b u; simp only [Ico', hx.eq_iff, h1, hν.cyc]
  constructor
  · rintro ⟨u, v, h, h3, h4⟩
    refine ⟨ν u, ν v, (hE _ _).2 h, ?_, ?_⟩
    · rw [← h2, hν.inv]; exact h3
    · rw [← h2, hν.inv]; exact h4
  · rintro ⟨u, v, h, h3, h4⟩
    exact ⟨ν u, ν v, (hE _ _).2 h, (h2 _ _ _).2 h3, (h2 _ _ _).2 h4⟩

lemma wit'_nu (hx : Function.Injective x) (hν : IsSym x ν) {E : V → V → Prop} (hE : Inv ν E)
    (p q r s : V) : Wit' x E (ν p) (ν q) (ν r) (ν s) ↔ Wit' x E p q r s := by
  have h1 : ∀ a b, ν a = ν b ↔ a = b := fun a b =>
    ⟨fun h => by rw [← hν.inv a, h, hν.inv], fun h => by rw [h]⟩
  have h2 : ∀ a b u, Ioc' x (ν a) (ν b) (ν u) ↔ Ioc' x a b u := by
    intro a b u; simp only [Ioc', hx.eq_iff, h1, hν.cyc]
  constructor
  · rintro ⟨u, v, h, h3, h4⟩
    refine ⟨ν u, ν v, (hE _ _).2 h, ?_, ?_⟩
    · rw [← h2, hν.inv]; exact h3
    · rw [← h2, hν.inv]; exact h4
  · rintro ⟨u, v, h, h3, h4⟩
    exact ⟨ν u, ν v, (hE _ _).2 h, (h2 _ _ _).2 h3, (h2 _ _ _).2 h4⟩

lemma apex_unique (hx : Function.Injective x) (ht : IsTri x t) {p r a b : V} (h1 : t r a)
    (h2 : t a p) (h3 : t r b) (h4 : t b p) (ha : Cyc x r a p) (hb : Cyc x r b p) : a = b := by
  obtain ⟨x', hx', hc, hm⟩ := rebase x hx r
  have ht := cyc_congr hc ht
  rw [← hc] at ha hb
  have ha' : x' r < x' a ∧ x' a < x' p := by
    have := hm a; have := hm p; unfold Cyc at ha; omega
  have hb' : x' r < x' b ∧ x' b < x' p := by
    have := hm b; have := hm p; unfold Cyc at hb; omega
  obtain ⟨-, -, -, -, -, n1, -⟩ := nc ht h2 h3
  obtain ⟨n2, -, -, -, -, n3, -⟩ := nc ht h1 h4
  obtain ⟨-, -, -, -, n4, n5, n6, n7⟩ := nc ht h2 h3
  apply hx'
  clear ha hb hm hc
  omega

/-- in the self-symmetric case both diagonals are fixed -/
lemma same_other (hx : Function.Injective x) (hν : IsSym x ν) (ht : IsTri x t) (hi : Inv ν t)
    {p q r s : V} (hQ : Quad x p q r s) (h1 : t p q) (h2 : t q r) (h3 : t r s) (h4 : t s p)
    (h : Same (ν p) (ν r) p r) : Same (ν q) (ν s) q s := by
  rcases h with ⟨h, -⟩ | ⟨h, h'⟩
  · have := hν.free.resolve_right (fun h' => h' p h)
    exact Or.inl ⟨this q, this s⟩
  · have e : ν q = s := by
      refine apex_unique hx ht (r := r) (p := p) ?_ ?_ h3 h4 ?_ hQ.2
      · rw [← h, hi]; exact h1
      · rw [← h', hi]; exact h2
      · have := (hν.cyc p q r).2 hQ.1
        rwa [h, h'] at this
    exact Or.inr ⟨e, by rw [← e, hν.inv]⟩

lemma flip_iff (ht' : IsTri x t') {p q r s : V} (h : Flip x t t' p q r s) (u v : V) :
    t' u v ↔ (t u v ∧ ¬ Same u v p r) ∨ Same u v q s := by
  by_cases h1 : Same u v p r
  · have h2 : ¬ t' u v := by
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h.not_pr ht'
      · exact fun h' => h.not_pr ht' (ht'.symm _ _ h')
    have h3 : ¬ Same u v q s := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h2 h.qs
      · exact h2 (ht'.symm _ _ h.qs)
    tauto
  · by_cases h2 : Same u v q s
    · refine iff_of_true ?_ (Or.inr h2)
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h.qs
      · exact ht'.symm _ _ h.qs
    · have := h.other u v h1 h2; tauto

/-- after the first diagonal flip, the image quadrilateral is still there -/
lemma second_quad (hν : IsSym x ν) (ht : IsTri x t) (hi : Inv ν t) {s0 : V → V → Prop}
    (h0 : IsTri x s0) {p q r s : V} (h : Flip x t s0 p q r s) (hs : ¬ Same (ν p) (ν r) p r) :
    s0 (ν p) (ν q) ∧ s0 (ν q) (ν r) ∧ s0 (ν r) (ν s) ∧ s0 (ν s) (ν p) ∧ s0 (ν p) (ν r) := by
  have hf : ∀ v, ν v ≠ v := hν.free.resolve_left fun h' => hs (Or.inl ⟨h' _, h' _⟩)
  have hinv := hν.inv
  have hne := quad_ne h.quad
  refine ⟨(flip_iff h0 h _ _).2 (Or.inl ⟨(hi _ _).2 h.pq, ?_⟩),
    (flip_iff h0 h _ _).2 (Or.inl ⟨(hi _ _).2 h.qr, ?_⟩),
    (flip_iff h0 h _ _).2 (Or.inl ⟨(hi _ _).2 h.rs, ?_⟩),
    (flip_iff h0 h _ _).2 (Or.inl ⟨(hi _ _).2 h.sp, ?_⟩),
    (flip_iff h0 h _ _).2 (Or.inl ⟨(hi _ _).2 h.pr, hs⟩)⟩ <;>
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> grind

lemma bflip_cases (hx : Function.Injective x) (hν : IsSym x ν) (ht : IsTri x t) (hi : Inv ν t)
    (ht' : IsTri x t') (hi' : Inv ν t') {p q r s : V} (h : BFlip x ν t t' p q r s) :
    Flip x t t' p q r s ∨ ∃ s0, IsTri x s0 ∧ Flip x t s0 p q r s ∧
      Flip x s0 t' (ν p) (ν q) (ν r) (ν s) := by
  by_cases hs : Same (ν p) (ν r) p r
  · left
    have hs' := same_other hx hν ht hi h.quad h.pq h.qr h.rs h.sp hs
    refine ⟨h.quad, h.pq, h.qr, h.rs, h.sp, h.pr, h.qs, fun u v h1 h2 => h.other u v h1 ?_ h2 ?_⟩
    · intro h3; apply h1; unfold Same at *; grind
    · intro h3; apply h2; unfold Same at *; grind
  · right
    obtain ⟨s0, h0, hf⟩ := flip_exists hx ht h.quad h.pq h.qr h.rs h.sp h.pr
    obtain ⟨a1, a2, a3, a4, a5⟩ := second_quad hν ht hi h0 hf hs
    refine ⟨s0, h0, hf, ⟨quad_nu hν h.quad, a1, a2, a3, a4, a5, (hi' _ _).2 h.qs, ?_⟩⟩
    intro u v h1 h2
    by_cases h3 : Same u v p r
    · refine iff_of_false ?_ ?_
      · rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hf.not_pr h0
        · exact fun h' => hf.not_pr h0 (h0.symm _ _ h')
      · have : ¬ t' p r := fun h' => ht'.noncross _ _ _ _ h' h.qs (quad_cross h.quad)
        rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact this
        · exact fun h' => this (ht'.symm _ _ h')
    by_cases h4 : Same u v q s
    · refine iff_of_true ?_ ?_
      · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hf.qs
        · exact h0.symm _ _ hf.qs
      · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h.qs
        · exact ht'.symm _ _ h.qs
    rw [← hf.other u v h3 h4]
    exact h.other u v h3 h1 h4 h2

lemma BFlip.reverse (hν : IsSym x ν) (ht : IsTri x t) (hi : Inv ν t) (hx : Function.Injective x)
    (ht' : IsTri x t') (hi' : Inv ν t') {p q r s : V} (h : BFlip x ν t t' p q r s) :
    BFlip x ν t' t q r s p := by
  have hother : ∀ u v, ¬ Same u v q s → ¬ Same u v (ν q) (ν s) → ¬ Same u v r p →
      ¬ Same u v (ν r) (ν p) → (t' u v ↔ t u v) := by
    intro u v h1 h2 h3 h4
    refine (h.other u v ?_ ?_ h1 h2).symm <;> unfold Same at * <;> tauto
  rcases bflip_cases hx hν ht hi ht' hi' h with hf | ⟨s0, h0, hf, hg⟩
  · have := hf.reverse ht
    exact ⟨this.quad, this.pq, this.qr, this.rs, this.sp, this.pr, this.qs, hother⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hg.sides
    exact ⟨quad_rot h.quad, (hi' _ _).1 a2, (hi' _ _).1 a3, (hi' _ _).1 a4, (hi' _ _).1 a1, h.qs,
      ht.symm _ _ h.pr, hother⟩

lemma bflip_exists (hx : Function.Injective x) (hν : IsSym x ν) (ht : IsTri x t) (hi : Inv ν t)
    {p q r s : V} (hQ : Quad x p q r s)
    (h1 : t p q) (h2 : t q r) (h3 : t r s) (h4 : t s p) (h5 : t p r) :
    ∃ t', IsTri x t' ∧ Inv ν t' ∧ BFlip x ν t t' p q r s := by
  obtain ⟨s0, h0, hf⟩ := flip_exists hx ht hQ h1 h2 h3 h4 h5
  have sn : ∀ u v a b, Same (ν u) (ν v) a b ↔ Same u v (ν a) (ν b) := by
    intro u v a b
    rw [← same_nu hν u v, hν.inv, hν.inv]
  by_cases hs : Same (ν p) (ν r) p r
  · have hs' := same_other hx hν ht hi hQ h1 h2 h3 h4 hs
    refine ⟨s0, h0, fun u v => ?_, ⟨hQ, h1, h2, h3, h4, h5, hf.qs,
      fun u v g1 _ g2 _ => hf.other u v g1 g2⟩⟩
    rw [flip_iff h0 hf, flip_iff h0 hf, hi, sn, sn]
    have e1 : Same u v (ν p) (ν r) ↔ Same u v p r := by unfold Same at *; grind
    have e2 : Same u v (ν q) (ν s) ↔ Same u v q s := by unfold Same at *; grind
    rw [e1, e2]
  · obtain ⟨a1, a2, a3, a4, a5⟩ := second_quad hν ht hi h0 hf hs
    obtain ⟨t', ht', hg⟩ := flip_exists hx h0 (quad_nu hν hQ) a1 a2 a3 a4 a5
    have hd : ∀ u v, Same u v q s → ¬ Same u v (ν p) (ν r) := by
      intro u v g1 g2
      have : ¬ t q s := fun h' => ht.noncross _ _ _ _ h5 h' (quad_cross hQ)
      have h6 : t (ν p) (ν r) := (hi _ _).2 h5
      have h7 := ht.symm _ _ h6
      unfold Same at *; grind
    have hall : ∀ u v, t' u v ↔ (t u v ∧ ¬ Same u v p r ∧ ¬ Same u v (ν p) (ν r)) ∨
        Same u v q s ∨ Same u v (ν q) (ν s) := by
      intro u v
      rw [flip_iff ht' hg, flip_iff h0 hf]
      have := hd u v
      tauto
    refine ⟨t', ht', fun u v => ?_, ⟨hQ, h1, h2, h3, h4, h5, (hall _ _).2 (Or.inr (Or.inl
      (Or.inl ⟨rfl, rfl⟩))), fun u v g1 g2 g3 g4 => ?_⟩⟩
    · rw [hall, hall, hi, sn, sn, sn, sn]
      simp only [hν.inv]; tauto
    · rw [hall]; tauto

lemma diffB (hx : Function.Injective x) (hν : IsSym x ν) (hT : IsTri x T) (iT : Inv ν T)
    (hT1 : IsTri x T1) (iT1 : Inv ν T1) (ht : IsTri x t) (it : Inv ν t)
    (ht' : IsTri x t') (it' : Inv ν t') {a b c d p q r s : V} (hK : BFlip x ν T T1 a b c d)
    (hQ : BFlip x ν t t' p q r s) :
    ind (Wit x T p q r s) - ind (Wit x T1 p q r s) =
      ind (Wit' x t' a b c d) - ind (Wit' x t a b c d) := by
  have e1 := ind_iff (wit_nu hx hν iT p q r s)
  have e2 := ind_iff (wit_nu hx hν iT1 p q r s)
  have e3 := ind_iff (wit'_nu hx hν it a b c d)
  have e4 := ind_iff (wit'_nu hx hν it' a b c d)
  have b1 := ind_bd (Wit x T p q r s)
  have b2 := ind_bd (Wit x T1 p q r s)
  have b3 := ind_bd (Wit' x t a b c d)
  have b4 := ind_bd (Wit' x t' a b c d)
  rcases bflip_cases hx hν hT iT hT1 iT1 hK with k | ⟨S, hS, k1, k2⟩ <;>
    rcases bflip_cases hx hν ht it ht' it' hQ with g | ⟨s0, hs0, g1, g2⟩
  · exact diff hx hT hT1 ht ht' k g
  · have d1 := diff hx hT hT1 ht hs0 k g1
    have d2 := diff hx hT hT1 hs0 ht' k g2
    omega
  · have d1 := diff hx hT hS ht ht' k1 g
    have d2 := diff hx hS hT1 ht ht' k2 g
    omega
  · have d1 := diff hx hT hS ht hs0 k1 g1
    have d2 := diff hx hT hS hs0 ht' k1 g2
    have d3 := diff hx hS hT1 ht hs0 k2 g1
    have d4 := diff hx hS hT1 hs0 ht' k2 g2
    omega

end symmetric
section labels
variable {M : ℕ}

/-- clockwise position -/
def clock (up : Fin (M + 1) → Bool) (j : Fin (M + 1)) : ℕ :=
  if j.val = 0 ∨ j.val = M ∨ up j = true then j.val else 2 * M - j.val

/-- smaller diagonal -/
def IsSmaller (up : Fin (M + 1) → Bool) (p q r s : Fin (M + 1)) : Prop :=
  ∃ a b : Fin (M + 1), (a = p ∨ a = q ∨ a = r ∨ a = s) ∧ (b = p ∨ b = q ∨ b = r ∨ b = s) ∧ a < b ∧
    (∀ c, (c = p ∨ c = q ∨ c = r ∨ c = s) → c = a ∨ c = b ∨ b < c) ∧
    if up b = true then b = p ∨ b = r else a = p ∨ a = r

lemma clock_inj (up : Fin (M + 1) → Bool) : Function.Injective (clock up) := by
  intro a b h
  have := a.isLt; have := b.isLt
  unfold clock at h
  ext
  split_ifs at h <;> omega

lemma clock_cases (up : Fin (M + 1) → Bool) (j : Fin (M + 1)) :
    ((j.val = 0 ∨ j.val = M ∨ up j = true) ∧ clock up j = j.val ∧ j.val ≤ M) ∨
    (up j = false ∧ 0 < j.val ∧ j.val < M ∧ clock up j = 2 * M - j.val) := by
  have := j.isLt
  unfold clock
  by_cases h : j.val = 0 ∨ j.val = M ∨ up j = true
  · left; rw [if_pos h]; exact ⟨h, rfl, by omega⟩
  · right; rw [if_neg h]; push Not at h
    exact ⟨by simpa using h.2.2, by omega, by omega, rfl⟩

/-- the vertex `j` is on the sweeping path at time `i` -/
def OnPath (up : Fin (M + 1) → Bool) (i : ℕ) (j : Fin (M + 1)) : Prop :=
  j.val = 0 ∨ j.val = M ∨ (up j = true ∧ j.val ≤ i) ∨ (up j = false ∧ i < j.val)

/-- least element of the Cambrian lattice -/
def E0 (up : Fin (M + 1) → Bool) (p q : Fin (M + 1)) : Prop :=
  p ≠ q ∧ ∃ i, i < M ∧ OnPath up i p ∧ OnPath up i q ∧
    ∀ z, OnPath up i z → ¬ (p.val < z.val ∧ z.val < q.val) ∧ ¬ (q.val < z.val ∧ z.val < p.val)

lemma E0_symm (up : Fin (M + 1) → Bool) {p q : Fin (M + 1)} (h : E0 up p q) : E0 up q p := by
  obtain ⟨h1, i, h2, h3, h4, h5⟩ := h
  exact ⟨h1.symm, i, h2, h4, h3, fun z hz => (h5 z hz).symm⟩

lemma E0_nc_aux (up : Fin (M + 1) → Bool) {p q r s : Fin (M + 1)} (hpq : p.val < q.val)
    (hrs : r.val < s.val) (h : E0 up p q) (h' : E0 up r s) : ¬ Cross (clock up) p q r s := by
  obtain ⟨-, i, h2, h3, h4, h5⟩ := h
  obtain ⟨-, j, h2', h3', h4', h5'⟩ := h'
  have a1 := (h5 r); have a2 := (h5 s)
  have a3 := (h5' p); have a4 := (h5' q)
  clear h5 h5'
  intro hc
  have hc := cross_lin hc
  have := p.isLt; have := q.isLt; have := r.isLt; have := s.isLt
  have cp := clock_cases up p; have cq := clock_cases up q
  have cr := clock_cases up r; have cs := clock_cases up s
  unfold OnPath at *
  cases hp : up p <;> cases hq : up q <;> cases hr : up r <;> cases hs : up s <;>
    simp only [hp, hq, hr, hs, or_true, or_false, true_and, false_and, false_or,
      Bool.false_eq_true, reduceCtorEq] at * <;> omega

lemma E0_nc (up : Fin (M + 1) → Bool) {p q r s : Fin (M + 1)}
    (h : E0 up p q) (h' : E0 up r s) : ¬ Cross (clock up) p q r s := by
  have hpq : p.val ≠ q.val := fun e => h.1 (Fin.ext e)
  have hrs : r.val ≠ s.val := fun e => h'.1 (Fin.ext e)
  rcases lt_or_gt_of_ne hpq with h1 | h1 <;> rcases lt_or_gt_of_ne hrs with h2 | h2
  · exact E0_nc_aux up h1 h2 h h'
  · exact fun hc => E0_nc_aux up h1 h2 h (E0_symm up h') (cross_swap hc)
  · exact fun hc => E0_nc_aux up h1 h2 (E0_symm up h) h'
      (cross_symm (cross_swap (cross_symm hc)))
  · exact fun hc => E0_nc_aux up h1 h2 (E0_symm up h) (E0_symm up h')
      (cross_symm (cross_swap (cross_symm (cross_swap hc))))

/-- last upper vertex (or `0`) with a property -/
lemma last_up (up : Fin (M + 1) → Bool) (n : ℕ) (hn : 0 < n) : ∃ U : Fin (M + 1),
    (U.val = 0 ∨ up U = true) ∧ U.val < n ∧
    ∀ z : Fin (M + 1), (z.val = 0 ∨ up z = true) → z.val < n → z.val ≤ U.val := by
  classical
  obtain ⟨U, h1, h2⟩ := Finset.exists_max_image
    (Finset.univ.filter fun z : Fin (M + 1) => (z.val = 0 ∨ up z = true) ∧ z.val < n)
    (fun z => z.val) ⟨0, by simp [hn]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact ⟨U, h1.1, h1.2, fun z h3 h4 => h2 z ⟨h3, h4⟩⟩

lemma first_low (up : Fin (M + 1) → Bool) (n : ℕ) (hn : n < M) : ∃ L : Fin (M + 1),
    (L.val = M ∨ up L = false) ∧ n < L.val ∧
    ∀ z : Fin (M + 1), (z.val = M ∨ up z = false) → n < z.val → L.val ≤ z.val := by
  classical
  obtain ⟨U, h1, h2⟩ := Finset.exists_min_image
    (Finset.univ.filter fun z : Fin (M + 1) => (z.val = M ∨ up z = false) ∧ n < z.val)
    (fun z => z.val) ⟨Fin.last M, by simp [hn]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact ⟨U, h1.1, h1.2, fun z h3 h4 => h2 z ⟨h3, h4⟩⟩

lemma E0_max_aux (up : Fin (M + 1) → Bool) {p q : Fin (M + 1)} (hpq : p.val < q.val)
    (H : ∀ r s, E0 up r s → ¬ Cross (clock up) p q r s) : E0 up p q := by
  have hpM := p.isLt; have hqM := q.isLt
  have hne : p ≠ q := fun e => by rw [e] at hpq; omega
  by_cases hq : up q = true ∧ q.val < M
  · obtain ⟨U, u1, u2, u3⟩ := last_up up q.val (by omega)
    obtain ⟨L, l1, l2, l3⟩ := first_low up q.val hq.2
    have hUL : E0 up U L := by
      refine ⟨fun e => by rw [e] at u2; omega, q.val - 1, by omega, ?_, ?_, fun z hz => ?_⟩
      · rcases u1 with u1 | u1
        · exact Or.inl u1
        · exact Or.inr (Or.inr (Or.inl ⟨u1, by omega⟩))
      · rcases l1 with l1 | l1
        · exact Or.inr (Or.inl l1)
        · exact Or.inr (Or.inr (Or.inr ⟨l1, by omega⟩))
      · have a1 := u3 z; have a2 := l3 z
        have a3 : z.val = q.val → up z = true := fun e => by rw [Fin.ext e]; exact hq.1
        rcases hz with hz | hz | ⟨hz, hz'⟩ | ⟨hz, hz'⟩ <;> simp only [hz, true_or, or_true, true_implies] at * <;> try omega
        · have : z.val ≠ q.val := fun e => by simp at a3; exact a3 e
          omega
    have hUp : U = p := by
      by_contra hc
      have hc : U.val ≠ p.val := fun e => hc (Fin.ext e)
      have a1 := u3 p
      have cp := clock_cases up p; have cq := clock_cases up q
      have cr := clock_cases up U; have cs := clock_cases up L
      have hq1 := hq.1
      refine H U L hUL (cross_of ?_)
      clear H hUL u3 l3
      cases hp : up p <;> cases hl : up L <;> cases hu : up U <;>
        simp only [hq1, hp, hl, hu, or_true, or_false, true_and, false_and, true_implies,
          Bool.false_eq_true, reduceCtorEq] at a1 cp cq cr cs u1 l1 <;> omega
    subst hUp
    refine ⟨hne, q.val, hq.2, ?_, Or.inr (Or.inr (Or.inl ⟨hq.1, le_refl _⟩)), fun z hz => ?_⟩
    · rcases u1 with u1 | u1
      · exact Or.inl u1
      · exact Or.inr (Or.inr (Or.inl ⟨u1, by omega⟩))
    · have a1 := u3 z
      rcases hz with hz | hz | ⟨hz, hz'⟩ | ⟨hz, hz'⟩ <;> simp only [hz, true_or, or_true, true_implies] at * <;> omega
  · have hq' : q.val = M ∨ up q = false := by
      by_cases h : q.val = M
      · exact Or.inl h
      · right; by_contra h'; exact hq ⟨by simpa using h', by omega⟩
    have onq : ∀ i, i < q.val → OnPath up i q := fun i hi => by
      rcases hq' with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr ⟨h, hi⟩))
    by_cases hz : ∃ z : Fin (M + 1), up z = false ∧ p.val < z.val ∧ z.val < q.val
    · classical
      obtain ⟨z, h1, h2⟩ := Finset.exists_max_image
        (Finset.univ.filter fun z : Fin (M + 1) => up z = false ∧ p.val < z.val ∧ z.val < q.val)
        (fun z => z.val) (by obtain ⟨z, hz⟩ := hz; exact ⟨z, by simpa using hz⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨U, u1, u2, u3⟩ := last_up up z.val (by omega)
      have hUz : E0 up U z := by
        refine ⟨fun e => by rw [e] at u2; omega, z.val - 1, by omega, ?_,
          Or.inr (Or.inr (Or.inr ⟨h1.1, by omega⟩)), fun w hw => ?_⟩
        · rcases u1 with u1 | u1
          · exact Or.inl u1
          · exact Or.inr (Or.inr (Or.inl ⟨u1, by omega⟩))
        · have a1 := u3 w
          rcases hw with hw | hw | ⟨hw, hw'⟩ | ⟨hw, hw'⟩ <;> simp only [hw, true_or, or_true, true_implies] at * <;> omega
      have hUp : U = p := by
        by_contra hc
        have hc : U.val ≠ p.val := fun e => hc (Fin.ext e)
        have a1 := u3 p
        have cp := clock_cases up p; have cq := clock_cases up q
        have cr := clock_cases up U; have cs := clock_cases up z
        obtain ⟨h11, h12, h13⟩ := h1
        refine H U z hUz (cross_of ?_)
        clear H hUz u3 h2 onq hz hq
        cases hp : up p <;> cases hl : up q <;> cases hu : up U <;>
          simp only [h11, hp, hl, hu, or_true, or_false, true_and, false_and, true_implies,
            Bool.false_eq_true, reduceCtorEq] at a1 cp cq cr cs u1 hq' <;> omega
      subst hUp
      refine ⟨hne, z.val, by omega, ?_, onq _ h1.2.2, fun w hw => ?_⟩
      · rcases u1 with u1 | u1
        · exact Or.inl u1
        · exact Or.inr (Or.inr (Or.inl ⟨u1, by omega⟩))
      · have a1 := u3 w
        have a2 := h2 w
        have a3 : w.val = z.val → up w = false := fun e => by rw [Fin.ext e]; exact h1.1
        rcases hw with hw | hw | ⟨hw, hw'⟩ | ⟨hw, hw'⟩
        · omega
        · omega
        · have : w.val ≠ z.val := fun e => by rw [a3 e] at hw; cases hw
          have := a1 (Or.inr hw)
          omega
        · by_contra hc
          have := a2 ⟨hw, by omega, by omega⟩
          omega
    · push Not at hz
      by_cases hp : p.val = 0 ∨ up p = true
      · refine ⟨hne, p.val, by omega, ?_, onq _ hpq, fun w hw => ?_⟩
        · rcases hp with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl ⟨h, le_refl _⟩))
        · have a1 := hz w
          rcases hw with hw | hw | ⟨hw, hw'⟩ | ⟨hw, hw'⟩
          · omega
          · omega
          · omega
          · have := a1 hw; omega
      · push Not at hp
        have hp2 : up p = false := by simpa using hp.2
        refine ⟨hne, p.val - 1, by omega, Or.inr (Or.inr (Or.inr ⟨hp2, by omega⟩)),
          onq _ (by omega), fun w hw => ?_⟩
        have a1 := hz w
        rcases hw with hw | hw | ⟨hw, hw'⟩ | ⟨hw, hw'⟩
        · omega
        · omega
        · omega
        · have := a1 hw; omega

lemma E0_tri (up : Fin (M + 1) → Bool) : IsTri (clock up) (E0 up) := by
  refine ⟨fun p q h => E0_symm up h, fun p h => h.1 rfl, fun p q r s h h' => E0_nc up h h', ?_⟩
  intro p q hne H
  have hpq : p.val ≠ q.val := fun e => hne (Fin.ext e)
  rcases lt_or_gt_of_ne hpq with h | h
  · exact E0_max_aux up h H
  · exact E0_symm up (E0_max_aux up h fun r s h1 h2 =>
      H r s h1 (cross_symm (cross_swap (cross_symm h2))))

lemma E0_rev (up : Fin (M + 1) → Bool)
    (hup : ∀ j : Fin (M + 1), j.val ≠ 0 → j.val ≠ M → up j.rev = !up j) : Inv Fin.rev (E0 up) := by
  have h1 : ∀ i, i < M → ∀ j, OnPath up i j → OnPath up (M - 1 - i) j.rev := by
    intro i hi j hj
    have := j.isLt
    have e : j.rev.val = M - j.val := by rw [Fin.val_rev]; omega
    unfold OnPath at *
    by_cases c1 : j.val = 0
    · omega
    by_cases c2 : j.val = M
    · omega
    rw [hup j c1 c2]
    rcases hj with hj | hj | ⟨hj, hj'⟩ | ⟨hj, hj'⟩
    · omega
    · omega
    · rw [hj]; right; right; right; exact ⟨rfl, by omega⟩
    · rw [hj]; right; right; left; exact ⟨rfl, by omega⟩
  have h2 : ∀ p q, E0 up p q → E0 up p.rev q.rev := by
    rintro p q ⟨h, i, hi, hp, hq, hz⟩
    refine ⟨fun e => h (Fin.rev_injective e), M - 1 - i, by omega, h1 i hi p hp, h1 i hi q hq,
      fun z hz' => ?_⟩
    have := h1 _ (by omega) z hz'
    rw [show M - 1 - (M - 1 - i) = i by omega] at this
    have := hz _ this
    have := p.isLt; have := q.isLt; have := z.isLt
    simp only [Fin.val_rev] at *
    omega
  intro p q
  refine ⟨fun h => ?_, h2 p q⟩
  have := h2 _ _ h
  rwa [Fin.rev_rev, Fin.rev_rev] at this

lemma smaller_wit (up : Fin (M + 1) → Bool) {p q r s : Fin (M + 1)}
    (hQ : Quad (clock up) p q r s) (h : IsSmaller up p q r s) : Wit (clock up) (E0 up) p q r s := by
  obtain ⟨a, b, ha, hb, hab, hmin, hif⟩ := h
  have hne := quad_ne hQ
  have hab : a.val < b.val := hab
  have hbM : b.val < M := by
    -- there are two more vertices
    have : ∃ c, (c = p ∨ c = q ∨ c = r ∨ c = s) ∧ c ≠ a ∧ c ≠ b := by
      by_contra hc; push Not at hc
      have h1 := hc p (by tauto); have h2 := hc q (by tauto); have h3 := hc r (by tauto)
      grind
    obtain ⟨c, h1, h2, h3⟩ := this
    have := (hmin c h1).resolve_left h2 |>.resolve_left h3
    have := c.isLt
    have : b.val < c.val := by assumption
    omega
  obtain ⟨U, u1, u2, u3⟩ := last_up up (b.val + 1) (by omega)
  obtain ⟨L, l1, l2, l3⟩ := first_low up b.val hbM
  have hUL : E0 up U L := by
    refine ⟨fun e => by rw [e] at u2; omega, b.val, hbM, ?_, ?_, fun z hz => ?_⟩
    · rcases u1 with u1 | u1
      · exact Or.inl u1
      · exact Or.inr (Or.inr (Or.inl ⟨u1, by omega⟩))
    · rcases l1 with l1 | l1
      · exact Or.inr (Or.inl l1)
      · exact Or.inr (Or.inr (Or.inr ⟨l1, by omega⟩))
    · have a1 := u3 z; have a2 := l3 z
      rcases hz with hz | hz | ⟨hz, hz'⟩ | ⟨hz, hz'⟩
      · omega
      · have := a2 (Or.inl hz); omega
      · have := a1 (Or.inr hz); omega
      · have := a2 (Or.inr hz); omega
  suffices hs : (Ico' (clock up) p q U ∧ Ico' (clock up) r s L) ∨
      (Ico' (clock up) p q L ∧ Ico' (clock up) r s U) by
    rcases hs with hs | hs
    · exact ⟨U, L, hUL, hs⟩
    · exact ⟨L, U, E0_symm up hUL, hs⟩
  have cU := clock_cases up U; have cL := clock_cases up L
  have cp := clock_cases up p; have cq := clock_cases up q
  have cr := clock_cases up r; have cs := clock_cases up s
  have ub : up b = true → U = b := fun h => by
    have := u3 b (Or.inr h) (by omega); exact Fin.ext (by omega)
  have mp := hmin p (by tauto); have mq := hmin q (by tauto)
  have mr := hmin r (by tauto); have ms := hmin s (by tauto)
  have lp := l3 p; have lq := l3 q; have lr := l3 r; have ls := l3 s
  have ua := u3 a
  have cb : up b = false → 0 < b.val := fun _ => by omega
  sorry

end labels
end Swarm
