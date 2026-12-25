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
def Inv {V : Type*} (ν : V → V) (E : V → V → Prop) : Prop := ∀ p q, E (ν p) (ν q) ↔ E p q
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
  · left; rw [ite_eq_left h]; exact ⟨h, rfl, by omega⟩
  · right; rw [ite_eq_right h]; push Not at h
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

/-- arithmetic form of `OnPath` -/
def OnP (M i j J : ℕ) : Prop := j = 0 ∨ j = M ∨ (J = j ∧ j ≤ i) ∨ (J ≠ j ∧ i < j)

lemma clock_or (up : Fin (M + 1) → Bool) (j : Fin (M + 1)) :
    (clock up j = j.val ∧ j.val ≤ M) ∨ (0 < j.val ∧ j.val < M ∧ clock up j + j.val = 2 * M) := by
  rcases clock_cases up j with h | h
  · exact Or.inl h.2
  · exact Or.inr ⟨h.2.1, h.2.2.1, by omega⟩

lemma up_iff (up : Fin (M + 1) → Bool) (j : Fin (M + 1)) (h0 : 0 < j.val) (h1 : j.val < M) :
    up j = true ↔ clock up j = j.val := by
  rcases clock_cases up j with h | h
  · have : up j = true := by
      rcases h.1 with h | h | h
      · omega
      · omega
      · exact h
    exact iff_of_true this h.2.1
  · refine iff_of_false (by rw [h.1]; simp) (by omega)

lemma onP_iff (up : Fin (M + 1) → Bool) (i : ℕ) (j : Fin (M + 1)) :
    OnPath up i j ↔ OnP M i j.val (clock up j) := by
  unfold OnPath OnP
  have := j.isLt
  by_cases h0 : j.val = 0
  · simp [h0]
  by_cases h1 : j.val = M
  · simp [h1]
  have := up_iff up j (by omega) (by omega)
  have h2 : up j = false ↔ clock up j ≠ j.val := by
    rw [Ne, ← this]; simp
  rw [this, h2]

set_option maxHeartbeats 1000000 in
lemma nc_arith {M i j p q r s P Q R S : ℕ} (hpq : p < q) (hrs : r < s)
    (cp : (P = p ∧ p ≤ M) ∨ (0 < p ∧ p < M ∧ P + p = 2 * M))
    (cq : (Q = q ∧ q ≤ M) ∨ (0 < q ∧ q < M ∧ Q + q = 2 * M))
    (cr : (R = r ∧ r ≤ M) ∨ (0 < r ∧ r < M ∧ R + r = 2 * M))
    (cs : (S = s ∧ s ≤ M) ∨ (0 < s ∧ s < M ∧ S + s = 2 * M))
    (e1 : p = r → P = R) (e2 : p = s → P = S) (e3 : q = r → Q = R) (e4 : q = s → Q = S)
    (h3 : OnP M i p P) (h4 : OnP M i q Q) (h3' : OnP M j r R) (h4' : OnP M j s S)
    (a1 : OnP M i r R → ¬ (p < r ∧ r < q)) (a2 : OnP M i s S → ¬ (p < s ∧ s < q))
    (a3 : OnP M j p P → ¬ (r < p ∧ p < s)) (a4 : OnP M j q Q → ¬ (r < q ∧ q < s)) :
    ¬ ((P < R ∧ R < Q ∧ Q < S) ∨ (P < S ∧ S < Q ∧ Q < R) ∨ (Q < R ∧ R < P ∧ P < S) ∨
      (Q < S ∧ S < P ∧ P < R) ∨ (R < P ∧ P < S ∧ S < Q) ∨ (R < Q ∧ Q < S ∧ S < P) ∨
      (S < P ∧ P < R ∧ R < Q) ∨ (S < Q ∧ Q < R ∧ R < P)) := by
  -- in terms of labels, two crossing chords are of one of four kinds
  intro h
  have key : (p < r ∧ r < q ∧ q < s ∧ (R = r ∧ Q = q ∨ R ≠ r ∧ Q ≠ q)) ∨
      (r < p ∧ p < s ∧ s < q ∧ (P = p ∧ S = s ∨ P ≠ p ∧ S ≠ s)) ∨
      (p < r ∧ s < q ∧ (R = r ∧ S ≠ s ∨ R ≠ r ∧ S = s)) ∨
      (r < p ∧ q < s ∧ (P = p ∧ Q ≠ q ∨ P ≠ p ∧ Q = q)) := by
    clear h3 h4 h3' h4' a1 a2 a3 a4
    rcases cp with cp | cp <;> rcases cq with cq | cq <;> rcases cr with cr | cr <;>
      rcases cs with cs | cs <;> rcases h with h | h | h | h | h | h | h | h <;> omega
  clear h e1 e2 e3 e4
  unfold OnP at *
  rcases key with ⟨k1, k2, k3, k | k⟩ | ⟨k1, k2, k3, k | k⟩ | ⟨k1, k2, k | k⟩ | ⟨k1, k2, k | k⟩
  · clear cp cs a2 a3; omega
  · clear cp cs a2 a3; omega
  · clear cr cq a1 a4; omega
  · clear cr cq a1 a4; omega
  · clear cp cq a3 a4; omega
  · clear cp cq a3 a4; omega
  · clear cr cs a1 a2; omega
  · clear cr cs a1 a2; omega

lemma E0_nc_aux (up : Fin (M + 1) → Bool) {p q r s : Fin (M + 1)} (hpq : p.val < q.val)
    (hrs : r.val < s.val) (h : E0 up p q) (h' : E0 up r s) : ¬ Cross (clock up) p q r s := by
  obtain ⟨-, i, h2, h3, h4, h5⟩ := h
  obtain ⟨-, j, h2', h3', h4', h5'⟩ := h'
  simp only [onP_iff] at *
  exact fun hc => nc_arith hpq hrs (clock_or up p) (clock_or up q) (clock_or up r) (clock_or up s)
    (fun e => by rw [Fin.ext e]) (fun e => by rw [Fin.ext e]) (fun e => by rw [Fin.ext e])
    (fun e => by rw [Fin.ext e]) h3 h4 h3' h4' (fun h => (h5 r h).1) (fun h => (h5 s h).1) (fun h => (h5' p h).1)
    (fun h => (h5' q h).1) (cross_lin hc)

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

/-- last upper vertex (or `0`) before `n` -/
lemma last_up (up : Fin (M + 1) → Bool) (n : ℕ) (hn : 0 < n) : ∃ U : Fin (M + 1),
    clock up U = U.val ∧ U.val < n ∧
    ∀ z : Fin (M + 1), clock up z = z.val → z.val < n → z.val ≤ U.val := by
  classical
  obtain ⟨U, h1, h2⟩ := Finset.exists_max_image
    (Finset.univ.filter fun z : Fin (M + 1) => clock up z = z.val ∧ z.val < n)
    (fun z => z.val) ⟨0, by simp [hn, clock]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact ⟨U, h1.1, h1.2, fun z h3 h4 => h2 z ⟨h3, h4⟩⟩

/-- first lower vertex (or `M`) after `n` -/
lemma first_low (up : Fin (M + 1) → Bool) (n : ℕ) (hn : n < M) : ∃ L : Fin (M + 1),
    (L.val = M ∨ clock up L ≠ L.val) ∧ n < L.val ∧
    ∀ z : Fin (M + 1), (z.val = M ∨ clock up z ≠ z.val) → n < z.val → L.val ≤ z.val := by
  classical
  obtain ⟨U, h1, h2⟩ := Finset.exists_min_image
    (Finset.univ.filter fun z : Fin (M + 1) => (z.val = M ∨ clock up z ≠ z.val) ∧ n < z.val)
    (fun z => z.val) ⟨Fin.last M, by simp [hn]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact ⟨U, h1.1, h1.2, fun z h3 h4 => h2 z ⟨h3, h4⟩⟩

lemma E0_mk (up : Fin (M + 1) → Bool) {p q : Fin (M + 1)} (i : ℕ) (hpq : p.val < q.val) (hi : i < M)
    (hp : OnP M i p.val (clock up p)) (hq : OnP M i q.val (clock up q))
    (hz : ∀ z : Fin (M + 1), OnP M i z.val (clock up z) → ¬ (p.val < z.val ∧ z.val < q.val)) :
    E0 up p q :=
  ⟨fun e => by rw [e] at hpq; omega, i, hi, (onP_iff up i p).2 hp, (onP_iff up i q).2 hq,
    fun z h => ⟨hz z ((onP_iff up i z).1 h), by omega⟩⟩

lemma fin_clock (up : Fin (M + 1) → Bool) {a b : Fin (M + 1)} (h : a.val = b.val) :
    clock up a = clock up b := by rw [Fin.ext h]

/-- crossing chords, by labels -/
lemma cross_same (up : Fin (M + 1) → Bool) {a b c d : Fin (M + 1)} (h1 : a.val < b.val)
    (h2 : b.val < c.val) (h3 : c.val < d.val)
    (h : (clock up b = b.val ∧ clock up c = c.val) ∨ (clock up b ≠ b.val ∧ clock up c ≠ c.val)) :
    Cross (clock up) a c b d := by
  have ca := clock_or up a; have cb := clock_or up b
  have cc := clock_or up c; have cd := clock_or up d
  apply cross_of
  rcases h with h | h <;> rcases ca with ca | ca
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))

lemma cross_opp (up : Fin (M + 1) → Bool) {a b c d : Fin (M + 1)} (h1 : a.val < b.val)
    (h2 : b.val < c.val) (h3 : c.val < d.val)
    (h : (clock up b = b.val ∧ clock up c ≠ c.val) ∨ (clock up b ≠ b.val ∧ clock up c = c.val)) :
    Cross (clock up) a d b c := by
  have ca := clock_or up a; have cb := clock_or up b
  have cc := clock_or up c; have cd := clock_or up d
  apply cross_of
  rcases h with h | h <;> rcases ca with ca | ca
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))

lemma E0_max_aux (up : Fin (M + 1) → Bool) {p q : Fin (M + 1)} (hpq : p.val < q.val)
    (H : ∀ r s, E0 up r s → ¬ Cross (clock up) p q r s) : E0 up p q := by
  have hpM := p.isLt; have hqM := q.isLt
  have cp := clock_or up p; have cq := clock_or up q
  by_cases hq : clock up q = q.val ∧ q.val < M
  · obtain ⟨U, u1, u2, u3⟩ := last_up up q.val (by omega)
    obtain ⟨L, l1, l2, l3⟩ := first_low up q.val hq.2
    have hUL : E0 up U L := by
      refine E0_mk up (q.val - 1) (by omega) (by omega) (by unfold OnP; omega)
        (by unfold OnP; omega) fun z hz => ?_
      have a1 := u3 z; have a2 := l3 z
      have a3 : z.val = q.val → clock up z = clock up q := fin_clock up
      unfold OnP at hz; omega
    have hUp : U = p := by
      by_contra hc
      have hc : U.val ≠ p.val := fun e => hc (Fin.ext e)
      have a1 := u3 p
      rcases lt_or_gt_of_ne hc with hc | hc
      · exact H U L hUL (cross_symm (cross_opp up hc hpq l2 (by omega)))
      · exact H U L hUL (cross_same up hc u2 l2 (by omega))
    subst hUp
    refine E0_mk up q.val hpq hq.2 (by unfold OnP; omega) (by unfold OnP; omega) fun z hz => ?_
    have a1 := u3 z
    unfold OnP at hz; omega
  · by_cases hz : ∃ z : Fin (M + 1), clock up z ≠ z.val ∧ p.val < z.val ∧ z.val < q.val
    · classical
      obtain ⟨z, h1, h2⟩ := Finset.exists_max_image
        (Finset.univ.filter fun z : Fin (M + 1) => clock up z ≠ z.val ∧ p.val < z.val ∧ z.val < q.val)
        (fun z => z.val) (by obtain ⟨z, hz⟩ := hz; exact ⟨z, by simpa using hz⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨U, u1, u2, u3⟩ := last_up up z.val (by omega)
      have hUz : E0 up U z := by
        refine E0_mk up (z.val - 1) u2 (by omega) (by unfold OnP; omega)
          (by unfold OnP; omega) fun w hw => ?_
        have a1 := u3 w
        unfold OnP at hw; omega
      have hUp : U = p := by
        by_contra hc
        have hc : U.val ≠ p.val := fun e => hc (Fin.ext e)
        have a1 := u3 p
        rcases lt_or_gt_of_ne hc with hc | hc
        · exact H U z hUz (cross_symm (cross_same up hc h1.2.1 h1.2.2 (by omega)))
        · exact H U z hUz (cross_opp up hc u2 h1.2.2 (by omega))
      subst hUp
      refine E0_mk up z.val hpq (by omega) (by unfold OnP; omega) (by unfold OnP; omega) fun w hw => ?_
      have a1 := u3 w
      have a2 := h2 w
      have a3 : w.val = z.val → clock up w = clock up z := fin_clock up
      rintro ⟨g1, g2⟩
      by_cases hw2 : clock up w = w.val
      · unfold OnP at hw; omega
      · have := a2 ⟨hw2, g1, g2⟩
        unfold OnP at hw; omega
    · push Not at hz
      by_cases hp : clock up p = p.val
      · refine E0_mk up p.val hpq (by omega) (by unfold OnP; omega) (by unfold OnP; omega) fun w hw => ?_
        have a1 := hz w
        rintro ⟨g1, g2⟩
        by_cases hw2 : clock up w = w.val
        · unfold OnP at hw; omega
        · have := a1 hw2 g1; omega
      · refine E0_mk up (p.val - 1) hpq (by omega) (by unfold OnP; omega) (by unfold OnP; omega) fun w hw => ?_
        have a1 := hz w
        rintro ⟨g1, g2⟩
        by_cases hw2 : clock up w = w.val
        · unfold OnP at hw; omega
        · have := a1 hw2 g1; omega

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

/-- clock values: the position `J` of the vertex with label `j` -/
def Clk (M j J : ℕ) : Prop := (J = j ∧ j ≤ M) ∨ (0 < j ∧ j < M ∧ J + j = 2 * M)

/-- the same as `Cyc`, for numbers -/
def CycN (a b c : ℕ) : Prop := (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)

lemma quad4 {P Q R S : ℕ} (h1 : CycN P Q R) (h2 : CycN R S P) :
    (P < Q ∧ Q < R ∧ R < S) ∨ (Q < R ∧ R < S ∧ S < P) ∨ (R < S ∧ S < P ∧ P < Q) ∨
    (S < P ∧ P < Q ∧ Q < R) := by
  unfold CycN at *; omega

set_option maxHeartbeats 1000000 in
lemma wit_up {M p q r s L Q R S LL : ℕ} (hp : 0 < p ∧ p < M) (cr : Clk M r R) (cq : Clk M q Q)
    (cs : Clk M s S) (cL : Clk M L LL)
    (one : (q < p ∧ p < r ∧ p < s) ∨ (r < p ∧ p < q ∧ p < s) ∨ (s < p ∧ p < q ∧ p < r))
    (hL : p < L) (lL : L = M ∨ LL ≠ L)
    (lr : (r = M ∨ R ≠ r) → p < r → L ≤ r) (ls : (s = M ∨ S ≠ s) → p < s → L ≤ s)
    (er : L = r → LL = R) (es : L = s → LL = S)
    (hQ : (p < Q ∧ Q < R ∧ R < S) ∨ (Q < R ∧ R < S ∧ S < p) ∨ (R < S ∧ S < p ∧ p < Q) ∨
      (S < p ∧ p < Q ∧ Q < R)) : LL = R ∨ CycN R LL S := by
  unfold CycN
  have hLL : M ≤ LL ∧ LL ≤ 2 * M := by unfold Clk at cL; omega
  rcases hQ with hQ | hQ | hQ | hQ <;> rcases cr with cr | cr <;> rcases cs with cs | cs <;>
    rcases cL with cL | cL <;> unfold Clk at cq <;> omega

set_option maxHeartbeats 2000000 in
lemma wit_low {M p q r s b U L P Q R S UU LL : ℕ} (hb : p < b ∧ b < M)
    (cp : Clk M p P) (cq : Clk M q Q) (cr : Clk M r R) (cs : Clk M s S)
    (cU : UU = U) (cL : Clk M L LL)
    (one : (q = b ∧ b < r ∧ b < s ∧ Q ≠ q) ∨ (r = b ∧ b < q ∧ b < s ∧ R ≠ r) ∨
      (s = b ∧ b < q ∧ b < r ∧ S ≠ s))
    (hU : U < b) (hL : b < L) (lL : L = M ∨ LL ≠ L)
    (up' : P = p → p ≤ U) (uq : Q = q → q ≤ b → q ≤ U)
    (lr : (r = M ∨ R ≠ r) → b < r → L ≤ r) (ls : (s = M ∨ S ≠ s) → b < s → L ≤ s)
    (lq : (q = M ∨ Q ≠ q) → b < q → L ≤ q)
    (ep : U = p → UU = P) (er : L = r → LL = R) (es : L = s → LL = S) (eq : L = q → LL = Q)
    (hQ : (P < Q ∧ Q < R ∧ R < S) ∨ (Q < R ∧ R < S ∧ S < P) ∨ (R < S ∧ S < P ∧ P < Q) ∨
      (S < P ∧ P < Q ∧ Q < R)) : (UU = P ∨ CycN P UU Q) ∧ (LL = R ∨ CycN R LL S) := by
  unfold CycN
  have hLL : M ≤ LL ∧ LL ≤ 2 * M := by unfold Clk at cL; omega
  constructor
  · clear lr ls lq er es eq lL cL hL hLL
    rcases one with one | one | one <;> rcases hQ with hQ | hQ | hQ | hQ <;>
      rcases cp with cp | cp <;> rcases cq with cq | cq <;>
      unfold Clk at cr cs <;> omega
  · clear up' uq ep cU hU
    rcases one with one | one | one <;> rcases hQ with hQ | hQ | hQ | hQ <;>
      rcases cr with cr | cr <;> rcases cs with cs | cs <;> rcases cL with cL | cL <;>
      unfold Clk at cp cq <;> omega

lemma smaller_wit (up : Fin (M + 1) → Bool) {p q r s : Fin (M + 1)}
    (hQ : Quad (clock up) p q r s) (h : IsSmaller up p q r s) : Wit (clock up) (E0 up) p q r s := by
  obtain ⟨a, b, ha, hb, hab, hmin, hif⟩ := h
  have hne := quad_ne hQ
  have hab : a.val < b.val := hab
  have mp := hmin p (Or.inl rfl); have mq := hmin q (Or.inr (Or.inl rfl))
  have mr := hmin r (Or.inr (Or.inr (Or.inl rfl))); have ms := hmin s (Or.inr (Or.inr (Or.inr rfl)))
  have ip := p.isLt; have iq := q.isLt; have ir := r.isLt; have is := s.isLt
  simp only [Fin.lt_def, Fin.ext_iff, ne_eq] at mp mq mr ms ha hb hne hif
  clear hmin
  have hbM : b.val < M := by omega
  obtain ⟨U, u1, u2, u3⟩ := last_up up (b.val + 1) (by omega)
  obtain ⟨L, l1, l2, l3⟩ := first_low up b.val hbM
  have hUL : E0 up U L := by
    refine E0_mk up b.val (by omega) hbM (by unfold OnP; omega) (by unfold OnP; omega) fun z hz => ?_
    have a1 := u3 z; have a2 := l3 z
    unfold OnP at hz; omega
  suffices hs : (Ico' (clock up) p q U ∧ Ico' (clock up) r s L) ∨
      (Ico' (clock up) p q L ∧ Ico' (clock up) r s U) by
    rcases hs with hs | hs
    · exact ⟨U, L, hUL, hs⟩
    · exact ⟨L, U, E0_symm up hUL, hs⟩
  have upb := up_iff up b (by omega) hbM
  have cL : Clk M L.val (clock up L) := clock_or up L
  have cp : Clk M p.val (clock up p) := clock_or up p
  have cq : Clk M q.val (clock up q) := clock_or up q
  have cr : Clk M r.val (clock up r) := clock_or up r
  have cs : Clk M s.val (clock up s) := clock_or up s
  have ub : clock up b = b.val → U.val = b.val := fun h => by
    have := u3 b h (by omega); omega
  have ub' : clock up b ≠ b.val → U.val < b.val := fun h => by
    have : U.val = b.val → clock up U = clock up b := fin_clock up
    omega
  have o1 := quad4 hQ.1 hQ.2
  have o2 := quad4 hQ.2 hQ.1
  have fb : ∀ z : Fin (M + 1), b.val = z.val → clock up b = clock up z := fun z => fin_clock up
  have fL : ∀ z : Fin (M + 1), L.val = z.val → clock up L = clock up z := fun z => fin_clock up
  have fU : ∀ z : Fin (M + 1), U.val = z.val → clock up U = clock up z := fun z => fin_clock up
  by_cases hub : up b = true
  · have hb1 := upb.1 hub
    have hU := ub hb1
    rw [ite_eq_left hub] at hif
    rcases hif with hif | hif
    · left
      have hbp : b = p := Fin.ext hif
      subst hbp
      have hUb : U = b := Fin.ext hU
      refine ⟨Or.inl (by rw [hUb]), ?_⟩
      rw [hb1] at o1
      exact wit_up ⟨by omega, hbM⟩ cr cq cs cL (by omega) l2 l1 (l3 r) (l3 s) (fL r) (fL s) o1
    · right
      have hbp : b = r := Fin.ext hif
      subst hbp
      have hUb : U = b := Fin.ext hU
      refine ⟨?_, Or.inl (by rw [hUb])⟩
      rw [hb1] at o2
      exact wit_up ⟨by omega, hbM⟩ cp cs cq cL (by omega) l2 l1 (l3 p) (l3 q) (fL p) (fL q) o2
  · have hb1 := mt upb.2 hub
    have hU := ub' hb1
    rw [ite_eq_right hub] at hif
    have gq := fb q; have gr := fb r; have gs := fb s; have gp := fb p
    rcases hif with hif | hif
    · left
      have hbp : a = p := Fin.ext hif
      subst hbp
      exact wit_low (b := b.val) ⟨hab, hbM⟩ cp cq cr cs u1 cL (by omega) hU l2 l1
        (fun h => u3 a h (by omega)) (fun h h' => u3 q h (by omega)) (l3 r) (l3 s) (l3 q)
        (fU a) (fL r) (fL s) (fL q) o1
    · right
      have hbp : a = r := Fin.ext hif
      subst hbp
      exact (wit_low (b := b.val) ⟨hab, hbM⟩ cr cs cp cq u1 cL (by omega) hU l2 l1
        (fun h => u3 a h (by omega)) (fun h h' => u3 s h (by omega)) (l3 p) (l3 q) (l3 s)
        (fU a) (fL p) (fL q) (fL s) o2).symm

end labels
end Swarm
