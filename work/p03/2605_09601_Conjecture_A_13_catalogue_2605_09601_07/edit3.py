s=open('c1.lean').read()
s=s.replace("""ih (x' w) hw.2 ((lin _ _).2 hw) hw3 (ht'.symm _ _ hw2) (ht'.symm _ _ h1) h'
      ((lin _ _).2 ⟨by omega, hu2⟩) ?_ rfl""","""ih (x' w) hw.2 hw3 (ht'.symm _ _ hw2) (ht'.symm _ _ h1) h' ((lin _ _).2 hw)
      ((lin _ _).2 ⟨by omega, hu2⟩) ?_ rfl""")
s=s.replace("""end core
end Swarm
""","""/-- equality of unordered pairs -/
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

/-- every inner diagonal can be flipped -/
lemma flip_exists (hx : Function.Injective x) (ht : IsTri x t) {p q r s : V} (hQ : Quad x p q r s)
    (h1 : t p q) (h2 : t q r) (h3 : t r s) (h4 : t s p) (h5 : t p r) :
    ∃ t', IsTri x t' ∧ Flip x t t' p q r s := by
  have hne := quad_ne hQ
  have crossQ : ∀ a b, Cross x a b q s → (¬ Cross x p q a b) → (¬ Cross x q r a b) →
      (¬ Cross x r s a b) → (¬ Cross x s p a b) → Same a b p r := by
    intro a b h h6 h7 h8 h9
    obtain ⟨x', hx', hc, hm, hl, -⟩ := quad_lin hx hQ
    have hcr : ∀ a b c d, Cross x a b c d ↔ Cross x' a b c d := by
      intro a b c d; simp only [Cross, hc]
    rw [hcr] at *
    have h6 := mt cross_of h6; have h7 := mt cross_of h7
    have h8 := mt cross_of h8; have h9 := mt cross_of h9
    have h := cross_lin h
    have := hm a; have := hm b
    have : (x' a = x' p ∧ x' b = x' r) ∨ (x' a = x' r ∧ x' b = x' p) := by
      simp only [not_or] at h6 h7 h8 h9
      rcases h with h | h | h | h | h | h | h | h <;> omega
    exact this.imp (fun h => ⟨hx' h.1, hx' h.2⟩) (fun h => ⟨hx' h.1, hx' h.2⟩)
  have csymm : ∀ a b c d, Cross x a b c d → Cross x c d a b := by
    intro a b c d h
    apply cross_of; have := cross_lin h; tauto
  have cswap : ∀ a b c d, Cross x a b c d → Cross x a b d c := by
    intro a b c d h
    apply cross_of; have := cross_lin h; tauto
  have cswap' : ∀ a b c d, Cross x a b c d → Cross x b a c d := by
    intro a b c d h
    apply cross_of; have := cross_lin h; tauto
  have cself : ∀ a b, ¬ Cross x a b a b := by
    intro a b h; have := cross_lin h; omega
  have good : ∀ a b, t a b → ¬ Same a b p r → ¬ Cross x a b q s := fun a b hab hns hcr =>
    hns (crossQ a b hcr (ht.noncross _ _ _ _ h1 hab) (ht.noncross _ _ _ _ h2 hab)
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
      obtain ⟨x', hx', hc', hm, hl, -⟩ := quad_lin hx hQ
      have hcr : ∀ a b c d, Cross x a b c d ↔ Cross x' a b c d := by
        intro a b c d; simp only [Cross, hc']
      rw [hcr] at s1 s2 s3 s4 hc
      have h6 := mt cross_of s1; have h7 := mt cross_of s2
      have h8 := mt cross_of s3; have h9 := mt cross_of s4
      have h := cross_lin hc
      have := hm a; have := hm b
      have : (x' a = x' q ∧ x' b = x' s) ∨ (x' a = x' s ∧ x' b = x' q) := by
        simp only [not_or] at h6 h7 h8 h9
        rcases h with h | h | h | h | h | h | h | h <;> omega
      exact this.imp (fun h => ⟨hx' h.1, hx' h.2⟩) (fun h => ⟨hx' h.1, hx' h.2⟩)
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
end Swarm
""")
open('c1.lean','w').write(s)
