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
