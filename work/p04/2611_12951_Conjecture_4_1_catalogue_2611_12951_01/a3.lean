
/-! ### Mass estimates -/

lemma nmc {S : Finset V} {x : V} : x ∉ Sᶜ ↔ x ∈ S := by rw [mem_compl, not_not]

/-- `X` is attached to the rest of the digraph only through the clique `K`. -/
def Piece (r : V → V → Prop) (K X : Finset V) : Prop :=
  (∀ u ∈ K, ∀ u' ∈ K, u ≠ u' → r u u') ∧ (∀ x ∈ X, x ∉ K) ∧
  ∀ x y, x ∈ X → y ∉ X → (r x y ∨ r y x) → y ∈ K

lemma Piece.co {K X : Finset V} (h : Piece r K X) : Piece r K (X ∪ K)ᶜ := by
  refine ⟨h.1, fun x hx hK => ?_, fun x y hx hy hr => ?_⟩
  · simp only [mem_compl, mem_union, not_or] at hx; exact hx.2 hK
  · simp only [mem_compl, mem_union, not_or, not_and, not_not] at hx hy
    by_cases hyX : y ∈ X
    · exact absurd (h.2.2 y x hyX hx.1 hr.symm) hx.2
    · exact hy hyX

lemma Piece.flip {K X : Finset V} (h : Piece r K X) : Piece (fun x y => r y x) K X :=
  ⟨fun u hu u' hu' ne => h.1 u' hu' u hu ne.symm, h.2.1, fun x y hx hy hr => h.2.2 x y hx hy hr.symm⟩

lemma DD.gate (h : DD r d N) {K X : Finset V} (hp : Piece r K X) {w : V} (hw : w ∉ X) :
    ∀ n x, x ∈ X → d w x = n → ∃ u ∈ K, d w x = d w u + d u x := by
  intro n
  induction n with
  | zero => intro x hx e; exact absurd ((h.eq0 _ _ e) ▸ hx) hw
  | succ n ih =>
    intro x hx e
    obtain ⟨z, h1, h2⟩ := h.pred _ _ _ e
    have hzx := h.step _ _ h2
    by_cases hz : z ∈ X
    · obtain ⟨u, hu, e'⟩ := ih z hz h1
      refine ⟨u, hu, ?_⟩
      have := h.tri w u x; have := h.tri u z x; omega
    · refine ⟨z, hp.2.2 x z hx hz (Or.inr h2), ?_⟩
      have := h.tri w z x; omega

lemma DD.cl1 (h : DD r d N) {K : Finset V} (hc : ∀ u ∈ K, ∀ u' ∈ K, u ≠ u' → r u u') {u u' : V}
    (hu : u ∈ K) (hu' : u' ∈ K) : d u u' ≤ 1 := by
  by_cases e : u = u'
  · subst e; rw [h.self]; omega
  · exact h.step _ _ (hc u hu u' hu' e)

lemma DD.pos (h : DD r d N) {x y : V} (e : x ≠ y) : 1 ≤ d x y := by
  by_contra hc
  exact e (h.eq0 _ _ (by omega))

/-- Geodesics between outside vertices avoid a piece. -/
lemma DD.stay (h : DD r d N) {K X : Finset V} (hp : Piece r K X) {w z x : V} (hw : w ∉ X)
    (hz : z ∉ X) (e : d w x + d x z = d w z) : x ∉ X := by
  intro hx
  obtain ⟨u, hu, e1⟩ := h.gate hp hw _ x hx rfl
  obtain ⟨u', hu', e2⟩ := h.flip.gate hp.flip hz _ x hx rfl
  have h1 := h.pos (x := u) (y := x) (fun e => hp.2.1 x hx (e ▸ hu))
  have h2 := h.pos (x := x) (y := u') (fun e => hp.2.1 x hx (e ▸ hu'))
  have h3 := h.cl1 hp.1 hu hu'
  have := h.tri w u z; have := h.tri u u' z
  omega

lemma DD.onpath (h : DD r d N) (w : V) : ∀ n z, d w z = n → ∀ s ≤ n, ∃ x, d w x = s ∧
    d w x + d x z = d w z := by
  intro n
  induction n with
  | zero => intro z e s hs; exact ⟨w, by rw [h.self]; omega, by rw [h.self]; omega⟩
  | succ n ih =>
    intro z e s hs
    rcases Nat.lt_or_ge n s with hl | hl
    · exact ⟨z, by omega, by rw [h.self]; omega⟩
    · obtain ⟨y, h1, h2⟩ := h.pred _ _ _ e
      obtain ⟨x, a, b⟩ := ih y h1 s hl
      have := h.step _ _ h2; have := h.tri x y z; have := h.tri w x z
      exact ⟨x, a, by omega⟩

lemma DD.lev_ne (h : DD r d N) {K X : Finset V} (hp : Piece r K X) {w z : V} {s : ℕ}
    (hw : w ∈ X ∪ K) (hz : z ∈ X ∪ K) (hs : s ≤ d w z) : (lev d w (X ∪ K) s).Nonempty := by
  obtain ⟨x, a, b⟩ := h.onpath w _ z rfl s hs
  have := h.stay hp.co (w := w) (z := z) (nmc.2 hw) (nmc.2 hz) b
  exact ⟨x, mem_lev.2 ⟨nmc.1 this, a⟩⟩

lemma above_piece {K X : Finset V} (hp : Piece r K X) {w : V} {s : ℕ}
    (hK : (∀ u ∈ K, d w u < s) ∨ (∀ u ∈ K, s < d w u)) :
    ∃ U, Above r d w (X ∪ K) U s := by
  have cl : ∀ x y, x ∉ X ∪ K → y ∈ X ∪ K → (r x y ∨ r y x) → y ∈ K := by
    intro x y hx hy hr
    rw [mem_union, not_or] at hx
    rcases mem_union.1 hy with hy | hy
    · exact absurd (hp.2.2 y x hy hx.1 hr.symm) hx.2
    · exact hy
  rcases hK with hK | hK
  · refine ⟨∅, by simp, by simp, fun x y _ hx hy hr => hK y (cl x y hx hy hr), by simp⟩
  · refine ⟨(X ∪ K)ᶜ, by simp, fun x y hx hy hr => hK y (cl x y (mem_compl.1 hx) hy hr),
      fun x y hx hx' => absurd (nmc.1 hx) hx', fun x y hx hy hy' => absurd (nmc.1 hy') hy⟩

/-- A side of depth at least `g` seen from its gate has at least about `N g / 3` vertices up to depth `g`. -/
lemma DD.mass_side (h : DD r d N) {K X : Finset V} (hp : Piece r K X) {u w : V} {g : ℕ}
    (hu : u ∈ K) (hw : w ∈ X) (hg : g ≤ d u w) :
    (g - 3) * N ≤ 3 * #{x ∈ X | d u x ≤ g} := by
  have hK : ∀ x ∈ K, d u x ≤ 1 := fun x hx => h.cl1 hp.1 hu hx
  have hl : ∀ t, 2 ≤ t → t ≤ g → lev d u (X ∪ K) t = lev d u {x ∈ X | d u x ≤ g} t := by
    intro t h1 h2
    ext x
    simp only [mem_lev, mem_union, mem_filter]
    constructor
    · rintro ⟨hx | hx, e⟩
      · exact ⟨⟨hx, by omega⟩, e⟩
      · have := hK x hx; omega
    · rintro ⟨⟨hx, _⟩, e⟩; exact ⟨Or.inl hx, e⟩
  have := mass_sum (d := d) u {x ∈ X | d u x ≤ g} (Icc 3 (g-1)) N (by
    intro s hs
    rw [mem_Icc] at hs
    refine ⟨by omega, ?_⟩
    obtain ⟨U, hU⟩ := above_piece (d := d) hp (w := u) (s := s)
      (Or.inl fun x hx => by have := hK x hx; omega)
    have := (h.triple (by omega) hU (h.lev_ne hp (mem_union_right _ hu) (mem_union_left _ hw)
      (by omega))).1
    rwa [hl _ (by omega) (by omega), hl _ (by omega) (by omega), hl _ (by omega) (by omega)] at this)
  rw [Nat.card_Icc] at this
  rwa [show g - 1 + 1 - 3 = g - 3 by omega] at this

/-- A piece containing two vertices at distance at least `g`. -/
lemma DD.mass_chain (h : DD r d N) {K X : Finset V} (hp : Piece r K X) {w z : V} {g : ℕ}
    (hw : w ∈ X) (hz : z ∈ X) (hg : g ≤ d w z) : (g - 5) * N ≤ 3 * #X := by
  obtain ⟨S, hS, hc⟩ : ∃ S ⊆ Icc 1 (g-1), g - 5 ≤ #S ∧
      ∀ s ∈ S, (∀ u ∈ K, d w u + 1 < s) ∨ (∀ u ∈ K, s + 1 < d w u) := by
    rcases K.eq_empty_or_nonempty with e | hne
    · exact ⟨Icc 1 (g-1), Subset.refl _, by rw [Nat.card_Icc]; omega, by simp [e]⟩
    · obtain ⟨u, hu, hmin⟩ := exists_min_image K (fun x => d w x) hne
      refine ⟨Icc 1 (g-1) \ Icc (d w u - 1) (d w u + 2), sdiff_subset, ?_, ?_⟩
      · have := le_card_sdiff (Icc (d w u - 1) (d w u + 2)) (Icc 1 (g-1))
        simp only [Nat.card_Icc] at this
        omega
      · intro s hs
        simp only [mem_sdiff, mem_Icc, not_and, not_le] at hs
        by_cases c : d w u - 1 ≤ s
        · left; intro x hx
          have := hs.2 c
          have := h.cl1 hp.1 hu hx; have := h.tri w u x; omega
        · right; intro x hx
          have := hmin x hx; omega
  have hl : ∀ s ∈ S, ∀ t, (t = s - 1 ∨ t = s ∨ t = s + 1) → lev d w (X ∪ K) t = lev d w X t := by
    intro s hs t ht
    have h1 := mem_Icc.1 (hS hs)
    ext x
    simp only [mem_lev, mem_union]
    constructor
    · rintro ⟨hx | hx, e⟩
      · exact ⟨hx, e⟩
      · rcases hc.2 s hs with a | a <;> have := a x hx <;> omega
    · rintro ⟨hx, e⟩; exact ⟨Or.inl hx, e⟩
  have := mass_sum (d := d) w X S N (by
    intro s hs
    have h1 := mem_Icc.1 (hS hs)
    refine ⟨h1.1, ?_⟩
    obtain ⟨U, hU⟩ := above_piece (d := d) hp (w := w) (s := s) (by
      rcases hc.2 s hs with a | a
      · left; intro x hx; have := a x hx; omega
      · right; intro x hx; have := a x hx; omega)
    have := (h.triple h1.1 hU (h.lev_ne hp (mem_union_left _ hw) (mem_union_left _ hz)
      (by omega))).1
    rwa [hl s hs _ (by simp), hl s hs _ (by simp), hl s hs _ (by simp)] at this)
  have := Nat.mul_le_mul_right N hc.1
  omega

lemma DD.exitL (h : DD r d N) {L : Finset V} {b : V} (hb : b ∈ L) : ∀ n y, y ∉ L → d b y = n →
    ∃ b0 ∈ L, ∃ a, a ∉ L ∧ r b0 a ∧ C r L y a := by
  intro n
  induction n with
  | zero => intro y hy e; exact absurd ((h.eq0 _ _ e) ▸ hb) hy
  | succ n ih =>
    intro y hy e
    obtain ⟨z, h1, h2⟩ := h.pred _ _ _ e
    by_cases hz : z ∈ L
    · exact ⟨z, hz, y, hy, h2, .refl⟩
    · obtain ⟨b0, hb0, a, ha, hr, hc⟩ := ih z hz h1
      exact ⟨b0, hb0, a, ha, hr, (C.one (Or.inr h2) hy hz).trans hc⟩

lemma DD.enterL (h : DD r d N) {L : Finset V} {b : V} (hb : b ∈ L) : ∀ n y, y ∉ L → d y b = n →
    ∃ b0 ∈ L, ∃ a, a ∉ L ∧ r a b0 ∧ C r L y a := by
  intro n
  induction n with
  | zero => intro y hy e; exact absurd ((h.eq0 _ _ e) ▸ hb) hy
  | succ n ih =>
    intro y hy e
    obtain ⟨z, h1, h2⟩ := h.succ _ _ _ e
    by_cases hz : z ∈ L
    · exact ⟨z, hz, y, hy, h1, .refl⟩
    · obtain ⟨b0, hb0, a, ha, hr, hc⟩ := ih z hz h2
      exact ⟨b0, hb0, a, ha, hr, (C.one (Or.inl h1) hy hz).trans hc⟩

/-- A tight level is a cut separating what is before from what is after. -/
lemma DD.tight (h : DD r d N) {w : V} {Z U : Finset V} {s : ℕ} (hs : 1 ≤ s)
    (hU : Above r d w Z U s) (hne : (lev d w Z s).Nonempty)
    (ht : #(lev d w Z (s-1)) + #(lev d w Z s) + #(lev d w Z (s+1)) ≤ N) :
    IsCut r (lev d w Z s) ∧ ∀ x y, x ∉ bey d w Z U s → y ∈ bey d w Z U s →
      ¬ C r (lev d w Z s) x y := by
  obtain ⟨-, t1, hin, hout⟩ := h.triple hs hU hne
  obtain ⟨a1, a2, a3, a4⟩ := t1 ht
  have hLX : lev d w Z s ⊆ bey d w Z U s := by
    intro x hx; rw [mem_lev] at hx
    simp only [bey, mem_union, mem_filter]; exact Or.inl ⟨hx.1, hx.2.ge⟩
  have inv1 : ∀ x y, C r (lev d w Z s) x y → x ∈ bey d w Z U s → y ∈ bey d w Z U s := by
    intro x y hc hx
    refine hc.inv hx fun a b ha haL hbL hr => ?_
    by_contra hb
    rcases hr with hr | hr
    · exact haL (a4 a b ha hb hr)
    · exact haL (hin b a hb ha hr).2
  refine ⟨⟨a1, fun y hy b hb => ?_⟩, fun x y hx hy hc => hx (inv1 y x hc.symm hy)⟩
  by_cases hyX : y ∈ bey d w Z U s
  · obtain ⟨b0, hb0, a, ha, hr, hc⟩ := h.exitL hb _ y hy rfl
    have haX := inv1 _ _ hc hyX
    rcases hout b0 a hb0 haX hr with e | e
    · exact absurd e ha
    · exact ⟨a, hc, ha, Or.inr (a3 b hb a e)⟩
  · obtain ⟨b0, hb0, a, ha, hr, hc⟩ := h.enterL hb _ y hy rfl
    have haX : a ∉ bey d w Z U s := fun e => hyX (inv1 _ _ hc.symm e)
    exact ⟨a, hc, ha, Or.inl (a2 a (hin a b0 haX (hLX hb0) hr).1 b hb)⟩

lemma Br.piece {Bad : V → V → Prop} {K X : Finset V} (h : Br r Bad K X) : Piece r K X :=
  ⟨h.cl, h.dis, h.clo⟩

lemma DD.im2 (h : DD r d N) {K : Finset V} (hc : ∀ u ∈ K, ∀ u' ∈ K, u ≠ u' → r u u') (w : V) :
    #(K.image (d w)) ≤ 2 := by
  rcases K.eq_empty_or_nonempty with e | hne
  · simp [e]
  · obtain ⟨u, hu, hmin⟩ := exists_min_image K (fun x => d w x) hne
    calc #(K.image (d w)) ≤ #({d w u, d w u + 1} : Finset ℕ) := by
          apply card_le_card
          intro t ht
          obtain ⟨x, hx, rfl⟩ := mem_image.1 ht
          have := hmin x hx; have := h.cl1 hc hu hx; have := h.tri w u x
          simp only [mem_insert, mem_singleton]; omega
      _ ≤ 2 := card_le_two

/-- The middle region has no tight level. -/
lemma DD.mass_mid (h : DD r d N) {Bad : V → V → Prop} (ho : Ori r Bad)
    {K1 X1 K2 X2 K3 X3 : Finset V} (b1 : Br r Bad K1 X1) (b2 : Br r Bad K2 X2)
    (b3 : Br r Bad K3 X3) {x x' : V} (hx : Mid r Bad x) (hx' : Mid r Bad x') :
    (d x x' - 7) * (N + 1) ≤ 3 * #(X1 ∪ X2 ∪ X3)ᶜ := by
  set Z := (X1 ∪ X2 ∪ X3)ᶜ with hZ
  set BB : Finset (Finset V × Finset V) := {(K1, X1), (K2, X2), (K3, X3)} with hBB
  have hBr : ∀ p ∈ BB, Br r Bad p.1 p.2 := by
    intro p hp
    simp only [hBB, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hnZ : ∀ y, y ∉ Z ↔ ∃ p ∈ BB, y ∈ p.2 := by
    intro y; rw [hZ, nmc]; simp [hBB, or_assoc]
  have midZ : ∀ y, Mid r Bad y → y ∈ Z := by
    intro y hy; by_contra hc
    obtain ⟨p, hp, hyp⟩ := (hnZ y).1 hc
    exact (hBr p hp).nmid y hyp hy
  set S := Icc 1 (d x x' - 1) \ (K1.image (d x) ∪ K2.image (d x) ∪ K3.image (d x)) with hS
  have hScard : d x x' - 7 ≤ #S := by
    have := le_card_sdiff (K1.image (d x) ∪ K2.image (d x) ∪ K3.image (d x)) (Icc 1 (d x x' - 1))
    have := card_union_le (K1.image (d x) ∪ K2.image (d x)) (K3.image (d x))
    have := card_union_le (K1.image (d x)) (K2.image (d x))
    have := h.im2 b1.cl x; have := h.im2 b2.cl x; have := h.im2 b3.cl x
    rw [← hS] at *
    rw [Nat.card_Icc] at *
    omega
  have hSK : ∀ s ∈ S, ∀ p ∈ BB, ∀ u ∈ p.1, d x u ≠ s := by
    intro s hs p hp u hu e
    simp only [hS, mem_sdiff, mem_union, mem_image, not_or, not_exists, not_and] at hs
    simp only [hBB, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact hs.2.1.1 u hu e
    · exact hs.2.1.2 u hu e
    · exact hs.2.2 u hu e
  have := mass_sum (d := d) x Z S (N+1) (by
    intro s hs
    have hs1 := mem_Icc.1 (mem_sdiff.1 hs).1
    refine ⟨hs1.1, ?_⟩
    have hU : Above r d x Z {y | ∃ p ∈ BB, y ∈ p.2 ∧ ∀ u ∈ p.1, s < d x u} s := by
      refine ⟨fun y hy => ?_, fun y z hy hz hr => ?_, fun y z hy hyZ hz hr => ?_,
        fun y z hy hz hz' hr => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hy
        obtain ⟨p, hp, hyp, _⟩ := hy
        exact (hnZ y).2 ⟨p, hp, hyp⟩
      · simp only [mem_filter, mem_univ, true_and] at hy
        obtain ⟨p, hp, hyp, hl⟩ := hy
        exact hl z ((hBr p hp).clo y z hyp (fun e => (hnZ z).2 ⟨p, hp, e⟩ hz) hr)
      · simp only [mem_filter, mem_univ, true_and, not_exists, not_and, not_forall, not_lt] at hy
        obtain ⟨p, hp, hyp⟩ := (hnZ y).1 hyZ
        obtain ⟨u, hu, hus⟩ := hy p hp hyp
        have hzK := (hBr p hp).clo y z hyp (fun e => (hnZ z).2 ⟨p, hp, e⟩ hz) hr
        have := hSK s hs p hp u hu
        have := hSK s hs p hp z hzK
        have := h.cl1 (hBr p hp).cl hu hzK; have := h.tri x u z
        omega
      · simp only [mem_filter, mem_univ, true_and] at hy hz'
        obtain ⟨p, hp, hyp, hl⟩ := hy
        have hzp : z ∉ p.2 := fun e => hz' ⟨p, hp, e, hl⟩
        have := (hBr p hp).clo y z hyp hzp hr
        exact hz (midZ z ((hBr p hp).mid z this))
    have hne : (lev d x Z s).Nonempty := by
      obtain ⟨y, a, b⟩ := h.onpath x _ x' rfl s (by omega)
      refine ⟨y, mem_lev.2 ⟨?_, a⟩⟩
      by_contra hc
      obtain ⟨p, hp, hyp⟩ := (hnZ y).1 hc
      exact h.stay (hBr p hp).piece (fun e => (hBr p hp).nmid x e hx)
        (fun e => (hBr p hp).nmid x' e hx') b hyp
    by_contra hlt
    obtain ⟨hcut, hsep⟩ := h.tight hs1.1 hU hne (by omega)
    have hxL : x ∉ lev d x Z s := by rw [mem_lev, h.self]; omega
    have hx'L : x' ∉ lev d x Z s := by rw [mem_lev]; omega
    have hxb : x ∉ bey d x Z {y | ∃ p ∈ BB, y ∈ p.2 ∧ ∀ u ∈ p.1, s < d x u} s := by
      intro e
      rcases mem_union.1 e with e | e
      · have := (mem_filter.1 e).2; rw [h.self] at this; omega
      · exact hU.1 x e (midZ x hx)
    have hx'b : x' ∈ bey d x Z {y | ∃ p ∈ BB, y ∈ p.2 ∧ ∀ u ∈ p.1, s < d x u} s :=
      mem_union_left _ (mem_filter.2 ⟨midZ x' hx', by omega⟩)
    have g1 : Bg r Bad (lev d x Z s) x := by
      by_contra hc; exact hx _ hcut (mem_Sm.2 ⟨hxL, hc⟩)
    have g2 : Bg r Bad (lev d x Z s) x' := by
      by_contra hc; exact hx' _ hcut (mem_Sm.2 ⟨hx'L, hc⟩)
    obtain ⟨w1, z1, q1, c1⟩ := g1
    obtain ⟨w2, z2, q2, c2⟩ := g2
    exact hsep x x' hxb hx'b ((c1.trans ((ho _ hcut).2 _ _ _ _ q1 q2)).trans c2.symm))
  have := Nat.mul_le_mul_right (N+1) hScard
  omega
