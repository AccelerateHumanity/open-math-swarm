
/-! ### Clique cuts -/

/-- `x` and `y` are joined by an undirected path avoiding `K`. -/
def C (r : V → V → Prop) (K : Finset V) : V → V → Prop :=
  Relation.ReflTransGen (fun a b => (r a b ∨ r b a) ∧ a ∉ K ∧ b ∉ K)

lemma C.symm {K : Finset V} {x y : V} (h : C r K x y) : C r K y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head ⟨h.1.symm, h.2.2, h.2.1⟩ ih

lemma C.trans {K : Finset V} {x y z : V} (h : C r K x y) (h' : C r K y z) : C r K x z :=
  Relation.ReflTransGen.trans h h'

lemma C.one {K : Finset V} {x y : V} (h : r x y ∨ r y x) (hx : x ∉ K) (hy : y ∉ K) : C r K x y :=
  .single ⟨h, hx, hy⟩

lemma C.notMem {K : Finset V} {x y : V} (h : C r K x y) (hx : x ∉ K) : y ∉ K := by
  induction h with
  | refl => exact hx
  | tail _ h _ => exact h.2.2

lemma C.inv {K X : Finset V} {x y : V} (h : C r K x y) (hx : x ∈ X)
    (hc : ∀ a b, a ∈ X → a ∉ K → b ∉ K → (r a b ∨ r b a) → b ∈ X) : y ∈ X := by
  induction h with
  | refl => exact hx
  | tail _ h ih => exact hc _ _ ih h.2.1 h.2.2 h.1

/-- A clique all of whose vertices have a neighbour in each component of the complement. -/
def IsCut (r : V → V → Prop) (K : Finset V) : Prop :=
  (∀ u ∈ K, ∀ u' ∈ K, u ≠ u' → r u u') ∧
  ∀ x, x ∉ K → ∀ u ∈ K, ∃ y, C r K x y ∧ y ∉ K ∧ (r y u ∨ r u y)

lemma IsCut.conn {K K' : Finset V} (hK : IsCut r K) {a b : V} (ha : a ∈ K) (hb : b ∈ K)
    (ha' : a ∉ K') (hb' : b ∉ K') : C r K' a b := by
  by_cases e : a = b
  · subst e; exact .refl
  · exact C.one (Or.inl (hK.1 a ha b hb e)) ha' hb'

/-- Components of `V - K` missing `K' \ K` stay connected in `V - K'`. -/
lemma par1 {K K' : Finset V} (hK' : IsCut r K') {u' y z : V}
    (hu' : u' ∈ K') (hu'K : u' ∉ K) (hy : y ∉ K) (hn : ¬ C r K y u') (hz : C r K y z) :
    C r K' y z ∧ z ∉ K' := by
  have av : ∀ z, C r K y z → z ∉ K' := fun z hz hzK =>
    hn (hz.trans (hK'.conn hzK hu' (hz.notMem hy) hu'K))
  induction hz with
  | refl => exact ⟨.refl, av _ .refl⟩
  | tail h1 h ih => exact ⟨ih.1.tail ⟨h.1, ih.2, av _ (h1.tail h)⟩, av _ (h1.tail h)⟩

lemma par2 {K K' : Finset V} (hK : IsCut r K) (hK' : IsCut r K') {u u' y : V}
    (hu' : u' ∈ K') (hu'K : u' ∉ K) (hy : y ∉ K) (hn : ¬ C r K y u')
    (hu : u ∈ K) (huK' : u ∉ K') : C r K' y u := by
  obtain ⟨z, h1, h2, h3⟩ := hK.2 y hy u hu
  have := par1 hK' hu' hu'K hy hn h1
  exact this.1.trans (C.one h3 this.2 huK')

lemma par3 {K K' : Finset V} (hK' : IsCut r K') {u' y : V}
    (hu' : u' ∈ K') (hu'K : u' ∉ K) (hy : y ∉ K) (hn : ¬ C r K y u') : ∃ u ∈ K, u ∉ K' := by
  by_contra hc
  push Not at hc
  have hyK' : y ∉ K' := (par1 hK' hu' hu'K hy hn .refl).2
  obtain ⟨z, h1, h2, h3⟩ := hK'.2 y hyK' u' hu'
  have h4 : C r K y z :=
    Relation.ReflTransGen.mono (fun a b h => ⟨h.1, fun k => h.2.1 (hc _ k), fun k => h.2.2 (hc _ k)⟩) _ _ h1
  exact hn (h4.trans (C.one h3 (fun k => h2 (hc _ k)) hu'K))

/-- An uncrossed bad pair. -/
def Unc (r Bad : V → V → Prop) (K : Finset V) (w z : V) : Prop :=
  w ∉ K ∧ z ∉ K ∧ C r K w z ∧ Bad w z

/-- `x` lies in a component containing an uncrossed bad pair. -/
def Bg (r Bad : V → V → Prop) (K : Finset V) (x : V) : Prop :=
  ∃ w z, Unc r Bad K w z ∧ C r K x w

/-- The small side of a cut. -/
noncomputable def Sm (r Bad : V → V → Prop) (K : Finset V) : Finset V :=
  {x | x ∉ K ∧ ¬ Bg r Bad K x}

lemma mem_Sm {Bad : V → V → Prop} {K : Finset V} {x : V} :
    x ∈ Sm r Bad K ↔ x ∉ K ∧ ¬ Bg r Bad K x := by simp [Sm]

lemma Bg.conn {Bad : V → V → Prop} {K : Finset V} {x y : V} (h : Bg r Bad K x) (hc : C r K y x) :
    Bg r Bad K y := by
  obtain ⟨w, z, a, b⟩ := h; exact ⟨w, z, a, hc.trans b⟩

/-- Every cut has exactly one big component. -/
def Ori (r Bad : V → V → Prop) : Prop :=
  ∀ K, IsCut r K → (∃ w z, Unc r Bad K w z) ∧
    ∀ w z w' z', Unc r Bad K w z → Unc r Bad K w' z' → C r K w w'

lemma nest_aux {Bad : V → V → Prop} (ho : Ori r Bad) {K K' : Finset V} (hK : IsCut r K)
    (hK' : IsCut r K') {u u' : V} (hu : u ∈ K) (huK' : u ∉ K') (hu' : u' ∈ K') (hu'K : u' ∉ K)
    (hs : u' ∈ Sm r Bad K) : Sm r Bad K' ⊂ Sm r Bad K := by
  rw [mem_Sm] at hs
  obtain ⟨⟨w, z, hw⟩, -⟩ := ho K hK
  have hwu : ¬ C r K w u' := fun h => hs.2 ⟨w, z, hw, h.symm⟩
  have p1 := par1 hK' hu' hu'K hw.1 hwu hw.2.2.1
  have p0 := par1 hK' hu' hu'K hw.1 hwu .refl
  have p2 := par2 hK hK' hu' hu'K hw.1 hwu hu huK'
  have hB : Bg r Bad K' u := ⟨w, z, ⟨p0.2, p1.2, p1.1, hw.2.2.2⟩, p2.symm⟩
  refine ⟨fun y hy => ?_, fun h => ?_⟩
  · rw [mem_Sm] at hy
    have hyu : ¬ C r K' y u := fun h => hy.2 (hB.conn h)
    have q0 := par1 hK hu huK' hy.1 hyu .refl
    have q2 := par2 hK' hK hu huK' hy.1 hyu hu' hu'K
    rw [mem_Sm]
    exact ⟨q0.2, fun h => hs.2 (h.conn q2.symm)⟩
  · have := h (mem_Sm.2 hs)
    rw [mem_Sm] at this
    exact this.1 hu'

lemma disj_aux {Bad : V → V → Prop} {K K' : Finset V}
    (hK' : IsCut r K') {u' : V} (hu' : u' ∈ K') (hu'K : u' ∉ K)
    (hb : Bg r Bad K u') : ∀ x ∈ K', x ∉ Sm r Bad K := by
  intro x hx hs
  rw [mem_Sm] at hs
  exact hs.2 (hb.conn (hK'.conn hx hu' hs.1 hu'K))

lemma nest {Bad : V → V → Prop} (ho : Ori r Bad) {K K' : Finset V} (hK : IsCut r K)
    (hK' : IsCut r K') (hne : K ≠ K') (h1 : (Sm r Bad K).Nonempty) (h2 : (Sm r Bad K').Nonempty) :
    Sm r Bad K' ⊂ Sm r Bad K ∨ Sm r Bad K ⊂ Sm r Bad K' ∨
    ((∀ x ∈ Sm r Bad K, x ∉ Sm r Bad K') ∧ (∀ x ∈ K', x ∉ Sm r Bad K) ∧
      (∀ x ∈ K, x ∉ Sm r Bad K')) := by
  -- a vertex not joined to a given one
  have other : ∀ K, IsCut r K → (Sm r Bad K).Nonempty → ∀ u, u ∉ K → ∃ y, y ∉ K ∧ ¬ C r K y u := by
    intro K hK ⟨s, hs⟩ u hu
    rw [mem_Sm] at hs
    obtain ⟨⟨w, z, hw⟩, -⟩ := ho K hK
    by_cases h : C r K s u
    · exact ⟨w, hw.1, fun h' => hs.2 ⟨w, z, hw, h.trans h'.symm⟩⟩
    · exact ⟨s, hs.1, h⟩
  have key : ∃ u ∈ K, u ∉ K' := by
    by_contra hc
    push Not at hc
    obtain ⟨u', hu', hu'K⟩ : ∃ u' ∈ K', u' ∉ K := by
      by_contra hc'
      push Not at hc'
      exact hne (Subset.antisymm hc hc')
    obtain ⟨y, hy, hyn⟩ := other K hK h1 u' hu'K
    obtain ⟨u, a, b⟩ := par3 hK' hu' hu'K hy hyn
    exact b (hc u a)
  have key' : ∃ u' ∈ K', u' ∉ K := by
    obtain ⟨u, hu, huK⟩ := key
    obtain ⟨y, hy, hyn⟩ := other K' hK' h2 u huK
    exact par3 hK hu huK hy hyn
  obtain ⟨u, hu, huK'⟩ := key
  obtain ⟨u', hu', hu'K⟩ := key'
  by_cases c1 : u' ∈ Sm r Bad K
  · exact Or.inl (nest_aux ho hK hK' hu huK' hu' hu'K c1)
  by_cases c2 : u ∈ Sm r Bad K'
  · exact Or.inr (Or.inl (nest_aux ho hK' hK hu' hu'K hu huK' c2))
  have b1 : Bg r Bad K u' := by
    by_contra h; exact c1 (mem_Sm.2 ⟨hu'K, h⟩)
  have b2 : Bg r Bad K' u := by
    by_contra h; exact c2 (mem_Sm.2 ⟨huK', h⟩)
  refine Or.inr (Or.inr ⟨fun x hx hx' => ?_, disj_aux hK' hu' hu'K b1, disj_aux hK hu huK' b2⟩)
  rw [mem_Sm] at hx hx'
  have hn : ¬ C r K x u' := fun h => hx.2 (b1.conn h)
  exact hx'.2 (b2.conn (par2 hK hK' hu' hu'K hx.1 hn hu huK'))

/-- Cuts with inclusion-maximal nonempty small side. -/
def MaxCut (r Bad : V → V → Prop) (K : Finset V) : Prop :=
  IsCut r K ∧ (Sm r Bad K).Nonempty ∧ ∀ K', IsCut r K' → ¬ Sm r Bad K ⊂ Sm r Bad K'

lemma exists_max {Bad : V → V → Prop} {K : Finset V} (hK : IsCut r K) {x : V}
    (hx : x ∈ Sm r Bad K) : ∃ K', MaxCut r Bad K' ∧ x ∈ Sm r Bad K' := by
  obtain ⟨K', hK', hmax⟩ := exists_max_image
    ({K' : Finset V | IsCut r K' ∧ x ∈ Sm r Bad K'} : Finset (Finset V))
    (fun K' => #(Sm r Bad K')) ⟨K, by simp [hK, hx]⟩
  simp only [mem_filter, mem_univ, true_and] at hK' hmax
  refine ⟨K', ⟨hK'.1, ⟨x, hK'.2⟩, fun K2 h2 hs => ?_⟩, hK'.2⟩
  have := hmax K2 ⟨h2, hs.1 hK'.2⟩
  have := card_lt_card hs
  omega

/-- Vertices in no small side. -/
def Mid (r Bad : V → V → Prop) (x : V) : Prop := ∀ K, IsCut r K → x ∉ Sm r Bad K

lemma MaxCut.sub_mid {Bad : V → V → Prop} (ho : Ori r Bad) {K : Finset V} (h : MaxCut r Bad K)
    {u : V} (hu : u ∈ K) : Mid r Bad u := by
  intro K1 h1 hs
  obtain ⟨K', h', hs'⟩ := exists_max h1 hs
  by_cases e : K = K'
  · subst e; rw [mem_Sm] at hs'; exact hs'.1 hu
  · rcases nest ho h.1 h'.1 e h.2.1 h'.2.1 with a | a | a
    · exact h'.2.2 K h.1 a
    · exact h.2.2 K' h'.1 a
    · exact a.2.2 u hu hs'

lemma MaxCut.uniq {Bad : V → V → Prop} (ho : Ori r Bad) {K K' : Finset V} (h : MaxCut r Bad K)
    (h' : MaxCut r Bad K') {x : V} (hx : x ∈ Sm r Bad K) (hx' : x ∈ Sm r Bad K') : K = K' := by
  by_contra e
  rcases nest ho h.1 h'.1 e h.2.1 h'.2.1 with a | a | a
  · exact h'.2.2 K h.1 a
  · exact h.2.2 K' h'.1 a
  · exact a.1 x hx hx'

/-- The component of `x` in `V - K`. -/
noncomputable def comp (r : V → V → Prop) (K : Finset V) (x : V) : Finset V := {y | C r K x y}

lemma mem_comp {K : Finset V} {x y : V} : y ∈ comp r K x ↔ C r K x y := by simp [comp]

/-- A branch: gate `K` and hanging set `X` (possibly both empty). -/
structure Br (r Bad : V → V → Prop) (K X : Finset V) : Prop where
  cl : ∀ u ∈ K, ∀ u' ∈ K, u ≠ u' → r u u'
  mid : ∀ u ∈ K, Mid r Bad u
  nmid : ∀ x ∈ X, ¬ Mid r Bad x
  dis : ∀ x ∈ X, x ∉ K
  clo : ∀ x y, x ∈ X → y ∉ X → (r x y ∨ r y x) → y ∈ K

lemma br_empty (Bad : V → V → Prop) : Br r Bad ∅ ∅ := ⟨by simp, by simp, by simp, by simp, by simp⟩

lemma br_comp {Bad : V → V → Prop} (ho : Ori r Bad) {K : Finset V} (h : MaxCut r Bad K) {x : V}
    (hx : x ∈ Sm r Bad K) : Br r Bad K (comp r K x) := by
  have hx' := mem_Sm.1 hx
  refine ⟨h.1.1, fun u hu => h.sub_mid ho hu, fun y hy hm => ?_, fun y hy => ?_, fun y z hy hz hr => ?_⟩
  · rw [mem_comp] at hy
    exact hm K h.1 (mem_Sm.2 ⟨hy.notMem hx'.1, fun hb => hx'.2 (hb.conn hy)⟩)
  · rw [mem_comp] at hy; exact hy.notMem hx'.1
  · rw [mem_comp] at hy hz
    by_contra hzK
    exact hz (hy.trans (C.one hr (hy.notMem hx'.1) hzK))
