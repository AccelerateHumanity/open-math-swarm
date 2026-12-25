/-! ### Operations which preserve generic independence -/

/-- transport along a bijection of the vertex sets -/
lemma GI.map {V' : Type} [DecidableEq V'] [Fintype V'] {F : Set (Sym2 V)} (h : GI κ F)
    (φ : V ≃ V') : GI κ (Sym2.map φ '' F) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨fun x => p (φ.symm x), fun c hc => ?_⟩
  have := hp (fun e => c (Sym2.map φ e)) ⟨?_, ?_⟩
  · ext e
    have h1 := congrFun this (Sym2.map φ.symm e)
    simp only [Sym2.map_map] at h1
    have h2 : (φ ∘ φ.symm : V' → V') = id := by ext; simp
    rw [h2, Sym2.map_id] at h1
    exact h1
  · intro e he
    rcases hc.1 _ he with ⟨g, hg, hge⟩ | h
    · left
      rwa [← Sym2.map.injective φ.injective hge]
    · right
      induction e with | _ a b =>
      simpa using h
  · intro x k
    have := hc.2 (φ x) k
    rw [← Equiv.sum_comp φ] at this
    simpa using this

/-- Any at most `|κ|` vertices carry a generically independent complete graph. -/
lemma GI_clique {T : Finset V} (hT : T.card ≤ Fintype.card κ) (hκ : 0 < Fintype.card κ) :
    GI κ (cliqueEdges T) := by
  classical
  obtain ⟨g⟩ : Nonempty (T ↪ κ) := Function.Embedding.nonempty_of_card_le (by simpa using hT)
  obtain ⟨k0⟩ : Nonempty κ := Fintype.card_pos_iff.1 hκ
  refine ⟨fun i k => if h : i ∈ T then (if g ⟨i, h⟩ = k then 1 else 0) else 1, fun c hc => ?_⟩
  have hzero : ∀ x y, (x ∈ T → y ∉ T) → x ≠ y → c s(x, y) = 0 := by
    intro x y hxy hne
    by_contra h
    rcases hc.1 _ h with h | h
    · exact hxy (mem_clique.1 h).2.1 (mem_clique.1 h).2.2
    · exact hne (by simpa using h)
  ext e
  induction e with | _ x y =>
  change c s(x, y) = 0
  by_cases hx : x ∈ T
  · by_cases hy : y ∈ T
    · have := hc.2 x (g ⟨y, hy⟩)
      rw [Finset.sum_eq_single y] at this
      · simpa [hy] using this
      · intro z _ hzy
        by_cases hz : z ∈ T
        · have : g ⟨z, hz⟩ ≠ g ⟨y, hy⟩ := fun h => hzy (by simpa using g.injective h)
          simp [hz, this]
        · rw [hzero x z (fun _ => hz) (by rintro rfl; exact hz hx)]; simp
      · simp
    · exact hzero x y (fun _ => hy) (by rintro rfl; exact hy hx)
  · by_cases hxy : x = y
    · subst hxy
      have := hc.2 x k0
      rw [Finset.sum_eq_single x] at this
      · simpa [hx] using this
      · intro z _ hz
        rw [hzero x z (fun h => absurd h hx) hz.symm]; simp
      · simp
    · exact hzero x y (fun h => absurd h hx) hxy

/-- the rank-one stress `(x, y) ↦ l x * l y` -/
def sq (l : V → ℚ) : Sym2 V → ℚ := Sym2.lift ⟨fun x y => l x * l y, fun x y => mul_comm _ _⟩

lemma sq_mk (l : V → ℚ) (x y : V) : sq l s(x, y) = l x * l y := rfl

lemma sq_stress {p : V → κ → ℚ} {T : Finset V} {l : V → ℚ} (hl : ∀ x, x ∉ T → l x = 0)
    (h : ∀ k, ∑ y, l y * p y k = 0) : IsStress p (cliqueEdges T) (sq l) := by
  constructor
  · intro e he
    induction e with | _ x y =>
    rw [sq_mk] at he
    by_cases hxy : x = y
    · right; simp [hxy]
    · left
      refine mem_clique.2 ⟨hxy, ?_, ?_⟩
      · by_contra hx; exact he (by simp [hl x hx])
      · by_contra hx; exact he (by simp [hl y hx])
  · intro x k
    simp only [sq_mk, mul_assoc]
    rw [← Finset.mul_sum, h k, mul_zero]

/-- independence of the clique on `T` forces linear independence of the points in `T` -/
lemma PI.linInd {p : V → κ → ℚ} {T : Finset V} (h : PI p (cliqueEdges T)) {l : V → ℚ}
    (hl : ∀ x, x ∉ T → l x = 0) (h0 : ∀ k, ∑ y, l y * p y k = 0) : l = 0 := by
  have := h _ (sq_stress hl h0)
  ext x
  have := congrFun this s(x, x)
  rw [sq_mk] at this
  simpa using this

/-- cliques with `|κ| + 1` vertices are dependent -/
lemma not_GI_clique {T : Finset V} (hT : Fintype.card κ < T.card) : ¬ GI κ (cliqueEdges T) := by
  rintro ⟨p, hp⟩
  have hli : ¬ LinearIndependent ℚ (fun i : T => p i) := by
    intro h
    have := h.fintype_card_le_finrank
    simp at this
    omega
  rw [Fintype.not_linearIndependent_iff] at hli
  obtain ⟨g, hg, i, hi⟩ := hli
  have := hp.linInd (l := fun x => if h : x ∈ T then g ⟨x, h⟩ else 0)
    (fun x hx => by simp [hx]) (fun k => by
      have h1 := congrFun hg k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
      refine Eq.trans ?_ h1
      rw [← Finset.sum_subset (Finset.subset_univ T) (fun x _ hx => by simp [hx]),
        ← Finset.sum_attach T]
      exact Finset.sum_congr rfl fun x _ => by simp)
  have := congrFun this i
  simp at this
  exact hi this

/-- 0-extension -/
lemma GI.zero_ext {F : Set (Sym2 V)} (h : GI κ F) {x : V}
    (hFx : ∀ e ∈ F, x ∉ e) {T : Finset V} (hxT : x ∉ T) (hT : T.card + 1 ≤ Fintype.card κ) :
    GI κ (F ∪ star x T) := by
  classical
  obtain ⟨p, hp⟩ := exists_generic (V := V) (κ := κ)
  refine ⟨p, fun c hc => ?_⟩
  have hK := hp _ (GI_clique (κ := κ) (T := insert x T)
    (by rwa [Finset.card_insert_of_notMem hxT]) (by omega))
  have h1 : (fun y => c s(x, y)) = 0 := by
    refine hK.linInd (fun y hy => ?_) (hc.2 x)
    simp only [Finset.mem_insert, not_or] at hy
    by_contra hne
    rcases hc.1 _ hne with (h | h) | h
    · exact hFx _ h (by simp)
    · exact hy.2 (mk_mem_star.1 h)
    · exact hy.1 (by simpa using Eq.symm (by simpa using h))
  refine hp F h c ⟨fun e he => ?_, hc.2⟩
  rcases hc.1 e he with (h | h) | h
  · exact Or.inl h
  · obtain ⟨y, -, rfl⟩ := mem_star.1 h
    exact absurd (congrFun h1 y) he
  · exact Or.inr h

/-- 1-extension (in the plane) -/
lemma GI.one_ext {F : Set (Sym2 V)} {x a b z : V}
    (hκ : Fintype.card κ = 3) (hFx : ∀ e ∈ F, x ∉ e) (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxz : x ≠ z) (habF : s(a, b) ∉ F)
    (h : GI κ (insert s(a, b) F)) : GI κ (F ∪ star x {a, b, z}) := by
  classical
  obtain ⟨p, hp⟩ := exists_generic (V := V) (κ := κ)
  have hK := hp _ (GI_clique (κ := κ) (T := {a, b, z})
    (by rw [Finset.card_eq_three.2 ⟨a, b, z, hab, haz, hbz, rfl⟩, hκ]) (by omega))
  let q : V → κ → ℚ := fun y k => if y = x then p a k + p b k else p y k
  refine ⟨q, fun c hc => ?_⟩
  have hqx : ∀ k, q x k = p a k + p b k := fun k => by simp [q]
  have hq : ∀ y, y ≠ x → ∀ k, q y k = p y k := fun y hy k => by simp [q, hy]
  have hcx : ∀ y, y ≠ x → y ≠ a → y ≠ b → y ≠ z → c s(x, y) = 0 := by
    intro y h1 h2 h3 h4
    by_contra hne
    rcases hc.1 _ hne with (h | h) | h
    · exact hFx _ h (by simp)
    · have := mk_mem_star.1 h
      simp [h2, h3, h4] at this
    · exact h1 (by simpa using Eq.symm (by simpa using h))
  -- split off the term of `x`
  have split : ∀ (f : V → ℚ) (k : κ), ∑ y, f y * q y k =
      f x * (p a k + p b k) + ∑ y ∈ Finset.univ.erase x, f y * p y k := by
    intro f k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), hqx]
    congr 1
    exact Finset.sum_congr rfl fun y hy => by rw [hq y (Finset.ne_of_mem_erase hy)]
  have hpt : ∀ (t : ℚ) (w : V) (hw : w ≠ x) (k : κ),
      ∑ y ∈ Finset.univ.erase x, (if y = w then t else 0) * p y k = t * p w k := by
    intro t w hw k
    rw [Finset.sum_eq_single w]
    · simp
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_erase.2 ⟨hw, Finset.mem_univ _⟩) h
  have hrow := hK.linInd (l := fun y => (if y = x then 0 else c s(x, y)) +
      (if y = a then c s(x, x) else 0) + (if y = b then c s(x, x) else 0)) (by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      by_cases hyx : y = x
      · simp [hyx, hxa, hxb]
      · simp [hyx, hy, hcx y hyx hy.1 hy.2.1 hy.2.2]) (by
      intro k
      have h1 := hc.2 x k
      rw [split] at h1
      refine Eq.trans ?_ h1
      simp only [add_mul, Finset.sum_add_distrib]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
        ← Finset.add_sum_erase _ (fun y => (if y = a then c s(x, x) else 0) * p y k)
          (Finset.mem_univ x),
        ← Finset.add_sum_erase _ (fun y => (if y = b then c s(x, x) else 0) * p y k)
          (Finset.mem_univ x), hpt _ a hxa.symm, hpt _ b hxb.symm]
      have : ∑ y ∈ Finset.univ.erase x, (if y = x then 0 else c s(x, y)) * p y k =
          ∑ y ∈ Finset.univ.erase x, c s(x, y) * p y k :=
        Finset.sum_congr rfl fun y hy => by simp [Finset.ne_of_mem_erase hy]
      rw [this]
      simp [hxa, hxb]
      ring)
  have ha := congrFun hrow a
  have hb := congrFun hrow b
  have hz := congrFun hrow z
  simp [hxa.symm, hab] at ha
  simp [hxb.symm, hab.symm] at hb
  simp [hxz.symm, haz.symm, hbz.symm] at hz
  set s := c s(x, a) with hs
  have hsx : c s(x, x) = - s := by linarith
  have hsb : c s(x, b) = s := by linarith
  let c' : Sym2 V → ℚ := fun e => if x ∈ e then 0 else
    c e + if e = s(a, b) ∨ e = s(a, a) ∨ e = s(b, b) then s else 0
  have hc' : c' = 0 := by
    refine hp _ h c' ⟨?_, ?_⟩
    · intro e he
      simp only [c'] at he
      split_ifs at he with h1 h2
      · exact absurd rfl he
      · rcases h2 with h2 | h2 | h2
        · exact Or.inl (Or.inl h2)
        · right; simp [h2]
        · right; simp [h2]
      · rw [add_zero] at he
        rcases hc.1 e he with (h | h) | h
        · exact Or.inl (Or.inr h)
        · obtain ⟨y, -, rfl⟩ := mem_star.1 h
          exact absurd (by simp) h1
        · exact Or.inr h
    · intro i k
      by_cases hi : i = x
      · subst hi; simp [c']
      · have h1 := hc.2 i k
        rw [split] at h1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
        have h2 : c' s(i, x) = 0 := by simp [c']
        rw [h2, zero_mul, zero_add]
        have h3 : ∀ y ∈ Finset.univ.erase x, c' s(i, y) * p y k = c s(i, y) * p y k +
            ((if y = a then (if i = a ∨ i = b then s else 0) else 0) * p y k +
             (if y = b then (if i = a ∨ i = b then s else 0) else 0) * p y k) := by
          intro y hy
          have hyx := Finset.ne_of_mem_erase hy
          have : x ∉ s(i, y) := by simp [Ne.symm hi, Ne.symm hyx]
          simp only [c', this, ite_false]
          by_cases hya : y = a
          · subst hya
            by_cases hia : i = y
            · subst hia; simp [hab]; ring
            · by_cases hib : i = b
              · subst hib; simp [hab, hab.symm]; ring
              · simp [hia, hib, hab]
          · by_cases hyb : y = b
            · subst hyb
              by_cases hia : i = a
              · subst hia; simp [hab, hab.symm]; ring
              · by_cases hib : i = y
                · subst hib; simp [hab, hab.symm]; ring
                · simp [hia, hib, hab, hab.symm]
            · simp [hya, hyb]
        refine Eq.trans ?_ h1
        rw [Finset.sum_congr rfl h3, Finset.sum_add_distrib, Finset.sum_add_distrib,
          hpt _ a hxa.symm, hpt _ b hxb.symm]
        have h4 : c s(i, x) = if i = a ∨ i = b then s else 0 := by
          rw [Sym2.eq_swap]
          by_cases hia : i = a
          · simp [hia, hs]
          · by_cases hib : i = b
            · simp [hib, hsb]
            · by_cases hiz : i = z
              · simp [hiz, haz.symm, hbz.symm, hz]
              · simp [hia, hib, hcx i hi hia hib hiz]
        rw [h4]; ring
  have hs0 : s = 0 := by
    have h1 := congrFun hc' s(a, b)
    have h2 : x ∉ s(a, b) := by simp [hxa, hxb]
    have h3 : c s(a, b) = 0 := by
      by_contra hne
      rcases hc.1 _ hne with (h | h) | h
      · exact habF h
      · obtain ⟨y, -, h⟩ := mem_star.1 h
        exact h2 (h ▸ by simp)
      · exact hab (by simpa using h)
    simp only [c', h2, ite_false, h3, true_or, ite_true, zero_add] at h1
    exact h1
  ext e
  by_cases hxe : x ∈ e
  · obtain ⟨y, rfl⟩ := hxe
    change c s(x, y) = 0
    by_cases h1 : y = x
    · rw [h1, hsx, hs0, neg_zero]
    by_cases h2 : y = a
    · rw [h2, ← hs, hs0]
    by_cases h3 : y = b
    · rw [h3, hsb, hs0]
    by_cases h4 : y = z
    · rw [h4, hz]
    · exact hcx y h1 h2 h3 h4
  · have := congrFun hc' e
    simpa [c', hxe, hs0] using this

end Generic

