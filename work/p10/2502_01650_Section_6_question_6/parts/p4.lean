/-! ### The finite obstruction -/

theorem perm_inv_self {α : Type} (a : Equiv.Perm α) (q : α) : a (a⁻¹ q) = q :=
  Equiv.apply_symm_apply a q

/-- Four cells of every colour in both clusters. -/
def Balanced (s : LocCell → Color) : Prop :=
  ∀ (o : Bool) (γ : Color), (Finset.univ.filter (fun q => ori q = o ∧ s q = γ)).card = 4

/-- Balanced and invariant under the half-turn of the right face. -/
def Good (s : LocCell → Color) : Prop := Balanced s ∧ ∀ q, s (Rsq q) = s q

/-- The cells of one cluster. -/
def cl (o : Bool) : Finset LocCell := Finset.univ.filter (fun q => ori q = o)

theorem Balanced.comp {s : LocCell → Color} (hs : Balanced s) (π : Equiv.Perm LocCell)
    (hπ : ∀ q, ori (π q) = ori q) : Balanced (s ∘ π) := by
  intro o γ
  rw [← hs o γ]
  refine Finset.card_bij (fun q _ => π q) ?_ ?_ ?_
  · intro q hq; simpa [hπ] using hq
  · intro a _ b _ h; exact π.injective h
  · intro b hb
    refine ⟨π.symm b, ?_, by simp⟩
    have := hπ (π.symm b)
    rw [Equiv.apply_symm_apply] at this
    simpa [← this] using hb

theorem Balanced.five {s : LocCell → Color} (hs : Balanced s) (l : List LocCell) (hl : l.Nodup)
    (h5 : 5 ≤ l.length) (o : Bool) (γ : Color) (h : ∀ q ∈ l, ori q = o ∧ s q = γ) : False := by
  have h1 : l.toFinset ⊆ Finset.univ.filter (fun q => ori q = o ∧ s q = γ) := by
    intro q hq
    simpa using h q (by simpa using hq)
  have h2 := Finset.card_le_card h1
  rw [hs, List.toFinset_card_of_nodup hl] at h2
  omega

theorem count_ge {s : LocCell → Color} (X : Finset LocCell) (l : List LocCell) (hl : l.Nodup)
    (γ : Color) (h : ∀ q ∈ l, q ∈ X ∧ s q = γ) :
    l.length ≤ (X.filter (fun q => s q = γ)).card := by
  rw [← List.toFinset_card_of_nodup hl]
  refine Finset.card_le_card fun q hq => ?_
  simpa using h q (by simpa using hq)

theorem coloring_cl_one (o : Bool) (X : Finset LocCell) (hX : X ⊆ cl o) (hX8 : X.card = 8) :
    ∃ c : LocCell → Color, (∀ γ, ((cl o).filter (fun q => c q = γ)).card = 4) ∧
      (∀ q, ori q = o → c (Rsq q) = c q) ∧ ∀ γ, 1 ≤ (X.filter (fun q => c q = γ)).card ∧
        (X.filter (fun q => c q = γ)).card ≤ 2 := by
  obtain ⟨p₁, p₂, h1, h2, h3, h4⟩ := exists_pairs o
  obtain ⟨c, a, b, d, e⟩ := coloring_one (cl o) X (card_ori o) hX hX8 p₁ (Rsq p₁) p₂ (Rsq p₂)
    (by simp [cl, h1]) (by simp [cl, h1, ori_Rsq]) (by simp [cl, h2]) (by simp [cl, h2, ori_Rsq]) h3
  refine ⟨c, a, fun q hq => ?_, e⟩
  rcases h4 q hq with h | h | h | h | h
  · rw [h]
  · rw [h, b]
  · rw [h, Rsq_Rsq, b]
  · rw [h, d]
  · rw [h, Rsq_Rsq, d]

theorem assemble (c : Bool → LocCell → Color)
    (h : ∀ o γ, ((cl o).filter (fun q => c o q = γ)).card = 4)
    (h' : ∀ o q, ori q = o → c o (Rsq q) = c o q) : Good (fun q => c (ori q) q) := by
  constructor
  · intro o γ
    rw [← h o γ, cl, Finset.filter_filter]
    congr 1
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨rfl, h2⟩; exact ⟨rfl, h2⟩
    · rintro ⟨rfl, h2⟩; exact ⟨rfl, h2⟩
  · intro q
    simp only [ori_Rsq]
    exact h' _ q rfl

/-- The cells of the first cluster with `c` on the axis `w`. -/
def Xw (w : Fin 3) : Finset LocCell := Finset.univ.filter (fun q => ori q = true ∧ cax q = w)

theorem card_Xw (w : Fin 3) : (Xw w).card = 8 := by
  rw [Xw]; exact card_cax w

theorem card_cl (o : Bool) : (cl o).card = 24 := by
  rw [cl]; exact card_ori o

theorem image_card (π : Equiv.Perm LocCell) (X : Finset LocCell) : (X.image π).card = X.card :=
  Finset.card_image_of_injective _ π.injective

theorem count_image (π : Equiv.Perm LocCell) (X : Finset LocCell) (c : LocCell → Color)
    (γ : Color) : ((X.image π).filter (fun q => c q = γ)).card
      = (X.filter (fun q => c (π q) = γ)).card := by
  rw [Finset.filter_image, image_card]

set_option maxHeartbeats 1000000 in
/-- First colouring: every colour occurs once or twice in `Xw x`. -/
theorem state_one (π : Equiv.Perm LocCell) (hπ : ∀ q, ori (π q) = ori q) (x : Fin 3) :
    ∃ s, Good s ∧ ∀ γ, 1 ≤ ((Xw x).filter (fun q => s (π q) = γ)).card ∧
      ((Xw x).filter (fun q => s (π q) = γ)).card ≤ 2 := by
  have hX : (Xw x).image π ⊆ cl true := by
    intro q hq
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hq
    simp only [Xw, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp [cl, hπ, hu.1]
  obtain ⟨c, h1, h2, h3⟩ := coloring_cl_one true _ hX (by rw [image_card, card_Xw])
  obtain ⟨u, hu, hu8⟩ := Finset.exists_subset_card_eq (s := cl false) (n := 8)
    (by rw [card_cl]; norm_num)
  obtain ⟨d, k1, k2, -⟩ := coloring_cl_one false u hu hu8
  refine ⟨fun q => (fun o => if o = true then c else d) (ori q) q, assemble (fun o => if o = true then c else d) ?_ ?_, ?_⟩
  · intro o γ; cases o
    · simpa using k1 γ
    · simpa using h1 γ
  · intro o q hq; cases o
    · simpa using k2 q hq
    · simpa using h2 q hq
  · intro γ
    have := h3 γ
    rw [count_image] at this
    have e : (Xw x).filter (fun q => (fun q => (fun o => if o = true then c else d) (ori q) q)
        (π q) = γ) = (Xw x).filter (fun q => c (π q) = γ) := by
      refine Finset.filter_congr fun q hq => ?_
      simp only [Xw, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp [hπ, hq.1]
    rw [e]; exact this

/-- `phi` as a permutation. -/
def phiP : Equiv.Perm LocCell := ⟨phi, phi, phi_phi, phi_phi⟩

set_option maxHeartbeats 1000000 in
/-- Second colouring: on some `Xw w` at most three cells of the first cluster share a colour with
another one, and none of these coincidences also holds in the second cluster. -/
theorem state_two (π : Equiv.Perm LocCell) (hπ : ∀ q, ori (π q) = ori q) :
    ∃ s, Good s ∧ ∃ w, ∃ V : Finset LocCell, V.card = 3 ∧
      (∀ q ∈ Xw w, ∀ q' ∈ Xw w, q ≠ q' → s (π q) = s (π q') → q ∈ V ∧ q' ∈ V) ∧
      ∀ q ∈ V, ∀ q' ∈ V, s (π (phi q)) = s (π (phi q')) → q = q' := by
  obtain ⟨p₁, p₂, h1, h2, h3, h4⟩ := exists_pairs true
  obtain ⟨w, hw1, hw2⟩ : ∃ w : Fin 3, w ≠ cax (π.symm p₁) ∧ w ≠ cax (π.symm p₂) := by
    generalize cax (π.symm p₁) = a
    generalize cax (π.symm p₂) = b
    revert a b; decide
  have hXsub : (Xw w).image π ⊆ cl true := by
    intro q hq
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hq
    simp only [Xw, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp [cl, hπ, hu.1]
  have hYsub : (Xw w).image (phiP.trans π) ⊆ cl false := by
    intro q hq
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hq
    simp only [Xw, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp [cl, hπ, phiP, ori_phi, hu.1]
  obtain ⟨d, k1, k2, k3⟩ := coloring_cl_one false _ hYsub (by rw [image_card, card_Xw])
  let B : Finset LocCell := (Xw w) \ {π.symm (Rsq p₁), π.symm (Rsq p₂)}
  have hB : 5 ≤ B.card := by
    have e1 := Finset.le_card_sdiff ({π.symm (Rsq p₁), π.symm (Rsq p₂)} : Finset LocCell) (Xw w)
    have e2 : ({π.symm (Rsq p₁), π.symm (Rsq p₂)} : Finset LocCell).card ≤ 2 :=
      Finset.card_le_two
    have e3 : (Xw w).card = 8 := card_Xw w
    show 5 ≤ ((Xw w) \ {π.symm (Rsq p₁), π.symm (Rsq p₂)}).card
    omega
  obtain ⟨V, hVB, hV3, hVi⟩ := exists_three B (fun q => d (π (phi q))) hB (by
    intro γ
    refine le_trans ?_ (k3 γ).2
    rw [count_image]
    exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset))
  have hVX : V ⊆ Xw w := hVB.trans Finset.sdiff_subset
  have notin : ∀ p, w ≠ cax (π.symm p) → p ∉ (Xw w).image π := by
    intro p hp hq
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hq
    simp only [Xw, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp [hu.2] at hp
  have notV : ∀ p, π.symm p ∈ ({π.symm (Rsq p₁), π.symm (Rsq p₂)} : Finset LocCell) →
      p ∉ V.image π := by
    intro p hp hq
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hq
    rw [Equiv.symm_apply_apply] at hp
    exact (Finset.mem_sdiff.1 (hVB hu)).2 hp
  obtain ⟨c, a1, a2, a3, a4⟩ := coloring_two (cl true) ((Xw w).image π) (V.image π)
    (card_cl true) hXsub (by rw [image_card, card_Xw]) p₁ (Rsq p₁) p₂ (Rsq p₂)
    (by simp [cl, h1]) (by simp [cl, h1, ori_Rsq]) (by simp [cl, h2]) (by simp [cl, h2, ori_Rsq]) h3
    (notin _ hw1) (notin _ hw2) (Finset.image_subset_image hVX) (by rw [image_card, hV3])
    (notV _ (by simp)) (notV _ (by simp))
  have cR : ∀ q, ori q = true → c (Rsq q) = c q := by
    intro q hq
    rcases h4 q hq with h | h | h | h | h
    · rw [h]
    · rw [h, a2]
    · rw [h, Rsq_Rsq, a2]
    · rw [h, a3]
    · rw [h, Rsq_Rsq, a3]
  have o1 : ∀ q ∈ Xw w, ori q = true := fun q hq => by
    simp only [Xw, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact hq.1
  refine ⟨fun q => (fun o => if o = true then c else d) (ori q) q, assemble (fun o => if o = true then c else d) ?_ ?_, w, V, hV3,
    ?_, ?_⟩
  · intro o γ; cases o
    · simpa using k1 γ
    · simpa using a1 γ
  · intro o q hq; cases o
    · simpa using k2 q hq
    · simpa using cR q hq
  · intro q hq q' hq' hne he
    simp only [hπ, o1 q hq, o1 q' hq', ite_true] at he
    have := a4 (π q) (Finset.mem_image_of_mem _ hq) (π q') (Finset.mem_image_of_mem _ hq')
      (fun h => hne (π.injective h)) he
    simpa using this
  · intro q hq q' hq' he
    simp only [hπ, ori_phi, o1 q (hVX hq), o1 q' (hVX hq'), Bool.not_true, Bool.false_eq_true,
      ite_false] at he
    exact hVi q hq q' hq' he

/-- Invariance of a colouring of the local model under the twists that are used infinitely often:
`S` (`O`) are the slices twisted infinitely often (by odd powers), `F` (`G`) the faces. -/
structure Inv (S O F G : Color → Prop) (e : LocCell → Color) : Prop where
  s0 : ∀ t, S t → ∀ q, e ((ltw 0 t.1 t.2 ^ 2) q) = e q
  s1 : ∀ t, S t → ∀ q, e ((ltw 1 t.1 t.2 ^ 2) q) = e q
  o0 : ∀ t, O t → ∀ q, e (ltw 0 t.1 t.2 q) = e q
  o1 : ∀ t, O t → ∀ q, e (ltw 1 t.1 t.2 q) = e q
  f : ∀ t, F t → ∀ q, e ((ltw 2 t.1 t.2 ^ 2) q) = e q
  g : ∀ t, G t → ∀ q, e (ltw 2 t.1 t.2 q) = e q

/-- The motions available late in the block. -/
def gens (S O F G : Color → Prop) : Set (Equiv.Perm LocCell) :=
  {μ | (∃ t : Color, μ = ltw 1 t.1 t.2) ∨ (∃ t : Color, O t ∧ μ = ltw 0 t.1 t.2) ∨
    (∃ t : Color, S t ∧ μ = ltw 0 t.1 t.2 ^ 2) ∨ (∃ t : Color, G t ∧ μ = ltw 2 t.1 t.2) ∨
    (∃ t : Color, F t ∧ μ = ltw 2 t.1 t.2 ^ 2)}

theorem ori_ltw_sq (k i : Fin 3) (s : Bool) (q : LocCell) :
    ori ((ltw k i s ^ 2) q) = ori q := by
  rw [pow_two, Equiv.Perm.mul_apply, ori_ltw, ori_ltw]

theorem closure_pres {β : Type} (g : LocCell → β) (A : Set (Equiv.Perm LocCell))
    (h : ∀ μ ∈ A, ∀ q, g (μ q) = g q) (ν : Equiv.Perm LocCell) (hν : ν ∈ Subgroup.closure A) :
    ∀ q, g (ν q) = g q := by
  induction hν using Subgroup.closure_induction with
  | mem μ hμ => exact h μ hμ
  | one => intro q; rfl
  | mul a b _ _ ha hb => intro q; rw [Equiv.Perm.mul_apply, ha, hb]
  | inv a _ ha => intro q; rw [← ha (a⁻¹ q), perm_inv_self]

theorem gens_ori (S O F G : Color → Prop) : ∀ μ ∈ gens S O F G, ∀ q, ori (μ q) = ori q := by
  rintro μ (⟨t, rfl⟩ | ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩) q <;>
    first | exact ori_ltw _ _ _ _ | exact ori_ltw_sq _ _ _ _

theorem mem_Xw {w : Fin 3} {q : LocCell} : q ∈ Xw w ↔ ori q = true ∧ cax q = w := by simp [Xw]

theorem obstruct (S O F G : Color → Prop) (t₀ : Color) (hS : S t₀) (hOS : ∀ t, O t → S t)
    (π : Equiv.Perm LocCell) (hπ : ∀ q, ori (π q) = ori q) :
    ∃ s, Good s ∧ ∀ ν ∈ Subgroup.closure (gens S O F G),
      ¬ Inv S O F G (fun q => s (π (ν q))) := by
  obtain ⟨⟨x, z⟩, hx, hxO⟩ : ∃ t, S t ∧ ((∃ t', O t') → O t) := by
    by_cases h : ∃ t', O t'
    · obtain ⟨t', h'⟩ := h
      exact ⟨t', hOS _ h', fun _ => h'⟩
    · exact ⟨t₀, hS, fun h' => absurd h' h⟩
  have bal : ∀ s, Good s → ∀ ν ∈ Subgroup.closure (gens S O F G),
      Balanced (fun q => s (π (ν q))) := by
    intro s hs ν hν
    exact (hs.1.comp π hπ).comp ν (closure_pres ori _ (gens_ori S O F G) ν hν)
  by_cases hbad : ∃ t, (O t ∨ G t) ∧ t.1 ≠ x
  · refine ⟨solQ, ⟨solQ_balanced, solQ_Rsq⟩, fun ν hν hI => ?_⟩
    have hb := bal solQ ⟨solQ_balanced, solQ_Rsq⟩ ν hν
    obtain ⟨⟨y, z'⟩, h | h, hy⟩ := hbad
    · obtain ⟨u, h1, h2⟩ := geo_c2 x z y z' hy
      refine hb.five _ h2 (by simp) true (solQ (π (ν u))) ?_
      have i1 := hI.o1 _ h
      have i2 := hI.o0 _ (hxO ⟨_, h⟩)
      simp only at i1 i2
      simp [ori_ltw, h1, i1, i2]
    · obtain ⟨u, h1, h2⟩ := geo_c1 x z y z' hy
      refine hb.five _ h2 (by simp) true (solQ (π (ν u))) ?_
      have i1 := hI.g _ h
      have i2 := hI.s0 _ hx
      simp only at i1 i2
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        ori_ltw, ori_ltw_sq, h1, i1, i2, and_self]
  have hOx : ∀ t, O t → t.1 = x := fun t h => by_contra fun h' => hbad ⟨t, Or.inl h, h'⟩
  have hGx : ∀ t, G t → t.1 = x := fun t h => by_contra fun h' => hbad ⟨t, Or.inr h, h'⟩
  by_cases hA : (∃ t, O t) ∨ (∃ t, G t) ∨ ∃ t, F t ∧ t.1 ≠ x
  · obtain ⟨s, hs, hcount⟩ := state_one π hπ x
    refine ⟨s, hs, fun ν hν hI => ?_⟩
    have po := closure_pres ori _ (gens_ori S O F G) ν hν
    have pc : ∀ q, (cax (ν q) = x) = (cax q = x) := by
      refine closure_pres (fun q => cax q = x) _ ?_ ν hν
      rintro μ (⟨t, rfl⟩ | ⟨t, h, rfl⟩ | ⟨t, _, rfl⟩ | ⟨t, h, rfl⟩ | ⟨t, _, rfl⟩) q
      · simp only [cax_ltw_one]
      · rw [← hOx t h]; exact propext (cax_ltw_same _ _ _ _)
      · simp only [cax_ltw_sq]
      · rw [← hGx t h]; exact propext (cax_ltw_same _ _ _ _)
      · simp only [cax_ltw_sq]
    have hcount' : ∀ γ, 1 ≤ ((Xw x).filter (fun q => s (π (ν q)) = γ)).card ∧
        ((Xw x).filter (fun q => s (π (ν q)) = γ)).card ≤ 2 := by
      intro γ
      have e : (Xw x).image ν = Xw x := by
        apply Finset.eq_of_subset_of_card_le
        · intro q hq
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hq
          rw [mem_Xw] at hu ⊢
          exact ⟨by rw [po, hu.1], by rw [pc]; exact hu.2⟩
        · rw [image_card]
      have := count_image ν (Xw x) (fun q => s (π q)) γ
      rw [e] at this
      rw [← this]
      exact hcount γ
    rcases hA with hA | ⟨⟨y, z'⟩, h⟩ | ⟨⟨y, z'⟩, h, hy⟩
    · obtain ⟨u, h1, h2, h3⟩ := geo_ring x z
      have i1 := hI.o1 _ (hxO hA)
      simp only at i1
      have := count_ge (s := fun q => s (π (ν q))) (Xw x) _ h3 (s (π (ν u))) (by
        simp [mem_Xw, ori_ltw, cax_ltw_one, h1, h2, i1])
      have h4 := (hcount' (s (π (ν u)))).2
      simp only [List.length_cons, List.length_nil] at this
      omega
    · have hy : y = x := hGx _ h
      subst hy
      obtain ⟨u, h1, h2, h3⟩ := geo_face y z'
      have i1 := hI.g _ h
      simp only at i1
      obtain ⟨v, hv⟩ := Finset.card_pos.1 (hcount' (s (π (ν u)))).1
      rw [Finset.mem_filter, mem_Xw] at hv
      have nx : ∀ q, cax q ≠ y → cax (ltw 2 y z' q) ≠ y := fun q hq h' =>
        hq ((cax_ltw_same _ _ _ _).1 h')
      have n0 : ∀ q, cax q ≠ y → v ≠ q := fun q hq h' => hq (h' ▸ hv.1.2)
      refine (bal s hs ν hν).five (v :: _) (List.nodup_cons.2 ⟨?_, h3⟩) (by simp) true
        (s (π (ν u))) ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨n0 _ h2, n0 _ (nx _ h2), n0 _ (nx _ (nx _ h2)), n0 _ (nx _ (nx _ (nx _ h2)))⟩
      · simp [ori_ltw, h1, i1, hv.1.1, hv.2]
    · obtain ⟨u, h1, h2, h3⟩ := geo_t x z y z' hy
      have i1 := hI.s1 _ hx
      have i2 := hI.f _ h
      simp only at i1 i2
      have := count_ge (s := fun q => s (π (ν q))) (Xw x) _ h3 (s (π (ν u))) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          mem_Xw, ori_ltw_sq, cax_ltw_sq, h1, h2, i1, i2, and_self])
      have h4 := (hcount' (s (π (ν u)))).2
      simp only [List.length_cons, List.length_nil] at this
      omega
  · simp only [not_or, not_exists, not_and, not_not] at hA
    obtain ⟨hO, hG, hF⟩ := hA
    obtain ⟨s, hs, w, V, hV3, hV, hV'⟩ := state_two π hπ
    refine ⟨s, hs, fun ν hν hI => ?_⟩
    have po := closure_pres ori _ (gens_ori S O F G) ν hν
    have pc : ∀ q, cax (ν q) = cax q := by
      refine closure_pres cax _ ?_ ν hν
      rintro μ (⟨t, rfl⟩ | ⟨t, h, rfl⟩ | ⟨t, _, rfl⟩ | ⟨t, h, rfl⟩ | ⟨t, _, rfl⟩) q
      · exact cax_ltw_one _ _ _
      · exact absurd h (hO t)
      · exact cax_ltw_sq _ _ _ _
      · exact absurd h (hG t)
      · exact cax_ltw_sq _ _ _ _
    have pX : ∀ q, ori q = true → cax q = w → ν q ∈ Xw w := fun q h1 h2 => by
      rw [mem_Xw, po, pc]; exact ⟨h1, h2⟩
    -- two disjoint pairs of equal colours are impossible
    have two : ∀ a b c d : LocCell, [a, b, c, d].Nodup → ori a = true → ori b = true →
        ori c = true → ori d = true → cax a = w → cax b = w → cax c = w → cax d = w →
        s (π (ν a)) = s (π (ν b)) → s (π (ν c)) = s (π (ν d)) → False := by
      intro a b c d hn a1 b1 c1 d1 a2 b2 c2 d2 e1 e2
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at hn
      obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6, -⟩ := hn
      have v1 := hV _ (pX a a1 a2) _ (pX b b1 b2) (fun h => n1 (ν.injective h)) e1
      have v2 := hV _ (pX c c1 c2) _ (pX d d1 d2) (fun h => n6 (ν.injective h)) e2
      have hl : [ν a, ν b, ν c, ν d].Nodup := by
        simp [n1, n2, n3, n4, n5, n6]
      have : [ν a, ν b, ν c, ν d].toFinset ⊆ V := by
        intro q hq
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        exacts [v1.1, v1.2, v2.1, v2.2]
      have := Finset.card_le_card this
      rw [List.toFinset_card_of_nodup hl, hV3] at this
      simp at this
    by_cases hw : w = x
    · subst hw
      obtain ⟨u, v, h1, h2, h3, h4, h5⟩ := geo_dx w z
      have i1 := hI.s1 _ hx
      exact two _ _ _ _ h5 h1 (by rw [ori_ltw_sq, h1]) h2 (by rw [ori_ltw_sq, h2]) h3
        (by rw [cax_ltw_sq, h3]) h4 (by rw [cax_ltw_sq, h4]) (i1 u).symm (i1 v).symm
    · by_cases hF' : ∃ t, F t
      · obtain ⟨⟨y, z'⟩, h⟩ := hF'
        have hy : y = x := hF _ h
        subst hy
        obtain ⟨u, v, h1, h2, h3, h4, h5⟩ := geo_dw y z w z' hw
        have i1 := hI.s0 _ hx
        have i2 := hI.f _ h
        exact two _ _ _ _ h5 h1 (by rw [ori_ltw_sq, h1]) h2 (by rw [ori_ltw_sq, h2]) h3
          (by rw [cax_ltw_sq, h3]) h4 (by rw [cax_ltw_sq, h4]) (i1 u).symm (i2 v).symm
      · have pp : ∀ q, ν (phi q) = phi (ν q) := by
          have sq : ∀ (k i : Fin 3) (b : Bool), k ≠ 2 → ∀ q,
              (ltw k i b ^ 2) (phi q) = phi ((ltw k i b ^ 2) q) := by
            intro k i b hk q
            simp only [pow_two, Equiv.Perm.mul_apply, phi_ltw _ _ _ _ hk]
          clear pX two po pc hI
          induction hν using Subgroup.closure_induction with
          | mem μ hμ =>
            rcases hμ with ⟨t, rfl⟩ | ⟨t, h, rfl⟩ | ⟨t, _, rfl⟩ | ⟨t, h, rfl⟩ | ⟨t, h, rfl⟩
            · intro q; exact (phi_ltw _ _ _ _ (by decide)).symm
            · exact absurd h (hO t)
            · exact sq _ _ _ (by decide)
            · exact absurd h (hG t)
            · exact absurd ⟨t, h⟩ hF'
          | one => intro q; rfl
          | mul a b _ _ ha hb => intro q; rw [Equiv.Perm.mul_apply, hb, ha]; rfl
          | inv a _ ha =>
            intro q
            rw [Equiv.Perm.inv_eq_iff_eq, ha, perm_inv_self]
        obtain ⟨u, h1, h2, h3⟩ := geo_p x z w hw
        have i1 := hI.s0 _ hx
        have v1 := hV _ (pX u h1 h2) _ (pX ((ltw 0 x z ^ 2) u) (by rw [ori_ltw_sq, h1])
          (by rw [cax_ltw_sq, h2])) (fun h => h3 (ν.injective h)) (i1 u).symm
        refine h3 (ν.injective (hV' _ v1.1 _ v1.2 ?_))
        have e1 : phi ((ltw 0 x z ^ 2) u) = (ltw 0 x z ^ 2) (phi u) := by
          simp only [pow_two, Equiv.Perm.mul_apply, phi_ltw _ _ _ _ (show (0 : Fin 3) ≠ 2 by decide)]
        rw [← pp, ← pp, e1]
        exact (i1 (phi u)).symm

end Swarm
