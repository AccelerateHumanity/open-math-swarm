
/-! ### Whitehead representatives of uncountable coinitiality

The inclusion `Q_W ⊆ Q_G` without the restriction to coinitiality `ω` does fail under
interpolation. The points are the pairs `(a, t)` with `a` below the top of a compact linear
order `L` in which countably many points below the top are bounded below the top, and
`t ∈ [0,1]`; contact is computed with closures in the compact space `L × [0,1]`. -/

section uncountable

set_option linter.unusedSectionVars false

variable (L : Type u) [LinearOrder L] [OrderTop L] [TopologicalSpace L] [OrderTopology L]
  [CompactSpace L]

/-- The compact space `L × [0,1]`. -/
abbrev X := L × unitInterval

/-- The points of `L × [0,1]` whose first coordinate is not the top of `L`. -/
abbrev P := {p : X L // p.1 < ⊤}

/-- The algebra of all functions from these points to the atomless algebra `K0`. -/
abbrev F := P L → K0

variable {L}

/-- The support of a function, as a subset of `L × [0,1]`. -/
def supp (x : F L) : Set (X L) := Subtype.val '' {p : P L | x p ≠ ⊥}

/-- Contact: the closures of the supports in `L × [0,1]` meet. -/
def CF (x y : F L) : Prop := (closure (supp x) ∩ closure (supp y)).Nonempty

lemma supp_mono {x y : F L} (h : x ≤ y) : supp x ⊆ supp y :=
  Set.image_mono fun p hp => ne_bot_of_le (h p) hp

lemma supp_sup (x y : F L) : supp (x ⊔ y) ⊆ supp x ∪ supp y := by
  rintro _ ⟨p, hp, rfl⟩
  by_cases hx : x p = ⊥
  · refine .inr ⟨p, fun hy => hp ?_, rfl⟩
    change x p ⊔ y p = ⊥
    rw [hx, hy, sup_bot_eq]
  · exact .inl ⟨p, hx, rfl⟩

lemma exists_ne_botF {x : F L} (hx : x ≠ ⊥) : ∃ p, x p ≠ ⊥ := by
  by_contra hn
  push Not at hn
  exact hx (funext hn)

lemma isContact_CF : IsContact (CF (L := L)) where
  c0 := by
    rintro x ⟨p, hp, _⟩
    have : supp (⊥ : F L) = ∅ := by
      ext q; simp [supp]
    rw [this, closure_empty] at hp; exact hp
  c1 := by
    intro x y hxy hx
    obtain ⟨p, hp⟩ := exists_ne_botF hx
    exact ⟨p.1, subset_closure ⟨p, hp, rfl⟩, subset_closure (supp_mono hxy ⟨p, hp, rfl⟩)⟩
  c2 := by rintro x y ⟨p, h1, h2⟩; exact ⟨p, h2, h1⟩
  c3 := by rintro x y hxy z ⟨p, h1, h2⟩; exact ⟨p, h1, closure_mono (supp_mono hxy) h2⟩
  c4 := by
    rintro x y z ⟨p, h1, h2⟩
    have h3 := closure_mono (supp_sup y z) h2
    rw [closure_union] at h3
    exact h3.imp (fun h => ⟨p, h1, h⟩) (fun h => ⟨p, h1, h⟩)

open Classical in
/-- The indicator function of a set of points. -/
noncomputable def ind (U : Set (X L)) : F L := fun p => if p.1 ∈ U then ⊤ else ⊥

lemma supp_ind (U : Set (X L)) : supp (ind U) ⊆ U := by
  rintro _ ⟨p, hp, rfl⟩
  by_contra hn
  exact hp (by simp [ind, hn])

lemma supp_ind_compl (U : Set (X L)) : supp (ind U)ᶜ ⊆ Uᶜ := by
  rintro _ ⟨p, hp, rfl⟩ hn
  exact hp (by simp [ind, hn])

lemma interpolation_CF : Interpolation (CF (L := L)) := by
  intro x y h
  have hsub : closure (supp x) ⊆ (closure (supp yᶜ))ᶜ := fun p h1 h2 => h ⟨p, h1, h2⟩
  obtain ⟨U, hU, h1, h2⟩ :=
    normal_exists_closure_subset isClosed_closure isClosed_closure.isOpen_compl hsub
  refine ⟨ind U, ?_, ?_⟩
  · rintro ⟨p, hp, hq⟩
    exact closure_minimal (supp_ind_compl U) hU.isClosed_compl hq (h1 hp)
  · rintro ⟨p, hp, hq⟩
    exact h2 (closure_mono (supp_ind U) hp) hq

lemma noAtoms_F : NoAtoms (F L) := by
  classical
  intro x hx
  obtain ⟨p, hp⟩ := exists_ne_botF hx
  obtain ⟨b, hb, hbx⟩ := noAtoms_K0 _ hp
  let y : F L := fun q => if q = p then b else ⊥
  have hyp : y p = b := by simp [y]
  refine ⟨y, fun h0 => hb ?_, lt_of_le_of_ne (fun q => ?_) fun h0 => ?_⟩
  · rw [← hyp, h0]; rfl
  · by_cases hq : q = p
    · subst hq; exact hyp.le.trans hbx.le
    · simp [y, hq]
  · rw [← h0, hyp] at hbx; exact lt_irrefl _ hbx

/-- The tail above `a`. -/
noncomputable def TF (a : L) : F L := ind {p | a < p.1}

/-- The set of all tails above points below the top. -/
def Tails : Set (F L) := {x | ∃ a : L, a < ⊤ ∧ TF a = x}

lemma supp_TF (b : L) : supp (TF b) ⊆ {p : X L | b < p.1} := supp_ind {p : X L | b < p.1}

lemma supp_TF_compl (a : L) : supp (TF a)ᶜ ⊆ {p : X L | p.1 ≤ a} := by
  intro q hq
  have h : q ∈ {p : X L | a < p.1}ᶜ := supp_ind_compl {p : X L | a < p.1} hq
  exact not_lt.1 h

lemma TF_wb {a b : L} (h : a < b) : WB CF (TF b) (TF a) := by
  rintro ⟨p, hp, hq⟩
  have s1 : supp (TF b) ⊆ {p : X L | b ≤ p.1} := (supp_TF b).trans fun q hq => le_of_lt hq
  have c1 : IsClosed {p : X L | b ≤ p.1} := isClosed_le continuous_const continuous_fst
  have c2 : IsClosed {p : X L | p.1 ≤ a} := isClosed_le continuous_fst continuous_const
  have h1 : p ∈ {p : X L | b ≤ p.1} := closure_minimal s1 c1 hp
  have h2 : p ∈ {p : X L | p.1 ≤ a} := closure_minimal (supp_TF_compl a) c2 hq
  have h3 : b ≤ p.1 := h1
  have h4 : p.1 ≤ a := h2
  exact absurd (h3.trans h4) (not_le.2 h)

lemma TF_apply_bot {a : L} {p : P L} (h : p.1.1 ≤ a) : TF a p = ⊥ := by
  simp [TF, ind, not_lt.2 h]

lemma TF_apply_top {a : L} {p : P L} (h : a < p.1.1) : TF a p = ⊤ := by
  simp [TF, ind, h]

lemma isAbstractive_Tails (hs : ∀ a : L, a < ⊤ → ∃ b, a < b ∧ b < ⊤) :
    IsAbstractive CF (Tails (L := L)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, ha, h⟩
    obtain ⟨b, hab, hb⟩ := hs a ha
    have h1 : TF a (⟨(b, 0), hb⟩ : P L) = ⊤ := TF_apply_top hab
    rw [h] at h1
    exact K0_top_ne h1.symm
  · rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩
    rcases lt_trichotomy a b with hl | hl | hl
    · exact .inr (.inr (TF_wb hl))
    · exact .inl (by rw [hl])
    · exact .inr (.inl (TF_wb hl))
  · rintro ⟨x, hx, hxT⟩
    obtain ⟨p, hp⟩ := exists_ne_botF hx
    exact ne_bot_of_le (hxT _ ⟨p.1.1, p.2, rfl⟩ p) hp (TF_apply_bot le_rfl)

/-- A set whose closure misses the top fibre is bounded away from it. -/
lemma tube (h0 : ∃ a : L, a < ⊤) {S : Set (X L)}
    (h : ∀ t, ((⊤ : L), t) ∉ closure S) : ∃ a : L, a < ⊤ ∧ ∀ p ∈ S, p.1 ≤ a := by
  have hc : IsClosed (Prod.fst '' closure S) :=
    (isClosed_closure.isCompact.image continuous_fst).isClosed
  have hn : (Prod.fst '' closure S)ᶜ ∈ nhds (⊤ : L) := by
    refine hc.isOpen_compl.mem_nhds ?_
    rintro ⟨⟨a, t⟩, hp, rfl⟩
    exact h t hp
  obtain ⟨a, ha, hsub⟩ := exists_Ioc_subset_of_mem_nhds hn h0
  refine ⟨a, ha, fun p hp => ?_⟩
  by_contra hlt
  exact hsub ⟨not_le.1 hlt, le_top⟩ ⟨p, subset_closure hp, rfl⟩

lemma dense_union (hs : ∀ a : L, a < ⊤ → ∃ b, a < b ∧ b < ⊤) (h0 : ∃ a : L, a < ⊤) (x : F L)
    (p : X L) : p ∈ closure (supp x) ∪ closure (supp xᶜ) := by
  rw [← closure_union]
  have hU : {q : X L | q.1 < ⊤} ⊆ supp x ∪ supp xᶜ := by
    intro q hq
    by_cases hx : x ⟨q, hq⟩ = ⊥
    · refine .inr ⟨⟨q, hq⟩, fun h => ?_, rfl⟩
      have : (x ⟨q, hq⟩)ᶜ = ⊥ := h
      rw [hx, compl_bot] at this
      exact K0_top_ne this
    · exact .inl ⟨⟨q, hq⟩, hx, rfl⟩
  refine closure_mono hU ?_
  obtain ⟨a, t⟩ := p
  rcases lt_or_eq_of_le (le_top : a ≤ ⊤) with ha | rfl
  · exact subset_closure ha
  · by_contra hn
    have hc : IsClosed {b : L | (b, t) ∈ closure {q : X L | q.1 < ⊤}} :=
      isClosed_closure.preimage (by fun_prop)
    obtain ⟨a, ha, hsub⟩ := exists_Ioc_subset_of_mem_nhds
      (hc.isOpen_compl.mem_nhds (show (⊤ : L) ∈ _ from hn)) h0
    obtain ⟨b, hab, hb⟩ := hs a ha
    exact hsub ⟨hab, le_top⟩ (subset_closure (show (b, t).1 < ⊤ from hb))

/-- If `L` is connected then the contact relation is coherent as well. -/
lemma coherence_CF [PreconnectedSpace L] (hs : ∀ a : L, a < ⊤ → ∃ b, a < b ∧ b < ⊤)
    (h0 : ∃ a : L, a < ⊤) : Coherence (CF (L := L)) := by
  intro x hx hx1
  have h1 : (closure (supp x)).Nonempty := by
    obtain ⟨p, hp⟩ := exists_ne_botF hx
    exact ⟨p.1, subset_closure ⟨p, hp, rfl⟩⟩
  have h2 : (closure (supp xᶜ)).Nonempty := by
    obtain ⟨p, hp⟩ := exists_ne_botF (x := xᶜ) (fun h => hx1 (compl_eq_bot.1 h))
    exact ⟨p.1, subset_closure ⟨p, hp, rfl⟩⟩
  have := isPreconnected_closed_iff.1 (isPreconnected_univ (α := X L)) _ _
    isClosed_closure isClosed_closure (fun p _ => dense_union hs h0 x p)
    (by simpa using h1) (by simpa using h2)
  simpa [CF] using this

lemma isWRep_Tails (hs : ∀ a : L, a < ⊤ → ∃ b, a < b ∧ b < ⊤) (h0 : ∃ a : L, a < ⊤)
    (hω : ∀ s : ℕ → L, (∀ n, s n < ⊤) → ∃ a, a < ⊤ ∧ ∀ n, s n ≤ a) :
    IsWRep CF (Tails (L := L)) := by
  refine ⟨isAbstractive_Tails hs, fun D hD hcov => ?_⟩
  have hle : ∀ x ∈ D, ∀ y ∈ D, x ≤ y ∨ y ≤ x := fun x hx y hy => by
    rcases hD.2.1 x hx y hy with h | h | h
    · exact .inl h.le
    · exact .inl (h.le isContact_CF)
    · exact .inr (h.le isContact_CF)
  have hnb : ∀ x ∈ D, ∃ p, x p ≠ ⊥ := fun x hx => exists_ne_botF fun h => hD.1 (h ▸ hx)
  -- countable subsets of `D` have lower bounds in `D`
  have hlow : ∀ b : ℕ → F L, (∀ n, b n ∈ D) → ∃ c ∈ D, ∀ n, c ≤ b n := by
    intro b hb
    choose p hp using fun n => hnb (b n) (hb n)
    obtain ⟨a, ha, hpa⟩ := hω (fun n => (p n).1.1) (fun n => (p n).2)
    obtain ⟨c, hc, hca⟩ := hcov _ ⟨a, ha, rfl⟩
    refine ⟨c, hc, fun n => (hle c hc _ (hb n)).resolve_right fun h => hp n ?_⟩
    exact le_bot_iff.1 (((h _).trans (hca _)).trans (TF_apply_bot (hpa n)).le)
  -- the traces on the top fibre
  let E : F L → Set unitInterval := fun b => {t | ((⊤ : L), t) ∈ closure (supp b)}
  let N : F L → Set unitInterval := fun b => {t | ((⊤ : L), t) ∈ closure (supp bᶜ)}
  have hE : ∀ b, IsClosed (E b) := fun b => isClosed_closure.preimage (by fun_prop)
  have hN : ∀ b, IsClosed (N b) := fun b => isClosed_closure.preimage (by fun_prop)
  have hEN : ∀ b t, t ∈ E b ∨ t ∈ N b := fun b t => dense_union hs h0 b _
  have hdis : ∀ c b, WB CF c b → ∀ t, t ∈ E c → t ∉ N b := fun c b h t h1 h2 => h ⟨_, h1, h2⟩
  obtain ⟨a0, ha0⟩ := h0
  obtain ⟨d0, hd0, -⟩ := hcov _ ⟨a0, ha0, rfl⟩
  -- a member with the smallest trace
  obtain ⟨c, hc, hmin⟩ : ∃ c ∈ D, ∀ b ∈ D, E c ⊆ E b := by
    obtain ⟨S, hS, hSeq⟩ := isOpen_iUnion_countable (fun b : D => (E b.1)ᶜ)
      (fun b => (hE b.1).isOpen_compl)
    obtain ⟨s, hs⟩ := (hS.insert ⟨d0, hd0⟩).exists_eq_range (Set.insert_nonempty _ _)
    obtain ⟨c, hc, hcs⟩ := hlow (fun n => (s n).1) (fun n => (s n).2)
    refine ⟨c, hc, fun b hb t ht => ?_⟩
    by_contra hn
    have h1 : t ∈ ⋃ b : D, (E b.1)ᶜ := Set.mem_iUnion.2 ⟨⟨b, hb⟩, hn⟩
    rw [← hSeq] at h1
    obtain ⟨b', hb', ht'⟩ := Set.mem_iUnion₂.1 h1
    have h2 : b' ∈ Set.range s := hs ▸ Set.mem_insert_of_mem _ hb'
    obtain ⟨n, rfl⟩ := h2
    exact ht' (closure_mono (supp_mono (hcs n)) ht)
  have hdisj : ∀ b ∈ D, ∀ t ∈ E c, t ∉ N b := fun b hb t ht => by
    obtain ⟨d, hd, hdb, -⟩ := hD.r2 isContact_CF hb
    exact hdis d b hdb t (hmin d hd ht)
  have hcl : IsClopen (E c) := by
    refine ⟨hE c, ?_⟩
    have : E c = (N c)ᶜ := by
      ext t; exact ⟨hdisj c hc t, fun h => (hEN c t).resolve_right h⟩
    rw [this]; exact (hN c).isOpen_compl
  rcases isClopen_iff.1 hcl with hemp | huniv
  · exfalso
    obtain ⟨a, ha, hSa⟩ := tube ⟨a0, ha0⟩ (S := supp c)
      (fun t ht => by have : t ∈ E c := ht
                      rw [hemp] at this; exact this)
    obtain ⟨d, hd, hda⟩ := hcov _ ⟨a, ha, rfl⟩
    have hzero : ∀ p, c p = ⊥ ∨ d p = ⊥ := fun p => by
      by_cases hp : c p = ⊥
      · exact .inl hp
      · exact .inr (le_bot_iff.1 ((hda p).trans (TF_apply_bot (hSa _ ⟨p, hp, rfl⟩)).le))
    rcases hle c hc d hd with h | h
    · obtain ⟨p, hp⟩ := hnb c hc
      exact (hzero p).elim hp fun h1 => hp (le_bot_iff.1 (h1 ▸ h p))
    · obtain ⟨p, hp⟩ := hnb d hd
      exact (hzero p).elim (fun h1 => hp (le_bot_iff.1 (h1 ▸ h p))) hp
  · intro b hb
    obtain ⟨a, ha, hSa⟩ := tube ⟨a0, ha0⟩ (S := supp bᶜ)
      (fun t => hdisj b hb t (huniv ▸ Set.mem_univ t))
    refine ⟨_, ⟨a, ha, rfl⟩, fun p => ?_⟩
    by_cases hp : p.1.1 ≤ a
    · rw [TF_apply_bot hp]; exact bot_le
    · have : (b p)ᶜ = ⊥ := by
        by_contra hn
        exact hp (hSa _ ⟨p, hn, rfl⟩)
      rw [compl_eq_bot.1 this]; exact le_top

lemma not_isGRep_Tails (hs : ∀ a : L, a < ⊤ → ∃ b, a < b ∧ b < ⊤) :
    ¬ IsGRep CF (Tails (L := L)) := by
  intro h
  have hm : ∀ (U : Set (X L)) (t : unitInterval), (∀ a, (a, t) ∈ U) →
      ∀ u ∈ Tails (L := L), u ⊓ ind U ≠ ⊥ := by
    rintro U t hU _ ⟨a, ha, rfl⟩ h0
    obtain ⟨b, hab, hb⟩ := hs a ha
    have h1 : TF a (⟨(b, t), hb⟩ : P L) ⊓ ind U ⟨(b, t), hb⟩ = ⊥ := congrFun h0 _
    rw [TF_apply_top hab] at h1
    exact K0_top_ne (by simpa [ind, hU] using h1)
  obtain ⟨p, hp, hq⟩ := h.2.2.2.2 (ind {p | (p.2 : ℝ) ≤ 1/3}) (ind {p | (2/3 : ℝ) ≤ p.2})
    (fun u hu => ⟨hm _ 0 (fun a => by simp) u hu,
      hm _ 1 (fun a => by simp only [Set.mem_ofPred_eq, Set.Icc.coe_one]; norm_num) u hu⟩)
  have h1 : (p.2 : ℝ) ≤ 1/3 := closure_minimal (supp_ind _)
    (isClosed_le (by fun_prop) continuous_const) hp
  have h2 : (2/3 : ℝ) ≤ p.2 := closure_minimal (supp_ind _)
    (isClosed_le continuous_const (by fun_prop)) hq
  linarith

end uncountable

open Ordinal in
lemma isCompact_Iic_omega_one : IsCompact (Set.Iic (ω₁ : Ordinal.{0})) := by
  have h : Set.Iic (ω₁ : Ordinal.{0}) = Set.Icc ⊥ ω₁ := by ext; simp
  rw [h]; exact isCompact_Icc

open Ordinal in
/-- Some atomless Boolean contact algebra with interpolation has a Whitehead representative
(necessarily of uncountable coinitiality) that is not a Grzegorczyk representative. -/
theorem uncountable_example :
    ∃ (B : Type 1) (_ : BooleanAlgebra B) (C : B → B → Prop),
      IsContact C ∧ Interpolation C ∧ NoAtoms B ∧ ∃ A : Set B, IsWRep C A ∧ ¬ IsGRep C A := by
  let L := Set.Iic (ω₁ : Ordinal.{0})
  have : CompactSpace L := isCompact_iff_compactSpace.1 isCompact_Iic_omega_one
  have hlt : ∀ a : L, a < ⊤ ↔ a.1 < ω₁ := fun a => Iff.rfl
  have hs : ∀ a : L, a < ⊤ → ∃ b, a < b ∧ b < ⊤ := fun a ha => by
    have h1 : Order.succ a.1 < ω₁ := (Cardinal.isSuccLimit_omega 1).succ_lt ha
    exact ⟨⟨Order.succ a.1, h1.le⟩, Order.lt_succ a.1, h1⟩
  have h0 : ∃ a : L, a < ⊤ := ⟨⟨0, (omega_pos 1).le⟩, (omega_pos 1 : 0 < ω₁)⟩
  have hω : ∀ s : ℕ → L, (∀ n, s n < ⊤) → ∃ a, a < ⊤ ∧ ∀ n, s n ≤ a := fun s hsl => by
    have h1 : ⨆ n, (s n).1 < ω₁ := iSup_lt_omega_one hsl
    exact ⟨⟨_, h1.le⟩, h1, fun n => Ordinal.le_iSup (fun n => (s n).1) n⟩
  exact ⟨F L, inferInstance, CF, isContact_CF, interpolation_CF, noAtoms_F, Tails,
    isWRep_Tails hs h0 hω, not_isGRep_Tails hs⟩
