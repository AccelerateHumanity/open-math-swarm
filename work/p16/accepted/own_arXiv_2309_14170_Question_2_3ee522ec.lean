import Mathlib

namespace Swarm

open Finset Classical

/-- Tutte step: a finite symmetric relation (loops allowed) with degrees at most `k > 0`, in which
every nonempty loopless vertex set sends out at least `k` edges, has an involution along its edges. -/
theorem match_of_cut {V : Type} [Fintype V] (A : V → V → Prop) (hsymm : ∀ v w, A v w → A w v)
    (k : ℕ) (hk : 0 < k) (hdeg : ∀ v, #{w | A v w} ≤ k)
    (hcut : ∀ S : Finset V, S.Nonempty → (∀ v ∈ S, ¬ A v v) →
      k ≤ ∑ v ∈ S, #{w | w ∉ S ∧ A v w}) :
    ∃ f : V → V, Function.Involutive f ∧ ∀ v, A v (f v) := by
  let D : SimpleGraph (Bool × V) :=
    { Adj := fun p q => p ≠ q ∧ ((p.1 = q.1 ∧ A p.2 q.2) ∨ (A p.2 p.2 ∧ A q.2 q.2))
      symm := ⟨by
        rintro p q ⟨h, h'⟩
        refine ⟨h.symm, ?_⟩
        rcases h' with h' | h'
        · exact Or.inl ⟨h'.1.symm, hsymm _ _ h'.2⟩
        · exact Or.inr ⟨h'.2, h'.1⟩⟩
      loopless := ⟨fun p h => h.1 rfl⟩ }
  have key : ∃ M : D.Subgraph, M.IsPerfectMatching := by
    rw [SimpleGraph.tutte]
    intro u hu
    unfold SimpleGraph.IsTutteViolator at hu
    set H := (⊤ : D.Subgraph).deleteVerts u with hH
    have hmem : ∀ v, v ∈ H.verts ↔ v ∉ u := by
      intro v; simp [hH]
    -- parity
    have hpar : (H.coe.oddComponents).ncard ≠ u.ncard + 1 := by
      intro h
      have h1 := SimpleGraph.odd_ncard_oddComponents (G := H.coe)
      rw [h] at h1
      have h2 : Nat.card H.verts + u.ncard = 2 * Fintype.card V := by
        have h3 : H.verts = uᶜ := by ext v; simp [hmem]
        rw [Nat.card_coe_set_eq, h3, add_comm, Set.ncard_add_ncard_compl]
        simp
      rcases Nat.even_or_odd u.ncard with h4 | h4
      · have := h1.1 h4.add_one
        have h5 : Odd (2 * Fintype.card V) := h2 ▸ this.add_even h4
        exact (Nat.not_odd_iff_even.2 (even_two_mul _)) h5
      · have : ¬ Odd (Nat.card H.verts) := fun h6 => by
          have := h1.2 h6
          exact (Nat.not_odd_iff_even.2 h4.add_one) this
        have h5 : Odd (2 * Fintype.card V) := h2 ▸ (Nat.not_odd_iff_even.1 this).add_odd h4
        exact (Nat.not_odd_iff_even.2 (even_two_mul _)) h5
    let O : Finset H.coe.ConnectedComponent := H.coe.oddComponents.toFinset
    have hO : u.ncard + 2 ≤ #O := by
      have : #O = H.coe.oddComponents.ncard := by
        rw [Set.ncard_eq_toFinset_card']
      omega
    let bad : H.coe.ConnectedComponent → Prop :=
      fun c => ∃ x : H.verts, H.coe.connectedComponentMk x = c ∧ A x.1.2 x.1.2
    have hbad : #(O.filter bad) ≤ 1 := by
      rw [card_le_one]
      intro c hc c' hc'
      obtain ⟨x, hx, hxA⟩ := (mem_filter.1 hc).2
      obtain ⟨y, hy, hyA⟩ := (mem_filter.1 hc').2
      rw [← hx, ← hy]
      by_cases hxy : x = y
      · rw [hxy]
      · apply SimpleGraph.ConnectedComponent.sound
        apply SimpleGraph.Adj.reachable
        have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
        have hx' := (hmem _).1 x.2
        have hy' := (hmem _).1 y.2
        simp only [SimpleGraph.Subgraph.coe_adj, hH, SimpleGraph.Subgraph.deleteVerts_adj]
        exact ⟨trivial, hx', trivial, hy', hne, Or.inr ⟨hxA, hyA⟩⟩
    have hgood : u.ncard + 1 ≤ #(O.filter fun c => ¬ bad c) := by
      have := card_filter_add_card_filter_not (s := O) bad
      omega
    -- edges between a good component and `u`
    let U : Finset (Bool × V) := u.toFinset
    have hU : #U = u.ncard := by rw [Set.ncard_eq_toFinset_card']
    let B : H.coe.ConnectedComponent → Finset (Bool × V × V) := fun c =>
      univ.filter fun p => (p.1, p.2.2) ∈ u ∧ A p.2.1 p.2.2 ∧
        ∃ h : (p.1, p.2.1) ∈ H.verts, H.coe.connectedComponentMk ⟨_, h⟩ = c
    have hB : ∀ c, ¬ bad c → k ≤ #(B c) := by
      intro c hc
      obtain ⟨⟨⟨s, v⟩, hv⟩, hvc⟩ := c.exists_rep
      let S : Finset V := univ.filter fun w =>
        ∃ h : (s, w) ∈ H.verts, H.coe.connectedComponentMk ⟨_, h⟩ = c
      have hS : ∀ w, w ∈ S ↔ ∃ h : (s, w) ∈ H.verts, H.coe.connectedComponentMk ⟨_, h⟩ = c := by
        intro w; simp [S]
      have h1 := hcut S ⟨v, (hS v).2 ⟨hv, hvc⟩⟩ (by
        intro w hw hA
        obtain ⟨h, hh⟩ := (hS w).1 hw
        exact hc ⟨⟨_, h⟩, hh, hA⟩)
      refine h1.trans ?_
      rw [← card_sigma]
      apply card_le_card_of_injOn (fun p => (s, p.1, p.2))
      · rintro ⟨w, w'⟩ hp
        simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_univ, true_and] at hp
        obtain ⟨hw, hw', hA⟩ := hp
        obtain ⟨h, hh⟩ := (hS w).1 hw
        simp only [B, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
        refine ⟨?_, hA, h, hh⟩
        by_contra hnu
        apply hw'
        have h' : (s, w') ∈ H.verts := (hmem _).2 hnu
        refine (hS w').2 ⟨h', ?_⟩
        rw [← hh]
        apply SimpleGraph.ConnectedComponent.sound
        apply SimpleGraph.Adj.reachable
        have hne : (s, w') ≠ (s, w) := by
          intro h0
          have : w' = w := congrArg Prod.snd h0
          exact hw' (this ▸ hw)
        have hx' := (hmem _).1 h
        simp only [SimpleGraph.Subgraph.coe_adj, hH, SimpleGraph.Subgraph.deleteVerts_adj]
        exact ⟨trivial, hnu, trivial, hx', hne, Or.inl ⟨rfl, hsymm _ _ hA⟩⟩
      · rintro ⟨w, w'⟩ _ ⟨x, x'⟩ _ h
        simp only [Prod.mk.injEq, true_and] at h
        rw [h.1, h.2]
    have hdisj : ∀ c ∈ O.filter (fun c => ¬ bad c), ∀ c' ∈ O.filter (fun c => ¬ bad c),
        c ≠ c' → Disjoint (B c) (B c') := by
      intro c _ c' _ hne
      rw [disjoint_left]
      intro p hp hp'
      obtain ⟨h, hh⟩ := (mem_filter.1 hp).2.2.2
      obtain ⟨h', hh'⟩ := (mem_filter.1 hp').2.2.2
      exact hne (hh.symm.trans hh')
    have h1 : #(O.filter fun c => ¬ bad c) * k ≤ #((O.filter fun c => ¬ bad c).biUnion B) := by
      rw [card_biUnion hdisj, ← smul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun c hc => hB c (mem_filter.1 hc).2
    have h2 : #((O.filter fun c => ¬ bad c).biUnion B) ≤ #U * k := by
      have : (O.filter fun c => ¬ bad c).biUnion B ⊆
          U.biUnion fun q => (univ.filter fun w => A q.2 w).image fun w => (q.1, w, q.2) := by
        intro p hp
        obtain ⟨c, _, hc⟩ := mem_biUnion.1 hp
        obtain ⟨hpu, hA, _⟩ := (mem_filter.1 hc).2
        refine mem_biUnion.2 ⟨(p.1, p.2.2), by simpa [U] using hpu, ?_⟩
        exact mem_image.2 ⟨p.2.1, by simpa using hsymm _ _ hA, rfl⟩
      refine (card_le_card this).trans (card_biUnion_le_card_mul _ _ _ ?_)
      intro q _
      exact card_image_le.trans (hdeg _)
    have h3 : #(O.filter fun c => ¬ bad c) ≤ #U := Nat.le_of_mul_le_mul_right (h1.trans h2) hk
    omega
  obtain ⟨M, hM⟩ := key
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
  choose g hg hg' using hM
  have hgg : ∀ p, g (g p) = p := fun p => (hg' _ _ (hg p).symm).symm
  refine ⟨fun v => if (g (false, v)).1 = false ∧ A v (g (false, v)).2 then (g (false, v)).2
    else v, ?_, ?_⟩
  · intro v
    by_cases h : (g (false, v)).1 = false ∧ A v (g (false, v)).2
    · have h1 : g (false, v) = (false, (g (false, v)).2) := Prod.ext h.1 rfl
      have h2 : g (false, (g (false, v)).2) = (false, v) := by rw [← h1, hgg]
      have h3 := hsymm _ _ h.2
      simp only [ite_eq_left h, h2]
      simp [h3]
    · simp only [ite_eq_right h]
  · intro v
    have h1 := (hg (false, v)).adj_sub
    by_cases h : (g (false, v)).1 = false ∧ A v (g (false, v)).2
    · simp only [ite_eq_left h]
      exact h.2
    · simp only [ite_eq_right h]
      rcases h1.2 with h2 | h2
      · exact absurd ⟨h2.1.symm, h2.2⟩ h
      · exact h2.1

/-- Number of edges of the pair graph leaving `S`, as a sum of indicators. -/
noncomputable def cutSum {R C : Type} [Fintype R] [Fintype C] (E S : R → C → Prop) : ℕ :=
  ∑ i, ∑ i', #{j | S i j ∧ E i' j} * #{j | E i j ∧ ¬ S i' j}

theorem cutSum_eq {R C : Type} [Fintype R] [Fintype C] (E S : R → C → Prop) :
    cutSum E S = ∑ i, ∑ i', ∑ j, ∑ j',
      if (S i j ∧ E i' j) ∧ (E i j' ∧ ¬ S i' j') then 1 else 0 := by
  unfold cutSum
  refine sum_congr rfl fun i _ => sum_congr rfl fun i' _ => ?_
  rw [card_filter, card_filter, sum_mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_
  by_cases h1 : S i j ∧ E i' j <;> by_cases h2 : E i j' ∧ ¬ S i' j' <;> simp [h1, h2]

theorem cutSum_transpose {R C : Type} [Fintype R] [Fintype C] (E S : R → C → Prop) :
    cutSum (fun j i => E i j) (fun j i => S i j) = cutSum E S := by
  rw [cutSum_eq, cutSum_eq]
  -- left: ∑ j j' i i', right: ∑ i i' j j'
  calc _ = ∑ j, ∑ i, ∑ j', ∑ i',
        (if (S i j ∧ E i j') ∧ (E i' j ∧ ¬ S i' j') then 1 else 0) :=
        sum_congr rfl fun j _ => sum_comm
    _ = ∑ i, ∑ j, ∑ j', ∑ i',
        (if (S i j ∧ E i j') ∧ (E i' j ∧ ¬ S i' j') then 1 else 0) := sum_comm
    _ = ∑ i, ∑ j, ∑ i', ∑ j',
        (if (S i j ∧ E i j') ∧ (E i' j ∧ ¬ S i' j') then 1 else 0) :=
        sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_comm
    _ = ∑ i, ∑ i', ∑ j, ∑ j',
        (if (S i j ∧ E i j') ∧ (E i' j ∧ ¬ S i' j') then 1 else 0) :=
        sum_congr rfl fun i _ => sum_comm
    _ = _ := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun i' _ =>
          sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_
        congr 1
        apply propext
        tauto

/-- The overlap `|S_i ∩ N(i')|`. -/
noncomputable def ov {R C : Type} [Fintype C] (E S : R → C → Prop) (i i' : R) : ℕ :=
  #{j | S i j ∧ E i' j}

/-- A pair of rows is unbalanced if its two overlaps are neither both `0` nor both `d`. -/
def Unb {R C : Type} [Fintype C] (E S : R → C → Prop) (d : ℕ) (i i' : R) : Prop :=
  ¬ (ov E S i i' = 0 ∧ ov E S i' i = 0) ∧ ¬ (ov E S i i' = d ∧ ov E S i' i = d)

theorem Unb.symm {R C : Type} [Fintype C] {E S : R → C → Prop} {d : ℕ} {i i' : R}
    (h : Unb E S d i i') : Unb E S d i' i :=
  ⟨fun h' => h.1 ⟨h'.2, h'.1⟩, fun h' => h.2 ⟨h'.2, h'.1⟩⟩

theorem ov_le {R C : Type} [Fintype C] {E S : R → C → Prop} {d : ℕ}
    (hd : ∀ i, #{j | E i j} = d) (i i' : R) : ov E S i i' ≤ d := by
  rw [← hd i']
  exact card_le_card fun j hj => by
    simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact hj.2

theorem ov_compl {R C : Type} [Fintype C] {E S : R → C → Prop} {d : ℕ}
    (hd : ∀ i, #{j | E i j} = d) (i i' : R) :
    ov E S i' i + #{j | E i j ∧ ¬ S i' j} = d := by
  have h := card_filter_add_card_filter_not (s := univ.filter fun j => E i j) (fun j => S i' j)
  rw [filter_filter, filter_filter, hd i] at h
  have h1 : ov E S i' i = #{j | E i j ∧ S i' j} := by
    unfold ov
    apply congrArg card
    ext j
    simp [and_comm]
  rw [h1]
  convert h

theorem two_cutSum_ge {R C : Type} [Fintype R] [Fintype C] {E S : R → C → Prop} {d : ℕ}
    (hd : ∀ i, #{j | E i j} = d) :
    #{p : R × R | Unb E S d p.1 p.2} * d ≤ 2 * cutSum E S := by
  have h1 : 2 * cutSum E S = ∑ p : R × R,
      (ov E S p.1 p.2 * #{j | E p.1 j ∧ ¬ S p.2 j} +
       ov E S p.2 p.1 * #{j | E p.2 j ∧ ¬ S p.1 j}) := by
    rw [sum_add_distrib, two_mul]
    congr 1
    · rw [Fintype.sum_prod_type]; rfl
    · rw [Fintype.sum_prod_type, sum_comm]; rfl
  rw [h1, ← smul_eq_mul]
  refine (card_nsmul_le_sum _ _ _ ?_).trans (sum_le_sum_of_subset (filter_subset _ _))
  rintro ⟨i, i'⟩ hp
  have hU : Unb E S d i i' := (mem_filter.1 hp).2
  have a1 := ov_compl (S := S) hd i i'
  have a2 := ov_compl (S := S) hd i' i
  unfold Unb at hU
  show d ≤ ov E S i i' * #{j | E i j ∧ ¬ S i' j} + ov E S i' i * #{j | E i' j ∧ ¬ S i j}
  generalize ov E S i i' = a at *
  generalize ov E S i' i = b at *
  generalize #{j | E i j ∧ ¬ S i' j} = b' at *
  generalize #{j | E i' j ∧ ¬ S i j} = a' at *
  obtain ⟨hU1, hU2⟩ := hU
  subst a1
  rcases Nat.eq_zero_or_pos a with ha | ha
  · have hb : 0 < b := Nat.pos_of_ne_zero fun h => hU1 ⟨ha, h⟩
    subst ha
    nlinarith
  · rcases Nat.eq_zero_or_pos a' with ha' | ha'
    · have hb : 0 < b' := by
        rcases Nat.eq_zero_or_pos b' with h | h
        · exact absurd ⟨by omega, by omega⟩ hU2
        · exact h
      subst ha'
      have : a = b + b' := by omega
      rw [this]
      nlinarith
    · nlinarith

theorem ov_diag {R C : Type} [Fintype C] {E S : R → C → Prop}
    (hl : ∀ i j, S i j → ¬ E i j) (i : R) : ov E S i i = 0 := by
  unfold ov
  rw [card_eq_zero, filter_eq_empty_iff]
  intro j _ h
  exact hl _ _ h.1 h.2

/-- If the cut is small, each row lies in fewer than `e` unbalanced pairs. -/
theorem row_unb_lt {R C : Type} [Fintype R] [Fintype C] {E S : R → C → Prop} {d e : ℕ}
    (hd : ∀ i, #{j | E i j} = d) (hl : ∀ i j, S i j → ¬ E i j) (hs : cutSum E S < d * e)
    (i : R) : #{i' | Unb E S d i i'} < e := by
  by_contra hc
  push Not at hc
  have h1 := two_cutSum_ge (S := S) hd
  have h2 : 2 * e ≤ #{p : R × R | Unb E S d p.1 p.2} := by
    have hsub : (univ.filter fun i' => Unb E S d i i').image (fun i' => (i, i')) ∪
        (univ.filter fun i' => Unb E S d i i').image (fun i' => (i', i)) ⊆
        univ.filter fun p : R × R => Unb E S d p.1 p.2 := by
      intro p hp
      rcases mem_union.1 hp with hp | hp
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
        simpa using hx
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
        have := (mem_filter.1 hx).2.symm
        simpa using this
    refine le_trans ?_ (card_le_card hsub)
    rw [card_union_of_disjoint, card_image_of_injective, card_image_of_injective]
    · omega
    · intro a b h; exact congrArg Prod.fst h
    · intro a b h; exact congrArg Prod.snd h
    · rw [disjoint_left]
      intro p hp hp'
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
      obtain ⟨y, hy, h⟩ := mem_image.1 hp'
      have hxi : x = i := (congrArg Prod.snd h).symm
      subst hxi
      have := (mem_filter.1 hx).2
      exact this.1 ⟨ov_diag hl _, ov_diag hl _⟩
  have h3 := Nat.mul_le_mul_right d h2
  nlinarith

theorem ov_full {R C : Type} [Fintype C] {E S : R → C → Prop} {d : ℕ}
    (hd : ∀ i, #{j | E i j} = d) {i i' : R} (h : ov E S i i' = d) {j : C} (hj : E i' j) :
    S i j := by
  have h1 := ov_compl (S := S) hd i' i
  have h2 : #{j | E i' j ∧ ¬ S i j} = 0 := by omega
  rw [card_eq_zero, filter_eq_empty_iff] at h2
  by_contra hn
  exact h2 (mem_univ j) ⟨hj, hn⟩

/-- If the cut is small, every `(i,j) ∈ S` has a neighbour `i'` of `j` with `N(i') ⊆ S_i`. -/
theorem exists_full {R C : Type} [Fintype R] [Fintype C] {E S : R → C → Prop} {d e : ℕ}
    (hd : ∀ i, #{j | E i j} = d) (he : ∀ j, #{i | E i j} = e)
    (hl : ∀ i j, S i j → ¬ E i j) (hs : cutSum E S < d * e) {i : R} {j : C} (hij : S i j) :
    ∃ i', E i' j ∧ ∀ j', E i' j' → S i j' := by
  by_contra hc
  push Not at hc
  have h1 := row_unb_lt hd hl hs i
  rw [← he j] at h1
  refine absurd (card_le_card ?_) (not_le.2 h1)
  intro i' hi'
  simp only [mem_filter, mem_univ, true_and] at hi' ⊢
  obtain ⟨j', hj', hn⟩ := hc i' hi'
  refine ⟨fun h => ?_, fun h => hn (ov_full hd h.1 hj')⟩
  have h0 := h.1
  unfold ov at h0
  rw [card_eq_zero, filter_eq_empty_iff] at h0
  exact h0 (mem_univ j) ⟨hij, hi'⟩

/-- The edge-cut bound for a connected biregular relation. -/
theorem cut_bound {R C : Type} [Fintype R] [Fintype C] {E S : R → C → Prop} {d e : ℕ}
    (hd : ∀ i, #{j | E i j} = d) (he : ∀ j, #{i | E i j} = e)
    (hconn : ∀ P : R → Prop, (∃ i, P i) → (∀ i i' j, P i → E i j → E i' j → P i') → ∀ i, P i)
    (hl : ∀ i j, S i j → ¬ E i j) (hne : ∃ i j, S i j) : d * e ≤ cutSum E S := by
  by_contra hs
  push Not at hs
  have hdpos : 0 < d := Nat.pos_of_ne_zero fun h => by simp [h] at hs
  obtain ⟨i₀, c, h0⟩ := hne
  -- every active row has an unbalanced partner
  have hact : ∀ i, (∃ j, S i j) → ∃ i', Unb E S d i i' := by
    rintro i ⟨j, hij⟩
    by_contra hn
    push Not at hn
    have hP : ∀ i' j', S i j' → E i' j' → ov E S i i' = d := by
      intro i' j' h1 h2
      by_contra h3
      refine hn i' ⟨fun h => ?_, fun h => h3 h.1⟩
      have h0 := h.1
      unfold ov at h0
      rw [card_eq_zero, filter_eq_empty_iff] at h0
      exact h0 (mem_univ j') ⟨h1, h2⟩
    obtain ⟨i', hi', _⟩ := exists_full hd he hl hs hij
    have := hconn (fun x => ov E S i x = d) ⟨i', hP _ _ hij hi'⟩
      (fun a b j' ha h1 h2 => hP _ _ (ov_full hd ha h1) h2) i
    rw [ov_diag hl] at this
    omega
  -- the column `c` of `S` has at least `e` elements
  have hT : e ≤ #{l | S l c} := by
    have hs' : cutSum (fun j i => E i j) (fun j i => S i j) < e * d := by
      rw [cutSum_transpose, mul_comm]; exact hs
    obtain ⟨j', _, h2⟩ := exists_full (E := fun j i => E i j) (S := fun j i => S i j)
      he hd (fun j i h => hl i j h) hs' h0
    rw [← he j']
    exact card_le_card fun l hl' => by
      simp only [mem_filter, mem_univ, true_and] at hl' ⊢; exact h2 l hl'
  have hN : ∀ k, E k c → ∃ j, S k j := by
    intro k hk
    by_contra hn
    push Not at hn
    refine absurd (hT.trans (card_le_card ?_)) (not_le.2 (row_unb_lt hd hl hs k))
    intro l hl'
    simp only [mem_filter, mem_univ, true_and] at hl' ⊢
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h0 := h.2
      unfold ov at h0
      rw [card_eq_zero, filter_eq_empty_iff] at h0
      exact h0 (mem_univ c) ⟨hl', hk⟩
    · have h3 : 0 < ov E S k l := by omega
      obtain ⟨j, hj⟩ := card_pos.1 h3
      exact hn j (mem_filter.1 hj).2.1
  have hA : 2 * e ≤ #{i | ∃ j, S i j} := by
    have hsub : (univ.filter fun l => S l c) ∪ (univ.filter fun k => E k c) ⊆
        univ.filter fun i => ∃ j, S i j := by
      intro x hx
      rcases mem_union.1 hx with hx | hx
      · exact mem_filter.2 ⟨mem_univ _, c, (mem_filter.1 hx).2⟩
      · exact mem_filter.2 ⟨mem_univ _, hN x (mem_filter.1 hx).2⟩
    refine le_trans ?_ (card_le_card hsub)
    rw [card_union_of_disjoint, he c]
    · omega
    · rw [disjoint_left]
      intro x hx hx'
      exact hl _ _ (mem_filter.1 hx).2 (mem_filter.1 hx').2
  have hQ : #{i | ∃ j, S i j} ≤ #{p : R × R | Unb E S d p.1 p.2} := by
    refine le_trans (card_le_card ?_) (card_image_le (f := Prod.fst))
    intro i hi
    obtain ⟨i', hi'⟩ := hact i (mem_filter.1 hi).2
    exact mem_image.2 ⟨(i, i'), by simpa using hi', rfl⟩
  have h1 := two_cutSum_ge (S := S) hd
  have h3 := Nat.mul_le_mul_right d (hA.trans hQ)
  nlinarith

/-- Connected biregular relations have an involution matching on `R × C`. -/
theorem biregular_involution {R C : Type} [Fintype R] [Fintype C] {E : R → C → Prop} {d e : ℕ}
    (hd : ∀ i, #{j | E i j} = d) (he : ∀ j, #{i | E i j} = e) (hpos : 0 < d * e)
    (hconn : ∀ P : R → Prop, (∃ i, P i) → (∀ i i' j, P i → E i j → E i' j → P i') → ∀ i, P i) :
    ∃ f : R × C → R × C, Function.Involutive f ∧
      ∀ p, E p.1 (f p).2 ∧ E (f p).1 p.2 := by
  apply match_of_cut (fun p q : R × C => E p.1 q.2 ∧ E q.1 p.2) (fun p q h => ⟨h.2, h.1⟩)
    (d * e) hpos
  · intro p
    have h1 : #((univ.filter fun i => E i p.2) ×ˢ (univ.filter fun j => E p.1 j)) = d * e := by
      rw [card_product, hd, he, mul_comm]
    rw [← h1]
    apply card_le_card
    intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq
    simp [hq.1, hq.2]
  · intro S hS hl
    have h1 := cut_bound (S := fun i j => (i, j) ∈ S) hd he hconn
      (fun i j h h' => hl _ h ⟨h', h'⟩) (by obtain ⟨⟨i, j⟩, h⟩ := hS; exact ⟨i, j, h⟩)
    refine h1.trans (le_of_eq ?_)
    rw [cutSum_eq]
    have h2 := calc (∑ i, ∑ i', ∑ j, ∑ j', (if ((i, j) ∈ S ∧ E i' j) ∧ (E i j' ∧ (i', j') ∉ S)
          then 1 else 0)) = ∑ i, ∑ j, ∑ i', ∑ j', (if ((i, j) ∈ S ∧ E i' j) ∧ (E i j' ∧ (i', j') ∉ S)
          then 1 else 0) := sum_congr rfl fun i _ => sum_comm
      _ = ∑ p : R × C, ∑ q : R × C, (if (p ∈ S ∧ E q.1 p.2) ∧ (E p.1 q.2 ∧ q ∉ S)
          then 1 else 0) := by
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
          rw [Fintype.sum_prod_type]
      _ = ∑ p : R × C, if p ∈ S then #{w | w ∉ S ∧ E p.1 w.2 ∧ E w.1 p.2} else 0 := by
          refine sum_congr rfl fun p _ => ?_
          split_ifs with h
          · rw [card_filter]
            refine sum_congr rfl fun q _ => ?_
            congr 1
            apply propext
            tauto
          · simp [h]
      _ = ∑ p ∈ S, #{w | w ∉ S ∧ E p.1 w.2 ∧ E w.1 p.2} := by rw [sum_ite_mem, univ_inter]
    convert h2

/-! ### The full transformation semigroup -/

/-- `I` is a transversal of the partition `K`. -/
def Tr {n : ℕ} (K : Setoid (Fin n)) (I : Finset (Fin n)) : Prop :=
  ∀ x, ∃! y, y ∈ I ∧ K x y

theorem tr_comap {n : ℕ} (K : Setoid (Fin n)) (σ : Equiv.Perm (Fin n)) (I : Finset (Fin n)) :
    Tr (K.comap σ) I ↔ Tr K (I.map σ.toEmbedding) := by
  constructor
  · intro h x
    obtain ⟨y, ⟨hy, hxy⟩, hu⟩ := h (σ.symm x)
    refine ⟨σ y, ⟨by simpa using hy, by simpa [Setoid.comap_rel] using hxy⟩, ?_⟩
    rintro z ⟨hz, hxz⟩
    have := hu (σ.symm z) ⟨by simpa [mem_map_equiv] using hz, by simpa [Setoid.comap_rel] using hxz⟩
    rw [← this]; simp
  · intro h x
    obtain ⟨y, ⟨hy, hxy⟩, hu⟩ := h (σ x)
    refine ⟨σ.symm y, ⟨by simpa [mem_map_equiv] using hy,
      by simpa [Setoid.comap_rel] using hxy⟩, ?_⟩
    rintro z ⟨hz, hxz⟩
    have := hu (σ z) ⟨by simpa using hz, by simpa [Setoid.comap_rel] using hxz⟩
    rw [← this]; simp

theorem tr_card {n : ℕ} {K : Setoid (Fin n)} {I : Finset (Fin n)} (h : Tr K I) :
    #I = Nat.card (Quotient K) := by
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.ofBijective (fun y : I => (Quotient.mk K y.1)) ⟨?_, ?_⟩)
  · intro a b hab
    have h1 : K a.1 b.1 := Quotient.exact hab
    obtain ⟨y, _, hu⟩ := h a.1
    exact Subtype.ext ((hu _ ⟨a.2, K.refl _⟩).trans (hu _ ⟨b.2, h1⟩).symm)
  · intro q
    induction q using Quotient.inductionOn with
    | h x =>
      obtain ⟨y, ⟨hy, hxy⟩, _⟩ := h x
      exact ⟨⟨y, hy⟩, Quotient.sound (K.symm hxy)⟩

theorem exists_common_tr {n : ℕ} (K : Setoid (Fin n)) (x y : Fin n) (hxy : ¬ K x y) :
    ∃ I, Tr K I ∧ Tr (K.comap (Equiv.swap x y)) I := by
  let r : Fin n → Fin n := fun z => if K z x then x else if K z y then y else
    (Quotient.mk K z).out
  have hr1 : ∀ z, K z (r z) := by
    intro z
    simp only [r]
    split_ifs with h1 h2
    · exact h1
    · exact h2
    · exact K.symm (Quotient.mk_out (s := K) z)
  have hr2 : ∀ z w, K z w → r z = r w := by
    intro z w h
    have e1 : K z x ↔ K w x := ⟨fun h' => K.trans (K.symm h) h', fun h' => K.trans h h'⟩
    have e2 : K z y ↔ K w y := ⟨fun h' => K.trans (K.symm h) h', fun h' => K.trans h h'⟩
    have e3 : Quotient.mk K z = Quotient.mk K w := Quotient.sound h
    simp only [r, e1, e2, e3]
  have hrx : r x = x := by simp [r]
  have hry : r y = y := by
    have : ¬ K y x := fun h => hxy (K.symm h)
    simp [r, this]
  have hT : Tr K (univ.image r) := by
    intro z
    refine ⟨r z, ⟨mem_image_of_mem _ (mem_univ _), hr1 z⟩, ?_⟩
    rintro w ⟨hw, hzw⟩
    obtain ⟨v, _, rfl⟩ := mem_image.1 hw
    exact (hr2 _ _ (K.trans hzw (K.symm (hr1 v)))).symm
  refine ⟨univ.image r, hT, ?_⟩
  rw [tr_comap]
  convert hT using 1
  have hx : x ∈ univ.image r := mem_image.2 ⟨x, mem_univ _, hrx⟩
  have hy : y ∈ univ.image r := mem_image.2 ⟨y, mem_univ _, hry⟩
  ext z
  rw [mem_map_equiv, Equiv.symm_swap]
  rcases eq_or_ne z x with rfl | h1
  · simp only [Equiv.swap_apply_left, hx, hy]
  · rcases eq_or_ne z y with rfl | h2
    · simp only [Equiv.swap_apply_right, hx, hy]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem exists_tr {n : ℕ} (K : Setoid (Fin n)) : ∃ I, Tr K I := by
  refine ⟨univ.image fun z => (Quotient.mk K z).out, fun z => ?_⟩
  refine ⟨(Quotient.mk K z).out, ⟨mem_image.2 ⟨z, mem_univ _, rfl⟩,
    K.symm (Quotient.mk_out (s := K) z)⟩, ?_⟩
  rintro w ⟨hw, hzw⟩
  obtain ⟨v, _, rfl⟩ := mem_image.1 hw
  have h1 : K z v := K.trans hzw (Quotient.mk_out (s := K) v)
  have : Quotient.mk K z = Quotient.mk K v := Quotient.sound h1
  simp only [this]

/-- Rows: the partitions of the same type as `K₀`. -/
abbrev Row {n : ℕ} (K₀ : Setoid (Fin n)) : Type :=
  {K : Setoid (Fin n) // ∃ σ : Equiv.Perm (Fin n), K = K₀.comap σ}

/-- Columns: the sets with as many elements as `K₀` has classes. -/
abbrev Col {n : ℕ} (K₀ : Setoid (Fin n)) : Type :=
  {I : Finset (Fin n) // #I = Nat.card (Quotient K₀)}

instance {n : ℕ} (K₀ : Setoid (Fin n)) : Finite (Row K₀) :=
  Finite.of_surjective (fun σ : Equiv.Perm (Fin n) => (⟨K₀.comap σ, σ, rfl⟩ : Row K₀))
    (by rintro ⟨K, σ, rfl⟩; exact ⟨σ, rfl⟩)

noncomputable instance {n : ℕ} (K₀ : Setoid (Fin n)) : Fintype (Row K₀) := Fintype.ofFinite _

theorem comap_comap' {n : ℕ} (K : Setoid (Fin n)) (σ τ : Equiv.Perm (Fin n)) :
    (K.comap σ).comap τ = K.comap (σ * τ : Equiv.Perm (Fin n)) := by
  ext x y; simp [Setoid.comap_rel]

theorem comap_one' {n : ℕ} (K : Setoid (Fin n)) : K.comap (1 : Equiv.Perm (Fin n)) = K := by
  ext x y; simp [Setoid.comap_rel]

theorem type_involution {n : ℕ} (K₀ : Setoid (Fin n)) :
    ∃ f : Row K₀ × Col K₀ → Row K₀ × Col K₀, Function.Involutive f ∧
      ∀ p, Tr p.1.1 (f p).2.1 ∧ Tr (f p).1.1 p.2.1 := by
  obtain ⟨I₀, hI₀⟩ := exists_tr K₀
  let r₀ : Row K₀ := ⟨K₀, 1, (comap_one' K₀).symm⟩
  let c₀ : Col K₀ := ⟨I₀, tr_card hI₀⟩
  let E : Row K₀ → Col K₀ → Prop := fun K I => Tr K.1 I.1
  have hd : ∀ i, #{j | E i j} = #{j | E r₀ j} := by
    rintro ⟨K, σ, rfl⟩
    refine card_bij (fun I _ => ⟨I.1.map σ.toEmbedding, by rw [card_map]; exact I.2⟩) ?_ ?_ ?_
    · intro I hI
      simp only [mem_filter, mem_univ, true_and, E, r₀] at hI ⊢
      exact (tr_comap _ _ _).1 hI
    · intro I _ J _ h
      exact Subtype.ext (map_injective _ (congrArg Subtype.val h))
    · intro J hJ
      simp only [mem_filter, mem_univ, true_and, E, r₀] at hJ
      have h1 : (J.1.map σ.symm.toEmbedding).map σ.toEmbedding = J.1 := by
        ext z; simp [mem_map_equiv]
      refine ⟨⟨J.1.map σ.symm.toEmbedding, by rw [card_map]; exact J.2⟩, ?_, Subtype.ext h1⟩
      simp only [mem_filter, mem_univ, true_and, E]
      rw [tr_comap, h1]
      exact hJ
  have he : ∀ j, #{i | E i j} = #{i | E i c₀} := by
    intro J
    obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm (Fin n), I₀.map τ.toEmbedding = J.1 := by
      have hc : #I₀ = #J.1 := (tr_card hI₀).trans J.2.symm
      have e : {x // x ∈ I₀} ≃ {x // x ∈ J.1} := Finset.equivOfCardEq hc
      refine ⟨e.extendSubtype, ?_⟩
      apply eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨w, hw, rfl⟩ := mem_map.1 hz
        exact e.extendSubtype_mem w hw
      · rw [card_map, hc]
    have hback : ∀ K : Row K₀, ∀ ρ : Equiv.Perm (Fin n), ∃ σ : Equiv.Perm (Fin n),
        K.1.comap ρ = K₀.comap σ := by
      rintro ⟨K, σ, rfl⟩ ρ
      exact ⟨σ * ρ, comap_comap' _ _ _⟩
    refine card_bij (fun K _ => ⟨K.1.comap τ, hback K τ⟩) ?_ ?_ ?_
    · intro K hK
      simp only [mem_filter, mem_univ, true_and, E, c₀] at hK ⊢
      rw [tr_comap, hτ]; exact hK
    · intro K _ L _ h
      have h1 : K.1.comap τ = L.1.comap τ := congrArg Subtype.val h
      apply Subtype.ext
      have h2 := congrArg (fun M : Setoid (Fin n) => M.comap (τ⁻¹ : Equiv.Perm (Fin n))) h1
      simpa only [comap_comap', mul_inv_cancel, comap_one'] using h2
    · intro K hK
      simp only [mem_filter, mem_univ, true_and, E, c₀] at hK
      have h1 : (K.1.comap (τ⁻¹ : Equiv.Perm (Fin n))).comap τ = K.1 := by
        rw [comap_comap', inv_mul_cancel, comap_one']
      refine ⟨⟨K.1.comap (τ⁻¹ : Equiv.Perm (Fin n)), hback K _⟩, ?_, Subtype.ext h1⟩
      simp only [mem_filter, mem_univ, true_and, E]
      rw [← hτ, ← tr_comap, h1]
      exact hK
  apply biregular_involution hd he
  · exact Nat.mul_pos (card_pos.2 ⟨c₀, by simpa [E, r₀, c₀] using hI₀⟩)
      (card_pos.2 ⟨r₀, by simpa [E, r₀, c₀] using hI₀⟩)
  · intro P hP hcl
    have step : ∀ σ : Equiv.Perm (Fin n), ∀ (K : Setoid (Fin n)) (h : _)
        (h' : ∃ ρ : Equiv.Perm (Fin n), K.comap σ = K₀.comap ρ),
        P ⟨K, h⟩ → P ⟨K.comap σ, h'⟩ := by
      intro σ
      induction σ using Equiv.Perm.swap_induction_on with
      | one =>
        intro K h h' hPK
        have : (⟨K.comap (1 : Equiv.Perm (Fin n)), h'⟩ : Row K₀) = ⟨K, h⟩ :=
          Subtype.ext (comap_one' K)
        rw [this]; exact hPK
      | swap_mul f x y hxy ih =>
        intro K h h' hPK
        have h1 : ∃ ρ : Equiv.Perm (Fin n), K.comap (Equiv.swap x y) = K₀.comap ρ := by
          obtain ⟨ρ, rfl⟩ := h
          exact ⟨_, comap_comap' _ _ _⟩
        have h2 : P ⟨K.comap (Equiv.swap x y), h1⟩ := by
          by_cases hK : K x y
          · have h3 : K.comap (Equiv.swap x y) = K := by
              have h4 : ∀ z, K (Equiv.swap x y z) z := by
                intro z
                rcases eq_or_ne z x with rfl | hz
                · rw [Equiv.swap_apply_left]; exact K.symm hK
                · rcases eq_or_ne z y with rfl | hz'
                  · rw [Equiv.swap_apply_right]; exact hK
                  · rw [Equiv.swap_apply_of_ne_of_ne hz hz']
              ext a b
              rw [Setoid.comap_rel]
              exact ⟨fun h => K.trans (K.symm (h4 a)) (K.trans h (h4 b)),
                fun h => K.trans (h4 a) (K.trans h (K.symm (h4 b)))⟩
            have : (⟨K.comap (Equiv.swap x y), h1⟩ : Row K₀) = ⟨K, h⟩ := Subtype.ext h3
            rw [this]; exact hPK
          · obtain ⟨I, hI, hI'⟩ := exists_common_tr K x y hK
            have hcard : #I = Nat.card (Quotient K₀) := by
              obtain ⟨ρ, hρ⟩ := h
              rw [hρ, tr_comap] at hI
              rw [← tr_card hI, card_map]
            exact hcl ⟨K, h⟩ _ ⟨I, hcard⟩ hPK hI hI'
        have h3 : (K.comap (Equiv.swap x y)).comap f =
            K.comap (Equiv.swap x y * f : Equiv.Perm (Fin n)) := comap_comap' _ _ _
        have h4 := ih _ h1 (h3 ▸ h') h2
        have : (⟨_, h'⟩ : Row K₀) = ⟨_, h3 ▸ h'⟩ := Subtype.ext h3.symm
        rw [this]; exact h4
    obtain ⟨⟨K, σ, rfl⟩, hPK⟩ := hP
    rintro ⟨L, τ, rfl⟩
    have h1 : (K₀.comap σ).comap (σ⁻¹ * τ : Equiv.Perm (Fin n)) = K₀.comap τ := by
      rw [comap_comap', mul_inv_cancel_left]
    have h2 := step (σ⁻¹ * τ) _ ⟨σ, rfl⟩ ⟨τ, h1⟩ hPK
    have h3 : (⟨K₀.comap τ, τ, rfl⟩ : Row K₀) = ⟨_, τ, h1⟩ := Subtype.ext h1.symm
    rw [h3]; exact h2

/-- `b` is a (semigroup) inverse of `a` in the full transformation semigroup `T_n` of all maps
`Fin n → Fin n` under composition: `a b a = a` and `b a b = b`. -/
def IsInverse {n : ℕ} (a b : Fin n → Fin n) : Prop :=
  a ∘ b ∘ a = a ∧ b ∘ a ∘ b = b

/-- Peter M. Higgins, "Finite regular semigroups with permutations that map elements to inverses",
arXiv:2309.14170, Question 2 (affirmative answer): for every `n`, the full transformation semigroup
`T_n` has an involution matching, i.e. a map `φ : T_n → T_n` with `φ (φ a) = a` such that `φ a`
is an inverse of `a` for every `a`. -/
def Statement : Prop :=
  ∀ n : ℕ, ∃ φ : (Fin n → Fin n) → (Fin n → Fin n),
    Function.Involutive φ ∧ ∀ a, IsInverse a (φ a)

theorem inverse_unique {n : ℕ} {a b b' : Fin n → Fin n} (h : IsInverse a b) (h' : IsInverse a b')
    (hk : Setoid.ker b = Setoid.ker b') (hi : univ.image b = univ.image b') : b = b' := by
  have e1 : ∀ x, a (b (a x)) = a x := fun x => congrFun h.1 x
  have e2 : ∀ x, b (a (b x)) = b x := fun x => congrFun h.2 x
  have e2' : ∀ x, b' (a (b' x)) = b' x := fun x => congrFun h'.2 x
  have hk' : ∀ x y, b' x = b' y → b x = b y := by
    intro x y hxy
    have : (Setoid.ker b') x y := hxy
    rw [← hk] at this
    exact this
  funext x
  have h1 : b (a (b' x)) = b x := hk' _ _ (e2' x)
  have h2 : a (b x) = a (b' x) := by
    rw [← h1, e1]
  have h3 : b' x ∈ univ.image b := hi ▸ mem_image_of_mem _ (mem_univ _)
  obtain ⟨v, _, hv⟩ := mem_image.1 h3
  have h4 := congrArg b h2
  rw [e2, ← hv, e2] at h4
  rw [h4, hv]

theorem inverse_exists {n : ℕ} (a : Fin n → Fin n) (K : Setoid (Fin n)) (I : Finset (Fin n))
    (h1 : Tr (Setoid.ker a) I) (h2 : Tr K (univ.image a)) :
    ∃ b, IsInverse a b ∧ Setoid.ker b = K ∧ univ.image b = I := by
  choose z hz hzu using h2
  choose y hy hyu using h1
  -- `z x` is the representative of `x` in the image of `a`; `y x` that of `x` in `I`
  have hzz : ∀ x, ∃ w, a w = z x := fun x => by
    obtain ⟨w, _, hw⟩ := mem_image.1 (hz x).1
    exact ⟨w, hw⟩
  choose w hw using hzz
  have hay : ∀ x, a (y x) = a x := fun x => ((hy x).2 : a x = a (y x)).symm
  have hyy : ∀ x x', a x = a x' → y x = y x' := fun x x' h =>
    hyu x' _ ⟨(hy x).1, (h.symm.trans (hay x).symm : a x' = a (y x))⟩
  have hzK : ∀ x x', K x x' → z x = z x' := fun x x' h =>
    hzu x' _ ⟨(hz x).1, K.trans (K.symm h) (hz x).2⟩
  have hza : ∀ x, z (a x) = a x := fun x =>
    (hzu (a x) _ ⟨mem_image_of_mem _ (mem_univ _), K.refl _⟩).symm
  have hab : ∀ x, a (y (w x)) = z x := fun x => (hay _).trans (hw x)
  refine ⟨fun x => y (w x), ⟨?_, ?_⟩, ?_, ?_⟩
  · funext x
    simp only [Function.comp_apply]
    rw [hab, hza]
  · funext x
    simp only [Function.comp_apply]
    apply hyy
    rw [hw, hab, ← hw x, hza]
  · ext x x'
    constructor
    · intro h
      have h' : y (w x) = y (w x') := h
      have h3 : z x = z x' := by rw [← hab, ← hab, h']
      exact K.trans (hz x).2 (h3 ▸ K.symm (hz x').2)
    · intro h
      exact hyy _ _ (by rw [hw, hw, hzK _ _ h])
  · ext v
    constructor
    · intro hv
      obtain ⟨x, _, rfl⟩ := mem_image.1 hv
      exact (hy _).1
    · intro hv
      refine mem_image.2 ⟨a v, mem_univ _, ?_⟩
      have h3 : a v = a (w (a v)) := by rw [hw, hza]
      exact (hyu (w (a v)) v ⟨hv, h3.symm⟩).symm

/-- Two partitions have the same type. -/
def typeSetoid (n : ℕ) : Setoid (Setoid (Fin n)) where
  r K L := ∃ σ : Equiv.Perm (Fin n), K = L.comap σ
  iseqv := by
    refine ⟨fun K => ⟨1, (comap_one' K).symm⟩, ?_, ?_⟩
    · rintro K L ⟨σ, rfl⟩
      exact ⟨σ⁻¹, by rw [comap_comap', mul_inv_cancel, comap_one']⟩
    · rintro K L M ⟨σ, rfl⟩ ⟨τ, rfl⟩
      exact ⟨τ * σ, comap_comap' _ _ _⟩

theorem image_card {n : ℕ} (a : Fin n → Fin n) :
    #(univ.image a) = Nat.card (Quotient (Setoid.ker a)) := by
  rw [Nat.card_congr (Setoid.quotientKerEquivRange a), Nat.card_coe_set_eq,
    ← Set.ncard_coe_finset]
  congr 1
  ext; simp

theorem comap_card {n : ℕ} (K : Setoid (Fin n)) (σ : Equiv.Perm (Fin n)) :
    Nat.card (Quotient (K.comap σ)) = Nat.card (Quotient K) := by
  obtain ⟨I, hI⟩ := exists_tr (K.comap σ)
  rw [← tr_card hI, ← tr_card ((tr_comap _ _ _).1 hI), card_map]

/-- **Question 2 of arXiv:2309.14170**: `T_n` has an involution matching. -/
theorem solution : Statement := by
  intro n
  choose F hF hFT using fun K₀ : Setoid (Fin n) => type_involution K₀
  let rep : Setoid (Fin n) → Setoid (Fin n) := fun K => (Quotient.mk (typeSetoid n) K).out
  have hrep : ∀ K, ∃ σ : Equiv.Perm (Fin n), K = (rep K).comap σ := fun K =>
    (typeSetoid n).symm (Quotient.mk_out (s := typeSetoid n) K)
  -- the row/column pair of `a`, relative to a representative `K₀` of its type
  let G : ∀ (K₀ : Setoid (Fin n)) (a : Fin n → Fin n), Row K₀ × Col K₀ → Prop :=
    fun K₀ a p => p.1.1 = Setoid.ker a ∧ p.2.1 = univ.image a
  have hG : ∀ a, ∃ p, G (rep (Setoid.ker a)) a p := by
    intro a
    refine ⟨(⟨Setoid.ker a, hrep _⟩, ⟨univ.image a, ?_⟩), rfl, rfl⟩
    obtain ⟨σ, hσ⟩ := hrep (Setoid.ker a)
    rw [image_card]
    conv_lhs => rw [hσ]
    exact comap_card _ _
  have key : ∀ a, ∃ b, IsInverse a b ∧ ∃ p, G (rep (Setoid.ker a)) a p ∧
      G (rep (Setoid.ker a)) b (F _ p) := by
    intro a
    obtain ⟨p, hp⟩ := hG a
    have h := hFT _ p
    rw [hp.1, hp.2] at h
    obtain ⟨b, hb, hk, hi⟩ := inverse_exists a _ _ h.1 h.2
    exact ⟨b, hb, p, hp, hk.symm, hi.symm⟩
  choose φ hφ p hp hq using key
  refine ⟨φ, fun a => ?_, hφ⟩
  have hsame : rep (Setoid.ker (φ a)) = rep (Setoid.ker a) := by
    have h1 : (Quotient.mk (typeSetoid n) (Setoid.ker (φ a))) =
        Quotient.mk (typeSetoid n) (Setoid.ker a) := by
      apply Quotient.sound
      have h2 := (F _ (p a)).1.2
      rw [(hq a).1] at h2
      exact (typeSetoid n).trans h2 ((typeSetoid n).symm (hrep _))
    simp only [rep, h1]
  -- the pair of `φ (φ a)` is the pair of `a`
  have hp' := hp (φ a)
  have hq' := hq (φ a)
  generalize p (φ a) = q at hp' hq'
  revert q
  rw [hsame]
  intro q hp' hq'
  have hqp : q = F _ (p a) :=
    Prod.ext (Subtype.ext (hp'.1.trans (hq a).1.symm)) (Subtype.ext (hp'.2.trans (hq a).2.symm))
  rw [hqp, hF] at hq'
  exact inverse_unique (hφ (φ a)) ⟨(hφ a).2, (hφ a).1⟩
    (hq'.1.symm.trans (hp a).1) (hq'.2.symm.trans (hp a).2)

end Swarm
