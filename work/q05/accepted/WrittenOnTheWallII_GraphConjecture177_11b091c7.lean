import FormalConjectures.WrittenOnTheWallII.GraphConjecture177

namespace Swarm

open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `f` is constant along the edges of `G` inside `M`. -/
def LC (G : SimpleGraph α) (M : Finset α) (f : α → ℕ) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, G.Adj x y → f x = f y

/-- `M` induces a connected (or empty) subgraph. -/
def Cn (G : SimpleGraph α) (M : Finset α) : Prop :=
  ∀ f, LC G M f → ∀ x ∈ M, ∀ y ∈ M, f x = f y

lemma cn_extend {G : SimpleGraph α} {D E : Finset α} (hD : Cn G D) (hDE : D ⊆ E)
    (h : ∀ x ∈ E, x ∉ D → ∃ y ∈ D, G.Adj x y) : Cn G E := by
  intro f hf
  have key : ∀ x ∈ E, ∃ y ∈ D, f x = f y := by
    intro x hx
    by_cases hxD : x ∈ D
    · exact ⟨x, hxD, rfl⟩
    · obtain ⟨y, hy, ha⟩ := h x hx hxD
      exact ⟨y, hy, hf x hx y (hDE hy) ha⟩
  intro x hx y hy
  obtain ⟨x', hx', e1⟩ := key x hx
  obtain ⟨y', hy', e2⟩ := key y hy
  rw [e1, e2]
  exact hD f (fun a ha b hb hab => hf a (hDE ha) b (hDE hb) hab) x' hx' y' hy'

lemma split {G : SimpleGraph α} {S : Finset α} {z : α} (h : ¬ Cn G (S.erase z)) (t : α) :
    ∃ Q ⊆ S.erase z, Q.Nonempty ∧ t ∉ Q ∧
      ∀ x ∈ Q, ∀ y ∈ S, G.Adj x y → y ∈ Q ∨ y = z := by
  classical
  unfold Cn at h
  push Not at h
  obtain ⟨f, hf, p, hp, q, hq, hne⟩ := h
  obtain ⟨r, hr, hrt⟩ : ∃ r ∈ S.erase z, f r ≠ f t := by
    by_cases hpt : f p = f t
    · exact ⟨q, hq, fun h => hne (hpt.trans h.symm)⟩
    · exact ⟨p, hp, hpt⟩
  refine ⟨(S.erase z).filter (fun v => f v = f r), filter_subset _ _, ⟨r, by simp [mem_erase.mp hr]⟩,
    ?_, ?_⟩
  · intro h
    exact hrt (mem_filter.mp h).2.symm
  · intro x hx y hy ha
    obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
    by_cases hyz : y = z
    · exact Or.inr hyz
    · left
      have hy1 : y ∈ S.erase z := mem_erase.mpr ⟨hyz, hy⟩
      exact mem_filter.mpr ⟨hy1, (hf x hx1 y hy1 ha).symm.trans hx2⟩

/-- An "end piece" avoiding `v0`, none of whose vertices is a cut vertex. -/
lemma endpiece {G : SimpleGraph α} {S : Finset α} (hS : Cn G S) {z0 : α} (hz0 : z0 ∈ S)
    (hcut : ¬ Cn G (S.erase z0)) (v0 : α) :
    ∃ z ∈ S, ∃ Q ⊆ S.erase z, Q.Nonempty ∧ v0 ∉ Q ∧
      (∀ x ∈ Q, ∀ y ∈ S, G.Adj x y → y ∈ Q ∨ y = z) ∧ ∀ y ∈ Q, Cn G (S.erase y) := by
  classical
  let P : Finset α → Prop := fun Q => ∃ z ∈ S, Q ⊆ S.erase z ∧ Q.Nonempty ∧ v0 ∉ Q ∧
      (∀ x ∈ Q, ∀ y ∈ S, G.Adj x y → y ∈ Q ∨ y = z)
  obtain ⟨Q0, h1, h2, h3, h4⟩ := split hcut v0
  obtain ⟨Q, hQ, hmin⟩ := (univ.filter P).exists_min_image Finset.card
    ⟨Q0, mem_filter.mpr ⟨mem_univ _, z0, hz0, h1, h2, h3, h4⟩⟩
  obtain ⟨-, z, hz, q1, q2, q3, q4⟩ := mem_filter.mp hQ
  refine ⟨z, hz, Q, q1, q2, q3, q4, ?_⟩
  intro y hy
  by_contra hc
  obtain ⟨Y, y1, y2, y3, y4⟩ := split hc z
  have hyS : y ∈ S := mem_of_mem_erase (q1 hy)
  have hsub : Y ⊆ Q := by
    by_contra hns
    obtain ⟨u, huY, huQ⟩ := not_subset.mp hns
    have hstep : ∀ x ∈ S, ∀ t ∈ S, G.Adj x t → (x ∈ Y ∧ x ∉ Q) → (t ∈ Y ∧ t ∉ Q) := by
      intro x hx t ht ha hh
      have htQ : t ∉ Q := by
        intro htQ
        rcases q4 t htQ x hx ha.symm with h | h
        · exact hh.2 h
        · exact y3 (h ▸ hh.1)
      refine ⟨?_, htQ⟩
      rcases y4 x hh.1 t ht ha with h | h
      · exact h
      · exact (htQ (h ▸ hy)).elim
    have := hS (fun v => if v ∈ Y ∧ v ∉ Q then 1 else 0) (by
      intro x hx t ht ha
      have e : (x ∈ Y ∧ x ∉ Q) ↔ (t ∈ Y ∧ t ∉ Q) :=
        ⟨hstep x hx t ht ha, hstep t ht x hx ha.symm⟩
      by_cases hh : x ∈ Y ∧ x ∉ Q
      · simp only [ite_eq_left hh, ite_eq_left (e.mp hh)]
      · simp only [ite_eq_right hh, ite_eq_right (fun h => hh (e.mpr h))]) u (mem_of_mem_erase (y1 huY)) z hz
    simp [huY, huQ, y3] at this
  have hlt : Y.card < Q.card := by
    apply card_lt_card
    refine ⟨hsub, fun h => ?_⟩
    exact (mem_erase.mp (y1 (h hy))).1 rfl
  have := hmin Y (mem_filter.mpr ⟨mem_univ _, y, hyS, y1, y2, fun h => q3 (hsub h), y4⟩)
  omega

/-- Adding a vertex that meets `N.card` different classes merges them. -/
lemma add_vertex {G : SimpleGraph α} {D N : Finset α} {f : α → ℕ} {a : α} {r : ℕ}
    (hf : LC G D f) (hND : N ⊆ D) (hNa : ∀ x ∈ N, G.Adj a x) (hN : N.Nonempty)
    (hinj : Set.InjOn f N) (hr : ∀ g, LC G D g → (D.image g).card ≤ r)
    (g : α → ℕ) (hg : LC G (insert a D) g) : ((insert a D).image g).card + N.card ≤ r + 1 := by
  classical
  have hgN : ∀ x ∈ N, g x = g a := fun x hx =>
    (hg a (mem_insert_self _ _) x (mem_insert_of_mem (hND hx)) (hNa x hx)).symm
  let h : α → ℕ := fun x => Nat.pair (f x) (g x)
  have hh : LC G D h := by
    intro x hx y hy ha
    simp only [h, hf x hx y hy ha, hg x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) ha]
  have h1 := hr h hh
  have e1 : (N.image h).card = N.card := by
    apply card_image_of_injOn
    intro x hx y hy hxy
    exact hinj hx hy (Nat.pair_eq_pair.mp hxy).1
  let X := (D.image h).filter (fun p => p.unpair.2 = g a)
  let Y := (D.image h).filter (fun p => ¬ p.unpair.2 = g a)
  have hXY : X.card + Y.card = (D.image h).card := card_filter_add_card_filter_not _
  have hX : N.image h ⊆ X := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_image_of_mem _ (hND hx), by simp [h, hgN x hx]⟩
  have hY : ((insert a D).image g).erase (g a) ⊆ Y.image (fun p => p.unpair.2) := by
    intro v hv
    obtain ⟨hne, hv⟩ := mem_erase.mp hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    rcases mem_insert.mp hx with rfl | hx
    · exact (hne rfl).elim
    · exact mem_image.mpr ⟨h x, mem_filter.mpr ⟨mem_image_of_mem _ hx, by simpa [h] using hne⟩,
        by simp [h]⟩
  have c1 := card_le_card hX
  have c2 := (card_le_card hY).trans card_image_le
  have c3 : (((insert a D).image g).erase (g a)).card + 1 = ((insert a D).image g).card :=
    card_erase_add_one (mem_image_of_mem _ (mem_insert_self _ _))
  omega

lemma connect {G : SimpleGraph α} {M S : Finset α} (hS : Cn G S)
    (hA : ∀ x ∈ S, x ∉ M → ∀ y ∈ S, y ∉ M → ¬ G.Adj x y)
    (hdom : ∀ x ∈ S, x ∉ M → ∃ y ∈ M, G.Adj x y) (r : ℕ) :
    ∀ D, M ⊆ D → D ⊆ S → (∀ f, LC G D f → (D.image f).card ≤ r + 1) →
      ∃ D', D ⊆ D' ∧ D' ⊆ S ∧ Cn G D' ∧ D'.card ≤ D.card + r := by
  classical
  induction r with
  | zero =>
    intro D h1 h2 h3
    refine ⟨D, Subset.refl _, h2, ?_, by omega⟩
    intro f hf x hx y hy
    exact card_le_one.mp (h3 f hf) _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
  | succ r ih =>
    intro D h1 h2 h3
    by_cases hc : Cn G D
    · exact ⟨D, Subset.refl _, h2, hc, by omega⟩
    have hc' := hc
    unfold Cn at hc'
    push Not at hc'
    obtain ⟨f, hf, p, hp, q, hq, hne⟩ := hc'
    obtain ⟨a, haS, haD, u, hu, w, hw, hau, haw, huw⟩ : ∃ a ∈ S, a ∉ D ∧ ∃ u ∈ D, ∃ w ∈ D,
        G.Adj a u ∧ G.Adj a w ∧ f u ≠ f w := by
      by_contra hno
      push Not at hno
      have hm : ∀ x, ∃ y, x ∈ S → x ∉ M → y ∈ M ∧ G.Adj x y := by
        intro x
        by_cases h : x ∈ S ∧ x ∉ M
        · obtain ⟨y, hy⟩ := hdom x h.1 h.2
          exact ⟨y, fun _ _ => hy⟩
        · exact ⟨x, fun a b => (h ⟨a, b⟩).elim⟩
      choose m hm using hm
      have hmm : ∀ x ∈ S, x ∉ D → m x ∈ D ∧ G.Adj x (m x) := fun x hx hxD =>
        ⟨h1 (hm x hx (fun h => hxD (h1 h))).1, (hm x hx (fun h => hxD (h1 h))).2⟩
      have := hS (fun v => if v ∈ D then f v else f (m v)) (by
        intro x hx y hy ha
        by_cases hxD : x ∈ D <;> by_cases hyD : y ∈ D
        · simpa [hxD, hyD] using hf x hxD y hyD ha
        · simpa [hxD, hyD] using
            hno y hy hyD x hxD (m y) (hmm y hy hyD).1 ha.symm (hmm y hy hyD).2
        · simpa [hxD, hyD] using
            hno x hx hxD (m x) (hmm x hx hxD).1 y hyD (hmm x hx hxD).2 ha
        · exact (hA x hx (fun h => hxD (h1 h)) y hy (fun h => hyD (h1 h)) ha).elim)
        p (h2 hp) q (h2 hq)
      simp only [ite_eq_left hp, ite_eq_left hq] at this
      exact hne this
    have huw' : u ≠ w := fun h => huw (by rw [h])
    have hb : ∀ g, LC G (insert a D) g → ((insert a D).image g).card ≤ r + 1 := by
      intro g hg
      have := add_vertex (N := {u, w}) (a := a) hf (by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hu
        · rw [mem_singleton.mp hx]; exact hw) (by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hau
        · rw [mem_singleton.mp hx]; exact haw) ⟨u, by simp⟩ (by
        intro x hx y hy hxy
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · rfl
        · exact (huw hxy).elim
        · exact (huw hxy.symm).elim
        · rfl) h3 g hg
      rw [card_pair huw'] at this
      omega
    obtain ⟨D', d1, d2, d3, d4⟩ := ih (insert a D) (h1.trans (subset_insert _ _))
      (insert_subset haS h2) hb
    refine ⟨D', (subset_insert _ _).trans d1, d2, d3, ?_⟩
    rw [card_insert_of_notMem haD] at d4
    omega

lemma exists_R {G : SimpleGraph α} [DecidableRel G.Adj] {A : Finset α}
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) {v0 a1 : α} {s : ℕ}
    (hs : ∀ v, v ≠ v0 → s + 1 ≤ G.degree v) (hconn : Cn G univ) (ha1 : a1 ∈ A) (ha1' : a1 ≠ v0) :
    ∀ j ≤ s, ∃ R : Finset α, Disjoint R A ∧ R.card = j ∧ Cn G Rᶜ := by
  classical
  intro j
  induction j with
  | zero => intro _; exact ⟨∅, by simp, by simp, by simpa using hconn⟩
  | succ j ih =>
    intro hj
    obtain ⟨R, r1, r2, r3⟩ := ih (by omega)
    by_contra hno
    have hcut : ∀ x, x ∉ R → x ∉ A → ¬ Cn G (Rᶜ.erase x) := by
      intro x hx hxA hc
      refine hno ⟨insert x R, ?_, ?_, ?_⟩
      · exact disjoint_insert_left.mpr ⟨hxA, r1⟩
      · rw [card_insert_of_notMem hx, r2]
      · rwa [compl_insert]
    obtain ⟨x, hx, hxR⟩ : ∃ x ∈ G.neighborFinset a1, x ∉ R := by
      by_contra h
      push Not at h
      have := card_le_card (show G.neighborFinset a1 ⊆ R from h)
      rw [card_neighborFinset_eq_degree] at this
      have := hs a1 ha1'
      omega
    have hxA : x ∉ A := fun h => hA a1 ha1 x h ((mem_neighborFinset _ _ _).mp hx)
    obtain ⟨z, hz, Q, q1, ⟨a, haQ⟩, q3, q4, q5⟩ :=
      endpiece r3 (mem_compl.mpr hxR) (hcut x hxR hxA) v0
    have hQA : ∀ y ∈ Q, y ∈ A := by
      intro y hy
      by_contra hyA
      exact hcut y (mem_compl.mp (mem_of_mem_erase (q1 hy))) hyA (q5 y hy)
    have hsub : G.neighborFinset a ⊆ insert z R := by
      intro u hu
      have hau := (mem_neighborFinset _ _ _).mp hu
      by_cases huR : u ∈ R
      · exact mem_insert_of_mem huR
      · rcases q4 a haQ u (mem_compl.mpr huR) hau with h | h
        · exact (hA a (hQA a haQ) u (hQA u h) hau).elim
        · rw [h]; exact mem_insert_self _ _
    have h1 := (card_le_card hsub).trans (card_insert_le _ _)
    rw [card_neighborFinset_eq_degree] at h1
    have := hs a (fun h => q3 (h ▸ haQ))
    omega

lemma core {G : SimpleGraph α} [DecidableRel G.Adj] {A : Finset α}
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) (hmax : ∀ x, x ∉ A → ∃ a ∈ A, G.Adj x a)
    {v0 a1 : α} {s : ℕ}
    (hs : ∀ v, v ≠ v0 → s + 1 ≤ G.degree v) (hconn : Cn G univ) (ha1 : a1 ∈ A) (ha1' : a1 ≠ v0) :
    ∃ D T : Finset α, D.Nonempty ∧ Cn G D ∧ (∀ x, x ∉ D → ∃ y ∈ D, G.Adj x y) ∧
      Disjoint T A ∧ (∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) ∧
      D.card + A.card + (s + 1) ≤ Fintype.card α + T.card := by
  classical
  -- choose `R` and `f` with as many classes as possible
  let P : ℕ → Prop := fun k => ∃ (R : Finset α) (f : α → ℕ), Disjoint R A ∧ R.card = s ∧ Cn G Rᶜ ∧
    LC G (R ∪ A)ᶜ f ∧ ((R ∪ A)ᶜ.image f).card = k
  have hPbd : ∀ k, P k → k ≤ Fintype.card α := by
    rintro k ⟨R, f, -, -, -, -, rfl⟩
    exact card_image_le.trans (card_le_univ _)
  obtain ⟨k, ⟨R, f, r1, r2, r3, hf, hk⟩, hkmax⟩ : ∃ k, P k ∧ ∀ j, P j → j ≤ k := by
    obtain ⟨R, r1, r2, r3⟩ := exists_R hA hs hconn ha1 ha1' s le_rfl
    have h0 : P ((R ∪ A)ᶜ.image (fun _ => 0)).card :=
      ⟨R, fun _ => 0, r1, r2, r3, fun _ _ _ _ _ => rfl, rfl⟩
    refine ⟨Nat.findGreatest P (Fintype.card α), Nat.findGreatest_spec (hPbd _ h0) h0, ?_⟩
    intro j hj
    exact Nat.le_findGreatest (hPbd _ hj) hj
  set M := (R ∪ A)ᶜ with hM
  have memM : ∀ x, x ∈ M ↔ x ∉ R ∧ x ∉ A := by intro x; simp [hM]
  have hbd : ∀ g, LC G M g → (M.image g).card ≤ k := fun g hg =>
    hkmax _ ⟨R, g, r1, r2, r3, hg, rfl⟩
  have hcard : M.card + s + A.card = Fintype.card α := by
    have h1 := card_compl_add_card (R ∪ A)
    rw [← hM] at h1
    rw [card_union_of_disjoint r1] at h1
    omega
  have hAR : ∀ x ∈ A, x ∉ R := fun x hx hR => Finset.disjoint_left.mp r1 hR hx
  have hSA : ∀ x ∈ Rᶜ, x ∉ M → x ∈ A := by
    intro x hx hxM
    by_contra h
    exact hxM ((memM x).mpr ⟨mem_compl.mp hx, h⟩)
  have hMS : M ⊆ Rᶜ := fun x hx => mem_compl.mpr ((memM x).mp hx).1
  -- `M` is nonempty
  obtain ⟨m0, hm0, hm0'⟩ : ∃ m ∈ M, G.Adj a1 m := by
    by_contra h
    push Not at h
    have hsub : G.neighborFinset a1 ⊆ R := by
      intro u hu
      have hau := (mem_neighborFinset _ _ _).mp hu
      by_contra huR
      exact h u ((memM u).mpr ⟨huR, fun huA => hA a1 ha1 u huA hau⟩) hau
    have := card_le_card hsub
    rw [card_neighborFinset_eq_degree] at this
    have := hs a1 ha1'
    omega
  have hdomA : ∀ a ∈ A, ∃ m ∈ M, G.Adj a m := by
    intro a ha
    by_contra h
    push Not at h
    have ham : a ≠ m0 := fun e => ((memM m0).mp hm0).2 (e ▸ ha)
    have := r3 (fun v => if v = a then 1 else 0) (by
      have aux : ∀ y ∈ Rᶜ, ¬ G.Adj a y := by
        intro y hy hay
        by_cases hyM : y ∈ M
        · exact h y hyM hay
        · exact hA a ha y (hSA y hy hyM) hay
      intro x hx y hy hxy
      have h1 : x ≠ a := fun e => aux y hy (e ▸ hxy)
      have h2 : y ≠ a := fun e => aux x hx (e ▸ hxy.symm)
      simp [h1, h2]) a (mem_compl.mpr (hAR a ha)) m0 (hMS hm0)
    simp [ham.symm] at this
  have hconnect := connect (M := M) r3
    (fun x hx hx' y hy hy' => hA x (hSA x hx hx') y (hSA y hy hy'))
    (fun x hx hx' => hdomA x (hSA x hx hx'))
  have hk1 : 1 ≤ k := by
    rw [← hk]
    exact card_pos.mpr ⟨_, mem_image_of_mem f hm0⟩
  -- one representative of each class
  obtain ⟨T, hTM, hTk, hTinj⟩ : ∃ T ⊆ M, T.card = k ∧ Set.InjOn f T := by
    have : ∀ c, ∃ x, c ∈ M.image f → x ∈ M ∧ f x = c := by
      intro c
      by_cases hc : c ∈ M.image f
      · obtain ⟨x, hx⟩ := mem_image.mp hc
        exact ⟨x, fun _ => hx⟩
      · exact ⟨m0, fun h => (hc h).elim⟩
    choose g hg using this
    refine ⟨(M.image f).image g, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hx
      exact (hg c hc).1
    · rw [card_image_of_injOn, hk]
      intro c hc d hd hcd
      rw [← (hg c hc).2, ← (hg d hd).2, hcd]
    · intro x hx y hy hxy
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hx
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hy
      rw [(hg c hc).2, (hg d hd).2] at hxy
      rw [hxy]
  have hTind : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y := by
    intro x hx y hy ha
    exact ha.ne (hTinj hx hy (hf x (hTM hx) y (hTM hy) ha))
  have hTA : Disjoint T A := Finset.disjoint_left.mpr fun x hx => ((memM x).mp (hTM hx)).2
  by_cases hW : ∀ w ∈ R, ∃ m ∈ M, G.Adj w m
  · obtain ⟨D, d1, d2, d3, d4⟩ := hconnect (k - 1) M (Subset.refl _) hMS
      (fun g hg => by have := hbd g hg; omega)
    refine ⟨D, T, ⟨m0, d1 hm0⟩, d3, ?_, hTA, hTind, by omega⟩
    intro x hx
    have hxM : x ∉ M := fun h => hx (d1 h)
    obtain ⟨m, hm, ha⟩ : ∃ m ∈ M, G.Adj x m := by
      by_cases hxR : x ∈ R
      · exact hW x hxR
      · exact hdomA x (hSA x (mem_compl.mpr hxR) hxM)
    exact ⟨m, d1 hm, ha⟩
  push Not at hW
  obtain ⟨w, hwR, hw⟩ := hW
  have hwA : w ∉ A := fun h => hAR w h hwR
  have hwM : w ∉ M := fun h => ((memM w).mp h).1 hwR
  -- a good first connector
  obtain ⟨a, haA, hav, hainj⟩ : ∃ a ∈ A, a ≠ v0 ∧
      Set.InjOn f (M.filter (fun m => G.Adj a m) : Finset α) := by
    by_contra hno
    have hno' : ∀ a ∈ A, a ≠ v0 → ∃ p ∈ M, ∃ q ∈ M, G.Adj a p ∧ G.Adj a q ∧ f p = f q ∧ p ≠ q := by
      intro a ha hav
      by_contra h
      refine hno ⟨a, ha, hav, ?_⟩
      intro p hp q hq hpq
      obtain ⟨p1, p2⟩ := mem_filter.mp (mem_coe.mp hp)
      obtain ⟨q1, q2⟩ := mem_filter.mp (mem_coe.mp hq)
      by_contra hne
      exact h ⟨p, p1, q, q1, p2, q2, hpq, hne⟩
    let N := (M.image f).sup id + 1
    have hN : ∀ x ∈ M, f x ≠ N := by
      intro x hx h
      have : id (f x) ≤ (M.image f).sup id := le_sup (mem_image_of_mem f hx)
      simp only [id, N] at this h
      omega
    have hNi : N ∉ M.image f := by
      intro h
      obtain ⟨x, hx, e⟩ := mem_image.mp h
      exact hN x hx e
    have X : ∀ p ∈ M, (∃ q ∈ M, q ≠ p ∧ f q = f p) → ¬ Cn G (Rᶜ.erase p) := by
      rintro p hp ⟨q, hq, hqp, hfq⟩ hc
      obtain ⟨p', hp', hpp'⟩ : ∃ p' ∈ M, G.Adj p p' := by
        by_contra h
        push Not at h
        have h1 := hbd (Function.update f p N) (by
          intro x hx y hy hxy
          have h1 : x ≠ p := fun e => h y hy (e ▸ hxy)
          have h2 : y ≠ p := fun e => h x hx (e ▸ hxy.symm)
          simp only [Function.update_of_ne h1, Function.update_of_ne h2]
          exact hf x hx y hy hxy)
        have h2 : insert N (M.image f) ⊆ M.image (Function.update f p N) := by
          intro c hc
          rcases mem_insert.mp hc with rfl | hc
          · exact mem_image.mpr ⟨p, hp, by simp⟩
          · obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
            by_cases hxp : x = p
            · exact mem_image.mpr ⟨q, hq, by rw [Function.update_of_ne hqp, hfq, hxp]⟩
            · exact mem_image.mpr ⟨x, hx, by rw [Function.update_of_ne hxp]⟩
        have h3 := card_le_card h2
        rw [card_insert_of_notMem hNi, hk] at h3
        omega
      have hpR := ((memM p).mp hp).1
      have hpA := ((memM p).mp hp).2
      have hwp : w ≠ p := fun e => hpR (e ▸ hwR)
      let R' := insert p (R.erase w)
      have memR' : ∀ x, x ∈ R' ↔ x = p ∨ (x ≠ w ∧ x ∈ R) := by intro x; simp [R']
      have hR'1 : Disjoint R' A := by
        rw [Finset.disjoint_left]
        intro x hx hxA
        rcases (memR' x).mp hx with rfl | h
        · exact hpA hxA
        · exact hAR x hxA h.2
      have hR'2 : R'.card = s := by
        have : p ∉ R.erase w := fun h => hpR (mem_of_mem_erase h)
        rw [card_insert_of_notMem this, card_erase_add_one hwR, r2]
      have hR'3 : Cn G R'ᶜ := by
        refine cn_extend hc ?_ ?_
        · intro x hx
          obtain ⟨h1, h2⟩ := mem_erase.mp hx
          rw [mem_compl, memR']
          rw [mem_compl] at h2
          tauto
        · intro x hx hx'
          rw [mem_compl, memR'] at hx
          rw [mem_erase, mem_compl] at hx'
          have hxw : x = w := by tauto
          obtain ⟨b, hb, hwb⟩ := hmax w hwA
          refine ⟨b, mem_erase.mpr ⟨fun e => hpA (e ▸ hb), mem_compl.mpr (hAR b hb)⟩, hxw ▸ hwb⟩
      have memM' : ∀ x, x ∈ (R' ∪ A)ᶜ ↔ (x = w ∨ (x ∈ M ∧ x ≠ p)) := by
        intro x
        rw [mem_compl, mem_union, memR', memM]
        by_cases h : x = w
        · subst h; simp [hwp, hwA]
        · tauto
      have h1 : P ((R' ∪ A)ᶜ.image (Function.update f w N)).card := by
        refine ⟨R', _, hR'1, hR'2, hR'3, ?_, rfl⟩
        intro x hx y hy hxy
        rcases (memM' x).mp hx with hx' | ⟨hx', -⟩ <;> rcases (memM' y).mp hy with hy' | ⟨hy', -⟩
        · rw [hx', hy']
        · exact (hw y hy' (hx' ▸ hxy)).elim
        · exact (hw x hx' (hy' ▸ hxy.symm)).elim
        · have h1 : x ≠ w := fun e => hwM (e ▸ hx')
          have h2 : y ≠ w := fun e => hwM (e ▸ hy')
          rw [Function.update_of_ne h1, Function.update_of_ne h2]
          exact hf x hx' y hy' hxy
      have h2 : insert N (M.image f) ⊆ (R' ∪ A)ᶜ.image (Function.update f w N) := by
        intro c hc
        rcases mem_insert.mp hc with rfl | hc
        · exact mem_image.mpr ⟨w, (memM' w).mpr (Or.inl rfl), by simp⟩
        · obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
          by_cases hxp : x = p
          · refine mem_image.mpr ⟨p', (memM' p').mpr (Or.inr ⟨hp', hpp'.ne'⟩), ?_⟩
            rw [Function.update_of_ne (fun e : p' = w => hwM (e ▸ hp')), hxp]
            exact (hf p hp p' hp' hpp').symm
          · refine mem_image.mpr ⟨x, (memM' x).mpr (Or.inr ⟨hx, hxp⟩), ?_⟩
            rw [Function.update_of_ne (fun e : x = w => hwM (e ▸ hx))]
      have h3 := card_le_card h2
      rw [card_insert_of_notMem hNi, hk] at h3
      have := hkmax _ h1
      omega
    obtain ⟨p, hp, q, hq, -, -, hpq, hne⟩ := hno' a1 ha1 ha1'
    obtain ⟨z, hz, Q, q1, ⟨x, hxQ⟩, q3, q4, q5⟩ :=
      endpiece r3 (hMS hp) (X p hp ⟨q, hq, hne.symm, hpq.symm⟩) v0
    have hQM : ∀ y ∈ Q, y ∈ M := by
      intro y hy
      by_contra hyM
      have hyA := hSA y (mem_of_mem_erase (q1 hy)) hyM
      obtain ⟨p, hp, q, hq, hyp, hyq, hpq, hne⟩ := hno' y hyA (fun e => q3 (e ▸ hy))
      have e1 : p = z := (q4 y hy p (hMS hp) hyp).resolve_left
        fun h => X p hp ⟨q, hq, hne.symm, hpq.symm⟩ (q5 p h)
      have e2 : q = z := (q4 y hy q (hMS hq) hyq).resolve_left
        fun h => X q hq ⟨p, hp, hne, hpq⟩ (q5 q h)
      exact hne (e1.trans e2.symm)
    have hxM := hQM x hxQ
    have hsub : G.neighborFinset x ⊆ insert z (R.erase w) := by
      intro u hu
      have hxu := (mem_neighborFinset _ _ _).mp hu
      by_cases huR : u ∈ R
      · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => hw x hxM (e ▸ hxu.symm), huR⟩)
      · rcases q4 x hxQ u (mem_compl.mpr huR) hxu with h | h
        · exact (X x hxM ⟨u, hQM u h, hxu.ne', (hf x hxM u (hQM u h) hxu).symm⟩ (q5 x hxQ)).elim
        · rw [h]; exact mem_insert_self _ _
    have h1 := (card_le_card hsub).trans (card_insert_le _ _)
    rw [card_neighborFinset_eq_degree, card_erase_add_one hwR, r2] at h1
    have := hs x (fun h => q3 (h ▸ hxQ))
    omega
  set N := M.filter (fun m => G.Adj a m) with hNdef
  have hNne : N.Nonempty := by
    obtain ⟨m, hm, ham⟩ := hdomA a haA
    exact ⟨m, mem_filter.mpr ⟨hm, ham⟩⟩
  have hadd := add_vertex (G := G) (D := M) (N := N) (f := f) (a := a) (r := k) hf
    (filter_subset _ _) (fun x hx => (mem_filter.mp hx).2) hNne hainj hbd
  have haM : a ∉ M := fun h => ((memM a).mp h).2 haA
  have hNk : N.card ≤ k := by
    rw [← hk, ← card_image_of_injOn hainj]
    exact card_le_card (image_subset_image (filter_subset _ _))
  obtain ⟨D, d1, d2, d3, d4⟩ := hconnect (k - N.card) (insert a M) (subset_insert _ _)
    (insert_subset (mem_compl.mpr (hAR a haA)) hMS) (fun g hg => by have := hadd g hg; omega)
  rw [card_insert_of_notMem haM] at d4
  have hMD : M ⊆ D := (subset_insert _ _).trans d1
  let U := R.filter (fun u => ¬ G.Adj a u)
  have hU : U.card + 1 ≤ N.card := by
    have hsub : G.neighborFinset a ⊆ N ∪ R.filter (fun u => G.Adj a u) := by
      intro u hu
      have hau := (mem_neighborFinset _ _ _).mp hu
      by_cases huR : u ∈ R
      · exact mem_union_right _ (mem_filter.mpr ⟨huR, hau⟩)
      · exact mem_union_left _ (mem_filter.mpr
          ⟨(memM u).mpr ⟨huR, fun h => hA a haA u h hau⟩, hau⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_neighborFinset_eq_degree] at h1
    have h2 : (R.filter (fun u => G.Adj a u)).card + U.card = R.card :=
      card_filter_add_card_filter_not _
    have := hs a hav
    omega
  have hg : ∀ x, ∃ b, x ∉ A → b ∈ A ∧ G.Adj x b := by
    intro x
    by_cases h : x ∈ A
    · exact ⟨x, fun h' => (h' h).elim⟩
    · obtain ⟨b, hb⟩ := hmax x h
      exact ⟨b, fun _ => hb⟩
  choose g hg using hg
  have hgU : ∀ u ∈ U, g u ∈ A ∧ G.Adj u (g u) := fun u hu =>
    hg u (fun h => hAR u h (mem_filter.mp hu).1)
  have hwT : w ∉ T := fun h => hwM (hTM h)
  refine ⟨D ∪ U.image g, insert w T, ⟨m0, mem_union_left _ (hMD hm0)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine cn_extend d3 subset_union_left ?_
    intro x hx hxD
    rcases mem_union.mp hx with h | h
    · exact (hxD h).elim
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
      obtain ⟨m, hm, ha⟩ := hdomA _ (hgU u hu).1
      exact ⟨m, hMD hm, ha⟩
  · intro x hx
    rw [mem_union, not_or] at hx
    by_cases hxR : x ∈ R
    · by_cases hax : G.Adj a x
      · exact ⟨a, mem_union_left _ (d1 (mem_insert_self _ _)), hax.symm⟩
      · have hxU : x ∈ U := mem_filter.mpr ⟨hxR, hax⟩
        exact ⟨g x, mem_union_right _ (mem_image_of_mem _ hxU), (hgU x hxU).2⟩
    · obtain ⟨m, hm, ha⟩ := hdomA x (hSA x (mem_compl.mpr hxR) (fun h => hx.1 (hMD h)))
      exact ⟨m, mem_union_left _ (hMD hm), ha⟩
  · exact disjoint_insert_left.mpr ⟨hwA, hTA⟩
  · intro x hx y hy hxy
    rcases mem_insert.mp hx with hx' | hx' <;> rcases mem_insert.mp hy with hy' | hy'
    · exact hxy.ne (hx'.trans hy'.symm)
    · exact hw y (hTM hy') (hx' ▸ hxy)
    · exact hw x (hTM hx') (hy' ▸ hxy.symm)
    · exact hTind x hx' y hy' hxy
  · rw [card_insert_of_notMem hwT, hTk]
    have h1 := card_union_le D (U.image g)
    have h2 : (U.image g).card ≤ U.card := card_image_le
    omega

/-- A connected dominating set yields a spanning tree with many leaves. -/
lemma Ls_ge [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj] {D : Finset α}
    (hne : D.Nonempty) (hD : Cn G D) (hdom : ∀ x, x ∉ D → ∃ y ∈ D, G.Adj x y) :
    (Fintype.card α : ℝ) - D.card ≤ Ls G := by
  classical
  have hp : ∀ x, ∃ y, x ∉ D → y ∈ D ∧ G.Adj x y := by
    intro x
    by_cases h : x ∈ D
    · exact ⟨x, fun h' => (h' h).elim⟩
    · obtain ⟨y, hy⟩ := hdom x h
      exact ⟨y, fun _ => hy⟩
  choose p hp using hp
  let H : SimpleGraph α :=
    { Adj := fun u v => G.Adj u v ∧
        ((u ∈ D ∧ v ∈ D) ∨ (u ∉ D ∧ v = p u) ∨ (v ∉ D ∧ u = p v))
      symm := by
        constructor
        rintro u v ⟨h, h'⟩
        exact ⟨h.symm, by tauto⟩
      loopless := ⟨fun u h => h.1.ne rfl⟩ }
  have hHG : H ≤ G := fun _ _ h => h.1
  have hin : ∀ x ∈ D, ∀ y ∈ D, H.Reachable x y := by
    intro x hx y hy
    have := hD (fun v => if H.Reachable x v then 1 else 0) (by
      intro u hu v hv huv
      have ha : H.Adj u v := ⟨huv, Or.inl ⟨hu, hv⟩⟩
      have e : H.Reachable x u ↔ H.Reachable x v :=
        ⟨fun h => h.trans ha.reachable, fun h => h.trans ha.symm.reachable⟩
      simp only [e]) x hx y hy
    by_contra hc
    simp [hc] at this
  have hto : ∀ x, ∃ y ∈ D, H.Reachable x y := by
    intro x
    by_cases hx : x ∈ D
    · exact ⟨x, hx, Reachable.refl x⟩
    · have ha : H.Adj x (p x) := ⟨(hp x hx).2, Or.inr (Or.inl ⟨hx, rfl⟩)⟩
      exact ⟨p x, (hp x hx).1, ha.reachable⟩
  have hHc : H.Connected := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨x', hx', h1⟩ := hto x
    obtain ⟨y', hy', h2⟩ := hto y
    exact h1.trans ((hin x' hx' y' hy').trans h2.symm)
  obtain ⟨T, hTH, hT⟩ := hHc.exists_isTree_le
  have hTG := hTH.trans hHG
  let T' : Subgraph G := SimpleGraph.toSubgraph T hTG
  have hiso : T'.coe ≃g T :=
    { toEquiv := Equiv.Set.univ α
      map_rel_iff' := by intro a b; rfl }
  have hT' : T'.IsSpanning ∧ T'.coe.IsTree := by
    refine ⟨fun v => Set.mem_univ v, ?_⟩
    exact hiso.isTree_iff.mpr hT
  have hleaf : ∀ x, x ∉ D → T'.degree x = 1 := by
    intro x hx
    rw [Subgraph.degree_eq_one_iff_existsUnique_adj]
    obtain ⟨y, hy⟩ : ∃ y, T.Adj x y := by
      have := hT.connected.preconnected.degree_pos_of_nontrivial x
      obtain ⟨y, hy⟩ := card_pos.mp this
      exact ⟨y, (mem_neighborFinset _ _ _).mp hy⟩
    have huniq : ∀ v, T.Adj x v → v = p x := by
      intro v hv
      obtain ⟨-, h | h | h⟩ := hTH hv
      · exact (hx h.1).elim
      · exact h.2
      · exact (hx (h.2 ▸ (hp v h.1).1)).elim
    exact ⟨y, hy, fun v hv => (huniq v hv).trans (huniq y hy).symm⟩
  have hbd : BddAbove (Set.image (fun T : Subgraph G =>
      ((T.verts.toFinset.filter (fun v => T.degree v = 1)).card : ℝ))
      { T : Subgraph G | T.IsSpanning ∧ IsTree T.coe }) := by
    refine ⟨Fintype.card α, ?_⟩
    rintro _ ⟨T, -, rfl⟩
    exact Nat.cast_le.mpr (card_le_univ _)
  have hle : ((T'.verts.toFinset.filter (fun v => T'.degree v = 1)).card : ℝ) ≤ Ls G := by
    unfold Ls
    refine le_trans (le_of_eq ?_) (le_csSup hbd ⟨T', hT', rfl⟩)
    rfl
  have hsub : Dᶜ ⊆ T'.verts.toFinset.filter (fun v => T'.degree v = 1) := by
    intro x hx
    refine mem_filter.mpr ⟨?_, hleaf x (mem_compl.mp hx)⟩
    rw [Set.mem_toFinset]
    exact Set.mem_univ x
  have h1 := card_le_card hsub
  have h2 := card_compl_add_card D
  have h3 : (Fintype.card α : ℝ) = (Dᶜ.card : ℝ) + D.card := by exact_mod_cast h2.symm
  have h4 : (Dᶜ.card : ℝ) ≤ ((T'.verts.toFinset.filter (fun v => T'.degree v = 1)).card : ℝ) := by
    exact_mod_cast h1
  linarith

lemma b_ge (G : SimpleGraph α) {A T : Finset α} (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hT : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) (hd : Disjoint T A) :
    (A.card : ℝ) + T.card ≤ b G := by
  classical
  have : (T ∪ A).card ≤ largestInducedBipartiteSubgraphSize G := by
    apply le_csSup
    · exact ⟨Fintype.card α, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
    · refine ⟨T ∪ A, (induce_isBipartite_iff_exists_coloring G _).mpr
        ⟨fun v => if v ∈ T then 0 else 1, ?_⟩, rfl⟩
      intro u hu v hv huv
      by_cases h1 : u ∈ T <;> by_cases h2 : v ∈ T
      · exact (hT u h1 v h2 huv).elim
      · simp [h1, h2]
      · simp [h1, h2]
      · exact (hA u ((mem_union.mp hu).resolve_left h1) v ((mem_union.mp hv).resolve_left h2)
          huv).elim
  rw [card_union_of_disjoint hd] at this
  unfold b
  have h : ((T.card + A.card : ℕ) : ℝ) ≤ (largestInducedBipartiteSubgraphSize G : ℝ) := by
    exact_mod_cast this
  push_cast at h
  linarith

/-- All vertices but at most one have degree at least the second smallest degree. -/
lemma sigma_spec [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj] :
    ∃ v0, ∀ v, v ≠ v0 → secondSmallestDegree G ≤ G.degree v := by
  classical
  have hcount : (univ.filter (fun v => G.degree v < secondSmallestDegree G)).card ≤ 1 := by
    have hlen : 2 ≤ (degreeSequence G).length := by
      simpa [degreeSequence] using Nat.succ_le_of_lt (Fintype.one_lt_card (α := α))
    have hsorted : (degreeSequence G).Pairwise (· ≤ ·) := by
      unfold degreeSequence
      exact Multiset.pairwise_sort _ _
    have hcoe : (↑(degreeSequence G) : Multiset ℕ) = univ.val.map fun v : α => G.degree v := by
      unfold degreeSequence
      exact Multiset.sort_eq _ _
    have e : (univ.filter (fun v => G.degree v < secondSmallestDegree G)).card
        = (degreeSequence G).countP (fun d => d < secondSmallestDegree G) := by
      rw [← Multiset.coe_countP, hcoe, Multiset.countP_map]
      rfl
    rw [e]
    unfold secondSmallestDegree
    match h : degreeSequence G with
    | [] => simp [h] at hlen
    | [x] => simp [h] at hlen
    | x :: y :: t =>
      rw [h] at hsorted
      have hy := (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1
      have h0 : (y :: t).countP (fun d => decide (d < y)) = 0 := by
        rw [List.countP_eq_zero]
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · simp
        · simpa using hy d hd
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [List.countP_cons, h0]
      split_ifs <;> omega
  rcases Finset.eq_empty_or_nonempty (univ.filter (fun v => G.degree v < secondSmallestDegree G))
    with h | ⟨v0, hv0⟩
  · obtain ⟨v0⟩ : Nonempty α := inferInstance
    refine ⟨v0, fun v _ => ?_⟩
    by_contra hc
    have : v ∈ univ.filter (fun v => G.degree v < secondSmallestDegree G) := by simpa using hc
    rw [h] at this
    simp at this
  · refine ⟨v0, fun v hv => ?_⟩
    by_contra hc
    have : v ∈ univ.filter (fun v => G.degree v < secondSmallestDegree G) := by simpa using hc
    exact hv (card_le_one.mp hcount v this v0 hv0)

theorem solution : type_of% @WrittenOnTheWallII.GraphConjecture177.conjecture177 := by
  intro α _ _ _ G _ h
  classical
  have hconn : Cn G univ := by
    intro f hf x _ y _
    obtain ⟨w⟩ := h.preconnected x y
    induction w with
    | nil => rfl
    | cons ha _ ih => exact (hf _ (mem_univ _) _ (mem_univ _) ha).trans (ih (mem_univ _) (mem_univ _))
  obtain ⟨A, hAi⟩ := G.exists_isNIndepSet_indepNum
  have hAc : A.card = G.indepNum := hAi.card_eq
  have hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := by
    intro x hx y hy ha
    exact hAi.isIndepSet hx hy ha.ne ha
  have hbig : ∀ B : Finset α, (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) → B.card ≤ G.indepNum := by
    intro B hB
    exact IsIndepSet.card_le_indepNum (fun x hx y hy _ => hB x hx y hy)
  have hmax : ∀ x, x ∉ A → ∃ a ∈ A, G.Adj x a := by
    intro x hx
    by_contra hno
    push Not at hno
    have := hbig (insert x A) (by
      intro u hu v hv huv
      rcases mem_insert.mp hu with hu' | hu' <;> rcases mem_insert.mp hv with hv' | hv'
      · exact huv.ne (hu'.trans hv'.symm)
      · exact hno v hv' (hu' ▸ huv)
      · exact hno u hu' (hv' ▸ huv.symm)
      · exact hA u hu' v hv' huv)
    rw [card_insert_of_notMem hx] at this
    omega
  obtain ⟨v0, hv0⟩ := sigma_spec G
  by_cases h2 : 2 ≤ G.indepNum
  · obtain ⟨a1, ha1, ha1'⟩ := exists_mem_ne (by omega : 1 < A.card) v0
    obtain ⟨s, hs⟩ : ∃ s, s + 1 = max 1 (secondSmallestDegree G) :=
      ⟨max 1 (secondSmallestDegree G) - 1, by omega⟩
    have hdeg : ∀ v, v ≠ v0 → s + 1 ≤ G.degree v := by
      intro v hv
      rw [hs]
      exact max_le (h.preconnected.degree_pos_of_nontrivial v) (hv0 v hv)
    obtain ⟨D, T, d1, d2, d3, d4, d5, d6⟩ := core hA hmax hdeg hconn ha1 ha1'
    have l1 := Ls_ge G d1 d2 d3
    have l2 := b_ge G hA d5 d4
    have l3 : D.card + G.indepNum + secondSmallestDegree G ≤ Fintype.card α + T.card := by omega
    have l4 : (D.card : ℝ) + G.indepNum + secondSmallestDegree G ≤ Fintype.card α + T.card := by
      exact_mod_cast l3
    rw [hAc] at l2
    linarith
  · have hall : ∀ x y : α, x ≠ y → G.Adj x y := by
      intro x y hxy
      by_contra hn
      have := hbig {x, y} (by
        intro u hu v hv huv
        simp only [mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact huv.ne rfl
        · exact hn huv
        · exact hn huv.symm
        · exact huv.ne rfl)
      rw [card_pair hxy] at this
      omega
    obtain ⟨v1, hv1⟩ := exists_ne v0
    have hone : ∀ v : α, ∀ x ∈ ({v} : Finset α), ∀ y ∈ ({v} : Finset α), ¬ G.Adj x y := by
      intro v x hx y hy hxy
      rw [mem_singleton] at hx hy
      exact hxy.ne (hx.trans hy.symm)
    have l1 := Ls_ge G (D := {v0}) (singleton_nonempty _)
      (by
        intro f _ x hx y hy
        rw [mem_singleton] at hx hy
        rw [hx, hy])
      (fun x hx => ⟨v0, mem_singleton_self _, hall x v0 (by simpa using hx)⟩)
    have l2 := b_ge G (hone v0) (hone v1) (by simpa using hv1)
    have l3 : secondSmallestDegree G + 1 ≤ Fintype.card α :=
      (Nat.succ_le_of_lt (lt_of_le_of_lt (hv0 v1 hv1) (G.degree_lt_card_verts v1)))
    have l4 : (secondSmallestDegree G : ℝ) + 1 ≤ Fintype.card α := by exact_mod_cast l3
    have l5 : (G.indepNum : ℝ) ≤ 1 := by exact_mod_cast (by omega : G.indepNum ≤ 1)
    simp only [card_singleton, Nat.cast_one] at l1 l2
    linarith

end Swarm
