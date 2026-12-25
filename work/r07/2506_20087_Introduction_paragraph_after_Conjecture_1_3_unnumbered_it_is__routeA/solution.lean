import Mathlib

namespace Swarm

open SimpleGraph

/-- `G` is `k`-connected: it has more than `k` vertices, and deleting any set of fewer than `k`
vertices leaves a connected graph. -/
def IsKConnected {V : Type} [Fintype V] (k : ℕ) (G : SimpleGraph V) : Prop :=
  k < Fintype.card V ∧
    ∀ X : Finset V, X.card < k → (G.induce ((X : Set V)ᶜ)).Connected

/-- `H` is a minor of `G`: there are pairwise disjoint nonempty connected vertex sets (branch sets)
`B a` of `G`, one for each vertex `a` of `H`, such that for every edge `ab` of `H` there is an edge
of `G` between `B a` and `B b`. (`Connected` includes nonemptiness.) -/
def IsMinor {W V : Type} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : W → Set V, (∀ a, (G.induce (B a)).Connected) ∧
    (∀ a b, a ≠ b → Disjoint (B a) (B b)) ∧
    ∀ a b, H.Adj a b → ∃ u ∈ B a, ∃ v ∈ B b, G.Adj u v

open Classical in
/-- The class of 4-connected non-hamiltonian (finite, simple) graphs. -/
def FourConnNonHam {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  IsKConnected 4 G ∧ ¬ G.IsHamiltonian

/-- `G` is a minor-minimal 4-connected non-hamiltonian graph: it is 4-connected and
non-hamiltonian, and contains no other (that is, non-isomorphic) 4-connected non-hamiltonian graph
as a minor. -/
def IsMinorMinimal {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  FourConnNonHam G ∧
    ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
      FourConnNonHam H → IsMinor H G → Nonempty (H ≃g G)

/-- The conjecture of arXiv:2506.20087 (Introduction, paragraph after Conjecture 1.3): every
minor-minimal 4-connected non-hamiltonian graph `G` has an odd number of vertices and is bipartite,
with one part consisting of `(|V(G)| + 1) / 2` vertices of degree 4. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsMinorMinimal G →
    Odd (Fintype.card V) ∧
      ∃ S : Finset V, G.IsBipartiteWith (S : Set V) ((S : Set V)ᶜ) ∧
        2 * S.card = Fintype.card V + 1 ∧ ∀ v ∈ S, (G.neighborSet v).ncard = 4

/-! ### General facts on minors -/

lemma pigeon {W V : Type} {B : W → Set V}
    (hd : ∀ a b, a ≠ b → Disjoint (B a) (B b)) (I : Finset W) (Q : Finset V)
    (h : ∀ i ∈ I, ∃ q ∈ Q, q ∈ B i) : I.card ≤ Q.card := by
  classical
  rcases I.eq_empty_or_nonempty with rfl | ⟨i0, hi0⟩
  · simp
  have : Nonempty V := ⟨(h i0 hi0).choose⟩
  choose! f hf using h
  refine Finset.card_le_card_of_injOn f (fun i hi => (hf i hi).1) ?_
  intro i hi j hj hij
  by_contra hne
  exact Set.disjoint_left.1 (hd i j hne) (hf i hi).2 (hij ▸ (hf j hj).2)

lemma isMinor_trans {U W V : Type} {K : SimpleGraph U} {H : SimpleGraph W} {G : SimpleGraph V}
    (h1 : IsMinor K H) (h2 : IsMinor H G) : IsMinor K G := by
  obtain ⟨A, hA, hAd, hAe⟩ := h1
  obtain ⟨B, hB, hBd, hBe⟩ := h2
  refine ⟨fun k => {v | ∃ w ∈ A k, v ∈ B w}, ?_, ?_, ?_⟩
  · intro k
    have hsub : ∀ w ∈ A k, B w ⊆ {v | ∃ w ∈ A k, v ∈ B w} := fun w hw v hv => ⟨w, hw, hv⟩
    have key : ∀ w (hw : w ∈ A k) u (hu : u ∈ B w) v (hv : v ∈ B w),
        (G.induce {v | ∃ w ∈ A k, v ∈ B w}).Reachable ⟨u, w, hw, hu⟩ ⟨v, w, hw, hv⟩ := by
      intro w hw u hu v hv
      exact ((hB w).preconnected ⟨u, hu⟩ ⟨v, hv⟩).map (induceHomOfLE G (hsub w hw)).toHom
    have key2 : ∀ x y : A k, (H.induce (A k)).Reachable x y →
        ∀ u (hu : u ∈ B x) v (hv : v ∈ B y),
        (G.induce {v | ∃ w ∈ A k, v ∈ B w}).Reachable ⟨u, x, x.2, hu⟩ ⟨v, y, y.2, hv⟩ := by
      intro x y ⟨p⟩
      induction p with
      | @nil a => intro u hu v hv; exact key a a.2 _ hu _ hv
      | @cons a b c hab p ih =>
        intro u hu v hv
        obtain ⟨r, hr, s, hs, hrs⟩ := hBe a b hab
        have e1 := key a a.2 u hu r hr
        have e2 : (G.induce {v | ∃ w ∈ A k, v ∈ B w}).Adj ⟨r, a, a.2, hr⟩ ⟨s, b, b.2, hs⟩ := hrs
        exact (e1.trans e2.reachable).trans (ih s hs v hv)
    obtain ⟨w⟩ := (hA k).nonempty
    obtain ⟨v⟩ := (hB w).nonempty
    have : Nonempty {v | ∃ w ∈ A k, v ∈ B w} := ⟨⟨v, w, w.2, v.2⟩⟩
    refine Connected.mk ?_
    rintro ⟨u, x, hx, hu⟩ ⟨v, y, hy, hv⟩
    exact key2 ⟨x, hx⟩ ⟨y, hy⟩ ((hA k).preconnected _ _) u hu v hv
  · intro a b hab
    rw [Set.disjoint_left]
    rintro v ⟨w, hw, hv⟩ ⟨w', hw', hv'⟩
    by_cases h : w = w'
    · subst h; exact Set.disjoint_left.1 (hAd a b hab) hw hw'
    · exact Set.disjoint_left.1 (hBd w w' h) hv hv'
  · intro a b hab
    obtain ⟨x, hx, y, hy, hxy⟩ := hAe a b hab
    obtain ⟨u, hu, v, hv, huv⟩ := hBe x y hxy
    exact ⟨u, ⟨x, hx, hu⟩, v, ⟨y, hy, hv⟩, huv⟩

lemma isMinor_of_hom {W V : Type} {H : SimpleGraph W} {G : SimpleGraph V} (f : W → V)
    (hf : Function.Injective f) (h : ∀ a b, H.Adj a b → G.Adj (f a) (f b)) : IsMinor H G := by
  refine ⟨fun a => {f a}, ?_, ?_, ?_⟩
  · intro a
    have : Nonempty ({f a} : Set V) := ⟨⟨f a, rfl⟩⟩
    refine Connected.mk ?_
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    have : (⟨u, hu⟩ : ({f a} : Set V)) = ⟨v, hv⟩ := Subtype.ext (hu.trans hv.symm)
    rw [this]
  · intro a b hab
    simpa using fun h => hab (hf h)
  · intro a b hab
    exact ⟨f a, rfl, f b, rfl, h a b hab⟩

lemma fourConnNonHam_iso {W V : Type} [Fintype W] [Fintype V] {H : SimpleGraph W}
    {G : SimpleGraph V} (e : H ≃g G) (h : FourConnNonHam H) : FourConnNonHam G := by
  classical
  have hcard : Fintype.card W = Fintype.card V := Fintype.card_congr e.toEquiv
  refine ⟨⟨hcard ▸ h.1.1, ?_⟩, ?_⟩
  · intro X hX
    have h1 := h.1.2 (X.map e.symm.toEquiv.toEmbedding) (by simpa using hX)
    let ψ : (((X.map e.symm.toEquiv.toEmbedding : Finset W) : Set W)ᶜ : Set W) ≃
        ((X : Set V)ᶜ : Set V) := e.toEquiv.subtypeEquiv (by
          intro a
          simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_map_equiv]
          exact Iff.rfl)
    let ι : (H.induce (((X.map e.symm.toEquiv.toEmbedding : Finset W) : Set W)ᶜ)) ≃g
        (G.induce ((X : Set V)ᶜ)) :=
      { toEquiv := ψ
        map_rel_iff' := by
          intro a b
          exact e.map_rel_iff' }
    exact ι.connected_iff.1 h1
  · intro hG
    apply h.2
    intro hne
    obtain ⟨a, p, hp⟩ := hG (hcard ▸ hne)
    exact ⟨_, p.map e.symm.toHom, hp.map e.symm.bijective⟩

/-- Every 4-connected non-hamiltonian graph has a minor-minimal one as a minor. -/
lemma exists_minimal {V : Type} [Fintype V] (G : SimpleGraph V) (hG : FourConnNonHam G) :
    ∃ (n : ℕ) (M : SimpleGraph (Fin n)), IsMinorMinimal M ∧ IsMinor M G := by
  classical
  have trans_fin : ∀ (W : Type) [Fintype W] (K : SimpleGraph W) (n : ℕ) (φ : W ≃ Fin n),
      FourConnNonHam K → IsMinor K G →
        FourConnNonHam (K.map φ.toEmbedding) ∧ IsMinor (K.map φ.toEmbedding) G := by
    intro W _ K n φ hK hm
    have e : K ≃g K.map φ.toEmbedding := SimpleGraph.Iso.map φ K
    exact ⟨fourConnNonHam_iso e hK,
      isMinor_trans (isMinor_of_hom e.symm e.symm.injective
        (fun a b hab => e.symm.map_rel_iff'.2 hab)) hm⟩
  have hex : ∃ n, ∃ M : SimpleGraph (Fin n), FourConnNonHam M ∧ IsMinor M G :=
    ⟨_, _, trans_fin V G _ (Fintype.equivFin V) hG
      (isMinor_of_hom id Function.injective_id (fun _ _ h => h))⟩
  have hn := Nat.find_spec hex
  have hmin : ∀ m, (∃ M : SimpleGraph (Fin m), FourConnNonHam M ∧ IsMinor M G) →
      Nat.find hex ≤ m := fun m hm => Nat.find_min' hex hm
  generalize Nat.find hex = n at hn hmin
  obtain ⟨M, hM⟩ := (Set.toFinite {M : SimpleGraph (Fin n) |
    FourConnNonHam M ∧ IsMinor M G}).exists_minimal hn
  refine ⟨n, M, ⟨hM.prop.1, ?_⟩, hM.prop.2⟩
  intro W _ K hK hKM
  have hKG := isMinor_trans hKM hM.prop.2
  have h1 : n ≤ Fintype.card W :=
    hmin _ ⟨_, trans_fin W K _ (Fintype.equivFin W) hK hKG⟩
  obtain ⟨B, hB, hBd, hBe⟩ := hKM
  have hne : ∀ w, ∃ x, x ∈ B w := fun w => by
    obtain ⟨x⟩ := (hB w).nonempty
    exact ⟨x, x.2⟩
  choose f hf using hne
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hc
    exact Set.disjoint_left.1 (hBd a b hc) (hf a) (hab ▸ hf b)
  have h2 : Fintype.card W ≤ n := by simpa using Fintype.card_le_of_injective f hinj
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by simp; omega⟩
  have huniq : ∀ w x, x ∈ B w → x = f w := by
    intro w x hx
    obtain ⟨w', rfl⟩ := hbij.2 x
    by_contra hc
    have : w ≠ w' := fun h => hc (h ▸ rfl)
    exact Set.disjoint_left.1 (hBd w w' this) hx (hf w')
  let φ : W ≃ Fin n := Equiv.ofBijective f hbij
  have hle : K.map φ.toEmbedding ≤ M := by
    intro u v huv
    rw [SimpleGraph.map_adj] at huv
    obtain ⟨a, b, hab, rfl, rfl⟩ := huv
    obtain ⟨u, hu, v, hv, h⟩ := hBe a b hab
    rw [huniq a u hu, huniq b v hv] at h
    exact h
  have heq : K.map φ.toEmbedding = M :=
    le_antisymm hle (hM.le_of_le (trans_fin W K n φ hK hKG) hle)
  exact ⟨heq ▸ SimpleGraph.Iso.map φ K⟩

/-- Every vertex of a 4-connected graph has at least four neighbours. -/
lemma four_le_degree {V : Type} [Fintype V] {G : SimpleGraph V} (h : IsKConnected 4 G) (v : V) :
    4 ≤ (G.neighborSet v).ncard := by
  classical
  by_contra hlt
  push Not at hlt
  have hfin := Set.toFinite (G.neighborSet v)
  set N := hfin.toFinset with hN
  have hNc : N.card < 4 := by rwa [Set.ncard_eq_toFinset_card _ hfin] at hlt
  have hmem : ∀ x, x ∈ N ↔ G.Adj v x := by intro x; simp [hN]
  have hcon := h.2 N hNc
  have hex : ∃ w, w ∉ insert v N := by
    by_contra hc
    push Not at hc
    have : Fintype.card V ≤ (insert v N).card := by
      rw [← Finset.card_univ]; exact Finset.card_le_card (fun x _ => hc x)
    have := Finset.card_insert_le v N
    have := h.1
    omega
  obtain ⟨w, hw⟩ := hex
  rw [Finset.mem_insert, not_or] at hw
  have hv : v ∉ N := by rw [hmem]; exact G.loopless.irrefl v
  have : Nontrivial ((N : Set V)ᶜ : Set V) :=
    ⟨⟨v, by simpa using hv⟩, ⟨w, by simpa using hw.2⟩, fun h => hw.1 (congrArg Subtype.val h).symm⟩
  obtain ⟨⟨u, hu⟩, hvu⟩ := hcon.preconnected.exists_adj_of_nontrivial ⟨v, by simpa using hv⟩
  exact hu ((hmem u).2 hvu)

/-! ### The counterexample -/

/-- Neighbourhoods in the counterexample, as bit masks. -/
def nbr : Fin 11 → ℕ
  | 0 => 2016 - 32
  | 1 => 2016 - 64
  | 2 => 2016 - 128
  | 3 => 2016 + 16
  | 4 => 8 + 32 + 64 + 128
  | 5 => 2 + 4 + 8 + 16
  | 6 => 1 + 4 + 8 + 16
  | 7 => 1 + 2 + 8 + 16
  | 8 => 15
  | 9 => 15
  | 10 => 15

/-- The counterexample, a graph with 11 vertices and 25 edges. Take `K_{4,6}` with parts
`{0,1,2,3}` and `{5,...,10}`, delete the edges `0-5`, `1-6`, `2-7`, and add the vertex `4`
joined to `5`, `6`, `7` and `3`. -/
def X11 : SimpleGraph (Fin 11) where
  Adj u v := (nbr u).testBit v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel X11.Adj := fun u v => inferInstanceAs (Decidable (_ = true))

/-- The list of edges in readable form. -/
lemma X11_edges : ∀ u v : Fin 11, u < v → (X11.Adj u v ↔
    ((u < 4 ∧ 5 ≤ v ∧ (u = 3 ∨ v.val ≠ u.val + 5)) ∨ (u = 3 ∧ v = 4) ∨
      (u = 4 ∧ (v = 5 ∨ v = 6 ∨ v = 7)))) := by decide

lemma X11_hub : ∀ a b c : Fin 12, ∃ h : Fin 11,
    (h.castSucc ≠ a ∧ h.castSucc ≠ b ∧ h.castSucc ≠ c) ∧
    ∀ v : Fin 11, (v.castSucc ≠ a ∧ v.castSucc ≠ b ∧ v.castSucc ≠ c) →
      v = h ∨ X11.Adj v h ∨ ∃ w : Fin 11, (w.castSucc ≠ a ∧ w.castSucc ≠ b ∧ w.castSucc ≠ c) ∧
        X11.Adj v w ∧ (X11.Adj w h ∨ ∃ x : Fin 11,
          (x.castSucc ≠ a ∧ x.castSucc ≠ b ∧ x.castSucc ≠ c) ∧ X11.Adj w x ∧ X11.Adj x h) := by
  decide +kernel

lemma X11_conn : IsKConnected 4 X11 := by
  refine ⟨by simp, ?_⟩
  intro X hX
  have habc : ∃ a b c : Fin 12, ∀ v : Fin 11,
      v ∉ X ↔ (v.castSucc ≠ a ∧ v.castSucc ≠ b ∧ v.castSucc ≠ c) := by
    have hl : ∀ v : Fin 11, v.castSucc ≠ (11 : Fin 12) := by decide
    have : X.card = 0 ∨ X.card = 1 ∨ X.card = 2 ∨ X.card = 3 := by omega
    rcases this with h | h | h | h
    · rw [Finset.card_eq_zero] at h
      exact ⟨11, 11, 11, fun v => by simp [h, hl]⟩
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
      exact ⟨a.castSucc, 11, 11, fun v => by simp [hl]⟩
    · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 h
      exact ⟨a.castSucc, b.castSucc, 11, fun v => by simp [hl]⟩
    · obtain ⟨a, b, c, -, -, -, rfl⟩ := Finset.card_eq_three.1 h
      exact ⟨a.castSucc, b.castSucc, c.castSucc, fun v => by simp⟩
  obtain ⟨a, b, c, habc⟩ := habc
  obtain ⟨h, hh, H⟩ := X11_hub a b c
  simp only [← habc] at hh H
  have hadj : ∀ u v (hu : u ∉ X) (hv : v ∉ X), X11.Adj u v →
      (X11.induce ((X : Set (Fin 11))ᶜ)).Reachable ⟨u, by simpa using hu⟩ ⟨v, by simpa using hv⟩ :=
    fun u v hu hv huv => Adj.reachable (show (X11.induce _).Adj _ _ from huv)
  have hr : ∀ v (hv : v ∉ X), (X11.induce ((X : Set (Fin 11))ᶜ)).Reachable
      ⟨v, by simpa using hv⟩ ⟨h, by simpa using hh⟩ := by
    intro v hv
    rcases H v hv with rfl | h1 | ⟨w, hw, h1, h2 | ⟨x, hx, h2, h3⟩⟩
    · exact Reachable.refl _
    · exact hadj _ _ hv hh h1
    · exact (hadj _ _ hv hw h1).trans (hadj _ _ hw hh h2)
    · exact ((hadj _ _ hv hw h1).trans (hadj _ _ hw hx h2)).trans (hadj _ _ hx hh h3)
  have : Nonempty ((X : Set (Fin 11))ᶜ : Set (Fin 11)) := ⟨⟨h, by simpa using hh⟩⟩
  refine Connected.mk ?_
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  exact (hr u (by simpa using hu)).trans (hr v (by simpa using hv)).symm

lemma X11_indep : ∀ u v : Fin 11, X11.Adj u v → u < 5 ∨ v < 5 := by decide

lemma X11_nonham : ¬ X11.IsHamiltonian := by
  intro h
  obtain ⟨a, p, hp⟩ := h (by simp)
  have hlen : p.darts.length = 11 := by rw [Walk.length_darts, hp.length_eq]; simp
  have hcount : ∀ l : List (Fin 11), l.Nodup → l.countP (fun x => decide (x < 5)) ≤ 5 := by
    intro l hl
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hl.filter _)]
    calc _ ≤ (Finset.univ.filter (fun x : Fin 11 => x < 5)).card :=
          Finset.card_le_card (fun x hx => by simpa using (List.mem_filter.1
            (List.mem_toFinset.1 hx)).2)
      _ = 5 := by decide
  have h1 := hcount (p.darts.map (·.fst)) (by
    rw [Walk.map_fst_darts]; exact hp.isCycle.nodup_dropLast_support)
  have h2 := hcount (p.darts.map (·.snd)) (by
    rw [Walk.map_snd_darts]; exact hp.isCycle.support_nodup)
  have h3 : ∀ l : List X11.Dart, l.length ≤
      (l.map (·.fst)).countP (fun x => decide (x < 5)) +
      (l.map (·.snd)).countP (fun x => decide (x < 5)) := by
    intro l
    induction l with
    | nil => simp
    | cons d l ih =>
      have := X11_indep _ _ d.adj
      simp only [List.map_cons, List.countP_cons, List.length_cons, decide_eq_true_eq]
      rcases this with h | h <;> simp only [h, ite_true] <;> omega
  have := h3 p.darts
  omega

lemma X11_mem : FourConnNonHam X11 := ⟨X11_conn, by convert X11_nonham⟩

/-- The neighbourhood as a finset. -/
def nb (x : Fin 11) : Finset (Fin 11) := Finset.univ.filter (fun y => X11.Adj x y)

lemma mem_nb {x y : Fin 11} : y ∈ nb x ↔ X11.Adj x y := by simp [nb]

/-- `K_{4,5}` is not a minor of the counterexample. -/
lemma no_K45 {W : Type} [DecidableEq W] (B : W → Set (Fin 11))
    (hB : ∀ a, (X11.induce (B a)).Connected)
    (hd : ∀ a b, a ≠ b → Disjoint (B a) (B b)) (S T : Finset W) (hST : Disjoint S T)
    (hS : S.card = 5) (hT : T.card = 4)
    (hadj : ∀ s ∈ S, ∀ a ∈ T, ∃ u ∈ B s, ∃ v ∈ B a, X11.Adj u v) : False := by
  have huniq : ∀ {a b : W} {x : Fin 11}, x ∈ B a → x ∈ B b → a = b := by
    intro a b x ha hb
    by_contra h
    exact Set.disjoint_left.1 (hd a b h) ha hb
  -- a branch set avoiding 0,...,4 is a single vertex
  have hsing : ∀ w, (∀ x ∈ B w, 5 ≤ x) → ∃ x, 5 ≤ x ∧ x ∈ B w ∧ ∀ y ∈ B w, y = x := by
    intro w hw
    obtain ⟨x, hx⟩ := (hB w).nonempty
    refine ⟨x, hw x hx, hx, ?_⟩
    intro y hy
    by_contra hne
    have : Nontrivial (B w) := ⟨⟨x, hx⟩, ⟨y, hy⟩, fun h => hne (congrArg Subtype.val h).symm⟩
    obtain ⟨⟨z, hz⟩, hxz⟩ := (hB w).preconnected.exists_adj_of_nontrivial ⟨x, hx⟩
    have h1 := X11_indep x z hxz
    have h2 := hw x hx
    have h3 := hw z hz
    omega
  have hnb : ∀ x : Fin 11, 5 ≤ x → (nb x).card = 4 := by decide
  have hmeet : ∀ s ∈ S, ∀ a ∈ T, ∀ x, (∀ y ∈ B s, y = x) → ∃ q ∈ nb x, q ∈ B a := by
    intro s hs a ha x hx
    obtain ⟨u, hu, v, hv, huv⟩ := hadj s hs a ha
    exact ⟨v, mem_nb.2 (hx u hu ▸ huv), hv⟩
  have hmeet' : ∀ s ∈ S, ∀ a ∈ T, ∀ x, (∀ y ∈ B a, y = x) → ∃ q ∈ nb x, q ∈ B s := by
    intro s hs a ha x hx
    obtain ⟨u, hu, v, hv, huv⟩ := hadj s hs a ha
    exact ⟨u, mem_nb.2 (hx v hv ▸ huv.symm), hu⟩
  -- a branch set on the T side avoiding 0,...,3 contains 4
  have hT4 : ∀ a ∈ T, (∀ x ∈ B a, 4 ≤ x) → (4 : Fin 11) ∈ B a := by
    intro a ha h
    by_contra h4
    obtain ⟨x, hx5, hx, hxu⟩ := hsing a (fun x hx => by
      have := h x hx
      have : x ≠ 4 := fun h => h4 (h ▸ hx)
      omega)
    have := pigeon hd S (nb x) (fun s hs => hmeet' s hs a ha x hxu)
    rw [hnb x hx5] at this
    omega
  by_cases hI : ∃ a ∈ T, ∀ x ∈ B a, 4 ≤ x
  · obtain ⟨a, ha, haP⟩ := hI
    have ha4 := hT4 a ha haP
    have := pigeon hd ((S ∪ T).erase a) {0, 1, 2, 3, 5, 6, 7} (by
      intro w hw
      rw [Finset.mem_erase, Finset.mem_union] at hw
      obtain ⟨hwa, hw⟩ := hw
      have hw4 : (4 : Fin 11) ∉ B w := fun h => hwa (huniq h ha4)
      by_cases hP : ∃ x ∈ B w, x < 4
      · obtain ⟨x, hx, hx4⟩ := hP
        refine ⟨x, ?_, hx⟩
        revert hx4; clear * -; revert x; decide
      · push Not at hP
        rcases hw with hw | hw
        · obtain ⟨u, hu, v, hv, huv⟩ := hadj w hw a ha
          refine ⟨u, ?_, hu⟩
          have h1 := hP u hu
          have h2 := haP v hv
          have h3 : u ≠ 4 := fun h => hw4 (h ▸ hu)
          clear * - h1 h2 h3 huv
          revert u v; decide
        · exact absurd (hT4 w hw hP) hw4)
    rw [Finset.card_erase_of_mem (Finset.mem_union_right _ ha),
      Finset.card_union_of_disjoint hST, hS, hT] at this
    revert this; decide
  · push Not at hI
    -- S-side branch sets avoid 0,...,3
    have hSP : ∀ s ∈ S, ∀ x ∈ B s, 4 ≤ x := by
      intro s hs x hx
      by_contra hx4
      have hsT : s ∉ T := Finset.disjoint_left.1 hST hs
      have := pigeon hd (insert s T) {0, 1, 2, 3} (by
        intro w hw
        have : ∃ y ∈ B w, y < 4 := by
          rcases Finset.mem_insert.1 hw with rfl | hw
          · exact ⟨x, hx, by omega⟩
          · exact hI w hw
        obtain ⟨y, hy, hy4⟩ := this
        refine ⟨y, ?_, hy⟩
        clear * - hy4; revert y; decide)
      rw [Finset.card_insert_of_notMem hsT, hT] at this
      revert this; decide
    -- consequence of an S-side branch set {5}, {6} or {7}
    have hkey : ∀ s ∈ S, ∀ x : Fin 11, 5 ≤ x → x ≤ 7 → (∀ y ∈ B s, y = x) →
        ∃ a ∈ T, 4 ∈ B a ∧ ∀ q ∈ B a, q < 4 → q.val + 5 = x.val := by
      intro s hs x hx5 hx7 hxu
      by_contra hc
      push Not at hc
      have := pigeon hd T ((nb x).erase 4) (by
        intro a ha
        by_cases h4 : (4 : Fin 11) ∈ B a
        · obtain ⟨q, hq, hq4, hqx⟩ := hc a ha h4
          refine ⟨q, ?_, hq⟩
          rw [Finset.mem_erase, mem_nb]
          clear * - hq4 hqx hx5 hx7
          revert q x; decide
        · obtain ⟨q, hq, hqa⟩ := hmeet s hs a ha x hxu
          exact ⟨q, Finset.mem_erase.2 ⟨fun h => h4 (h ▸ hqa), hq⟩, hqa⟩)
      have hc : ((nb x).erase 4).card = 3 := by
        clear * - hx5 hx7
        revert x; decide
      omega
    have hsel : ∀ Q : Finset (Fin 11), Q.card < 5 → ∃ s ∈ S, ∀ q ∈ Q, q ∉ B s := by
      intro Q hQ
      by_contra hc
      push Not at hc
      have := pigeon hd S Q hc
      omega
    obtain ⟨s1, hs1, h1⟩ := hsel {4, 8, 9, 10} (by decide)
    have hfin : ∀ s ∈ S, (∀ q ∈ ({4, 8, 9, 10} : Finset (Fin 11)), q ∉ B s) →
        ∃ x : Fin 11, 5 ≤ x ∧ x ≤ 7 ∧ x ∈ B s ∧ ∀ y ∈ B s, y = x := by
      intro s hs h
      obtain ⟨x, hx5, hx, hxu⟩ := hsing s (fun x hx => by
        have h2 := hSP s hs x hx
        have : x ≠ 4 := fun e => h 4 (by decide) (e ▸ hx)
        omega)
      refine ⟨x, hx5, ?_, hx, hxu⟩
      have h3 : x ∉ ({4, 8, 9, 10} : Finset (Fin 11)) := fun hq => h x hq hx
      clear * - h3 hx5
      revert x; decide
    obtain ⟨x1, hx15, hx17, hx1, hx1u⟩ := hfin s1 hs1 h1
    obtain ⟨a, ha, ha4, haq⟩ := hkey s1 hs1 x1 hx15 hx17 hx1u
    have hS4 : ∀ s ∈ S, (4 : Fin 11) ∉ B s := fun s hs h =>
      Finset.disjoint_left.1 hST hs (huniq h ha4 ▸ ha)
    obtain ⟨s2, hs2, h2⟩ := hsel {x1, 8, 9, 10}
      (lt_of_le_of_lt Finset.card_le_four (by norm_num))
    obtain ⟨x2, hx25, hx27, hx2, hx2u⟩ := hfin s2 hs2 (by
      intro q hq
      by_cases h : q = 4
      · exact h ▸ hS4 s2 hs2
      · exact h2 q (by simp at hq ⊢; tauto))
    obtain ⟨a', ha', ha4', haq'⟩ := hkey s2 hs2 x2 hx25 hx27 hx2u
    have : a' = a := huniq ha4' ha4
    subst this
    obtain ⟨q, hq, hq4⟩ := hI a' ha
    have e1 := haq q hq hq4
    have e2 := haq' q hq hq4
    have : x2 = x1 := by omega
    exact h2 x1 (by simp) (this ▸ hx2)

theorem solution : ¬ Statement := by
  classical
  intro hSt
  obtain ⟨n, M, hM, hMX⟩ := exists_minimal X11 X11_mem
  obtain ⟨-, S, hbip, hcard, hdeg⟩ := hSt (Fin n) M hM
  rw [Fintype.card_fin] at hcard
  have hc : S.card + Sᶜ.card = n := by simpa using S.card_add_card_compl
  obtain ⟨B, hB, hBd, hBe⟩ := hMX
  have hnS : ∀ s ∈ S, M.neighborSet s ⊆ ((Sᶜ : Finset (Fin n)) : Set (Fin n)) := by
    intro s hs x hx
    have := hbip.mem_of_mem_adj (Finset.mem_coe.2 hs) hx
    simpa using this
  have hSne : S.Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨s0, hs0⟩ := hSne
  have h4 : 4 ≤ Sᶜ.card := by
    rw [← hdeg s0 hs0, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (hnS s0 hs0) (Set.toFinite _)
  have hn11 : n ≤ 11 := by
    have := pigeon hBd Finset.univ Finset.univ (fun i _ => by
      obtain ⟨x⟩ := (hB i).nonempty
      exact ⟨x.1, Finset.mem_univ _, x.2⟩)
    simpa using this
  have hcases : (S.card = 5 ∧ Sᶜ.card = 4) ∨ n = 11 := by omega
  rcases hcases with ⟨h5, h4'⟩ | rfl
  · refine no_K45 B hB hBd S Sᶜ disjoint_compl_right h5 h4' ?_
    intro s hs a ha
    have : M.neighborSet s = ((Sᶜ : Finset (Fin n)) : Set (Fin n)) :=
      Set.eq_of_subset_of_ncard_le (hnS s hs)
        (by rw [hdeg s hs, Set.ncard_coe_finset, h4']) (Set.toFinite _)
    have hadj : a ∈ M.neighborSet s := by rw [this]; exact_mod_cast ha
    exact hBe s a hadj
  · -- all branch sets are single vertices
    have hne : ∀ w, ∃ x, x ∈ B w := fun w => by
      obtain ⟨x⟩ := (hB w).nonempty
      exact ⟨x, x.2⟩
    choose f hf using hne
    have hinj : Function.Injective f := by
      intro a b hab
      by_contra hc
      exact Set.disjoint_left.1 (hBd a b hc) (hf a) (hab ▸ hf b)
    have hsurj : Function.Surjective f := Finite.surjective_of_injective hinj
    have huniq : ∀ w x, x ∈ B w → x = f w := by
      intro w x hx
      obtain ⟨w', rfl⟩ := hsurj x
      by_contra hc
      have : w ≠ w' := fun h => hc (h ▸ rfl)
      exact Set.disjoint_left.1 (hBd w w' this) hx (hf w')
    have hhom : ∀ a b, M.Adj a b → X11.Adj (f a) (f b) := by
      intro a b hab
      obtain ⟨u, hu, v, hv, h⟩ := hBe a b hab
      rwa [huniq a u hu, huniq b v hv] at h
    -- edges at a vertex of degree 4 of the counterexample are kept
    have hkeep : ∀ a b, (nb (f a)).card = 4 → X11.Adj (f a) (f b) → M.Adj a b := by
      intro a b h4 hab
      have hsub : f '' (M.neighborSet a) ⊆ (nb (f a) : Set (Fin 11)) := by
        rintro _ ⟨x, hx, rfl⟩
        exact Finset.mem_coe.2 (mem_nb.2 (hhom a x hx))
      have heq := Set.eq_of_subset_of_ncard_le hsub (by
        rw [Set.ncard_coe_finset, h4, Set.ncard_image_of_injective _ hinj]
        exact four_le_degree hM.1.1 a) (Set.toFinite _)
      have : f b ∈ f '' (M.neighborSet a) := by
        rw [heq]; exact Finset.mem_coe.2 (mem_nb.2 hab)
      obtain ⟨x, hx, hxb⟩ := this
      exact hinj hxb ▸ hx
    obtain ⟨t, ht⟩ := hsurj 4
    obtain ⟨p, hp⟩ := hsurj 3
    obtain ⟨s, hs⟩ := hsurj 5
    have e1 : M.Adj t p := hkeep t p (by rw [ht]; decide) (by rw [ht, hp]; decide)
    have e2 : M.Adj t s := hkeep t s (by rw [ht]; decide) (by rw [ht, hs]; decide)
    have e3 : M.Adj s p := hkeep s p (by rw [hs]; decide) (by rw [hs, hp]; decide)
    have b1 := hbip.mem_of_adj e1
    have b2 := hbip.mem_of_adj e2
    have b3 := hbip.mem_of_adj e3
    simp only [Set.mem_compl_iff] at b1 b2 b3
    tauto

end Swarm
