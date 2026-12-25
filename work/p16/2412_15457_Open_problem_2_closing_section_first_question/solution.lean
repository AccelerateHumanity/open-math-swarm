import Mathlib

namespace Swarm

open Relation

/-- `F` is a set of coloured arcs on the vertex set `V`; `(u, v, c)` is the arc from `u` to `v` of
colour `c` (so parallel arcs of different colours are different arcs). `F` is a *spanning
arborescence* if it is a rooted spanning tree with all arcs directed away from the root: for some
root `r`, no arc enters `r`, no two arcs enter the same vertex, and every vertex is reachable from
`r` along arcs of `F`. -/
def IsSpanningArborescence {V C : Type*} (F : Set (V × V × C)) : Prop :=
  ∃ r : V, (∀ e ∈ F, e.2.1 ≠ r) ∧
    (∀ e ∈ F, ∀ e' ∈ F, e.2.1 = e'.2.1 → e = e') ∧
    ∀ v : V, ReflTransGen (fun u w => ∃ c, (u, w, c) ∈ F) r v

/-- `F` is *properly out-coloured*: distinct arcs leaving the same vertex have distinct colours. -/
def IsProperlyOutColored {V C : Type*} (F : Set (V × V × C)) : Prop :=
  ∀ e ∈ F, ∀ e' ∈ F, e.1 = e'.1 → e ≠ e' → e.2.2 ≠ e'.2.2

/-- Bérczi, Király, Yamaguchi, Yokoi, "Rainbow Arborescence Conjecture", arXiv:2412.15457,
Conclusion, open problem 2, first question (answered affirmatively): if `A₁, …, Aₙ₋₁` are spanning
arborescences on `n` vertices, then their (disjoint) union always contains a properly out-coloured
spanning arborescence. Here `G` is the disjoint union, and the arcs of colour `i` in `G` are
the arcs of `Aᵢ`. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Set (V × V × Fin (Fintype.card V - 1))),
    (∀ i, IsSpanningArborescence {e | e ∈ G ∧ e.2.2 = i}) →
      ∃ F ⊆ G, IsSpanningArborescence F ∧ IsProperlyOutColored F

/-- `F` is an arborescence with root `r` and vertex set `S`. -/
structure Arb {V C : Type*} (S : Finset V) (F : Set (V × V × C)) (r : V) : Prop where
  root : r ∈ S
  ends : ∀ u v c, (u, v, c) ∈ F → u ∈ S ∧ v ∈ S
  noin : ∀ u c, (u, r, c) ∉ F
  uniq : ∀ u u' v c c', (u, v, c) ∈ F → (u', v, c') ∈ F → u = u' ∧ c = c'
  reach : ∀ v ∈ S, ReflTransGen (fun u w => ∃ c, (u, w, c) ∈ F) r v

/-- Properly out-coloured, in terms of components. -/
def Out {V C : Type*} (F : Set (V × V × C)) : Prop :=
  ∀ u v v' c, (u, v, c) ∈ F → (u, v', c) ∈ F → v = v'

/-- The arcs of colour `c` inside `S`. -/
def res {V C : Type*} (G : Set (V × V × C)) (S : Finset V) (c : C) : Set (V × V × C) :=
  {e | e ∈ G ∧ e.2.2 = c ∧ e.1 ∈ S ∧ e.2.1 ∈ S}

lemma reach_mono {V : Type*} {p q : V → V → Prop} (h : ∀ a b, p a b → q a b) {x y : V}
    (hxy : ReflTransGen p x y) : ReflTransGen q x y := by
  induction hxy with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (h _ _ hbc)

lemma Arb.acyclic {V C : Type*} {S : Finset V} {F : Set (V × V × C)} {r : V} (h : Arb S F r)
    (v : V) (hv : v ∈ S) : ¬ TransGen (fun u w => ∃ c, (u, w, c) ∈ F) v v := by
  induction h.reach v hv with
  | refl =>
    intro hc
    obtain ⟨w, _, c, hw⟩ := TransGen.tail'_iff.1 hc
    exact h.noin _ _ hw
  | tail _ huv ih =>
    rename_i u v _
    obtain ⟨c, huv⟩ := huv
    intro hc
    obtain ⟨w, hvw, c', hw⟩ := TransGen.tail'_iff.1 hc
    obtain ⟨rfl, -⟩ := h.uniq _ _ _ _ _ huv hw
    exact ih (h.ends _ _ _ huv).1 (TransGen.head' ⟨c, huv⟩ hvw)

/-- Two ancestors of a vertex are comparable. -/
lemma Arb.chain {V C : Type*} {S : Finset V} {F : Set (V × V × C)} {r : V} (h : Arb S F r)
    {x y z : V} (hx : ReflTransGen (fun u w => ∃ c, (u, w, c) ∈ F) x z)
    (hy : ReflTransGen (fun u w => ∃ c, (u, w, c) ∈ F) y z) :
    ReflTransGen (fun u w => ∃ c, (u, w, c) ∈ F) x y ∨
    ReflTransGen (fun u w => ∃ c, (u, w, c) ∈ F) y x := by
  induction hx with
  | refl => exact Or.inr hy
  | tail hxb hbc ih =>
    rename_i b c
    rcases ReflTransGen.cases_tail hy with heq | ⟨w, hyw, c', hw⟩
    · subst heq
      exact Or.inl (hxb.tail hbc)
    · obtain ⟨c'', hbc⟩ := hbc
      obtain ⟨rfl, -⟩ := h.uniq _ _ _ _ _ hbc hw
      exact ih hyw

/-- Two children of `a` that are both ancestors of `z` are equal. -/
lemma Arb.child {V C : Type*} {S : Finset V} {F : Set (V × V × C)} {r : V} (h : Arb S F r)
    {a x y z : V} {c c' : C} (hax : (a, x, c) ∈ F) (hay : (a, y, c') ∈ F)
    (hx : ReflTransGen (fun u w => ∃ c, (u, w, c) ∈ F) x z)
    (hy : ReflTransGen (fun u w => ∃ c, (u, w, c) ∈ F) y z) : x = y := by
  have key : ∀ {x y : V} {c c' : C}, (a, x, c) ∈ F → (a, y, c') ∈ F →
      ReflTransGen (fun u w => ∃ c, (u, w, c) ∈ F) x y → x = y := by
    intro x y c c' hax hay hxy
    rcases ReflTransGen.cases_tail hxy with heq | ⟨w, hxw, c'', hw⟩
    · exact heq.symm
    · obtain ⟨rfl, -⟩ := h.uniq _ _ _ _ _ hay hw
      exact absurd (TransGen.head' ⟨c, hax⟩ hxw) (h.acyclic _ (h.ends _ _ _ hax).1)
  rcases h.chain hx hy with hxy | hyx
  · exact key hax hay hxy
  · exact (key hay hax hyx).symm

/-- The main induction. -/
lemma main {V C : Type*} [DecidableEq V] [DecidableEq C] (G : Set (V × V × C)) (n : ℕ) :
    ∀ (S : Finset V) (K : Finset C), S.card = n → S.Nonempty → S.card ≤ K.card + 1 →
      (∀ c ∈ K, ∃ r, Arb S (res G S c) r) →
      ∃ F r, Arb S F r ∧ Out F ∧ ∀ e ∈ F, e ∈ G ∧ e.2.2 ∈ K := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S K hSn hS hK hA
  -- an arborescence `F` on a vertex set `T` of maximum size
  let good : Finset V → Prop := fun T =>
    ∃ F r, Arb T F r ∧ Out F ∧ ∀ e ∈ F, e ∈ G ∧ e.2.2 ∈ K
  obtain ⟨s, hs⟩ := hS
  have hne : (S.powerset.filter good).Nonempty := by
    refine ⟨{s}, Finset.mem_filter.2 ⟨by simpa using hs, ∅, s, ?_, ?_, ?_⟩⟩
    · refine ⟨by simp, by simp, by simp, by simp, ?_⟩
      intro v hv
      rw [Finset.mem_singleton.1 hv]
    · intro u v v' c h; exact absurd h (by simp)
    · intro e he; exact absurd he (by simp)
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  obtain ⟨hTS, F, r, hF, hFo, hFG⟩ := Finset.mem_filter.1 hT
  rw [Finset.mem_powerset] at hTS
  by_cases hTS' : T = S
  · subst hTS'
    exact ⟨F, r, hF, hFo, hFG⟩
  -- colours used by `F`
  let D : Finset C := K.filter fun c => ∃ e ∈ F, e.2.2 = c
  have hD : D.card ≤ (T.erase r).card := by
    have : ∀ c, ∃ e : V × V × C, c ∈ D → e ∈ F ∧ e.2.2 = c := by
      intro c
      by_cases hc : c ∈ D
      · obtain ⟨-, e, he⟩ := Finset.mem_filter.1 hc
        exact ⟨e, fun _ => he⟩
      · exact ⟨(s, s, c), fun h => absurd h hc⟩
    choose f hf using this
    refine Finset.card_le_card_of_injOn (fun c => (f c).2.1) ?_ ?_
    · intro c hc
      obtain ⟨h1, -⟩ := hf c hc
      refine Finset.mem_coe.2 (Finset.mem_erase.2 ⟨?_, (hF.ends _ _ _ h1).2⟩)
      intro h
      exact hF.noin (f c).1 (f c).2.2 (by rw [← h]; exact h1)
    · intro c hc c' hc' h
      obtain ⟨h1, h2⟩ := hf c hc
      obtain ⟨h1', h2'⟩ := hf c' hc'
      have h3 : ((f c).1, (f c).2.1, (f c).2.2) ∈ F := h1
      have h4 : ((f c').1, (f c').2.1, (f c').2.2) ∈ F := h1'
      have h5 : (f c).2.1 = (f c').2.1 := h
      rw [h5] at h3
      rw [← h2, ← h2']
      exact (hF.uniq _ _ _ _ _ h3 h4).2
  have hTpos : 0 < T.card := Finset.card_pos.2 ⟨r, hF.root⟩
  rw [Finset.card_erase_of_mem hF.root] at hD
  have hUK : (K \ D).card + D.card = K.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hST : (S \ T).card + T.card = S.card := Finset.card_sdiff_add_card_eq_card hTS
  have hlt : T.card < S.card := Finset.card_lt_card (hTS.ssubset_of_ne hTS')
  have hnotF : ∀ c ∈ K \ D, ∀ u v, (u, v, c) ∉ F := by
    intro c hc u v h
    exact (Finset.mem_sdiff.1 hc).2
      (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hc).1, _, h, rfl⟩)
  -- by maximality no arc of an unused colour leaves `T`
  have hleave : ∀ c ∈ K \ D, ∀ u ∈ T, ∀ v ∈ S, (u, v, c) ∈ G → v ∈ T := by
    intro c hc u hu v hv hG
    by_contra hvT
    have hgood : good (insert v T) := by
      refine ⟨insert (u, v, c) F, r, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · exact Finset.mem_insert_of_mem hF.root
      · intro a b d h
        rcases h with h | h
        · simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨Finset.mem_insert_of_mem hu, Finset.mem_insert_self _ _⟩
        · exact ⟨Finset.mem_insert_of_mem (hF.ends _ _ _ h).1,
            Finset.mem_insert_of_mem (hF.ends _ _ _ h).2⟩
      · intro a d h
        rcases h with h | h
        · simp only [Prod.mk.injEq] at h
          exact hvT (h.2.1 ▸ hF.root)
        · exact hF.noin _ _ h
      · intro a a' b d d' h h'
        rcases h with h | h <;> rcases h' with h' | h'
        · simp only [Prod.mk.injEq] at h h'
          exact ⟨h.1.trans h'.1.symm, h.2.2.trans h'.2.2.symm⟩
        · simp only [Prod.mk.injEq] at h
          exact absurd (h.2.1 ▸ (hF.ends _ _ _ h').2) hvT
        · simp only [Prod.mk.injEq] at h'
          exact absurd (h'.2.1 ▸ (hF.ends _ _ _ h).2) hvT
        · exact hF.uniq _ _ _ _ _ h h'
      · have hmono : ∀ w ∈ T, ReflTransGen
            (fun a b => ∃ d, (a, b, d) ∈ insert (u, v, c) F) r w := fun w hw =>
          reach_mono (fun a b ⟨d, h⟩ => ⟨d, Or.inr h⟩) (hF.reach w hw)
        intro w hw
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exact (hmono u hu).tail ⟨c, Or.inl rfl⟩
        · exact hmono w hw
      · intro a b b' d h h'
        rcases h with h | h <;> rcases h' with h' | h'
        · simp only [Prod.mk.injEq] at h h'
          exact h.2.1.trans h'.2.1.symm
        · simp only [Prod.mk.injEq] at h
          exact absurd (h.2.2 ▸ h') (hnotF c hc _ _)
        · simp only [Prod.mk.injEq] at h'
          exact absurd (h'.2.2 ▸ h) (hnotF c hc _ _)
        · exact hFo _ _ _ _ h h'
      · intro e he
        rcases he with rfl | he
        · exact ⟨hG, (Finset.mem_sdiff.1 hc).1⟩
        · exact hFG e he
    have := hmax (insert v T) (Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 (Finset.insert_subset hv hTS), hgood⟩)
    rw [Finset.card_insert_of_notMem hvT] at this
    omega
  -- hence an unused colour restricts to an arborescence on `S \ T`
  have hrest : ∀ c ∈ K \ D, ∃ q, Arb (S \ T) (res G (S \ T) c) q := by
    intro c hc
    obtain ⟨q, hq⟩ := hA c (Finset.mem_sdiff.1 hc).1
    have hstay : ∀ v, ReflTransGen (fun u w => ∃ d, (u, w, d) ∈ res G S c) q v →
        v ∉ T → q ∉ T ∧ ReflTransGen (fun u w => ∃ d, (u, w, d) ∈ res G (S \ T) c) q v := by
      intro v hv
      induction hv with
      | refl => exact fun h => ⟨h, .refl⟩
      | tail _ huv ih' =>
        rename_i u v _
        intro hvT
        obtain ⟨d, h1, h2, h3, h4⟩ := huv
        simp only at h2 h3 h4
        subst h2
        have huT : u ∉ T := fun h => hvT (hleave _ hc u h v h4 h1)
        obtain ⟨h5, h6⟩ := ih' huT
        exact ⟨h5, h6.tail ⟨d, h1, rfl, Finset.mem_sdiff.2 ⟨h3, huT⟩,
          Finset.mem_sdiff.2 ⟨h4, hvT⟩⟩⟩
    have hsub : ∀ e, e ∈ res G (S \ T) c → e ∈ res G S c := fun e h =>
      ⟨h.1, h.2.1, (Finset.mem_sdiff.1 h.2.2.1).1, (Finset.mem_sdiff.1 h.2.2.2).1⟩
    obtain ⟨v, hvS, hvT⟩ := Finset.exists_of_ssubset (hTS.ssubset_of_ne hTS')
    refine ⟨q, Finset.mem_sdiff.2 ⟨hq.root, (hstay v (hq.reach v hvS) hvT).1⟩, ?_, ?_, ?_, ?_⟩
    · intro a b d h; exact h.2.2
    · intro a d h; exact hq.noin _ _ (hsub _ h)
    · intro a a' b d d' h h'; exact hq.uniq _ _ _ _ _ (hsub _ h) (hsub _ h')
    · intro w hw
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hw
      exact (hstay w (hq.reach w h1) h2).2
  -- choose an unused colour `i`, and apply induction to `S \ T` and the other unused colours
  obtain ⟨i, hi⟩ : (K \ D).Nonempty := Finset.card_pos.1 (by omega)
  have hcard := Finset.card_erase_of_mem hi
  obtain ⟨F', r', hF', hFo', hFG'⟩ := ih (S \ T).card (by omega) (S \ T) ((K \ D).erase i) rfl
    (Finset.card_pos.1 (by omega)) (by omega)
    (fun c hc => hrest c (Finset.mem_of_mem_erase hc))
  obtain ⟨q, hq⟩ := hA i (Finset.mem_sdiff.1 hi).1
  -- `P`: the vertices of `T` that are ancestors of `r` in colour `i`
  let P : V → Prop := fun x => x ∈ T ∧ ReflTransGen (fun u w => ∃ d, (u, w, d) ∈ res G S i) x r
  let H : Set (V × V × C) :=
    {e | e ∈ F' ∨ (e ∈ F ∧ ¬ P e.2.1) ∨ (e ∈ res G S i ∧ P e.2.1)}
  have hF'T : ∀ u v c, (u, v, c) ∈ F' → u ∉ T ∧ v ∉ T := fun u v c h =>
    ⟨(Finset.mem_sdiff.1 (hF'.ends _ _ _ h).1).2, (Finset.mem_sdiff.1 (hF'.ends _ _ _ h).2).2⟩
  have hr'T := (Finset.mem_sdiff.1 hF'.root).2
  refine ⟨H, r', ⟨(Finset.mem_sdiff.1 hF'.root).1, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro u v c h
    rcases h with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨(Finset.mem_sdiff.1 (hF'.ends _ _ _ h).1).1,
        (Finset.mem_sdiff.1 (hF'.ends _ _ _ h).2).1⟩
    · exact ⟨hTS (hF.ends _ _ _ h).1, hTS (hF.ends _ _ _ h).2⟩
    · exact h.2.2
  · intro u c h
    rcases h with h | ⟨h, -⟩ | ⟨-, h⟩
    · exact hF'.noin _ _ h
    · exact hr'T (hF.ends _ _ _ h).2
    · exact hr'T h.1
  · intro u u' v c c' h h'
    rcases h with h | ⟨h, hp⟩ | ⟨h, hp⟩ <;> rcases h' with h' | ⟨h', hp'⟩ | ⟨h', hp'⟩
    · exact hF'.uniq _ _ _ _ _ h h'
    · exact absurd (hF.ends _ _ _ h').2 (hF'T _ _ _ h).2
    · exact absurd hp'.1 (hF'T _ _ _ h).2
    · exact absurd (hF.ends _ _ _ h).2 (hF'T _ _ _ h').2
    · exact hF.uniq _ _ _ _ _ h h'
    · exact absurd hp' hp
    · exact absurd hp.1 (hF'T _ _ _ h').2
    · exact absurd hp hp'
    · exact hq.uniq _ _ _ _ _ h h'
  · have hout : ∀ v ∈ S, v ∉ T → ReflTransGen (fun u w => ∃ d, (u, w, d) ∈ H) r' v :=
      fun v hv hvT => reach_mono (fun a b ⟨d, h⟩ => ⟨d, Or.inl h⟩)
        (hF'.reach v (Finset.mem_sdiff.2 ⟨hv, hvT⟩))
    have hP : ∀ v, ReflTransGen (fun u w => ∃ d, (u, w, d) ∈ res G S i) q v → P v →
        ReflTransGen (fun u w => ∃ d, (u, w, d) ∈ H) r' v := by
      intro v hv
      induction hv with
      | refl =>
        intro hp
        obtain ⟨p, hp'⟩ := hrest i hi
        by_contra
        -- the root of colour `i` is outside `T`
        obtain ⟨w, hwS, hwT⟩ := Finset.exists_of_ssubset (hTS.ssubset_of_ne hTS')
        have : ∀ w, ReflTransGen (fun u w => ∃ d, (u, w, d) ∈ res G S i) q w → w ∈ T := by
          intro w hw
          induction hw with
          | refl => exact hp.1
          | tail _ huv ih' =>
            obtain ⟨d, h1, h2, h3, h4⟩ := huv
            simp only at h2 h3 h4
            subst h2
            exact hleave _ hi _ ih' _ h4 h1
        exact hwT (this w (hq.reach w hwS))
      | tail _ huv ih' =>
        rename_i u v _
        intro hp
        obtain ⟨d, h⟩ := huv
        have hu : ReflTransGen (fun u w => ∃ d, (u, w, d) ∈ H) r' u := by
          by_cases huT : u ∈ T
          · exact ih' ⟨huT, hp.2.head ⟨d, h⟩⟩
          · exact hout u h.2.2.1 huT
        exact hu.tail ⟨d, Or.inr (Or.inr ⟨h, hp⟩)⟩
    have hPr : P r := ⟨hF.root, .refl⟩
    intro v hv
    by_cases hvT : v ∈ T
    · induction hF.reach v hvT with
      | refl => exact hP r (hq.reach r hv) hPr
      | tail _ huv ih' =>
        rename_i u v _
        obtain ⟨d, h⟩ := huv
        have huT := (hF.ends _ _ _ h).1
        by_cases hp : P v
        · exact hP v (hq.reach v hv) hp
        · exact (ih' (hTS huT) huT).tail ⟨d, Or.inr (Or.inl ⟨h, hp⟩)⟩
    · exact hout v hv hvT
  · intro u v v' c h h'
    have hiF : ∀ u v v', (u, v, c) ∈ F → (u, v', c) ∉ res G S i := by
      intro u v v' h h'
      have : c = i := h'.2.1
      exact hnotF i hi u v (this ▸ h)
    have hiF' : ∀ u v v', (u, v, c) ∈ F' → (u, v', c) ∉ res G S i := by
      intro u v v' h h'
      exact (Finset.mem_erase.1 (hFG' _ h).2).1 h'.2.1
    rcases h with h | ⟨h, hp⟩ | ⟨h, hp⟩ <;> rcases h' with h' | ⟨h', hp'⟩ | ⟨h', hp'⟩
    · exact hFo' _ _ _ _ h h'
    · exact absurd (hF.ends _ _ _ h').1 (hF'T _ _ _ h).1
    · exact absurd h' (hiF' _ _ _ h)
    · exact absurd (hF.ends _ _ _ h).1 (hF'T _ _ _ h').1
    · exact hFo _ _ _ _ h h'
    · exact absurd h' (hiF _ _ _ h)
    · exact absurd h (hiF' _ _ _ h')
    · exact absurd h (hiF _ _ _ h')
    · exact hq.child h h' hp.2 hp'.2
  · intro e he
    rcases he with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨(hFG' e h).1, (Finset.mem_sdiff.1 (Finset.mem_of_mem_erase (hFG' e h).2)).1⟩
    · exact hFG e h
    · exact ⟨h.1, h.2.1 ▸ (Finset.mem_sdiff.1 hi).1⟩

theorem solution : Statement := by
  classical
  intro V _ _ G hG
  obtain ⟨F, r, hF, hFo, hFG⟩ := main G _ Finset.univ Finset.univ rfl Finset.univ_nonempty
    (by simp only [Finset.card_univ, Fintype.card_fin]; omega) (by
      intro c _
      obtain ⟨r, h1, h2, h3⟩ := hG c
      have hres : res G Finset.univ c = {e | e ∈ G ∧ e.2.2 = c} := by
        ext e; simp [res]
      rw [hres]
      refine ⟨r, Finset.mem_univ _, by simp, fun u d h => h1 _ h rfl, ?_, fun v _ => h3 v⟩
      intro u u' v d d' h h'
      have := h2 _ h _ h' rfl
      simp only [Prod.mk.injEq] at this
      exact ⟨this.1, this.2.2⟩)
  refine ⟨F, fun e he => (hFG e he).1, ⟨r, ?_, ?_, fun v => hF.reach v (Finset.mem_univ v)⟩, ?_⟩
  · rintro ⟨u, v, c⟩ he h
    simp only at h
    subst h
    exact hF.noin _ _ he
  · rintro ⟨u, v, c⟩ he ⟨u', v', c'⟩ he' h
    simp only at h
    subst h
    obtain ⟨rfl, rfl⟩ := hF.uniq _ _ _ _ _ he he'
    rfl
  · rintro ⟨u, v, c⟩ he ⟨u', v', c'⟩ he' h hne hc
    simp only at h hc
    subst h hc
    exact hne (by rw [hFo _ _ _ _ he he'])

end Swarm
