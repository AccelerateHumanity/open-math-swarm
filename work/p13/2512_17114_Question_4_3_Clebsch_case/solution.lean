import Mathlib
namespace Swarm
open SimpleGraph

/-- `S` is a family of pairwise disjoint branch sets, each a vertex or the two ends of an edge,
with an edge between any two of them. -/
def IsModel2 {W : Type*} [DecidableEq W] (G : SimpleGraph W) (B : Finset (Finset W)) : Prop :=
  (∀ b ∈ B, (∃ p, b = {p}) ∨ ∃ p q, G.Adj p q ∧ b = {p, q}) ∧
  (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → Disjoint b b' ∧ ∃ p ∈ b, ∃ q ∈ b', G.Adj p q)

/-- auxiliary graph: complement of `G` plus `d` universal vertices -/
def auxG {W : Type*} (G : SimpleGraph W) (d : ℕ) : SimpleGraph (W ⊕ Fin d) where
  Adj x y := x ≠ y ∧ ∀ p q, x = Sum.inl p → y = Sum.inl q → ¬ G.Adj p q
  symm := ⟨fun x y h => ⟨h.1.symm, fun p q hp hq hpq => h.2 q p hq hp hpq.symm⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

theorem colorable_of_pm {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) (d h : ℕ)
    (hd : Fintype.card W + d = 2 * h) (M : (auxG G d).Subgraph) (hM : M.IsPerfectMatching) :
    G.Colorable h := by
  classical
  have hs : ∀ v, v ∈ M.verts := fun v => hM.2 v
  let f : W ⊕ Fin d → M.edgeSet := fun v => hM.1.toEdge ⟨v, hs v⟩
  have hf : ∀ u v, f u = f v → u = v ∨ M.Adj u v := by
    intro u v huv
    have h1 := hM.1.mem_coe_toEdge (hs u)
    have h2 := hM.1.mem_coe_toEdge (hs v)
    by_cases huv' : u = v
    · exact Or.inl huv'
    right
    have h3 : v ∈ ((hM.1.toEdge ⟨u, hs u⟩ : M.edgeSet) : Sym2 (W ⊕ Fin d)) := by
      have : hM.1.toEdge ⟨u, hs u⟩ = hM.1.toEdge ⟨v, hs v⟩ := huv
      rw [this]; exact h2
    have h4 := (Sym2.mem_and_mem_iff huv').1 ⟨h1, h3⟩
    have h5 := (hM.1.toEdge ⟨u, hs u⟩).2
    rw [h4] at h5
    exact h5
  have hfib : ∀ e : M.edgeSet, 2 ≤ (Finset.univ.filter (fun v => f v = e)).card := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : M.Adj x y := he
      have hx : f x = ⟨s(x, y), he⟩ := hM.1.toEdge_eq_of_adj hxy
      have hy : f y = ⟨s(x, y), he⟩ := by
        have h0 : f y = ⟨s(y, x), hxy.symm⟩ := hM.1.toEdge_eq_of_adj hxy.symm
        rw [h0]; exact Subtype.ext Sym2.eq_swap
      rw [← Finset.card_pair hxy.ne]
      apply Finset.card_le_card
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [hx, hy]
  have hcard : Fintype.card M.edgeSet ≤ h := by
    have := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => by simp)
    have h2 : Fintype.card M.edgeSet * 2 ≤ ∑ e : M.edgeSet, (Finset.univ.filter (fun v => f v = e)).card := by
      rw [← smul_eq_mul, Fintype.card, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun e _ => hfib e)
    rw [← this] at h2
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at h2
    omega
  let C : G.Coloring M.edgeSet := Coloring.mk (fun p => f (Sum.inl p)) (by
    intro p q hpq he
    rcases hf _ _ he with h1 | h1
    · exact hpq.ne (Sum.inl_injective h1)
    · exact (M.adj_sub h1).2 p q rfl rfl hpq)
  exact C.colorable.mono hcard

theorem exists_model_colorable {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    (H : ∀ X : Finset W, ∃ B, IsModel2 G B ∧ (∀ b ∈ B, b ⊆ X) ∧ X.card ≤ 2 * B.card) :
    ∃ B, IsModel2 G B ∧ G.Colorable B.card := by
  classical
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset (Finset W))).filter (fun B => IsModel2 G B)) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by constructor <;> intro b hb <;> simp at hb⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB hmax
  refine ⟨B, hB, ?_⟩
  obtain ⟨B1, hB1, -, hc1⟩ := H Finset.univ
  have h1 := hmax B1 hB1
  rw [Finset.card_univ] at hc1
  obtain ⟨d, hd⟩ : ∃ d, Fintype.card W + d = 2 * B.card := ⟨2 * B.card - Fintype.card W, by omega⟩
  suffices hpm : ∃ M : (auxG G d).Subgraph, M.IsPerfectMatching by
    obtain ⟨M, hM⟩ := hpm
    exact colorable_of_pm G d _ hd M hM
  rw [SimpleGraph.tutte]
  intro u hu
  unfold IsTutteViolator at hu
  set K := ((⊤ : (auxG G d).Subgraph).deleteVerts u).coe with hK
  have hKadj : ∀ x y : ((⊤ : (auxG G d).Subgraph).deleteVerts u).verts,
      (auxG G d).Adj x.1 y.1 → K.Adj x y := by
    intro x y hxy
    have hx := x.2; have hy := y.2
    simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ, true_and] at hx hy
    simp [hK, hx, hy, hxy]
  have hmem : ∀ x : W ⊕ Fin d, x ∉ u → x ∈ ((⊤ : (auxG G d).Subgraph).deleteVerts u).verts := by
    intro x hx; simp [hx]
  have hnot : ∀ x : ((⊤ : (auxG G d).Subgraph).deleteVerts u).verts, x.1 ∉ u := by
    intro x; have := x.2; simpa using this
  by_cases hD : ∃ j : Fin d, (Sum.inr j : W ⊕ Fin d) ∉ u
  · obtain ⟨j, hj⟩ := hD
    have hcon : ∀ x, K.connectedComponentMk x = K.connectedComponentMk ⟨Sum.inr j, hmem _ hj⟩ := by
      intro x
      rw [ConnectedComponent.eq]
      by_cases hx : x.1 = Sum.inr j
      · have : x = ⟨Sum.inr j, hmem _ hj⟩ := Subtype.ext hx
        rw [this]
      · apply Adj.reachable
        apply hKadj
        exact ⟨hx, fun p q _ h => by simp at h⟩
    have hsub : K.oddComponents ⊆ {K.connectedComponentMk ⟨Sum.inr j, hmem _ hj⟩} := by
      intro k _
      induction k using ConnectedComponent.ind with
      | _ v => exact hcon v
    have hle := Set.ncard_le_ncard hsub (Set.finite_singleton _)
    rw [Set.ncard_singleton] at hle
    have hu0 : u.ncard = 0 := by omega
    have hodd : K.oddComponents.ncard = 1 := by omega
    have h2 : Odd K.oddComponents.ncard := by rw [hodd]; exact odd_one
    rw [SimpleGraph.odd_ncard_oddComponents] at h2
    have hue : u = ∅ := (Set.ncard_eq_zero (Set.toFinite u)).1 hu0
    subst hue
    have h3 : Nat.card ((⊤ : (auxG G d).Subgraph).deleteVerts ∅).verts = 2 * B.card := by
      rw [Subgraph.deleteVerts_empty, Subgraph.verts_top, Nat.card_congr (Equiv.Set.univ _), Nat.card_eq_fintype_card,
        Fintype.card_sum, Fintype.card_fin, hd]
    rw [h3] at h2
    exact (Nat.not_odd_iff_even.2 (even_two_mul _)) h2
  · push Not at hD
    have : Fintype K.ConnectedComponent := Fintype.ofFinite _
    -- vertices of `W` in a component
    let X : K.ConnectedComponent → Finset W := fun k =>
      Finset.univ.filter (fun p => ∃ hp : (Sum.inl p : W ⊕ Fin d) ∉ u,
        K.connectedComponentMk ⟨Sum.inl p, hmem _ hp⟩ = k)
    have hXdisj : ∀ k k', k ≠ k' → ∀ p ∈ X k, ∀ q ∈ X k', G.Adj p q := by
      intro k k' hkk p hp q hq
      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      obtain ⟨hp, rfl⟩ := hp
      obtain ⟨hq, rfl⟩ := hq
      by_contra hpq
      apply hkk
      rw [ConnectedComponent.eq]
      by_cases he : p = q
      · subst he; rfl
      · apply Adj.reachable
        apply hKadj
        refine ⟨fun h => he (Sum.inl_injective h), ?_⟩
        intro p' q' h1 h2
        rw [← Sum.inl_injective h1, ← Sum.inl_injective h2]; exact hpq
    have hXcard : ∀ k, (X k).card = k.supp.ncard := by
      intro k
      rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (Sum.inl_injective (β := Fin d)),
        ← Set.ncard_image_of_injective _ (Subtype.val_injective)]
      congr 1
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hp' := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
        obtain ⟨hp1, hp2⟩ := hp'
        exact ⟨⟨Sum.inl p, hmem _ hp1⟩, hp2, rfl⟩
      · rintro ⟨⟨x, hx⟩, hxk, rfl⟩
        have hxu := hnot ⟨x, hx⟩
        rcases x with p | j
        · exact ⟨p, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxu, hxk⟩), rfl⟩
        · exact absurd (hD j) hxu
    choose Bk hBk hBkX hBkc using fun k => H (X k)
    let BB : Finset (Finset W) := Finset.univ.biUnion Bk
    have hne : ∀ k, ∀ b ∈ Bk k, b.Nonempty := by
      intro k b hb
      rcases (hBk k).1 b hb with ⟨p, rfl⟩ | ⟨p, q, -, rfl⟩ <;> simp
    have hcross : ∀ k k', k ≠ k' → ∀ b ∈ Bk k, ∀ b' ∈ Bk k', Disjoint b b' ∧ ∃ p ∈ b, ∃ q ∈ b', G.Adj p q := by
      intro k k' hkk b hb b' hb'
      constructor
      · rw [Finset.disjoint_left]
        intro p hp hp'
        exact G.loopless.irrefl p (hXdisj k k' hkk p (hBkX k b hb hp) p (hBkX k' b' hb' hp'))
      · obtain ⟨p, hp⟩ := hne k b hb
        obtain ⟨q, hq⟩ := hne k' b' hb'
        exact ⟨p, hp, q, hq, hXdisj k k' hkk p (hBkX k b hb hp) q (hBkX k' b' hb' hq)⟩
    have hBB : IsModel2 G BB := by
      constructor
      · intro b hb
        obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hb
        exact (hBk k).1 b hk
      · intro b hb b' hb' hbb
        obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hb
        obtain ⟨k', -, hk'⟩ := Finset.mem_biUnion.1 hb'
        by_cases hkk : k = k'
        · subst hkk; exact (hBk k).2 b hk b' hk' hbb
        · exact hcross k k' hkk b hk b' hk'
    have hBBc : BB.card = ∑ k, (Bk k).card := by
      apply Finset.card_biUnion
      intro k _ k' _ hkk
      refine Finset.disjoint_left.2 ?_
      intro b hb hb'
      have := (hcross k k' hkk b hb b hb').1
      rw [disjoint_self] at this
      exact (hne k b hb).ne_empty this
    have hle := hmax BB hBB
    have hsumX : Fintype.card W + d = ∑ k, (X k).card + u.ncard := by
      have h1 : ∑ k, (X k).card = (Finset.univ.filter (fun p => (Sum.inl p : W ⊕ Fin d) ∉ u)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext p; simp [X]
        · intro k _ k' _ hkk
          refine Finset.disjoint_left.2 ?_
          intro p hp hp'
          exact G.loopless.irrefl p (hXdisj k k' hkk p hp p hp')
      have h2 : (Finset.univ.filter (fun p => (Sum.inl p : W ⊕ Fin d) ∉ u)).card = uᶜ.ncard := by
        rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (Sum.inl_injective (β := Fin d))]
        congr 1
        ext x
        rcases x with p | j
        · simp
        · simp [hD j]
      have h3 := Set.ncard_add_ncard_compl u
      rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin] at h3
      omega
    have hsum2 : ∑ k, (X k).card + K.oddComponents.ncard ≤ ∑ k, 2 * (Bk k).card := by
      have : K.oddComponents.ncard = ∑ k : K.ConnectedComponent, if Odd k.supp.ncard then 1 else 0 := by
        rw [Finset.sum_boole, ← Set.ncard_coe_finset]
        simp [oddComponents]
      rw [this, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro k _
      have := hBkc k
      split_ifs with ho
      · rw [← hXcard k] at ho
        obtain ⟨m, hm⟩ := ho
        omega
      · omega
    rw [← Finset.mul_sum, ← hBBc] at hsum2
    omega

/-! ### Weights on the sixteen vertices, coded as `0, …, 15` with bitwise xor -/

/-- adjacency in the Clebsch graph on codes `0,…,15` -/
def A (x y : Fin 16) : Bool :=
  let z := x.val ^^^ y.val
  z == 1 || z == 2 || z == 4 || z == 8 || z == 15

/-- how many vertices of type `x` a family of weighted pairs uses -/
def load (D : List (Fin 16 × Fin 16 × ℕ)) (x : Fin 16) : ℕ :=
  (D.map (fun d => (if d.1 = x then d.2.2 else 0) + (if d.2.1 = x then d.2.2 else 0))).sum

/-- weighted form of a connected dominating matching for the weights `c` -/
structure CDM (c : Fin 16 → ℕ) (D : List (Fin 16 × Fin 16 × ℕ)) : Prop where
  ne : ∀ d ∈ D, d.1 ≠ d.2.1 ∧ A d.1 d.2.1 = false
  sat : ∀ d ∈ D, ∀ z, A z d.1 = true → A z d.2.1 = true → load D z = c z
  joined : ∀ d ∈ D, ∀ d' ∈ D,
    (A d.1 d'.1 && A d.1 d'.2.1 && (A d.2.1 d'.1 && A d.2.1 d'.2.1)) = false
  le : ∀ x, load D x ≤ c x
  pos : ∃ d ∈ D, 0 < d.2.2

/-- either a clique carrying half of the weight, or a connected dominating matching -/
def Step (c : Fin 16 → ℕ) : Prop :=
  (∃ L : Finset (Fin 16), (∀ x ∈ L, ∀ y ∈ L, A x y = false) ∧ ∑ x, c x ≤ 2 * ∑ x ∈ L, c x) ∨
  ∃ D, CDM c D

theorem load_map (g : Equiv.Perm (Fin 16)) (D : List (Fin 16 × Fin 16 × ℕ)) (x : Fin 16) :
    load (D.map (fun d => (g d.1, g d.2.1, d.2.2))) (g x) = load D x := by
  simp [load, List.map_map, Function.comp_def]

theorem Step.transport {c : Fin 16 → ℕ} (g : Equiv.Perm (Fin 16))
    (hg : ∀ x y, A (g x) (g y) = A x y) (h : Step (fun x => c (g x))) : Step c := by
  rcases h with ⟨L, hL, hc⟩ | ⟨D, hD⟩
  · refine Or.inl ⟨L.map g.toEmbedding, ?_, ?_⟩
    · intro x hx y hy
      obtain ⟨x, hx0, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨y, hy0, rfl⟩ := Finset.mem_map.1 hy
      exact (hg x y).trans (hL x hx0 y hy0)
    · rw [Finset.sum_map, ← Equiv.sum_comp g c]; exact hc
  · refine Or.inr ⟨D.map (fun d => (g d.1, g d.2.1, d.2.2)), ?_, ?_, ?_, ?_, ?_⟩
    · intro d hd
      obtain ⟨d, hd0, rfl⟩ := List.mem_map.1 hd
      exact ⟨fun h => (hD.ne d hd0).1 (g.injective h), (hg _ _).trans (hD.ne d hd0).2⟩
    · intro d hd z h1 h2
      obtain ⟨d, hd0, rfl⟩ := List.mem_map.1 hd
      obtain ⟨z, rfl⟩ := g.surjective z
      rw [load_map]
      exact hD.sat d hd0 z ((hg _ _).symm.trans h1) ((hg _ _).symm.trans h2)
    · intro d hd d' hd'
      obtain ⟨d, hd0, rfl⟩ := List.mem_map.1 hd
      obtain ⟨d', hd'0, rfl⟩ := List.mem_map.1 hd'
      simp only [hg]
      exact hD.joined d hd0 d' hd'0
    · intro x
      obtain ⟨x, rfl⟩ := g.surjective x
      rw [load_map]; exact hD.le x
    · obtain ⟨d, hd, h⟩ := hD.pos
      exact ⟨_, List.mem_map.2 ⟨d, hd, rfl⟩, h⟩

/-! ### Reflected linear arithmetic -/

/-- pointwise sum of rows, padding with zeros -/
def radd : List ℤ → List ℤ → List ℤ
  | [], l => l
  | l, [] => l
  | a :: l, b :: m => (a + b) :: radd l m

/-- multiple of a row -/
def rsmul (k : ℤ) (l : List ℤ) : List ℤ := l.map (k * ·)

/-- value of a row -/
def dot : List ℤ → List ℤ → ℤ
  | a :: l, b :: m => a * b + dot l m
  | _, _ => 0

@[simp] theorem dot_nil (v : List ℤ) : dot [] v = 0 := by cases v <;> rfl

theorem dot_radd (l m v : List ℤ) : dot (radd l m) v = dot l v + dot m v := by
  induction l generalizing m v with
  | nil => simp [radd]
  | cons a l ih =>
    cases m with
    | nil => simp [radd]
    | cons b m =>
      cases v with
      | nil => simp [dot]
      | cons x v => simp only [radd, dot, ih]; ring

theorem dot_rsmul (k : ℤ) (l v : List ℤ) : dot (rsmul k l) v = k * dot l v := by
  induction l generalizing v with
  | nil => simp [rsmul]
  | cons a l ih =>
    cases v with
    | nil => simp [dot, rsmul]
    | cons x v =>
      have := ih v
      simp only [rsmul] at this
      simp only [rsmul, List.map_cons, dot, this]; ring

theorem dot_nonneg (l v : List ℤ) (hl : ∀ x ∈ l, 0 ≤ x) (hv : ∀ x ∈ v, 0 ≤ x) : 0 ≤ dot l v := by
  induction l generalizing v with
  | nil => simp
  | cons a l ih =>
    cases v with
    | nil => simp [dot]
    | cons x v =>
      simp only [List.mem_cons, forall_eq_or_imp] at hl hv
      have := ih v hl.2 hv.2
      have := mul_nonneg hl.1 hv.1
      simp only [dot]; omega

/-- a Farkas certificate: a multiplier of the target and a sparse list of multipliers of the
hypotheses -/
abbrev Fk := ℕ × List (ℕ × ℕ)

/-- `d * t - s - ∑ k_i ctx_i` -/
def resid (ctx : List (List ℤ)) (s : ℤ) (t : List ℤ) (f : Fk) : List ℤ :=
  f.2.foldr (fun ik r => radd r (rsmul (-(ik.2 : ℤ)) (ctx.getD ik.1 []))) (radd (rsmul f.1 t) [-s])

/-- check of a Farkas certificate for `t ≥ 0` (`s = 0`) or `t > 0` (`s = 1`) -/
def fk (ctx : List (List ℤ)) (s : ℤ) (t : List ℤ) (f : Fk) : Bool :=
  decide (0 < f.1) && (resid ctx s t f).all (fun x => decide (0 ≤ x))

theorem fk_sound {ctx : List (List ℤ)} {s : ℤ} {t : List ℤ} {f : Fk} {v : List ℤ}
    (h : fk ctx s t f = true) (hc : ∀ r ∈ ctx, 0 ≤ dot r (1 :: v)) (hv : ∀ x ∈ v, 0 ≤ x) :
    s ≤ f.1 * dot t (1 :: v) := by
  simp only [fk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have h1 := dot_nonneg _ (1 :: v) h.2 (by simpa using hv)
  have h2 : ∀ (l : List (ℕ × ℕ)) (r : List ℤ),
      dot (l.foldr (fun ik r => radd r (rsmul (-(ik.2 : ℤ)) (ctx.getD ik.1 []))) r) (1 :: v)
        ≤ dot r (1 :: v) := by
    intro l r
    induction l with
    | nil => simp
    | cons ik l ih =>
      simp only [List.foldr_cons, dot_radd, dot_rsmul]
      have h3 : 0 ≤ dot (ctx.getD ik.1 []) (1 :: v) := by
        by_cases hi : ik.1 < ctx.length
        · rw [List.getD_eq_getElem _ _ hi]; exact hc _ (List.getElem_mem hi)
        · rw [List.getD_eq_default _ _ (by omega)]; simp
      have := mul_nonneg (Int.natCast_nonneg ik.2) h3
      linarith
  have h3 := h1.trans (h2 _ _)
  rw [dot_radd, dot_rsmul] at h3
  simp only [dot] at h3
  linarith

theorem fk_ge {ctx : List (List ℤ)} {t : List ℤ} {f : Fk} {v : List ℤ}
    (h : fk ctx 0 t f = true) (hc : ∀ r ∈ ctx, 0 ≤ dot r (1 :: v)) (hv : ∀ x ∈ v, 0 ≤ x) :
    0 ≤ dot t (1 :: v) := by
  have h1 := fk_sound h hc hv
  simp only [fk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact nonneg_of_mul_nonneg_right h1 (by exact_mod_cast h.1)

theorem fk_gt {ctx : List (List ℤ)} {t : List ℤ} {f : Fk} {v : List ℤ}
    (h : fk ctx 1 t f = true) (hc : ∀ r ∈ ctx, 0 ≤ dot r (1 :: v)) (hv : ∀ x ∈ v, 0 ≤ x) :
    0 < dot t (1 :: v) := by
  have h1 := fk_sound h hc hv
  exact pos_of_mul_pos_right (by omega : 0 < (f.1 : ℤ) * dot t (1 :: v)) (by positivity)

/-! ### The decision tree -/

/-- the eleven codes outside the 5-cycle `0, 1, 3, 7, 15` -/
def U : List (Fin 16) := [2, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14]

/-- the row of values at which rows are evaluated -/
def vals (c : Fin 16 → ℕ) : List ℤ := U.map (fun x => (c x : ℤ))

/-- row of the weight of `z`, for weights vanishing on the 5-cycle -/
def urow (z : Fin 16) : List ℤ := 0 :: U.map (fun x => if x = z then 1 else 0)

/-- the row with the given positive and negative unit entries -/
def mk (r : List ℕ × List ℕ) : List ℤ :=
  (List.range 12).map (fun i => (r.1.count i : ℤ) - (r.2.count i : ℤ))

/-- decision tree. `sp`: split on the sign of a row; `cl`: a clique with half of the weight;
`mt`: a connected dominating matching with multiplicities linear in the weights -/
inductive Tree
  | sp : List ℕ × List ℕ → Tree → Tree → Tree
  | cl : List (Fin 16) → Fk → Tree
  | mt : List (Fin 16 × Fin 16 × (List ℕ × List ℕ) × Fk) → List (Fin 16 × Fk) →
      List (Fin 16 × Fk) → Fk → Tree

/-- symbolic load -/
def rload (D : List (Fin 16 × Fin 16 × (List ℕ × List ℕ) × Fk)) (x : Fin 16) : List ℤ :=
  D.foldr (fun d r => radd (radd (if d.1 = x then mk d.2.2.1 else [])
    (if d.2.1 = x then mk d.2.2.1 else [])) r) []

/-- look up a certificate -/
def look (l : List (Fin 16 × Fk)) (z : Fin 16) : Fk := (l.lookup z).getD (1, [])

/-- the checker -/
def check : List (List ℤ) → Tree → Bool
  | ctx, .sp r t1 t2 => check (mk r :: ctx) t1 && check (radd [-1] (rsmul (-1) (mk r)) :: ctx) t2
  | ctx, .cl L f => decide L.Nodup && L.all (fun x => L.all (fun y => !A x y)) &&
      fk ctx 0 (radd (rsmul 2 (L.foldr (fun x r => radd (urow x) r) []))
        (rsmul (-1) ((List.finRange 16).foldr (fun x r => radd (urow x) r) []))) f
  | ctx, .mt D lr lz fp =>
      D.all (fun d => decide (d.1 ≠ d.2.1) && !A d.1 d.2.1 && fk ctx 0 (mk d.2.2.1) d.2.2.2) &&
      D.all (fun d => (List.finRange 16).all (fun z => !(A z d.1 && A z d.2.1) ||
        fk ctx 0 (radd (rload D z) (rsmul (-1) (urow z))) (look lz z))) &&
      D.all (fun d => D.all (fun d' =>
        !(A d.1 d'.1 && A d.1 d'.2.1 && (A d.2.1 d'.1 && A d.2.1 d'.2.1)))) &&
      (List.finRange 16).all (fun z =>
        fk ctx 0 (radd (urow z) (rsmul (-1) (rload D z))) (look lr z)) &&
      fk ctx 1 (D.foldr (fun d r => radd (mk d.2.2.1) r) []) fp

theorem dot_urow {c : Fin 16 → ℕ} (h0 : c 0 = 0) (h1 : c 1 = 0) (h3 : c 3 = 0) (h7 : c 7 = 0)
    (h15 : c 15 = 0) (z : Fin 16) : dot (urow z) (1 :: vals c) = c z := by
  fin_cases z <;> simp [urow, vals, U, dot, h0, h1, h3, h7, h15]

theorem dot_sumrow {c : Fin 16 → ℕ} (hu : ∀ z, dot (urow z) (1 :: vals c) = c z)
    (L : List (Fin 16)) :
    dot (L.foldr (fun x r => radd (urow x) r) []) (1 :: vals c) = ((L.map c).sum : ℕ) := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.foldr_cons, dot_radd, ih, hu, List.map_cons, List.sum_cons]; push_cast; rfl

theorem check_sound {c : Fin 16 → ℕ} (hu : ∀ z, dot (urow z) (1 :: vals c) = c z)
    (t : Tree) (ctx : List (List ℤ)) (h : check ctx t = true)
    (hc : ∀ r ∈ ctx, 0 ≤ dot r (1 :: vals c)) : Step c := by
  have hv : ∀ x ∈ vals c, 0 ≤ x := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    positivity
  induction t generalizing ctx with
  | sp r t1 t2 ih1 ih2 =>
    simp only [check, Bool.and_eq_true] at h
    by_cases hr : 0 ≤ dot (mk r) (1 :: vals c)
    · exact ih1 _ h.1 (by simpa [hr] using hc)
    · refine ih2 _ h.2 ?_
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · rw [dot_radd, dot_rsmul]
        simp only [dot]
        have : dot ([] : List ℤ) (vals c) = 0 := dot_nil _
        omega
      · exact hc q hq
  | cl L f =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h4 := fk_ge h3 hc hv
    rw [dot_radd, dot_rsmul, dot_rsmul, dot_sumrow hu, dot_sumrow hu] at h4
    refine Or.inl ⟨L.toFinset, ?_, ?_⟩
    · intro x hx y hy
      exact h2 x (List.mem_toFinset.1 hx) y (List.mem_toFinset.1 hy)
    · rw [List.sum_toFinset _ h1]
      have h5 : ((List.finRange 16).map c).sum = ∑ x, c x := by
        rw [Fin.sum_univ_def]
      rw [h5] at h4
      have h6 : ((L.map (fun x => c x)).sum) = (L.map c).sum := rfl
      omega
  | mt D lr lz fp =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
      Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    let g : Fin 16 × Fin 16 × (List ℕ × List ℕ) × Fk → Fin 16 × Fin 16 × ℕ :=
      fun d => (d.1, d.2.1, (dot (mk d.2.2.1) (1 :: vals c)).toNat)
    have hload : ∀ (E : List (Fin 16 × Fin 16 × (List ℕ × List ℕ) × Fk)) (x : Fin 16),
        (∀ d ∈ E, 0 ≤ dot (mk d.2.2.1) (1 :: vals c)) →
        dot (rload E x) (1 :: vals c) = (load (E.map g) x : ℕ) := by
      intro E x hE
      induction E with
      | nil => simp [rload, load]
      | cons d E ih =>
        have ih' := ih (fun d hd => hE d (List.mem_cons_of_mem _ hd))
        have hd := Int.toNat_of_nonneg (hE d List.mem_cons_self)
        simp only [rload, load] at ih' ⊢
        simp only [List.foldr_cons, dot_radd, ih', List.map_cons, List.sum_cons, g]
        push_cast
        congr 2 <;> split_ifs <;> simp [hd]
    have hm : ∀ d ∈ D, 0 ≤ dot (mk d.2.2.1) (1 :: vals c) :=
      fun d hd => fk_ge (h1 d hd).2 hc hv
    have hle : ∀ z, load (D.map g) z ≤ c z := by
      intro z
      have := fk_ge (h4 z (List.mem_finRange z)) hc hv
      rw [dot_radd, dot_rsmul, hu, hload D z hm] at this
      omega
    refine Or.inr ⟨D.map g, ?_, ?_, ?_, hle, ?_⟩
    · intro d hd
      obtain ⟨d, hd0, rfl⟩ := List.mem_map.1 hd
      exact (h1 d hd0).1
    · intro d hd z hz1 hz2
      obtain ⟨d, hd0, rfl⟩ := List.mem_map.1 hd
      refine le_antisymm (hle z) ?_
      rcases h2 d hd0 z (List.mem_finRange z) with h | h
      · simp only [g] at hz1 hz2
        simp [hz1, hz2] at h
      · have := fk_ge h hc hv
        rw [dot_radd, dot_rsmul, hu, hload D z hm] at this
        omega
    · intro d hd d' hd'
      obtain ⟨d, hd0, rfl⟩ := List.mem_map.1 hd
      obtain ⟨d', hd'0, rfl⟩ := List.mem_map.1 hd'
      exact h3 d hd0 d' hd'0
    · by_contra hcon
      push Not at hcon
      have h6 := fk_gt h5 hc hv
      have h7 : ∀ (E : List (Fin 16 × Fin 16 × (List ℕ × List ℕ) × Fk)), (∀ d ∈ E, d ∈ D) →
          dot (E.foldr (fun d r => radd (mk d.2.2.1) r) []) (1 :: vals c) ≤ 0 := by
        intro E hE
        induction E with
        | nil => simp
        | cons d E ih =>
          have ih' := ih (fun d hd => hE d (List.mem_cons_of_mem _ hd))
          have := hcon (g d) (List.mem_map.2 ⟨d, hE d List.mem_cons_self, rfl⟩)
          simp only [g] at this
          simp only [List.foldr_cons, dot_radd]
          omega
      have := h7 D (fun _ h => h)
      omega

def T1 : Tree := .sp ([3,9,10],[0])
 (.sp ([],[7])
 (.mt [(2,5,([3],[]),(1,[])),(4,13,([10],[]),(1,[])),(9,12,([9],[]),(1,[]))] [(2,(1,[(7,1),(12,1),(28,1)])),(4,(1,[(6,1)])),(9,(1,[(4,1)]))] [(8,(1,[(3,1)])),(10,(1,[(0,1)]))] (1,[(1,1)]))
 (.sp ([6],[3])
 (.mt [(2,12,([9],[]),(1,[])),(4,13,([10],[]),(1,[])),(5,9,([3],[]),(1,[]))] [(2,(1,[(5,1)])),(4,(1,[(7,1)])),(9,(1,[(0,1)]))] [] (1,[(2,1)]))
 (.sp ([11],[10])
 (.sp ([6],[0])
 (.mt [(5,9,([6],[9]),(1,[(7,1)])),(9,12,([9],[]),(1,[]))] [(5,(1,[(2,1)]))] [(8,(1,[(6,1)])),(13,(1,[(1,1),(6,1)]))] (1,[(0,1)]))
 (.sp ([3,8],[4])
 (.mt [(2,4,([2],[11]),(1,[(7,1)])),(4,14,([11],[]),(1,[])),(5,6,([3],[]),(1,[])),(6,11,([4],[3]),(1,[(15,1)]))] [(2,(1,[(16,1)])),(11,(1,[(0,1)]))] [(9,(1,[(1,1)])),(12,(1,[(8,1)]))] (1,[(3,1),(10,1),(11,1)]))
 (.sp ([2],[7])
 (.mt [(2,5,([3],[]),(1,[])),(2,11,([8],[11]),(1,[(8,1)])),(4,10,([7],[]),(1,[])),(11,14,([11],[]),(1,[]))] [(2,(1,[(1,1),(17,1),(33,1)])),(4,(1,[(0,1)]))] [(13,(1,[(3,1),(8,1)]))] (1,[(4,1),(5,1)]))
 (.mt [(4,10,([2],[]),(1,[])),(5,6,([3],[]),(1,[])),(6,11,([8],[]),(1,[]))] [(6,(1,[(1,1)])),(10,(1,[(0,1)]))] [(9,(1,[(2,1)]))] (1,[(4,1),(14,1)])))))
 (.sp ([8],[10])
 (.mt [(5,9,([6],[9]),(1,[(7,1)])),(9,12,([9],[]),(1,[])),(11,13,([10],[]),(1,[]))] [(5,(1,[(2,1)])),(11,(1,[(0,1)]))] [(8,(1,[(6,1)]))] (1,[(1,1)]))
 (.sp ([6],[7])
 (.mt [(2,11,([8],[]),(1,[])),(8,14,([5],[]),(1,[])),(9,10,([7],[]),(1,[]))] [(2,(1,[(1,1),(10,1),(16,1)])),(9,(1,[(0,1)])),(14,(1,[(7,1)]))] [(12,(1,[(8,1)]))] (1,[(4,1)]))
 (.sp ([6,8],[0])
 (.mt [(9,10,([6],[]),(1,[])),(11,13,([8],[]),(1,[]))] [(10,(1,[(1,1)])),(13,(1,[(2,1)]))] [(8,(1,[(8,1)]))] (1,[(0,1)]))
 (.sp ([2],[7,10])
 (.mt [(2,5,([3],[]),(1,[])),(4,10,([7],[]),(1,[])),(4,13,([10],[]),(1,[]))] [(2,(1,[(17,1),(18,1),(34,1)])),(4,(1,[(0,1)]))] [(11,(1,[(1,1)])),(12,(1,[(10,1)]))] (1,[(2,1),(4,1),(5,1)]))
 (.mt [(4,10,([2],[10]),(1,[(12,1)])),(4,13,([10],[]),(1,[])),(5,6,([3],[]),(1,[]))] [(6,(1,[(17,1)])),(10,(1,[(0,1)]))] [(11,(1,[(1,1)])),(12,(1,[(10,1)]))] (1,[(4,1),(5,1),(12,1)])))))))))
 (.sp ([7],[4])
 (.sp ([2],[1])
 (.mt [(2,4,([1],[]),(1,[])),(6,10,([4],[]),(1,[]))] [(4,(1,[(0,1)])),(10,(1,[(1,1)]))] [(14,(1,[(4,1)]))] (4,[(3,2),(7,2),(8,2),(13,2),(25,1),(26,1)]))
 (.sp ([2,6],[1,11])
 (.mt [(2,4,([2],[]),(1,[])),(2,9,([1],[2]),(1,[(1,1)])),(6,10,([4],[]),(1,[])),(9,14,([11],[]),(1,[]))] [(9,(1,[(0,1)])),(10,(1,[(2,1)]))] [(13,(1,[(3,1)]))] (4,[(1,4),(4,2),(8,4),(9,2),(26,1),(27,1)]))
 (.sp ([7],[2,6])
 (.mt [(4,10,([2],[]),(1,[])),(6,11,([8],[]),(1,[])),(9,10,([6],[]),(1,[]))] [(6,(1,[(4,1),(5,1)])),(10,(1,[(0,1)]))] [(5,(1,[(4,1)])),(8,(1,[(6,1)]))] (4,[(4,2),(12,2),(14,2),(17,1),(24,1),(27,1),(28,1),(31,2)]))
 (.mt [(2,11,([8],[]),(1,[])),(4,10,([7],[6]),(4,[(1,1),(3,2),(4,2),(5,1),(28,1),(32,2)])),(9,10,([6],[]),(1,[]))] [(2,(1,[(2,1),(4,1),(5,1),(31,1)])),(4,(1,[(0,1)]))] [(5,(1,[(4,1)])),(8,(1,[(6,1)]))] (3,[(0,4),(1,3),(3,4),(4,2),(9,1),(10,1),(12,1),(24,1),(28,2)])))))
 (.mt [(2,11,([8],[]),(1,[])),(4,10,([7],[]),(1,[]))] [(2,(1,[(1,1),(2,1),(12,1),(28,1)])),(4,(1,[(0,1),(28,1)]))] [(5,(1,[(1,1)]))] (12,[(1,14),(9,6),(12,6),(14,2),(16,2),(17,1),(21,3),(24,1),(25,9),(28,6)])))

def T2 : Tree := .sp ([],[9])
 (.sp ([5,11],[0])
 (.mt [(4,8,([5],[]),(1,[])),(13,14,([11],[]),(1,[]))] [(4,(1,[(6,1)])),(13,(1,[(7,1)]))] [(12,(1,[(1,1)]))] (1,[(0,1)]))
 (.sp ([5,8],[4,10])
 (.sp ([11],[6])
 (.mt [(2,4,([2],[]),(1,[])),(6,11,([4],[]),(1,[])),(9,14,([6],[]),(1,[]))] [(2,(1,[(11,1)])),(11,(1,[(1,1),(2,1)])),(14,(1,[(0,1)]))] [] (2,[(6,2),(17,1),(23,1)]))
 (.sp ([3,9],[6])
 (.mt [(5,9,([6],[9]),(1,[(4,1)])),(9,12,([9],[]),(1,[])),(11,13,([10],[]),(1,[]))] [(5,(1,[(0,1)])),(11,(1,[(2,1),(3,1)]))] [(8,(1,[(3,1)]))] (1,[(1,1)]))
 (.sp ([3,9,10],[0])
 (.mt [(4,13,([10],[]),(1,[])),(5,9,([3],[]),(1,[])),(9,12,([9],[]),(1,[]))] [(4,(1,[(7,1)])),(9,(1,[(1,1)]))] [(8,(1,[(4,1)]))] (1,[(0,1)]))
 (.sp ([1,11],[2,6])
 (.mt [(2,4,([2],[11]),(1,[(5,1)])),(2,9,([6],[]),(1,[])),(4,14,([11],[]),(1,[])),(6,11,([4],[]),(1,[]))] [(2,(1,[(0,1)])),(11,(1,[(4,1),(5,1)]))] [(12,(1,[(1,1)])),(13,(1,[(1,1)]))] (1,[(2,1),(8,1),(10,1)]))
 (.sp ([7],[4])
 (.mt [(2,4,([2],[]),(1,[])),(2,9,([1],[2]),(1,[(15,1)])),(6,10,([4],[]),(1,[]))] [(9,(1,[(1,1)])),(10,(1,[(0,1)]))] [(13,(1,[(2,1)])),(14,(1,[(6,1)]))] (4,[(6,2),(9,2),(11,4),(15,2),(19,1),(29,1)]))
 (.sp ([5,8],[1,11])
 (.mt [(2,11,([1],[]),(1,[])),(6,10,([7],[]),(1,[])),(8,14,([5],[]),(1,[])),(11,14,([11],[5]),(1,[(7,1)]))] [(6,(1,[(1,1)])),(11,(1,[(0,1)]))] [(12,(1,[(3,1)]))] (6,[(3,4),(13,4),(16,4),(21,2),(24,2),(29,3),(30,1)]))
 (.mt [(2,11,([8],[]),(1,[])),(4,10,([7],[]),(1,[]))] [(2,(1,[(0,1),(7,1)])),(4,(1,[(1,1),(32,1)]))] [(5,(1,[(3,1)]))] (1,[(0,1),(4,1),(6,1),(13,1),(29,1)]))))))))
 (T1)))
 (.sp ([6],[3])
 (.mt [(2,12,([9],[]),(1,[])),(4,13,([10],[]),(1,[])),(5,9,([3],[]),(1,[]))] [(2,(1,[(9,1),(27,1)])),(4,(1,[(3,1)])),(9,(1,[(0,1)]))] [] (1,[(1,1)]))
 (.sp ([],[10])
 (.mt [(2,12,([9],[]),(1,[]))] [(2,(1,[(10,1),(28,1)]))] [(13,(1,[(0,1)]))] (1,[(2,1)]))
 (.sp ([7],[9])
 (.mt [(4,8,([5],[]),(1,[])),(10,12,([9],[]),(1,[]))] [(4,(1,[(8,1)])),(10,(1,[(0,1)]))] [(14,(1,[(9,1)]))] (1,[(3,1)]))
 (.sp ([],[7])
 (.mt [(2,5,([3],[]),(1,[])),(2,12,([9],[]),(1,[])),(4,13,([10],[]),(1,[]))] [(2,(1,[(7,1),(12,1),(28,1)])),(4,(1,[(6,1)]))] [(10,(1,[(0,1)]))] (1,[(2,1),(3,1),(4,1)]))
 (.mt [(2,8,([5],[]),(1,[])),(10,12,([7],[]),(1,[]))] [(2,(1,[(9,1),(12,1)])),(12,(1,[(1,1)]))] [(14,(1,[(10,1)]))] (1,[(0,1)]))))))

def T3 : Tree := .sp ([3,9],[0])
 (.mt [(5,9,([3],[]),(1,[])),(9,12,([9],[]),(1,[]))] [(9,(1,[(1,1),(4,1)]))] [(8,(1,[(4,1)])),(13,(1,[(8,1)]))] (1,[(0,1)]))
 (.sp ([4],[7])
 (.sp ([5,8],[1,11])
 (.mt [(2,8,([5],[]),(1,[])),(2,11,([1],[5]),(1,[(6,1)])),(6,10,([7],[]),(1,[])),(11,14,([11],[]),(1,[]))] [(6,(1,[(1,1)])),(11,(1,[(0,1)]))] [] (1,[(8,1),(12,1)]))
 (.sp ([1],[8])
 (.mt [(2,11,([8],[]),(1,[])),(4,10,([7],[]),(1,[])),(5,14,([3],[]),(1,[]))] [(2,(1,[(0,1)])),(4,(1,[(2,1),(31,1)])),(14,(1,[(3,1)]))] [] (3,[(5,1),(6,2),(7,1),(9,1),(11,1),(13,1),(20,1),(28,2),(31,1)]))
 (.mt [(2,11,([8],[11]),(2,[(2,2),(3,2),(11,2),(15,2),(24,1),(28,1),(31,4)])),(4,10,([7],[]),(1,[])),(11,14,([11],[]),(1,[]))] [(2,(1,[(1,1)])),(4,(1,[(2,1),(31,1)]))] [(5,(1,[(3,1)]))] (1,[(0,1),(9,1)]))))
 (.sp ([2,6],[1,11])
 (.mt [(2,4,([2],[]),(1,[])),(2,9,([1],[2]),(1,[(14,1)])),(6,10,([4],[]),(1,[])),(9,14,([11],[]),(1,[]))] [(9,(1,[(0,1)])),(10,(1,[(1,1)]))] [(13,(1,[(10,1)]))] (1,[(8,1),(9,1),(12,1)]))
 (.sp ([2],[7])
 (.sp ([1,5],[3,8])
 (.mt [(2,5,([3],[5]),(1,[(8,1)])),(2,11,([8],[]),(1,[])),(4,10,([7],[]),(1,[])),(5,8,([5],[]),(1,[]))] [(2,(1,[(0,1)])),(4,(1,[(1,1)]))] [(13,(1,[(12,1)]))] (1,[(3,1),(7,1),(11,1)]))
 (.sp ([2],[1])
 (.mt [(2,4,([1],[]),(1,[])),(4,14,([2],[1]),(1,[(0,1)])),(6,11,([4],[]),(1,[])),(9,14,([6],[]),(1,[]))] [(11,(1,[(1,1),(5,1),(17,1),(33,1)])),(14,(1,[(3,1)]))] [(12,(1,[(5,1)]))] (1,[(6,1),(14,1),(16,1)]))
 (.mt [(2,4,([2],[11]),(2,[(0,2),(2,2),(5,2),(13,2),(23,1),(30,1),(33,2)])),(2,9,([6],[]),(1,[])),(4,14,([11],[]),(1,[])),(6,11,([4],[]),(1,[]))] [(2,(1,[(3,1)])),(11,(1,[(0,1),(1,1),(5,1),(33,1)]))] [(12,(1,[(5,1)])),(13,(1,[(13,1)]))] (1,[(6,1),(14,1),(16,1)]))))
 (.sp ([8],[4])
 (.sp ([11],[2])
 (.mt [(2,9,([6],[]),(1,[])),(4,14,([2],[]),(1,[])),(6,11,([4],[]),(1,[])),(8,13,([10],[]),(1,[]))] [(2,(1,[(17,1),(34,1)])),(8,(1,[(13,1)])),(11,(1,[(1,1)])),(14,(1,[(0,1)]))] [(12,(1,[(5,1)]))] (1,[(7,1),(12,1),(14,1)]))
 (.mt [(2,4,([2],[11]),(1,[(0,1)])),(2,9,([6],[]),(1,[])),(4,14,([11],[]),(1,[])),(6,11,([4],[]),(1,[]))] [(2,(1,[(3,1)])),(11,(1,[(1,1)]))] [(12,(1,[(5,1)])),(13,(1,[(13,1)]))] (1,[(0,1),(7,1),(12,1),(15,1)])))
 (.sp ([2,6],[7])
 (.mt [(2,11,([8],[]),(1,[])),(4,10,([2],[]),(1,[])),(9,10,([7],[2]),(1,[(2,1)]))] [(2,(1,[(1,1),(17,1),(33,1)])),(9,(1,[(0,1)]))] [(5,(1,[(5,1)])),(8,(1,[(9,1)]))] (1,[(1,1),(4,1),(8,2)]))
 (.mt [(4,10,([2],[]),(1,[])),(6,11,([8],[]),(1,[])),(9,10,([6],[]),(1,[]))] [(6,(1,[(1,1)])),(10,(1,[(0,1)]))] [(5,(1,[(5,1)])),(8,(1,[(9,1)]))] (1,[(7,1),(8,1),(14,1)])))))))

def T4 : Tree := .sp ([7],[9])
 (.mt [(4,8,([5],[]),(1,[])),(10,12,([9],[]),(1,[])),(13,14,([11],[]),(1,[]))] [(4,(1,[(5,1)])),(10,(1,[(0,1)])),(13,(1,[(2,1)]))] [] (1,[(1,1),(6,1)]))
 (.sp ([8],[1,11])
 (.mt [(2,11,([1],[]),(1,[])),(6,10,([7],[]),(1,[])),(11,14,([11],[]),(1,[]))] [(6,(1,[(1,1),(29,1)])),(11,(1,[(0,1)]))] [] (4,[(4,2),(7,2),(8,2),(9,2),(14,1),(17,1)]))
 (.sp ([5,8],[1,11])
 (.mt [(2,8,([5],[]),(1,[])),(2,11,([1],[5]),(1,[(7,1),(10,1)])),(6,10,([7],[]),(1,[])),(11,14,([11],[]),(1,[]))] [(6,(1,[(2,1),(30,1)])),(11,(1,[(0,1)]))] [] (4,[(5,2),(8,2),(9,2),(10,2),(15,1),(18,1)]))
 (.sp ([3],[5,11])
 (.mt [(5,8,([5],[]),(1,[])),(5,14,([11],[]),(1,[])),(10,12,([7],[]),(1,[]))] [(5,(1,[(0,1)])),(12,(1,[(3,1)]))] [] (1,[(9,1)]))
 (.sp ([8],[11])
 (.mt [(2,8,([5],[]),(1,[])),(10,12,([7],[]),(1,[])),(11,14,([11],[]),(1,[]))] [(2,(1,[(0,1),(2,1)])),(11,(1,[(0,1)])),(12,(1,[(4,1)]))] [] (1,[(1,1),(7,1)]))
 (.sp ([3],[11])
 (.mt [(2,8,([5],[]),(1,[])),(5,14,([11],[]),(1,[])),(10,12,([7],[]),(1,[]))] [(2,(1,[(10,1),(13,1)])),(5,(1,[(0,1)])),(12,(1,[(5,1)]))] [] (1,[(2,1),(8,1)]))
 (.sp ([3,8],[5,11])
 (.mt [(5,8,([5],[]),(1,[])),(5,14,([11],[8]),(1,[(2,1)])),(10,12,([7],[]),(1,[])),(11,14,([8],[]),(1,[]))] [(5,(1,[(0,1)])),(12,(1,[(6,1)]))] [] (1,[(1,1),(9,1)]))
 (.sp ([5],[4])
 (.mt [(6,8,([4],[]),(1,[])),(9,14,([6],[]),(1,[]))] [(8,(1,[(0,1)])),(14,(1,[(2,1),(10,1)]))] [] (1,[(10,1),(14,1)]))
 (.sp ([8],[4])
 (.mt [(2,4,([2],[]),(1,[])),(6,11,([4],[]),(1,[])),(9,14,([6],[]),(1,[]))] [(2,(1,[(16,1)])),(11,(1,[(0,1)])),(14,(1,[(3,1),(11,1)]))] [] (1,[(11,1),(13,1),(15,1)]))
 (.sp ([5],[3])
 (.mt [(4,10,([7],[]),(1,[])),(5,8,([3],[]),(1,[])),(11,14,([8],[]),(1,[]))] [(4,(1,[(9,1),(35,1)])),(8,(1,[(0,1)])),(14,(1,[(5,1)]))] [] (1,[(12,1)]))
 (.sp ([11],[3,8])
 (.mt [(4,10,([7],[]),(1,[])),(5,14,([3],[]),(1,[])),(11,14,([8],[]),(1,[]))] [(4,(1,[(10,1),(36,1)])),(14,(1,[(0,1)]))] [] (1,[(1,1)]))
 (.mt [(4,10,([7],[]),(1,[])),(5,8,([5],[]),(1,[])),(5,14,([3],[5]),(1,[(1,1)])),(11,14,([8],[]),(1,[]))] [(4,(1,[(10,1),(36,1)])),(14,(1,[(4,1)]))] [] (1,[(0,2),(1,1),(4,1),(5,1)]))))))))))))

def T5 : Tree := .sp ([],[10])
 (.sp ([5],[4])
 (.mt [(2,9,([6],[]),(1,[])),(6,8,([4],[]),(1,[]))] [(2,(1,[(5,1),(22,1)])),(8,(1,[(0,1)]))] [(13,(1,[(1,1)]))] (1,[(4,1)]))
 (.sp ([9],[1])
 (.mt [(2,12,([1],[]),(1,[]))] [(12,(1,[(0,1)]))] [(13,(1,[(2,1)]))] (1,[(3,1),(6,1)]))
 (.sp ([9],[0])
 (.mt [(2,12,([9],[]),(1,[]))] [(2,(1,[(1,1)]))] [(13,(1,[(3,1)]))] (1,[(0,1)]))
 (.sp ([5,9],[0])
 (.mt [(4,8,([5],[]),(1,[])),(9,12,([9],[]),(1,[]))] [(4,(1,[(5,1)])),(9,(1,[(1,1)]))] [(13,(1,[(4,1)]))] (1,[(0,1)]))
 (.sp ([],[8])
 (.sp ([7,10],[2])
 (.mt [(4,10,([2],[10]),(1,[(6,1)])),(4,13,([10],[]),(1,[])),(5,6,([3],[]),(1,[]))] [(6,(1,[(9,1)])),(10,(1,[(0,1)]))] [(11,(1,[(1,1)])),(12,(1,[(2,1)]))] (1,[(7,1)]))
 (.mt [(2,5,([3],[]),(1,[])),(4,10,([7],[]),(1,[])),(4,13,([10],[]),(1,[]))] [(2,(1,[(9,1),(10,1),(26,1)])),(4,(1,[(0,1)]))] [(11,(1,[(1,1)])),(12,(1,[(2,1)]))] (2,[(1,2),(4,2),(8,2),(19,1),(23,1),(26,2)])))
 (.sp ([9],[6])
 (.sp ([3,8],[4])
 (.mt [(2,4,([2],[]),(1,[])),(5,6,([3],[]),(1,[])),(6,11,([4],[3]),(1,[(10,1)]))] [(2,(1,[(11,1)])),(11,(1,[(0,1)]))] [(9,(1,[(1,1),(3,1)]))] (1,[(8,1),(10,1)]))
 (.sp ([2],[7])
 (.mt [(2,5,([3],[]),(1,[])),(2,11,([8],[]),(1,[])),(4,10,([7],[]),(1,[]))] [(2,(1,[(1,1),(12,1),(28,1)])),(4,(1,[(0,1)]))] [(13,(1,[(8,1)]))] (1,[(3,1)]))
 (.mt [(4,10,([2],[]),(1,[])),(5,6,([3],[]),(1,[])),(6,11,([8],[9]),(1,[(4,1)])),(11,12,([9],[]),(1,[]))] [(6,(1,[(1,1)])),(10,(1,[(0,1)]))] [(9,(1,[(2,1),(4,1)]))] (1,[(3,1),(9,1)]))))
 (.sp ([3],[6])
 (.mt [(5,9,([6],[]),(1,[])),(8,13,([10],[]),(1,[]))] [(5,(1,[(0,1)])),(8,(1,[(7,1)]))] [(12,(1,[(3,1)]))] (1,[(1,1)]))
 (T3))))))))
 (.sp ([6],[3])
 (.mt [(2,12,([9],[]),(1,[])),(4,13,([10],[]),(1,[])),(5,9,([3],[]),(1,[]))] [(2,(1,[(5,1),(23,1)])),(4,(1,[(24,1)])),(9,(1,[(0,1)]))] [] (1,[(1,1)]))
 (.sp ([11],[10])
 (.mt [(2,12,([9],[]),(1,[])),(13,14,([10],[]),(1,[]))] [(2,(1,[(6,1),(24,1)])),(14,(1,[(0,1)]))] [] (1,[(2,1)]))
 (.sp ([],[9])
 (.mt [(13,14,([11],[]),(1,[]))] [(13,(1,[(1,1)]))] [(12,(1,[(0,1)]))] (1,[(5,1)]))
 (T4))))

def T6 : Tree := .sp ([],[11])
 (.sp ([5],[2])
 (.mt [(4,8,([2],[]),(1,[])),(6,12,([9],[]),(1,[]))] [(6,(1,[(23,1)])),(8,(1,[(0,1)]))] [(14,(1,[(1,1)]))] (1,[(2,1),(19,1)]))
 (.sp ([9],[4])
 (.mt [(2,4,([2],[]),(1,[])),(6,12,([4],[]),(1,[]))] [(2,(1,[(4,1)])),(12,(1,[(0,1)]))] [(14,(1,[(2,1)]))] (1,[(1,1),(3,1)]))
 (.sp ([3,9],[4])
 (.mt [(2,4,([2],[]),(1,[])),(5,6,([3],[]),(1,[])),(6,12,([4],[3]),(1,[(4,1)]))] [(2,(1,[(5,1)])),(12,(1,[(0,1)]))] [(14,(1,[(3,1)]))] (1,[(2,1),(4,1)]))
 (.sp ([10],[2])
 (.mt [(4,13,([2],[]),(1,[])),(5,6,([3],[]),(1,[])),(6,12,([9],[]),(1,[]))] [(6,(1,[(1,1)])),(13,(1,[(0,1)]))] [(14,(1,[(4,1)]))] (1,[(3,1)]))
 (.sp ([5],[4])
 (.sp ([],[8])
 (.mt [(4,9,([6],[]),(1,[])),(6,8,([4],[]),(1,[]))] [(4,(1,[(25,1)])),(8,(1,[(1,1)]))] [(11,(1,[(0,1)]))] (8,[(0,4),(2,2),(4,2),(7,4),(10,1),(15,1),(17,2)]))
 (.sp ([10],[8])
 (.mt [(4,9,([6],[]),(1,[])),(6,8,([4],[]),(1,[])),(11,13,([8],[]),(1,[]))] [(4,(1,[(26,1)])),(8,(1,[(2,1)])),(13,(1,[(0,1)]))] [] (6,[(1,4),(5,2),(6,2),(8,2),(16,1),(18,1)]))
 (.mt [(2,9,([6],[]),(1,[])),(6,8,([4],[]),(1,[])),(11,13,([10],[]),(1,[]))] [(2,(1,[(9,1),(26,1)])),(8,(1,[(2,1)])),(11,(1,[(0,1)]))] [] (4,[(4,2),(15,1),(16,1)]))))
 (T2))))))
 (.sp ([5],[2])
 (.sp ([],[9])
 (.mt [(4,8,([2],[]),(1,[]))] [(8,(1,[(1,1)]))] [(12,(1,[(0,1)]))] (1,[(3,1),(20,1)]))
 (.sp ([10],[11])
 (.mt [(4,8,([2],[]),(1,[])),(6,12,([9],[]),(1,[])),(13,14,([11],[]),(1,[]))] [(6,(1,[(25,1)])),(8,(1,[(2,1)])),(13,(1,[(0,1)]))] [] (1,[(1,1),(3,1)]))
 (.sp ([8],[10])
 (.mt [(2,9,([6],[]),(1,[])),(6,8,([4],[]),(1,[])),(11,13,([10],[]),(1,[]))] [(2,(1,[(6,1),(23,1)])),(8,(1,[(3,1),(22,1)])),(11,(1,[(0,1)]))] [] (1,[(5,1)]))
 (.mt [(4,9,([6],[]),(1,[])),(6,8,([4],[]),(1,[])),(11,13,([8],[]),(1,[]))] [(4,(1,[(23,1)])),(8,(1,[(3,1),(22,1)])),(13,(1,[(0,1)]))] [] (1,[(5,1)])))))
 (T5))

def T7 : Tree := .sp ([9],[6])
 (.mt [(6,13,([4],[]),(1,[])),(8,11,([5],[]),(1,[])),(9,12,([6],[]),(1,[])),(11,13,([10],[4]),(1,[(6,1)]))] [(11,(1,[(3,1)])),(12,(1,[(0,1)]))] [(2,(1,[(12,1)])),(10,(1,[(10,1)]))] (4,[(5,4),(6,2),(16,1),(27,1)]))
 (.sp ([11],[5,10])
 (.mt [(8,14,([5],[]),(1,[])),(9,12,([9],[]),(1,[])),(13,14,([10],[]),(1,[]))] [(9,(1,[(1,1)])),(14,(1,[(0,1)]))] [(10,(1,[(11,1)]))] (2,[(11,2),(22,1),(27,1)]))
 (.sp ([1,11],[8])
 (.mt [(2,11,([1],[]),(1,[])),(11,14,([8],[1]),(1,[(14,1)]))] [(14,(1,[(0,1)]))] [(10,(1,[(12,1)]))] (1,[(6,1)]))
 (.sp ([1],[9])
 (.mt [(2,12,([9],[]),(1,[])),(4,13,([10],[]),(1,[])),(5,9,([3],[]),(1,[]))] [(2,(1,[(0,1)])),(4,(1,[(35,1)])),(9,(1,[(5,1)]))] [] (2,[(13,2),(21,1),(29,1)]))
 (.sp ([1,7,11],[0])
 (.mt [(2,11,([1],[]),(1,[])),(6,10,([7],[]),(1,[])),(11,14,([11],[]),(1,[]))] [(6,(1,[(14,1)])),(11,(1,[(2,1)]))] [] (1,[(0,1)]))
 (.sp ([1],[5])
 (.sp ([1,6],[3,9])
 (.mt [(2,12,([1],[]),(1,[])),(4,13,([10],[]),(1,[])),(5,9,([3],[]),(1,[])),(9,12,([9],[1]),(1,[(2,1)]))] [(4,(1,[(38,1)])),(9,(1,[(0,1)]))] [(8,(1,[(1,1),(2,1)]))] (6,[(1,2),(3,4),(5,2),(23,1),(33,1)]))
 (.mt [(5,9,([6],[9]),(1,[(6,1)])),(6,13,([4],[]),(1,[])),(9,12,([9],[]),(1,[])),(11,13,([10],[4]),(1,[(12,1)]))] [(5,(1,[(0,1)])),(11,(1,[(17,1)]))] [(2,(1,[(2,1)])),(8,(1,[(1,1),(2,1)]))] (1,[(0,1),(6,1),(8,1)])))
 (.sp ([3],[5,11])
 (.mt [(5,8,([5],[]),(1,[])),(5,14,([11],[]),(1,[]))] [(5,(1,[(0,1)]))] [(10,(1,[(2,1)]))] (1,[(1,1)]))
 (.sp ([1,3,7],[0])
 (.mt [(2,8,([1],[]),(1,[])),(5,8,([3],[11]),(1,[(3,1)])),(5,14,([11],[]),(1,[])),(10,13,([7],[]),(1,[]))] [(8,(1,[(1,1),(3,1)])),(13,(1,[(3,1)]))] [] (1,[(0,1)]))
 (.sp ([10],[2])
 (.mt [(4,13,([2],[]),(1,[])),(6,12,([9],[]),(1,[]))] [(6,(1,[(41,1)])),(13,(1,[(0,1)]))] [(5,(1,[(1,1)])),(14,(1,[(4,1)]))] (1,[(5,1),(21,1)]))
 (.sp ([2],[5,10])
 (.mt [(4,8,([5],[]),(1,[])),(4,13,([10],[]),(1,[])),(9,12,([9],[]),(1,[]))] [(4,(1,[(0,1)])),(9,(1,[(9,1)]))] [(5,(1,[(2,1)]))] (4,[(6,4),(8,2),(30,1),(36,1)]))
 (.mt [(4,8,([2],[10]),(1,[(1,1)])),(4,13,([10],[]),(1,[])),(6,12,([9],[]),(1,[])),(8,14,([11],[]),(1,[]))] [(6,(1,[(42,1)])),(8,(1,[(0,1),(5,1)]))] [(5,(1,[(2,1)])),(10,(1,[(2,1)]))] (1,[(0,1),(1,1),(6,1),(18,1)])))))))))))

def T8 : Tree := .sp ([3],[0])
 (.sp ([5],[3])
 (.mt [(5,8,([3],[]),(1,[]))] [(8,(1,[(0,1)]))] [(10,(1,[(9,1)]))] (1,[(1,1)]))
 (.sp ([11],[3])
 (.mt [(5,14,([3],[]),(1,[]))] [(14,(1,[(0,1)]))] [(10,(1,[(10,1)]))] (1,[(1,1)]))
 (.sp ([],[10])
 (.mt [(5,9,([3],[]),(1,[]))] [(9,(1,[(6,1)]))] [(13,(1,[(0,1)]))] (1,[(1,1)]))
 (.sp ([5],[0])
 (.mt [(2,8,([1],[]),(1,[])),(5,8,([5],[1]),(1,[(14,1)]))] [(5,(1,[(3,1)]))] [(10,(1,[(12,1)]))] (1,[(0,1)]))
 (.sp ([1,7,11],[0])
 (.mt [(2,8,([1],[]),(1,[])),(5,14,([11],[]),(1,[])),(6,10,([7],[]),(1,[]))] [(5,(1,[(3,1)])),(6,(1,[(13,1)])),(8,(1,[(15,1)]))] [] (1,[(0,1)]))
 (.sp ([3,9],[6])
 (.mt [(5,9,([3],[]),(1,[])),(6,13,([10],[]),(1,[])),(9,12,([6],[3]),(1,[(9,1)]))] [(6,(1,[(10,1)])),(12,(1,[(0,1)]))] [(2,(1,[(1,1)])),(8,(1,[(2,1)]))] (1,[(3,1),(6,1),(9,1)]))
 (.mt [(4,13,([10],[]),(1,[])),(5,9,([3],[]),(1,[])),(9,12,([9],[]),(1,[]))] [(4,(1,[(36,1)])),(9,(1,[(0,1)]))] [(8,(1,[(2,1)]))] (1,[(3,1),(6,1),(7,1)]))))))))
 (.sp ([5,10],[2,11])
 (.mt [(4,8,([2],[10]),(1,[(31,1)])),(4,13,([10],[]),(1,[])),(6,12,([9],[]),(1,[])),(8,14,([11],[]),(1,[]))] [(6,(1,[(32,1)])),(8,(1,[(0,1)]))] [(5,(1,[(1,1)])),(10,(1,[(9,1)]))] (1,[(2,1),(12,1)]))
 (.sp ([6],[9])
 (.sp ([2],[5,10])
 (.mt [(4,8,([5],[]),(1,[])),(4,13,([10],[]),(1,[])),(9,12,([9],[]),(1,[]))] [(4,(1,[(0,1)])),(9,(1,[(1,1)]))] [(5,(1,[(3,1)]))] (1,[(4,1)]))
 (.sp ([10],[11])
 (.mt [(4,8,([5],[]),(1,[])),(4,13,([10],[11]),(1,[(0,1)])),(9,12,([9],[]),(1,[])),(13,14,([11],[]),(1,[]))] [(4,(1,[(3,1)])),(9,(1,[(2,1)]))] [(5,(1,[(4,1)]))] (1,[(1,1),(5,1),(15,1)]))
 (.sp ([5],[11])
 (.mt [(4,8,([5],[11]),(1,[(0,1)])),(4,13,([10],[]),(1,[])),(8,14,([11],[]),(1,[])),(9,12,([9],[]),(1,[]))] [(4,(1,[(4,1)])),(9,(1,[(3,1)]))] [(5,(1,[(5,1)])),(10,(1,[(13,1)]))] (1,[(2,1),(6,1),(16,1)]))
 (.mt [(4,8,([2],[10]),(1,[(35,1)])),(4,13,([10],[]),(1,[])),(8,14,([5,10],[2]),(1,[(2,1)])),(9,12,([9],[]),(1,[]))] [(9,(1,[(3,1)])),(14,(1,[(4,1)]))] [(5,(1,[(5,1)])),(10,(1,[(13,1)]))] (1,[(2,1),(6,1),(16,1)])))))
 (.sp ([8],[5])
 (.mt [(6,13,([10],[]),(1,[])),(8,11,([5],[]),(1,[])),(9,12,([6],[]),(1,[]))] [(6,(1,[(7,1)])),(11,(1,[(0,1)])),(12,(1,[(1,1)]))] [(2,(1,[(13,1)])),(10,(1,[(11,1)]))] (2,[(6,2),(11,2),(22,1),(27,1)]))
 (.sp ([4],[5,10])
 (.mt [(6,8,([5],[]),(1,[])),(6,13,([10],[]),(1,[])),(9,12,([6],[]),(1,[]))] [(6,(1,[(0,1)])),(12,(1,[(2,1)]))] [(2,(1,[(14,1)]))] (1,[(1,1),(7,1)]))
 (.mt [(6,8,([4],[10]),(1,[(8,1)])),(6,13,([10],[]),(1,[])),(8,11,([5,10],[4]),(1,[(0,1)])),(9,12,([6],[]),(1,[]))] [(11,(1,[(6,1)])),(12,(1,[(2,1)]))] [(2,(1,[(14,1)])),(10,(1,[(12,1)]))] (1,[(0,1),(1,1),(7,1),(10,1)]))))))

def T9 : Tree := .sp ([1],[5,8])
 (.sp ([9],[6])
 (.mt [(6,8,([5],[]),(1,[])),(6,13,([10],[]),(1,[])),(9,12,([6],[]),(1,[]))] [(6,(1,[(1,1),(5,1),(6,1)])),(12,(1,[(0,1)]))] [(2,(1,[(6,1)]))] (2,[(4,4),(6,2),(15,2),(18,1),(20,1)]))
 (.sp ([3],[6])
 (.mt [(5,9,([6],[]),(1,[])),(6,13,([10],[]),(1,[]))] [(5,(1,[(0,1)])),(6,(1,[(2,1),(6,1),(7,1)]))] [(2,(1,[(7,1)]))] (2,[(1,2),(5,2),(12,1),(21,1)]))
 (.sp ([11],[5,10])
 (.mt [(8,14,([5],[]),(1,[])),(9,12,([9],[]),(1,[])),(13,14,([10],[]),(1,[]))] [(9,(1,[(2,1)])),(14,(1,[(0,1)]))] [(10,(1,[(6,1)]))] (2,[(0,2),(1,2),(3,2),(6,4),(17,1),(22,3),(25,2)]))
 (.sp ([3,9],[6])
 (.mt [(5,9,([6],[9]),(1,[(3,1)])),(6,13,([10],[]),(1,[])),(9,12,([9],[]),(1,[]))] [(5,(1,[(0,1)])),(6,(1,[(4,1),(8,1),(9,1)]))] [(2,(1,[(9,1)])),(8,(1,[(4,1),(9,1)]))] (6,[(1,2),(2,2),(3,2),(7,2),(15,1),(19,1)]))
 (.sp ([],[3])
 (.mt [(4,13,([10],[]),(1,[])),(9,12,([9],[]),(1,[]))] [(4,(1,[(30,1)])),(9,(1,[(4,1)]))] [(5,(1,[(0,1)])),(8,(1,[(5,1),(10,1)]))] (2,[(0,2),(1,2),(5,2),(8,2),(10,2),(16,1),(24,2),(25,1),(27,2)]))
 (.mt [(2,12,([1],[]),(1,[])),(4,13,([10],[]),(1,[])),(5,9,([3],[]),(1,[])),(9,12,([9],[1]),(1,[(10,1)]))] [(4,(1,[(30,1)])),(9,(1,[(1,1)]))] [(8,(1,[(5,1),(10,1)]))] (1,[(0,1)])))))))
 (.sp ([10],[4])
 (.sp ([11],[6])
 (.mt [(2,4,([1],[]),(1,[])),(6,13,([4],[]),(1,[])),(9,14,([6],[]),(1,[]))] [(4,(1,[(7,1)])),(13,(1,[(1,1)])),(14,(1,[(0,1)]))] [] (2,[(5,2),(16,1),(19,1)]))
 (.sp ([5],[8])
 (.mt [(4,9,([6],[]),(1,[])),(6,13,([4],[]),(1,[])),(8,11,([8],[]),(1,[]))] [(4,(1,[(26,1)])),(8,(1,[(0,1)])),(13,(1,[(2,1)]))] [(2,(1,[(8,1)])),(10,(1,[(6,1)]))] (6,[(1,8),(4,2),(7,2),(10,1),(23,1)]))
 (.sp ([5,10],[4,8])
 (.mt [(4,9,([6],[]),(1,[])),(6,13,([4],[]),(1,[])),(8,11,([4,8],[10]),(1,[(8,1)])),(11,13,([10],[4]),(1,[(3,1)]))] [(4,(1,[(27,1)])),(8,(1,[(0,1)]))] [(2,(1,[(9,1)])),(10,(1,[(7,1)]))] (4,[(1,2),(2,4),(8,2),(13,1),(24,1)]))
 (.sp ([3],[6])
 (.mt [(5,9,([6],[]),(1,[])),(6,13,([4],[]),(1,[])),(11,13,([10],[4]),(1,[(4,1)]))] [(5,(1,[(0,1)])),(11,(1,[(9,1)]))] [(2,(1,[(10,1)]))] (1,[(3,1)]))
 (.sp ([1,11],[3,8])
 (.mt [(2,11,([1],[]),(1,[])),(5,14,([3],[]),(1,[])),(11,14,([8],[1]),(1,[(11,1)]))] [(14,(1,[(0,1)]))] [(10,(1,[(9,1)]))] (2,[(3,1),(6,1)]))
 (T7))))))
 (.sp ([3],[6])
 (.mt [(5,9,([6],[]),(1,[])),(6,13,([10],[]),(1,[]))] [(5,(1,[(0,1)])),(6,(1,[(1,1)]))] [(2,(1,[(7,1)]))] (2,[(5,2),(16,1),(17,1)]))
 (.sp ([5,10],[4,8])
 (.mt [(4,9,([6],[]),(1,[])),(6,8,([4],[10]),(1,[(2,1)])),(6,13,([10],[]),(1,[])),(8,11,([8],[]),(1,[]))] [(4,(1,[(26,1)])),(8,(1,[(0,1)]))] [(2,(1,[(8,1)])),(10,(1,[(6,1)]))] (2,[(1,2),(2,1),(3,1),(4,1)]))
 (.sp ([1],[9])
 (.mt [(2,12,([9],[]),(1,[])),(4,13,([10],[]),(1,[])),(5,9,([3],[]),(1,[]))] [(2,(1,[(0,1)])),(4,(1,[(29,1)])),(9,(1,[(2,1)]))] [] (2,[(7,2),(15,1),(23,1)]))
 (T8)))))

def T10 : Tree := .sp ([],[3])
 (.sp ([4,9],[7])
 (.mt [(5,14,([3],[]),(1,[])),(6,10,([7],[9]),(1,[(12,1),(37,1)])),(10,12,([9],[]),(1,[])),(11,14,([11],[3]),(1,[(1,1)]))] [(6,(1,[(0,1)])),(11,(1,[(2,1)]))] [(2,(1,[(6,1)])),(8,(1,[(5,1)]))] (1,[(10,1),(12,1),(13,1)]))
 (.sp ([2],[11])
 (.mt [(4,14,([11],[]),(1,[])),(6,10,([4],[]),(1,[])),(10,12,([9],[]),(1,[]))] [(4,(1,[(0,1)])),(10,(1,[(1,1)]))] [(2,(1,[(7,1)])),(8,(1,[(6,1)]))] (1,[(5,1),(11,1),(14,1)]))
 (.mt [(4,14,([2],[]),(1,[])),(6,11,([4],[]),(1,[])),(11,12,([9],[]),(1,[]))] [(11,(1,[(0,1),(1,1),(2,1),(3,1),(4,1)])),(14,(1,[(0,1)]))] [(9,(1,[(7,1)]))] (2,[(5,2),(14,2),(20,1),(24,1)]))))
 (.sp ([],[8])
 (.sp ([4,9],[7])
 (.mt [(5,14,([11],[]),(1,[])),(6,10,([7],[9]),(1,[(13,1),(38,1)])),(10,12,([9],[]),(1,[]))] [(5,(1,[(1,1),(3,1)])),(6,(1,[(0,1)]))] [(2,(1,[(7,1)])),(8,(1,[(6,1)]))] (1,[(9,1),(11,1),(13,1)]))
 (.sp ([2],[11])
 (.mt [(4,14,([11],[]),(1,[])),(6,10,([4],[]),(1,[])),(10,12,([9],[]),(1,[]))] [(4,(1,[(0,1)])),(10,(1,[(1,1)]))] [(2,(1,[(8,1)])),(8,(1,[(7,1)]))] (1,[(6,1),(11,1),(13,1)]))
 (.mt [(4,14,([2],[]),(1,[])),(5,6,([4],[]),(1,[])),(5,12,([9],[8]),(1,[(2,1)])),(11,12,([8],[]),(1,[]))] [(5,(1,[(0,1),(1,1),(4,1),(5,1)])),(14,(1,[(0,1)]))] [(13,(1,[(8,1)]))] (2,[(6,2),(15,2),(21,1),(25,1)]))))
 (.sp ([4,9],[7])
 (.sp ([11],[8])
 (.mt [(5,14,([11],[8]),(1,[(0,1)])),(6,10,([4],[]),(1,[])),(10,12,([7],[4]),(1,[(14,1)])),(11,14,([8],[]),(1,[]))] [(5,(1,[(4,1)])),(12,(1,[(1,1)]))] [(2,(1,[(8,1)])),(8,(1,[(7,1)]))] (1,[(10,1),(13,1),(14,1)]))
 (.mt [(6,10,([7],[9]),(1,[(14,1),(39,1)])),(10,12,([9],[]),(1,[])),(11,14,([11],[]),(1,[]))] [(6,(1,[(1,1)])),(11,(1,[(0,1)]))] [(2,(1,[(8,1)])),(8,(1,[(7,1)]))] (1,[(10,1),(13,1),(14,1)])))
 (.sp ([2],[11])
 (.mt [(4,14,([11],[]),(1,[])),(6,10,([4],[]),(1,[])),(10,12,([9],[]),(1,[]))] [(4,(1,[(0,1)])),(10,(1,[(1,1)]))] [(2,(1,[(8,1)])),(8,(1,[(7,1)]))] (1,[(6,1),(11,1),(13,1)]))
 (.sp ([8],[4,9])
 (.mt [(4,14,([2],[]),(1,[])),(6,11,([4],[]),(1,[])),(11,12,([9],[]),(1,[]))] [(11,(1,[(0,1)])),(14,(1,[(1,1)]))] [(9,(1,[(9,1)]))] (1,[(7,1),(16,1),(20,1)]))
 (.sp ([4],[3])
 (.mt [(4,14,([2],[]),(1,[])),(5,6,([3],[]),(1,[])),(6,11,([4],[3]),(1,[(0,1)])),(11,12,([9],[]),(1,[]))] [(11,(1,[(2,1),(3,1),(6,1),(7,1)])),(14,(1,[(2,1)]))] [(9,(1,[(10,1)]))] (2,[(8,2),(17,2),(23,1),(27,1)]))
 (.sp ([4],[8])
 (.mt [(4,14,([2],[]),(1,[])),(5,6,([4],[8]),(1,[(0,1)])),(5,12,([9],[]),(1,[])),(6,11,([8],[]),(1,[]))] [(5,(1,[(3,1),(4,1),(7,1),(8,1)])),(14,(1,[(3,1)]))] [(9,(1,[(11,1)])),(13,(1,[(10,1)]))] (2,[(9,2),(13,2),(24,1),(28,1)]))
 (.mt [(4,14,([2],[]),(1,[])),(5,6,([4],[]),(1,[])),(11,12,([9],[]),(1,[]))] [(5,(1,[(1,1)])),(11,(1,[(0,1),(42,1)])),(14,(1,[(3,1)]))] [] (1,[(0,1),(2,1),(13,1),(22,1)]))))))))

def T11 : Tree := .sp ([11],[2])
 (.sp ([8],[4,9])
 (.mt [(4,14,([2],[]),(1,[])),(6,11,([4],[]),(1,[])),(11,12,([9],[]),(1,[]))] [(11,(1,[(0,1)])),(14,(1,[(1,1)]))] [(9,(1,[(9,1)]))] (2,[(7,2),(16,2),(22,1),(26,1)]))
 (.sp ([3],[4,9])
 (.mt [(4,14,([2],[]),(1,[])),(5,6,([4],[]),(1,[])),(5,12,([9],[]),(1,[]))] [(5,(1,[(0,1)])),(14,(1,[(2,1)]))] [(13,(1,[(10,1)]))] (2,[(8,2),(17,2),(23,1),(27,1)]))
 (.sp ([3,8],[4,9])
 (.sp ([8],[9])
 (.mt [(4,14,([2],[]),(1,[])),(5,6,([4,9],[8]),(1,[(3,1)])),(6,11,([8],[9]),(1,[(0,1)])),(11,12,([9],[]),(1,[]))] [(5,(1,[(1,1)])),(14,(1,[(4,1)]))] [(9,(1,[(12,1)]))] (2,[(10,2),(19,2),(25,1),(29,1)]))
 (.mt [(4,14,([2],[]),(1,[])),(5,6,([4],[]),(1,[])),(5,12,([3],[4]),(1,[(0,1),(1,1)])),(11,12,([4,9],[3]),(1,[(2,1)]))] [(11,(1,[(1,1)])),(14,(1,[(4,1)]))] [(13,(1,[(11,1)]))] (1,[(0,1),(5,1),(14,1),(23,1)])))
 (.sp ([4],[8])
 (.mt [(4,10,([2],[]),(1,[])),(5,6,([4],[8]),(1,[(0,1)])),(5,12,([3,8],[4]),(1,[(7,1)])),(6,11,([8],[]),(1,[]))] [(10,(1,[(9,1)])),(12,(1,[(1,1)]))] [(9,(1,[(12,1)])),(13,(1,[(11,1)]))] (1,[(1,1),(7,1),(8,1),(23,1)]))
 (.mt [(4,10,([2],[]),(1,[])),(5,6,([3],[]),(1,[])),(6,11,([4],[3]),(1,[(0,1),(1,1),(43,1)])),(11,12,([3,8],[4]),(1,[(7,1)]))] [(10,(1,[(9,1)])),(12,(1,[(1,1)]))] [(9,(1,[(12,1)]))] (1,[(0,1),(1,1),(6,1),(8,1),(23,1)]))))))
 (.sp ([7],[4,9])
 (.mt [(4,14,([11],[]),(1,[])),(6,10,([4],[]),(1,[])),(10,12,([9],[]),(1,[]))] [(4,(1,[(1,1)])),(10,(1,[(0,1)]))] [(2,(1,[(9,1)])),(8,(1,[(8,1)]))] (1,[(7,1),(14,1),(16,1)]))
 (.sp ([8],[11])
 (.mt [(6,10,([7],[9]),(1,[(16,1),(41,1)])),(10,12,([9],[]),(1,[])),(11,14,([11],[]),(1,[]))] [(6,(1,[(1,1)])),(11,(1,[(0,1)]))] [(2,(1,[(10,1)])),(8,(1,[(9,1)]))] (2,[(1,1),(5,1),(7,2),(12,1),(14,1),(21,1),(29,1)]))
 (.sp ([3],[11])
 (.mt [(5,14,([11],[]),(1,[])),(6,10,([7],[9]),(1,[(17,1),(42,1)])),(10,12,([9],[]),(1,[]))] [(5,(1,[(0,1)])),(6,(1,[(2,1)]))] [(2,(1,[(11,1)])),(8,(1,[(10,1)]))] (1,[(1,2),(3,1),(4,2),(8,1)]))
 (.sp ([3,8],[11])
 (.mt [(5,14,([11],[8]),(1,[(2,1)])),(6,10,([7],[9]),(1,[(9,1),(41,1)])),(10,12,([9],[]),(1,[])),(11,14,([8],[]),(1,[]))] [(5,(1,[(0,1)])),(6,(1,[(3,1)]))] [(2,(1,[(12,1)])),(8,(1,[(11,1)]))] (3,[(1,4),(2,4),(3,2),(4,5),(7,2),(8,2),(9,5)]))
 (.sp ([4],[8])
 (.mt [(4,10,([2],[]),(1,[])),(5,6,([4],[8]),(1,[(0,1)])),(5,12,([3,8],[4]),(1,[(8,1)])),(6,11,([8],[]),(1,[]))] [(10,(1,[(10,1)])),(12,(1,[(1,1),(4,1),(5,1),(10,1)]))] [(9,(1,[(13,1)])),(13,(1,[(13,1)]))] (1,[(1,3),(4,2),(5,3),(8,2),(9,2),(10,2)]))
 (.mt [(4,10,([2],[]),(1,[])),(5,12,([3],[]),(1,[])),(6,11,([3,8],[9]),(1,[(9,1)])),(11,12,([9],[3]),(1,[(0,1),(1,1),(4,1),(5,1),(10,1)]))] [(6,(1,[(1,1),(4,1),(5,1),(10,1)])),(10,(1,[(10,1)]))] [(9,(1,[(13,1)])),(13,(1,[(13,1)]))] (1,[(0,2),(1,3),(4,2),(5,3),(7,2),(9,2),(10,2)])))))))

def T12 : Tree := .sp ([2],[7])
 (.sp ([1,11],[3,8])
 (.mt [(2,5,([1],[]),(1,[])),(4,10,([7],[]),(1,[])),(5,14,([3],[1]),(1,[(4,1)])),(11,14,([8],[]),(1,[]))] [(4,(1,[(1,1)])),(14,(1,[(0,1)]))] [(13,(1,[(3,1)]))] (2,[(6,2),(10,2),(17,1),(28,1)]))
 (T10))
 (.sp ([9],[3,8])
 (.mt [(4,10,([2],[]),(1,[])),(5,12,([3],[]),(1,[])),(11,12,([8],[]),(1,[]))] [(10,(1,[(1,1)])),(12,(1,[(0,1)]))] [(13,(1,[(3,1)]))] (2,[(6,2),(17,1),(28,1),(31,2)]))
 (.sp ([4],[3,8])
 (.mt [(4,10,([2],[]),(1,[])),(5,6,([3],[]),(1,[])),(6,11,([8],[]),(1,[]))] [(6,(1,[(0,1)])),(10,(1,[(2,1)]))] [(9,(1,[(5,1)]))] (1,[(1,1),(3,1),(16,1)]))
 (.sp ([6],[3])
 (.sp ([4,9],[3,8])
 (.mt [(4,10,([2],[]),(1,[])),(5,12,([3],[]),(1,[])),(6,11,([4],[]),(1,[])),(11,12,([8],[4]),(1,[(1,1),(2,1),(7,1)]))] [(10,(1,[(4,1)])),(12,(1,[(0,1)]))] [(9,(1,[(7,1)])),(13,(1,[(7,1)]))] (1,[(2,1),(9,1),(18,1)]))
 (.sp ([11],[2])
 (.mt [(4,14,([2],[]),(1,[])),(5,12,([3],[]),(1,[])),(6,11,([4],[]),(1,[])),(11,12,([9],[3]),(1,[(2,1),(8,1)]))] [(11,(1,[(1,1)])),(14,(1,[(0,1)]))] [(9,(1,[(8,1)])),(13,(1,[(8,1)]))] (2,[(6,2),(15,2),(21,1),(25,1)]))
 (.sp ([7],[4,9])
 (.mt [(4,14,([11],[]),(1,[])),(6,10,([4],[]),(1,[])),(10,12,([9],[]),(1,[]))] [(4,(1,[(1,1)])),(10,(1,[(0,1)]))] [(2,(1,[(9,1)])),(8,(1,[(8,1)]))] (1,[(7,1),(14,1),(16,1)]))
 (.mt [(6,10,([7],[9]),(1,[(15,1),(40,1)])),(10,12,([9],[]),(1,[])),(11,14,([11],[]),(1,[]))] [(6,(1,[(0,1)])),(11,(1,[(0,1),(1,1),(2,1),(3,1),(6,1),(9,1)]))] [(2,(1,[(9,1)])),(8,(1,[(8,1)]))] (2,[(0,2),(2,1),(6,2),(11,1),(13,1),(15,1),(20,1),(28,1)])))))
 (.sp ([10],[8])
 (.sp ([4,9],[3,8])
 (.mt [(4,10,([2],[]),(1,[])),(5,6,([4],[]),(1,[])),(5,12,([3],[4]),(1,[(1,1),(3,1),(8,1)])),(11,12,([8],[]),(1,[]))] [(10,(1,[(5,1)])),(12,(1,[(0,1)]))] [(13,(1,[(8,1)]))] (1,[(3,1),(15,1),(19,1)]))
 (.sp ([11],[2])
 (.mt [(4,14,([2],[]),(1,[])),(5,6,([4],[]),(1,[])),(5,12,([9],[]),(1,[]))] [(5,(1,[(1,1),(2,1),(9,1)])),(14,(1,[(0,1)]))] [(13,(1,[(9,1)]))] (2,[(7,2),(16,2),(22,1),(26,1)]))
 (.sp ([7],[4,9])
 (.mt [(4,14,([11],[]),(1,[])),(6,10,([4],[]),(1,[])),(10,12,([9],[]),(1,[]))] [(4,(1,[(1,1)])),(10,(1,[(0,1)]))] [(2,(1,[(10,1)])),(8,(1,[(9,1)]))] (1,[(8,1),(14,1),(17,1)]))
 (.mt [(5,14,([11],[8]),(1,[(3,1),(9,1)])),(6,10,([4],[]),(1,[])),(10,12,([7],[4]),(1,[(16,1)])),(11,14,([8],[]),(1,[]))] [(5,(1,[(0,1),(1,1),(2,1),(7,1)])),(12,(1,[(0,1)]))] [(2,(1,[(10,1)])),(8,(1,[(9,1)]))] (2,[(0,2),(2,1),(7,2),(12,1),(14,1),(16,1),(21,1),(29,1)])))))
 (T11)))))

def T13 : Tree := .sp ([3],[6])
 (.sp ([1,6,10],[0])
 (.mt [(2,12,([1],[]),(1,[])),(5,9,([6],[]),(1,[])),(6,13,([10],[]),(1,[]))] [(5,(1,[(1,1)])),(6,(1,[(7,1)])),(12,(1,[(10,1)]))] [] (1,[(0,1)]))
 (.sp ([5,10],[0])
 (.mt [(6,8,([5],[]),(1,[])),(6,13,([10],[]),(1,[]))] [(6,(1,[(3,1)]))] [(2,(1,[(1,1)])),(9,(1,[(1,1)]))] (1,[(0,1)]))
 (.sp ([6],[9])
 (.sp ([2,6],[11])
 (.mt [(4,14,([11],[6]),(1,[(3,1)])),(6,10,([4],[]),(1,[])),(9,14,([6],[]),(1,[]))] [(4,(1,[(0,1)])),(10,(1,[(9,1)]))] [(2,(1,[(3,1)])),(12,(1,[(1,1),(3,1)]))] (1,[(6,1),(7,1)]))
 (.sp ([3],[4,9])
 (.mt [(4,14,([2],[]),(1,[])),(5,6,([4],[]),(1,[])),(5,12,([9],[]),(1,[]))] [(5,(1,[(0,1)])),(14,(1,[(1,1)]))] [(13,(1,[(3,1)]))] (1,[(6,1),(15,1)]))
 (.sp ([8],[4])
 (.mt [(2,4,([1],[]),(1,[])),(4,14,([2],[1]),(1,[(5,1)])),(6,11,([4],[]),(1,[])),(9,14,([6],[]),(1,[]))] [(11,(1,[(0,1)])),(14,(1,[(2,1)]))] [(12,(1,[(3,1),(5,1)]))] (2,[(7,2),(18,1),(22,1)]))
 (.sp ([3,8],[4])
 (.mt [(4,14,([2],[]),(1,[])),(5,6,([4],[8]),(1,[(1,1)])),(6,11,([8],[]),(1,[]))] [(5,(1,[(0,1)])),(14,(1,[(3,1)]))] [(9,(1,[(6,1)])),(12,(1,[(4,1),(6,1)]))] (1,[(13,1),(17,1)]))
 (.sp ([2],[7])
 (.mt [(4,10,([7],[]),(1,[])),(5,14,([3],[]),(1,[])),(11,14,([8],[]),(1,[]))] [(4,(1,[(0,1)])),(14,(1,[(1,1),(4,1),(34,1)]))] [] (2,[(9,2),(13,2),(20,1),(31,1)]))
 (.mt [(4,10,([2],[]),(1,[])),(5,6,([3],[]),(1,[])),(6,11,([8],[]),(1,[]))] [(6,(1,[(1,1)])),(10,(1,[(0,1)]))] [(9,(1,[(7,1)]))] (1,[(18,1)])))))))
 (T12))))
 (.sp ([10],[11])
 (.mt [(4,8,([5],[]),(1,[])),(10,12,([9],[]),(1,[])),(13,14,([11],[]),(1,[]))] [(4,(1,[(2,1),(27,1)])),(10,(1,[(6,1),(31,1)])),(13,(1,[(0,1)]))] [] (1,[(1,1),(4,1)]))
 (.sp ([3,10],[0])
 (.mt [(5,9,([3],[]),(1,[])),(10,13,([10],[]),(1,[]))] [(9,(1,[(2,1)])),(10,(1,[(3,1),(7,1)]))] [(2,(1,[(11,1)]))] (1,[(0,1)]))
 (.sp ([9],[6])
 (.mt [(6,8,([5],[]),(1,[])),(6,13,([10],[]),(1,[])),(9,12,([6],[]),(1,[]))] [(6,(1,[(4,1)])),(12,(1,[(0,1)]))] [(2,(1,[(12,1)]))] (1,[(3,1)]))
 (.sp ([5,9],[0])
 (.mt [(4,8,([5],[]),(1,[])),(9,12,([9],[]),(1,[]))] [(4,(1,[(6,1),(30,1)])),(9,(1,[(1,1)]))] [(13,(1,[(2,1)]))] (1,[(0,1)]))
 (.sp ([2],[11])
 (.mt [(4,14,([11],[]),(1,[])),(6,10,([4],[]),(1,[]))] [(4,(1,[(0,1)])),(10,(1,[(10,1)]))] [(2,(1,[(14,1)])),(12,(1,[(1,1)]))] (1,[(5,1),(7,1),(8,1)]))
 (.sp ([2,6],[11])
 (.mt [(4,14,([11],[6]),(1,[(9,1)])),(6,10,([4],[]),(1,[])),(9,14,([6],[]),(1,[]))] [(4,(1,[(0,1)])),(10,(1,[(11,1)]))] [(2,(1,[(15,1)])),(12,(1,[(2,1)]))] (1,[(1,1),(8,1),(16,1)]))
 (.sp ([8],[4])
 (.mt [(2,4,([1],[]),(1,[])),(4,14,([2],[1]),(1,[(16,1)])),(6,11,([4],[]),(1,[])),(9,14,([6],[]),(1,[]))] [(11,(1,[(0,1)])),(14,(1,[(1,1)]))] [(12,(1,[(3,1)]))] (1,[(4,1),(8,1),(17,1)]))
 (.sp ([2],[7])
 (.mt [(4,10,([7],[]),(1,[])),(11,14,([8],[]),(1,[]))] [(4,(1,[(0,1)])),(14,(1,[(1,1),(3,1),(34,1)]))] [(5,(1,[(6,1)]))] (3,[(2,1),(5,1),(8,1),(9,1),(13,2),(18,2),(31,1)]))
 (.sp ([2,6],[7])
 (.mt [(4,10,([7],[6]),(1,[(1,1),(36,1)])),(9,10,([6],[]),(1,[])),(11,14,([8],[]),(1,[]))] [(4,(1,[(0,1)])),(14,(1,[(2,1),(4,1),(35,1)]))] [(5,(1,[(7,1)])),(8,(1,[(5,1)]))] (3,[(3,1),(6,1),(9,1),(10,1),(14,2),(19,2),(32,1)]))
 (.mt [(4,10,([2],[]),(1,[])),(6,11,([8],[]),(1,[])),(9,10,([6],[]),(1,[]))] [(6,(1,[(2,1)])),(10,(1,[(0,1)]))] [(5,(1,[(7,1)])),(8,(1,[(5,1)]))] (1,[(6,1),(19,1)])))))))))))

def T14 : Tree := .sp ([10],[4])
 (.sp ([11],[6])
 (.mt [(2,4,([1],[]),(1,[])),(6,13,([4],[]),(1,[])),(9,14,([6],[]),(1,[]))] [(4,(1,[(4,1)])),(13,(1,[(1,1)])),(14,(1,[(0,1)]))] [] (4,[(11,1),(12,1),(25,2)]))
 (.sp ([3],[6])
 (.mt [(5,9,([6],[]),(1,[])),(6,13,([4],[]),(1,[])),(11,13,([10],[4]),(1,[(2,1)]))] [(5,(1,[(0,1)])),(11,(1,[(4,1)]))] [(2,(1,[(5,1)]))] (1,[(1,1)]))
 (.sp ([1],[9])
 (.mt [(2,12,([9],[]),(1,[])),(4,13,([10],[]),(1,[])),(5,9,([3],[]),(1,[]))] [(2,(1,[(0,1)])),(4,(1,[(26,1)])),(9,(1,[(1,1)]))] [] (4,[(3,2),(13,1),(21,1)]))
 (.sp ([7],[10])
 (.mt [(5,9,([3],[]),(1,[])),(10,13,([10],[]),(1,[]))] [(9,(1,[(2,1)])),(10,(1,[(0,1)]))] [(2,(1,[(7,1)]))] (1,[(1,1),(4,1),(28,1)]))
 (.sp ([],[3])
 (.mt [(10,13,([7],[]),(1,[]))] [(13,(1,[(1,1)]))] [(2,(1,[(8,1)])),(5,(1,[(0,1)]))] (1,[(6,1)]))
 (.sp ([5],[1,3])
 (.mt [(2,8,([1],[]),(1,[])),(5,8,([3],[]),(1,[])),(10,13,([7],[]),(1,[]))] [(8,(1,[(0,1)])),(13,(1,[(2,1)]))] [] (1,[(1,1),(7,1)]))
 (.sp ([11],[3])
 (.mt [(2,11,([1],[]),(1,[])),(5,14,([3],[]),(1,[])),(10,13,([7],[]),(1,[]))] [(11,(1,[(10,1)])),(13,(1,[(3,1)])),(14,(1,[(0,1)]))] [] (1,[(1,1),(8,1)]))
 (.sp ([5,11],[3])
 (.mt [(5,8,([3],[11]),(1,[(1,1)])),(5,14,([11],[]),(1,[])),(10,13,([7],[]),(1,[]))] [(8,(1,[(0,1)])),(13,(1,[(4,1)]))] [(2,(1,[(11,1)]))] (1,[(1,1),(9,1)]))
 (.sp ([4],[7])
 (.mt [(2,8,([1],[]),(1,[])),(5,14,([11],[]),(1,[])),(6,10,([7],[]),(1,[]))] [(5,(1,[(2,1)])),(6,(1,[(0,1)])),(8,(1,[(12,1)]))] [] (1,[(10,1)]))
 (.mt [(2,4,([1],[]),(1,[])),(6,10,([4],[]),(1,[])),(9,14,([11],[]),(1,[]))] [(4,(1,[(12,1)])),(9,(1,[(8,1)])),(10,(1,[(0,1)]))] [] (1,[(6,1),(33,1)])))))))))))
 (.sp ([4],[7])
 (.sp ([8],[11])
 (.mt [(2,8,([1],[]),(1,[])),(6,10,([7],[]),(1,[])),(11,14,([11],[]),(1,[]))] [(6,(1,[(1,1)])),(8,(1,[(5,1)])),(11,(1,[(0,1)]))] [] (1,[(3,1)]))
 (.sp ([3],[11])
 (.mt [(2,11,([1],[]),(1,[])),(5,14,([11],[]),(1,[])),(6,10,([7],[]),(1,[]))] [(5,(1,[(0,1)])),(6,(1,[(2,1)])),(11,(1,[(6,1)]))] [] (1,[(1,1),(4,1)]))
 (.sp ([1,11],[3,8])
 (.mt [(2,11,([1],[]),(1,[])),(4,10,([7],[]),(1,[])),(5,14,([3],[]),(1,[])),(11,14,([8],[1]),(1,[(7,1)]))] [(4,(1,[(3,1),(24,1)])),(14,(1,[(0,1)]))] [] (1,[(5,1)]))
 (.mt [(2,11,([1],[]),(1,[])),(5,14,([3],[]),(1,[])),(6,10,([7],[]),(1,[])),(11,14,([11],[3]),(1,[(1,1)]))] [(6,(1,[(3,1)])),(11,(1,[(0,1)]))] [] (1,[(0,1),(1,1),(2,1),(5,1)])))))
 (.sp ([],[11])
 (.mt [(6,10,([4],[]),(1,[]))] [(10,(1,[(1,1)]))] [(2,(1,[(5,1)])),(14,(1,[(0,1)]))] (1,[(2,1)]))
 (.sp ([6],[11])
 (.mt [(6,10,([4],[]),(1,[])),(9,14,([11],[]),(1,[]))] [(9,(1,[(0,1)])),(10,(1,[(2,1)]))] [(2,(1,[(6,1)]))] (1,[(1,1),(3,1)]))
 (.sp ([5],[4])
 (.mt [(6,8,([4],[]),(1,[])),(9,14,([6],[]),(1,[]))] [(8,(1,[(0,1)])),(14,(1,[(1,1)]))] [] (1,[(4,1)]))
 (.sp ([5,10],[4])
 (.mt [(6,8,([4],[10]),(1,[(5,1)])),(6,13,([10],[]),(1,[])),(9,14,([6],[]),(1,[]))] [(8,(1,[(0,1)])),(14,(1,[(2,1)]))] [(2,(1,[(8,1)]))] (1,[(5,1)]))
 (T13))))))

def T15 : Tree := .sp ([9],[4])
 (.sp ([6],[2])
 (.mt [(2,14,([11],[]),(1,[])),(4,9,([2],[]),(1,[])),(6,12,([4],[]),(1,[]))] [(2,(1,[(3,1)])),(9,(1,[(0,1)])),(12,(1,[(1,1)]))] [(10,(1,[(3,1)])),(11,(1,[(8,1)]))] (4,[(9,4),(12,2),(17,4),(18,1),(24,1)]))
 (.sp ([1,6],[2])
 (.mt [(2,4,([2],[6]),(1,[(1,1)])),(4,9,([6],[]),(1,[])),(6,12,([4],[]),(1,[]))] [(2,(1,[(0,1)])),(12,(1,[(2,1)]))] [(11,(1,[(9,1)])),(14,(1,[(4,1)]))] (1,[(14,1),(16,1),(18,1)]))
 (.sp ([10],[4])
 (.mt [(2,4,([1],[]),(1,[])),(4,9,([6],[]),(1,[])),(6,13,([4],[]),(1,[]))] [(4,(1,[(1,1)])),(13,(1,[(0,1)]))] [(11,(1,[(10,1)]))] (1,[(17,1),(18,1)]))
 (.sp ([3],[1,6])
 (.mt [(2,5,([1],[]),(1,[])),(5,9,([6],[]),(1,[])),(6,13,([10],[]),(1,[]))] [(5,(1,[(0,1)])),(6,(1,[(1,1)]))] [(10,(1,[(6,1)]))] (6,[(6,2),(16,4),(28,2),(33,1),(34,1)]))
 (.sp ([1],[3])
 (.mt [(2,5,([3],[]),(1,[])),(2,12,([1],[3]),(1,[(0,1)])),(6,13,([10],[]),(1,[])),(9,12,([6],[]),(1,[]))] [(6,(1,[(2,1)])),(12,(1,[(6,1)]))] [(8,(1,[(15,1)])),(10,(1,[(7,1)]))] (4,[(1,2),(13,2),(23,1),(30,1)]))
 (.sp ([9],[1,6])
 (.mt [(2,12,([1],[]),(1,[])),(6,13,([10],[]),(1,[])),(9,12,([6],[]),(1,[]))] [(6,(1,[(3,1)])),(12,(1,[(0,1)]))] [(8,(1,[(16,1)]))] (1,[(1,1),(2,1),(21,1)]))
 (.sp ([6],[3])
 (.mt [(2,5,([1],[]),(1,[])),(5,9,([3],[1]),(1,[(2,1)])),(6,13,([10],[]),(1,[])),(9,12,([1,6],[3]),(1,[(0,1)]))] [(6,(1,[(4,1)])),(12,(1,[(8,1)]))] [(8,(1,[(17,1)])),(10,(1,[(9,1)]))] (1,[(1,1),(3,1),(8,1)]))
 (.mt [(2,5,([1],[]),(1,[])),(5,9,([3],[1]),(1,[(2,1)])),(6,13,([10],[]),(1,[])),(9,12,([1,6],[3]),(1,[(3,1)]))] [(6,(1,[(4,1)])),(12,(1,[(8,1)]))] [(8,(1,[(17,1)])),(10,(1,[(9,1)]))] (1,[(0,1),(2,1),(3,2)])))))))))
 (.sp ([1,6],[2])
 (.sp ([3],[4])
 (.mt [(2,4,([2],[6]),(1,[(35,1)])),(4,9,([6],[]),(1,[])),(5,6,([4],[]),(1,[]))] [(2,(1,[(1,1)])),(5,(1,[(0,1)]))] [(11,(1,[(9,1)]))] (1,[(2,1),(14,1),(18,1)]))
 (.mt [(2,4,([2],[6]),(1,[(35,1)])),(4,9,([6],[]),(1,[])),(5,6,([4],[9]),(1,[(2,1)])),(6,12,([9],[]),(1,[]))] [(2,(1,[(1,1)])),(5,(1,[(1,1),(3,1),(34,1)]))] [(11,(1,[(9,1)])),(14,(1,[(4,1)]))] (2,[(0,1),(2,1),(8,1),(17,3),(18,2)])))
 (.sp ([10],[4])
 (.mt [(2,4,([1],[]),(1,[])),(4,9,([6],[]),(1,[])),(6,13,([4],[]),(1,[]))] [(4,(1,[(1,1)])),(13,(1,[(0,1)]))] [(11,(1,[(9,1)]))] (4,[(2,2),(17,4),(24,1),(25,1)]))
 (.sp ([6],[3])
 (.mt [(2,12,([1],[]),(1,[])),(5,9,([3],[]),(1,[])),(6,13,([10],[]),(1,[])),(9,12,([6],[3]),(1,[(0,1)]))] [(6,(1,[(1,1)])),(12,(1,[(4,1)]))] [(8,(1,[(13,1)]))] (4,[(0,2),(6,2),(11,2),(27,1),(33,1)]))
 (.sp ([6],[9])
 (.mt [(2,5,([1],[]),(1,[])),(5,9,([6],[9]),(1,[(0,1)])),(6,13,([10],[]),(1,[])),(9,12,([9],[]),(1,[]))] [(5,(1,[(5,1)])),(6,(1,[(2,1)]))] [(8,(1,[(14,1)])),(10,(1,[(6,1)]))] (6,[(6,2),(16,4),(28,2),(33,1),(34,1)]))
 (.sp ([1],[3])
 (.mt [(2,5,([3],[]),(1,[])),(2,12,([1],[3]),(1,[(0,1)])),(6,13,([10],[]),(1,[])),(9,12,([6],[]),(1,[]))] [(6,(1,[(3,1)])),(12,(1,[(6,1)]))] [(8,(1,[(15,1)])),(10,(1,[(7,1)]))] (6,[(7,6),(17,4),(28,1),(29,4),(30,2),(34,1)]))
 (.mt [(2,5,([1],[]),(1,[])),(6,13,([10],[]),(1,[])),(9,12,([6],[]),(1,[]))] [(5,(1,[(0,1)])),(6,(1,[(3,1)])),(12,(1,[(1,1)]))] [(8,(1,[(15,1)])),(10,(1,[(7,1)]))] (6,[(7,6),(17,4),(28,1),(29,4),(30,2),(34,1)])))))))

def T16 : Tree := .sp ([1],[3,9])
 (.mt [(2,5,([3],[]),(1,[])),(2,12,([9],[]),(1,[])),(4,13,([10],[]),(1,[]))] [(2,(1,[(0,1)])),(4,(1,[(29,1)]))] [(10,(1,[(7,1)]))] (2,[(2,2),(7,2),(19,1),(23,1),(26,2)]))
 (.sp ([6],[3,9])
 (.mt [(4,13,([10],[]),(1,[])),(5,9,([3],[]),(1,[])),(9,12,([9],[]),(1,[]))] [(4,(1,[(30,1)])),(9,(1,[(0,1)]))] [(8,(1,[(5,1)]))] (1,[(1,1),(7,1)]))
 (.sp ([3,8],[0])
 (.sp ([5,11],[3,8])
 (.mt [(5,8,([5],[]),(1,[])),(5,14,([3],[5]),(1,[(7,1)])),(11,14,([8],[]),(1,[]))] [(14,(1,[(0,1)]))] [(10,(1,[(10,1)]))] (1,[(1,1)]))
 (.sp ([7,11],[0])
 (.mt [(5,14,([11],[8]),(1,[(5,1)])),(10,12,([7],[]),(1,[])),(11,14,([8],[]),(1,[]))] [(5,(1,[(1,1)])),(12,(1,[(11,1)]))] [(8,(1,[(8,1)]))] (1,[(0,1)]))
 (.sp ([1,6],[3,9])
 (.sp ([3],[1])
 (.mt [(2,5,([1],[]),(1,[])),(4,13,([10],[]),(1,[])),(5,9,([3],[1]),(1,[(0,1)])),(9,12,([9],[]),(1,[]))] [(4,(1,[(35,1)])),(9,(1,[(1,1)]))] [(8,(1,[(10,1)])),(10,(1,[(2,1)]))] (1,[(6,1),(12,1)]))
 (.sp ([9],[1])
 (.mt [(2,12,([1],[]),(1,[])),(4,13,([10],[]),(1,[])),(5,9,([3],[]),(1,[])),(9,12,([9],[1]),(1,[(0,1)]))] [(4,(1,[(36,1)])),(9,(1,[(2,1)]))] [(8,(1,[(11,1)]))] (2,[(1,1),(5,1),(7,2),(9,1)]))
 (.mt [(2,5,([1],[9]),(1,[(0,1)])),(2,12,([9],[]),(1,[])),(4,13,([10],[]),(1,[])),(5,9,([3,9],[1]),(1,[(7,1)]))] [(4,(1,[(36,1)])),(9,(1,[(2,1)]))] [(10,(1,[(3,1)]))] (1,[(0,1),(1,1),(7,2)]))))
 (T15))))
 (.sp ([1,6],[3,9])
 (.mt [(2,5,([3],[]),(1,[])),(2,12,([9],[6]),(1,[(1,1),(2,1)])),(4,13,([10],[]),(1,[])),(9,12,([6],[]),(1,[]))] [(2,(1,[(0,1)])),(4,(1,[(32,1)]))] [(8,(1,[(7,1)])),(10,(1,[(10,1)]))] (1,[(3,1),(12,1)]))
 (.sp ([5,10],[2,11])
 (.mt [(4,8,([5],[]),(1,[])),(4,13,([2],[5]),(1,[(8,1)])),(6,12,([9],[]),(1,[])),(13,14,([11],[]),(1,[]))] [(6,(1,[(34,1)])),(13,(1,[(0,1)]))] [(5,(1,[(2,1)]))] (2,[(1,2),(2,2),(10,2),(14,2),(21,1),(22,1)]))
 (.sp ([4],[10])
 (.mt [(2,12,([1],[]),(1,[])),(6,13,([10],[]),(1,[])),(9,12,([6],[]),(1,[]))] [(6,(1,[(0,1)])),(12,(1,[(2,1),(3,1)]))] [(8,(1,[(9,1)]))] (2,[(11,2),(12,2),(23,1),(28,1)]))
 (.mt [(2,4,([1],[]),(1,[])),(4,9,([6],[]),(1,[])),(6,13,([4],[]),(1,[]))] [(4,(1,[(2,1),(3,1),(33,1)])),(13,(1,[(0,1)]))] [(11,(1,[(3,1)]))] (1,[(7,1),(13,1)])))))))

def T17 : Tree := .sp ([6],[3])
 (.sp ([3,9],[0])
 (.mt [(5,9,([3],[]),(1,[])),(9,12,([9],[]),(1,[]))] [(9,(1,[(1,1),(6,1)]))] [(8,(1,[(4,1)])),(13,(1,[(6,1)]))] (1,[(0,1)]))
 (.sp ([7],[2,6])
 (.mt [(4,10,([2],[]),(1,[])),(6,11,([8],[]),(1,[])),(9,10,([6],[]),(1,[]))] [(6,(1,[(4,1)])),(10,(1,[(0,1)]))] [(5,(1,[(1,1)])),(8,(1,[(5,1)]))] (1,[(16,1),(17,1)]))
 (.sp ([8],[11])
 (.mt [(2,11,([8],[11]),(1,[(0,1)])),(4,10,([7],[6]),(4,[(7,2),(8,2),(14,2),(24,1),(31,1),(35,2)])),(9,10,([6],[]),(1,[])),(11,14,([11],[]),(1,[]))] [(2,(1,[(5,1),(7,1),(34,1)])),(4,(1,[(1,1)]))] [(5,(1,[(2,1)])),(8,(1,[(6,1)]))] (1,[(0,1),(7,1),(15,1),(18,1)]))
 (.sp ([8],[1])
 (.mt [(2,11,([1],[]),(1,[])),(4,10,([7],[6]),(4,[(3,1),(6,1),(7,1),(8,1),(9,1),(15,2),(32,1),(36,2)])),(9,10,([6],[]),(1,[])),(11,14,([8],[1]),(1,[(0,1)]))] [(4,(1,[(2,1)])),(14,(1,[(1,1)]))] [(5,(1,[(3,1)])),(8,(1,[(7,1)]))] (2,[(2,2),(3,2),(8,2),(15,2),(19,2),(30,1),(32,1)]))
 (.mt [(2,11,([8],[]),(1,[])),(4,10,([7],[6]),(4,[(3,1),(6,1),(7,1),(8,1),(9,1),(15,2),(32,1),(36,2)])),(9,10,([6],[]),(1,[]))] [(2,(1,[(0,1)])),(4,(1,[(2,1)]))] [(5,(1,[(3,1)])),(8,(1,[(7,1)]))] (2,[(2,2),(3,2),(8,2),(15,2),(19,2),(30,1),(32,1)]))))))
 (.sp ([6,10],[0])
 (.mt [(5,9,([6],[]),(1,[])),(8,13,([5],[]),(1,[])),(11,13,([10],[5]),(1,[(4,1)]))] [(5,(1,[(1,1)])),(11,(1,[(6,1)]))] [(12,(1,[(6,1)]))] (1,[(0,1)]))
 (.sp ([3,8],[4])
 (.mt [(2,4,([1],[]),(1,[])),(4,14,([2],[1]),(1,[(17,1)])),(5,6,([4],[8]),(1,[(4,1)])),(6,11,([8],[]),(1,[]))] [(5,(1,[(0,1)])),(14,(1,[(6,1)]))] [(9,(1,[(1,1)])),(12,(1,[(7,1)]))] (1,[(2,1),(3,1),(9,1),(17,1)]))
 (.sp ([7],[2])
 (.mt [(4,10,([2],[]),(1,[])),(5,6,([3],[9]),(1,[(8,1)])),(5,12,([9],[]),(1,[])),(6,11,([8],[]),(1,[]))] [(6,(1,[(1,1)])),(10,(1,[(0,1)]))] [(9,(1,[(2,1)])),(13,(1,[(2,1)]))] (4,[(3,2),(10,2),(17,2),(18,4),(27,1),(30,1)]))
 (.sp ([1],[3,8])
 (.mt [(2,5,([3],[]),(1,[])),(2,11,([8],[]),(1,[])),(4,10,([7],[]),(1,[]))] [(2,(1,[(0,1)])),(4,(1,[(1,1)]))] [(13,(1,[(9,1)]))] (2,[(1,2),(10,2),(11,2),(15,2),(28,1),(32,1)]))
 (.sp ([5,11],[3,8])
 (.mt [(4,10,([7],[]),(1,[])),(5,8,([5],[]),(1,[])),(5,14,([3],[5]),(1,[(8,1)])),(11,14,([8],[]),(1,[]))] [(4,(1,[(2,1)])),(14,(1,[(0,1)]))] [] (1,[(1,1),(17,1),(19,1)]))
 (.sp ([3],[1])
 (.mt [(2,5,([1],[]),(1,[])),(4,10,([7],[]),(1,[])),(5,14,([3],[1]),(1,[(0,1)])),(11,14,([8],[]),(1,[]))] [(4,(1,[(3,1)])),(14,(1,[(4,1),(10,1),(37,1)]))] [(13,(1,[(5,1)]))] (1,[(1,1),(10,1),(18,1),(21,1)]))
 (.sp ([8],[1])
 (.mt [(2,11,([1],[]),(1,[])),(4,10,([7],[]),(1,[])),(5,14,([3],[]),(1,[])),(11,14,([8],[1]),(1,[(0,1)]))] [(4,(1,[(4,1)])),(14,(1,[(5,1),(11,1),(38,1)]))] [] (1,[(1,1),(3,1),(7,1),(19,1)]))
 (.sp ([3],[11])
 (.mt [(2,5,([3],[11]),(1,[(0,1)])),(2,11,([8],[]),(1,[])),(4,10,([7],[]),(1,[])),(5,14,([11],[]),(1,[]))] [(2,(1,[(6,1),(12,1),(39,1)])),(4,(1,[(5,1)]))] [(13,(1,[(7,1)]))] (1,[(1,1),(2,1),(4,2),(20,1)]))
 (.mt [(2,5,([3],[]),(1,[])),(2,11,([1],[3]),(1,[(2,1)])),(4,10,([7],[]),(1,[])),(11,14,([3,8],[1]),(1,[(4,1)]))] [(4,(1,[(5,1)])),(14,(1,[(0,1),(1,1)]))] [(13,(1,[(7,1)]))] (1,[(1,1),(2,1),(4,2),(20,1)]))))))))))

def T18 : Tree := .sp ([6],[11])
 (.mt [(2,4,([1],[]),(1,[])),(6,10,([4],[]),(1,[])),(9,14,([11],[]),(1,[]))] [(4,(1,[(5,1)])),(9,(1,[(0,1)])),(10,(1,[(1,1)]))] [] (1,[(3,1),(4,1)]))
 (.sp ([5],[4])
 (.mt [(6,8,([4],[]),(1,[])),(9,14,([6],[]),(1,[]))] [(8,(1,[(0,1)])),(14,(1,[(1,1)]))] [] (1,[(4,1)]))
 (.sp ([10],[4])
 (.mt [(2,4,([1],[]),(1,[])),(6,13,([4],[]),(1,[])),(9,14,([6],[]),(1,[]))] [(4,(1,[(7,1)])),(13,(1,[(0,1)])),(14,(1,[(2,1)]))] [] (1,[(1,1),(6,1)]))
 (.sp ([9],[1])
 (.sp ([3],[6])
 (.mt [(2,12,([1],[]),(1,[])),(5,9,([6],[]),(1,[])),(6,13,([10],[]),(1,[]))] [(5,(1,[(0,1)])),(6,(1,[(2,1)])),(12,(1,[(1,1)]))] [] (1,[(8,1)]))
 (.mt [(2,12,([1],[]),(1,[])),(5,9,([3],[]),(1,[])),(10,13,([10],[]),(1,[]))] [(9,(1,[(0,1)])),(10,(1,[(2,1),(5,1)])),(12,(1,[(1,1)]))] [] (1,[(8,1)])))
 (.sp ([10],[11])
 (.mt [(4,8,([5],[]),(1,[])),(10,12,([9],[]),(1,[])),(13,14,([11],[]),(1,[]))] [(4,(1,[(3,1),(25,1)])),(10,(1,[(5,1),(29,1)])),(13,(1,[(0,1)]))] [] (1,[(4,1)]))
 (.sp ([9,10],[0])
 (.mt [(2,12,([9],[]),(1,[])),(13,14,([10],[]),(1,[]))] [(2,(1,[(2,1)])),(14,(1,[(1,1)]))] [] (1,[(0,1)]))
 (.sp ([2,6],[1,11])
 (.mt [(2,4,([1],[]),(1,[])),(4,14,([11],[6]),(1,[(6,1)])),(6,10,([4],[]),(1,[])),(9,14,([6],[]),(1,[]))] [(4,(1,[(0,1)])),(10,(1,[(7,1)]))] [(12,(1,[(1,1)]))] (1,[(2,1),(5,1),(10,1)]))
 (.sp ([5],[0])
 (.mt [(4,8,([5],[]),(1,[]))] [(4,(1,[(6,1),(28,1)]))] [(12,(1,[(2,1)]))] (1,[(0,1)]))
 (.sp ([8],[4])
 (.mt [(2,4,([1],[]),(1,[])),(4,14,([2],[1]),(1,[(13,1)])),(6,11,([4],[]),(1,[])),(9,14,([6],[]),(1,[]))] [(11,(1,[(0,1)])),(14,(1,[(2,1)]))] [(12,(1,[(3,1)]))] (1,[(6,1),(12,1),(13,1)]))
 (.sp ([3],[4])
 (.mt [(2,4,([1],[]),(1,[])),(4,14,([2],[1]),(1,[(14,1)])),(5,6,([4],[]),(1,[]))] [(5,(1,[(0,1)])),(14,(1,[(3,1)]))] [(12,(1,[(4,1)]))] (1,[(1,1),(6,1),(14,1)]))
 (T17))))))))))

def T19 : Tree := .sp ([5],[10])
 (.sp ([9,10],[0])
 (.mt [(2,12,([9],[]),(1,[])),(8,13,([5],[]),(1,[])),(13,14,([10],[5]),(1,[(4,1)]))] [(2,(1,[(3,1)])),(14,(1,[(1,1)]))] [(9,(1,[(8,1)]))] (1,[(0,1)]))
 (.sp ([3,5],[1,11])
 (.mt [(2,5,([1],[5]),(1,[(5,1)])),(2,8,([5],[]),(1,[])),(5,14,([11],[]),(1,[])),(6,10,([7],[]),(1,[]))] [(5,(1,[(0,1)])),(6,(1,[(12,1)]))] [(13,(1,[(1,1)]))] (1,[(10,1),(13,1)]))
 (.sp ([1],[3,8])
 (.mt [(2,5,([3],[]),(1,[])),(2,11,([8],[]),(1,[])),(4,10,([7],[]),(1,[]))] [(2,(1,[(0,1)])),(4,(1,[(13,1),(33,1)]))] [(13,(1,[(2,1)]))] (1,[(7,1),(14,1)]))
 (.sp ([3,8],[1,11])
 (.sp ([1],[3])
 (.mt [(2,5,([3],[]),(1,[])),(2,11,([1],[3]),(1,[(0,1)])),(6,10,([7],[]),(1,[])),(11,14,([11],[]),(1,[]))] [(6,(1,[(15,1)])),(11,(1,[(1,1)]))] [(13,(1,[(4,1)]))] (2,[(2,1),(3,1),(13,1),(16,2),(18,1)]))
 (.mt [(2,5,([1],[]),(1,[])),(5,14,([3],[1]),(1,[(0,1)])),(6,10,([7],[]),(1,[])),(11,14,([1,11],[3]),(1,[(3,1)]))] [(6,(1,[(15,1)])),(11,(1,[(1,1)]))] [(13,(1,[(4,1)]))] (1,[(0,1),(3,1),(16,1),(18,1)])))
 (.sp ([11],[3])
 (.mt [(2,11,([3,8],[11]),(1,[(14,1)])),(4,10,([7],[]),(1,[])),(5,14,([3],[]),(1,[])),(11,14,([11],[3]),(1,[(0,1)]))] [(2,(1,[(1,1)])),(4,(1,[(15,1),(35,1)]))] [] (1,[(1,1),(2,1),(14,1),(16,1)]))
 (.mt [(2,5,([1],[8]),(1,[(0,1),(1,1)])),(2,11,([8],[]),(1,[])),(4,10,([7],[]),(1,[])),(5,14,([3,8],[1]),(1,[(2,1)]))] [(4,(1,[(15,1),(35,1)])),(14,(1,[(1,1)]))] [(13,(1,[(4,1)]))] (1,[(0,1),(2,1),(3,1),(16,1)])))))))
 (.sp ([5,11],[10])
 (.mt [(2,12,([9],[]),(1,[])),(8,13,([5],[]),(1,[])),(13,14,([10],[5]),(1,[(4,1)]))] [(2,(1,[(3,1)])),(14,(1,[(0,1)]))] [(9,(1,[(8,1)]))] (1,[(1,1)]))
 (.sp ([8],[10])
 (.mt [(9,12,([6],[]),(1,[])),(11,13,([10],[]),(1,[]))] [(11,(1,[(0,1)])),(12,(1,[(9,1)]))] [(8,(1,[(5,1)]))] (1,[(2,1)]))
 (.sp ([5,8],[0])
 (.mt [(6,8,([5],[]),(1,[])),(11,13,([8],[]),(1,[]))] [(6,(1,[(6,1)])),(13,(1,[(1,1)]))] [(9,(1,[(10,1)]))] (1,[(0,1)]))
 (.sp ([9],[7])
 (.mt [(5,14,([11],[]),(1,[])),(8,11,([5],[]),(1,[])),(10,12,([7],[]),(1,[]))] [(5,(1,[(1,1),(13,1)])),(11,(1,[(1,1)])),(12,(1,[(0,1)]))] [(9,(1,[(11,1)]))] (1,[(15,1)]))
 (.sp ([9,11],[0])
 (.mt [(10,12,([9],[]),(1,[])),(13,14,([11],[]),(1,[]))] [(10,(1,[(1,1)])),(13,(1,[(4,1)]))] [(8,(1,[(2,1)]))] (1,[(0,1)]))
 (.sp ([7,10],[4])
 (.mt [(2,4,([1],[]),(1,[])),(6,10,([4],[10]),(1,[(11,1)])),(6,13,([10],[]),(1,[]))] [(4,(1,[(20,1)])),(10,(1,[(0,1)]))] [(9,(1,[(13,1)])),(14,(1,[(1,1)]))] (1,[(6,1),(11,1),(19,1)]))
 (.sp ([1],[3])
 (.mt [(2,5,([3],[]),(1,[])),(4,10,([7],[]),(1,[])),(4,13,([10],[]),(1,[]))] [(2,(1,[(0,1)])),(4,(1,[(1,1),(37,1)]))] [(11,(1,[(4,1)])),(12,(1,[(2,1)]))] (1,[(6,1),(8,1),(18,1)]))
 (.mt [(2,5,([1],[]),(1,[])),(6,10,([7],[]),(1,[])),(6,13,([10],[]),(1,[]))] [(5,(1,[(0,1)])),(6,(1,[(1,1)]))] [(9,(1,[(14,1)])),(14,(1,[(2,1)]))] (1,[(6,1),(18,1),(20,1)])))))))))

def T20 : Tree := .sp ([6],[7])
 (.mt [(2,11,([8],[]),(1,[])),(5,8,([5],[]),(1,[])),(9,10,([7],[]),(1,[]))] [(2,(1,[(4,1)])),(5,(1,[(1,1)])),(9,(1,[(0,1)]))] [] (1,[(2,1)]))
 (.sp ([5,11],[3,8])
 (.mt [(4,10,([7],[]),(1,[])),(5,8,([5],[]),(1,[])),(5,14,([3],[5]),(1,[(2,1)])),(11,14,([8],[]),(1,[]))] [(4,(1,[(11,1),(31,1)])),(14,(1,[(0,1)]))] [] (1,[(1,1),(8,1),(10,1)]))
 (.sp ([],[10])
 (.sp ([9],[1])
 (.mt [(2,12,([1],[]),(1,[]))] [(12,(1,[(0,1)]))] [(13,(1,[(1,1)]))] (1,[(16,1)]))
 (.sp ([1],[3,8])
 (.mt [(2,5,([3],[]),(1,[])),(2,11,([8],[]),(1,[])),(4,10,([7],[]),(1,[]))] [(2,(1,[(0,1)])),(4,(1,[(14,1),(34,1)]))] [(13,(1,[(2,1)]))] (1,[(4,1),(5,1),(11,1)]))
 (.sp ([6],[3])
 (.mt [(5,9,([3],[]),(1,[]))] [(9,(1,[(0,1)]))] [(13,(1,[(3,1)]))] (1,[(1,1),(9,1)]))
 (.sp ([1,5],[3,8])
 (.mt [(2,5,([3],[5]),(1,[(7,1)])),(2,11,([8],[]),(1,[])),(4,10,([7],[]),(1,[])),(5,8,([5],[]),(1,[]))] [(2,(1,[(0,1)])),(4,(1,[(16,1),(36,1)]))] [(13,(1,[(4,1)]))] (1,[(2,1),(6,1),(11,1),(13,1)]))
 (.mt [(5,9,([6],[]),(1,[]))] [(5,(1,[(1,1)]))] [(13,(1,[(4,1)]))] (1,[(13,1)]))))))
 (.sp ([10],[8])
 (.sp ([4],[5])
 (.mt [(6,8,([5],[]),(1,[])),(9,10,([6],[]),(1,[])),(11,13,([8],[]),(1,[]))] [(6,(1,[(0,1)])),(10,(1,[(4,1)])),(13,(1,[(1,1)]))] [] (1,[(11,1)]))
 (.mt [(4,9,([6],[]),(1,[])),(6,8,([4],[]),(1,[])),(11,13,([8],[]),(1,[]))] [(4,(1,[(35,1)])),(8,(1,[(0,1)])),(13,(1,[(1,1)]))] [] (1,[(4,1),(11,2),(14,1)])))
 (.sp ([3],[6])
 (.mt [(5,9,([6],[]),(1,[])),(11,13,([10],[]),(1,[]))] [(5,(1,[(0,1)])),(11,(1,[(1,1)]))] [] (1,[(2,1),(11,1)]))
 (.sp ([1],[9])
 (.mt [(2,12,([9],[]),(1,[])),(4,13,([10],[]),(1,[])),(5,9,([3],[]),(1,[]))] [(2,(1,[(0,1)])),(4,(1,[(38,1)])),(9,(1,[(1,1)]))] [] (1,[(3,1),(6,1)]))
 (.mt [(2,12,([1],[]),(1,[])),(5,9,([3],[]),(1,[])),(10,13,([10],[]),(1,[]))] [(9,(1,[(1,1)])),(10,(1,[(0,1),(2,1),(7,1),(9,1)])),(12,(1,[(0,1)]))] [] (1,[(2,1),(3,2),(9,1),(11,1)])))))))

def T21 : Tree := .sp ([],[6])
 (.sp ([5],[4])
 (.mt [(6,8,([4],[]),(1,[]))] [(8,(1,[(0,1)]))] [(9,(1,[(1,1)]))] (1,[(4,1),(5,1)]))
 (.sp ([10],[4])
 (.mt [(2,4,([1],[]),(1,[])),(6,13,([4],[]),(1,[]))] [(4,(1,[(9,1)])),(13,(1,[(0,1)]))] [(9,(1,[(2,1)]))] (1,[(5,1),(6,1),(8,1)]))
 (.sp ([5],[3,8])
 (.mt [(4,10,([7],[]),(1,[])),(5,8,([3],[]),(1,[])),(8,11,([8],[]),(1,[]))] [(4,(1,[(6,1),(26,1)])),(8,(1,[(0,1)]))] [(9,(1,[(3,1)]))] (1,[(5,1),(7,1)]))
 (.sp ([5],[0])
 (.mt [(6,8,([5],[]),(1,[]))] [(6,(1,[(3,1)]))] [(9,(1,[(4,1)]))] (1,[(0,1)]))
 (.sp ([9],[1])
 (.mt [(2,12,([1],[]),(1,[])),(6,13,([10],[]),(1,[]))] [(6,(1,[(3,1)])),(12,(1,[(0,1)]))] [(9,(1,[(5,1)]))] (1,[(11,1)]))
 (.sp ([5],[3])
 (.sp ([9],[7])
 (.mt [(2,8,([5],[]),(1,[])),(10,12,([7],[]),(1,[])),(11,14,([11],[]),(1,[]))] [(2,(1,[(3,1)])),(11,(1,[(1,1),(3,1),(9,1)])),(12,(1,[(0,1)]))] [] (1,[(11,1)]))
 (.mt [(2,11,([3,8],[11]),(1,[(9,1)])),(4,10,([7],[]),(1,[])),(5,14,([3],[]),(1,[])),(11,14,([11],[3]),(1,[(1,1),(3,1)]))] [(2,(1,[(1,1),(3,1),(8,1)])),(4,(1,[(10,1),(30,1)]))] [] (4,[(0,2),(4,2),(11,2),(26,1),(27,1)])))
 (T19)))))))
 (.sp ([11],[3])
 (.sp ([3,8],[1,11])
 (.mt [(2,11,([1],[]),(1,[])),(5,14,([3],[]),(1,[])),(6,10,([7],[]),(1,[])),(11,14,([11],[3]),(1,[(1,1)]))] [(6,(1,[(5,1)])),(11,(1,[(0,1)]))] [] (1,[(6,1),(8,1)]))
 (.mt [(2,11,([3,8],[11]),(1,[(4,1)])),(4,10,([7],[]),(1,[])),(5,14,([3],[]),(1,[])),(11,14,([11],[3]),(1,[(1,1)]))] [(2,(1,[(0,1)])),(4,(1,[(5,1),(25,1)]))] [] (1,[(4,1),(6,1)])))
 (.sp ([5],[1])
 (.mt [(2,8,([1],[]),(1,[])),(5,14,([11],[]),(1,[])),(6,10,([7],[]),(1,[]))] [(5,(1,[(1,1)])),(6,(1,[(5,1)])),(8,(1,[(0,1)]))] [] (1,[(3,1),(6,1)]))
 (.sp ([8],[1])
 (.mt [(2,11,([1],[]),(1,[])),(5,14,([11],[]),(1,[])),(6,10,([7],[]),(1,[]))] [(5,(1,[(2,1)])),(6,(1,[(6,1)])),(11,(1,[(0,1)]))] [] (1,[(1,1),(7,1)]))
 (.sp ([5,8],[1,11])
 (.mt [(2,8,([5],[]),(1,[])),(2,11,([1],[5]),(1,[(2,1)])),(6,10,([7],[]),(1,[])),(11,14,([11],[]),(1,[]))] [(6,(1,[(7,1)])),(11,(1,[(0,1)]))] [] (1,[(1,1),(8,1)]))
 (.sp ([9],[7])
 (.mt [(2,8,([5],[]),(1,[])),(5,14,([11],[]),(1,[])),(10,12,([7],[]),(1,[]))] [(2,(1,[(3,1)])),(5,(1,[(4,1)])),(12,(1,[(0,1)]))] [] (1,[(9,1)]))
 (.sp ([5],[3])
 (.mt [(2,11,([8],[]),(1,[])),(4,10,([7],[]),(1,[])),(5,8,([3],[]),(1,[]))] [(2,(1,[(3,1)])),(4,(1,[(9,1),(29,1)])),(8,(1,[(0,1)]))] [] (1,[(1,1),(5,1)]))
 (T20)))))))

def T22 : Tree := .sp ([],[4])
 (.mt [(2,4,([1],[]),(1,[]))] [(4,(1,[(2,1)]))] [(6,(1,[(0,1)]))] (1,[(1,1)]))
 (.sp ([],[7])
 (.sp ([5],[1])
 (.mt [(2,8,([1],[]),(1,[]))] [(8,(1,[(0,1)]))] [(10,(1,[(1,1)]))] (1,[(3,1)]))
 (.sp ([5],[4,8])
 (.mt [(4,9,([6],[]),(1,[])),(6,8,([4],[]),(1,[])),(8,11,([8],[]),(1,[]))] [(4,(1,[(22,1)])),(8,(1,[(0,1)]))] [(10,(1,[(2,1)]))] (1,[(3,1)]))
 (.sp ([5],[0])
 (.mt [(2,8,([5],[]),(1,[]))] [(2,(1,[(2,1)]))] [(10,(1,[(3,1)]))] (1,[(0,1)]))
 (.sp ([8],[1,11])
 (.mt [(2,11,([1],[]),(1,[])),(11,14,([11],[]),(1,[]))] [(11,(1,[(0,1)]))] [(10,(1,[(4,1)]))] (1,[(6,1)]))
 (.sp ([8],[1])
 (.mt [(2,11,([1],[]),(1,[]))] [(11,(1,[(0,1)]))] [(10,(1,[(5,1)]))] (1,[(7,1)]))
 (.sp ([8],[0])
 (.mt [(2,11,([8],[]),(1,[]))] [(2,(1,[(1,1)]))] [(10,(1,[(6,1)]))] (1,[(0,1)]))
 (T16)))))))
 (.sp ([7],[4])
 (T18)
 (.sp ([11],[3,8])
 (.mt [(4,10,([7],[]),(1,[])),(5,14,([3],[]),(1,[])),(11,14,([8],[]),(1,[]))] [(4,(1,[(1,1),(21,1)])),(14,(1,[(0,1)]))] [] (1,[(2,1)]))
 (.sp ([8],[1,11])
 (.mt [(2,11,([1],[]),(1,[])),(6,10,([7],[]),(1,[])),(11,14,([11],[]),(1,[]))] [(6,(1,[(2,1)])),(11,(1,[(0,1)]))] [] (1,[(3,1),(5,1)]))
 (T21)))))

def T23 : Tree := .sp ([3,4,5,8],[1,2,6,7,9,10,11])
 (.cl [5,6,8,11] (1,[(0,1)]))
 (.sp ([1,3,8,9],[2,4,5,6,7,10,11])
 (.cl [2,5,11,12] (1,[(0,1)]))
 (.sp ([4,7,9],[1,2,3,5,6,8,10,11])
 (.cl [6,10,12] (1,[(0,1)]))
 (.sp ([1,3,6,9],[2,4,5,7,8,10,11])
 (.cl [2,5,9,12] (1,[(0,1)]))
 (.sp ([1],[2])
 (.sp ([3],[4])
 (.mt [(2,4,([2],[]),(1,[])),(5,6,([4],[]),(1,[]))] [(2,(1,[(1,1)])),(5,(1,[(0,1)]))] [] (12,[(3,1),(7,4),(15,3),(18,2),(20,8),(21,6)]))
 (T6))
 (.sp ([],[1])
 (.sp ([10],[4,8])
 (.mt [(4,9,([6],[]),(1,[])),(6,13,([4],[]),(1,[])),(11,13,([8],[]),(1,[]))] [(4,(1,[(19,1)])),(13,(1,[(0,1)]))] [(2,(1,[(1,1)]))] (4,[(8,1),(9,1),(22,2)]))
 (.sp ([],[7])
 (.sp ([5],[2,11])
 (.mt [(4,8,([2],[]),(1,[])),(6,12,([9],[]),(1,[])),(8,14,([11],[]),(1,[]))] [(6,(1,[(24,1)])),(8,(1,[(0,1)]))] [(10,(1,[(1,1)]))] (1,[(4,1)]))
 (.sp ([5],[4,8])
 (.mt [(4,9,([6],[]),(1,[])),(6,8,([4],[]),(1,[])),(8,11,([8],[]),(1,[]))] [(4,(1,[(22,1)])),(8,(1,[(0,1)]))] [(10,(1,[(2,1)]))] (2,[(2,2),(3,2),(13,1),(14,1)]))
 (T9)))
 (T14)))
 (T22))))))

def T24 : Tree := .sp ([1,3,6,11],[2,4,5,7,8,9,10])
 (.cl [2,5,9,14] (1,[(0,1)]))
 (.sp ([2,6,7],[1,3,4,5,8,9,10,11])
 (.cl [4,9,10] (1,[(0,1)]))
 (.sp ([1,2,6,11],[3,4,5,7,8,9,10])
 (.cl [2,4,9,14] (1,[(0,1)]))
 (.sp ([4,7,10],[1,2,3,5,6,8,9,11])
 (.cl [6,10,13] (1,[(0,1)]))
 (.sp ([2,5,10,11],[1,3,4,6,7,8,9])
 (.cl [4,8,13,14] (1,[(0,1)]))
 (.sp ([5,8,10,11],[1,2,3,4,6,7,9])
 (.cl [8,11,13,14] (1,[(0,1)]))
 (.sp ([1,2,5,11],[3,4,6,7,8,9,10])
 (.cl [2,4,8,14] (1,[(0,1)]))
 (.sp ([3,4,8,9],[1,2,5,6,7,10,11])
 (.cl [5,6,11,12] (1,[(0,1)]))
 (.sp ([2,7,10],[1,3,4,5,6,8,9,11])
 (.cl [4,10,13] (1,[(0,1)]))
 (.sp ([1,3,5,8,11],[2,4,6,7,9,10])
 (.cl [2,5,8,11,14] (1,[(0,1)]))
 (.sp ([4,5,8,10],[1,2,3,6,7,9,11])
 (.cl [6,8,11,13] (1,[(0,1)]))
 (T23)))))))))))

def tree : Tree := T24

theorem check_tree : check [mk ([2], [4]), mk ([2], [6]), mk ([2], [9]), mk ([2], [10]),
    mk ([4], [9])] tree = true := by decide +kernel

/-! ### Reduction to weights vanishing on a 5-cycle -/

/-- an involution of the codes given by its table -/
def tab (l : List (Fin 16)) (x : Fin 16) : Fin 16 := l.getD x.val 0

theorem Step.tab {c : Fin 16 → ℕ} (l : List (Fin 16)) (h1 : ∀ x, tab l (tab l x) = x)
    (h2 : ∀ x y, A (tab l x) (tab l y) = A x y) (h : Step (fun x => c (tab l x))) : Step c :=
  Step.transport (Function.Involutive.toPerm (Swarm.tab l) h1) h2 h

/-- the reflections of the 5-cycle `0, 1, 3, 7, 15` -/
def r4 : List (Fin 16) := [0, 15, 8, 7, 4, 11, 12, 3, 2, 13, 10, 5, 6, 9, 14, 1]
/-- see `r4` -/
def r6 : List (Fin 16) := [7, 3, 5, 1, 6, 2, 4, 0, 8, 12, 10, 14, 9, 13, 11, 15]
/-- see `r4` -/
def r9 : List (Fin 16) := [1, 0, 14, 15, 9, 8, 6, 7, 5, 4, 10, 11, 13, 12, 2, 3]
/-- see `r4` -/
def r12 : List (Fin 16) := [3, 1, 2, 0, 12, 14, 13, 15, 11, 9, 10, 8, 4, 6, 5, 7]
/-- see `r4` -/
def r13 : List (Fin 16) := [15, 7, 11, 3, 13, 5, 9, 1, 14, 6, 10, 2, 12, 4, 8, 0]
/-- flips one vertex of the 5-cycle -/
def f0 : List (Fin 16) := [14, 1, 12, 3, 10, 5, 8, 7, 6, 9, 4, 11, 2, 13, 0, 15]
/-- flips one vertex of the 5-cycle -/
def f1 : List (Fin 16) := [0, 2, 1, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 14, 13, 15]
/-- flips one vertex of the 5-cycle -/
def f2 : List (Fin 16) := [0, 1, 4, 5, 2, 3, 6, 7, 8, 9, 12, 13, 10, 11, 14, 15]
/-- flips one vertex of the 5-cycle -/
def f3 : List (Fin 16) := [0, 1, 2, 3, 8, 9, 10, 11, 4, 5, 6, 7, 12, 13, 14, 15]
/-- flips one vertex of the 5-cycle -/
def f4 : List (Fin 16) := [0, 1, 2, 3, 4, 5, 6, 7, 15, 14, 13, 12, 11, 10, 9, 8]

theorem step_zero0 {c : Fin 16 → ℕ} (h0 : c 0 = 0) (h1 : c 1 = 0) (h3 : c 3 = 0) (h7 : c 7 = 0)
    (h15 : c 15 = 0) (a1 : c 6 ≤ c 4) (a2 : c 9 ≤ c 4) (a3 : c 12 ≤ c 4) (a4 : c 13 ≤ c 4)
    (a5 : c 12 ≤ c 6) : Step c := by
  refine check_sound (dot_urow h0 h1 h3 h7 h15) tree _ check_tree ?_
  have e1 : mk ([2], [4]) = [0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0] := by decide
  have e2 : mk ([2], [6]) = [0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0] := by decide
  have e3 : mk ([2], [9]) = [0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0] := by decide
  have e4 : mk ([2], [10]) = [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0] := by decide
  have e5 : mk ([4], [9]) = [0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0] := by decide
  simp only [e1, e2, e3, e4, e5, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [dot, vals, U] <;> omega

theorem step_zero1 {c : Fin 16 → ℕ} (h0 : c 0 = 0) (h1 : c 1 = 0) (h3 : c 3 = 0) (h7 : c 7 = 0)
    (h15 : c 15 = 0) (a1 : c 6 ≤ c 4) (a2 : c 9 ≤ c 4) (a3 : c 12 ≤ c 4) (a4 : c 13 ≤ c 4) :
    Step c := by
  by_cases h : c 12 ≤ c 6
  · exact step_zero0 h0 h1 h3 h7 h15 a1 a2 a3 a4 h
  · exact Step.tab r4 (by decide +kernel) (by decide +kernel)
      (step_zero0 h0 h15 h7 h3 h1 a3 a4 a1 a2 (by change c 6 ≤ c 12; omega))

theorem step_zero {c : Fin 16 → ℕ} (h0 : c 0 = 0) (h1 : c 1 = 0) (h3 : c 3 = 0) (h7 : c 7 = 0)
    (h15 : c 15 = 0) : Step c := by
  have : (c 6 ≤ c 4 ∧ c 9 ≤ c 4 ∧ c 12 ≤ c 4 ∧ c 13 ≤ c 4) ∨
      (c 4 ≤ c 6 ∧ c 9 ≤ c 6 ∧ c 12 ≤ c 6 ∧ c 13 ≤ c 6) ∨
      (c 6 ≤ c 9 ∧ c 4 ≤ c 9 ∧ c 12 ≤ c 9 ∧ c 13 ≤ c 9) ∨
      (c 6 ≤ c 12 ∧ c 9 ≤ c 12 ∧ c 4 ≤ c 12 ∧ c 13 ≤ c 12) ∨
      (c 6 ≤ c 13 ∧ c 9 ≤ c 13 ∧ c 12 ≤ c 13 ∧ c 4 ≤ c 13) := by omega
  have key : ∀ l : List (Fin 16), (∀ x, tab l (tab l x) = x) →
      (∀ x y, A (tab l x) (tab l y) = A x y) →
      c (tab l 0) = 0 → c (tab l 1) = 0 → c (tab l 3) = 0 → c (tab l 7) = 0 → c (tab l 15) = 0 →
      c (tab l 6) ≤ c (tab l 4) → c (tab l 9) ≤ c (tab l 4) → c (tab l 12) ≤ c (tab l 4) →
      c (tab l 13) ≤ c (tab l 4) → Step c := by
    intro l i1 i2 b0 b1 b3 b7 b15 d1 d2 d3 d4
    exact Step.tab l i1 i2 (step_zero1 (c := fun x => c (tab l x)) b0 b1 b3 b7 b15 d1 d2 d3 d4)
  rcases this with h | h | h | h | h
  · exact step_zero1 h0 h1 h3 h7 h15 h.1 h.2.1 h.2.2.1 h.2.2.2
  · refine key r6 (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [tab, r6, h0, h1, h3, h7, h15, h]
  · refine key r9 (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [tab, r9, h0, h1, h3, h7, h15, h]
  · refine key r12 (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [tab, r12, h0, h1, h3, h7, h15, h]
  · refine key r13 (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [tab, r13, h0, h1, h3, h7, h15, h]

/-- if the 5-cycle `0, 1, 3, 7, 15` is not heavier than its five flips, then either it has weight
zero or its vertices can be matched to their flips -/
theorem step_min {c : Fin 16 → ℕ} (a0 : c 0 ≤ c 14) (a1 : c 1 ≤ c 2) (a2 : c 3 ≤ c 5)
    (a3 : c 7 ≤ c 11) (a4 : c 15 ≤ c 8) : Step c := by
  by_cases h : c 0 = 0 ∧ c 1 = 0 ∧ c 3 = 0 ∧ c 7 = 0 ∧ c 15 = 0
  · exact step_zero h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  refine Or.inr ⟨[(0, 14, c 0), (1, 2, c 1), (3, 5, c 3), (7, 11, c 7), (15, 8, c 15)],
    ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    decide
  · have hs : ∀ z, z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 7 ∨ z = 15 →
        load [(0, 14, c 0), (1, 2, c 1), (3, 5, c 3), (7, 11, c 7), (15, 8, c 15)] z = c z := by
      rintro z (rfl | rfl | rfl | rfl | rfl) <;> simp [load]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro z h1 h2 <;> apply hs <;> revert z <;> decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    decide
  · intro x
    fin_cases x <;> simp [load] <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    omega

theorem step (c : Fin 16 → ℕ) : Step c := by
  classical
  let w : Equiv.Perm (Fin 16) → ℕ := fun g => c (g 0) + c (g 1) + c (g 3) + c (g 7) + c (g 15)
  obtain ⟨g, hg, hmin⟩ := Finset.exists_min_image
    ((Finset.univ : Finset (Equiv.Perm (Fin 16))).filter (fun g => ∀ x y, A (g x) (g y) = A x y))
    w ⟨1, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg hmin
  have key : ∀ l : List (Fin 16), (∀ x, tab l (tab l x) = x) →
      (∀ x y, A (tab l x) (tab l y) = A x y) →
      w g ≤ c (g (tab l 0)) + c (g (tab l 1)) + c (g (tab l 3)) + c (g (tab l 7)) +
        c (g (tab l 15)) := by
    intro l h1 h2
    exact hmin ((Function.Involutive.toPerm (tab l) h1).trans g)
      (fun x y => (hg _ _).trans (h2 x y))
  refine Step.transport g hg (step_min ?_ ?_ ?_ ?_ ?_)
  · have := key f0 (by decide +kernel) (by decide +kernel)
    simp [tab, f0, w] at this; exact this
  · have := key f1 (by decide +kernel) (by decide +kernel)
    simp [tab, f1, w] at this; exact this
  · have := key f2 (by decide +kernel) (by decide +kernel)
    simp [tab, f2, w] at this; exact this
  · have := key f3 (by decide +kernel) (by decide +kernel)
    simp [tab, f3, w] at this; exact this
  · have := key f4 (by decide +kernel) (by decide +kernel)
    simp [tab, f4, w] at this; exact this

/-! ### From weights to branch sets -/

/-- number of vertices of type `x` used by a list of pairs -/
def cnt (L : List (Fin 16 × Fin 16)) (x : Fin 16) : ℕ :=
  (L.map (fun d => (if d.1 = x then 1 else 0) + (if d.2 = x then 1 else 0))).sum

/-- repeat every pair according to its multiplicity -/
def expand (D : List (Fin 16 × Fin 16 × ℕ)) : List (Fin 16 × Fin 16) :=
  D.flatMap (fun d => List.replicate d.2.2 (d.1, d.2.1))

theorem cnt_expand (D : List (Fin 16 × Fin 16 × ℕ)) (x : Fin 16) :
    cnt (expand D) x = load D x := by
  induction D with
  | nil => rfl
  | cons d D ih =>
    simp only [cnt, expand, load] at ih ⊢
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
      List.sum_cons, List.map_replicate, List.sum_replicate, smul_eq_mul]
    congr 1
    split_ifs <;> ring

theorem realize {W : Type*} [DecidableEq W] (π : W → Fin 16) (X : Finset W)
    (L : List (Fin 16 × Fin 16)) (hL : ∀ d ∈ L, d.1 ≠ d.2)
    (hX : ∀ x, cnt L x ≤ (X.filter (fun p => π p = x)).card) :
    ∃ (B : Finset (Finset W)) (Y : Finset W), Y ⊆ X ∧
      (∀ b ∈ B, b ⊆ Y ∧ ∃ p q, p ≠ q ∧ b = {p, q} ∧ (π p, π q) ∈ L) ∧
      (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → Disjoint b b') ∧
      Y.card = 2 * B.card ∧ B.card = L.length ∧
      ∀ x, (Y.filter (fun p => π p = x)).card = cnt L x := by
  induction L with
  | nil => exact ⟨∅, ∅, by simp, by simp, by simp, by simp, by simp, by simp [cnt]⟩
  | cons d L ih =>
    have hc : ∀ x, cnt (d :: L) x
        = (if d.1 = x then 1 else 0) + (if d.2 = x then 1 else 0) + cnt L x := by
      intro x; simp [cnt]
    obtain ⟨B, Y, hYX, hB, hdis, h1, h2, h3⟩ := ih (fun d' hd' => hL d' (List.mem_cons_of_mem _ hd'))
      (fun x => by have := hX x; rw [hc] at this; omega)
    have hd := hL d List.mem_cons_self
    have hpick : ∀ x, cnt L x < cnt (d :: L) x → ∃ p ∈ X, p ∉ Y ∧ π p = x := by
      intro x hx
      have h4 : (Y.filter (fun p => π p = x)).card < (X.filter (fun p => π p = x)).card := by
        rw [h3]; exact hx.trans_le (hX x)
      obtain ⟨p, hp, hp'⟩ := Finset.exists_mem_notMem_of_card_lt_card h4
      simp only [Finset.mem_filter] at hp hp'
      exact ⟨p, hp.1, fun h => hp' ⟨h, hp.2⟩, hp.2⟩
    obtain ⟨p, hpX, hpY, hp⟩ := hpick d.1 (by rw [hc]; simp)
    obtain ⟨q, hqX, hqY, hq⟩ := hpick d.2 (by rw [hc]; simp)
    have hpq : p ≠ q := by rintro rfl; exact hd (hp.symm.trans hq)
    have hnew : ∀ b ∈ B, Disjoint ({p, q} : Finset W) b := by
      intro b hb
      rw [Finset.disjoint_left]
      intro z hz hzb
      have := (hB b hb).1 hzb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hpY this
      · exact hqY this
    have hnot : ({p, q} : Finset W) ∉ B := by
      intro h
      exact hpY ((hB _ h).1 (by simp))
    have hqins : p ∉ insert q Y := by simp [hpq, hpY]
    refine ⟨insert {p, q} B, insert p (insert q Y), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      simp only [Finset.mem_insert] at hz
      rcases hz with rfl | rfl | hz
      · exact hpX
      · exact hqX
      · exact hYX hz
    · intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · refine ⟨?_, p, q, hpq, rfl, ?_⟩
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          tauto
        · rw [hp, hq]; exact List.mem_cons_self
      · obtain ⟨h4, p', q', h5, h6, h7⟩ := hB b hb
        exact ⟨fun z hz => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h4 hz)), p', q', h5, h6,
          List.mem_cons_of_mem _ h7⟩
    · intro b hb b' hb' hbb
      rcases Finset.mem_insert.1 hb with rfl | hb <;> rcases Finset.mem_insert.1 hb' with rfl | hb'
      · exact absurd rfl hbb
      · exact hnew _ hb'
      · exact (hnew _ hb).symm
      · exact hdis b hb b' hb' hbb
    · rw [Finset.card_insert_of_notMem hqins, Finset.card_insert_of_notMem hqY,
        Finset.card_insert_of_notMem hnot]; omega
    · rw [Finset.card_insert_of_notMem hnot, h2]; rfl
    · intro x
      rw [hc, ← h3, Finset.filter_insert, Finset.filter_insert, hp, hq]
      have hq' : q ∉ Y.filter (fun p => π p = x) := fun h => hqY (Finset.mem_filter.1 h).1
      have hp' : p ∉ Y.filter (fun p => π p = x) := fun h => hpY (Finset.mem_filter.1 h).1
      by_cases e1 : d.1 = x <;> by_cases e2 : d.2 = x
      · exact absurd (e1.trans e2.symm) hd
      · simp [e1, e2, hp']; omega
      · simp [e1, e2, hq']; omega
      · simp [e1, e2]

/-- every set of vertices of a graph of Clebsch type carries a model of at least half its size -/
theorem half_model {W : Type*} [DecidableEq W] (G : SimpleGraph W) (π : W → Fin 16)
    (hG : ∀ p q, G.Adj p q ↔ p ≠ q ∧ A (π p) (π q) = false) (n : ℕ) :
    ∀ X : Finset W, X.card = n →
      ∃ B, IsModel2 G B ∧ (∀ b ∈ B, b ⊆ X) ∧ X.card ≤ 2 * B.card := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X hXn
  have hsum : ∀ Z : Finset W, Z.card = ∑ x, (Z.filter (fun p => π p = x)).card :=
    fun Z => Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ) (fun _ _ => by simp)
  rcases step (fun x => (X.filter (fun p => π p = x)).card) with ⟨L, hL, hc⟩ | ⟨D, hD⟩
  · -- a clique with half of the vertices
    refine ⟨(X.filter (fun p => π p ∈ L)).image (fun p => {p}), ⟨?_, ?_⟩, ?_, ?_⟩
    · intro b hb
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hb
      exact Or.inl ⟨p, rfl⟩
    · intro b hb b' hb' hbb
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hb'
      have hpq : p ≠ q := fun h => hbb (by rw [h])
      refine ⟨by simpa using hpq, p, by simp, q, by simp, (hG p q).2 ⟨hpq, ?_⟩⟩
      exact hL _ (Finset.mem_filter.1 hp).2 _ (Finset.mem_filter.1 hq).2
    · intro b hb
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hb
      simpa using (Finset.mem_filter.1 hp).1
    · rw [Finset.card_image_of_injective _ Finset.singleton_injective]
      have h1 : (X.filter (fun p => π p ∈ L)).card
          = ∑ x ∈ L, (X.filter (fun p => π p = x)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (s := X.filter (fun p => π p ∈ L)) (f := π) (t := L)
          (fun p hp => Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2)]
        apply Finset.sum_congr rfl
        intro x hx
        congr 1
        ext p
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hx⟩, h2⟩
      rw [h1, hsum X]; exact hc
  · -- a connected dominating matching
    have hmem : ∀ a b, (a, b) ∈ expand D → ∃ d ∈ D, d.1 = a ∧ d.2.1 = b := by
      intro a b hab
      obtain ⟨d, hd, h⟩ := List.mem_flatMap.1 hab
      have := List.eq_of_mem_replicate h
      simp only [Prod.mk.injEq] at this
      exact ⟨d, hd, this.1.symm, this.2.symm⟩
    obtain ⟨B, Y, hYX, hB, hdis, h1, h2, h3⟩ := realize π X (expand D)
      (by
        rintro ⟨a, b⟩ hab
        obtain ⟨d, hd, rfl, rfl⟩ := hmem a b hab
        exact (hD.ne d hd).1)
      (by intro x; rw [cnt_expand]; exact hD.le x)
    have hpos : 0 < B.card := by
      rw [h2, List.length_pos_iff_exists_mem]
      obtain ⟨d, hd, h⟩ := hD.pos
      exact ⟨(d.1, d.2.1), List.mem_flatMap.2 ⟨d, hd, List.mem_replicate.2 ⟨by omega, rfl⟩⟩⟩
    have hcard : (X \ Y).card + Y.card = X.card := Finset.card_sdiff_add_card_eq_card hYX
    obtain ⟨B', hB', hBX', hc'⟩ := ih (X \ Y).card (by omega) (X \ Y) rfl
    have hne' : ∀ b ∈ B', b.Nonempty := by
      intro b hb
      rcases hB'.1 b hb with ⟨p, rfl⟩ | ⟨p, q, -, rfl⟩ <;> simp
    have hcross : ∀ b ∈ B, ∀ b' ∈ B', Disjoint b b' ∧ ∃ p ∈ b, ∃ q ∈ b', G.Adj p q := by
      intro b hb b' hb'
      obtain ⟨hbY, p, q, hpq, rfl, hl⟩ := hB b hb
      obtain ⟨d, hd, hd1, hd2⟩ := hmem _ _ hl
      have hdisj : Disjoint ({p, q} : Finset W) b' := by
        rw [Finset.disjoint_left]
        intro z hz hz'
        exact (Finset.mem_sdiff.1 (hBX' b' hb' hz')).2 (hbY hz)
      refine ⟨hdisj, ?_⟩
      obtain ⟨z, hz⟩ := hne' b' hb'
      have hzXY := Finset.mem_sdiff.1 (hBX' b' hb' hz)
      have hzp : p ≠ z := by
        rintro rfl; exact hzXY.2 (hbY (by simp))
      have hzq : q ≠ z := by
        rintro rfl; exact hzXY.2 (hbY (by simp))
      by_contra hcon
      have e1 : A (π z) (π p) = true := by
        by_contra h
        refine hcon ⟨p, by simp, z, hz, ((hG z p).2 ⟨hzp.symm, by simpa using h⟩).symm⟩
      have e2 : A (π z) (π q) = true := by
        by_contra h
        refine hcon ⟨q, by simp, z, hz, ((hG z q).2 ⟨hzq.symm, by simpa using h⟩).symm⟩
      have h4 := hD.sat d hd (π z) (by rw [hd1]; exact e1) (by rw [hd2]; exact e2)
      rw [← cnt_expand, ← h3] at h4
      have h5 : Y.filter (fun p => π p = π z) = X.filter (fun p => π p = π z) :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ hYX) h4.ge
      have h6 : z ∈ X.filter (fun p => π p = π z) := Finset.mem_filter.2 ⟨hzXY.1, rfl⟩
      rw [← h5] at h6
      exact hzXY.2 (Finset.mem_filter.1 h6).1
    refine ⟨B ∪ B', ⟨?_, ?_⟩, ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_union.1 hb with hb | hb
      · obtain ⟨-, p, q, hpq, rfl, hl⟩ := hB b hb
        obtain ⟨d, hd, hd1, hd2⟩ := hmem _ _ hl
        exact Or.inr ⟨p, q, (hG p q).2 ⟨hpq, by rw [← hd1, ← hd2]; exact (hD.ne d hd).2⟩, rfl⟩
      · exact hB'.1 b hb
    · intro b hb b' hb' hbb
      rcases Finset.mem_union.1 hb with hb | hb <;> rcases Finset.mem_union.1 hb' with hb' | hb'
      · have hdj := hdis b hb b' hb' hbb
        refine ⟨hdj, ?_⟩
        obtain ⟨-, p, q, hpq, rfl, hl⟩ := hB b hb
        obtain ⟨-, p', q', hpq', rfl, hl'⟩ := hB b' hb'
        obtain ⟨d, hd, hd1, hd2⟩ := hmem _ _ hl
        obtain ⟨d', hd', hd1', hd2'⟩ := hmem _ _ hl'
        have hj := hD.joined d hd d' hd'
        rw [hd1, hd2, hd1', hd2'] at hj
        have hneq : ∀ a ∈ ({p, q} : Finset W), ∀ b ∈ ({p', q'} : Finset W), a ≠ b := by
          intro a ha b hb hab
          exact Finset.disjoint_left.1 hdj ha (hab ▸ hb)
        by_contra hcon
        have hA : ∀ a ∈ ({p, q} : Finset W), ∀ b ∈ ({p', q'} : Finset W), A (π a) (π b) = true := by
          intro a ha b hb
          by_contra h
          exact hcon ⟨a, ha, b, hb, (hG a b).2 ⟨hneq a ha b hb, by simpa using h⟩⟩
        rw [hA p (by simp) p' (by simp), hA p (by simp) q' (by simp), hA q (by simp) p' (by simp),
          hA q (by simp) q' (by simp)] at hj
        simp at hj
      · exact hcross b hb b' hb'
      · obtain ⟨h4, p, hp, q, hq, h5⟩ := hcross b' hb' b hb
        exact ⟨h4.symm, q, hq, p, hp, h5.symm⟩
      · exact hB'.2 b hb b' hb' hbb
    · intro b hb
      rcases Finset.mem_union.1 hb with hb | hb
      · exact (hB b hb).1.trans hYX
      · exact (hBX' b hb).trans Finset.sdiff_subset
    · rw [Finset.card_union_of_disjoint]
      · omega
      · rw [Finset.disjoint_left]
        intro b hb hb'
        have := (hcross b hb b hb').1
        rw [disjoint_self] at this
        exact (hne' b hb').ne_empty this

/-! ### The statement -/

/-- The Clebsch graph: vertices are the vectors of `{0,1}^4`, two of them adjacent iff they differ
in exactly one coordinate (hypercube edges) or in all four coordinates (opposite vertices). -/
def clebsch : SimpleGraph (Fin 4 → Bool) where
  Adj x y := hammingDist x y = 1 ∨ hammingDist x y = 4
  symm := ⟨fun x y h => by rwa [hammingDist_comm y x]⟩
  loopless := ⟨fun x h => by simp at h⟩

/-- The inflation of `H` in which every vertex `v` is replaced by a clique of size `c v`
(possibly `0`), and cliques of adjacent vertices are completely joined. -/
def inflation {V : Type*} (H : SimpleGraph V) (c : V → ℕ) : SimpleGraph (Σ v, Fin (c v)) where
  Adj p q := p ≠ q ∧ (p.1 = q.1 ∨ H.Adj p.1 q.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm (fun h => h.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Question 4.3 of arXiv:2512.17114 (Costa, Luu, Wood, Yip) in the case of the Clebsch graph,
answered affirmatively: every inflation `G` of the complement of the Clebsch graph satisfies
Seymour's strengthening of Hadwiger's conjecture, that is, `G` has a complete graph model with
`χ(G)` branch sets, each of them a single vertex or the two ends of an edge. -/
def Statement : Prop :=
  ∀ c : (Fin 4 → Bool) → ℕ, ∃ B : Finset (Finset (Σ v, Fin (c v))),
    IsModel2 (inflation clebschᶜ c) B ∧ (B.card : ℕ∞) = (inflation clebschᶜ c).chromaticNumber

/-- binary code of a vector -/
def code (x : Fin 4 → Bool) : Fin 16 :=
  Fin.ofNat 16 ((x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat + 8 * (x 3).toNat)

theorem code_adj : ∀ x y : Fin 4 → Bool,
    (x = y ∨ (x ≠ y ∧ ¬ (hammingDist x y = 1 ∨ hammingDist x y = 4))) ↔
      A (code x) (code y) = false := by decide +kernel

theorem exact_model {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) (π : W → Fin 16)
    (hG : ∀ p q, G.Adj p q ↔ p ≠ q ∧ A (π p) (π q) = false) :
    ∃ B : Finset (Finset W), IsModel2 G B ∧ (B.card : ℕ∞) = G.chromaticNumber := by
  obtain ⟨B, hB, hcol⟩ := exists_model_colorable G (fun X => half_model G π hG X.card X rfl)
  have h1 := hcol.chromaticNumber_le
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.coe_ne_top _) h1)
  rw [← hn] at h1 ⊢
  obtain ⟨B', hB', hc'⟩ := Finset.exists_subset_card_eq (Nat.cast_le.1 h1)
  exact ⟨B', ⟨fun b hb => hB.1 b (hB' hb), fun b hb b' hb' => hB.2 b (hB' hb) b' (hB' hb')⟩,
    by rw [hc']⟩

theorem inflation_adj (c : (Fin 4 → Bool) → ℕ) (p q : Σ v, Fin (c v)) :
    (inflation clebschᶜ c).Adj p q ↔ p ≠ q ∧ A (code p.1) (code q.1) = false := by
  rw [← code_adj p.1 q.1]
  simp only [inflation, clebsch, SimpleGraph.compl_adj]

theorem solution : Statement := fun c =>
  exact_model (inflation clebschᶜ c) (fun p => code p.1) (inflation_adj c)

end Swarm
