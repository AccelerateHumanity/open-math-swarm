import Mathlib

namespace Swarm

open SimpleGraph Set

/-- `S` is a simple arc in the plane with end points `p` and `q`: the image of an injective
continuous curve on `[0,1]` that starts at `p` and ends at `q`. -/
def IsArc (S : Set (ℝ × ℝ)) (p q : ℝ × ℝ) : Prop :=
  ∃ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧
    γ 0 = p ∧ γ 1 = q ∧ γ '' Icc 0 1 = S

/-- A graph is planar if it can be drawn in the plane: vertices are distinct points `p v`, every
edge `e` is a simple arc `A e` joining its two ends, an arc contains no vertices other than its
ends, and two different arcs meet only in common end points. -/
def IsPlanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (p : V → ℝ × ℝ) (A : Sym2 V → Set (ℝ × ℝ)), Function.Injective p ∧
    (∀ u v, G.Adj u v → IsArc (A s(u, v)) (p u) (p v)) ∧
    (∀ e ∈ G.edgeSet, ∀ w, p w ∈ A e → w ∈ e) ∧
    (∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, e ≠ f → ∀ x ∈ A e ∩ A f, ∃ w, w ∈ e ∧ w ∈ f ∧ x = p w)

/-- `H` is a Halin graph: there is a tree `T` on the vertex set of `H` in which every vertex that
is not a leaf has degree at least 3 (and there is such a vertex), and a cycle `c` whose vertices are
exactly the leaves of `T`, such that `H` is the union of `T` and `c`, and `H` is planar. -/
def IsHalin {V : Type*} (H : SimpleGraph V) : Prop :=
  ∃ T : SimpleGraph V, T.IsTree ∧
    (∀ v, (T.neighborSet v).ncard = 1 ∨ 3 ≤ (T.neighborSet v).ncard) ∧
    (∃ v, 3 ≤ (T.neighborSet v).ncard) ∧
    (∃ (r : V) (c : H.Walk r r), c.IsCycle ∧
      (∀ v, v ∈ c.support ↔ (T.neighborSet v).ncard = 1) ∧
      (∀ a b, H.Adj a b ↔ T.Adj a b ∨ s(a, b) ∈ c.edges)) ∧
    IsPlanar H

/-- The Halin Turán number `ex_H(n, F)`: the maximum number of edges of an `n`-vertex Halin graph
that contains no copy of `F` as a (not necessarily induced) subgraph. -/
noncomputable def exH {W : Type*} (n : ℕ) (F : SimpleGraph W) : ℕ :=
  sSup {e | ∃ H : SimpleGraph (Fin n), IsHalin H ∧ F.Free H ∧ H.edgeSet.ncard = e}

/-- Conjecture 1 of A. Paulos, "On the Halin Turán number of short cycles", arXiv:2305.08331:
for all `n ≥ 21`, `ex_H(n, C_6) ≤ (8/5)(n - 1)`. -/
def Statement : Prop :=
  ∀ n : ℕ, 21 ≤ n → (exH n (cycleGraph 6) : ℝ) ≤ 8 / 5 * ((n : ℝ) - 1)

/-! ### The counterexample: a graph with 32 vertices and 50 edges -/

/-- parent of a vertex in the tree (root `0`) -/
def par : Fin 32 → Fin 32 :=
  ![0, 0, 1, 2, 3, 4, 4, 4, 4, 3, 9, 10, 11, 11, 10, 9, 15, 15, 17, 17, 3, 20, 20, 20, 2, 24, 25,
    25, 24, 1, 0, 0]

/-- the leaf that follows a leaf on the outer cycle (`none` for the other vertices) -/
def nxt : Fin 32 → Option (Fin 32) :=
  ![none, none, none, none, none, some 6, some 7, some 8, some 12, none, none, none, some 13,
    some 14, some 16, none, some 18, none, some 19, some 21, none, some 22, some 23, some 26, none,
    none, some 27, some 28, some 29, some 30, some 31, some 5]

/-- the tree -/
def T : SimpleGraph (Fin 32) where
  Adj a b := a ≠ b ∧ (par a = b ∨ par b = a)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- the Halin graph -/
def H : SimpleGraph (Fin 32) where
  Adj a b := a ≠ b ∧ ((par a = b ∨ par b = a) ∨ (nxt a = some b ∨ nxt b = some a))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Or.symm Or.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel T.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (par a = b ∨ par b = a)))
instance : DecidableRel H.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((par a = b ∨ par b = a) ∨ (nxt a = some b ∨ nxt b = some a))))

/-- list of edges -/
def E : List (Fin 32 × Fin 32) :=
  [(0, 1), (0, 30), (0, 31), (1, 2), (1, 29), (2, 3), (2, 24), (3, 4), (3, 9), (3, 20), (4, 5),
   (4, 6), (4, 7), (4, 8), (5, 6), (5, 31), (6, 7), (7, 8), (8, 12), (9, 10), (9, 15), (10, 11),
   (10, 14), (11, 12), (11, 13), (12, 13), (13, 14), (14, 16), (15, 16), (15, 17), (16, 18),
   (17, 18), (17, 19), (18, 19), (19, 21), (20, 21), (20, 22), (20, 23), (21, 22), (22, 23),
   (23, 26), (24, 25), (24, 28), (25, 26), (25, 27), (26, 27), (27, 28), (28, 29), (29, 30),
   (30, 31)]

/-- neighbours in `H` -/
def nbr : Fin 32 → List (Fin 32) :=
  ![[1, 30, 31], [0, 2, 29], [1, 3, 24], [2, 4, 9, 20], [3, 5, 6, 7, 8], [4, 6, 31], [4, 5, 7],
    [4, 6, 8], [4, 7, 12], [3, 10, 15], [9, 11, 14], [10, 12, 13], [8, 11, 13], [11, 12, 14],
    [10, 13, 16], [9, 16, 17], [14, 15, 18], [15, 18, 19], [16, 17, 19], [17, 18, 21],
    [3, 21, 22, 23], [19, 20, 22], [20, 21, 23], [20, 22, 26], [2, 25, 28], [24, 26, 27],
    [23, 25, 27], [25, 26, 28], [24, 27, 29], [1, 28, 30], [0, 29, 31], [0, 5, 30]]

lemma adj_E : ∀ a b, H.Adj a b ↔ ((a, b) ∈ E ∨ (b, a) ∈ E) := by decide +kernel

lemma adj_nbr : ∀ a b, H.Adj a b → b ∈ nbr a := by decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
lemma no_six : ∀ a : Fin 32, ∀ b ∈ nbr a, ∀ c ∈ nbr b, c = a ∨ ∀ d ∈ nbr c, d = a ∨ d = b ∨
    ∀ e ∈ nbr d, e = a ∨ e = b ∨ e = c ∨ ∀ f ∈ nbr e, f = a ∨ f = b ∨ f = c ∨ f = d ∨
    a ∉ nbr f := by decide +kernel

lemma free : (cycleGraph 6).Free H := by
  rintro ⟨φ⟩
  have hi : Function.Injective φ := φ.injective
  have ha : ∀ i j : Fin 6, (cycleGraph 6).Adj i j → φ j ∈ nbr (φ i) :=
    fun i j h => adj_nbr _ _ (φ.toHom.map_adj h)
  have hn : ∀ i j : Fin 6, i ≠ j → φ i ≠ φ j := fun i j h h' => h (hi h')
  rcases no_six (φ 0) (φ 1) (ha 0 1 (by decide)) (φ 2) (ha 1 2 (by decide)) with h | h
  · exact hn 2 0 (by decide) h
  rcases h (φ 3) (ha 2 3 (by decide)) with h | h | h
  · exact hn 3 0 (by decide) h
  · exact hn 3 1 (by decide) h
  rcases h (φ 4) (ha 3 4 (by decide)) with h | h | h | h
  · exact hn 4 0 (by decide) h
  · exact hn 4 1 (by decide) h
  · exact hn 4 2 (by decide) h
  rcases h (φ 5) (ha 4 5 (by decide)) with h | h | h | h | h
  · exact hn 5 0 (by decide) h
  · exact hn 5 1 (by decide) h
  · exact hn 5 2 (by decide) h
  · exact hn 5 3 (by decide) h
  · exact h (ha 5 0 (by decide))

lemma card_H : H.edgeSet.ncard = 50 := by
  have h : H.edgeSet = ((E.map (fun e => s(e.1, e.2))).toFinset : Set (Sym2 (Fin 32))) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet, adj_E]
      simp only [List.coe_toFinset, List.mem_map, Set.mem_ofPred_eq, Prod.exists, Sym2.eq_iff]
      constructor
      · rintro (h | h)
        · exact ⟨a, b, h, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨b, a, h, Or.inr ⟨rfl, rfl⟩⟩
      · rintro ⟨x, y, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl h
        · exact Or.inr h
  rw [h, Set.ncard_coe_finset]
  decide +kernel

lemma par_lt : ∀ v : Fin 32, v ≠ 0 → par v < v := by decide +kernel

lemma reach (k : ℕ) : ∀ v : Fin 32, v.val = k → T.Reachable v 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v hv
    by_cases h0 : v = 0
    · rw [h0]
    · have hl := par_lt v h0
      have : T.Adj v (par v) := ⟨ne_of_gt hl, Or.inl rfl⟩
      exact this.reachable.trans (ih (par v).val (by rw [← hv]; exact hl) _ rfl)

lemma tree : T.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨⟨fun u v => (reach _ u rfl).trans (reach _ v rfl).symm⟩, ?_⟩
  have h : T.edgeSet = (fun v => s(v, par v)) '' {v | v ≠ 0} := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_edgeSet, Set.mem_image, Set.mem_ofPred_eq, Sym2.eq_iff]
      constructor
      · rintro ⟨hne, h | h⟩
        · refine ⟨a, ?_, Or.inl ⟨rfl, h⟩⟩
          rintro rfl
          exact hne h
        · refine ⟨b, ?_, Or.inr ⟨rfl, h⟩⟩
          rintro rfl
          exact hne h.symm
      · rintro ⟨x, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨ne_of_gt (par_lt _ hx), Or.inl rfl⟩
        · exact ⟨ne_of_lt (par_lt _ hx), Or.inr rfl⟩
  have hinj : InjOn (fun v : Fin 32 => s(v, par v)) {v | v ≠ 0} := by
    intro x hx y hy hxy
    have h1 := par_lt x hx
    have h2 := par_lt y hy
    rcases Sym2.eq_iff.1 hxy with ⟨h, _⟩ | ⟨h, h'⟩
    · exact h
    · rw [← h] at h2
      rw [h'] at h1
      exact absurd h1 (not_lt.2 h2.le)
  have h31 : ({v | v ≠ 0} : Set (Fin 32)).ncard = 31 := by
    have : ({v | v ≠ 0} : Set (Fin 32)) = ((Finset.univ.filter (fun v => v ≠ 0) : Finset (Fin 32)) :
      Set (Fin 32)) := by ext; simp
    rw [this, Set.ncard_coe_finset]; decide +kernel
  rw [Nat.card_coe_set_eq, h, hinj.ncard_image, h31]
  simp

/-- degree in `T`, computably -/
def dg (v : Fin 32) : ℕ := (Finset.univ.filter (fun w => T.Adj v w)).card

lemma deg_T (v : Fin 32) : (T.neighborSet v).ncard = dg v := by
  have : T.neighborSet v = ((Finset.univ.filter (fun w => T.Adj v w) : Finset (Fin 32)) :
    Set (Fin 32)) := by ext; simp
  rw [this, Set.ncard_coe_finset]; rfl

/-- the outer cycle -/
def cyc : H.Walk 5 5 :=
  .cons (v := 6) (by decide) <| .cons (v := 7) (by decide) <| .cons (v := 8) (by decide) <|
  .cons (v := 12) (by decide) <| .cons (v := 13) (by decide) <| .cons (v := 14) (by decide) <|
  .cons (v := 16) (by decide) <| .cons (v := 18) (by decide) <| .cons (v := 19) (by decide) <|
  .cons (v := 21) (by decide) <| .cons (v := 22) (by decide) <| .cons (v := 23) (by decide) <|
  .cons (v := 26) (by decide) <| .cons (v := 27) (by decide) <| .cons (v := 28) (by decide) <|
  .cons (v := 29) (by decide) <| .cons (v := 30) (by decide) <| .cons (v := 31) (by decide) <|
  .cons (v := 5) (by decide) .nil

lemma cyc_support : cyc.support =
    [5, 6, 7, 8, 12, 13, 14, 16, 18, 19, 21, 22, 23, 26, 27, 28, 29, 30, 31, 5] := rfl

lemma cyc_edges : cyc.edges =
    [s(5, 6), s(6, 7), s(7, 8), s(8, 12), s(12, 13), s(13, 14), s(14, 16), s(16, 18), s(18, 19),
     s(19, 21), s(21, 22), s(22, 23), s(23, 26), s(26, 27), s(27, 28), s(28, 29), s(29, 30),
     s(30, 31), s(31, 5)] := rfl

lemma cyc_isCycle : cyc.IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_def, cyc_support, cyc_edges]
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  intro h
  have := congrArg Walk.length h
  simp [cyc] at this

lemma adj_split : ∀ a b, H.Adj a b ↔ T.Adj a b ∨ s(a, b) ∈ cyc.edges := by
  rw [cyc_edges]; decide +kernel

/-! ### The straight-line drawing -/

/-- integer x-coordinates -/
def X : Fin 32 → ℤ :=
  ![57, 1101, 873, 159, 445, -5, 466, 477, 520, 579, 514, 463, 540, 565, 593, 645, 642, 697, 684,
    745, 793, 762, 898, 943, 1016, 959, 1003, 1013, 1060, 1138, 1163, 1205]
/-- integer y-coordinates -/
def Y : Fin 32 → ℤ :=
  ![13, 76, 99, 126, 414, 2, 465, 434, 405, 239, 260, 279, 380, 356, 326, 213, 285, 204, 240, 176,
    133, 154, 293, 261, 125, 144, 196, 181, 140, 56, 36, 0]

/-- orientation determinant of three vertices -/
def oz (a b c : Fin 32) : ℤ := (X b - X a) * (Y c - Y a) - (Y b - Y a) * (X c - X a)

/-- orientation determinant of three points -/
def or (a b c : ℝ × ℝ) : ℝ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- position of a vertex -/
def pos (v : Fin 32) : ℝ × ℝ := ((X v : ℝ), (Y v : ℝ))

lemma or_pos (a b c : Fin 32) : or (pos a) (pos b) (pos c) = (oz a b c : ℝ) := by
  simp [or, pos, oz]

lemma generic : ∀ e ∈ E, ∀ w, w = e.1 ∨ w = e.2 ∨ oz e.1 e.2 w ≠ 0 := by decide +kernel

lemma disj : ∀ e ∈ E, ∀ f ∈ E, e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2 ∨
    0 < oz e.1 e.2 f.1 * oz e.1 e.2 f.2 ∨ 0 < oz f.1 f.2 e.1 * oz f.1 f.2 e.2 := by
  decide +kernel

lemma X_inj : ∀ a b, X a = X b → a = b := by decide +kernel

lemma pos_inj : Function.Injective pos := by
  intro a b h
  have : (X a : ℝ) = X b := congrArg Prod.fst h
  exact X_inj a b (by exact_mod_cast this)

lemma or_seg {p q a b x : ℝ × ℝ} (hx : x ∈ segment ℝ a b) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧ x = s • a + t • b ∧
      or p q x = s * or p q a + t * or p q b := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx
  refine ⟨s, t, hs, ht, hst, rfl, ?_⟩
  obtain rfl : s = 1 - t := by linarith
  simp only [or, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma or_self_seg {p q x : ℝ × ℝ} (hx : x ∈ segment ℝ p q) : or p q x = 0 := by
  obtain ⟨s, t, _, _, _, _, h⟩ := or_seg (p := p) (q := q) hx
  rw [h]; simp only [or]; ring

lemma side {p q a b x : ℝ × ℝ} (h : 0 < or p q a * or p q b) (hx : x ∈ segment ℝ a b)
    (hx' : x ∈ segment ℝ p q) : False := by
  obtain ⟨s, t, hs, ht, hst, _, h1⟩ := or_seg (p := p) (q := q) hx
  rw [or_self_seg hx'] at h1
  have h2 : s * (or p q a * or p q a) + t * (or p q a * or p q b) = 0 := by
    linear_combination (-(or p q a)) * h1
  have ha : 0 < or p q a * or p q a := by
    have : or p q a ≠ 0 := by rintro h0; rw [h0] at h; simp at h
    exact mul_self_pos.2 this
  have h3 := mul_nonneg hs ha.le
  have h4 := mul_nonneg ht h.le
  have hs0 : s = 0 := by
    rcases mul_eq_zero.1 (by linarith : s * (or p q a * or p q a) = 0) with h | h
    · exact h
    · exact absurd h ha.ne'
  have ht0 : t = 0 := by
    rcases mul_eq_zero.1 (by linarith : t * (or p q a * or p q b) = 0) with h' | h'
    · exact h'
    · exact absurd h' h.ne'
  linarith

/-- two segments from a common point `a` to `b` and `c`, not collinear, meet only in `a` -/
lemma common {a b c x : ℝ × ℝ} (h : or a b c ≠ 0) (hx : x ∈ segment ℝ a b)
    (hx' : x ∈ segment ℝ a c) : x = a := by
  obtain ⟨s, t, hs, ht, hst, hxe, h1⟩ := or_seg (p := a) (q := b) hx'
  rw [or_self_seg hx] at h1
  have h0 : or a b a = 0 := by simp [or]
  rw [h0, mul_zero, zero_add] at h1
  have ht0 : t = 0 := by
    rcases mul_eq_zero.1 h1.symm with h' | h'
    · exact h'
    · exact absurd h' h
  have : s = 1 := by linarith
  rw [hxe, ht0, this]; simp

/-- the segment of an unordered pair of vertices -/
def seg (e : Sym2 (Fin 32)) : Set (ℝ × ℝ) :=
  {x | ∃ u v, e = s(u, v) ∧ x ∈ segment ℝ (pos u) (pos v)}

lemma seg_mk (u v : Fin 32) : seg s(u, v) = segment ℝ (pos u) (pos v) := by
  ext x
  constructor
  · rintro ⟨a, b, h, hx⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hx
    · rwa [segment_symm]
  · intro hx
    exact ⟨u, v, rfl, hx⟩

lemma isArc_segment {p q : ℝ × ℝ} (h : p ≠ q) : IsArc (segment ℝ p q) p q := by
  refine ⟨AffineMap.lineMap p q, AffineMap.lineMap_continuous.continuousOn,
    (AffineMap.lineMap_injective ℝ h).injOn, by simp, by simp, ?_⟩
  exact (segment_eq_image_lineMap ℝ p q).symm

lemma edge_E {e : Sym2 (Fin 32)} (he : e ∈ H.edgeSet) : ∃ a b, (a, b) ∈ E ∧ e = s(a, b) := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases (adj_E a b).1 he with h | h
    · exact ⟨a, b, h, rfl⟩
    · exact ⟨b, a, h, Sym2.eq_swap⟩

lemma oz_ne {a b : Fin 32} (hab : (a, b) ∈ E) {w : Fin 32} (h1 : w ≠ a) (h2 : w ≠ b) :
    or (pos a) (pos b) (pos w) ≠ 0 := by
  rw [or_pos]
  rcases generic _ hab w with h | h | h
  · exact absurd h h1
  · exact absurd h h2
  · exact_mod_cast h

lemma or_swap_ne {a b c : ℝ × ℝ} (h : or a b c ≠ 0) : or b a c ≠ 0 := by
  intro h'; apply h
  have : or a b c = - or b a c := by simp only [or]; ring
  rw [this, h', neg_zero]

lemma planar : IsPlanar H := by
  refine ⟨pos, seg, pos_inj, ?_, ?_, ?_⟩
  · intro u v h
    rw [seg_mk]
    exact isArc_segment (fun h' => h.ne (pos_inj h'))
  · intro e he w hw
    obtain ⟨a, b, hab, rfl⟩ := edge_E he
    rw [seg_mk] at hw
    by_contra hn
    rw [Sym2.mem_iff, not_or] at hn
    exact oz_ne hab hn.1 hn.2 (or_self_seg hw)
  · intro e he f hf hne x hx
    obtain ⟨a, b, hab, rfl⟩ := edge_E he
    obtain ⟨c, d, hcd, rfl⟩ := edge_E hf
    rw [seg_mk, seg_mk] at hx
    obtain ⟨h1, h2⟩ := hx
    rcases disj _ hab _ hcd with h | h | h | h | h | h
    · obtain rfl : a = c := h
      have hd : d ≠ a := by
        rintro rfl; exact ((adj_E _ _).2 (Or.inl hcd)).ne rfl
      have hd' : d ≠ b := by rintro rfl; exact hne rfl
      exact ⟨a, by simp, by simp, common (oz_ne hab hd hd') h1 h2⟩
    · obtain rfl : a = d := h
      have hd : c ≠ a := by
        rintro rfl; exact ((adj_E _ _).2 (Or.inl hcd)).ne rfl
      have hd' : c ≠ b := by rintro rfl; exact hne Sym2.eq_swap
      rw [segment_symm] at h2
      exact ⟨a, by simp, by simp, common (oz_ne hab hd hd') h1 h2⟩
    · obtain rfl : b = c := h
      have hd : d ≠ b := by
        rintro rfl; exact ((adj_E _ _).2 (Or.inl hcd)).ne rfl
      have hd' : d ≠ a := by rintro rfl; exact hne Sym2.eq_swap
      rw [segment_symm] at h1
      exact ⟨b, by simp, by simp, common (or_swap_ne (oz_ne hab hd' hd)) h1 h2⟩
    · obtain rfl : b = d := h
      have hd : c ≠ b := by
        rintro rfl; exact ((adj_E _ _).2 (Or.inl hcd)).ne rfl
      have hd' : c ≠ a := by rintro rfl; exact hne rfl
      rw [segment_symm] at h1 h2
      exact ⟨b, by simp, by simp, common (or_swap_ne (oz_ne hab hd' hd)) h1 h2⟩
    · refine (side (p := pos a) (q := pos b) ?_ h2 h1).elim
      rw [or_pos, or_pos]; exact_mod_cast h
    · refine (side (p := pos c) (q := pos d) ?_ h1 h2).elim
      rw [or_pos, or_pos]; exact_mod_cast h

lemma halin : IsHalin H := by
  refine ⟨T, tree, ?_, ⟨0, ?_⟩, ⟨5, cyc, cyc_isCycle, ?_, adj_split⟩, planar⟩
  · intro v; rw [deg_T]; revert v; decide +kernel
  · rw [deg_T]; decide +kernel
  · intro v; rw [deg_T, cyc_support]; revert v; decide +kernel

/-- The conjecture is false: it fails for `n = 32`. -/
theorem solution : ¬ Statement := by
  intro h
  have h1 := h 32 (by norm_num)
  have h2 : 50 ≤ exH 32 (cycleGraph 6) := by
    refine le_csSup ?_ ⟨H, halin, free, card_H⟩
    refine ⟨(Set.univ : Set (Sym2 (Fin 32))).ncard, ?_⟩
    rintro e ⟨G, -, -, rfl⟩
    exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  have h3 : (50 : ℝ) ≤ exH 32 (cycleGraph 6) := by exact_mod_cast h2
  norm_num at h1
  linarith

end Swarm
