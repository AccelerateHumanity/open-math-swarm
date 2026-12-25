import Mathlib

namespace Swarm

/-- The neighbours of `v` joined to `v` by an edge of colour `i`, in the graph `G` whose
edges are coloured by `c` with two colours. -/
def colorNbrs {V : Type} (G : SimpleGraph V) (c : G.edgeSet → Fin 2) (i : Fin 2) (v : V) :
    Set V :=
  {u | ∃ h : G.Adj v u, c ⟨s(v, u), h⟩ = i}

/-- A 2-edge-coloured graph is eulerian (in the sense of the paper) if at every vertex the red
degree (colour `0`) equals the blue degree (colour `1`). -/
def IsEulerian {V : Type} (G : SimpleGraph V) (c : G.edgeSet → Fin 2) : Prop :=
  ∀ v : V, (colorNbrs G c 0 v).ncard = (colorNbrs G c 1 v).ncard

/-- A partition of the vertices into three (possibly empty) classes, given by the map `f`
sending a vertex to its class, is a majority 3-partition if for each colour `i` every vertex
`v` has at most as many edges of colour `i` to vertices in its own class as to vertices outside
its own class. -/
def IsMajority3Partition {V : Type} (G : SimpleGraph V) (c : G.edgeSet → Fin 2)
    (f : V → Fin 3) : Prop :=
  ∀ (i : Fin 2) (v : V),
    {u ∈ colorNbrs G c i v | f u = f v}.ncard ≤ {u ∈ colorNbrs G c i v | f u ≠ f v}.ncard

/-- Bang-Jensen, Pirot, Yeo, "Vertex-partitions of 2-edge-colored graphs" (arXiv:2508.18957),
Section 7, second question after Problem 7.1, asserted in the affirmative: every (finite, simple)
eulerian 2-edge-coloured graph (red degree equals blue degree at every vertex) has a majority
3-partition. -/
def Statement : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V) (c : G.edgeSet → Fin 2),
    IsEulerian G c → ∃ f : V → Fin 3, IsMajority3Partition G c f

/-- The 21 vertices of a gadget: `b j` for `j : Fin 3`, and for each `p : Fin 3` a core of six
vertices `P, Q, W1, W2, C1, C2` (numbered `0, ..., 5`), attached to `b (p+1)` and `b (p+2)`. -/
abbrev Gad := Fin 3 ⊕ (Fin 3 × Fin 6)

/-- Colours inside a core (0 is red, 1 is blue). -/
def core : Fin 6 → Fin 6 → Option (Fin 2) :=
  ![![none, some 0, some 0, some 0, none, none],
    ![some 0, none, some 1, some 1, some 0, some 0],
    ![some 0, some 1, none, none, some 1, none],
    ![some 0, some 1, none, none, none, some 1],
    ![none, some 0, some 1, none, none, none],
    ![none, some 0, none, some 1, none, none]]

/-- Colours between `b (p+d)` and the core numbered `p`. -/
def bcol : Fin 3 → Fin 6 → Option (Fin 2) :=
  ![![none, none, none, none, none, none],
    ![none, some 0, some 1, none, some 1, some 1],
    ![none, some 0, none, some 1, some 1, some 1]]

/-- Colours of the edges inside a gadget. -/
def gcol : Gad → Gad → Option (Fin 2)
  | .inl _, .inl _ => none
  | .inl j, .inr (p, r) => bcol (j - p) r
  | .inr (p, r), .inl j => bcol (j - p) r
  | .inr (p, r), .inr (q, t) => if p = q then core r t else none

/-- Colours of the edges between a gadget and its four attachment vertices. -/
def acol : Gad → Fin 4 → Option (Fin 2)
  | .inl _, _ => some 0
  | .inr (_, r), j =>
    if r = 0 ∨ r = 1 then (if j < 3 then some 1 else none) else (if j < 2 then some 0 else none)

/-- The coloured neighbourhood of a gadget vertex. -/
def nb (x : Gad) : Fin 4 ⊕ Gad → Option (Fin 2)
  | .inl j => acol x j
  | .inr y => gcol x y

/-- The vertices of the counterexample: ten base vertices, and for every injection of `Fin 4` into
the base two gadgets, the second one with the colours exchanged. -/
abbrev Vert := Fin 10 ⊕ ((Fin 4 ↪ Fin 10) × Fin 2 × Gad)

/-- `u` and `v` are joined by an edge of colour `i`. -/
def Lk (i : Fin 2) : Vert → Vert → Prop
  | .inl _, .inl _ => False
  | .inl a, .inr (e, s, x) => ∃ j, e j = a ∧ acol x j = some (i + s)
  | .inr (e, s, x), .inl a => ∃ j, e j = a ∧ acol x j = some (i + s)
  | .inr (e, s, x), .inr (e', s', y) => (e = e' ∧ s = s') ∧ gcol x y = some (i + s)

lemma gcol_symm : ∀ x y : Gad, gcol x y = gcol y x := by decide +kernel

lemma gcol_self : ∀ x : Gad, gcol x x = none := by decide +kernel

lemma Lk_symm {i : Fin 2} {u v : Vert} (h : Lk i u v) : Lk i v u := by
  rcases u with a | ⟨e, s, x⟩ <;> rcases v with b | ⟨e', s', y⟩
  · exact h
  · exact h
  · exact h
  · obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    exact ⟨⟨rfl, rfl⟩, by rw [gcol_symm]; exact h⟩

lemma Lk_irrefl {i : Fin 2} {u : Vert} : ¬ Lk i u u := by
  rcases u with a | ⟨e, s, x⟩
  · exact id
  · rintro ⟨-, h⟩
    rw [gcol_self] at h
    cases h

lemma Lk_unique {i i' : Fin 2} {u v : Vert} (h : Lk i u v) (h' : Lk i' u v) : i = i' := by
  rcases u with a | ⟨e, s, x⟩ <;> rcases v with b | ⟨e', s', y⟩
  · exact h.elim
  · obtain ⟨j, hj, h⟩ := h
    obtain ⟨k, hk, h'⟩ := h'
    obtain rfl := e'.injective (hj.trans hk.symm)
    exact add_right_cancel (Option.some.inj (h.symm.trans h'))
  · obtain ⟨j, hj, h⟩ := h
    obtain ⟨k, hk, h'⟩ := h'
    obtain rfl := e.injective (hj.trans hk.symm)
    exact add_right_cancel (Option.some.inj (h.symm.trans h'))
  · exact add_right_cancel (Option.some.inj (h.2.symm.trans h'.2))

/-- The counterexample graph. -/
def Gr : SimpleGraph Vert where
  Adj u v := ∃ i, Lk i u v
  symm := ⟨fun _ _ ⟨i, h⟩ => ⟨i, Lk_symm h⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ => Lk_irrefl h⟩

open Classical in
/-- Its colouring. -/
noncomputable def colr (e : Gr.edgeSet) : Fin 2 :=
  if e.1 ∈ Sym2.fromRel (r := Lk 0) ⟨fun _ _ h => Lk_symm h⟩ then 0 else 1

lemma mem_nbrs (i : Fin 2) (v u : Vert) : u ∈ colorNbrs Gr colr i v ↔ Lk i v u := by
  have hc : ∀ h : Gr.Adj v u, colr ⟨s(v, u), h⟩ = i ↔ Lk i v u := by
    rintro ⟨k, hk⟩
    unfold colr
    simp only [Sym2.fromRel_prop]
    split_ifs with h0
    · exact ⟨fun h => h ▸ h0, fun h => Lk_unique h0 h⟩
    · have hk1 : k = 1 := by
        have : k ≠ 0 := fun h => h0 (h ▸ hk)
        omega
      subst hk1
      exact ⟨fun h => h ▸ hk, fun h => Lk_unique hk h⟩
  exact ⟨fun ⟨h, h'⟩ => (hc h).1 h', fun h => ⟨⟨i, h⟩, (hc ⟨i, h⟩).2 h⟩⟩

/-- The attachment vertices and the vertices of one gadget, inside the graph. -/
def loc (e : Fin 4 ↪ Fin 10) (s : Fin 2) : Fin 4 ⊕ Gad → Vert
  | .inl j => .inl (e j)
  | .inr y => .inr (e, s, y)

lemma loc_inj (e : Fin 4 ↪ Fin 10) (s : Fin 2) : Function.Injective (loc e s) := by
  rintro (j | y) (k | z) h
  · exact congrArg _ (e.injective (Sum.inl.inj h))
  · cases h
  · cases h
  · have := Sum.inr.inj h
    simp only [Prod.mk.injEq, true_and] at this
    rw [this]

lemma nbrs_gad (i : Fin 2) (e : Fin 4 ↪ Fin 10) (s : Fin 2) (x : Gad) (u : Vert) :
    u ∈ colorNbrs Gr colr i (.inr (e, s, x)) ↔ ∃ y, nb x y = some (i + s) ∧ loc e s y = u := by
  rw [mem_nbrs]
  constructor
  · rcases u with a | ⟨e', s', y⟩
    · rintro ⟨j, hj, h⟩
      exact ⟨.inl j, h, congrArg _ hj⟩
    · rintro ⟨⟨rfl, rfl⟩, h⟩
      exact ⟨.inr y, h, rfl⟩
  · rintro ⟨j | y, h, rfl⟩
    · exact ⟨j, rfl, h⟩
    · exact ⟨⟨rfl, rfl⟩, h⟩

lemma nbrs_card (i : Fin 2) (e : Fin 4 ↪ Fin 10) (s : Fin 2) (x : Gad) (p : Vert → Prop)
    [DecidablePred p] :
    {u ∈ colorNbrs Gr colr i (.inr (e, s, x)) | p u}.ncard =
      (Finset.univ.filter fun y => nb x y = some (i + s) ∧ p (loc e s y)).card := by
  have : {u ∈ colorNbrs Gr colr i (.inr (e, s, x)) | p u} =
      loc e s '' ((Finset.univ.filter fun y => nb x y = some (i + s) ∧ p (loc e s y) :
        Finset (Fin 4 ⊕ Gad)) : Set (Fin 4 ⊕ Gad)) := by
    ext u
    simp only [Set.mem_setOf_eq, nbrs_gad, Set.mem_image, Finset.coe_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨y, h, rfl⟩, hp⟩
      exact ⟨y, ⟨h, hp⟩, rfl⟩
    · rintro ⟨y, ⟨h, hp⟩, rfl⟩
      exact ⟨⟨y, h, rfl⟩, hp⟩
  rw [this, Set.ncard_image_of_injective _ (loc_inj e s), Set.ncard_coe_finset]

lemma nb_balanced : ∀ (s : Fin 2) (x : Gad),
    (Finset.univ.filter fun y => nb x y = some (0 + s)).card =
      (Finset.univ.filter fun y => nb x y = some (1 + s)).card := by decide +kernel

/-- Exchange a gadget with its colour-swapped twin. -/
def flip : Vert → Vert
  | .inl a => .inl a
  | .inr (e, s, x) => .inr (e, s + 1, x)

lemma flip_flip (u : Vert) : flip (flip u) = u := by
  rcases u with a | ⟨e, s, x⟩
  · rfl
  · have : s + 1 + 1 = s := by omega
    simp [flip, this]

lemma eulerian : IsEulerian Gr colr := by
  rintro (a | ⟨e, s, x⟩)
  · have : colorNbrs Gr colr 1 (.inl a) = flip '' colorNbrs Gr colr 0 (.inl a) := by
      have key : ∀ (i i' : Fin 2) (u : Vert), i ≠ i' → Lk i (.inl a) u →
          Lk i' (.inl a) (flip u) := by
        rintro i i' (b | ⟨e, s, x⟩) hi h
        · exact h
        · obtain ⟨j, hj, h⟩ := h
          refine ⟨j, hj, ?_⟩
          rw [h]
          congr 1
          omega
      ext u
      simp only [Set.mem_image, mem_nbrs]
      constructor
      · exact fun h => ⟨flip u, key 1 0 u (by decide) h, flip_flip u⟩
      · rintro ⟨w, h, rfl⟩
        exact key 0 1 w (by decide) h
    rw [this, Set.ncard_image_of_injective _ (Function.LeftInverse.injective flip_flip)]
  · have h0 := nbrs_card 0 e s x (fun _ => True)
    have h1 := nbrs_card 1 e s x (fun _ => True)
    simp only [and_true, Set.setOf_mem_eq] at h0 h1
    rw [h0, h1]
    exact nb_balanced s x

/-- The majority condition at a gadget vertex, read off from an explicit list of its neighbours. -/
lemma local_maj {f : Vert → Fin 3} (hf : IsMajority3Partition Gr colr f) (e : Fin 4 ↪ Fin 10)
    (i : Fin 2) (x : Gad) (N : Finset (Fin 4 ⊕ Gad))
    (hN : (Finset.univ.filter fun y => nb x y = some i) = N) :
    (∑ y ∈ N, if f (loc e 0 y) = f (loc e 0 (.inr x)) then 1 else 0) ≤
      ∑ y ∈ N, if f (loc e 0 y) ≠ f (loc e 0 (.inr x)) then 1 else 0 := by
  have h := hf i (.inr (e, 0, x))
  rw [nbrs_card i e 0 x (fun u => f u = f (.inr (e, 0, x))),
    nbrs_card i e 0 x (fun u => f u ≠ f (.inr (e, 0, x)))] at h
  simp only [add_zero, ← Finset.filter_filter, hN] at h
  rw [← Finset.card_filter, ← Finset.card_filter]
  exact h

/-- No majority partition has the four attachment vertices of a gadget in one class. -/
lemma gadget {f : Vert → Fin 3} (hf : IsMajority3Partition Gr colr f) (e : Fin 4 ↪ Fin 10)
    (c : Fin 3) (he : ∀ j, f (.inl (e j)) = c) : False := by
  have hl : ∀ j, f (loc e 0 (.inl j)) = c := he
  -- the vertices `b j` are not in class `c`
  have hb : ∀ j : Fin 3, f (loc e 0 (.inr (.inl j))) ≠ c := by
    intro j hj
    have h := hf 0 (.inr (e, 0, .inl j))
    rw [nbrs_card 0 e 0 (.inl j) (fun u => f u = f (.inr (e, 0, .inl j))),
      nbrs_card 0 e 0 (.inl j) (fun u => f u ≠ f (.inr (e, 0, .inl j)))] at h
    have hj' : f (.inr (e, 0, .inl j)) = c := hj
    rw [hj'] at h
    have h1 : (Finset.univ.image (Sum.inl : Fin 4 → Fin 4 ⊕ Gad)) ⊆
        Finset.univ.filter fun y => nb (.inl j) y = some (0 + 0) ∧ f (loc e 0 y) = c := by
      intro y hy
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, hl k⟩
    have h2 : (Finset.univ.filter fun y => nb (.inl j) y = some (0 + 0) ∧ f (loc e 0 y) ≠ c) ⊆
        Finset.univ.filter fun y : Fin 4 ⊕ Gad => nb (.inl j) y = some 0 ∧ y.isRight := by
      intro y hy
      obtain ⟨-, h3, h4⟩ := Finset.mem_filter.1 hy
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h3, ?_⟩
      rcases y with k | y
      · exact absurd (hl k) h4
      · rfl
    have h3 : ∀ j : Fin 3, (Finset.univ.filter fun y : Fin 4 ⊕ Gad =>
        nb (.inl j) y = some 0 ∧ y.isRight).card = 2 := by decide +kernel
    have h4 : (Finset.univ.image (Sum.inl : Fin 4 → Fin 4 ⊕ Gad)).card = 4 := by decide
    have h5 := Finset.card_le_card h1
    have h6 := Finset.card_le_card h2
    rw [h3] at h6
    rw [h4] at h5
    omega
  -- two of them are in the same class
  obtain ⟨p, hp⟩ : ∃ p : Fin 3, f (loc e 0 (.inr (.inl (p + 1)))) =
      f (loc e 0 (.inr (.inl (p + 2)))) := by
    have h0 := hb 0
    have h1 := hb 1
    have h2 := hb 2
    by_contra hcon
    push Not at hcon
    have k0 := hcon 0
    have k1 := hcon 1
    have k2 := hcon 2
    simp only [Fin.isValue, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at k0 k1 k2
    omega
  have ht := hb (p + 1)
  -- the majority conditions in the core numbered `p`
  have P0 := local_maj hf e 0 (.inr (p, 0))
    {.inr (.inr (p, 1)), .inr (.inr (p, 2)), .inr (.inr (p, 3))} (by revert p; decide +kernel)
  have P1 := local_maj hf e 1 (.inr (p, 0)) {.inl 0, .inl 1, .inl 2} (by revert p; decide +kernel)
  have Q0 := local_maj hf e 0 (.inr (p, 1))
    {.inr (.inr (p, 0)), .inr (.inl (p + 1)), .inr (.inl (p + 2)), .inr (.inr (p, 4)),
      .inr (.inr (p, 5))} (by revert p; decide +kernel)
  have Q1 := local_maj hf e 1 (.inr (p, 1))
    {.inl 0, .inl 1, .inl 2, .inr (.inr (p, 2)), .inr (.inr (p, 3))}
    (by revert p; decide +kernel)
  have W0 := local_maj hf e 0 (.inr (p, 2)) {.inl 0, .inl 1, .inr (.inr (p, 0))}
    (by revert p; decide +kernel)
  have W1 := local_maj hf e 1 (.inr (p, 2))
    {.inr (.inr (p, 1)), .inr (.inl (p + 1)), .inr (.inr (p, 4))} (by revert p; decide +kernel)
  have X0 := local_maj hf e 0 (.inr (p, 3)) {.inl 0, .inl 1, .inr (.inr (p, 0))}
    (by revert p; decide +kernel)
  have X1 := local_maj hf e 1 (.inr (p, 3))
    {.inr (.inr (p, 1)), .inr (.inl (p + 2)), .inr (.inr (p, 5))} (by revert p; decide +kernel)
  have C0 := local_maj hf e 0 (.inr (p, 4)) {.inl 0, .inl 1, .inr (.inr (p, 1))}
    (by revert p; decide +kernel)
  have C1 := local_maj hf e 1 (.inr (p, 4))
    {.inr (.inl (p + 1)), .inr (.inl (p + 2)), .inr (.inr (p, 2))} (by revert p; decide +kernel)
  have D0 := local_maj hf e 0 (.inr (p, 5)) {.inl 0, .inl 1, .inr (.inr (p, 1))}
    (by revert p; decide +kernel)
  have D1 := local_maj hf e 1 (.inr (p, 5))
    {.inr (.inl (p + 1)), .inr (.inl (p + 2)), .inr (.inr (p, 3))} (by revert p; decide +kernel)
  have hne : p + 1 ≠ p + 2 := by omega
  simp [Finset.sum_insert, hl, ← hp, hne] at P0 P1 Q0 Q1 W0 W1 X0 X1 C0 C1 D0 D1
  generalize f (loc e 0 (.inr (.inl (p + 1)))) = t at *
  generalize f (loc e 0 (.inr (.inr (p, 0)))) = x0 at *
  generalize f (loc e 0 (.inr (.inr (p, 1)))) = x1 at *
  generalize f (loc e 0 (.inr (.inr (p, 2)))) = x2 at *
  generalize f (loc e 0 (.inr (.inr (p, 3)))) = x3 at *
  generalize f (loc e 0 (.inr (.inr (p, 4)))) = x4 at *
  generalize f (loc e 0 (.inr (.inr (p, 5)))) = x5 at *
  clear hp hl hb he hf hne
  have h4c : x4 ≠ c := by rintro rfl; revert C0; split_ifs <;> simp_all
  have h5c : x5 ≠ c := by rintro rfl; revert D0; split_ifs <;> simp_all
  have h4t : x4 ≠ t := by rintro rfl; revert C1; split_ifs <;> simp_all
  have h5t : x5 ≠ t := by rintro rfl; revert D1; split_ifs <;> simp_all
  have h0c : x0 ≠ c := by rintro rfl; revert P1; split_ifs <;> simp_all
  have h1c : x1 ≠ c := by rintro rfl; revert Q1; split_ifs <;> simp_all
  have h2c : x2 ≠ c := by rintro rfl; revert W0; split_ifs <;> simp_all
  have h3c : x3 ≠ c := by rintro rfl; revert X0; split_ifs <;> simp_all
  sorry

/-- The answer to the question is negative. -/
theorem solution : ¬ Statement := by
  intro H
  obtain ⟨f, hf⟩ := H Vert Gr colr eulerian
  obtain ⟨c, hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card
    (fun a : Fin 10 => f (.inl a)) (n := 3) (by simp)
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hc)
  exact gadget hf (S.orderEmbOfFin hcard).toEmbedding c fun j =>
    (Finset.mem_filter.1 (hS (S.orderEmbOfFin_mem hcard j))).2

end Swarm
