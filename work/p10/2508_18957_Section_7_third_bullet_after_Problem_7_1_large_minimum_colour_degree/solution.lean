import Mathlib

namespace Swarm

/-- The neighbours of `v` joined to `v` by an edge of colour `i`, in the graph `G` whose
edges are coloured by `c` with two colours. -/
def colorNbrs {V : Type} (G : SimpleGraph V) (c : G.edgeSet → Fin 2) (i : Fin 2) (v : V) :
    Set V :=
  {u | ∃ h : G.Adj v u, c ⟨s(v, u), h⟩ = i}

/-- A partition of the vertices into three (possibly empty) classes, given by the map `f`
sending a vertex to its class, is a majority 3-partition if for each colour `i` every vertex
`v` has at most as many edges of colour `i` to vertices in its own class as to vertices outside
its own class. -/
def IsMajority3Partition {V : Type} (G : SimpleGraph V) (c : G.edgeSet → Fin 2)
    (f : V → Fin 3) : Prop :=
  ∀ (i : Fin 2) (v : V),
    {u ∈ colorNbrs G c i v | f u = f v}.ncard ≤ {u ∈ colorNbrs G c i v | f u ≠ f v}.ncard

/-- Bang-Jensen, Pirot, Yeo, "Vertex-partitions of 2-edge-colored graphs" (arXiv:2508.18957),
Section 7, third question after Problem 7.1, asserted in the affirmative: there is an integer `k`
such that every (finite, simple) 2-edge-coloured graph `G` in which every vertex has red and blue
degree at least `k` has a majority 3-partition. -/
def Statement : Prop :=
  ∃ k : ℕ, ∀ (V : Type) [Finite V] (G : SimpleGraph V) (c : G.edgeSet → Fin 2),
    (∀ (i : Fin 2) (v : V), k ≤ (colorNbrs G c i v).ncard) →
      ∃ f : V → Fin 3, IsMajority3Partition G c f

/-- The base vertices. -/
abbrev Base (k : ℕ) := Fin (6 * k + 7)

/-- The attachment sets of the gadgets. -/
abbrev Att (k : ℕ) := {S : Finset (Base k) // S.card = 2 * k + 3}

/-- The vertices of one gadget: the parts `P`, `Q`, `W`. -/
abbrev Gad (k : ℕ) := Fin (2 * k + 1) ⊕ Fin (2 * k + 1) ⊕ Fin (2 * k + 2)

/-- The vertices of the counterexample. -/
abbrev Vert (k : ℕ) := Base k ⊕ (Att k × Gad k)

/-- Colours inside a gadget (0 is red, 1 is blue). -/
def gcol {k : ℕ} : Gad k → Gad k → Option (Fin 2)
  | .inl _, .inl _ => none
  | .inl _, .inr _ => some 0
  | .inr _, .inl _ => some 0
  | .inr (.inl _), .inr (.inr _) => some 1
  | .inr (.inr _), .inr (.inl _) => some 1
  | .inr (.inl _), .inr (.inl _) => none
  | .inr (.inr _), .inr (.inr _) => none

/-- Colour of the edges from a gadget vertex to the attachment set. -/
def acol {k : ℕ} : Gad k → Fin 2
  | .inl _ => 1
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

/-- The colour of the pair, or `none` for a non-edge. -/
def link {k : ℕ} : Vert k → Vert k → Option (Fin 2)
  | .inl _, .inl _ => none
  | .inl a, .inr (S, x) => if a ∈ S.1 then some (acol x) else none
  | .inr (S, x), .inl a => if a ∈ S.1 then some (acol x) else none
  | .inr (S, x), .inr (T, y) => if S = T then gcol x y else none

lemma gcol_symm {k : ℕ} (x y : Gad k) : gcol x y = gcol y x := by
  rcases x with x | x | x <;> rcases y with y | y | y <;> rfl

lemma link_symm {k : ℕ} (u v : Vert k) : link u v = link v u := by
  rcases u with a | ⟨S, x⟩ <;> rcases v with b | ⟨T, y⟩ <;> simp only [link]
  rw [gcol_symm x y]
  simp only [eq_comm]

lemma link_self {k : ℕ} (u : Vert k) : link u u = none := by
  rcases u with a | ⟨S, x | x | x⟩ <;> simp [link, gcol]

/-- The counterexample graph. -/
def Gr (k : ℕ) : SimpleGraph (Vert k) where
  Adj u v := link u v ≠ none
  symm := ⟨fun u v h => by rwa [link_symm v u]⟩
  loopless := ⟨fun u h => h (link_self u)⟩

/-- Its colouring. -/
def colr (k : ℕ) (e : (Gr k).edgeSet) : Fin 2 :=
  Sym2.lift ⟨fun u v => (link u v).getD 0, fun u v => congrArg (Option.getD · 0) (link_symm u v)⟩ e.1

lemma mem_nbrs {k : ℕ} (i : Fin 2) (v u : Vert k) :
    u ∈ colorNbrs (Gr k) (colr k) i v ↔ link v u = some i := by
  constructor
  · rintro ⟨h, hc⟩
    have h' : link v u ≠ none := h
    have hc' : (link v u).getD 0 = i := hc
    cases hl : link v u with
    | none => exact absurd hl h'
    | some j => rw [hl] at hc'; simpa using hc'
  · intro h
    have h' : link v u ≠ none := by rw [h]; simp
    refine ⟨h', ?_⟩
    change (link v u).getD 0 = i
    rw [h]; rfl

/-- A lower bound for a colour degree from an injective family of neighbours. -/
lemma deg_ge {k m : ℕ} (i : Fin 2) (v : Vert k) (g : Fin m → Vert k)
    (hg : Function.Injective g) (h : ∀ j, link v (g j) = some i) (hm : k ≤ m) :
    k ≤ (colorNbrs (Gr k) (colr k) i v).ncard := by
  have h1 : Set.range g ⊆ colorNbrs (Gr k) (colr k) i v := by
    rintro _ ⟨j, rfl⟩
    exact (mem_nbrs i v _).2 (h j)
  have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
  rw [← Set.image_univ, Set.ncard_image_of_injective _ hg, Set.ncard_univ, Nat.card_fin] at h2
  omega

/-- Every base vertex lies in some attachment set. -/
lemma exists_att {k : ℕ} (a : Base k) : ∃ S : Att k, a ∈ S.1 := by
  obtain ⟨S, h1, -, h3⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ ({a} : Finset (Base k))) (n := 2 * k + 3) (by simp)
    (by simp; omega)
  exact ⟨⟨S, h3⟩, h1 (by simp)⟩

lemma deg_all {k : ℕ} (i : Fin 2) (v : Vert k) :
    k ≤ (colorNbrs (Gr k) (colr k) i v).ncard := by
  rcases v with a | ⟨S, x⟩
  · obtain ⟨S, hS⟩ := exists_att a
    fin_cases i
    · exact deg_ge 0 _ (fun j : Fin (2 * k + 2) => .inr (S, .inr (.inr j)))
        (fun a b h => by simpa using h) (fun j => by simp [link, acol, hS]) (by omega)
    · exact deg_ge 1 _ (fun j : Fin (2 * k + 1) => .inr (S, .inl j))
        (fun a b h => by simpa using h) (fun j => by simp [link, acol, hS]) (by omega)
  · have key : ∀ i, acol x = i → k ≤ (colorNbrs (Gr k) (colr k) i (.inr (S, x))).ncard := by
      intro i hi
      exact deg_ge i _ (fun j : Fin (2 * k + 3) => .inl (S.1.orderEmbOfFin S.2 j))
        (fun a b h => by simpa using h)
        (fun j => by simp [link, hi, Finset.orderEmbOfFin_mem]) (by omega)
    rcases x with x | x | x <;> fin_cases i
    · exact deg_ge 0 _ (fun j : Fin (2 * k + 1) => .inr (S, .inr (.inl j)))
        (fun a b h => by simpa using h) (fun j => by simp [link, gcol]) (by omega)
    · exact key 1 rfl
    · exact deg_ge 0 _ (fun j : Fin (2 * k + 1) => .inr (S, .inl j))
        (fun a b h => by simpa using h) (fun j => by simp [link, gcol]) (by omega)
    · exact key 1 rfl
    · exact key 0 rfl
    · exact deg_ge 1 _ (fun j : Fin (2 * k + 1) => .inr (S, .inr (.inl j)))
        (fun a b h => by simpa using h) (fun j => by simp [link, gcol]) (by omega)

/-- The counting consequence of the majority condition used throughout. -/
lemma count {k : ℕ} {f : Vert k → Fin 3} (hf : IsMajority3Partition (Gr k) (colr k) f)
    (i : Fin 2) (v : Vert k) (A B : Finset (Vert k))
    (hA : ∀ u ∈ A, link v u = some i ∧ f u = f v)
    (hB : ∀ u, link v u = some i → f u ≠ f v → u ∈ B) : A.card ≤ B.card := by
  have h := hf i v
  have h1 : (A : Set (Vert k)) ⊆ {u ∈ colorNbrs (Gr k) (colr k) i v | f u = f v} :=
    fun u hu => ⟨(mem_nbrs i v u).2 (hA u hu).1, (hA u hu).2⟩
  have h2 : {u ∈ colorNbrs (Gr k) (colr k) i v | f u ≠ f v} ⊆ (B : Set (Vert k)) :=
    fun u hu => hB u ((mem_nbrs i v u).1 hu.1) hu.2
  have h3 := Set.ncard_le_ncard h1 (Set.toFinite _)
  have h4 := Set.ncard_le_ncard h2 (Set.toFinite _)
  rw [Set.ncard_coe_finset] at h3 h4
  omega

/-- No labelling with an attachment set inside one class is a majority partition. -/
lemma gadget {k : ℕ} {f : Vert k → Fin 3} (hf : IsMajority3Partition (Gr k) (colr k) f)
    (S : Att k) (c : Fin 3) (hS : ∀ a ∈ S.1, f (.inl a) = c) : False := by
  classical
  let P : Fin (2 * k + 1) → Vert k := fun j => .inr (S, .inl j)
  let Q : Fin (2 * k + 1) → Vert k := fun j => .inr (S, .inr (.inl j))
  let W : Fin (2 * k + 2) → Vert k := fun j => .inr (S, .inr (.inr j))
  have iP : Function.Injective P := fun a b h => by simpa [P] using h
  have iQ : Function.Injective Q := fun a b h => by simpa [Q] using h
  have iW : Function.Injective W := fun a b h => by simpa [W] using h
  have cS : (S.1.image (Sum.inl : Base k → Vert k)).card = 2 * k + 3 := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, S.2]
  have cP : (Finset.univ.image P).card = 2 * k + 1 := by
    rw [Finset.card_image_of_injective _ iP]; simp
  have cQ : (Finset.univ.image Q).card = 2 * k + 1 := by
    rw [Finset.card_image_of_injective _ iQ]; simp
  have cW : (Finset.univ.image W).card = 2 * k + 2 := by
    rw [Finset.card_image_of_injective _ iW]; simp
  -- no gadget vertex is in class `c`
  have hP : ∀ j, f (P j) ≠ c := by
    intro j hj
    have := count hf 1 (P j) (S.1.image Sum.inl) ∅
      (by
        intro u hu
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
        exact ⟨by simp [P, link, acol, ha], by rw [hS a ha, hj]⟩)
      (by
        rintro (a | ⟨T, x | x | x⟩) h1 h2
        · have ha : a ∈ S.1 := by
            by_contra hn
            simp [P, link, hn] at h1
          exact absurd ((hS a ha).trans hj.symm) h2
        all_goals simp [P, link, gcol] at h1)
    simp only [cS, Finset.card_empty] at this
    omega
  have hQ : ∀ j, f (Q j) ≠ c := by
    intro j hj
    have := count hf 1 (Q j) (S.1.image Sum.inl) (Finset.univ.image W)
      (by
        intro u hu
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
        exact ⟨by simp [Q, link, acol, ha], by rw [hS a ha, hj]⟩)
      (by
        rintro (a | ⟨T, x | x | x⟩) h1 h2
        · have ha : a ∈ S.1 := by
            by_contra hn
            simp [Q, link, hn] at h1
          exact absurd ((hS a ha).trans hj.symm) h2
        all_goals simp [Q, W, link, gcol] at h1 ⊢
        simp [h1])
    rw [cS, cW] at this
    omega
  have hW : ∀ j, f (W j) ≠ c := by
    intro j hj
    have := count hf 0 (W j) (S.1.image Sum.inl) (Finset.univ.image P)
      (by
        intro u hu
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
        exact ⟨by simp [W, link, acol, ha], by rw [hS a ha, hj]⟩)
      (by
        rintro (a | ⟨T, x | x | x⟩) h1 h2
        · have ha : a ∈ S.1 := by
            by_contra hn
            simp [W, link, hn] at h1
          exact absurd ((hS a ha).trans hj.symm) h2
        all_goals simp [P, W, link, gcol] at h1 ⊢
        simp [h1])
    rw [cS, cP] at this
    omega
  -- the majority class `m` of `P`
  let N : Fin 3 → ℕ := fun x => (Finset.univ.filter fun j => f (P j) = x).card
  have hsum : N 0 + N 1 + N 2 = 2 * k + 1 := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin (2 * k + 1))))
      (t := (Finset.univ : Finset (Fin 3))) (f := fun j => f (P j)) (fun _ _ => by simp)
    rw [Fin.sum_univ_three] at h
    simpa [N] using h.symm
  have hNc : N c = 0 := by
    simp only [N, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun j _ => hP j
  obtain ⟨m, hmc, hm⟩ : ∃ m, m ≠ c ∧ 2 * k + 1 < 2 * N m := by
    by_contra hcon
    push Not at hcon
    have h0 := hcon 0
    have h1 := hcon 1
    have h2 := hcon 2
    fin_cases c <;> simp at h0 h1 h2 hNc <;> omega
  -- no vertex of `Q` is in class `m`
  have hQm : ∀ j, f (Q j) ≠ m := by
    intro j hj
    have := count hf 0 (Q j) ((Finset.univ.filter fun i => f (P i) = m).image P)
      ((Finset.univ.filter fun i => ¬ f (P i) = m).image P)
      (by
        intro u hu
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
        exact ⟨by simp [P, Q, link, gcol], by rw [(Finset.mem_filter.1 ha).2, hj]⟩)
      (by
        rintro (a | ⟨T, x | x | x⟩) h1 h2
        · simp [Q, link, acol] at h1
        · have hT : S = T := by
            by_contra hn
            simp [Q, link, hn] at h1
          subst hT
          rw [hj] at h2
          exact Finset.mem_image.2 ⟨x, by simpa [P] using h2, rfl⟩
        all_goals simp [Q, link, gcol] at h1)
    rw [Finset.card_image_of_injective _ iP, Finset.card_image_of_injective _ iP] at this
    have h3 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * k + 1)))) (fun i => f (P i) = m)
    rw [Finset.card_univ, Fintype.card_fin] at h3
    simp only [N] at hm
    omega
  have third : ∀ x y : Fin 3, x ≠ c → x ≠ m → y ≠ c → y ≠ m → x = y := by
    intro x y; omega
  -- all of `W` is in class `m`
  have hWm : ∀ j, f (W j) = m := by
    intro j
    by_contra hj
    have := count hf 1 (W j) (Finset.univ.image Q) ∅
      (by
        intro u hu
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hu
        exact ⟨by simp [Q, W, link, gcol], third _ _ (hQ a) (hQm a) (hW j) hj⟩)
      (by
        rintro (a | ⟨T, x | x | x⟩) h1 h2
        · simp [W, link, acol] at h1
        · simp [W, link, gcol] at h1
        · have hT : S = T := by
            by_contra hn
            simp [W, link, hn] at h1
          subst hT
          exact absurd (third _ _ (hQ x) (hQm x) (hW j) hj) h2
        · simp [W, link, gcol] at h1)
    simp only [cQ, Finset.card_empty] at this
    omega
  -- so no vertex of `P` is in class `m`
  have hPm : ∀ j, f (P j) ≠ m := by
    intro j hj
    have := count hf 0 (P j) (Finset.univ.image W) (Finset.univ.image Q)
      (by
        intro u hu
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hu
        exact ⟨by simp [P, W, link, gcol], by rw [hWm a, hj]⟩)
      (by
        rintro (a | ⟨T, x | x | x⟩) h1 h2
        · simp [P, link, acol] at h1
        · simp [P, link, gcol] at h1
        · have hT : S = T := by
            by_contra hn
            simp [P, link, hn] at h1
          subst hT
          exact Finset.mem_image.2 ⟨x, by simp, rfl⟩
        · have hT : S = T := by
            by_contra hn
            simp [P, link, hn] at h1
          subst hT
          exact absurd ((hWm x).trans hj.symm) h2)
    rw [cW, cQ] at this
    omega
  have : N m = 0 := by
    simp only [N, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun j _ => hPm j
  omega

/-- The answer to the question is negative. -/
theorem solution : ¬ Statement := by
  rintro ⟨k, hk⟩
  obtain ⟨f, hf⟩ := hk (Vert k) (Gr k) (colr k) deg_all
  obtain ⟨c, hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card
    (fun a : Base k => f (.inl a)) (n := 2 * k + 2) (by simp; omega)
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hc)
  exact gadget hf ⟨S, hcard⟩ c fun a ha => (Finset.mem_filter.1 (hS ha)).2

end Swarm
