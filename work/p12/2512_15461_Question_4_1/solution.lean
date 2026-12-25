import Mathlib

/-!
Question 4.1 of J. Barát, A. Freschi, G. Tóth, *Matchings avoiding ordered patterns*,
arXiv:2512.15461, has a negative answer: it fails for `k = 3`, `n = 6`.
-/

namespace Swarm

/-- An ordered graph `G` on `n` vertices contains a copy of the ordered graph `H` on `m` vertices
if there is an order preserving injection of the vertices that maps edges to edges. -/
def ContainsCopy {n m : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)) : Prop :=
  ∃ f : Fin m ↪o Fin n, ∀ a b, H.Adj a b → G.Adj (f a) (f b)

/-- `exOrd n F` is `ex_<(n, F)`: the maximum number of edges of an ordered graph on `n` vertices
that contains no copy of any member of the family `F` of ordered graphs on `m` vertices. -/
noncomputable def exOrd (n : ℕ) {m : ℕ} (F : Set (SimpleGraph (Fin m))) : ℕ :=
  sSup {c | ∃ G : SimpleGraph (Fin n), (∀ H ∈ F, ¬ ContainsCopy G H) ∧ G.edgeSet.ncard = c}

/-- The edges `xy` and `uv` (with `x < y`, `u < v`) are separated: the intervals `[x, y]` and
`[u, v]` are disjoint. -/
def Separated {m : ℕ} (x y u v : Fin m) : Prop := Disjoint (Set.Icc x y) (Set.Icc u v)

/-- The edges `xy` and `uv` (with `x < y`, `u < v`) are nested: one of the intervals `[x, y]`,
`[u, v]` contains the other. -/
def Nested {m : ℕ} (x y u v : Fin m) : Prop :=
  Set.Icc u v ⊆ Set.Icc x y ∨ Set.Icc x y ⊆ Set.Icc u v

/-- The edges `xy` and `uv` are crossing: neither separated nor nested. -/
def Crossing {m : ℕ} (x y u v : Fin m) : Prop := ¬ Separated x y u v ∧ ¬ Nested x y u v

/-- The `k`-edge matchings, as ordered graphs on their `2k` vertices (every vertex has exactly one
neighbour), in which every pair of distinct (hence vertex-disjoint) edges satisfies `P`. -/
def matchingsWith (k : ℕ) (P : Fin (2 * k) → Fin (2 * k) → Fin (2 * k) → Fin (2 * k) → Prop) :
    Set (SimpleGraph (Fin (2 * k))) :=
  {H | (∀ v, ∃! w, H.Adj v w) ∧
    ∀ x y u v, x < y → u < v → H.Adj x y → H.Adj u v →
      x ≠ u → x ≠ v → y ≠ u → y ≠ v → P x y u v}

/-- `Nest-M_k`: the nested `k`-matching. -/
def nestM (k : ℕ) : Set (SimpleGraph (Fin (2 * k))) := matchingsWith k Nested

/-- `Cross-M_k`: the crossing `k`-matching. -/
def crossM (k : ℕ) : Set (SimpleGraph (Fin (2 * k))) := matchingsWith k Crossing

/-- `¬Sep-M_k`: the `k`-matchings in which no pair of edges is separated. -/
def notSepM (k : ℕ) : Set (SimpleGraph (Fin (2 * k))) :=
  matchingsWith k (fun x y u v => ¬ Separated x y u v)

/-- Question 4.1 of Barát, Freschi and Tóth, *Matchings avoiding ordered patterns*
(arXiv:2512.15461), read as an assertion: for all positive integers `k` and all `n ≥ 2k`,
`ex_<(n, {Nest-M_k, Cross-M_k}) = ex_<(n, ¬Sep-M_k)`. -/
def Statement : Prop :=
  ∀ k n : ℕ, 1 ≤ k → 2 * k ≤ n → exOrd n (nestM k ∪ crossM k) = exOrd n (notSepM k)

lemma separated_iff {m : ℕ} {x y u v : Fin m} (h : x < y) (h' : u < v) :
    Separated x y u v ↔ y < u ∨ v < x := by
  unfold Separated
  rw [Set.disjoint_left]
  constructor
  · intro H
    by_contra hc
    push Not at hc
    rcases le_total x u with h1 | h1
    · exact H (a := u) ⟨h1, hc.1⟩ ⟨le_rfl, h'.le⟩
    · exact H (a := x) ⟨le_rfl, h.le⟩ ⟨h1, hc.2⟩
  · rintro H a ⟨h1, h2⟩ ⟨h3, h4⟩
    rcases H with H | H
    · exact absurd (h3.trans h2) (not_le.2 H)
    · exact absurd (h1.trans h4) (not_le.2 H)

lemma nested_iff {m : ℕ} {x y u v : Fin m} (h : x < y) (h' : u < v) :
    Nested x y u v ↔ (x ≤ u ∧ v ≤ y) ∨ (u ≤ x ∧ y ≤ v) := by
  unfold Nested
  rw [Set.Icc_subset_Icc_iff h'.le, Set.Icc_subset_Icc_iff h.le]

/-- An order embedding of `Fin 6` into itself is the identity. -/
lemma emb_id (f : Fin 6 ↪o Fin 6) (a : Fin 6) : f a = a := by
  have h : ∀ {x y : Fin 6}, x < y → (f x : ℕ) < f y := fun hxy => f.strictMono hxy
  have h0 := h (show (0 : Fin 6) < 1 by decide)
  have h1 := h (show (1 : Fin 6) < 2 by decide)
  have h2 := h (show (2 : Fin 6) < 3 by decide)
  have h3 := h (show (3 : Fin 6) < 4 by decide)
  have h4 := h (show (4 : Fin 6) < 5 by decide)
  have h5 := (f 5).isLt
  fin_cases a
  · exact Fin.ext (show (f 0 : ℕ) = 0 by omega)
  · exact Fin.ext (show (f 1 : ℕ) = 1 by omega)
  · exact Fin.ext (show (f 2 : ℕ) = 2 by omega)
  · exact Fin.ext (show (f 3 : ℕ) = 3 by omega)
  · exact Fin.ext (show (f 4 : ℕ) = 4 by omega)
  · exact Fin.ext (show (f 5 : ℕ) = 5 by omega)

/-- The complete graph on six vertices without the edge joining the second and the fifth. -/
def G₀ : SimpleGraph (Fin 6) := (⊤ : SimpleGraph (Fin 6)).deleteEdges {s(1, 4)}

/-- `p` pairs up six points so that all pairs are nested, in terms of the partner function. -/
def NestP (p : Fin 6 → Fin 6) : Prop :=
  ∀ x u, x < p x → u < p u → x ≠ u → (x ≤ u ∧ p u ≤ p x) ∨ (u ≤ x ∧ p x ≤ p u)

/-- `p` pairs up six points so that all pairs are crossing, in terms of the partner function. -/
def CrossP (p : Fin 6 → Fin 6) : Prop :=
  ∀ x u, x < p x → u < p u → x ≠ u →
    ¬ (p x < u ∨ p u < x) ∧ ¬ ((x ≤ u ∧ p u ≤ p x) ∨ (u ≤ x ∧ p x ≤ p u))

/-- The finite check: `p` is an involution of one of the two kinds, so it maps 1 to 4. -/
def Good (p : Fin 6 → Fin 6) : Prop :=
  (∀ v, p (p v) = v) → NestP p ∨ CrossP p → p 1 = 4

instance (p : Fin 6 → Fin 6) : Decidable (NestP p) := by unfold NestP; infer_instance
instance (p : Fin 6 → Fin 6) : Decidable (CrossP p) := by unfold CrossP; infer_instance
instance (p : Fin 6 → Fin 6) : Decidable (Good p) := by unfold Good; infer_instance

/-- `Good` for all functions with the listed first five values, a sixth value distinct from
them, and no fixed point. -/
def RowF (a b c d e : Fin 6) : Prop :=
  ∀ f : Fin 6, (f ≠ 5 ∧ f ≠ a ∧ f ≠ b ∧ f ≠ c ∧ f ≠ d ∧ f ≠ e) → Good ![a, b, c, d, e, f]

instance (a b c d e : Fin 6) : Decidable (RowF a b c d e) := by unfold RowF; infer_instance

/-- `RowF` for all fifth values that are distinct from the earlier ones and not fixed. -/
def RowE (a b c d : Fin 6) : Prop :=
  ∀ e : Fin 6, (e ≠ 4 ∧ e ≠ a ∧ e ≠ b ∧ e ≠ c ∧ e ≠ d) → RowF a b c d e

instance (a b c d : Fin 6) : Decidable (RowE a b c d) := by unfold RowE; infer_instance

/-- `RowE` for all fourth values that are distinct from the earlier ones and not fixed. -/
def RowD (a b c : Fin 6) : Prop :=
  ∀ d : Fin 6, (d ≠ 3 ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c) → RowE a b c d

instance (a b c : Fin 6) : Decidable (RowD a b c) := by unfold RowD; infer_instance

lemma partner_aux : ∀ a : Fin 6, a ≠ 0 → ∀ b : Fin 6, (b ≠ 1 ∧ b ≠ a) → ∀ c : Fin 6,
    (c ≠ 2 ∧ c ≠ a ∧ c ≠ b) → RowD a b c := by
  decide +kernel

/-- A 3-matching on six points all of whose pairs of edges are nested, or all of whose pairs are
crossing, joins the second point to the fifth. -/
lemma partner (p : Fin 6 → Fin 6) (h1 : ∀ v, p v ≠ v) (h2 : ∀ v, p (p v) = v)
    (h3 : (∀ x u, x < p x → u < p u → x ≠ u →
              (x ≤ u ∧ p u ≤ p x) ∨ (u ≤ x ∧ p x ≤ p u)) ∨
          (∀ x u, x < p x → u < p u → x ≠ u →
              ¬ (p x < u ∨ p u < x) ∧ ¬ ((x ≤ u ∧ p u ≤ p x) ∨ (u ≤ x ∧ p x ≤ p u)))) :
    p 1 = 4 := by
  have hp : p = ![p 0, p 1, p 2, p 3, p 4, p 5] := by
    funext i
    fin_cases i <;> rfl
  have inj : ∀ {x u}, x ≠ u → p x ≠ p u := fun {x u} h e => h (by rw [← h2 x, e, h2])
  have key := partner_aux (p 0) (h1 0) (p 1) ⟨h1 1, inj (by decide)⟩ (p 2) ⟨h1 2, inj (by decide), inj (by decide)⟩
    (p 3) ⟨h1 3, inj (by decide), inj (by decide), inj (by decide)⟩
    (p 4) ⟨h1 4, inj (by decide), inj (by decide), inj (by decide), inj (by decide)⟩
    (p 5) ⟨h1 5, inj (by decide), inj (by decide), inj (by decide), inj (by decide), inj (by decide)⟩
  rw [← hp] at key
  exact key h2 h3

lemma adj_of_mem {H : SimpleGraph (Fin (2 * 3))} (hH : H ∈ nestM 3 ∪ crossM 3) :
    H.Adj (1 : Fin 6) (4 : Fin 6) := by
  have hm : ∀ v, ∃! w, H.Adj v w := by
    rcases hH with h | h <;> exact h.1
  choose p hp hu using hm
  have h1 : ∀ v, p v ≠ v := fun v h => H.loopless.irrefl v (by simpa [h] using hp v)
  have h2 : ∀ v, p (p v) = v := fun v => (hu (p v) v (hp v).symm).symm
  have inj : ∀ x u, x ≠ u → p x ≠ p u := fun x u h e => h (by rw [← h2 x, e, h2])
  have key : p (1 : Fin 6) = (4 : Fin 6) := by
    refine partner p h1 h2 ?_
    have aux : ∀ x u, x < p x → u < p u → x ≠ u → x ≠ p u ∧ p x ≠ u := by
      intro x u hx hux hne
      constructor
      · intro e
        rw [e, h2] at hx
        exact lt_asymm hx hux
      · intro e
        rw [← e, h2] at hux
        exact lt_asymm hx hux
    rcases hH with h | h
    · left
      intro x u hx hux hne
      have := h.2 x (p x) u (p u) hx hux (hp x) (hp u) hne (aux x u hx hux hne).1
        (aux x u hx hux hne).2 (inj x u hne)
      exact (nested_iff hx hux).1 this
    · right
      intro x u hx hux hne
      have := h.2 x (p x) u (p u) hx hux (hp x) (hp u) hne (aux x u hx hux hne).1
        (aux x u hx hux hne).2 (inj x u hne)
      exact ⟨fun h' => this.1 ((separated_iff hx hux).2 h'),
        fun h' => this.2 ((nested_iff hx hux).2 h')⟩
  have := hp (1 : Fin 6)
  rwa [key] at this

lemma G₀_card : G₀.edgeSet.ncard = 14 := by
  have h : G₀.edgeSet = ↑(((⊤ : SimpleGraph (Fin 6)).edgeFinset).erase s(1, 4)) := by
    ext e
    simp [G₀, SimpleGraph.edgeSet_deleteEdges]
  rw [h, Set.ncard_coe_finset]
  decide +kernel

lemma lower : 14 ≤ exOrd 6 (nestM 3 ∪ crossM 3) := by
  unfold exOrd
  apply le_csSup
  · refine ⟨(Set.univ : Set (Sym2 (Fin 6))).ncard, ?_⟩
    rintro c ⟨G, -, rfl⟩
    exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  · refine ⟨G₀, ?_, G₀_card⟩
    rintro H hH ⟨f, hf⟩
    have := hf _ _ (adj_of_mem hH)
    rw [emb_id f, emb_id f] at this
    simp [G₀, SimpleGraph.deleteEdges_adj] at this

/-- The matching given by a fixed point free involution. -/
def ofInv (p : Fin 6 → Fin 6) (h1 : ∀ v, p v ≠ v) (h2 : ∀ v, p (p v) = v) :
    SimpleGraph (Fin 6) where
  Adj v w := p v = w
  symm := ⟨fun v w h => by rw [← h, h2]⟩
  loopless := ⟨fun v h => h1 v h⟩

lemma ofInv_mem (p : Fin 6 → Fin 6) (h1 : ∀ v, p v ≠ v) (h2 : ∀ v, p (p v) = v)
    (h3 : ∀ x u, x < p x → u < p u → ¬ (p x < u ∨ p u < x)) :
    ofInv p h1 h2 ∈ notSepM 3 := by
  refine ⟨fun v => ⟨p v, rfl, fun w h => Eq.symm h⟩, ?_⟩
  intro x y u v hxy huv hx hu _ _ _ _ hs
  have hx' : p x = y := hx
  have hu' : p u = v := hu
  subst hx' hu'
  exact h3 x u hxy huv ((separated_iff hxy huv).1 hs)

lemma missing (G : SimpleGraph (Fin 6)) (hG : ∀ H ∈ notSepM 3, ¬ ContainsCopy G H)
    (p : Fin 6 → Fin 6) (h1 : ∀ v, p v ≠ v) (h2 : ∀ v, p (p v) = v)
    (h3 : ∀ x u, x < p x → u < p u → ¬ (p x < u ∨ p u < x)) :
    ∃ a, ¬ G.Adj a (p a) := by
  by_contra hc
  push Not at hc
  refine hG _ (ofInv_mem p h1 h2 h3) ⟨(OrderIso.refl (Fin 6)).toOrderEmbedding, ?_⟩
  intro a b hab
  have hab' : p a = b := hab
  subst hab'
  exact hc a

lemma two_missing : ∀ a b : Fin 6,
    ((((⊤ : SimpleGraph (Fin 6)).edgeFinset).erase s(a, ![3, 4, 5, 0, 1, 2] a)).erase
      s(b, ![4, 5, 3, 2, 0, 1] b)).card = 13 := by
  decide +kernel

lemma upper : exOrd 6 (notSepM 3) ≤ 13 := by
  unfold exOrd
  apply csSup_le'
  rintro c ⟨G, hG, rfl⟩
  obtain ⟨a, ha⟩ := missing G hG ![3, 4, 5, 0, 1, 2] (by decide) (by decide) (by decide)
  obtain ⟨b, hb⟩ := missing G hG ![4, 5, 3, 2, 0, 1] (by decide) (by decide) (by decide)
  rw [← two_missing a b, ← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  intro e he
  have hne : ∀ x y, ¬ G.Adj x y → e ≠ s(x, y) := by
    rintro x y hxy rfl
    exact hxy he
  have ht : e ∈ (⊤ : SimpleGraph (Fin 6)).edgeSet := SimpleGraph.edgeSet_mono le_top he
  rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_erase, SimpleGraph.mem_edgeFinset]
  exact ⟨hne _ _ hb, hne _ _ ha, ht⟩

/-- The answer to Question 4.1 is negative: for `k = 3`, `n = 6` the left side is at least 14 and
the right side is at most 13. -/
theorem solution : ¬ Statement := by
  intro h
  have h0 := h 3 6 (by norm_num) (by norm_num)
  have h1 := lower
  have h2 := upper
  omega

end Swarm
