import Mathlib

namespace Swarm

/-- `c` is a FAT (fair and tolerant) `k`-coloring of `G` with parameter `α`
(Definition 2.1 of arXiv:2510.18494): all `k` classes are nonempty, `α ∈ [0,1]`, and every vertex
`v` has exactly `α * deg v` neighbours in each class not containing `v` and exactly `β * deg v`
neighbours in its own class, where `β = 1 - (k-1)α`. By convention `α = 0` if `k = 1`.
Here `deg v` is the number of elements of the neighbour set of `v`. -/
def IsFAT {V : Type} (G : SimpleGraph V) (k : ℕ) (α : ℝ) (c : V → Fin k) : Prop :=
  Function.Surjective c ∧ 0 ≤ α ∧ α ≤ 1 ∧ (k = 1 → α = 0) ∧
  ∀ (v : V) (i : Fin k),
    (({w | G.Adj v w ∧ c w = i} : Set V).ncard : ℝ) =
      if c v = i then (1 - ((k : ℝ) - 1) * α) * ((G.neighborSet v).ncard : ℝ)
      else α * ((G.neighborSet v).ncard : ℝ)

/-- The FAT chromatic number of `G` (Definition 2.4 of arXiv:2510.18494): the largest `k` for
which `G` admits a FAT `k`-coloring. (For a finite nonempty graph the set is nonempty and bounded
by the number of vertices, so the supremum is a maximum.) -/
noncomputable def chiFAT {V : Type} (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ (α : ℝ) (c : V → Fin k), IsFAT G k α c}

/-- Question 10 of L. Beers and R. Mulas, "Fair and Tolerant (FAT) Graph Colorings",
arXiv:2510.18494: "Given any `k ≥ 1` and `α ≤ 1/(k-1)`, can we find a graph with FAT coloring
number `k`, admitting a FAT `k`-coloring with parameter `α`?" Graphs are finite, simple,
connected and have at least two vertices, as in the paper. The complete answer: for `k ≥ 2` such
a graph exists exactly when `α` is a rational number with `0 < α ≤ 1/(k-1)`; for `k = 1` it exists
exactly when `α = 0` (the value of `α` prescribed by the paper for `k = 1`). -/
def Statement : Prop :=
  ∀ (k : ℕ) (α : ℝ), 1 ≤ k →
    ((∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        2 ≤ Fintype.card V ∧ G.Connected ∧ chiFAT G = k ∧ ∃ c : V → Fin k, IsFAT G k α c) ↔
      ((k = 1 ∧ α = 0) ∨
        (2 ≤ k ∧ 0 < α ∧ α ≤ 1 / ((k : ℝ) - 1) ∧ ∃ q : ℚ, (q : ℝ) = α)))

/-- With at least two classes, a connected graph has an edge between different classes. -/
lemma exists_cross {V : Type} {G : SimpleGraph V} (hG : G.Connected) {l : ℕ} (hl : 2 ≤ l)
    {c : V → Fin l} (hc : Function.Surjective c) : ∃ v w, G.Adj v w ∧ c v ≠ c w := by
  by_contra h
  push Not at h
  have key : ∀ v w, G.Reachable v w → c v = c w := by
    rintro v w ⟨p⟩
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (h _ _ hadj).trans ih
  obtain ⟨v, hv⟩ := hc ⟨0, by omega⟩
  obtain ⟨w, hw⟩ := hc ⟨1, by omega⟩
  have := key v w (hG.preconnected v w)
  rw [hv, hw] at this
  simp at this

/-- A cross edge gives `1 ≤ α * deg v`. -/
lemma one_le_of_cross {V : Type} [Fintype V] {G : SimpleGraph V} {l : ℕ} {α : ℝ}
    {c : V → Fin l} (h : IsFAT G l α c) {v w : V} (hvw : G.Adj v w) (hne : c v ≠ c w) :
    1 ≤ α * ((G.neighborSet v).ncard : ℝ) := by
  have h1 := h.2.2.2.2 v (c w)
  rw [ite_eq_right hne] at h1
  rw [← h1]
  have : 0 < ({x | G.Adj v x ∧ c x = c w} : Set V).ncard :=
    (Set.ncard_pos (Set.toFinite _)).2 ⟨w, hvw, rfl⟩
  exact_mod_cast this

/-- In a FAT coloring the own-class count is nonnegative. -/
lemma own_nonneg {V : Type} {G : SimpleGraph V} {l : ℕ} {α : ℝ}
    {c : V → Fin l} (h : IsFAT G l α c) (v : V) :
    0 ≤ (1 - ((l : ℝ) - 1) * α) * ((G.neighborSet v).ncard : ℝ) := by
  have h1 := h.2.2.2.2 v (c v)
  rw [ite_eq_left rfl] at h1
  rw [← h1]
  positivity

/-- For a connected `d`-regular graph, the number `l ≥ 2` of classes of a FAT coloring divides the
number of vertices and is at most `d + 1`. -/
lemma regular_bound {V : Type} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) {d : ℕ}
    (hd : ∀ v, (G.neighborSet v).ncard = d) {l : ℕ} (hl : 2 ≤ l) {α : ℝ} {c : V → Fin l}
    (h : IsFAT G l α c) : l ∣ Fintype.card V ∧ l ≤ d + 1 := by
  classical
  obtain ⟨v, w, hvw, hne⟩ := exists_cross hG hl h.1
  have h1 := one_le_of_cross h hvw hne
  have h2 := own_nonneg h v
  rw [hd] at h1 h2
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  constructor
  · have eq : ∀ i j : Fin l, (Finset.univ.filter (fun x => c x = i)).card
        = (Finset.univ.filter (fun x => c x = j)).card := by
      intro i j
      by_cases hij : i = j
      · rw [hij]
      have dc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := Finset.univ.filter (fun x => c x = i))
        (t := Finset.univ.filter (fun x => c x = j)) (fun a b => G.Adj a b)
      have e1 : ∀ a ∈ Finset.univ.filter (fun x => c x = i),
          ((Finset.bipartiteAbove (fun a b => G.Adj a b)
            (Finset.univ.filter (fun x => c x = j)) a).card : ℝ) = α * d := by
        intro a ha
        have ha' : c a = i := by simpa using ha
        have := h.2.2.2.2 a j
        rw [ite_eq_right (by rw [ha']; exact hij), hd] at this
        rw [← this, ← Set.ncard_coe_finset]
        congr 2
        ext x
        simp [Finset.bipartiteAbove, and_comm]
      have e2 : ∀ b ∈ Finset.univ.filter (fun x => c x = j),
          ((Finset.bipartiteBelow (fun a b => G.Adj a b)
            (Finset.univ.filter (fun x => c x = i)) b).card : ℝ) = α * d := by
        intro b hb
        have hb' : c b = j := by simpa using hb
        have := h.2.2.2.2 b i
        rw [ite_eq_right (by rw [hb']; exact fun e => hij e.symm), hd] at this
        rw [← this, ← Set.ncard_coe_finset]
        congr 2
        ext x
        simp [Finset.bipartiteBelow, and_comm, G.adj_comm]
      have dc' := congrArg (Nat.cast : ℕ → ℝ) dc
      rw [Nat.cast_sum, Nat.cast_sum, Finset.sum_congr rfl e1, Finset.sum_congr rfl e2,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at dc'
      have := mul_right_cancel₀ (by linarith : α * (d : ℝ) ≠ 0) dc'
      exact_mod_cast this
    have tot : Fintype.card V
        = ∑ i : Fin l, (Finset.univ.filter (fun x => c x = i)).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    rw [tot, Finset.sum_congr rfl (fun i _ => eq i ⟨0, by omega⟩)]
    simp
  · have : (l : ℝ) ≤ d + 1 := by nlinarith
    exact_mod_cast this

/-- The symmetric connection set `{±1, ..., ±m}` in `ZMod P`. -/
def S (P m : ℕ) : Finset (ZMod P) :=
  ((Finset.Icc (-(m : ℤ)) m).erase 0).image (fun z : ℤ => (z : ZMod P))

lemma S_inj {P m : ℕ} (h : 2 * m < P) {a b : ℤ} (ha : -(m : ℤ) ≤ a ∧ a ≤ m)
    (hb : -(m : ℤ) ≤ b ∧ b ≤ m) (hab : (a : ZMod P) = b) : a = b := by
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub a b P).1 hab
  have h2 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; constructor <;> omega)
  omega

lemma S_card {P m : ℕ} (h : 2 * m < P) : (S P m).card = 2 * m := by
  unfold S
  rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem (by simp), Int.card_Icc]
  · omega
  · intro a ha b hb hab
    simp only [Finset.coe_erase, Finset.coe_Icc, Set.mem_sdiff, Set.mem_Icc] at ha hb
    exact S_inj h ha.1 hb.1 hab

lemma S_zero {P m : ℕ} (h : 2 * m < P) : (0 : ZMod P) ∉ S P m := by
  intro h0
  simp only [S, Finset.mem_image, Finset.mem_erase, Finset.mem_Icc] at h0
  obtain ⟨a, ⟨ha0, ha⟩, h1⟩ := h0
  exact ha0 (S_inj h ha ⟨by omega, by omega⟩ (by simpa using h1))

lemma S_neg {P m : ℕ} {x : ZMod P} (h : x ∈ S P m) : -x ∈ S P m := by
  simp only [S, Finset.mem_image, Finset.mem_erase, Finset.mem_Icc] at h ⊢
  obtain ⟨a, ⟨ha0, ha⟩, h1⟩ := h
  exact ⟨-a, ⟨by omega, by omega, by omega⟩, by rw [← h1]; push_cast; rfl⟩

lemma S_one {P m : ℕ} (h : 1 ≤ m) : (1 : ZMod P) ∈ S P m := by
  simp only [S, Finset.mem_image, Finset.mem_erase, Finset.mem_Icc]
  exact ⟨1, ⟨by omega, by omega, by omega⟩, by simp⟩

/-- The graph on `Fin k × ZMod P` with connection set `{±1..±p}` between different classes and
`{±1..±r}` inside a class. -/
def H (k P p r : ℕ) (hr : 2 * r < P) : SimpleGraph (Fin k × ZMod P) where
  Adj u v := (u.1 ≠ v.1 ∧ v.2 - u.2 ∈ S P p) ∨ (u.1 = v.1 ∧ v.2 - u.2 ∈ S P r)
  symm := ⟨by
    rintro u v (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact Or.inl ⟨h.symm, by simpa using S_neg h'⟩
    · exact Or.inr ⟨h.symm, by simpa using S_neg h'⟩⟩
  loopless := ⟨by
    rintro u (⟨h, _⟩ | ⟨_, h⟩)
    · exact h rfl
    · rw [sub_self] at h; exact S_zero hr h⟩

lemma H_count {k P p r : ℕ} (hr : 2 * r < P) (hp : 2 * p < P) (v : Fin k × ZMod P) (i : Fin k) :
    ({w | (H k P p r hr).Adj v w ∧ w.1 = i} : Set (Fin k × ZMod P)).ncard
      = if v.1 = i then 2 * r else 2 * p := by
  have key : ∀ T : Finset (ZMod P),
      ((fun x => (i, v.2 + x)) '' (T : Set (ZMod P)) : Set (Fin k × ZMod P)).ncard = T.card := by
    intro T
    rw [Set.ncard_image_of_injective _ (by intro a b h; simpa using h), Set.ncard_coe_finset]
  split_ifs with h
  · rw [← S_card hr, ← key]
    congr 1
    ext ⟨j, y⟩
    simp only [H, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, _⟩ | ⟨_, h2⟩, h3⟩
      · exact absurd (h.trans h3.symm) h1
      · exact ⟨y - v.2, h2, h3.symm, by ring⟩
    · rintro ⟨x, hx, h1, h2⟩
      exact ⟨Or.inr ⟨h.trans h1, by rw [← h2]; simpa using hx⟩, h1.symm⟩
  · rw [← S_card hp, ← key]
    congr 1
    ext ⟨j, y⟩
    simp only [H, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, h2⟩ | ⟨h1, _⟩, h3⟩
      · exact ⟨y - v.2, h2, h3.symm, by ring⟩
      · exact absurd (h1.trans h3) h
    · rintro ⟨x, hx, h1, h2⟩
      exact ⟨Or.inl ⟨fun e => h (e.trans h1.symm), by rw [← h2]; simpa using hx⟩, h1.symm⟩

lemma H_degree {k P p r : ℕ} [NeZero P] (hr : 2 * r < P) (hp : 2 * p < P)
    (v : Fin k × ZMod P) :
    ((H k P p r hr).neighborSet v).ncard = 2 * r + (k - 1) * (2 * p) := by
  classical
  have h1 : ((H k P p r hr).neighborSet v).ncard
      = ∑ i : Fin k, ({w | (H k P p r hr).Adj v w ∧ w.1 = i} : Set (Fin k × ZMod P)).ncard := by
    rw [Set.ncard_eq_toFinset_card',
      Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
        (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  rw [h1, Finset.sum_congr rfl (fun i _ => H_count hr hp v i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ v.1), ite_eq_left rfl,
    Finset.sum_congr rfl (g := fun _ => 2 * p)
      (fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi).symm)]
  simp [Finset.card_erase_of_mem]

lemma reach_mul {k P : ℕ} {G : SimpleGraph (Fin k × ZMod P)} {i : Fin k} {g : ZMod P}
    (h : ∀ x, G.Reachable (i, x) (i, x + g)) (n : ℕ) (x : ZMod P) :
    G.Reachable (i, x) (i, x + n * g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := ih.trans (h _)
    convert this using 2
    push_cast; ring

lemma reach_all {k P : ℕ} [Fact P.Prime] {G : SimpleGraph (Fin k × ZMod P)} {i : Fin k}
    {g : ZMod P} (hg : g ≠ 0) (h : ∀ x, G.Reachable (i, x) (i, x + g)) (x y : ZMod P) :
    G.Reachable (i, x) (i, y) := by
  have := reach_mul h ((y - x) / g).val x
  rwa [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hg, add_sub_cancel] at this

lemma H_connected {k P p r : ℕ} [Fact P.Prime] (hr : 2 * r < P) (hP : 2 < P) (hk : 1 ≤ k)
    (h : (k = 1 ∧ 1 ≤ r) ∨ (2 ≤ k ∧ 1 ≤ p)) : (H k P p r hr).Connected := by
  have : Nonempty (Fin k × ZMod P) := ⟨(⟨0, by omega⟩, 0)⟩
  refine ⟨?_⟩
  rintro ⟨i, x⟩ ⟨j, y⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1
    obtain rfl : i = j := Subsingleton.elim _ _
    refine reach_all (g := 1) one_ne_zero (fun z => SimpleGraph.Adj.reachable ?_) x y
    exact Or.inr ⟨rfl, by simpa using S_one h2⟩
  · have step : ∀ (a b : Fin k), a ≠ b → ∀ z, (H k P p r hr).Reachable (a, z) (b, z + 1) :=
      fun a b hab z => SimpleGraph.Adj.reachable (Or.inl ⟨hab, by simpa using S_one h2⟩)
    have two : (2 : ZMod P) ≠ 0 := by
      intro h0
      have : ((2 : ℕ) : ZMod P) = 0 := by exact_mod_cast h0
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 P).1 this)
      omega
    have same : ∀ (a : Fin k) (z z' : ZMod P), (H k P p r hr).Reachable (a, z) (a, z') := by
      intro a
      have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 h1
      obtain ⟨b, hb⟩ := exists_ne a
      refine reach_all two (fun z => ?_)
      have := (step a b hb.symm z).trans (step b a hb _)
      rwa [add_assoc, one_add_one_eq_two] at this
    by_cases hij : i = j
    · subst hij; exact same _ _ _
    · exact (step i j hij x).trans (same _ _ _)

/-- The construction: `α = p/q` with `(k-1)p ≤ q`. -/
lemma construct {k p q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) (hpq : (k - 1) * p ≤ q)
    (h : (k = 1 ∧ p = 0) ∨ (2 ≤ k ∧ 1 ≤ p)) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      2 ≤ Fintype.card V ∧ G.Connected ∧ chiFAT G = k ∧
        ∃ c : V → Fin k, IsFAT G k ((p : ℝ) / q) c := by
  obtain ⟨P, hPq, hP⟩ := Nat.exists_infinite_primes (2 * q + 2)
  have : Fact P.Prime := ⟨hP⟩
  obtain ⟨r, hrq⟩ : ∃ r, r + (k - 1) * p = q := ⟨q - (k - 1) * p, by omega⟩
  have hr : 2 * r < P := by omega
  have hple : p ≤ q := by
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · omega
    · exact le_trans (Nat.le_mul_of_pos_left p (by omega)) hpq
  have hp : 2 * p < P := by omega
  have hdeg : ∀ v, ((H k P p r hr).neighborSet v).ncard = 2 * q := by
    intro v
    rw [H_degree hr hp v, ← hrq]; ring
  have hconn : (H k P p r hr).Connected := by
    refine H_connected hr (by omega) hk ?_
    rcases h with ⟨h1, h2⟩ | h
    · left; subst h1; exact ⟨rfl, by simp at hrq; omega⟩
    · right; exact h
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hfat : IsFAT (H k P p r hr) k ((p : ℝ) / q) Prod.fst := by
    refine ⟨fun i => ⟨(i, 0), rfl⟩, by positivity, ?_, ?_, ?_⟩
    · rw [div_le_one hq0]; exact_mod_cast hple
    · intro h1
      rcases h with ⟨_, h2⟩ | ⟨h2, _⟩
      · simp [h2]
      · omega
    · intro v i
      rw [H_count hr hp v i, hdeg v]
      split_ifs
      · have e : (r : ℝ) + ((k : ℝ) - 1) * p = q := by
          rw [← hrq]; push_cast [Nat.cast_sub hk]; ring
        push_cast
        field_simp
        linarith
      · push_cast
        field_simp
  have hcard : Fintype.card (Fin k × ZMod P) = k * P := by
    simp [ZMod.card]
  refine ⟨Fin k × ZMod P, inferInstance, H k P p r hr, ?_, hconn, ?_, _, hfat⟩
  · rw [hcard]; nlinarith
  · refine IsGreatest.csSup_eq ⟨⟨_, _, hfat⟩, ?_⟩
    rintro l ⟨α, c, hc⟩
    by_cases hl : 2 ≤ l
    · obtain ⟨h1, h2⟩ := regular_bound hconn hdeg hl hc
      rw [hcard] at h1
      have cop : Nat.Coprime l P :=
        (hP.coprime_iff_not_dvd.2 fun hd => by
          have := Nat.le_of_dvd (by omega) hd
          omega).symm
      exact Nat.le_of_dvd (by omega) (cop.dvd_of_dvd_mul_right h1)
    · omega

theorem solution : Statement := by
  intro k α hk
  constructor
  · rintro ⟨V, _, G, -, hG, -, c, hc⟩
    by_cases h1 : k = 1
    · exact Or.inl ⟨h1, hc.2.2.2.1 h1⟩
    have h2 : 2 ≤ k := by omega
    right
    obtain ⟨v, w, hvw, hne⟩ := exists_cross hG h2 hc.1
    have a1 := one_le_of_cross hc hvw hne
    have a2 := own_nonneg hc v
    have a3 := hc.2.2.2.2 v (c w)
    rw [ite_eq_right hne] at a3
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast h2
    have hd0 : (0 : ℝ) ≤ ((G.neighborSet v).ncard : ℝ) := by positivity
    have hd : (0 : ℝ) < ((G.neighborSet v).ncard : ℝ) := by
      rcases hd0.eq_or_lt with h | h
      · rw [← h] at a1; norm_num at a1
      · exact h
    refine ⟨h2, ?_, ?_, ?_⟩
    · exact pos_of_mul_pos_left (by linarith) hd0
    · have := nonneg_of_mul_nonneg_left a2 hd
      rw [le_div_iff₀ (by linarith)]
      linarith
    · refine ⟨(({x | G.Adj v x ∧ c x = c w} : Set V).ncard : ℚ) / ((G.neighborSet v).ncard : ℚ), ?_⟩
      push_cast
      rw [a3]
      field_simp
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3, q, rfl⟩)
    · have := construct (k := k) (p := 0) (q := 1) hk le_rfl (by simp) (Or.inl ⟨h1, rfl⟩)
      simpa [h2] using this
    · have q0 : 0 < q := by exact_mod_cast h2
      have hn : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_pos.2 q0).le
      have hnpos := Rat.num_pos.2 q0
      have eq : (q : ℝ) = ((q.num.toNat : ℕ) : ℝ) / (q.den : ℝ) := by
        have h5 : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by exact_mod_cast hn
        rw [h5]; exact_mod_cast (Rat.num_div_den q).symm
      rw [eq] at h3 ⊢
      have hden : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast h1
      refine construct hk q.den_pos ?_ (Or.inr ⟨h1, by omega⟩)
      rw [div_le_div_iff₀ hden (by linarith)] at h3
      have : (((k - 1) * q.num.toNat : ℕ) : ℝ) ≤ (q.den : ℕ) := by
        push_cast [Nat.cast_sub hk]; linarith
      exact_mod_cast this

end Swarm
