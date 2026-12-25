import Mathlib

namespace Swarm

open Finset

open Classical in
/-- `c` is a strong majority edge-colouring of the finite simple graph `G` with `k` colours (not necessarily
proper): for every edge `uv` and every colour `i`, the number of edges other than `uv` that share an
endpoint with `uv` and have colour `i` is at most `(d(u) + d(v)) / 2 - 1`. -/
def IsStrongMajority {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ} (c : G.edgeSet → Fin k) : Prop :=
  ∀ u v : V, G.Adj u v → ∀ i : Fin k,
    (({f : G.edgeSet | f.1 ≠ s(u, v) ∧ (u ∈ f.1 ∨ v ∈ f.1) ∧ c f = i}.ncard : ℕ) : ℚ)
      ≤ ((G.degree u : ℚ) + (G.degree v : ℚ)) / 2 - 1

/-- `Maj'(G)`: the least number of colours in a strong majority edge-colouring of `G`
(`⊤` if there is no such colouring). -/
noncomputable def majIndex {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : ∃ c : G.edgeSet → Fin k, IsStrongMajority G c), (k : ℕ∞)

open Classical in
/-- An Eulerian graph: a connected graph in which every vertex has even degree. -/
def IsEulerianGraph {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ v : V, Even (G.degree v)

/-- Conjecture 5 of S. Antoniuk, M. Prorok and N. Salia, "Strong Majority Edge-Coloring",
arXiv:2607.00212: every Eulerian graph `G` satisfies `Maj'(G) ≤ 3`. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsEulerianGraph G → majIndex G ≤ 3

/-! ### Euler tours -/

/-- `f 0, f 1, ..., f m = f 0` is a closed walk using every edge of `G` exactly once. -/
def IsTour {V : Type} (G : SimpleGraph V) (m : ℕ) (f : ℕ → V) : Prop :=
  f m = f 0 ∧ (∀ j < m, G.Adj (f j) (f (j + 1))) ∧
  (∀ i < m, ∀ j < m, s(f i, f (i + 1)) = s(f j, f (j + 1)) → i = j) ∧
  ∀ u v, G.Adj u v → ∃ j < m, s(f j, f (j + 1)) = s(u, v)

theorem exists_tour {V : Type} [Fintype V] (G : SimpleGraph V) (hG : IsEulerianGraph G) :
    ∃ m f, IsTour G m f := by
  classical
  obtain ⟨hc, he⟩ := hG
  let S : Set ℕ := {n | ∃ (u v : V) (p : G.Walk u v), p.IsTrail ∧ p.length = n}
  have hS : S.Nonempty := by
    obtain ⟨v⟩ := hc.nonempty
    exact ⟨0, v, v, SimpleGraph.Walk.nil, by simp, rfl⟩
  have hB : BddAbove S := by
    refine ⟨G.edgeFinset.card, ?_⟩
    rintro n ⟨u, v, p, hp, rfl⟩
    exact hp.length_le_card_edgeFinset
  obtain ⟨u, v, p, hp, hl⟩ := Nat.sSup_mem hS hB
  have hmax : ∀ (a b : V) (q : G.Walk a b), q.IsTrail → q.length ≤ p.length := by
    intro a b q hq
    rw [hl]
    exact le_csSup hB ⟨a, b, q, hq, rfl⟩
  have key : ∀ w, G.Adj v w → s(v, w) ∈ p.edges := by
    intro w hw
    by_contra hn
    have h1 : ((p.reverse).cons hw.symm).IsTrail := by
      rw [SimpleGraph.Walk.isTrail_cons]
      refine ⟨hp.reverse, ?_⟩
      rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap]
      exact hn
    have h2 := hmax _ _ _ h1
    simp at h2
  have huv : u = v := by
    by_contra hne
    have h1 := (hp.even_countP_edges_iff v).not
    have h2 : ¬ Even (p.edges.countP fun e ↦ v ∈ e) := by
      rw [h1]; push Not; exact ⟨hne, fun _ => rfl⟩
    apply h2
    have h3 : (p.edges.countP fun e ↦ v ∈ e) = G.degree v := by
      rw [← SimpleGraph.card_incidenceFinset_eq_degree, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup (hp.edges_nodup.filter _)]
      congr 1
      ext e
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, SimpleGraph.mem_incidenceFinset]
      constructor
      · rintro ⟨h, h'⟩
        exact ⟨p.edges_subset_edgeSet h, h'⟩
      · rintro ⟨h, h'⟩
        refine ⟨?_, h'⟩
        obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp h'
        exact key w h
    rw [h3]
    exact he v
  subst huv
  -- every edge at a visited vertex is used
  have key2 : ∀ x ∈ p.support, ∀ w, G.Adj x w → s(x, w) ∈ p.edges := by
    intro x hx w hw
    by_contra hn
    have h1 : ((p.rotate x hx).cons hw.symm).IsTrail := by
      rw [SimpleGraph.Walk.isTrail_cons]
      refine ⟨by simpa using hp, ?_⟩
      rw [(p.rotate_edges x hx).mem_iff, Sym2.eq_swap]
      exact hn
    have h2 := hmax _ _ _ h1
    simp at h2
  have key3 : ∀ x y : V, G.Walk x y → x ∈ p.support → y ∈ p.support := by
    intro x y q
    induction q with
    | nil => exact id
    | cons h _ ih => exact fun hx => ih (p.snd_mem_support_of_mem_edges (key2 _ hx _ h))
  have key4 : ∀ x, x ∈ p.support := fun x => by
    obtain ⟨q⟩ := hc.preconnected u x
    exact key3 _ _ q p.start_mem_support
  refine ⟨p.length, p.getVert, by simp, fun j hj => p.adj_getVert_succ hj, ?_, ?_⟩
  · intro i hi j hj h
    have hi' : i < p.edges.length := by simpa using hi
    have hj' : j < p.edges.length := by simpa using hj
    have : p.edges[i] = p.edges[j] := by
      rw [SimpleGraph.Walk.getElem_edges, SimpleGraph.Walk.getElem_edges]; exact h
    exact (hp.edges_nodup.getElem_inj_iff).mp this
  · intro a b hab
    exact p.mk_mem_edges_iff_exists.mp (key2 a (key4 a) b hab)

/-! ### From a colouring of the tour to a colouring of the graph -/

/-- Colour of the tour edge that enters position `j`. -/
def prv (m : ℕ) (col : ℕ → ℕ) (j : ℕ) : ℕ := if j = 0 then col (m - 1) else col (j - 1)

/-- Contribution of the visit at position `j` to the excess of colour `i`. -/
def tau (m : ℕ) (col : ℕ → ℕ) (i j : ℕ) : ℤ :=
  (if prv m col j = i then 1 else 0) + (if col j = i then 1 else 0) - 1

open Classical in
/-- Excess of colour `i` at `v`: number of edges of colour `i` at `v` minus half the degree. -/
noncomputable def exc {V : Type} (m : ℕ) (f : ℕ → V) (col : ℕ → ℕ) (v : V) (i : ℕ) : ℤ :=
  ∑ j ∈ range m, if f j = v then tau m col i j else 0

theorem shift_sum (m : ℕ) (g : ℕ → ℤ) (h : g m = g 0) :
    ∑ j ∈ range m, g (j + 1) = ∑ j ∈ range m, g j := by
  have h1 := Finset.sum_range_succ g m
  have h2 := Finset.sum_range_succ' g m
  linarith

theorem colour_graph {V : Type} [Fintype V] (G : SimpleGraph V) (m : ℕ) (f : ℕ → V) (hT : IsTour G m f)
    (col : ℕ → ℕ) (hcol : ∀ j, col j < 3)
    (H : ∀ j < m, ∀ i < 3, exc m f col (f j) i + exc m f col (f (j + 1)) i ≤ if i = col j then 1 else -1) :
    ∃ c : G.edgeSet → Fin 3, IsStrongMajority G c := by
  classical
  obtain ⟨hcl, hadj, hinj, hsurj⟩ := hT
  have hidx : ∀ e : G.edgeSet, ∃ j < m, s(f j, f (j + 1)) = e.1 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b => exact hsurj a b he
  choose idx hidm hide using hidx
  refine ⟨fun e => ⟨col (idx e), hcol _⟩, ?_⟩
  intro u v huv i
  let I : Prop → ℤ := fun P => if P then 1 else 0
  let E : ℕ → Sym2 V := fun j => s(f j, f (j + 1))
  let N : V → ℤ := fun w => ∑ j ∈ range m, I (f j = w)
  let D : V → ℤ := fun w => ∑ j ∈ range m, I (w ∈ E j ∧ col j = i)
  have hmem : ∀ w, ∀ j < m, ∀ P : Prop, I (w ∈ E j ∧ P) = I (f j = w ∧ P) + I (f (j + 1) = w ∧ P) := by
    intro w j hj P
    have h := (hadj j hj).ne
    simp only [I, E, Sym2.mem_iff]
    by_cases h1 : f j = w
    · have h2 : f (j + 1) ≠ w := fun h2 => h (h1.trans h2.symm)
      by_cases hP : P <;> simp [h1, h2, hP]
    · by_cases h2 : f (j + 1) = w
      · by_cases hP : P <;> simp [h1, h2, hP]
      · by_cases hP : P <;> simp [h1, h2, hP, Ne.symm h1, Ne.symm h2]
  -- the degree is at least twice the number of visits
  have hdeg : ∀ w, 2 * N w ≤ (G.degree w : ℤ) := by
    intro w
    have h1 : ((range m).filter (fun j => w ∈ E j)).card ≤ G.degree w := by
      rw [← SimpleGraph.card_incidenceFinset_eq_degree]
      apply Finset.card_le_card_of_injOn E
      · intro j hj
        simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hj
        simp only [SimpleGraph.coe_incidenceFinset]
        exact ⟨hadj j hj.1, hj.2⟩
      · intro a ha b hb hab
        simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ha hb
        exact hinj a ha.1 b hb.1 hab
    have h2 : (((range m).filter (fun j => w ∈ E j)).card : ℤ) = 2 * N w := by
      rw [Finset.card_filter]
      push_cast
      have h3 : ∑ j ∈ range m, (if w ∈ E j then (1 : ℤ) else 0)
          = ∑ j ∈ range m, (I (f j = w) + I (f (j + 1) = w)) := by
        apply Finset.sum_congr rfl
        intro j hj
        have := hmem w j (mem_range.mp hj) True
        simp only [and_true] at this
        convert this using 1
        simp only [I]
        congr
      rw [h3, Finset.sum_add_distrib, shift_sum m (fun j => I (f j = w)) (by simp only [hcl])]
      ring
    rw [← h2]
    exact_mod_cast h1
  -- colour degrees and excess
  have hD : ∀ w, D w = exc m f col w i + N w := by
    intro w
    have h3 : D w = ∑ j ∈ range m, (I (f j = w ∧ col j = i) + I (f (j + 1) = w ∧ col j = i)) :=
      Finset.sum_congr rfl fun j hj => hmem w j (mem_range.mp hj) _
    have h4 := shift_sum m (fun j => I (f j = w ∧ prv m col j = i)) (by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; rfl
      · simp only [hcl, prv, h.ne', ite_false, ite_true])
    simp only [prv, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel] at h4
    rw [h3, Finset.sum_add_distrib, h4]
    simp only [exc, N]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [I, tau, prv]
    by_cases h1 : f j = w
    · simp only [h1, true_and, ite_true]
      by_cases h2 : (if j = 0 then col (m - 1) else col (j - 1)) = i <;> by_cases h3 : col j = i <;> simp [h2, h3]
    · simp [h1]
  obtain ⟨j0, hj0, hE0⟩ := hsurj u v huv
  have hne : u ≠ v := huv.ne
  -- counting the edges next to `uv`
  have hcount : (((range m).filter (fun j => E j ≠ s(u, v) ∧ (u ∈ E j ∨ v ∈ E j) ∧ col j = i)).card : ℤ)
      + 2 * I (col j0 = i) = D u + D v := by
    rw [Finset.card_filter]
    push_cast
    have h5 : 2 * I (col j0 = i) = ∑ j ∈ range m, if j = j0 then 2 * I (col j0 = i) else 0 := by
      rw [Finset.sum_ite_eq' (range m) j0]; simp [hj0]
    rw [h5, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : j = j0
    · subst h
      have hE : E j = s(u, v) := hE0
      simp only [hE, I]
      by_cases hc : col j = i <;> simp [hc]
    · have hE : E j ≠ s(u, v) := fun h' => h (hinj j (mem_range.mp hj) j0 hj0 (h'.trans hE0.symm))
      have hb : ¬ (u ∈ E j ∧ v ∈ E j) := fun h' => hE ((Sym2.mem_and_mem_iff hne).mp h')
      simp only [I, h, ite_false]
      by_cases h1 : u ∈ E j
      · have h2 : v ∉ E j := fun h2 => hb ⟨h1, h2⟩
        by_cases hc : col j = i <;> simp [hc, h1, h2, hE]
      · by_cases h2 : v ∈ E j <;> by_cases hc : col j = i <;> simp [hc, h1, h2, hE]
  have hle : {e : G.edgeSet | e.1 ≠ s(u, v) ∧ (u ∈ e.1 ∨ v ∈ e.1) ∧
        (⟨col (idx e), hcol _⟩ : Fin 3) = i}.ncard
      ≤ ((range m).filter (fun j => E j ≠ s(u, v) ∧ (u ∈ E j ∨ v ∈ E j) ∧ col j = i)).card := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn idx
    · rintro e ⟨h1, h2, h3⟩
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
      have : E (idx e) = e.1 := hide e
      rw [this]
      exact ⟨hidm e, h1, h2, congrArg Fin.val h3⟩
    · intro a _ b _ hab
      apply Subtype.ext
      rw [← hide a, ← hide b, hab]
  have hH : exc m f col u i + exc m f col v i ≤ if (i : ℕ) = col j0 then 1 else -1 := by
    have := H j0 hj0 i i.2
    rcases Sym2.eq_iff.mp hE0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rwa [h1, h2] at this
    · rw [h1, h2, add_comm] at this; exact this
  have hu := hdeg u
  have hv := hdeg v
  rw [hD u, hD v] at hcount
  have hfin : 2 * (({e : G.edgeSet | e.1 ≠ s(u, v) ∧ (u ∈ e.1 ∨ v ∈ e.1) ∧
        (⟨col (idx e), hcol _⟩ : Fin 3) = i}.ncard : ℕ) : ℤ) + 2 ≤ (G.degree u : ℤ) + G.degree v := by
    have hle' : (({e : G.edgeSet | e.1 ≠ s(u, v) ∧ (u ∈ e.1 ∨ v ∈ e.1) ∧
        (⟨col (idx e), hcol _⟩ : Fin 3) = i}.ncard : ℕ) : ℤ) ≤ _ := Int.ofNat_le.mpr hle
    simp only [I] at hcount
    by_cases hc : col j0 = i
    · simp only [hc, ite_true] at hH hcount; linarith
    · have hc' : ¬ (i : ℕ) = col j0 := fun h => hc h.symm
      simp only [hc, hc', ite_false] at hH hcount; linarith
  have hfin' : (2 : ℚ) * (({e : G.edgeSet | e.1 ≠ s(u, v) ∧ (u ∈ e.1 ∨ v ∈ e.1) ∧
        (⟨col (idx e), hcol _⟩ : Fin 3) = i}.ncard : ℕ) : ℚ) + 2 ≤ (G.degree u : ℚ) + G.degree v := by
    exact_mod_cast hfin
  linarith

/-! ### Colouring a tour that is cut into segments -/

/-! ### Periodic tours -/

/-- A closed Euler tour, written as a periodic sequence of vertices with period `m`. -/
structure PT {V : Type} (G : SimpleGraph V) (m : ℕ) (f : ℕ → V) : Prop where
  two : 2 ≤ m
  per : ∀ j, f (j + m) = f j
  adj : ∀ j, G.Adj (f j) (f (j + 1))
  inj : ∀ i j, s(f i, f (i + 1)) = s(f j, f (j + 1)) → i % m = j % m
  surj : ∀ u v, G.Adj u v → ∃ j, s(f j, f (j + 1)) = s(u, v)

theorem per_mul {α : Type} {m : ℕ} {f : ℕ → α} (h : ∀ j, f (j + m) = f j) (j k : ℕ) :
    f (j + m * k) = f j := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, h, ih]

theorem per_mod {α : Type} {m : ℕ} {f : ℕ → α} (h : ∀ j, f (j + m) = f j) (j : ℕ) :
    f (j % m) = f j := by
  conv_rhs => rw [← Nat.mod_add_div j m]
  rw [per_mul h]

theorem rep {α : Type} {m : ℕ} {f : ℕ → α} (h : ∀ j, f (j + m) = f j) (hm : 0 < m) (s x : ℕ) :
    ∃ d, d < m ∧ f (d + s) = f x ∧ (d + s) % m = x % m := by
  have hle : s ≤ m * s := Nat.le_mul_of_pos_left s hm
  have h2 : x + m * s - s + s = x + m * s := by omega
  have h3 : ((x + m * s - s) % m + s) % m = x % m := by
    rw [Nat.mod_add_mod, h2, Nat.add_mul_mod_self_left]
  exact ⟨(x + m * s - s) % m, Nat.mod_lt _ hm, by rw [← per_mod h, h3, per_mod h], h3⟩

theorem succ_mod {m : ℕ} (hm : 2 ≤ m) (j : ℕ) :
    (j % m + 1 < m ∧ (j + 1) % m = j % m + 1) ∨ (j % m + 1 = m ∧ (j + 1) % m = 0) := by
  have h1 : j % m < m := Nat.mod_lt _ (by omega)
  have h2 : (j + 1) % m = (j % m + 1) % m := by simp [Nat.add_mod]
  rcases Nat.lt_or_ge (j % m + 1) m with h | h
  · left; exact ⟨h, by rw [h2, Nat.mod_eq_of_lt h]⟩
  · right
    have : j % m + 1 = m := by omega
    exact ⟨this, by rw [h2, this, Nat.mod_self]⟩

theorem PT.isTour {V : Type} {G : SimpleGraph V} {m : ℕ} {f : ℕ → V} (h : PT G m f) : IsTour G m f := by
  refine ⟨by simpa using h.per 0, fun j _ => h.adj j, ?_, ?_⟩
  · intro i hi j hj e
    have := h.inj i j e
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  · intro u v huv
    obtain ⟨j, hj⟩ := h.surj u v huv
    refine ⟨j % m, Nat.mod_lt _ (by have := h.two; omega), ?_⟩
    have h1 : f (j % m + 1) = f (j + 1) := by
      rw [← per_mod h.per (j % m + 1), ← per_mod h.per (j + 1)]; simp
    rw [per_mod h.per, h1, hj]

theorem IsTour.pt {V : Type} {G : SimpleGraph V} {m : ℕ} {f : ℕ → V} (h : IsTour G m f) (hm : 0 < m) :
    PT G m (fun j => f (j % m)) := by
  obtain ⟨hcl, hadj, hinj, hsurj⟩ := h
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have : m = 1 := by omega
    subst this
    exact (hadj 0 (by omega)).ne hcl.symm
  have hs : ∀ j, f ((j + 1) % m) = f (j % m + 1) := by
    intro j
    rcases succ_mod hm2 j with ⟨_, h2⟩ | ⟨h1, h2⟩
    · rw [h2]
    · rw [h2, h1, hcl]
  refine ⟨hm2, fun j => by simp, ?_, ?_, ?_⟩
  · intro j
    simp only [hs]
    exact hadj _ (Nat.mod_lt _ hm)
  · intro i j e
    simp only [hs] at e
    exact hinj _ (Nat.mod_lt _ hm) _ (Nat.mod_lt _ hm) e
  · intro u v huv
    obtain ⟨j, hj, e⟩ := hsurj u v huv
    refine ⟨j, ?_⟩
    simp only [hs]
    rw [Nat.mod_eq_of_lt hj, e]

theorem PT.shift {V : Type} {G : SimpleGraph V} {m : ℕ} {f : ℕ → V} (h : PT G m f) (s : ℕ) :
    PT G m (fun j => f (j + s)) := by
  refine ⟨h.two, ?_, ?_, ?_, ?_⟩
  · intro j
    show f (j + m + s) = f (j + s)
    rw [Nat.add_right_comm, h.per]
  · intro j
    have := h.adj (j + s)
    show G.Adj (f (j + s)) (f (j + 1 + s))
    rwa [Nat.add_right_comm] at this
  · intro i j e
    have e' : s(f (i + s), f (i + s + 1)) = s(f (j + s), f (j + s + 1)) := by
      have h1 : i + s + 1 = i + 1 + s := by omega
      have h2 : j + s + 1 = j + 1 + s := by omega
      rw [h1, h2]; exact e
    exact Nat.ModEq.add_right_cancel' s (h.inj _ _ e')
  · intro u v huv
    obtain ⟨j, e⟩ := h.surj u v huv
    have hle : s ≤ m * s := Nat.le_mul_of_pos_left s (by have := h.two; omega)
    refine ⟨j + m * s - s, ?_⟩
    have h1 : j + m * s - s + s = j + m * s := by omega
    have h2 : j + m * s - s + 1 + s = j + 1 + m * s := by omega
    show s(f (j + m * s - s + s), f (j + m * s - s + 1 + s)) = s(u, v)
    rw [h1, h2, per_mul h.per, per_mul h.per, e]

theorem PT.ne1 {V : Type} {G : SimpleGraph V} {m : ℕ} {f : ℕ → V} (h : PT G m f) (j : ℕ) :
    f j ≠ f (j + 1) := (h.adj j).ne

theorem PT.ne2 {V : Type} {G : SimpleGraph V} {m : ℕ} {f : ℕ → V} (h : PT G m f) (j : ℕ) :
    f j ≠ f (j + 2) := by
  intro e
  have h1 := h.inj j (j + 1) (by
    show s(f j, f (j + 1)) = s(f (j + 1), f (j + 2))
    rw [← e]; exact Sym2.eq_swap)
  rcases succ_mod h.two j with ⟨_, h2⟩ | ⟨h3, h2⟩
  · omega
  · have := h.two; omega

/-- The tour in which the arc between the positions `s` and `t` is run through backwards. -/
def rev {V : Type} (m s t : ℕ) (f : ℕ → V) (j : ℕ) : V :=
  if s ≤ j % m ∧ j % m ≤ t then f (s + t - j % m) else f (j % m)

theorem rev_at {V : Type} {m s t : ℕ} {f : ℕ → V} {x X : ℕ} (hX : X < m)
    (h : (s ≤ x ∧ x ≤ t ∧ X + x = s + t) ∨ ((x < s ∨ t < x) ∧ X = x)) : rev m s t f X = f x := by
  unfold rev
  rw [Nat.mod_eq_of_lt hX]
  split_ifs with h1
  · congr 1; omega
  · congr 1; omega

theorem PT.reverse {V : Type} {G : SimpleGraph V} {m : ℕ} {f : ℕ → V} (h : PT G m f) {s t : ℕ}
    (hst : s < t) (htm : t < m) (e : f s = f t) : PT G m (rev m s t f) := by
  have hm := h.two
  let τ : ℕ → ℕ := fun r => if s ≤ r ∧ r < t then s + t - 1 - r else r
  have hτ : ∀ r < m, τ r < m := by intro r hr; simp only [τ]; split_ifs <;> omega
  have hττ : ∀ r, τ (τ r) = r := by
    intro r; simp only [τ]; split_ifs <;> omega
  have hE : ∀ j, s(rev m s t f j, rev m s t f (j + 1)) = s(f (τ (j % m)), f (τ (j % m) + 1)) := by
    intro j
    have hr : j % m < m := Nat.mod_lt _ (by omega)
    have h0 : f m = f 0 := by simpa using h.per 0
    unfold rev
    rcases succ_mod hm j with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2]
      generalize j % m = r at *
      simp only [τ]
      by_cases c : s ≤ r ∧ r < t
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left c]
        have e1 : s + t - 1 - r + 1 = s + t - r := by omega
        have e2 : s + t - (r + 1) = s + t - 1 - r := by omega
        rw [e1, e2]; exact Sym2.eq_swap
      · rw [ite_eq_right c]
        by_cases c1 : r = t
        · subst c1
          rw [ite_eq_left (by omega), ite_eq_right (by omega), Nat.add_sub_cancel, e]
        · rw [ite_eq_right (by omega)]
          by_cases c2 : r + 1 = s
          · rw [ite_eq_left (by omega), c2, Nat.add_sub_cancel_left, e]
          · rw [ite_eq_right (by omega)]
    · rw [h2]
      have h3 : f (j % m + 1) = f 0 := by rw [h1, h0]
      generalize j % m = r at *
      simp only [τ]
      rw [ite_eq_right (show ¬ (s ≤ r ∧ r < t) by omega), h3]
      have e1 : (if s ≤ r ∧ r ≤ t then f (s + t - r) else f r) = f r := by
        split_ifs with c
        · have : r = t := by omega
          subst this
          rw [Nat.add_sub_cancel, e]
        · rfl
      have e2 : (if s ≤ 0 ∧ 0 ≤ t then f (s + t - 0) else f 0) = f 0 := by
        split_ifs with c
        · have : s = 0 := by omega
          subst this
          simp [e]
        · rfl
      rw [e1, e2]
  refine ⟨hm, fun j => by simp [rev], ?_, ?_, ?_⟩
  · intro j
    have := h.adj (τ (j % m))
    rw [← SimpleGraph.mem_edgeSet] at this ⊢
    rw [hE]; exact this
  · intro i j e'
    rw [hE, hE] at e'
    have hi : i % m < m := Nat.mod_lt _ (by omega)
    have hj : j % m < m := Nat.mod_lt _ (by omega)
    have := h.inj _ _ e'
    rw [Nat.mod_eq_of_lt (hτ _ hi), Nat.mod_eq_of_lt (hτ _ hj)] at this
    rw [← hττ (i % m), this, hττ]
  · intro u v huv
    obtain ⟨j, hj, e'⟩ := h.isTour.2.2.2 u v huv
    refine ⟨τ j, ?_⟩
    rw [hE, Nat.mod_eq_of_lt (hτ _ hj), hττ, e']

/-! ### Colourings of a periodic tour -/

theorem good_of {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ} {f : ℕ → V} (h : PT G m f)
    (col : ℕ → ℕ) (c3 : ∀ j, col j < 3) (cper : ∀ j, col (j + m) = col j)
    (Z : ∀ j, col j = col (j + 1) → ∀ x, f x = f (j + 1) → x % m = (j + 1) % m)
    (NN : ∀ j, ¬ (col j = col (j + 1) ∧ col (j + 1) = col (j + 2)))
    (R : ∀ j, col j = col (j + 2) → ∃ x, (f (x + 1) = f (j + 1) ∨ f (x + 1) = f (j + 2)) ∧
      col x ≠ col j ∧ col (x + 1) ≠ col j) :
    ∃ c : G.edgeSet → Fin 3, IsStrongMajority G c := by
  classical
  have hm := h.two
  -- contribution of the visit at position `j + 1`
  let T : ℕ → ℕ → ℤ := fun i j => (if col j = i then 1 else 0) + (if col (j + 1) = i then 1 else 0) - 1
  have htau : ∀ i j, tau m col i ((j + 1) % m) = T i j := by
    intro i j
    have h1 : prv m col ((j + 1) % m) = col j := by
      unfold prv
      rcases succ_mod hm j with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2, ite_eq_right (by omega), Nat.add_sub_cancel, per_mod cper]
      · rw [h2, ite_eq_left rfl]
        have : m - 1 = j % m := by omega
        rw [this, per_mod cper]
    simp only [tau, T, h1, per_mod cper]
  have hpos : ∀ i j, T i j ≤ 0 ∨ col j = col (j + 1) := by
    intro i j
    simp only [T]
    by_cases h1 : col j = i <;> by_cases h2 : col (j + 1) = i
    · right; rw [h1, h2]
    all_goals (left; simp [h1, h2])
  have A : ∀ j i, exc m f col (f (j + 1)) i ≤ T i j := by
    intro j i
    have hp : (j + 1) % m < m := Nat.mod_lt _ (by omega)
    unfold exc
    rw [← Finset.add_sum_erase (range m) _ (mem_range.mpr hp)]
    rw [ite_eq_left (per_mod h.per _), htau]
    have : ∑ x ∈ (range m).erase ((j + 1) % m), (if f x = f (j + 1) then tau m col i x else 0) ≤ 0 := by
      apply Finset.sum_nonpos
      intro x hx
      rw [mem_erase, mem_range] at hx
      split_ifs with hfx
      · have e1 : x = (x + m - 1 + 1) % m := by
          have : x + m - 1 + 1 = x + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx.2]
        have e2 : f (x + m - 1 + 1) = f x := by
          have : x + m - 1 + 1 = x + m := by omega
          rw [this, h.per]
        rw [e1, htau]
        rcases hpos i (x + m - 1) with h1 | h1
        · exact h1
        · exfalso
          have := Z _ h1 (j + 1) (by rw [e2, hfx])
          rw [← e1] at this
          exact hx.1 this.symm
      · exact le_refl _
    linarith
  apply colour_graph G m f h.isTour col c3
  intro j0 hj0 i _
  obtain ⟨j, hj1, hj2, hj3⟩ : ∃ j, f (j + 1) = f j0 ∧ f (j + 2) = f (j0 + 1) ∧ col (j + 1) = col j0 := by
    refine ⟨j0 + m - 1, ?_, ?_, ?_⟩
    · have : j0 + m - 1 + 1 = j0 + m := by omega
      rw [this, h.per]
    · have : j0 + m - 1 + 2 = j0 + 1 + m := by omega
      rw [this, h.per]
    · have : j0 + m - 1 + 1 = j0 + m := by omega
      rw [this, cper]
  rw [← hj1, ← hj2, ← hj3]
  have a1 := A j i
  have a2 := A (j + 1) i
  have nn := NN j
  simp only [T] at a1 a2
  have e12 : j + 1 + 1 = j + 2 := rfl
  rw [e12] at a2
  by_cases c1 : col (j + 1) = i
  · rw [ite_eq_left c1.symm]
    by_cases c0 : col j = i
    · by_cases c2 : col (j + 2) = i
      · exact absurd ⟨c0.trans c1.symm, c1.trans c2.symm⟩ nn
      · simp only [c0, c1, c2, ite_true, ite_false] at a1 a2; linarith
    · by_cases c2 : col (j + 2) = i <;> simp only [c0, c1, c2, ite_true, ite_false] at a1 a2 <;> linarith
  · rw [ite_eq_right (Ne.symm c1)]
    by_cases c0 : col j = i
    · by_cases c2 : col (j + 2) = i
      · obtain ⟨x, hx, x1, x2⟩ := R j (c0.trans c2.symm)
        rw [c0] at x1 x2
        have a3 := A x i
        simp only [T, x1, x2, ite_false] at a3
        simp only [c0, c1, c2, ite_true, ite_false] at a1 a2
        rcases hx with hx | hx
        · rw [hx] at a3; linarith
        · rw [hx] at a3; linarith
      · simp only [c0, c1, c2, ite_true, ite_false] at a1 a2; linarith
    · by_cases c2 : col (j + 2) = i <;> simp only [c0, c1, c2, ite_true, ite_false] at a1 a2 <;> linarith

/-- The position `p` is the only visit of the tour to its vertex. -/
def Single {V : Type} (m : ℕ) (f : ℕ → V) (p : ℕ) : Prop := ∀ x, f x = f p → x % m = p % m

theorem good_zero {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ} {f : ℕ → V} (h : PT G m f)
    (hm : m % 3 = 0) : ∃ c : G.edgeSet → Fin 3, IsStrongMajority G c := by
  refine good_of h (fun j => j % 3) (fun j => Nat.mod_lt _ (by omega)) ?_ ?_ ?_ ?_
  · intro j; show (j + m) % 3 = j % 3; omega
  · intro j hj; exfalso; change j % 3 = (j + 1) % 3 at hj; omega
  · intro j hj; have := hj.1; change j % 3 = (j + 1) % 3 at this; omega
  · intro j hj; exfalso; change j % 3 = (j + 2) % 3 at hj; omega

theorem good_one_single {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ} {f : ℕ → V} (h : PT G m f)
    (hm : m % 3 = 1) (h0 : Single m f 0) : ∃ c : G.edgeSet → Fin 3, IsStrongMajority G c := by
  have h2 := h.two
  have key : ∀ j, j % m < m ∧ (((j + 1) % m = j % m + 1) ∨ (j % m + 1 = m ∧ (j + 1) % m = 0)) := fun j =>
    ⟨Nat.mod_lt _ (by omega), by rcases succ_mod h2 j with h | h; exacts [Or.inl h.2, Or.inr h]⟩
  refine good_of h (fun j => j % m % 3) (fun j => Nat.mod_lt _ (by omega)) ?_ ?_ ?_ ?_
  · intro j; simp
  · intro j hj x hx
    change j % m % 3 = (j + 1) % m % 3 at hj
    have k := key j
    have h3 : (j + 1) % m = 0 := by omega
    rw [h3]
    have := h0 x (by rw [hx, ← per_mod h.per (j + 1), h3])
    simpa using this
  · intro j hj
    change j % m % 3 = (j + 1) % m % 3 ∧ (j + 1) % m % 3 = (j + 2) % m % 3 at hj
    have k := key j
    have k' := key (j + 1)
    change _ ∧ ((j + 2) % m = _ ∨ (_ ∧ (j + 2) % m = 0)) at k'
    omega
  · intro j hj
    change j % m % 3 = (j + 2) % m % 3 at hj
    exfalso
    have k := key j
    have k' := key (j + 1)
    change _ ∧ ((j + 2) % m = _ ∨ (_ ∧ (j + 2) % m = 0)) at k'
    omega

theorem good_two_single {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ} {f : ℕ → V} (h : PT G m f)
    (hm : m % 3 = 2) (h0 : Single m f 0) (c : ℕ) (hc1 : 2 ≤ c) (hc2 : c + 2 ≤ m) (hc : Single m f c) :
    ∃ c : G.edgeSet → Fin 3, IsStrongMajority G c := by
  have h2 := h.two
  have key : ∀ j, j % m < m ∧ (((j + 1) % m = j % m + 1) ∨ (j % m + 1 = m ∧ (j + 1) % m = 0)) := fun j =>
    ⟨Nat.mod_lt _ (by omega), by rcases succ_mod h2 j with h | h; exacts [Or.inl h.2, Or.inr h]⟩
  let C : ℕ → ℕ := fun r => if r < c then r % 3 else (r + 2) % 3
  have hC : ∀ r, (r < c ∧ C r = r % 3) ∨ (c ≤ r ∧ C r = (r + 2) % 3) := by
    intro r; simp only [C]; split_ifs <;> omega
  refine good_of h (fun j => C (j % m)) (fun j => ?_) ?_ ?_ ?_ ?_
  · have := hC (j % m); show C (j % m) < 3; omega
  · intro j; simp
  · intro j hj x hx
    change C (j % m) = C ((j + 1) % m) at hj
    have k := key j
    have k1 := hC (j % m)
    have k2 := hC ((j + 1) % m)
    have h3 : (j + 1) % m = 0 ∨ (j + 1) % m = c := by omega
    rcases h3 with h3 | h3
    · rw [h3]
      have := h0 x (by rw [hx, ← per_mod h.per (j + 1), h3])
      simpa using this
    · rw [h3]
      have := hc x (by rw [hx, ← per_mod h.per (j + 1), h3])
      rwa [Nat.mod_eq_of_lt (show c < m by omega)] at this
  · intro j hj
    change C (j % m) = C ((j + 1) % m) ∧ C ((j + 1) % m) = C ((j + 2) % m) at hj
    have k := key j
    have k' := key (j + 1)
    change _ ∧ ((j + 2) % m = _ ∨ (_ ∧ (j + 2) % m = 0)) at k'
    have k1 := hC (j % m)
    have k2 := hC ((j + 1) % m)
    have k3 := hC ((j + 2) % m)
    omega
  · intro j hj
    change C (j % m) = C ((j + 2) % m) at hj
    exfalso
    have k := key j
    have k' := key (j + 1)
    change _ ∧ ((j + 2) % m = _ ∨ (_ ∧ (j + 2) % m = 0)) at k'
    have k1 := hC (j % m)
    have k2 := hC ((j + 1) % m)
    have k3 := hC ((j + 2) % m)
    omega

/-- Data of a colouring with steps `+1`, except `-1` at the positions `a+1, ..., b`: the edges `a` and `b`
are the only ones whose two tour neighbours have the same colour, and `x`, `y` are visits repairing them. -/
def Win {V : Type} (m : ℕ) (f : ℕ → V) : Prop :=
  ∃ a b x y u w : ℕ, (a < b ∧ b < m ∧ x < m ∧ y < m ∧ u < m ∧ w < m ∧ (b + m) % 3 = a % 3 ∧
    ((x ≤ a ∧ x % 3 = (a + 1) % 3) ∨ (a < x ∧ x ≤ b ∧ x % 3 = a % 3) ∨ (b < x ∧ x % 3 = (a + 1 + m) % 3)) ∧
    ((y ≤ a ∧ y % 3 = (a + m) % 3) ∨ (a < y ∧ y ≤ b ∧ y % 3 = (b + 1) % 3) ∨ (b < y ∧ y % 3 = b % 3)) ∧
    (u = a ∨ u = a + 1 ∨ (a + 1 = m ∧ u = 0)) ∧ (w = b ∨ w = b + 1 ∨ (b + 1 = m ∧ w = 0))) ∧
    f x = f u ∧ f y = f w

theorem good_win {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ} {f : ℕ → V} (h : PT G m f)
    (hw : Win m f) : ∃ c : G.edgeSet → Fin 3, IsStrongMajority G c := by
  have h2 := h.two
  obtain ⟨a, b, x, y, u, w, ⟨hab, hbm, hxm, hym, hum, hwm, hb, hx, hy, hu, hw⟩, fx, fy⟩ := hw
  have key : ∀ j, j % m < m ∧ (((j + 1) % m = j % m + 1) ∨ (j % m + 1 = m ∧ (j + 1) % m = 0)) := fun j =>
    ⟨Nat.mod_lt _ (by omega), by rcases succ_mod h2 j with h | h; exacts [Or.inl h.2, Or.inr h]⟩
  let C : ℕ → ℕ := fun r => if r ≤ a then r % 3 else if r ≤ b then (2 * a + 2 * r) % 3 else (2 * a + b + r) % 3
  have hC : ∀ r, (r ≤ a ∧ C r = r % 3) ∨ (a < r ∧ r ≤ b ∧ C r = (2 * a + 2 * r) % 3) ∨
      (b < r ∧ C r = (2 * a + b + r) % 3) := by
    intro r; simp only [C]; split_ifs <;> omega
  have hstep : ∀ j, C (j % m) ≠ C ((j + 1) % m) := by
    intro j hj
    have k := key j
    have k1 := hC (j % m)
    have k2 := hC ((j + 1) % m)
    omega
  refine good_of h (fun j => C (j % m)) (fun j => ?_) ?_ ?_ ?_ ?_
  · have := hC (j % m); show C (j % m) < 3; omega
  · intro j; simp
  · intro j hj; exact absurd hj (hstep j)
  · intro j hj; exact absurd hj.1 (hstep j)
  · intro j hj
    change C (j % m) = C ((j + 2) % m) at hj
    have k := key j
    have k' := key (j + 1)
    change _ ∧ ((j + 2) % m = _ ∨ (_ ∧ (j + 2) % m = 0)) at k'
    have k1 := hC (j % m)
    have k3 := hC ((j + 2) % m)
    have h3 : (j + 1) % m = a ∨ (j + 1) % m = b := by omega
    -- the visit at position `v`
    have visit : ∀ v z, v < m → z < m → f v = f z → (z = (j + 1) % m ∨ z = (j + 2) % m) →
        (∀ v', (v' + 1 = v ∨ (v = 0 ∧ v' + 1 = m)) → C v' ≠ C (j % m) ∧ C v ≠ C (j % m)) →
        ∃ x, (f (x + 1) = f (j + 1) ∨ f (x + 1) = f (j + 2)) ∧
          C (x % m) ≠ C (j % m) ∧ C ((x + 1) % m) ≠ C (j % m) := by
      intro v z hv hz e hzj hh
      refine ⟨v + m - 1, ?_, ?_⟩
      · have : v + m - 1 + 1 = v + m := by omega
        rw [this, h.per, e]
        rcases hzj with rfl | rfl
        · left; exact per_mod h.per _
        · right; exact per_mod h.per _
      · have kv := key (v + m - 1)
        have : v + m - 1 + 1 = v + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hv] at kv ⊢
        exact hh _ (by omega)
    rcases h3 with h3 | h3
    · have hj' : C (j % m) = (a + 2) % 3 := by
        rcases k1 with k1 | k1 | k1 <;> omega
      refine visit x u hxm hum fx (by omega) ?_
      intro v' hv'
      have q1 := hC v'
      have q2 := hC x
      rw [hj']
      clear k k' k1 k3 hj hC key hstep visit
      rcases hx with hx | hx | hx <;> rcases q1 with q1 | q1 | q1 <;> rcases q2 with q2 | q2 | q2 <;>
        constructor <;> omega
    · have hj' : C (j % m) = (2 * a + 2 * b + 1) % 3 := by
        rcases k1 with k1 | k1 | k1 <;> omega
      refine visit y w hym hwm fy (by omega) ?_
      intro v' hv'
      have q1 := hC v'
      have q2 := hC y
      rw [hj']
      clear k k' k1 k3 hj hC key hstep visit
      rcases hy with hy | hy | hy <;> rcases q1 with q1 | q1 | q1 <;> rcases q2 with q2 | q2 | q2 <;>
        constructor <;> omega
