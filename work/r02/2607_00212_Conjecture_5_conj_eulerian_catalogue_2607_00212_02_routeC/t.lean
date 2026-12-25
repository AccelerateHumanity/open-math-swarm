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

/-! ### Edge number `2` modulo `3` -/

theorem win_rev {V : Type} {m : ℕ} {f : ℕ → V} {s t : ℕ} (x u y w : ℕ)
    (hx : f x = f u) (hy : f y = f w) (a b X Y U W : ℕ)
    (h : a < b ∧ b < m ∧ X < m ∧ Y < m ∧ U < m ∧ W < m ∧ (b + m) % 3 = a % 3 ∧
      ((X ≤ a ∧ X % 3 = (a + 1) % 3) ∨ (a < X ∧ X ≤ b ∧ X % 3 = a % 3) ∨ (b < X ∧ X % 3 = (a + 1 + m) % 3)) ∧
      ((Y ≤ a ∧ Y % 3 = (a + m) % 3) ∨ (a < Y ∧ Y ≤ b ∧ Y % 3 = (b + 1) % 3) ∨ (b < Y ∧ Y % 3 = b % 3)) ∧
      (U = a ∨ U = a + 1 ∨ (a + 1 = m ∧ U = 0)) ∧ (W = b ∨ W = b + 1 ∨ (b + 1 = m ∧ W = 0)))
    (h1 : (s ≤ x ∧ x ≤ t ∧ X + x = s + t) ∨ ((x < s ∨ t < x) ∧ X = x))
    (h2 : (s ≤ u ∧ u ≤ t ∧ U + u = s + t) ∨ ((u < s ∨ t < u) ∧ U = u))
    (h3 : (s ≤ y ∧ y ≤ t ∧ Y + y = s + t) ∨ ((y < s ∨ t < y) ∧ Y = y))
    (h4 : (s ≤ w ∧ w ≤ t ∧ W + w = s + t) ∨ ((w < s ∨ t < w) ∧ W = w)) : Win m (rev m s t f) := by
  refine ⟨a, b, X, Y, U, W, h, ?_, ?_⟩
  · rw [rev_at h.2.2.1 h1, rev_at h.2.2.2.2.1 h2, hx]
  · rw [rev_at h.2.2.2.1 h3, rev_at h.2.2.2.2.2.1 h4, hy]

/-- The tour, or the tour with one arc reversed, has a colouring with two reversals. -/
def Win' {V : Type} (m : ℕ) (f : ℕ → V) : Prop :=
  Win m f ∨ ∃ s t, s < t ∧ t < m ∧ f s = f t ∧ Win m (rev m s t f)

/-- `m = 2 mod 3`, `D = 0 mod 3`: the positions `1`, `2` inside the arc `0..D` suffice. -/
theorem core_D0 {V : Type} {m : ℕ} {f : ℕ → V} (hm : m % 3 = 2) (D p1 : ℕ) (hD : D % 3 = 0) (hD3 : 3 ≤ D)
    (h0 : f 0 = f D) (h1 : f 1 = f p1) (d1 : D < p1) (e1 : p1 < m) : Win' m f := by
  have c : p1 % 3 = 0 ∨ p1 % 3 = 1 ∨ p1 % 3 = 2 := by omega
  rcases c with c | c | c
  · exact Or.inl ⟨D - 1, p1, 0, 1, D, p1, by omega, h0, h1⟩
  · exact Or.inl ⟨0, 1, D, p1, 0, 1, by omega, h0.symm, h1.symm⟩
  · exact Or.inr ⟨0, D, by omega, by omega, h0,
      win_rev 0 D 1 p1 h0 h1 0 (p1 - 1) D (D - 1) 0 p1 (by omega) (by omega) (by omega) (by omega) (by omega)⟩

/-- `m = 2 mod 3`, `D = 1 mod 3`: the positions `1`, `3` inside the arc `0..D` suffice. -/
theorem core_D1 {V : Type} {m : ℕ} {f : ℕ → V} (hm : m % 3 = 2) (D p1 p3 : ℕ) (hD : D % 3 = 1) (hD3 : 4 ≤ D)
    (h0 : f 0 = f D) (h1 : f 1 = f p1) (h3 : f 3 = f p3) (d1 : D < p1) (e1 : p1 < m) (d3 : D < p3) (e3 : p3 < m)
    (hne : p1 ≠ p3) : Win' m f := by
  have c : p1 % 3 = 0 ∨ p1 % 3 = 1 ∨ p1 % 3 = 2 := by omega
  have c' : p3 % 3 = 0 ∨ p3 % 3 = 1 ∨ p3 % 3 = 2 := by omega
  rcases c with c | c | c
  · -- reverse the arc 1..p1
    exact Or.inr ⟨1, p1, by omega, by omega, h1,
      win_rev 0 D p1 1 h0 h1.symm (p1 + 1 - D - 1) p1 0 1 (p1 + 1 - D) p1
        (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · rcases c' with c' | c' | c'
    · exact Or.inl ⟨1, p3 - 1, p1, 3, 1, p3, by omega, h1.symm, h3⟩
    · rcases Nat.lt_or_gt_of_ne hne with o | o
      · exact Or.inr ⟨1, p1, by omega, by omega, h1,
          win_rev p1 1 3 p3 h1.symm h3 (p1 - 1) p3 1 (p1 + 1 - 3) p1 p3
            (by omega) (by omega) (by omega) (by omega) (by omega)⟩
      · exact Or.inr ⟨3, p3, by omega, by omega, h3,
          win_rev D 0 p1 1 h0.symm h1.symm 0 1 (3 + p3 - D) p1 0 1
            (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    · exact Or.inl ⟨1, p3, p1, 3, 1, p3, by omega, h1.symm, h3⟩
  · rcases c' with c' | c' | c'
    · exact Or.inr ⟨0, D, by omega, by omega, h0,
        win_rev p1 1 3 p3 h1.symm h3 (D - 1 - 1) p3 p1 (D - 3) (D - 1) p3
          (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    · exact Or.inr ⟨0, D, by omega, by omega, h0,
        win_rev p3 3 1 p1 h3.symm h1 (D - 3) p1 p3 (D - 1) (D - 3) p1
          (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    · rcases Nat.lt_or_gt_of_ne hne with o | o
      · exact Or.inr ⟨3, p3, by omega, by omega, h3,
          win_rev 3 p3 1 p1 h3 h1 2 (3 + p3 - p1) p3 1 3 (3 + p3 - p1)
            (by omega) (by omega) (by omega) (by omega) (by omega)⟩
      · exact Or.inr ⟨1, p1, by omega, by omega, h1,
          win_rev p3 3 D 0 h3.symm h0.symm (p1 + 1 - 3) (m - 1) (p1 + 1 - p3) (p1 + 1 - D) (p1 + 1 - 3) 0
            (by omega) (by omega) (by omega) (by omega) (by omega)⟩

/-- `m = 2 mod 3`, `D = 2 mod 3`: the positions `2`, `3` inside the arc `0..D` suffice. -/
theorem core_D2 {V : Type} {m : ℕ} {f : ℕ → V} (hm : m % 3 = 2) (D p2 p3 : ℕ) (hD : D % 3 = 2) (hD3 : 5 ≤ D)
    (h0 : f 0 = f D) (h2 : f 2 = f p2) (h3 : f 3 = f p3) (d2 : D < p2) (e2 : p2 < m) (d3 : D < p3) (e3 : p3 < m)
    (hne : p2 ≠ p3) : Win' m f := by
  have c : p2 % 3 = 0 ∨ p2 % 3 = 1 ∨ p2 % 3 = 2 := by omega
  have c' : p3 % 3 = 0 ∨ p3 % 3 = 1 ∨ p3 % 3 = 2 := by omega
  rcases c with c | c | c
  · exact Or.inr ⟨0, D, by omega, by omega, h0,
      win_rev p2 2 0 D h2.symm h0 (D - 2) (m - 1) p2 D (D - 2) 0
        (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · exact Or.inl ⟨1, D, p2, 0, 2, D, by omega, h2.symm, h0⟩
  · rcases c' with c' | c' | c'
    · exact Or.inl ⟨2, 3, p2, p3, 2, 3, by omega, h2.symm, h3.symm⟩
    · exact Or.inr ⟨0, D, by omega, by omega, h0,
        win_rev p3 3 D 0 h3.symm h0.symm (D - 3 - 1) D p3 0 (D - 3) D
          (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    · rcases Nat.lt_or_gt_of_ne hne with o | o
      · exact Or.inl ⟨p2 - 1, p3, 2, 3, p2, p3, by omega, h2, h3⟩
      · exact Or.inr ⟨0, D, by omega, by omega, h0,
          win_rev 3 p3 2 p2 h3 h2 (p3 - 1) p2 (D - 3) (D - 2) p3 p2
            (by omega) (by omega) (by omega) (by omega) (by omega)⟩

/-! ### Arcs -/

/-- `s..s+D` is a closed arc of the tour none of whose inner positions is a single visit. -/
def Arc {V : Type} (m : ℕ) (f : ℕ → V) (s D : ℕ) : Prop :=
  0 < D ∧ D < m ∧ f s = f (s + D) ∧ ∀ j, s < j → j < s + D → ¬ Single m f j

/-- If there is an arc, then after a rotation there is one, `0..D`, all of whose inner positions have
all their other visits, and at least one, outside the arc. -/
theorem exists_min_arc {V : Type} {G : SimpleGraph V} {m : ℕ} {f : ℕ → V} (h : PT G m f) (h3 : 3 ≤ m)
    (ha : ∃ s D, Arc m f s D) : ∃ s D, 3 ≤ D ∧ D < m ∧ f (0 + s) = f (D + s) ∧
      (∀ j, 0 < j → j < D → ∃ p, D < p ∧ p < m ∧ f (j + s) = f (p + s)) ∧
      (∀ j x, 0 < j → j < D → 0 ≤ x → x ≤ D → f (j + s) = f (x + s) → x = j) := by
  classical
  have hex : ∃ D, ∃ s, Arc m f s D := by obtain ⟨s, D, h⟩ := ha; exact ⟨D, s, h⟩
  obtain ⟨s, h0, hDm, e, hin⟩ := Nat.find_spec hex
  have hmin : ∀ D' < Nat.find hex, ∀ s', ¬ Arc m f s' D' := fun D' hD' s' h' => Nat.find_min hex hD' ⟨s', h'⟩
  generalize Nat.find hex = D at *
  have hno : ∀ i x, s ≤ i → i < x → x ≤ s + D → x - i < D → f i ≠ f x := by
    intro i x hi hx hxD hlt e'
    refine hmin (x - i) hlt i ⟨by omega, by omega, ?_, fun j hj hj' => hin j (by omega) (by omega)⟩
    have : i + (x - i) = x := by omega
    rw [this, e']
  have hinj : ∀ j x, 0 < j → j < D → 0 ≤ x → x ≤ D → f (j + s) = f (x + s) → x = j := by
    intro j x hj hj' _ hx e'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with o | o
    · exact hno (x + s) (j + s) (by omega) (by omega) (by omega) (by omega) e'.symm
    · exact hno (j + s) (x + s) (by omega) (by omega) (by omega) (by omega) e'
  have hD3 : 3 ≤ D := by
    by_contra hlt
    have : D = 1 ∨ D = 2 := by omega
    rcases this with rfl | rfl
    · exact h.ne1 s e
    · exact h.ne2 s e
  refine ⟨s, D, hD3, hDm, by rw [Nat.zero_add, Nat.add_comm D s, e], ?_, hinj⟩
  intro j hj hj'
  have hs := hin (s + j) (by omega) (by omega)
  unfold Single at hs
  push Not at hs
  obtain ⟨x, hx, hne⟩ := hs
  -- the representative of `x` in `[s, s + m)`
  obtain ⟨p, hp, hp2⟩ := rep h.per (by omega) s x
  refine ⟨p, ?_, hp, by rw [hp2.1, hx, Nat.add_comm]⟩
  by_contra hle
  have := hinj j p hj hj' (by omega) (by omega) (by rw [hp2.1, hx, Nat.add_comm])
  subst this
  exact hne (by rw [← hp2.2, Nat.add_comm])

theorem case_two {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ} {f : ℕ → V} (h : PT G m f)
    (hm : m % 3 = 2) : ∃ c : G.edgeSet → Fin 3, IsStrongMajority G c := by
  have hm3 : 3 ≤ m := by
    have h2 := h.two
    by_contra hlt
    have : m = 2 := by omega
    subst this
    exact h.ne2 0 (h.per 0).symm
  have hsing : ∀ s p, Single m f (p + s) → Single m (fun j => f (j + s)) p := by
    intro s p hp x hx
    exact Nat.ModEq.add_right_cancel' s (hp (x + s) hx)
  by_cases h2 : ∃ q c, 2 ≤ c ∧ c + 2 ≤ m ∧ Single m f q ∧ Single m f (q + c)
  · obtain ⟨q, c, c1, c2, s1, s2⟩ := h2
    exact good_two_single (h.shift q) hm (hsing q 0 (by simpa using s1)) c c1 c2
      (hsing q c (by rwa [Nat.add_comm]))
  · have harc : ∃ s D, Arc m f s D := by
      -- choose `q` such that no position in `q+2, ..., q+m-1` is single
      obtain ⟨q, hq⟩ : ∃ q, ∀ c, 2 ≤ c → c < m → ¬ Single m f (q + c) := by
        by_cases hs : ∃ q, Single m f q
        · obtain ⟨q, hq⟩ := hs
          by_cases hs' : Single m f (q + (m - 1))
          · -- `q - 1` is single as well
            refine ⟨q + (m - 1), fun c c1 c2 hc => ?_⟩
            by_cases c3 : c + 2 ≤ m
            · exact h2 ⟨q + (m - 1), c, c1, c3, hs', hc⟩
            · refine h2 ⟨q, c - 1, by omega, by omega, hq, ?_⟩
              intro x hx
              have e : q + (m - 1) + c = q + (c - 1) + m := by omega
              have := hc x (by rw [hx, e, h.per])
              rw [this, e, Nat.add_mod_right]
          · refine ⟨q, fun c c1 c2 hc => ?_⟩
            by_cases c3 : c + 2 ≤ m
            · exact h2 ⟨q, c, c1, c3, hq, hc⟩
            · have : c = m - 1 := by omega
              subst this; exact hs' hc
        · push Not at hs
          exact ⟨0, fun c _ _ => hs _⟩
      have h1 := hq 2 (by omega) (by omega)
      unfold Single at h1
      push Not at h1
      obtain ⟨x, hx, hne⟩ := h1
      obtain ⟨d, hdl, hf, hr⟩ := rep h.per (by omega) (q + 2) x
      have hd0 : d ≠ 0 := by rintro rfl; rw [Nat.zero_add] at hr; exact hne hr.symm
      -- the partner lies at distance `d`; if the arc met `q + m` or `q + m + 1` we use the other visit order
      by_cases hd : d + 2 ≤ m
      · refine ⟨q + 2, d, by omega, by omega, by rw [Nat.add_comm (q + 2) d, hf, hx], ?_⟩
        intro j j1 j2
        have := hq (j - q) (by omega) (by omega)
        have e : q + (j - q) = j := by omega
        rwa [e] at this
      · exfalso
        have : d = m - 1 := by omega
        subst this
        have e : m - 1 + (q + 2) = q + 1 + m := by omega
        rw [e, h.per] at hf
        exact h.ne1 (q + 1) (by rw [hf, hx])
    obtain ⟨s, D, hD3, hDm, e, hp, hinj⟩ := exists_min_arc h hm3 harc
    have hg := h.shift s
    have hW : Win' m (fun j => f (j + s)) := by
      have c : D % 3 = 0 ∨ D % 3 = 1 ∨ D % 3 = 2 := by omega
      rcases c with c | c | c
      · obtain ⟨p1, a1, b1, c1⟩ := hp 1 (by omega) (by omega)
        exact core_D0 hm D p1 c hD3 e c1 a1 b1
      · obtain ⟨p1, a1, b1, c1⟩ := hp 1 (by omega) (by omega)
        obtain ⟨p3, a3, b3, c3⟩ := hp 3 (by omega) (by omega)
        refine core_D1 hm D p1 p3 c (by omega) e c1 c3 a1 b1 a3 b3 ?_
        rintro rfl
        have := hinj 1 3 (by omega) (by omega) (by omega) (by omega) (c1.trans c3.symm)
        omega
      · obtain ⟨p2, a2, b2, c2⟩ := hp 2 (by omega) (by omega)
        obtain ⟨p3, a3, b3, c3⟩ := hp 3 (by omega) (by omega)
        refine core_D2 hm D p2 p3 c (by omega) e c2 c3 a2 b2 a3 b3 ?_
        rintro rfl
        have := hinj 2 3 (by omega) (by omega) (by omega) (by omega) (c2.trans c3.symm)
        omega
    rcases hW with hW | ⟨a, b, hab, hbm, e', hW⟩
    · exact good_win hg hW
    · exact good_win (hg.reverse hab hbm e') hW

/-! ### Edge number `1` modulo `3` -/

/-- `Lab m f r p`: the vertex at position `p` is visited again at a distance `≡ r (mod 3)`, less than `m`. -/
def Lab {V : Type} (m : ℕ) (f : ℕ → V) (r p : ℕ) : Prop := ∃ d, 0 < d ∧ d < m ∧ d % 3 = r ∧ f (p + d) = f p

theorem lab_add {V : Type} {m : ℕ} {f : ℕ → V} (h : ∀ j, f (j + m) = f j) (r p : ℕ) :
    Lab m f r (p + m) ↔ Lab m f r p := by
  unfold Lab
  have : ∀ d, f (p + m + d) = f (p + d) := fun d => by rw [Nat.add_right_comm, h]
  simp only [this, h]

/-- A run of two steps `-1`. -/
theorem rule {V : Type} {G : SimpleGraph V} {m : ℕ} {f : ℕ → V} (h : PT G m f) (hm : m % 3 = 1) (h4 : 4 ≤ m)
    (hw : ∀ s, ¬ Win m (fun j => f (j + s))) (q : ℕ) :
    ¬ ((Lab m f 2 q ∨ Lab m f 1 (q + 1)) ∧ (Lab m f 0 (q + 2) ∨ Lab m f 2 (q + 3))) := by
  rintro ⟨h1, h2⟩
  -- positions relative to `q`; edges `0` and `2`, steps `-1` at `1` and `2`
  obtain ⟨x, u, hx, hx3, hu, hxu⟩ : ∃ x u, x < m ∧ (3 ≤ x ∧ x % 3 = 2) ∧ u ≤ 1 ∧ f (x + q) = f (u + q) := by
    rcases h1 with ⟨d, d0, d1, d2, e⟩ | ⟨d, d0, d1, d2, e⟩
    · refine ⟨d, 0, d1, ⟨?_, d2⟩, by omega, by rw [Nat.add_comm, e, Nat.zero_add]⟩
      by_contra hlt
      have : d = 2 := by omega
      subst this; exact h.ne2 q e.symm
    · have hd1 : d ≠ 1 := by rintro rfl; exact h.ne1 (q + 1) e.symm
      have hdm : d + 1 ≠ m := by omega
      refine ⟨d + 1, 1, by omega, ⟨by omega, by omega⟩, by omega, ?_⟩
      have e1 : d + 1 + q = q + 1 + d := by omega
      rw [e1, e, Nat.add_comm]
  obtain ⟨y, w, hy, hy3, hw', hyw⟩ : ∃ y w, y < m ∧ (3 ≤ y ∧ y % 3 = 2) ∧ (w = 2 ∨ w = 3) ∧
      f (y + q) = f (w + q) := by
    rcases h2 with ⟨d, d0, d1, d2, e⟩ | ⟨d, d0, d1, d2, e⟩
    · have hdm : d + 1 ≠ m := by
        intro hd
        have e1 : q + 2 + d = q + 1 + m := by omega
        rw [e1, h.per] at e
        exact h.ne1 (q + 1) e
      refine ⟨d + 2, 2, by omega, ⟨by omega, by omega⟩, by omega, ?_⟩
      have e1 : d + 2 + q = q + 2 + d := by omega
      rw [e1, e, Nat.add_comm]
    · have hdm : d + 2 ≠ m := by
        intro hd
        have e1 : q + 3 + d = q + 1 + m := by omega
        rw [e1, h.per] at e
        exact h.ne2 (q + 1) e
      refine ⟨d + 3, 3, by omega, ⟨by omega, by omega⟩, by omega, ?_⟩
      have e1 : d + 3 + q = q + 3 + d := by omega
      rw [e1, e, Nat.add_comm]
  exact hw q ⟨0, 2, x, y, u, w, by omega, hxu, hyw⟩

/-- If no rotation has a two-step colouring, visits at distances `≡ 2` occur exactly at alternate positions. -/
theorem alternate {V : Type} {G : SimpleGraph V} {m : ℕ} {f : ℕ → V} (h : PT G m f) (hm : m % 3 = 1) (h4 : 4 ≤ m)
    (hns : ∀ p, ¬ Single m f p) (hw : ∀ s, ¬ Win m (fun j => f (j + s))) (p : ℕ) :
    (Lab m f 2 p ↔ ¬ Lab m f 2 (p + 1)) ∧ (Lab m f 2 p → ¬ Lab m f 0 p ∧ ¬ Lab m f 1 p) := by
  have R := rule h hm h4 hw
  have hall : ∀ p, Lab m f 0 p ∨ Lab m f 1 p ∨ Lab m f 2 p := by
    intro p
    have h1 := hns p
    unfold Single at h1
    push Not at h1
    obtain ⟨x, hx, hne⟩ := h1
    obtain ⟨d, hdl, hf, hr⟩ := rep h.per (by omega) p x
    have hd0 : d ≠ 0 := by rintro rfl; rw [Nat.zero_add] at hr; exact hne hr.symm
    have e : f (p + d) = f p := by rw [Nat.add_comm, hf, hx]
    have : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases this with c | c | c
    · exact Or.inl ⟨d, by omega, hdl, c, e⟩
    · exact Or.inr (Or.inl ⟨d, by omega, hdl, c, e⟩)
    · exact Or.inr (Or.inr ⟨d, by omega, hdl, c, e⟩)
  have other : ∀ p d, 0 < d → d < m → f (p + d) = f p → ∀ r, (m - d) % 3 = r → Lab m f r (p + d) := by
    intro p d d0 d1 e r hr
    refine ⟨m - d, by omega, by omega, hr, ?_⟩
    have : p + d + (m - d) = p + m := by omega
    rw [this, h.per, e]
  -- no two consecutive `1`
  have BB : ∀ p, Lab m f 1 p → ¬ Lab m f 1 (p + 1) := by
    intro p h1 h2
    have hB : ∀ k, Lab m f 1 (p + k) ∧ Lab m f 1 (p + k + 1) := by
      intro k
      induction k with
      | zero => exact ⟨h1, h2⟩
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        have r1 := R (p + k)
        have r0 := fun hx => R (p + k) ⟨Or.inr ih.2, hx⟩
        have hp : ∀ q, q + 1 = p + k → ¬ Lab m f 2 (p + k + 2) := by
          intro q hq hx
          refine R q ⟨Or.inr (by rw [hq]; exact ih.1), Or.inr ?_⟩
          have : q + 3 = p + k + 2 := by omega
          rw [this]; exact hx
        have hp' : ¬ Lab m f 2 (p + k + 2) := by
          intro hx
          refine R (p + k + m - 1) ⟨Or.inr ?_, Or.inr ?_⟩
          · have : p + k + m - 1 + 1 = p + k + m := by omega
            rw [this, lab_add h.per]; exact ih.1
          · have : p + k + m - 1 + 3 = p + k + 2 + m := by omega
            rw [this, lab_add h.per]; exact hx
        rcases hall (p + k + 2) with c | c | c
        · exact absurd (Or.inl c) r0
        · exact c
        · exact absurd c hp'
    obtain ⟨d, d0, d1, d2, e⟩ := h1
    have h0 := other p d d0 d1 e 0 (by omega)
    refine R (p + d + m - 2) ⟨Or.inr ?_, Or.inl ?_⟩
    · have : p + d + m - 2 + 1 = p + (d + m - 1) := by omega
      rw [this]; exact (hB _).1
    · have : p + d + m - 2 + 2 = p + d + m := by omega
      rw [this, lab_add h.per]; exact h0
  have BF : ∀ p, Lab m f 1 p → ¬ Lab m f 0 (p + 1) := by
    intro p h1 h0
    refine R (p + m - 1) ⟨Or.inr ?_, Or.inl ?_⟩
    · have : p + m - 1 + 1 = p + m := by omega
      rw [this, lab_add h.per]; exact h1
    · have : p + m - 1 + 2 = p + 1 + m := by omega
      rw [this, lab_add h.per]; exact h0
  -- no two consecutive `0`
  have FF : ∀ p, Lab m f 0 p → ¬ Lab m f 0 (p + 1) := by
    intro p h1 h2
    have hB : ∀ k q, q + k = p + m → Lab m f 0 q ∧ Lab m f 0 (q + 1) := by
      intro k
      induction k with
      | zero =>
        intro q hq
        have e1 : q = p + m := by omega
        subst e1
        have e2 : p + m + 1 = p + 1 + m := by omega
        rw [e2, lab_add h.per, lab_add h.per]; exact ⟨h1, h2⟩
      | succ k ih =>
        intro q hq
        obtain ⟨i1, i2⟩ := ih (q + 1) (by omega)
        refine ⟨?_, i1⟩
        rcases hall q with c | c | c
        · exact c
        · exact absurd i1 (BF q c)
        · exact absurd ⟨Or.inl c, Or.inl i2⟩ (R q)
    obtain ⟨d, d0, d1, d2, e⟩ := h1
    have h0 := other p d d0 d1 e 1 (by omega)
    exact BF _ h0 (hB (m - d) (p + d) (by omega)).2
  have B2 : ∀ p, Lab m f 1 p → Lab m f 2 (p + 1) := by
    intro p h1
    rcases hall (p + 1) with c | c | c
    · exact absurd c (BF p h1)
    · exact absurd c (BB p h1)
    · exact c
  have F2 : ∀ p, Lab m f 0 (p + 1) → Lab m f 2 p := by
    intro p h1
    rcases hall p with c | c | c
    · exact absurd h1 (FF p c)
    · exact absurd h1 (BF p c)
    · exact c
  have GG : ∀ p, Lab m f 2 p → ¬ Lab m f 2 (p + 1) := by
    intro p h1 h2
    have c3 : ¬ Lab m f 2 (p + 3) := fun c => R p ⟨Or.inl h1, Or.inr c⟩
    have c4 : ¬ Lab m f 0 (p + 3) := fun c => R (p + 1) ⟨Or.inl h2, Or.inl c⟩
    have c5 : ¬ Lab m f 2 (p + 4) := fun c => R (p + 1) ⟨Or.inl h2, Or.inr c⟩
    rcases hall (p + 3) with c | c | c
    · exact c4 c
    · exact c5 (B2 _ c)
    · exact c3 c
  have F2' : ∀ p, Lab m f 0 p → Lab m f 2 (p + 1) := by
    intro p h1
    rcases hall (p + 1) with c | c | c
    · exact absurd c (FF p h1)
    · exfalso
      have g1 : Lab m f 2 (p + m - 1) := F2 _ (by
        have : p + m - 1 + 1 = p + m := by omega
        rw [this, lab_add h.per]; exact h1)
      refine R (p + m - 1) ⟨Or.inl g1, Or.inr ?_⟩
      have : p + m - 1 + 3 = p + 1 + 1 + m := by omega
      rw [this, lab_add h.per]; exact B2 _ c
    · exact c
  refine ⟨⟨GG p, ?_⟩, fun h2 => ⟨fun h0 => GG p h2 (F2' p h0), fun h1 => GG p h2 (B2 p h1)⟩⟩
  intro hn
  rcases hall p with c | c | c
  · exact absurd (F2' p c) hn
  · exact absurd (B2 p c) hn
  · exact c

theorem rev_single {V : Type} {m : ℕ} {f : ℕ → V} (h : ∀ j, f (j + m) = f j) (hm : 0 < m) {s t : ℕ}
    (_hst : s ≤ t) (htm : t < m) (hns : ∀ p, ¬ Single m f p) (p : ℕ) : ¬ Single m (rev m s t f) p := by
  intro hp
  let σ : ℕ → ℕ := fun r => if s ≤ r ∧ r ≤ t then s + t - r else r
  have hσ : ∀ r < m, σ r < m := by intro r hr; simp only [σ]; split_ifs <;> omega
  have hσσ : ∀ r, σ (σ r) = r := by intro r; simp only [σ]; split_ifs <;> omega
  have hrev : ∀ j, rev m s t f j = f (σ (j % m)) := by
    intro j; unfold rev; simp only [σ]; split_ifs <;> rfl
  apply hns (σ (p % m))
  intro x hx
  have hxm : x % m < m := Nat.mod_lt _ hm
  have hpm : p % m < m := Nat.mod_lt _ hm
  have h1 := hp (σ (x % m)) (by
    rw [hrev, hrev, Nat.mod_eq_of_lt (hσ _ hxm), hσσ, per_mod h, hx])
  rw [Nat.mod_eq_of_lt (hσ _ hxm)] at h1
  rw [Nat.mod_eq_of_lt (hσ _ hpm), ← h1, hσσ]

theorem case_one {V : Type} [Fintype V] {G : SimpleGraph V} {m : ℕ} {f : ℕ → V} (h : PT G m f)
    (hm : m % 3 = 1) : ∃ c : G.edgeSet → Fin 3, IsStrongMajority G c := by
  have h4 : 4 ≤ m := by have := h.two; omega
  by_cases hs : ∃ p, Single m f p
  · obtain ⟨p, hp⟩ := hs
    refine good_one_single (h.shift p) hm ?_
    intro x hx
    have hx' : f (x + p) = f p := by simpa using hx
    have h1 := hp (x + p) hx'
    exact Nat.ModEq.add_right_cancel' p (by simpa [Nat.ModEq] using h1)
  push Not at hs
  by_contra hbad
  have harc : ∃ s D, Arc m f s D := by
    have h1 := hs 0
    unfold Single at h1
    push Not at h1
    obtain ⟨x, hx, hne⟩ := h1
    refine ⟨0, x % m, ?_, Nat.mod_lt _ (by omega), ?_, fun j _ _ => hs j⟩
    · rw [Nat.zero_mod] at hne; omega
    · rw [Nat.zero_add, per_mod h.per, hx]
  obtain ⟨s, D, hD3, hDm, e, hp, hinj⟩ := exists_min_arc h (by omega) harc
  have hg := h.shift s
  have hgs : ∀ p, ¬ Single m (fun j => f (j + s)) p := by
    intro p hp
    apply hs (p + s)
    intro x hx
    have hle : s ≤ m * s := Nat.le_mul_of_pos_left s (by omega)
    have h2 : x + m * s - s + s = x + m * s := by omega
    have h1 := hp (x + m * s - s) (by simp only [h2, per_mul h.per, hx])
    have h3 := Nat.ModEq.add_right s h1
    rw [h2] at h3
    have h4 : (x + m * s) % m = (p + s) % m := h3
    rwa [Nat.add_mul_mod_self_left] at h4
  generalize hF : (fun j => f (j + s)) = F at *
  have hFj : ∀ j, f (j + s) = F j := fun j => by rw [← hF]
  simp only [hFj] at e hp hinj
  have A1 := alternate hg hm h4 hgs (fun s hw => hbad (good_win (hg.shift s) hw))
  have hr := hg.reverse (s := 0) (t := D) (by omega) hDm e
  have A2 := alternate hr hm h4 (rev_single hg.per (by omega) (by omega) hDm hgs)
    (fun s hw => hbad (good_win (hr.shift s) hw))
  have hFm : F m = F 0 := by simpa using hg.per 0
  have Rm : rev m 0 D F m = F 0 := by
    have h1 := hr.per 0
    rw [Nat.zero_add] at h1
    rw [h1, rev_at (x := D) (by omega) (by omega), e]
  have RD : rev m 0 D F D = F 0 := rev_at (by omega) (by omega)
  have R0 : rev m 0 D F 0 = F D := rev_at (by omega) (by omega)
  -- a visit at an inner position `j`, seen in both tours
  have trans : ∀ j r, 0 < j → j < D → Lab m (rev m 0 D F) r (D - j) → ∃ r', r' % 3 = (r + D + D + D - j - j) % 3
      ∧ ∃ q, D < q ∧ q < m ∧ F q = F j ∧ q % 3 = (r + D - j) % 3 := by
    intro j r j0 j1 ⟨d, d0, d1, d2, he⟩
    refine ⟨r + D + D + D - j - j, rfl, D - j + d, ?_⟩
    have e1 : rev m 0 D F (D - j) = F j := rev_at (by omega) (by omega)
    rw [e1] at he
    rcases Nat.lt_trichotomy (D - j + d) m with c | c | c
    · by_cases c' : D - j + d ≤ D
      · exfalso
        rw [rev_at (x := j - d) c (by omega)] at he
        have := hinj j (j - d) j0 j1 (by omega) (by omega) he.symm
        omega
      · rw [rev_at (x := D - j + d) c (by omega)] at he
        exact ⟨by omega, c, he, by omega⟩
    · exfalso
      rw [c, Rm] at he
      have := hinj j 0 j0 j1 (by omega) (by omega) he.symm
      omega
    · exfalso
      have e2 : D - j + d = (D - j + d - m) + m := by omega
      rw [e2, hr.per, rev_at (x := D - (D - j + d - m)) (by omega) (by omega)] at he
      have := hinj j _ j0 j1 (by omega) (by omega) he.symm
      omega
  have mk : ∀ p q r, p < q → q < m → F q = F p → (q - p) % 3 = r → Lab m F r p := by
    intro p q r h1 h2 h3 h4
    refine ⟨q - p, by omega, by omega, h4, ?_⟩
    have : p + (q - p) = q := by omega
    rw [this, h3]
  have cD : D % 3 = 2 ∨ D % 3 = 0 ∨ D % 3 = 1 := by omega
  rcases cD with c | c
  · -- `D = 2 mod 3`: position 2
    have g0 : Lab m F 2 0 := mk 0 D 2 (by omega) hDm e.symm (by omega)
    have g2 : Lab m F 2 2 := by
      have a0 := (A1 0).1; have a1 := (A1 1).1
      by_contra hn
      exact (a0.mp g0) (a1.mpr hn)
    have k0 : Lab m (rev m 0 D F) 2 D := by
      refine ⟨m - D, by omega, by omega, by omega, ?_⟩
      have : D + (m - D) = m := by omega
      rw [this, Rm, RD]
    have k2 : Lab m (rev m 0 D F) 2 (D - 2) := by
      have a0 := (A2 (D - 2)).1; have a1 := (A2 (D - 1)).1
      have e1 : D - 2 + 1 = D - 1 := by omega
      have e2 : D - 1 + 1 = D := by omega
      rw [e1] at a0; rw [e2] at a1
      exact a0.mpr (fun hn => (a1.mp hn) k0)
    obtain ⟨_, _, q, q1, q2, q3, q4⟩ := trans 2 2 (by omega) (by omega) k2
    exact ((A1 2).2 g2).1 (mk 2 q 0 (by omega) q2 q3 (by omega))
  · -- `D ≠ 2 mod 3`: position 1
    have n0 : ¬ Lab m F 2 0 := by
      intro hn
      have := (A1 0).2 hn
      rcases c with c | c
      · exact this.1 (mk 0 D 0 (by omega) hDm e.symm (by omega))
      · exact this.2 (mk 0 D 1 (by omega) hDm e.symm (by omega))
    have g1 : Lab m F 2 1 := by
      by_contra hn; exact n0 ((A1 0).1.mpr hn)
    have k0 : ¬ Lab m (rev m 0 D F) 2 D := by
      intro hn
      have := (A2 D).2 hn
      have e1 : D + (m - D) = m := by omega
      rcases c with c | c
      · exact this.2 ⟨m - D, by omega, by omega, by omega, by rw [e1, Rm, RD]⟩
      · exact this.1 ⟨m - D, by omega, by omega, by omega, by rw [e1, Rm, RD]⟩
    have k1 : Lab m (rev m 0 D F) 2 (D - 1) := by
      have a1 := (A2 (D - 1)).1
      have e2 : D - 1 + 1 = D := by omega
      rw [e2] at a1
      exact a1.mpr k0
    obtain ⟨_, _, q, q1, q2, q3, q4⟩ := trans 1 2 (by omega) (by omega) k1
    have h2 := (A1 1).2 g1
    rcases c with c | c
    · exact h2.1 (mk 1 q 0 (by omega) q2 q3 (by omega))
    · exact h2.2 (mk 1 q 1 (by omega) q2 q3 (by omega))

theorem exists_colouring {V : Type} [Fintype V] (G : SimpleGraph V) (hG : IsEulerianGraph G) :
    ∃ c : G.edgeSet → Fin 3, IsStrongMajority G c := by
  obtain ⟨m, f, hT⟩ := exists_tour G hG
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    exact colour_graph G 0 f hT (fun _ => 0) (fun _ => by omega) (fun j hj => absurd hj (by omega))
  · have h := hT.pt h0
    have c : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases c with c | c | c
    · exact good_zero h c
    · exact case_one h c
    · exact case_two h c

theorem solution : Statement := by
  intro V _ G hG
  exact iInf₂_le (3 : ℕ) (exists_colouring G hG)

end Swarm
