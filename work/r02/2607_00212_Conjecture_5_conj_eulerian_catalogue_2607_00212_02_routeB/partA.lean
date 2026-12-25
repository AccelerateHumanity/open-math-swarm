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
    exact SimpleGraph.Walk.mk_mem_edges_iff_exists.mp (key2 a (key4 a) b hab)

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

end Swarm
