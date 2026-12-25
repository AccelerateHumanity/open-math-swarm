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

/-- Excess of colour `i` at the label `l`, counted over the cuts only. -/
def cutExc (K : ℕ) (lab : ℕ → ℕ) (t : ℕ → ℕ → ℤ) (l i : ℕ) : ℤ :=
  ((List.range K).map fun k => if lab k = l then t k i else 0).sum

/-- Contribution to colour `i` of a visit whose two edges have colours `a` and `b`. -/
def two (a b i : ℕ) : ℤ := (if a = i then 1 else 0) + (if b = i then 1 else 0) - 1

theorem two_nonpos {a b : ℕ} (h : a ≠ b) (i : ℕ) : two a b i ≤ 0 := by
  unfold two; split_ifs <;> omega

theorem exists_col (K : ℕ) (pos L A D : ℕ → ℕ) (h0 : pos 0 = 0)
    (hs : ∀ k < K, pos (k + 1) = pos k + L k) :
    ∃ col : ℕ → ℕ, (∀ j, col j < 3) ∧ ∀ k < K, ∀ r < L k, col (pos k + r) = (A k + D k * r) % 3 := by
  induction K with
  | zero => exact ⟨fun _ => 0, fun _ => by norm_num, fun k hk => by omega⟩
  | succ K ih =>
    obtain ⟨col, h1, h2⟩ := ih fun k hk => hs k (by omega)
    have hmono : ∀ k ≤ K, pos k ≤ pos K := by
      intro k hk
      clear ih h1 h2
      induction K, hk using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ihn =>
        have := hs n (by omega)
        have := ihn (fun k hk => hs k (by omega))
        omega
    refine ⟨fun j => if j < pos K then col j else (A K + D K * (j - pos K)) % 3, ?_, ?_⟩
    · intro j
      dsimp only
      split_ifs
      · exact h1 j
      · exact Nat.mod_lt _ (by norm_num)
    · intro k hk r hr
      dsimp only
      rcases Nat.lt_or_ge k K with h | h
      · have h3 := hs k (by omega)
        have h4 := hmono (k + 1) (by omega)
        rw [ite_eq_left (by omega)]
        exact h2 k h r hr
      · obtain rfl : k = K := by omega
        rw [ite_eq_right (by omega)]
        congr 3
        omega

theorem exists_seg (K : ℕ) (pos L : ℕ → ℕ) (h0 : pos 0 = 0)
    (hs : ∀ k < K, pos (k + 1) = pos k + L k) :
    ∀ j < pos K, ∃ k < K, ∃ r < L k, j = pos k + r := by
  induction K with
  | zero => intro j hj; omega
  | succ K ih =>
    intro j hj
    rcases Nat.lt_or_ge j (pos K) with h | h
    · obtain ⟨k, hk, r, hr, e⟩ := ih (fun k hk => hs k (by omega)) j h
      exact ⟨k, by omega, r, hr, e⟩
    · have := hs K (by omega)
      exact ⟨K, by omega, j - pos K, by omega, by omega⟩

theorem step_ne (a d r : ℕ) (hd : d = 1 ∨ d = 2) : (a + d * r) % 3 ≠ (a + d * (r + 1)) % 3 := by
  rcases hd with rfl | rfl <;> omega

theorem leaf_core {V : Type} (m : ℕ) (f : ℕ → V) (hcl : f m = f 0) (φ : ℕ → V) (n : ℕ)
    (hinj : ∀ l < n, ∀ l' < n, φ l = φ l' → l = l')
    (K : ℕ) (hK : 0 < K) (pos L lab A D B : ℕ → ℕ)
    (h0 : pos 0 = 0) (hm : pos K = m) (hs : ∀ k < K, pos (k + 1) = pos k + L k) (hL : ∀ k < K, 1 ≤ L k)
    (hf : ∀ k < K, f (pos k) = φ (lab k)) (hlab : ∀ k < K, lab k < n)
    (hA : ∀ k < K, A k < 3)
    (hD : ∀ k < K, D k = 1 ∨ D k = 2) (hB : ∀ k < K, B k = (A k + D k * (L k - 1)) % 3)
    (t : ℕ → ℕ → ℤ) (ht : ∀ k < K, ∀ i, t k i = two (B (if k = 0 then K - 1 else k - 1)) (A k) i)
    (hopen : ∀ l < n, (∃ j < m, f j = φ l ∧ ∀ k < K, j ≠ pos k) → ∀ i < 3, cutExc K lab t l i ≤ 0)
    (hE : ∀ k < K, L k = 1 → ∀ i < 3,
      cutExc K lab t (lab k) i + cutExc K lab t (lab (if k + 1 = K then 0 else k + 1)) i
        ≤ if i = A k then 1 else -1)
    (hS : ∀ k < K, 2 ≤ L k → ∀ i < 3,
      cutExc K lab t (lab k) i + two (A k) ((A k + D k) % 3) i ≤ if i = A k then 1 else -1)
    (hT : ∀ k < K, 2 ≤ L k → ∀ i < 3,
      cutExc K lab t (lab (if k + 1 = K then 0 else k + 1)) i + two (B k) ((B k + 2 * D k) % 3) i
        ≤ if i = B k then 1 else -1) :
    ∃ col : ℕ → ℕ, (∀ j, col j < 3) ∧
      ∀ j < m, ∀ i < 3, exc m f col (f j) i + exc m f col (f (j + 1)) i ≤ if i = col j then 1 else -1 := by
  classical
  obtain ⟨col, hc3, hcol⟩ := exists_col K pos L A D h0 hs
  refine ⟨col, hc3, ?_⟩
  have hseg := exists_seg K pos L h0 hs
  rw [hm] at hseg
  have hmono : ∀ b ≤ K, ∀ a < b, pos a < pos b := by
    intro b
    induction b with
    | zero => intro _ a ha; omega
    | succ b ih =>
      intro hb a ha
      have h1 := hs b (by omega)
      have h2 := hL b (by omega)
      rcases Nat.lt_or_ge a b with h | h
      · have := ih (by omega) a h; omega
      · obtain rfl : a = b := by omega
        omega
  have hposinj : ∀ a < K, ∀ b < K, pos a = pos b → a = b := by
    intro a ha b hb hab
    rcases Nat.lt_trichotomy a b with h | h | h
    · have := hmono b hb.le a h; omega
    · exact h
    · have := hmono a ha.le b h; omega
  have hposlt : ∀ k < K, pos k < m := fun k hk => hm ▸ hmono K le_rfl k hk
  -- interior positions are not cuts
  have hnc : ∀ k < K, ∀ r < L k, 1 ≤ r → ∀ k' < K, pos k + r ≠ pos k' := by
    intro k hk r hr hr1 k' hk' h
    have h1 := hs k hk
    rcases Nat.lt_or_ge k k' with h2 | h2
    · rcases Nat.lt_or_ge (k + 1) k' with h3 | h3
      · have := hmono k' hk'.le (k + 1) h3; omega
      · obtain rfl : k' = k + 1 := by omega
        omega
    · rcases Nat.lt_or_ge k' k with h3 | h3
      · have := hmono k hk.le k' h3; omega
      · obtain rfl : k' = k := by omega
        omega
  have hcolA : ∀ k < K, col (pos k) = A k := by
    intro k hk
    have := hcol k hk 0 (hL k hk)
    rw [Nat.add_zero, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt (hA k hk)] at this
    exact this
  have hcolB : ∀ k < K, col (pos k + (L k - 1)) = B k := by
    intro k hk
    rw [hcol k hk _ (by have := hL k hk; omega), hB k hk]
  have htwo : ∀ i j, tau m col i j = two (prv m col j) (col j) i := fun i j => rfl
  have htauc : ∀ k < K, ∀ i, tau m col i (pos k) = t k i := by
    intro k hk i
    rw [htwo, ht k hk, hcolA k hk]
    congr 1
    unfold prv
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      rw [h0, ite_eq_left rfl, ite_eq_left rfl, ← hcolB (K - 1) (by omega)]
      congr 1
      have h1 := hs (K - 1) (by omega)
      rw [Nat.sub_add_cancel hK, hm] at h1
      have := hL (K - 1) (by omega)
      omega
    · have h1 := hs (k - 1) (by omega)
      have h2 := hL (k - 1) (by omega)
      rw [Nat.sub_add_cancel h] at h1
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ← hcolB (k - 1) (by omega)]
      congr 1
      omega
  have htaui : ∀ k < K, ∀ r < L k, 1 ≤ r → ∀ i,
      tau m col i (pos k + r) = two ((A k + D k * (r - 1)) % 3) ((A k + D k * r) % 3) i := by
    intro k hk r hr hr1 i
    rw [htwo, hcol k hk r hr]
    congr 1
    unfold prv
    rw [ite_eq_right (by omega), ← hcol k hk (r - 1) (by omega)]
    congr 1
    omega
  have hneg : ∀ j < m, (∀ k < K, j ≠ pos k) → ∀ i, tau m col i j ≤ 0 := by
    intro j hj hnj i
    obtain ⟨k, hk, r, hr, rfl⟩ := hseg j hj
    have hr1 : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h; exact absurd rfl (hnj k hk)
      · exact h
    rw [htaui k hk r hr hr1]
    apply two_nonpos
    have := step_ne (A k) (D k) (r - 1) (hD k hk)
    rwa [Nat.sub_add_cancel hr1] at this
  -- splitting the excess
  let P : Finset ℕ := (range K).image pos
  have hPm : P ⊆ range m := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    exact mem_range.mpr (hposlt k (mem_range.mp hk))
  have hsplit : ∀ v i, exc m f col v i = (∑ j ∈ range m \ P, if f j = v then tau m col i j else 0)
      + ∑ k ∈ range K, if φ (lab k) = v then t k i else 0 := by
    intro v i
    unfold exc
    rw [← Finset.sum_sdiff hPm]
    congr 1
    rw [Finset.sum_image (fun a ha b hb h => hposinj a (mem_range.mp ha) b (mem_range.mp hb) h)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hf k (mem_range.mp hk), htauc k (mem_range.mp hk)]
  have hcutlab : ∀ l < n, ∀ i, (∑ k ∈ range K, if φ (lab k) = φ l then t k i else 0) = cutExc K lab t l i := by
    intro l hl i
    unfold cutExc
    rw [← List.sum_toFinset _ (List.nodup_range), List.toFinset_range]
    apply Finset.sum_congr rfl
    intro k hk
    have : φ (lab k) = φ l ↔ lab k = l :=
      ⟨fun h => hinj _ (hlab k (mem_range.mp hk)) _ hl h, fun h => by rw [h]⟩
    simp only [this]
  have hnotP : ∀ j ∈ range m \ P, j < m ∧ ∀ k < K, j ≠ pos k := by
    intro j hj
    rw [Finset.mem_sdiff] at hj
    refine ⟨mem_range.mp hj.1, fun k hk h => hj.2 ?_⟩
    exact Finset.mem_image.mpr ⟨k, mem_range.mpr hk, h.symm⟩
  have hnonpos : ∀ v i, ∀ j ∈ range m \ P, (if f j = v then tau m col i j else 0) ≤ 0 := by
    intro v i j hj
    split_ifs
    · exact hneg j (hnotP j hj).1 (hnotP j hj).2 i
    · exact le_rfl
  have hcutle : ∀ k < K, ∀ i, exc m f col (φ (lab k)) i ≤ cutExc K lab t (lab k) i := by
    intro k hk i
    rw [hsplit, hcutlab _ (hlab k hk)]
    have := Finset.sum_nonpos (hnonpos (φ (lab k)) i)
    linarith
  have hintle : ∀ j < m, (∀ k < K, j ≠ pos k) → ∀ i < 3, exc m f col (f j) i ≤ tau m col i j := by
    intro j hj hnj i hi
    have hjm : j ∈ range m \ P := by
      rw [Finset.mem_sdiff]
      refine ⟨mem_range.mpr hj, fun h => ?_⟩
      obtain ⟨k, hk, h'⟩ := Finset.mem_image.mp h
      exact hnj k (mem_range.mp hk) h'.symm
    have h1 : (∑ j' ∈ range m \ P, if f j' = f j then tau m col i j' else 0) ≤ tau m col i j := by
      rw [← Finset.add_sum_erase _ _ hjm, ite_eq_left rfl]
      have := Finset.sum_nonpos (s := (range m \ P).erase j) (fun j' hj' => hnonpos (f j) i j' (Finset.mem_of_mem_erase hj')) 
      linarith
    have h2 : (∑ k ∈ range K, if φ (lab k) = f j then t k i else 0) ≤ 0 := by
      by_cases h : ∃ k < K, φ (lab k) = f j
      · obtain ⟨k, hk, h⟩ := h
        rw [← h, hcutlab _ (hlab k hk)]
        exact hopen _ (hlab k hk) ⟨j, hj, h.symm, hnj⟩ i hi
      · push Not at h
        apply Finset.sum_nonpos
        intro k hk
        rw [ite_eq_right (h k (mem_range.mp hk))]
    rw [hsplit]
    linarith
  -- the vertex after segment `k`
  have hnext : ∀ k < K, f (pos k + L k) = φ (lab (if k + 1 = K then 0 else k + 1)) := by
    intro k hk
    rw [← hs k hk]
    split_ifs with h
    · rw [h, hm, hcl, ← h0, hf 0 hK, h0]
    · exact hf (k + 1) (by omega)
  have hnextlt : ∀ k < K, (if k + 1 = K then 0 else k + 1) < K := by
    intro k hk; split_ifs <;> omega
  intro j hj i hi
  obtain ⟨k, hk, r, hr, rfl⟩ := hseg j hj
  rw [hcol k hk r hr]
  have hdk := hD k hk
  have hak := hA k hk
  rcases Nat.lt_or_ge (L k) 2 with hL2 | hL2
  · -- segment with one edge
    have hL1 : L k = 1 := by have := hL k hk; omega
    obtain rfl : r = 0 := by omega
    have h1 := hcutle k hk i
    have h2 := hcutle _ (hnextlt k hk) i
    rw [← hnext k hk, hL1] at h2
    rw [← hf k hk] at h1
    have h3 := hE k hk hL1 i hi
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hak]
    linarith
  · rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · -- first edge
      subst hr0
      have h1 := hcutle k hk i
      rw [← hf k hk] at h1
      have h2 := hintle (pos k + 1) (by have := hs k hk; have := hmono K le_rfl k hk
                                        rcases Nat.lt_or_ge (k + 1) K with h | h
                                        · have := hmono K le_rfl (k + 1) h; omega
                                        · obtain rfl : K = k + 1 := by omega
                                          omega)
        (hnc k hk 1 (by omega) le_rfl) i hi
      rw [htaui k hk 1 (by omega) le_rfl] at h2
      have h3 := hS k hk hL2 i hi
      simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.mod_eq_of_lt hak] at h2 ⊢
      linarith
    · have hu := hintle (pos k + r) hj (hnc k hk r hr hr0) i hi
      rw [htaui k hk r hr hr0] at hu
      rcases Nat.lt_or_ge (r + 1) (L k) with hr2 | hr2
      · -- interior edge
        have hj' : pos k + (r + 1) < m := by
          have := hs k hk
          rcases Nat.lt_or_ge (k + 1) K with h | h
          · have := hmono K le_rfl (k + 1) h; omega
          · obtain rfl : K = k + 1 := by omega
            omega
        have hv := hintle (pos k + (r + 1)) hj' (hnc k hk (r + 1) hr2 (by omega)) i hi
        rw [htaui k hk (r + 1) hr2 (by omega), Nat.add_sub_cancel] at hv
        rw [Nat.add_assoc]
        refine le_trans (add_le_add hu hv) ?_
        obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        generalize A k = a
        unfold two
        rcases hdk with h | h <;> rw [h] <;> split_ifs <;> omega
      · -- last edge
        obtain rfl : r = L k - 1 := by omega
        have h2 := hcutle _ (hnextlt k hk) i
        rw [← hnext k hk] at h2
        have h3 := hT k hk hL2 i hi
        have h4 : pos k + (L k - 1) + 1 = pos k + L k := by omega
        rw [h4, ← hB k hk]
        rw [← hB k hk] at hu
        have h5 : (A k + D k * (L k - 1 - 1)) % 3 = (B k + 2 * D k) % 3 := by
          rw [hB k hk]
          obtain ⟨s, hs'⟩ : ∃ s, L k = s + 2 := ⟨L k - 2, by omega⟩
          rw [hs']
          rcases hdk with h | h <;> rw [h] <;> omega
        rw [h5] at hu
        have h6 : two ((B k + 2 * D k) % 3) (B k) i = two (B k) ((B k + 2 * D k) % 3) i := by
          unfold two; ring
        rw [h6] at hu
        linarith

/-! ### Configurations -/

/-- A list of segments in tour order: label of the start vertex, and type of the length.
Type `0` means length exactly `1`; type `t = 1, 2, 3` means length congruent to `t` modulo `3`. -/
abbrev Segs := List (ℕ × ℕ)

/-- The flags of the labels (`true`: all visits of the vertex are cuts) and the segments. -/
abbrev Cfg := List Bool × Segs

/-- The length `L` has type `t`. -/
def okT (L t : ℕ) : Prop := (t = 0 → L = 1) ∧ (t ≠ 0 → L % 3 = t % 3)

theorem okT_sub (N t : ℕ) (h : N % 3 = t % 3) (hN : 2 ≤ N) (ht : t = 1 ∨ t = 2 ∨ t = 3) :
    okT (N - 1) (if t = 1 then 3 else t - 1) := by
  unfold okT
  rcases ht with rfl | rfl | rfl <;> norm_num <;> omega

/-- The tour `f` from position `p` on is cut into segments of lengths `Ls` that match `s`. -/
def Real {V : Type} (m : ℕ) (f φ : ℕ → V) : ℕ → List ℕ → Segs → Prop
  | p, [], [] => p = m
  | p, L :: Ls, x :: s => f p = φ x.1 ∧ 1 ≤ L ∧ okT L x.2 ∧ Real m f φ (p + L) Ls s
  | _, _, _ => False

/-- Position of the `k`-th cut. -/
def posn (Ls : List ℕ) (k : ℕ) : ℕ := (Ls.take k).sum

theorem posn_cons (L : ℕ) (Ls : List ℕ) (k : ℕ) : posn (L :: Ls) (k + 1) = L + posn Ls k := by
  simp [posn]

theorem real_index {V : Type} {m : ℕ} {f φ : ℕ → V} : ∀ (s : Segs) (p : ℕ) (Ls : List ℕ), Real m f φ p Ls s →
    p + posn Ls s.length = m ∧ ∀ k < s.length,
      f (p + posn Ls k) = φ (s.getD k (0, 0)).1 ∧ 1 ≤ Ls.getD k 0 ∧ okT (Ls.getD k 0) (s.getD k (0, 0)).2 ∧
      posn Ls (k + 1) = posn Ls k + Ls.getD k 0
  | [], p, [], h => ⟨by simpa [posn, Real] using h, fun k hk => by simp at hk⟩
  | [], p, _ :: _, h => h.elim
  | _ :: _, p, [], h => h.elim
  | x :: s, p, L :: Ls, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨h5, h6⟩ := real_index s (p + L) Ls h4
    refine ⟨by rw [List.length_cons, posn_cons, ← Nat.add_assoc]; exact h5, ?_⟩
    intro k hk
    cases k with
    | zero => exact ⟨by simpa [posn] using h1, by simpa using h2, by simpa using h3, by simp [posn]⟩
    | succ k =>
      obtain ⟨h7, h8, h9, h10⟩ := h6 k (by simpa using hk)
      rw [posn_cons, posn_cons, ← Nat.add_assoc, h10]
      exact ⟨by simpa using h7, by simpa using h8, by simpa using h9, by simp [Nat.add_assoc]⟩

theorem noncut (K : ℕ) (pos L : ℕ → ℕ) (hs : ∀ k < K, pos (k + 1) = pos k + L k) :
    ∀ k < K, ∀ r < L k, 1 ≤ r → ∀ k' < K, pos k + r ≠ pos k' := by
  have hmono : ∀ b ≤ K, ∀ a ≤ b, pos a ≤ pos b := by
    intro b
    induction b with
    | zero => intro _ a ha; obtain rfl : a = 0 := by omega
              exact le_rfl
    | succ b ih =>
      intro hb a ha
      have h1 := hs b (by omega)
      rcases Nat.lt_or_ge b a with h | h
      · obtain rfl : a = b + 1 := by omega
        exact le_rfl
      · have := ih (by omega) a h; omega
  intro k hk r hr hr1 k' hk' h
  have h1 := hs k hk
  rcases Nat.lt_or_ge k k' with h2 | h2
  · have := hmono k' hk'.le (k + 1) h2; omega
  · have := hmono k hk.le k' h2; omega

/-- Cut segment `k` of a list of segments, putting the label `y` at the new cut. -/
def ins : Segs → ℕ → ℕ → ℕ → ℕ → Segs
  | [], _, _, _, _ => []
  | x :: s, 0, y, p, q => (x.1, p) :: (y, q) :: s
  | x :: s, k + 1, y, p, q => x :: ins s k y p q

/-- The same for the list of lengths. -/
def insL : List ℕ → ℕ → ℕ → ℕ → List ℕ
  | [], _, _, _ => []
  | _ :: s, 0, a, b => a :: b :: s
  | x :: s, k + 1, a, b => x :: insL s k a b

/-- `q` is a cut. -/
def IsCut (Ls : List ℕ) (q : ℕ) : Prop := ∃ k < Ls.length, q = posn Ls k

theorem real_length {V : Type} {m : ℕ} {f φ : ℕ → V} : ∀ (s : Segs) (p : ℕ) (Ls : List ℕ), Real m f φ p Ls s →
    Ls.length = s.length
  | [], _, [], _ => rfl
  | [], _, _ :: _, h => h.elim
  | _ :: _, _, [], h => h.elim
  | _ :: s, p, L :: Ls, h => by simp [real_length s (p + L) Ls h.2.2.2]

theorem isCut_cons (L : ℕ) (Ls : List ℕ) (q : ℕ) :
    IsCut (L :: Ls) q ↔ q = 0 ∨ ∃ r, IsCut Ls r ∧ q = L + r := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    cases k with
    | zero => left; simp [posn]
    | succ k => right; exact ⟨posn Ls k, ⟨k, by simpa using hk, rfl⟩, posn_cons L Ls k⟩
  · rintro (rfl | ⟨r, ⟨k, hk, rfl⟩, rfl⟩)
    · exact ⟨0, by simp, by simp [posn]⟩
    · exact ⟨k + 1, by simpa using hk, (posn_cons L Ls k).symm⟩

theorem real_ins {V : Type} {m : ℕ} {f φ : ℕ → V} (z a b t1 t2 : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h1 : okT a t1) (h2 : okT b t2) : ∀ (s : Segs) (p : ℕ) (Ls : List ℕ) (k : ℕ), Real m f φ p Ls s →
    k < s.length → Ls.getD k 0 = a + b → f (p + (posn Ls k + a)) = φ z →
    Real m f φ p (insL Ls k a b) (ins s k z t1 t2) ∧
      (∀ q, IsCut Ls q → IsCut (insL Ls k a b) q) ∧ IsCut (insL Ls k a b) (posn Ls k + a)
  | [], _, _, _, _, hk, _, _ => by simp at hk
  | _ :: _, _, [], _, h, _, _, _ => h.elim
  | x :: s, p, L :: Ls, 0, h, _, hL, hz => by
    obtain ⟨h3, h4, h5, h6⟩ := h
    have hL' : L = a + b := by simpa using hL
    subst hL'
    have hz' : f (p + a) = φ z := by simpa [posn] using hz
    refine ⟨⟨h3, ha, h1, hz', hb, h2, by rw [Nat.add_assoc]; exact h6⟩, ?_, ?_⟩
    · intro q hq
      simp only [insL]
      rw [isCut_cons] at hq ⊢
      rcases hq with hq | ⟨r, hr, rfl⟩
      · exact Or.inl hq
      · right
        exact ⟨b + r, (isCut_cons _ _ _).mpr (Or.inr ⟨r, hr, rfl⟩), by omega⟩
    · simp only [insL]
      rw [isCut_cons]
      right
      exact ⟨0, (isCut_cons _ _ _).mpr (Or.inl rfl), by simp [posn]⟩
  | x :: s, p, L :: Ls, k + 1, h, hk, hL, hz => by
    obtain ⟨h3, h4, h5, h6⟩ := h
    have hz' : f (p + L + (posn Ls k + a)) = φ z := by
      rw [posn_cons] at hz; rw [← hz]; congr 1; omega
    obtain ⟨h7, h8, h9⟩ := real_ins z a b t1 t2 ha hb h1 h2 s (p + L) Ls k h6 (by simpa using hk)
      (by simpa using hL) hz'
    refine ⟨⟨h3, h4, h5, h7⟩, ?_, ?_⟩
    · intro q hq
      simp only [insL]
      rw [isCut_cons] at hq ⊢
      rcases hq with hq | ⟨r, hr, rfl⟩
      · exact Or.inl hq
      · exact Or.inr ⟨r, h8 r hr, rfl⟩
    · simp only [insL]
      rw [isCut_cons, posn_cons]
      exact Or.inr ⟨_, h9, by omega⟩

theorem real_set {V : Type} {m : ℕ} {f φ : ℕ → V} : ∀ (s : Segs) (p : ℕ) (Ls : List ℕ) (k : ℕ),
    Real m f φ p Ls s → Ls.getD k 0 = 1 → Real m f φ p Ls (s.set k ((s.getD k (0, 0)).1, 0))
  | [], _, _, _, h, _ => by simpa using h
  | _ :: _, _, [], _, h, _ => h.elim
  | x :: s, p, L :: Ls, 0, h, hL => by
    obtain ⟨h3, h4, h5, h6⟩ := h
    exact ⟨by simpa using h3, h4, ⟨fun _ => by simpa using hL, fun h => absurd rfl h⟩, h6⟩
  | x :: s, p, L :: Ls, k + 1, h, hL => by
    obtain ⟨h3, h4, h5, h6⟩ := h
    exact ⟨h3, h4, h5, by simpa using real_set s (p + L) Ls k h6 (by simpa using hL)⟩

theorem real_congr {V : Type} {m : ℕ} {f φ φ' : ℕ → V} : ∀ (s : Segs) (p : ℕ) (Ls : List ℕ),
    (∀ x ∈ s, φ' x.1 = φ x.1) → Real m f φ p Ls s → Real m f φ' p Ls s
  | [], _, [], _, h => h
  | [], _, _ :: _, _, h => h.elim
  | _ :: _, _, [], _, h => h.elim
  | x :: s, p, L :: Ls, hc, h => by
    obtain ⟨h3, h4, h5, h6⟩ := h
    exact ⟨h3.trans (hc x (by simp)).symm, h4, h5, real_congr s (p + L) Ls (fun y hy => hc y (by simp [hy])) h6⟩

theorem mem_ins (z t1 t2 : ℕ) : ∀ (s : Segs) (k : ℕ) (x : ℕ × ℕ), x ∈ ins s k z t1 t2 →
    x.1 = z ∨ ∃ y ∈ s, x.1 = y.1
  | [], _, x, h => by simp [ins] at h
  | y :: s, 0, x, h => by
    simp only [ins, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact Or.inr ⟨y, by simp, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨x, by simp [h], rfl⟩
  | y :: s, k + 1, x, h => by
    simp only [ins, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inr ⟨x, by simp, rfl⟩
    · rcases mem_ins z t1 t2 s k x h with h | ⟨w, hw, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨w, by simp [hw], h⟩

theorem ins_ne_nil (z t1 t2 : ℕ) (s : Segs) (k : ℕ) (h : s ≠ []) : ins s k z t1 t2 ≠ [] := by
  cases s with
  | nil => exact absurd rfl h
  | cons x s => cases k <;> simp [ins]

/-- The tour realises the configuration, with the labels standing for the distinct vertices `φ l`. -/
def SemD {V : Type} (m : ℕ) (f : ℕ → V) (c : Cfg) (φ : ℕ → V) (Ls : List ℕ) : Prop :=
  Real m f φ 0 Ls c.2 ∧ c.2 ≠ [] ∧ (∀ x ∈ c.2, x.1 < c.1.length) ∧
  (∀ l < c.1.length, ∀ l' < c.1.length, φ l = φ l' → l = l') ∧
  ∀ l < c.1.length, c.1.getD l false = true → ∀ q < m, f q = φ l → IsCut Ls q

/-- The tour realises the configuration. -/
def Sem {V : Type} (m : ℕ) (f : ℕ → V) (c : Cfg) : Prop := ∃ φ Ls, SemD m f c φ Ls

/-- The children of a configuration. Operation `k < 50`: cut one edge after the start of segment `k`;
`50 + k`: cut one edge before the end of segment `k`; `100 + u`: either all visits of the vertex with label `u`
are cuts, or there is a further visit, at which we cut. -/
def kids (c : Cfg) (op : ℕ) : List Cfg :=
  if op < 100 then
    let k := op % 50
    let x := c.2.getD k (0, 0)
    let r := if x.2 = 1 then 3 else x.2 - 1
    let p := if op < 50 then 0 else r
    let q := if op < 50 then r else 0
    (if x.2 = 1 then [(c.1, c.2.set k (x.1, 0))] else []) ++
      ((c.1 ++ [false], ins c.2 k c.1.length p q) ::
        (List.range c.1.length).flatMap fun u => if c.1.getD u false then [] else [(c.1, ins c.2 k u p q)])
  else
    (c.1.set (op - 100) true, c.2) ::
      (List.range c.2.length).flatMap fun j =>
        if (c.2.getD j (0, 0)).2 = 0 then [] else
          [1, 2, 3].flatMap fun p => [1, 2, 3].flatMap fun q =>
            if (p + q) % 3 = (c.2.getD j (0, 0)).2 % 3 then [(c.1, ins c.2 j (op - 100) p q)] else []

/-- The operation can be applied. -/
def opOK (c : Cfg) (op : ℕ) : Bool :=
  if op < 100 then decide (op % 50 < c.2.length) && decide ((c.2.getD (op % 50) (0, 0)).2 ≠ 0) &&
    decide ((c.2.getD (op % 50) (0, 0)).2 ≤ 3)
  else decide (op - 100 < c.1.length)

theorem sem_cut_old {V : Type} {m : ℕ} {f : ℕ → V} {c : Cfg} {φ : ℕ → V} {Ls : List ℕ} (h : SemD m f c φ Ls)
    (k a b t1 t2 u : ℕ) (hk : k < c.2.length) (ha : 1 ≤ a) (hb : 1 ≤ b) (h1 : okT a t1) (h2 : okT b t2)
    (hL : Ls.getD k 0 = a + b) (hu : u < c.1.length) (hf : f (posn Ls k + a) = φ u) :
    Sem m f (c.1, ins c.2 k u t1 t2) := by
  obtain ⟨hR, hne, hlab, hinj, hcl⟩ := h
  obtain ⟨h3, h4, _⟩ := real_ins u a b t1 t2 ha hb h1 h2 c.2 0 Ls k hR hk hL (by rw [Nat.zero_add]; exact hf)
  refine ⟨φ, _, h3, ins_ne_nil _ _ _ _ _ hne, ?_, hinj, fun l hl hc q hq hfq => h4 q (hcl l hl hc q hq hfq)⟩
  intro x hx
  rcases mem_ins _ _ _ _ _ _ hx with h | ⟨y, hy, h⟩
  · rw [h]; exact hu
  · rw [h]; exact hlab y hy

theorem sem_cut_new {V : Type} {m : ℕ} {f : ℕ → V} {c : Cfg} {φ : ℕ → V} {Ls : List ℕ} (h : SemD m f c φ Ls)
    (k a b t1 t2 : ℕ) (hk : k < c.2.length) (ha : 1 ≤ a) (hb : 1 ≤ b) (h1 : okT a t1) (h2 : okT b t2)
    (hL : Ls.getD k 0 = a + b) (hf : ∀ u < c.1.length, φ u ≠ f (posn Ls k + a)) :
    Sem m f (c.1 ++ [false], ins c.2 k c.1.length t1 t2) := by
  obtain ⟨hR, hne, hlab, hinj, hcl⟩ := h
  let φ' : ℕ → V := fun l => if l < c.1.length then φ l else f (posn Ls k + a)
  have hold : ∀ l < c.1.length, φ' l = φ l := fun l hl => by simp [φ', hl]
  have hnew : φ' c.1.length = f (posn Ls k + a) := by simp [φ']
  have hR' : Real m f φ' 0 Ls c.2 := real_congr c.2 0 Ls (fun x hx => hold _ (hlab x hx)) hR
  obtain ⟨h3, h4, _⟩ := real_ins c.1.length a b t1 t2 ha hb h1 h2 c.2 0 Ls k hR' hk hL
    (by rw [Nat.zero_add]; exact hnew.symm)
  refine ⟨φ', _, h3, ins_ne_nil _ _ _ _ _ hne, ?_, ?_, ?_⟩
  · intro x hx
    simp only [List.length_append, List.length_singleton]
    rcases mem_ins _ _ _ _ _ _ hx with h | ⟨y, hy, h⟩
    · rw [h]; omega
    · rw [h]; have := hlab y hy; omega
  · intro l hl l' hl' he
    simp only [List.length_append, List.length_singleton] at hl hl'
    rcases Nat.lt_or_ge l c.1.length with g | g <;> rcases Nat.lt_or_ge l' c.1.length with g' | g'
    · rw [hold l g, hold l' g'] at he; exact hinj l g l' g' he
    · obtain rfl : l' = c.1.length := by omega
      rw [hold l g, hnew] at he; exact absurd he (hf l g)
    · obtain rfl : l = c.1.length := by omega
      rw [hold l' g', hnew] at he; exact absurd he.symm (hf l' g')
    · omega
  · intro l hl hc q hq hfq
    simp only [List.length_append, List.length_singleton] at hl
    rcases Nat.lt_or_ge l c.1.length with g | g
    · rw [hold l g] at hfq
      have hc' : c.1.getD l false = true := by
        rw [← hc]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left g]
      exact h4 q (hcl l g hc' q hq hfq)
    · obtain rfl : l = c.1.length := by omega
      simp [List.getD_eq_getElem?_getD] at hc

theorem kids_sound {V : Type} {m : ℕ} {f : ℕ → V} {c : Cfg} (h : Sem m f c) (op : ℕ) (hop : opOK c op = true) :
    ∃ c' ∈ kids c op, Sem m f c' := by
  obtain ⟨φ, Ls, h⟩ := h
  have h' := h
  obtain ⟨hR, hne, hlab, hinj, hcl⟩ := h'
  obtain ⟨hend, hidx⟩ := real_index c.2 0 Ls hR
  have hlen := real_length c.2 0 Ls hR
  have hnc := noncut c.2.length (posn Ls) (fun k => Ls.getD k 0) (fun k hk => (hidx k hk).2.2.2)
  have hnc' : ∀ k < c.2.length, ∀ r < Ls.getD k 0, 1 ≤ r → ¬ IsCut Ls (posn Ls k + r) := by
    rintro k hk r hr hr1 ⟨k', hk', e⟩
    exact hnc k hk r hr hr1 k' (hlen ▸ hk') e
  by_cases h100 : op < 100
  · simp only [opOK, h100, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hop
    obtain ⟨⟨hk, ht⟩, ht3⟩ := hop
    simp only [kids, h100, ite_true]
    generalize op % 50 = k at *
    obtain ⟨-, hL1, hokT, hposs⟩ := hidx k hk
    generalize hx : c.2.getD k (0, 0) = x at *
    have hLt := hokT.2 ht
    by_cases hL : Ls.getD k 0 = 1
    · have hx1 : x.2 = 1 := by rw [hL] at hLt; omega
      refine ⟨(c.1, c.2.set k (x.1, 0)), by simp [hx1], φ, Ls, ?_, by simpa using hne, ?_, hinj, hcl⟩
      · have := real_set c.2 0 Ls k hR hL
        rwa [hx] at this
      · intro y hy
        rcases List.mem_or_eq_of_mem_set hy with hy | rfl
        · exact hlab y hy
        · have := hlab x (by rw [← hx, List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk)
          exact this
    · -- the position of the cut
      have key : ∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ Ls.getD k 0 = a + b ∧
          okT a (if op < 50 then 0 else if x.2 = 1 then 3 else x.2 - 1) ∧
          okT b (if op < 50 then (if x.2 = 1 then 3 else x.2 - 1) else 0) := by
        have hx3 : x.2 = 1 ∨ x.2 = 2 ∨ x.2 = 3 := by omega
        by_cases h50 : op < 50
        · refine ⟨1, Ls.getD k 0 - 1, le_rfl, by omega, by omega, ?_, ?_⟩
          · simp [h50, okT]
          · simp only [h50, ite_true, ite_false]; exact okT_sub _ _ hLt (by omega) hx3
        · refine ⟨Ls.getD k 0 - 1, 1, by omega, le_rfl, by omega, ?_, ?_⟩
          · simp only [h50, ite_true, ite_false]; exact okT_sub _ _ hLt (by omega) hx3
          · simp [h50, okT]
      obtain ⟨a, b, ha, hb, hab, ho1, ho2⟩ := key
      by_cases hex : ∃ u < c.1.length, φ u = f (posn Ls k + a)
      · obtain ⟨u, hu, hfu⟩ := hex
        have hopn : c.1.getD u false = false := by
          by_contra hcon
          have hcon' : c.1.getD u false = true := by simpa using hcon
          refine hnc' k hk a (by omega) ha (hcl u hu hcon' _ ?_ hfu.symm)
          have h1 : posn Ls (k + 1) ≤ posn Ls c.2.length := by
            unfold posn
            exact (List.take_sublist_take_left (by omega)).sum_le_sum (by simp)
          omega
        refine ⟨_, ?_, sem_cut_old h k a b _ _ u hk ha hb ho1 ho2 hab hu hfu.symm⟩
        refine List.mem_append_right _ (List.mem_cons_of_mem _ ?_)
        rw [List.mem_flatMap]
        exact ⟨u, List.mem_range.mpr hu, by rw [hopn]; simp⟩
      · push Not at hex
        refine ⟨_, ?_, sem_cut_new h k a b _ _ hk ha hb ho1 ho2 hab hex⟩
        exact List.mem_append_right _ (List.mem_cons_self ..)
  · simp only [opOK, h100, ite_false, decide_eq_true_eq] at hop
    simp only [kids, h100, ite_false]
    generalize op - 100 = u at *
    by_cases hall : ∀ q < m, f q = φ u → IsCut Ls q
    · refine ⟨_, List.mem_cons_self .., φ, Ls, hR, hne, ?_, ?_, ?_⟩
      · simpa using hlab
      · simpa using hinj
      · intro l hl hc q hq hfq
        by_cases hlu : l = u
        · subst hlu; exact hall q hq hfq
        · refine hcl l (by simpa using hl) ?_ q hq hfq
          rw [← hc]
          simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hlu)]
    · push Not at hall
      obtain ⟨q, hq, hfq, hqc⟩ := hall
      obtain ⟨j, hj, r, hr, rfl⟩ := exists_seg c.2.length (posn Ls) (fun k => Ls.getD k 0) (by simp [posn])
        (fun k hk => (hidx k hk).2.2.2) q (by omega)
      have hr1 : 1 ≤ r := by
        rcases Nat.eq_zero_or_pos r with h0 | h0
        · subst h0; exact absurd ⟨j, hlen ▸ hj, rfl⟩ hqc
        · exact h0
      change r < Ls.getD j 0 at hr
      obtain ⟨-, -, hokT, -⟩ := hidx j hj
      have ht : (c.2.getD j (0, 0)).2 ≠ 0 := by
        intro h0
        have := hokT.1 h0
        omega
      have hLt := hokT.2 ht
      have hex : ∀ n : ℕ, ∃ p ∈ [1, 2, 3], okT n p := by
        intro n
        have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases this with h | h | h
        · exact ⟨3, by simp, by unfold okT; omega⟩
        · exact ⟨1, by simp, by unfold okT; omega⟩
        · exact ⟨2, by simp, by unfold okT; omega⟩
      obtain ⟨p1, hp1, ho1⟩ := hex r
      obtain ⟨p2, hp2, ho2⟩ := hex (Ls.getD j 0 - r)
      refine ⟨_, ?_, sem_cut_old h j r (Ls.getD j 0 - r) p1 p2 u hj hr1 (by omega) ho1 ho2 (by omega) hop hfq⟩
      refine List.mem_cons_of_mem _ ?_
      rw [List.mem_flatMap]
      refine ⟨j, List.mem_range.mpr hj, ?_⟩
      rw [ite_eq_right ht, List.mem_flatMap]
      refine ⟨p1, hp1, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨p2, hp2, ?_⟩
      have hp1' : p1 ≠ 0 := by rintro rfl; simp at hp1
      have hp2' : p2 ≠ 0 := by rintro rfl; simp at hp2
      have h1 := ho1.2 hp1'
      have h2 := ho2.2 hp2'
      rw [ite_eq_left (by omega)]
      simp

/-! ### Leaves -/

/-- Label of the start of segment `k`. -/
def lb (s : Segs) (k : ℕ) : ℕ := (s.getD k (0, 0)).1
/-- Type of segment `k`. -/
def tp (s : Segs) (k : ℕ) : ℕ := (s.getD k (0, 0)).2
/-- First colour of segment `k`, from the code of its colouring. -/
def cA (s : Segs) (cs : List ℕ) (k : ℕ) : ℕ := if tp s k = 0 then cs.getD k 0 % 3 else cs.getD k 0 / 2 % 3
/-- Step of segment `k`. -/
def cD (cs : List ℕ) (k : ℕ) : ℕ := if cs.getD k 0 % 2 = 0 then 1 else 2
/-- Last colour of segment `k`. -/
def cB (s : Segs) (cs : List ℕ) (k : ℕ) : ℕ :=
  (cA s cs k + cD cs k * (if tp s k = 0 then 0 else (tp s k + 2) % 3)) % 3
/-- Contribution of cut `k` to colour `i`. -/
def cT (s : Segs) (cs : List ℕ) (k i : ℕ) : ℤ :=
  two (cB s cs (if k = 0 then s.length - 1 else k - 1)) (cA s cs k) i
/-- The segment after `k` in cyclic order. -/
def nx (s : Segs) (k : ℕ) : ℕ := if k + 1 = s.length then 0 else k + 1

/-- The colouring coded by `cs` works for every tour that realises the configuration. -/
def leafOK (c : Cfg) (cs : List ℕ) : Bool :=
  (List.range c.1.length).all (fun l => c.1.getD l false ||
    (List.range 3).all fun i => decide (cutExc c.2.length (lb c.2) (cT c.2 cs) l i ≤ 0)) &&
  (List.range c.2.length).all fun k => (List.range 3).all fun i =>
    (decide (2 ≤ tp c.2 k ∧ tp c.2 k ≤ 3) || decide (cutExc c.2.length (lb c.2) (cT c.2 cs) (lb c.2 k) i
      + cutExc c.2.length (lb c.2) (cT c.2 cs) (lb c.2 (nx c.2 k)) i ≤ if i = cA c.2 cs k then 1 else -1)) &&
    (decide (tp c.2 k = 0) || (decide (cutExc c.2.length (lb c.2) (cT c.2 cs) (lb c.2 k) i
        + two (cA c.2 cs k) ((cA c.2 cs k + cD cs k) % 3) i ≤ if i = cA c.2 cs k then 1 else -1) &&
      decide (cutExc c.2.length (lb c.2) (cT c.2 cs) (lb c.2 (nx c.2 k)) i
        + two (cB c.2 cs k) ((cB c.2 cs k + 2 * cD cs k) % 3) i ≤ if i = cB c.2 cs k then 1 else -1)))

theorem leaf_sound {V : Type} [Fintype V] (G : SimpleGraph V) {m : ℕ} {f : ℕ → V} (hT : IsTour G m f) {c : Cfg}
    (h : Sem m f c) (cs : List ℕ) (hc : leafOK c cs = true) :
    ∃ c : G.edgeSet → Fin 3, IsStrongMajority G c := by
  obtain ⟨φ, Ls, hR, hne, hlab, hinj, hcl⟩ := h
  obtain ⟨hend, hidx⟩ := real_index c.2 0 Ls hR
  have hlen := real_length c.2 0 Ls hR
  rw [Nat.zero_add] at hend
  simp only [Nat.zero_add] at hidx
  simp only [leafOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at hc
  obtain ⟨hc1, hc2⟩ := hc
  have hcD : ∀ k, cD cs k = 1 ∨ cD cs k = 2 := fun k => by unfold cD; split_ifs <;> simp
  have hcA : ∀ k, cA c.2 cs k < 3 := fun k => by unfold cA; split_ifs <;> omega
  obtain ⟨col, h1, h2⟩ := leaf_core m f hT.1 φ c.1.length hinj c.2.length (List.length_pos_iff.mpr hne)
    (posn Ls) (fun k => Ls.getD k 0) (lb c.2) (cA c.2 cs) (cD cs) (cB c.2 cs) (by simp [posn]) hend
    (fun k hk => (hidx k hk).2.2.2) (fun k hk => (hidx k hk).2.1) (fun k hk => (hidx k hk).1)
    (fun k hk => hlab (c.2.getD k (0, 0)) (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk))
    (fun k _ => hcA k) (fun k _ => hcD k)
    (fun k hk => by
      obtain ⟨-, h3, h4, -⟩ := hidx k hk
      unfold cB
      change okT _ (tp c.2 k) at h4
      by_cases h5 : tp c.2 k = 0
      · rw [h4.1 h5]; simp [h5]
      · have h6 := h4.2 h5
        rw [ite_eq_right h5]
        rcases hcD k with h | h <;> rw [h] <;> omega)
    (cT c.2 cs) (fun k _ i => rfl)
    (fun l hl hex i hi => by
      rcases hc1 l hl with h3 | h3
      · obtain ⟨j, hj, hfj, hn⟩ := hex
        obtain ⟨k, hk, e⟩ := hcl l hl h3 j hj hfj
        exact absurd e (hn k (hlen ▸ hk))
      · exact h3 i hi)
    (fun k hk hL i hi => by
      obtain ⟨-, h3, h4, -⟩ := hidx k hk
      change okT _ (tp c.2 k) at h4
      rcases (hc2 k hk i hi).1 with h5 | h5
      · have h6 := h4.2 (by omega)
        rw [hL] at h6
        omega
      · exact h5)
    (fun k hk hL i hi => by
      obtain ⟨-, h3, h4, -⟩ := hidx k hk
      change okT _ (tp c.2 k) at h4
      rcases (hc2 k hk i hi).2 with h5 | h5
      · have := h4.1 h5; omega
      · exact h5.1)
    (fun k hk hL i hi => by
      obtain ⟨-, h3, h4, -⟩ := hidx k hk
      change okT _ (tp c.2 k) at h4
      rcases (hc2 k hk i hi).2 with h5 | h5
      · have := h4.1 h5; omega
      · exact h5.2)
  exact colour_graph G m f hT col h1 h2

/-- The endpoints of segment `k`, in increasing order of labels. -/
def ends (s : Segs) (k : ℕ) : ℕ × ℕ :=
  if lb s k ≤ lb s (nx s k) then (lb s k, lb s (nx s k)) else (lb s (nx s k), lb s k)

/-- The configuration has a loop or a pair of parallel edges. -/
def bad (c : Cfg) : Bool :=
  (List.range c.2.length).any fun k => decide (tp c.2 k = 0) &&
    (decide (lb c.2 k = lb c.2 (nx c.2 k)) || (List.range k).any fun j => decide (tp c.2 j = 0) &&
      decide (ends c.2 k = ends c.2 j))

theorem bad_sound {V : Type} (G : SimpleGraph V) {m : ℕ} {f : ℕ → V} (hT : IsTour G m f) {c : Cfg}
    (h : Sem m f c) (hc : bad c = true) : False := by
  obtain ⟨φ, Ls, hR, hne, hlab, hinj, hcl⟩ := h
  obtain ⟨hcyc, hadj, hinjE, -⟩ := hT
  obtain ⟨hend, hidx⟩ := real_index c.2 0 Ls hR
  rw [Nat.zero_add] at hend
  simp only [Nat.zero_add] at hidx
  simp only [bad, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  have hK : 0 < c.2.length := List.length_pos_iff.mpr hne
  have hmono : ∀ b ≤ c.2.length, ∀ a < b, posn Ls a < posn Ls b := by
    intro b
    induction b with
    | zero => intro _ a ha; omega
    | succ b ih =>
      intro hb a ha
      have h1 := (hidx b (by omega)).2.2.2
      have h2 := (hidx b (by omega)).2.1
      rcases Nat.lt_or_ge a b with h | h
      · have := ih (by omega) a h; omega
      · obtain rfl : a = b := by omega
        omega
  have hedge : ∀ k < c.2.length, tp c.2 k = 0 → posn Ls k < m ∧ f (posn Ls k) = φ (lb c.2 k) ∧
      f (posn Ls k + 1) = φ (lb c.2 (nx c.2 k)) := by
    intro k hk ht
    obtain ⟨h1, h2, h3, h4⟩ := hidx k hk
    refine ⟨hend ▸ hmono _ le_rfl k hk, h1, ?_⟩
    rw [← h3.1 ht, ← h4]
    unfold nx
    split_ifs with h
    · rw [h, hend, hcyc]
      have := (hidx 0 hK).1
      simpa [posn, lb] using this
    · exact (hidx (k + 1) (by omega)).1
  obtain ⟨k, hk, ht, h⟩ := hc
  obtain ⟨h1, h2, h3⟩ := hedge k hk ht
  rcases h with h | ⟨j, hj, htj, h⟩
  · apply (hadj _ h1).ne
    rw [h2, h3, h]
  · obtain ⟨h4, h5, h6⟩ := hedge j (by omega) htj
    have h7 := hmono k hk.le j hj
    have h8 := hinjE _ h1 _ h4 (by
      rw [h2, h3, h5, h6, Sym2.eq_iff]
      unfold ends at h
      split_ifs at h <;> rw [Prod.mk.injEq] at h <;> obtain ⟨h8, h9⟩ := h <;> rw [h8, h9] <;> simp)
    omega

/-! ### The certificate checker -/

/-- Checks a certificate (a tree in prefix notation) and returns the unread rest:
`0` is a contradictory leaf, `1` a leaf with a colouring, `op + 2` an inner node. -/
def run : ℕ → Cfg → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | n + 1, c, x :: r =>
    if x = 0 then (if bad c then some r else none)
    else if x = 1 then (if leafOK c (r.take c.2.length) then some (r.drop c.2.length) else none)
    else if opOK c (x - 2) then (kids c (x - 2)).foldlM (fun r c' => run n c' r) r else none

theorem foldlM_all {α β : Type} (g : β → α → Option β) : ∀ (l : List α) (b b' : β),
    l.foldlM g b = some b' → ∀ x ∈ l, ∃ y z, g y x = some z
  | [], _, _, _, x, hx => by simp at hx
  | a :: l, b, b', h, x, hx => by
    rw [List.foldlM_cons] at h
    obtain ⟨z, hz, h'⟩ := Option.bind_eq_some_iff.mp h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, z, hz⟩
    · exact foldlM_all g l z b' h' x hx

theorem run_sound {V : Type} [Fintype V] (G : SimpleGraph V) {m : ℕ} {f : ℕ → V} (hT : IsTour G m f) :
    ∀ (n : ℕ) (c : Cfg) (l r : List ℕ), run n c l = some r → Sem m f c →
      ∃ c : G.edgeSet → Fin 3, IsStrongMajority G c
  | 0, _, _, _, h, _ => by simp [run] at h
  | _ + 1, _, [], _, h, _ => by simp [run] at h
  | n + 1, c, x :: l, r, h, hS => by
    rw [run] at h
    split_ifs at h with h1 h2 h3 h4 h5
    · exact (bad_sound G hT hS h2).elim
    · exact leaf_sound G hT hS _ h4
    · obtain ⟨c', hc', hS'⟩ := kids_sound hS _ h5
      obtain ⟨y, z, hyz⟩ := foldlM_all _ _ _ _ h c' hc'
      exact run_sound G hT n c' y z hyz hS'

end Swarm
