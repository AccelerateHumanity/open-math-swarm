import Mathlib

namespace Swarm

open Finset SimpleGraph
open scoped Classical ENNReal

/-- The adjacency spectral radius of a graph on `Fin n`: Mathlib's `spectralRadius` (the largest
absolute value of a point of the spectrum) of the complex adjacency matrix. -/
noncomputable def specRad {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ≥0∞ :=
  spectralRadius ℂ (G.adjMatrix ℂ)

/-- `G ∈ EX(n, F)`: `G` has `n` vertices, contains no copy of `F` as a (not necessarily induced)
subgraph, and has the maximum number `ex(n, F)` of edges among such graphs. -/
def InEX {n : ℕ} {W : Type} (F : SimpleGraph W) (G : SimpleGraph (Fin n)) : Prop :=
  F.Free G ∧ #G.edgeFinset = extremalNumber n F

/-- `G ∈ SPEX(n, F)`: `G` has `n` vertices, contains no copy of `F` as a (not necessarily induced)
subgraph, and has the maximum adjacency spectral radius among such graphs. -/
def InSPEX {n : ℕ} {W : Type} (F : SimpleGraph W) (G : SimpleGraph (Fin n)) : Prop :=
  F.Free G ∧ ∀ G' : SimpleGraph (Fin n), F.Free G' → specRad G' ≤ specRad G

/-- Conjecture 5.1 of L. Liu and B. Ning, "Spectral Turán-type problems on sparse spanning graphs"
(arXiv:2307.14629): let `k` be a fixed positive integer and `n` a sufficiently large integer. Let
`F` be a graph such that `ex(n, F) = n^2/2 - k n + O(1)`. Then `SPEX(n, F) ⊆ EX(n, F)`.
Here `F` may depend on `n`; "`O(1)` and `n` sufficiently large" means: for every bound `C` on the
error term there is a threshold `N` (depending on `k` and `C` only) that works for all `n ≥ N`. -/
def Statement : Prop :=
  ∀ k : ℕ, 0 < k → ∀ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (W : Type) [Fintype W] (F : SimpleGraph W),
      |(extremalNumber n F : ℝ) - ((n : ℝ) ^ 2 / 2 - k * n)| ≤ C →
        ∀ G : SimpleGraph (Fin n), InSPEX F G → InEX F G

/-- The friendship graph: `s` triangles sharing the vertex `none`; it has `2 s + 1` vertices. -/
def friendship (s : ℕ) : SimpleGraph (Option (Fin s × Bool)) where
  Adj
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some p, some q => p.1 = q.1 ∧ p ≠ q
  symm := by
    constructor
    rintro (_ | p) (_ | q) h <;> simp_all [eq_comm]
  loopless := by
    constructor
    rintro (_ | p) h <;> simp_all

/-! ### A graph on `2s` vertices with at most `2s-2` missing edges has a perfect matching -/

lemma exists_partner {V : Type*} [DecidableEq V] {T : Finset V} {E : Finset (Sym2 V)}
    (h : #E + 1 < #T) {x : V} (hx : x ∈ T) : ∃ y ∈ T, x ≠ y ∧ s(x, y) ∉ E := by
  by_contra hc
  push Not at hc
  have h1 : #(T.erase x) ≤ #E := by
    apply Finset.card_le_card_of_injOn (fun y => s(x, y))
    · intro y hy
      have hy' := Finset.mem_erase.1 hy
      exact hc y hy'.2 (Ne.symm hy'.1)
    · intro y _ z _ hyz
      exact Sym2.congr_right.1 hyz
  rw [Finset.card_erase_of_mem hx] at h1
  omega

lemma pick {V : Type*} [DecidableEq V] {T : Finset V} {E : Finset (Sym2 V)} {s : ℕ}
    (hT : #T = 2 * s + 2) (hE : #E ≤ 2 * s) (hET : ∀ e ∈ E, ∀ v ∈ e, v ∈ T) :
    ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ s(x, y) ∉ E ∧ #{e ∈ E | x ∉ e ∧ y ∉ e} ≤ 2 * s - 2 := by
  by_cases hA : ∃ x, ∃ e₁ ∈ E, ∃ e₂ ∈ E, e₁ ≠ e₂ ∧ x ∈ e₁ ∧ x ∈ e₂
  · obtain ⟨x, e₁, h₁, e₂, h₂, hne, hx₁, hx₂⟩ := hA
    have hx := hET e₁ h₁ x hx₁
    obtain ⟨y, hy, hxy, hxyE⟩ := exists_partner (E := E) (by omega) hx
    refine ⟨x, hx, y, hy, hxy, hxyE, ?_⟩
    have hsub : {e ∈ E | x ∉ e ∧ y ∉ e} ⊆ (E.erase e₁).erase e₂ := by
      intro e he
      simp only [Finset.mem_filter] at he
      simp only [Finset.mem_erase]
      refine ⟨?_, ?_, he.1⟩
      · rintro rfl; exact he.2.1 hx₂
      · rintro rfl; exact he.2.1 hx₁
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, h₂⟩),
      Finset.card_erase_of_mem h₁] at this
    omega
  · rcases E.eq_empty_or_nonempty with rfl | ⟨e₁, h₁⟩
    · have : T.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨x, hx⟩ := this
      obtain ⟨y, hy, hxy, hxyE⟩ := exists_partner (E := ∅) (T := T) (by simp; omega) hx
      exact ⟨x, hx, y, hy, hxy, hxyE, by simp⟩
    · obtain ⟨a, ha⟩ : ∃ a, a ∈ e₁ := by
        induction e₁ with | _ a b => exact ⟨a, by simp⟩
      rcases (E.erase e₁).eq_empty_or_nonempty with h0 | ⟨e₂, h₂⟩
      · have hx := hET e₁ h₁ a ha
        obtain ⟨y, hy, hxy, hxyE⟩ := exists_partner (E := E) (by omega) hx
        refine ⟨a, hx, y, hy, hxy, hxyE, ?_⟩
        have hsub : {e ∈ E | a ∉ e ∧ y ∉ e} ⊆ E.erase e₁ := by
          intro e he
          simp only [Finset.mem_filter] at he
          simp only [Finset.mem_erase]
          refine ⟨?_, he.1⟩
          rintro rfl; exact he.2.1 ha
        have := Finset.card_le_card hsub
        rw [h0, Finset.card_empty] at this
        omega
      · have h₂' := Finset.mem_erase.1 h₂
        obtain ⟨c, hc⟩ : ∃ c, c ∈ e₂ := by
          induction e₂ with | _ a b => exact ⟨a, by simp⟩
        have hac : a ≠ c := by
          rintro rfl
          exact hA ⟨a, e₁, h₁, e₂, h₂'.2, h₂'.1.symm, ha, hc⟩
        have hacE : s(a, c) ∉ E := by
          intro h
          by_cases h' : s(a, c) = e₁
          · exact hA ⟨c, e₁, h₁, e₂, h₂'.2, h₂'.1.symm, by rw [← h']; simp, hc⟩
          · exact hA ⟨a, _, h, e₁, h₁, h', by simp, ha⟩
        refine ⟨a, hET _ h₁ a ha, c, hET _ h₂'.2 c hc, hac, hacE, ?_⟩
        have hsub : {e ∈ E | a ∉ e ∧ c ∉ e} ⊆ (E.erase e₁).erase e₂ := by
          intro e he
          simp only [Finset.mem_filter] at he
          simp only [Finset.mem_erase]
          refine ⟨?_, ?_, he.1⟩
          · rintro rfl; exact he.2.2 hc
          · rintro rfl; exact he.2.1 ha
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem h₂, Finset.card_erase_of_mem h₁] at this
        omega

/-- If at most `2s-2` pairs of a `2s`-element set `T` are forbidden, then `T` can be split into `s`
pairs none of which is forbidden. -/
lemma pairing {V : Type*} [DecidableEq V] : ∀ (s : ℕ) (T : Finset V) (E : Finset (Sym2 V)),
    #T = 2 * s → #E ≤ 2 * s - 2 → (∀ e ∈ E, ∀ v ∈ e, v ∈ T) →
    ∃ f : Fin s × Bool → V, Function.Injective f ∧ (∀ p, f p ∈ T) ∧
      ∀ i, s(f (i, false), f (i, true)) ∉ E := by
  intro s
  induction s with
  | zero =>
    intro T E _ _ _
    exact ⟨fun p => p.1.elim0, fun p => p.1.elim0, fun p => p.1.elim0, fun i => i.elim0⟩
  | succ s ih =>
    intro T E hT hE hET
    obtain ⟨x, hx, y, hy, hxy, hxyE, hcard⟩ := pick (s := s) (by omega) (by omega) hET
    obtain ⟨f, hf, hfT, hfE⟩ := ih ((T.erase x).erase y) {e ∈ E | x ∉ e ∧ y ∉ e}
      (by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hxy.symm, hy⟩),
          Finset.card_erase_of_mem hx]
        omega) hcard
      (by
        intro e he v hv
        simp only [Finset.mem_filter] at he
        simp only [Finset.mem_erase]
        refine ⟨?_, ?_, hET e he.1 v hv⟩
        · rintro rfl; exact he.2.2 hv
        · rintro rfl; exact he.2.1 hv)
    have hfT' : ∀ p, f p ≠ y ∧ f p ≠ x ∧ f p ∈ T := by
      intro p
      simpa only [Finset.mem_erase] using hfT p
    refine ⟨fun p => Fin.cases (if p.2 then y else x) (fun i => f (i, p.2)) p.1, ?_, ?_, ?_⟩
    · rintro ⟨i, b⟩ ⟨j, c⟩ h
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => cases b <;> cases c <;> simp_all
        | succ j =>
          have := hfT' (j, c)
          cases b <;> simp at h <;> simp_all
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          have := hfT' (i, b)
          cases c <;> simp at h <;> simp_all
        | succ j =>
          have := hf (by simpa using h)
          simp_all
    · rintro ⟨i, b⟩
      induction i using Fin.cases with
      | zero => cases b <;> simp [hx, hy]
      | succ i => simpa using (hfT' (i, b)).2.2
    · intro i
      induction i using Fin.cases with
      | zero => simpa using hxyE
      | succ i =>
        have h := hfE i
        have h1 := hfT' (i, false)
        have h2 := hfT' (i, true)
        simp only [Finset.mem_filter, Sym2.mem_iff, not_and, not_not, not_or] at h
        intro hc
        exact absurd (h (by simpa using hc) ⟨h1.2.1.symm, h2.2.1.symm⟩)
          (by
            intro h
            exact h1.1.symm (by
              by_contra h'
              exact h2.1.symm (h h')))

/-! ### Edge counts -/

lemma card_add_compl {n : ℕ} (G : SimpleGraph (Fin n)) :
    #G.edgeFinset + #Gᶜ.edgeFinset = n.choose 2 := by
  have h1 : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
    rw [SimpleGraph.disjoint_edgeFinset]; exact disjoint_compl_right
  rw [← Finset.card_union_of_disjoint h1, ← SimpleGraph.edgeFinset_sup]
  have h2 : #(⊤ : SimpleGraph (Fin n)).edgeFinset = n.choose 2 := by
    simpa using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin n)
  rw [← h2]
  congr 1
  ext e
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset, sup_compl_eq_top]

/-- A graph with a universal vertex and no spanning friendship graph misses many edges. -/
lemma universal_bound {s : ℕ} (hs : 1 ≤ s) (G : SimpleGraph (Fin (2 * s + 1)))
    (hG : (friendship s).Free G) (u : Fin (2 * s + 1)) (hu : ∀ v, u ≠ v → G.Adj u v) :
    2 * s - 1 ≤ #Gᶜ.edgeFinset := by
  by_contra hc
  apply hG
  obtain ⟨f, hf, hfT, hfE⟩ := pairing s (univ.erase u) Gᶜ.edgeFinset (by simp) (by omega) (by
    intro e he v hv
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    rintro rfl
    induction e with | _ a b =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj] at he
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact he.2 (hu _ he.1)
    · exact he.2 (hu _ he.1.symm).symm)
  have hfu : ∀ p, u ≠ f p := fun p => (Finset.mem_erase.1 (hfT p)).1.symm
  have hadj : ∀ i, G.Adj (f (i, false)) (f (i, true)) := by
    intro i
    have h := hfE i
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj,
      not_and, not_not] at h
    exact h (fun h => by simpa using hf h)
  refine ⟨⟨⟨fun o => o.elim u f, ?_⟩, ?_⟩⟩
  · rintro (_ | ⟨i, b⟩) (_ | ⟨j, c⟩) h
    · exact h.elim
    · exact hu _ (hfu _)
    · exact (hu _ (hfu _)).symm
    · obtain ⟨h1, h2⟩ := h
      simp only at h1
      subst h1
      cases b <;> cases c
      · exact absurd rfl h2
      · exact hadj i
      · exact (hadj i).symm
      · exact absurd rfl h2
  · rintro (_ | p) (_ | q) h
    · rfl
    · exact absurd h (hfu _)
    · exact absurd h.symm (hfu _)
    · exact congrArg some (hf h)

/-- A copy of the friendship graph on all vertices yields a universal vertex. -/
lemma free_of_no_universal {s : ℕ} (G : SimpleGraph (Fin (2 * s + 1)))
    (h : ∀ u, ∃ v, u ≠ v ∧ ¬ G.Adj u v) : (friendship s).Free G := by
  rintro ⟨φ⟩
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨φ.injective, by simp [mul_comm]⟩
  obtain ⟨v, hv, hv'⟩ := h (φ none)
  obtain ⟨w, rfl⟩ := hbij.2 v
  cases w with
  | none => exact hv rfl
  | some p => exact hv' (φ.toHom.map_rel (show (friendship s).Adj none (some p) from trivial))

/-- The complement of `s - 1` disjoint edges and a path with two edges. -/
lemma exists_dense (s : ℕ) (hs : 1 ≤ s) : ∃ G : SimpleGraph (Fin (2 * s + 1)),
    (∀ u, ∃ v, u ≠ v ∧ ¬ G.Adj u v) ∧ #Gᶜ.edgeFinset ≤ s + 1 := by
  let g : Fin (s + 1) → Sym2 (Fin (2 * s + 1)) := fun i =>
    if h : i.1 < s then s(⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩)
    else s(⟨0, by omega⟩, ⟨2 * s, by omega⟩)
  let H : SimpleGraph (Fin (2 * s + 1)) := SimpleGraph.fromEdgeSet (Set.range g)
  refine ⟨Hᶜ, ?_, ?_⟩
  · have key : ∀ a b : Fin (2 * s + 1), a ≠ b → s(a, b) ∈ Set.range g → a ≠ b ∧ ¬ Hᶜ.Adj a b := by
      intro a b hab hr
      refine ⟨hab, ?_⟩
      simp only [SimpleGraph.compl_adj, not_and, not_not]
      intro _
      exact (SimpleGraph.fromEdgeSet_adj _).2 ⟨hr, hab⟩
    intro u
    by_cases h1 : u.1 = 2 * s
    · refine ⟨⟨0, by omega⟩, key _ _ (Fin.ne_of_val_ne (by change u.1 ≠ 0; omega)) ⟨⟨s, by omega⟩, ?_⟩⟩
      have : u = ⟨2 * s, by omega⟩ := Fin.ext h1
      simp only [g, lt_irrefl, dite_false, this]
      exact Sym2.eq_swap
    · obtain ⟨i, hi | hi⟩ := Nat.even_or_odd' u.1
      · refine ⟨⟨2 * i + 1, by omega⟩, key _ _ (Fin.ne_of_val_ne (by change u.1 ≠ 2 * i + 1; omega)) ⟨⟨i, by omega⟩, ?_⟩⟩
        have : u = ⟨2 * i, by omega⟩ := Fin.ext hi
        have h3 : i < s := by omega
        simp only [g, h3, dite_true, this]
      · refine ⟨⟨2 * i, by omega⟩, key _ _ (Fin.ne_of_val_ne (by change u.1 ≠ 2 * i; omega)) ⟨⟨i, by omega⟩, ?_⟩⟩
        have : u = ⟨2 * i + 1, by omega⟩ := Fin.ext hi
        have h3 : i < s := by omega
        simp only [g, h3, dite_true, this]
        exact Sym2.eq_swap
  · have h1 : #(univ.image g) ≤ s + 1 := by
      simpa using Finset.card_image_le (s := univ) (f := g)
    refine le_trans (Finset.card_le_card ?_) h1
    intro e he
    simp only [SimpleGraph.mem_edgeFinset, compl_compl, H,
      SimpleGraph.edgeSet_fromEdgeSet] at he
    simpa using he.1

lemma degree_le_of_no_universal {n : ℕ} (G : SimpleGraph (Fin n))
    (h : ∀ u, ∃ v, u ≠ v ∧ ¬ G.Adj u v) (u : Fin n) : G.degree u + 2 ≤ n := by
  obtain ⟨v, hv, hv'⟩ := h u
  have hsub : G.neighborFinset u ⊆ (univ.erase u).erase v := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨?_, hw.ne'⟩
    rintro rfl; exact hv' hw
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (by simp [hv.symm]), Finset.card_erase_of_mem (by simp)] at h1
  have : 2 ≤ n := by
    have := u.2; have := v.2
    have : u.1 ≠ v.1 := fun h => hv (Fin.ext h)
    omega
  simp at h1
  omega

lemma edges_le_of_no_universal {s : ℕ} (hs : 1 ≤ s) (G : SimpleGraph (Fin (2 * s + 1)))
    (h : ∀ u, ∃ v, u ≠ v ∧ ¬ G.Adj u v) : #G.edgeFinset + 1 ≤ 2 * s ^ 2 := by
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 : ∑ v, G.degree v ≤ ∑ _v : Fin (2 * s + 1), (2 * s - 1) :=
    Finset.sum_le_sum fun v _ => by have := degree_le_of_no_universal G h v; omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  rw [h1] at h2
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have h3 : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
  rw [h3] at h2
  nlinarith

lemma choose_eq (s : ℕ) : (2 * s + 1).choose 2 = 2 * s ^ 2 + s := by
  rw [Nat.choose_two_right]
  have : (2 * s + 1) * (2 * s + 1 - 1) = 2 * (2 * s ^ 2 + s) := by
    simp; ring
  rw [this]; simp

lemma edges_le_of_free {s : ℕ} (hs : 3 ≤ s) (G : SimpleGraph (Fin (2 * s + 1)))
    (hG : (friendship s).Free G) : #G.edgeFinset + 1 ≤ 2 * s ^ 2 := by
  by_cases h : ∀ u, ∃ v, u ≠ v ∧ ¬ G.Adj u v
  · exact edges_le_of_no_universal (by omega) G h
  · push Not at h
    obtain ⟨u, hu⟩ := h
    have h1 := universal_bound (by omega) G hG u hu
    have h2 := card_add_compl G
    rw [choose_eq] at h2
    omega

/-- `ex(2s+1, F) = 2 s^2 - 1` for the friendship graph `F` with `s` triangles, `s ≥ 3`. -/
lemma ex_friendship {s : ℕ} (hs : 3 ≤ s) :
    extremalNumber (2 * s + 1) (friendship s) + 1 = 2 * s ^ 2 := by
  apply le_antisymm
  · have : extremalNumber (Fintype.card (Fin (2 * s + 1))) (friendship s) ≤ 2 * s ^ 2 - 1 := by
      rw [extremalNumber_le_iff]
      intro G _ hG
      convert Nat.le_sub_of_add_le (edges_le_of_free hs G hG)
    rw [Fintype.card_fin] at this
    have : 0 < 2 * s ^ 2 := by positivity
    omega
  · obtain ⟨G, hG, hc⟩ := exists_dense s (by omega)
    have h1 := card_edgeFinset_le_extremalNumber (free_of_no_universal G hG)
    rw [Fintype.card_fin] at h1
    have h2 := card_add_compl G
    rw [choose_eq] at h2
    have : 0 < 2 * s ^ 2 := by positivity
    omega

/-- Edge-extremal graphs have no universal vertex. -/
lemma no_universal_of_inEX {s : ℕ} (hs : 3 ≤ s) (G : SimpleGraph (Fin (2 * s + 1)))
    (hG : InEX (friendship s) G) : ∀ u, ∃ v, u ≠ v ∧ ¬ G.Adj u v := by
  by_contra h
  push Not at h
  obtain ⟨u, hu⟩ := h
  have h1 := universal_bound (by omega) G hG.1 u hu
  have h2 := card_add_compl G
  have h3 := ex_friendship hs
  have h4 := hG.2
  rw [choose_eq] at h2
  omega

/-! ### Spectral radii -/

lemma specRad_le {n d : ℕ} (G : SimpleGraph (Fin n)) (h : ∀ u, G.degree u ≤ d) :
    specRad G ≤ d := by
  unfold specRad
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun μ hμ => ?_
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hμ
  have h1 : ∑ j ∈ univ.erase k, ‖G.adjMatrix ℂ k j‖ ≤ d := by
    calc ∑ j ∈ univ.erase k, ‖G.adjMatrix ℂ k j‖ ≤ ∑ j, ‖G.adjMatrix ℂ k j‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => norm_nonneg _)
      _ = G.degree k := by
          simp only [SimpleGraph.adjMatrix_apply, apply_ite norm, norm_one, norm_zero]
          rw [Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree]
          congr 2
          ext; simp
      _ ≤ d := by exact_mod_cast h k
  have h2 : ‖μ‖ ≤ d := by
    simp only [Metric.mem_closedBall, SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, ite_false,
      dist_zero_right] at hk
    exact hk.trans (by simpa only [SimpleGraph.adjMatrix_apply] using h1)
  have h3 : ‖μ‖₊ ≤ (d : NNReal) := by exact_mod_cast h2
  exact_mod_cast h3

/-- The complete graph on the vertices `1, …, m+1` together with the pendant edge `01`. -/
def pendant (m : ℕ) : SimpleGraph (Fin (m + 2)) where
  Adj i j := i ≠ j ∧ ((i ≠ 0 ∧ j ≠ 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))
  symm := by constructor; intro i j h; tauto
  loopless := by constructor; intro i h; exact h.1 rfl

lemma exists_root (m : ℕ) (hm : 1 ≤ m) :
    ∃ μ : ℝ, m < μ ∧ μ ^ 2 * (μ - m + 1) - (μ - m + 1) - m * μ = 0 := by
  let f : ℝ → ℝ := fun μ => μ ^ 2 * (μ - m + 1) - (μ - m + 1) - m * μ
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hf : ContinuousOn f (Set.Icc (m : ℝ) (m + 1)) := by
    apply Continuous.continuousOn; fun_prop
  have h := intermediate_value_Ioo (by linarith : (m : ℝ) ≤ m + 1) hf
  have h0 : (0 : ℝ) ∈ Set.Ioo (f m) (f (m + 1)) := by
    constructor <;> simp only [f] <;> nlinarith
  obtain ⟨μ, hμ, hμ0⟩ := h h0
  exact ⟨μ, hμ.1, hμ0⟩

lemma lt_specRad_pendant (m : ℕ) (hm : 1 ≤ m) : (m : ℝ≥0∞) < specRad (pendant m) := by
  obtain ⟨μ, hμ, hroot⟩ := exists_root m hm
  have hμ0 : 0 < μ := lt_of_le_of_lt (by positivity) hμ
  have hμc : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ0.ne'
  have hrootc : (μ : ℂ) ^ 2 * (μ - m + 1) - (μ - m + 1) - m * μ = 0 := by exact_mod_cast hroot
  let v : Fin (m + 2) → ℂ :=
    Fin.cons ((μ - m + 1) / μ) (Fin.cons (μ - m + 1 : ℂ) (fun _ => 1))
  have hsum : ∀ g : Fin (m + 2) → ℂ,
      ∑ j, g j = g 0 + (g 1 + ∑ j : Fin m, g j.succ.succ) := by
    intro g
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    rfl
  have hv0 : v 0 = (μ - m + 1) / μ := rfl
  have hv1 : v 1 = μ - m + 1 := rfl
  have hv2 : ∀ j : Fin m, v j.succ.succ = 1 := fun j => rfl
  have h10 : (1 : Fin (m + 2)) ≠ 0 := by simp
  have hs0 : ∀ j : Fin m, j.succ.succ ≠ (0 : Fin (m + 2)) := fun j => Fin.succ_ne_zero _
  have hs1 : ∀ j : Fin m, j.succ.succ ≠ (1 : Fin (m + 2)) := by
    intro j; simp [Fin.ext_iff]
  have hA : ((pendant m).adjMatrix ℂ).mulVec v = (μ : ℂ) • v := by
    funext i
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum]
    simp only [hv0, hv1, hv2]
    induction i using Fin.cases with
    | zero =>
      simp only [pendant, hv0, hs0, hs1]
      simp [h10.symm]
      field_simp
    | succ i =>
      induction i using Fin.cases with
      | zero =>
        have e1 : Fin.succ (0 : Fin (m + 1)) = (1 : Fin (m + 2)) := rfl
        rw [e1]
        simp only [pendant, hv1, hs0]
        simp [h10, (hs1 _).symm]
        field_simp
        linear_combination -hrootc
      | succ i =>
        have h : ∑ j : Fin m, (if (pendant m).Adj i.succ.succ j.succ.succ then (1 : ℂ) else 0) * 1
            = m - 1 := by
          have : ∀ j : Fin m, (if (pendant m).Adj i.succ.succ j.succ.succ then (1 : ℂ) else 0) * 1
              = 1 - if i = j then 1 else 0 := by
            intro j
            by_cases hij : i = j
            · simp [hij]
            · simp [pendant, hij, hs0]
          rw [Finset.sum_congr rfl fun j _ => this j]
          simp
        rw [h, hv2]
        simp only [pendant, hs0, hs1]
        simp [h10, hs1, hs0]
  have hvne : v ≠ 0 := by
    intro h
    have := congrFun h (Fin.succ (Fin.succ ⟨0, by omega⟩))
    rw [hv2] at this
    simp at this
  have hspec : (μ : ℂ) ∈ spectrum ℂ ((pendant m).adjMatrix ℂ) := by
    rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    exact ⟨by rw [Matrix.toLin'_apply]; exact hA, hvne⟩
  have h1 : (‖(μ : ℂ)‖₊ : ℝ≥0∞) ≤ specRad (pendant m) := by
    unfold specRad
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ ((pendant m).adjMatrix ℂ)) => (‖k‖₊ : ℝ≥0∞))
      (μ : ℂ) hspec
  refine lt_of_lt_of_le ?_ h1
  have h2 : ((m : NNReal)) < ‖(μ : ℂ)‖₊ := by
    rw [← NNReal.coe_lt_coe]
    simp [abs_of_pos hμ0, hμ]
  exact_mod_cast h2

/-- The clique with a pendant edge has a vertex of degree one, so it has no spanning friendship
graph. -/
lemma pendant_free {s m : ℕ} (h : m + 2 = 2 * s + 1) : (friendship s).Free (pendant m) := by
  rintro ⟨φ⟩
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨φ.injective, by simp; omega⟩
  obtain ⟨w, hw⟩ := hbij.2 0
  have key : ∀ x, (friendship s).Adj w x → φ x = 1 := by
    intro x hx
    have h1 : (pendant m).Adj (φ w) (φ x) := φ.toHom.map_rel hx
    rw [hw] at h1
    rcases h1 with ⟨_, h | h | h⟩
    · exact absurd rfl h.1
    · exact h.2
    · exact absurd h.1.symm (by simp)
  have two : ∃ x y, x ≠ y ∧ (friendship s).Adj w x ∧ (friendship s).Adj w y := by
    have hs : 0 < s := by omega
    rcases w with _ | ⟨i, b⟩
    · exact ⟨some (⟨0, hs⟩, false), some (⟨0, hs⟩, true), by simp, trivial, trivial⟩
    · exact ⟨none, some (i, !b), by simp, trivial, rfl, by simp⟩
  obtain ⟨x, y, hxy, hx, hy⟩ := two
  exact hxy (φ.injective ((key x hx).trans (key y hy).symm))

/-- For `n = 2 s + 1 ≥ 7` and the spanning friendship graph, the families `SPEX(n, F)` and
`EX(n, F)` are disjoint. -/
theorem disjoint_EX_SPEX {s : ℕ} (hs : 3 ≤ s) (G : SimpleGraph (Fin (2 * s + 1)))
    (h1 : InEX (friendship s) G) (h2 : InSPEX (friendship s) G) : False := by
  have hd := degree_le_of_no_universal G (no_universal_of_inEX hs G h1)
  obtain ⟨m, hm⟩ : ∃ m, m + 2 = 2 * s + 1 := ⟨2 * s - 1, by omega⟩
  have h3 := pendant_free hm
  have h4 := lt_specRad_pendant m (by omega)
  generalize 2 * s + 1 = n at *
  subst hm
  have h5 := specRad_le (d := m) G (fun u => by have := hd u; omega)
  exact absurd (h2.2 _ h3) (not_le.2 (h5.trans_lt h4))

lemma exists_inSPEX {n : ℕ} {W : Type} (F : SimpleGraph W) (G₀ : SimpleGraph (Fin n))
    (h : F.Free G₀) : ∃ G : SimpleGraph (Fin n), InSPEX F G := by
  obtain ⟨G, hG, hmax⟩ := Finset.exists_max_image
    ({G : SimpleGraph (Fin n) | F.Free G} : Finset (SimpleGraph (Fin n))) specRad
    ⟨G₀, by simpa using h⟩
  exact ⟨G, by simpa using hG, fun G' hG' => hmax G' (by simpa using hG')⟩

/-- The conjecture is false, already for `k = 1`: take `n = 2 s + 1` and let `F` be the friendship
graph on `n` vertices. -/
theorem solution : ¬ Statement := by
  intro h
  obtain ⟨N, hN⟩ := h 1 one_pos 1
  obtain ⟨s, hs, hsN⟩ : ∃ s, 3 ≤ s ∧ N ≤ 2 * s + 1 := ⟨N + 3, by omega, by omega⟩
  obtain ⟨G₀, hG₀, _⟩ := exists_dense s (by omega)
  obtain ⟨G, hG⟩ := exists_inSPEX (friendship s) G₀ (free_of_no_universal G₀ hG₀)
  refine disjoint_EX_SPEX hs G (hN _ hsN _ (friendship s) ?_ G hG) hG
  have h1 : (extremalNumber (2 * s + 1) (friendship s) : ℝ) + 1 = 2 * (s : ℝ) ^ 2 := by
    exact_mod_cast ex_friendship hs
  have h2 : (extremalNumber (2 * s + 1) (friendship s) : ℝ)
      - (((2 * s + 1 : ℕ) : ℝ) ^ 2 / 2 - (1 : ℕ) * ((2 * s + 1 : ℕ) : ℝ)) = -1 / 2 := by
    push_cast
    linear_combination h1
  rw [h2]
  norm_num [abs_le]

end Swarm
