import Mathlib

namespace Swarm

open Filter Topology Asymptotics

/-- `c(G, P_k)`: the number of induced copies of the path `P_k` on `k` vertices in `G`, that is,
the number of vertex sets `S` such that the subgraph of `G` induced on `S` is isomorphic to the
path graph on `k` vertices. -/
noncomputable def inducedPaths {V : Type} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  Set.ncard {S : Set V | Nonempty (G.induce S ≃g SimpleGraph.pathGraph k)}

/-- `ρ(P_k, m)`: the maximum number of induced copies of `P_k` in a finite graph with exactly `m`
edges. (Every finite graph is isomorphic to one on some `Fin n`; for `k ≥ 2` the set below is
bounded, see `bddAbove_counts`, so that the supremum is a maximum.) -/
noncomputable def rho (k m : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.edgeSet.ncard = m ∧ c = inducedPaths G k}

/-- Conjecture 1.10 of Y. Wang, X. Zhao and M. Lu, "Edge version of the inducibility via the
entropy method" (arXiv:2509.17502): for every odd integer `k ≥ 5`,
`ρ(P_k, m) = (1 + o(1)) * 4 * (m / (k + 1)) ^ ((k + 1) / 2)` as `m → ∞`. -/
def Statement : Prop :=
  ∀ k : ℕ, 5 ≤ k → Odd k →
    (fun m : ℕ => (rho k m : ℝ)) ~[atTop]
      (fun m : ℕ => 4 * ((m : ℝ) / ((k : ℝ) + 1)) ^ ((k + 1) / 2))

/-- The number of induced paths on `k ≥ 2` vertices is at most `2 ^ (2 m)`, where `m` is the
number of edges. -/
lemma inducedPaths_le {n : ℕ} (G : SimpleGraph (Fin n)) {k : ℕ} (hk : 2 ≤ k) :
    inducedPaths G k ≤ 2 ^ (2 * G.edgeSet.ncard) := by
  classical
  have h1 : G.support.ncard ≤ 2 * G.edgeSet.ncard := by
    have hs : G.support ⊆ Set.range (fun d : G.Dart => d.fst) := by
      rintro v ⟨w, hw⟩
      exact ⟨⟨(v, w), hw⟩, rfl⟩
    calc G.support.ncard ≤ (Set.range (fun d : G.Dart => d.fst)).ncard :=
          Set.ncard_le_ncard hs (Set.toFinite _)
      _ ≤ Nat.card G.Dart := by
          rw [← Set.image_univ, ← Set.ncard_univ]
          exact Set.ncard_image_le (Set.toFinite _)
      _ = 2 * G.edgeSet.ncard := by
          rw [Nat.card_eq_fintype_card, G.dart_card_eq_twice_card_edges,
            ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have h2 : {S : Set (Fin n) | Nonempty (G.induce S ≃g SimpleGraph.pathGraph k)}
      ⊆ 𝒫 G.support := by
    rintro S ⟨e⟩ v hv
    obtain ⟨y, hy⟩ : ∃ y, (SimpleGraph.pathGraph k).Adj (e ⟨v, hv⟩) y := by
      set x := e ⟨v, hv⟩
      by_cases hx : x.val + 1 < k
      · exact ⟨⟨x.val + 1, hx⟩, by rw [SimpleGraph.pathGraph_adj]; left; rfl⟩
      · refine ⟨⟨x.val - 1, by omega⟩, ?_⟩
        rw [SimpleGraph.pathGraph_adj]
        right
        have := x.isLt
        show x.val - 1 + 1 = x.val
        omega
    have h3 : (G.induce S).Adj ⟨v, hv⟩ (e.symm y) := by
      rw [← e.map_adj_iff]; simpa using hy
    exact ⟨_, h3⟩
  calc inducedPaths G k ≤ (𝒫 G.support).ncard := Set.ncard_le_ncard h2 (Set.toFinite _)
    _ = 2 ^ G.support.ncard := Set.ncard_powerset _ (Set.toFinite _)
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h1

lemma bddAbove_counts {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    BddAbove {c : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.edgeSet.ncard = m ∧ c = inducedPaths G k} := by
  refine ⟨2 ^ (2 * m), ?_⟩
  rintro c ⟨n, G, rfl, rfl⟩
  exact inducedPaths_le G hk

/-- Any finite graph with `m` edges gives a lower bound for `ρ(P_k, m)`. -/
lemma le_rho {V : Type} [Fintype V] (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) :
    inducedPaths G k ≤ rho k G.edgeSet.ncard := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  let φ : G ≃g G' := SimpleGraph.Iso.map e G
  have hedge : G'.edgeSet.ncard = G.edgeSet.ncard := (Nat.card_congr φ.mapEdgeSet).symm
  have hle : inducedPaths G k ≤ inducedPaths G' k := by
    refine Set.ncard_le_ncard_of_injOn (fun S => φ '' S) ?_ ?_ (Set.toFinite _)
    · rintro S ⟨f⟩
      let ψ : G.induce S ≃g G'.induce (φ '' S) := ⟨φ.toEquiv.image S, by
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        exact φ.map_adj_iff⟩
      exact ⟨f.comp ψ.symm⟩
    · intro S _ T _ h
      exact φ.injective.image_injective h
  exact hle.trans (le_csSup (bddAbove_counts hk _) ⟨_, G', hedge, rfl⟩)

/-- The cycle on ten vertices, written with five "single" vertices `inl i` and five vertices
`inr j`; the vertex `inl i` is adjacent to `inr i` and `inr (i + 1)`. -/
def C10 : SimpleGraph (Fin 5 ⊕ Fin 5) where
  Adj x y := match x, y with
    | .inl i, .inr j => j = i ∨ j = i + 1
    | .inr j, .inl i => j = i ∨ j = i + 1
    | _, _ => False
  symm := ⟨by rintro (i | i) (j | j) h <;> exact h⟩
  loopless := ⟨by rintro (i | i) h <;> exact h⟩

instance : DecidableRel C10.Adj := fun x y => by
  rcases x with i | i <;> rcases y with j | j <;> simp only [C10] <;> infer_instance

/-- The projection of the blow-up to the cycle. -/
def proj (t : ℕ) : Fin 5 ⊕ (Fin 5 × Fin t) → Fin 5 ⊕ Fin 5 := Sum.map id Prod.fst

/-- The counterexample: `C10` with each vertex `inr j` replaced by an independent set of
size `t`. -/
def H (t : ℕ) : SimpleGraph (Fin 5 ⊕ (Fin 5 × Fin t)) := C10.comap (proj t)

lemma add_ite_injective : ∀ (i : Fin 5) (b c : Bool),
    i + (if b then 1 else 0) = i + (if c then 1 else 0) → b = c := by decide

lemma H_edges (t : ℕ) : (H t).edgeSet.ncard = 10 * t := by
  let g : (Fin 5 × Bool) × Fin t → Sym2 (Fin 5 ⊕ (Fin 5 × Fin t)) :=
    fun x => s(.inl x.1.1, .inr (x.1.1 + (if x.1.2 then 1 else 0), x.2))
  have hg : Function.Injective g := by
    rintro ⟨⟨i, b⟩, a⟩ ⟨⟨j, c⟩, d⟩ h
    simp only [g, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq,
      false_and, or_false] at h
    obtain ⟨rfl, h, rfl⟩ := h
    have : b = c := add_ite_injective i b c h
    subst this; rfl
  have hr : (H t).edgeSet = Set.range g := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet]
      constructor
      · intro h
        rcases x with i | ⟨i, a⟩ <;> rcases y with j | ⟨j, b⟩
        · exact h.elim
        · rcases (h : j = i ∨ j = i + 1) with rfl | rfl
          · exact ⟨((j, false), b), by simp [g]⟩
          · exact ⟨((i, true), b), by simp [g]⟩
        · rcases (h : i = j ∨ i = j + 1) with rfl | rfl
          · exact ⟨((i, false), a), by simp [g, Sym2.eq_swap]⟩
          · exact ⟨((j, true), a), by simp [g, Sym2.eq_swap]⟩
        · exact h.elim
      · rintro ⟨⟨⟨i, b⟩, a⟩, h⟩
        rw [← SimpleGraph.mem_edgeSet, ← h]
        show (_ : Fin 5) = i ∨ _ = i + 1
        cases b <;> simp
  rw [hr, ← Set.image_univ, Set.ncard_image_of_injective _ hg, Set.ncard_univ,
    Nat.card_eq_fintype_card]
  simp [Fintype.card_prod]

/-- The path on nine vertices that remains in `C10` when the vertex `inl r` is deleted. -/
def walk (r : Fin 5) (q : Fin 9) : Fin 5 ⊕ Fin 5 :=
  if q.val % 2 = 0 then .inr (r + 1 + Fin.ofNat 5 (q.val / 2))
  else .inl (r + 1 + Fin.ofNat 5 (q.val / 2))

lemma walk_injective : ∀ r x y, walk r x = walk r y → x = y := by decide

lemma walk_adj : ∀ r x y, C10.Adj (walk r x) (walk r y) ↔ (x.val + 1 = y.val ∨ y.val + 1 = x.val) := by
  decide

lemma walk_range : ∀ r z, (∃ q, walk r q = z) ↔ z ≠ .inl r := by decide

/-- A choice of one vertex in each class gives a section of the projection. -/
def lift {t : ℕ} (f : Fin 5 → Fin t) : Fin 5 ⊕ Fin 5 → Fin 5 ⊕ (Fin 5 × Fin t) :=
  Sum.map id (fun j => (j, f j))

lemma proj_lift {t : ℕ} (f : Fin 5 → Fin t) (z) : proj t (lift f z) = z := by
  rcases z with i | i <;> rfl

/-- The vertex set of the induced path given by the deleted single vertex and the choices. -/
def pathSet {t : ℕ} (x : Fin 5 × (Fin 5 → Fin t)) : Set (Fin 5 ⊕ (Fin 5 × Fin t)) :=
  Set.range (fun q => lift x.2 (walk x.1 q))

lemma pathSet_iso {t : ℕ} (x : Fin 5 × (Fin 5 → Fin t)) :
    Nonempty ((H t).induce (pathSet x) ≃g SimpleGraph.pathGraph 9) := by
  have hinj : Function.Injective (fun q => lift x.2 (walk x.1 q)) := by
    intro a b h
    have := congrArg (proj t) h
    simp only [proj_lift] at this
    exact walk_injective _ _ _ this
  refine ⟨SimpleGraph.Iso.symm ⟨Equiv.ofInjective _ hinj, ?_⟩⟩
  intro a b
  show C10.Adj (proj t (lift x.2 (walk x.1 a))) (proj t (lift x.2 (walk x.1 b))) ↔ _
  rw [proj_lift, proj_lift, walk_adj, SimpleGraph.pathGraph_adj]

lemma pathSet_injective {t : ℕ} : Function.Injective (pathSet (t := t)) := by
  have hl : ∀ (x : Fin 5 × (Fin 5 → Fin t)) i, Sum.inl i ∈ pathSet x ↔ i ≠ x.1 := by
    intro x i
    have := walk_range x.1 (.inl i)
    rw [ne_eq, Sum.inl.injEq] at this
    rw [ne_eq, ← this]
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨q, by have := congrArg (proj t) hq; simp only [proj_lift] at this; exact this⟩
    · rintro ⟨q, hq⟩
      exact ⟨q, by simp only [hq]; rfl⟩
  have hr : ∀ (x : Fin 5 × (Fin 5 → Fin t)) j, Sum.inr (j, x.2 j) ∈ pathSet x := by
    intro x j
    obtain ⟨q, hq⟩ := (walk_range x.1 (.inr j)).2 (by simp)
    exact ⟨q, by simp only [hq]; rfl⟩
  have hr' : ∀ (x : Fin 5 × (Fin 5 → Fin t)) j a, Sum.inr (j, a) ∈ pathSet x → a = x.2 j := by
    rintro x j a ⟨q, hq⟩
    have h1 : walk x.1 q = .inr j := by
      have := congrArg (proj t) hq
      simp only [proj_lift] at this
      exact this
    simp only [h1, lift, Sum.map_inr, Sum.inr.injEq, Prod.mk.injEq, true_and] at hq
    exact hq.symm
  rintro ⟨r, f⟩ ⟨s, g⟩ h
  have h1 : r = s := by
    by_contra hne
    exact (hl (r, f) r).1 (h ▸ (hl (s, g) r).2 hne) rfl
  have h2 : f = g := by
    funext j
    exact hr' (s, g) j (f j) (h ▸ hr (r, f) j)
  rw [h1, h2]

lemma H_paths (t : ℕ) : 5 * t ^ 5 ≤ inducedPaths (H t) 9 := by
  calc 5 * t ^ 5 = (Set.range (pathSet (t := t))).ncard := by
        rw [← Set.image_univ, Set.ncard_image_of_injective _ pathSet_injective, Set.ncard_univ,
          Nat.card_eq_fintype_card]
        simp [Fintype.card_prod]
    _ ≤ _ := by
        refine Set.ncard_le_ncard ?_ (Set.toFinite _)
        rintro _ ⟨x, rfl⟩
        exact pathSet_iso x

lemma rho_nine (t : ℕ) : 5 * t ^ 5 ≤ rho 9 (10 * t) := by
  have := le_rho (H t) (k := 9) (by norm_num)
  rw [H_edges] at this
  exact (H_paths t).trans this

/-- Conjecture 1.10 is false: it fails for `k = 9`. -/
theorem solution : ¬ Statement := by
  intro h
  have h9 := h 9 (by norm_num) (by decide)
  have hne : ∀ᶠ m : ℕ in atTop, 4 * ((m : ℝ) / (((9 : ℕ) : ℝ) + 1)) ^ ((9 + 1) / 2) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with m hm
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have h1 := (isEquivalent_iff_tendsto_one hne).1 h9
  have h2 : Tendsto (fun t : ℕ => 10 * t) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num)
  have h3 := h1.comp h2
  have h4 : (5 / 4 : ℝ) ≤ 1 := by
    refine ge_of_tendsto h3 ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht' : (0 : ℝ) < t := by exact_mod_cast ht
    have h5 : (5 : ℝ) * (t : ℝ) ^ 5 ≤ (rho 9 (10 * t) : ℝ) := by exact_mod_cast rho_nine t
    simp only [Function.comp, Pi.div_apply]
    have e : 4 * (((10 * t : ℕ) : ℝ) / (((9 : ℕ) : ℝ) + 1)) ^ ((9 + 1) / 2) = 4 * (t : ℝ) ^ 5 := by
      push_cast
      norm_num
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  norm_num at h4

end Swarm
