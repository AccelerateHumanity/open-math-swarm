import Mathlib

open Filter Topology

namespace Swarm

/-- A rooted labeled forest on the label set `Fin n` (that is, `[n]` shifted by one): an acyclic
simple graph on the labels together with a set of roots which contains exactly one vertex of every
connected component. Children are unordered. -/
structure RootedForest (n : ℕ) where
  /-- the underlying graph -/
  graph : SimpleGraph (Fin n)
  /-- the graph is a forest -/
  acyclic : graph.IsAcyclic
  /-- the set of distinguished vertices -/
  roots : Set (Fin n)
  /-- every connected component has exactly one distinguished vertex, its root -/
  existsUnique_root : ∀ c : graph.ConnectedComponent,
    ∃! r, r ∈ roots ∧ graph.connectedComponentMk r = c

/-- `v` is a (proper) ancestor of `w`: `v ≠ w` and `v` lies on the path from the root of the
component of `w` to `w`. -/
def RootedForest.IsAncestor {n : ℕ} (F : RootedForest n) (v w : Fin n) : Prop :=
  v ≠ w ∧ ∃ r ∈ F.roots, ∃ q : F.graph.Walk r w, q.IsPath ∧ v ∈ q.support

/-- A pattern: a permutation of `[k]` for some `k`. -/
abbrev Pattern : Type := Σ k : ℕ, Equiv.Perm (Fin k)

/-- `F` contains the pattern `π` of length `k`: there are vertices `v₁, …, v_k`, each `v_i` a proper
ancestor of `v_{i+1}`, whose labels are in the same relative order as `π(1), …, π(k)`. -/
def RootedForest.Contains {n : ℕ} (F : RootedForest n) (π : Pattern) : Prop :=
  ∃ v : Fin π.1 → Fin n,
    (∀ i j : Fin π.1, (i : ℕ) + 1 = j → F.IsAncestor (v i) (v j)) ∧
    (∀ i j : Fin π.1, v i < v j ↔ π.2 i < π.2 j)

/-- `F` avoids the set `S` of patterns if it contains no pattern of `S`. -/
def RootedForest.Avoids {n : ℕ} (F : RootedForest n) (S : Set Pattern) : Prop :=
  ∀ π ∈ S, ¬ F.Contains π

/-- `f_n(S)`, the number of rooted labeled forests on `[n]` avoiding `S`. -/
noncomputable def forestCount (n : ℕ) (S : Set Pattern) : ℕ :=
  Nat.card {F : RootedForest n // F.Avoids S}

/-- `L_S = L`: the forest Stanley-Wilf limit `lim f_n(S)^(1/n) / n` exists and equals `L`. -/
def HasForestStanleyWilfLimit (S : Set Pattern) (L : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (forestCount n S : ℝ) ^ (1 / (n : ℝ)) / n) atTop (𝓝 L)

/-- M. Ren, "Stanley-Wilf Limits for Patterns in Rooted Labeled Forests", arXiv:2310.02499,
Conjecture 4.2: if `L_S = 1`, then `S = ∅`. Here `S` is an arbitrary set of patterns. (The paper
ignores the pattern `1`, which only the empty forest avoids; no such restriction is needed, so none
is imposed.) -/
def Statement : Prop :=
  ∀ S : Set Pattern, HasForestStanleyWilfLimit S 1 → S = ∅

/-! ### Forests as parent functions -/

section Parent

variable {n : ℕ} (F : RootedForest n)

/-- `v` is the parent of `w`. -/
def RootedForest.IsParent (v w : Fin n) : Prop :=
  F.graph.Adj v w ∧ ∃ r ∈ F.roots, ∃ q : F.graph.Walk r v, q.IsPath ∧ w ∉ q.support

lemma exists_root_path (w : Fin n) :
    ∃ r ∈ F.roots, ∃ q : F.graph.Walk r w, q.IsPath := by
  classical
  obtain ⟨r, ⟨hr, hc⟩, -⟩ := F.existsUnique_root (F.graph.connectedComponentMk w)
  obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.exact hc
  exact ⟨r, hr, q.toPath.1, q.toPath.2⟩

lemma root_unique {r s : Fin n} (hr : r ∈ F.roots) (hs : s ∈ F.roots)
    (h : F.graph.Reachable r s) : r = s :=
  (F.existsUnique_root (F.graph.connectedComponentMk s)).unique
    ⟨hr, SimpleGraph.ConnectedComponent.sound h⟩ ⟨hs, rfl⟩

lemma isParent_unique {v v' w : Fin n} (h : F.IsParent v w) (h' : F.IsParent v' w) : v = v' := by
  obtain ⟨ha, r, hr, q, hq, hw⟩ := h
  obtain ⟨ha', r', hr', q', hq', hw'⟩ := h'
  have hrr : r = r' := root_unique F hr hr' ⟨(q.concat ha).append (q'.concat ha').reverse⟩
  subst hrr
  have h1 : (q.concat ha).IsPath := hq.concat hw ha
  have h2 : (q'.concat ha').IsPath := hq'.concat hw' ha'
  have h3 : q.concat ha = q'.concat ha' :=
    congrArg Subtype.val ((F.acyclic.subsingleton_path _ _).elim ⟨_, h1⟩ ⟨_, h2⟩)
  have h4 := congrArg SimpleGraph.Walk.penultimate h3
  simpa using h4

lemma isParent_ancestor {v w : Fin n} (h : F.IsParent v w) : F.IsAncestor v w := by
  obtain ⟨ha, r, hr, q, hq, hw⟩ := h
  exact ⟨ha.ne, r, hr, q.concat ha, hq.concat hw ha, by simp [SimpleGraph.Walk.support_concat]⟩

lemma adj_iff_isParent (v w : Fin n) :
    F.graph.Adj v w ↔ F.IsParent v w ∨ F.IsParent w v := by
  classical
  constructor
  · intro h
    obtain ⟨r, hr, q, hq⟩ := exists_root_path F v
    by_cases hw : w ∈ q.support
    · exact Or.inr ⟨h.symm, r, hr, q.takeUntil w hw, hq.takeUntil hw,
        SimpleGraph.Walk.endpoint_notMem_support_takeUntil hq hw h.ne⟩
    · exact Or.inl ⟨h, r, hr, q, hq, hw⟩
  · rintro (h | h)
    · exact h.1
    · exact h.1.symm

lemma mem_roots_iff (w : Fin n) : w ∈ F.roots ↔ ∀ v, ¬ F.IsParent v w := by
  constructor
  · rintro hw v ⟨ha, r, hr, q, hq, hn⟩
    have : r = w := root_unique F hr hw ⟨q.concat ha⟩
    subst this
    exact hn q.start_mem_support
  · intro h
    obtain ⟨r, hr, q, hq⟩ := exists_root_path F w
    have key : ∀ q' : F.graph.Walk w r, q'.IsPath → w ∈ F.roots := by
      intro q' hq'
      cases q' with
      | nil => exact hr
      | cons ha t =>
        rw [SimpleGraph.Walk.cons_isPath_iff] at hq'
        exact absurd ⟨ha.symm, r, hr, t.reverse, hq'.1.reverse, by simpa using hq'.2⟩ (h _)
    exact key q.reverse hq.reverse

open Classical in
/-- The parent function of a forest; roots are sent to `none`. -/
noncomputable def RootedForest.parent (w : Fin n) : Option (Fin n) :=
  if h : ∃ v, F.IsParent v w then some h.choose else none

lemma parent_eq_some_iff (v w : Fin n) : F.parent w = some v ↔ F.IsParent v w := by
  unfold RootedForest.parent
  constructor
  · intro h
    split_ifs at h with h1
    · have := h1.choose_spec
      rw [Option.some.injEq] at h
      rwa [h] at this
  · intro h
    have h1 : ∃ v, F.IsParent v w := ⟨v, h⟩
    rw [dite_eq_left h1, isParent_unique F h1.choose_spec h]

lemma parent_injective : Function.Injective (RootedForest.parent (n := n)) := by
  intro F G h
  have hp : ∀ v w, F.IsParent v w ↔ G.IsParent v w := by
    intro v w
    rw [← parent_eq_some_iff, ← parent_eq_some_iff, h]
  have hg : F.graph = G.graph := by
    ext v w
    rw [adj_iff_isParent, adj_iff_isParent, hp, hp]
  have hr : F.roots = G.roots := by
    ext w
    rw [mem_roots_iff, mem_roots_iff]
    simp only [hp]
  cases F; cases G
  simp only at hg hr
  subst hg; subst hr
  rfl

end Parent

/-! ### Random functions: the layered exposure argument -/

section Layers

variable {α : Type} [Fintype α] [DecidableEq α]

/-- `layer B p j` is the set of end points `u_j` of chains `u_0, …, u_j` with `u_i ∈ B i` and
`p (u_{i+1}) = u_i`. -/
def layer (B : ℕ → Finset α) (p : α → Option α) : ℕ → Finset α
  | 0 => B 0
  | j + 1 => (B (j + 1)).filter fun v => p v ∈ (layer B p j).image some

omit [Fintype α] in
lemma layer_congr (B : ℕ → Finset α) (p q : α → Option α) (j : ℕ)
    (h : ∀ i ≤ j, ∀ v ∈ B i, p v = q v) : layer B p j = layer B q j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [layer]
    rw [ih fun i hi => h i (by omega)]
    apply Finset.filter_congr
    intro v hv
    rw [h (j + 1) le_rfl v hv]

omit [Fintype α] in
lemma exists_chain (B : ℕ → Finset α) (p : α → Option α) (j : ℕ) :
    ∀ v ∈ layer B p j, ∃ u : ℕ → α, u j = v ∧ (∀ i ≤ j, u i ∈ B i) ∧
      ∀ i < j, p (u (i + 1)) = some (u i) := by
  induction j with
  | zero =>
    intro v hv
    refine ⟨fun _ => v, rfl, ?_, by simp⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    exact hv
  | succ j ih =>
    intro v hv
    simp only [layer, Finset.mem_filter, Finset.mem_image] at hv
    obtain ⟨hvB, w, hw, hpw⟩ := hv
    obtain ⟨u, hu, hB, hp⟩ := ih w hw
    refine ⟨fun i => if i ≤ j then u i else v, by simp, ?_, ?_⟩
    · intro i hi
      by_cases h : i ≤ j
      · simpa [h] using hB i h
      · obtain rfl : i = j + 1 := by omega
        simpa using hvB
    · intro i hi
      by_cases h : i + 1 ≤ j
      · have h' : i ≤ j := by omega
        simpa [h, h'] using hp i (by omega)
      · obtain rfl : i = j := by omega
        simp [← hpw, hu]

/-- weight `1/2` on `A`, weight `1` elsewhere -/
noncomputable def wt (A : Finset α) (x : Option α) : ℝ := if x ∈ A.image some then 1 / 2 else 1

lemma sum_wt (A : Finset α) :
    ∑ x : Option α, wt A x = (Fintype.card (Option α) : ℝ) - (A.card : ℝ) / 2 := by
  have h : ∀ x : Option α, wt A x = 1 - (if x ∈ A.image some then (1 / 2 : ℝ) else 0) := by
    intro x; unfold wt; split_ifs <;> norm_num
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    Finset.sum_const, Finset.card_image_of_injective _ (Option.some_injective α)]
  simp [Finset.card_univ]
  ring

/-- The one-block estimate. `Af p` depends only on the values of `p` outside `B`, and whenever `p`
is counted, `Af p` has at least the proportion `2(1-ρ)` of all values, while at most `h` elements
of `B` are mapped into it. -/
lemma block_count (B : Finset α) (Af : (α → Option α) → Finset α)
    (hAf : ∀ p q : α → Option α, (∀ v, v ∉ B → p v = q v) → Af p = Af q)
    (ρ : ℝ) (E : Finset (α → Option α)) (T : ℝ)
    (hE : ∀ p ∈ E, (Fintype.card (Option α) : ℝ) - ((Af p).card : ℝ) / 2
      ≤ ρ * Fintype.card (Option α))
    (hT : ∀ p ∈ E, 1 ≤ T * ∏ v ∈ B, wt (Af p) (p v)) (hT0 : 0 ≤ T) (hρ : 0 ≤ ρ) :
    (E.card : ℝ) ≤ T * (ρ ^ B.card * (Fintype.card (Option α) : ℝ) ^ Fintype.card α) := by
  classical
  set N : ℝ := (Fintype.card (Option α) : ℝ) with hN
  have hwt : ∀ (A : Finset α) x, 0 ≤ wt A x := by
    intro A x; unfold wt; split_ifs <;> norm_num
  let g : (α → Option α) → ℝ := fun p =>
    if N - ((Af p).card : ℝ) / 2 ≤ ρ * N then ∏ v ∈ B, wt (Af p) (p v) else 0
  have hg0 : ∀ p, 0 ≤ g p := by
    intro p
    simp only [g]
    split_ifs
    · exact Finset.prod_nonneg fun v _ => hwt _ _
    · exact le_rfl
  have h1 : (E.card : ℝ) ≤ T * ∑ p, g p := by
    calc (E.card : ℝ) = ∑ p ∈ E, (1 : ℝ) := by simp
      _ ≤ ∑ p ∈ E, T * g p := by
        apply Finset.sum_le_sum
        intro p hp
        simp only [g]
        rw [ite_eq_left (hE p hp)]
        exact hT p hp
      _ ≤ ∑ p, T * g p := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun p _ _ => mul_nonneg hT0 (hg0 p)
      _ = T * ∑ p, g p := by rw [Finset.mul_sum]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hT0)
  let e := Equiv.piEquivPiSubtypeProd (fun v => v ∈ B) (fun _ : α => Option α)
  have h2 : ∑ p, g p = ∑ r : ({v // v ∉ B} → Option α), ∑ q : ({v // v ∈ B} → Option α),
      g (e.symm (q, r)) := by
    rw [← Equiv.sum_comp e.symm g, Fintype.sum_prod_type_right]
  have h3 : ∀ r : ({v // v ∉ B} → Option α), ∑ q : ({v // v ∈ B} → Option α),
      g (e.symm (q, r)) ≤ (ρ * N) ^ B.card := by
    intro r
    let A := Af (e.symm (fun _ => none, r))
    have hA : ∀ q, Af (e.symm (q, r)) = A := by
      intro q
      apply hAf
      intro v hv
      simp [e, Equiv.piEquivPiSubtypeProd, hv]
    have hρN : 0 ≤ ρ * N := mul_nonneg hρ (by positivity)
    by_cases hc : N - (A.card : ℝ) / 2 ≤ ρ * N
    · have h4 : ∀ q, g (e.symm (q, r)) = ∏ v : {v // v ∈ B}, wt A (q v) := by
        intro q
        simp only [g, hA, ite_eq_left hc]
        rw [← Finset.prod_coe_sort]
        apply Finset.prod_congr rfl
        rintro ⟨v, hv⟩ -
        simp [e, Equiv.piEquivPiSubtypeProd, hv]
      simp_rw [h4]
      have h5 := Finset.prod_univ_sum (fun _ : {v // v ∈ B} => (Finset.univ : Finset (Option α)))
        (fun _ x => wt A x)
      rw [Fintype.piFinset_univ] at h5
      rw [← h5, sum_wt, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      apply pow_le_pow_left₀ _ hc
      rw [← sum_wt]
      exact Finset.sum_nonneg fun x _ => hwt _ _
    · have h4 : ∀ q, g (e.symm (q, r)) = 0 := by
        intro q
        simp only [g, hA, ite_eq_right hc]
      simp_rw [h4]
      simp only [Finset.sum_const_zero]
      positivity
  rw [h2]
  refine (Finset.sum_le_sum fun r _ => h3 r).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, mul_pow, Nat.cast_pow,
    ← hN]
  have hcard : Fintype.card {v // v ∉ B} + B.card = Fintype.card α := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have := Finset.card_le_univ B
    omega
  rw [← hcard, pow_add]
  ring

/-- Exponentially few functions have a small `j`-th layer. -/
lemma layer_count (K : ℕ) (hK : 1 ≤ K) (j : ℕ) :
    ∃ (L : ℕ) (C c : ℝ), 1 ≤ L ∧ 0 ≤ C ∧ 0 < c ∧ c < 1 ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (B : ℕ → Finset α) (m : ℕ), 1 ≤ m →
        Fintype.card (Option α) ≤ K * m → (∀ i ≤ j, (B i).card = m) →
        (∀ i ≤ j, ∀ i' ≤ j, i ≠ i' → Disjoint (B i) (B i')) →
        (((Finset.univ : Finset (α → Option α)).filter
          fun p => L * (layer B p j).card ≤ m).card : ℝ) ≤
          C * c ^ m * (Fintype.card (Option α) : ℝ) ^ Fintype.card α := by
  induction j with
  | zero =>
    refine ⟨2, 0, 1 / 2, by norm_num, le_rfl, by norm_num, by norm_num, ?_⟩
    intro α _ _ B m hm _ hB _
    have : ((Finset.univ : Finset (α → Option α)).filter
        fun p => 2 * (layer B p 0).card ≤ m) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro p _
      simp only [layer, hB 0 le_rfl]
      omega
    rw [this]; simp
  | succ j ih =>
    obtain ⟨L, C, c, hL, hC, hc0, hc1, H⟩ := ih
    have hLK : (1 : ℝ) ≤ (L : ℝ) * K := by exact_mod_cast Nat.mul_le_mul hL hK
    set ρ : ℝ := 1 - 1 / (2 * (L * K)) with hρ
    have hx0 : 0 < 1 / (2 * ((L : ℝ) * K)) := by positivity
    have hx1 : 1 / (2 * ((L : ℝ) * K)) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le <;> linarith
    have hρ0 : 0 < ρ := by linarith
    have hρ1 : ρ < 1 := by linarith
    set t : ℝ := (1 + 1 / ρ) / 2 with ht
    have hinv : 1 < 1 / ρ := by rw [lt_div_iff₀ hρ0]; linarith
    have ht1 : 1 < t := by linarith
    have htρ : t * ρ < 1 := by
      have : t * ρ = (ρ + 1) / 2 := by rw [ht]; field_simp
      linarith
    obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt 2 ht1
    refine ⟨M + 1, C + 1, max c (t * ρ), by omega, by linarith, lt_max_of_lt_left hc0,
      max_lt hc1 htρ, ?_⟩
    intro α _ _ B m hm hN hB hdisj
    set N : ℝ := (Fintype.card (Option α) : ℝ) with hNdef
    set P := N ^ Fintype.card α with hP
    have hP0 : 0 ≤ P := by positivity
    let E1 := (Finset.univ : Finset (α → Option α)).filter fun p => L * (layer B p j).card ≤ m
    let E2 := (Finset.univ : Finset (α → Option α)).filter fun p =>
      m < L * (layer B p j).card ∧ (M + 1) * (layer B p (j + 1)).card ≤ m
    have hsub : ((Finset.univ : Finset (α → Option α)).filter
        fun p => (M + 1) * (layer B p (j + 1)).card ≤ m) ⊆ E1 ∪ E2 := by
      intro p hp
      simp only [E1, E2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      by_cases h : L * (layer B p j).card ≤ m
      · exact Or.inl h
      · exact Or.inr ⟨by omega, hp⟩
    have hE1 : (E1.card : ℝ) ≤ C * c ^ m * P :=
      H α B m hm hN (fun i hi => hB i (by omega))
        fun i hi i' hi' => hdisj i (by omega) i' (by omega)
    have hE2 : (E2.card : ℝ) ≤ t ^ m * (ρ ^ (B (j + 1)).card * P) := by
      apply block_count (B (j + 1)) (fun p => layer B p j)
      · intro p q hpq
        apply layer_congr
        intro i hi v hv
        apply hpq
        exact Finset.disjoint_left.mp (hdisj i (by omega) (j + 1) le_rfl (by omega)) hv
      · intro p hp
        simp only [E2, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have h1 : (m : ℝ) ≤ L * (layer B p j).card := by exact_mod_cast hp.1.le
        have h2 : N ≤ K * m := by rw [hNdef]; exact_mod_cast hN
        have h3 : N ≤ (L * K) * (layer B p j).card := by
          calc N ≤ K * m := h2
            _ ≤ K * (L * (layer B p j).card) := by gcongr
            _ = _ := by ring
        have h4 : N * (1 / (2 * (L * K))) ≤ ((layer B p j).card : ℝ) / 2 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          linarith
        rw [hρ, ← hNdef]
        linarith
      · intro p hp
        simp only [E2, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have h1 : ∏ v ∈ B (j + 1), wt (layer B p j) (p v)
            = (1 / 2 : ℝ) ^ (layer B p (j + 1)).card := by
          simp only [wt, layer]
          rw [Finset.prod_ite]
          simp
        rw [h1]
        have h2 : (2 : ℝ) ^ (layer B p (j + 1)).card ≤ t ^ m := by
          calc (2 : ℝ) ^ (layer B p (j + 1)).card ≤ (t ^ M) ^ (layer B p (j + 1)).card := by
                gcongr
            _ = t ^ (M * (layer B p (j + 1)).card) := by rw [pow_mul]
            _ ≤ t ^ m := by
              apply pow_le_pow_right₀ ht1.le
              nlinarith [hp.2]
        rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        linarith
      · positivity
      · exact hρ0.le
    rw [hB (j + 1) le_rfl] at hE2
    have h5 : c ^ m ≤ (max c (t * ρ)) ^ m := pow_le_pow_left₀ hc0.le (le_max_left _ _) _
    have h6 : (t * ρ) ^ m ≤ (max c (t * ρ)) ^ m :=
      pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
    calc _ ≤ ((E1 ∪ E2).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ E1.card + E2.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ C * c ^ m * P + (t * ρ) ^ m * P := by
        rw [mul_pow]; linarith
      _ ≤ C * (max c (t * ρ)) ^ m * P + (max c (t * ρ)) ^ m * P := by gcongr
      _ = _ := by ring

end Layers

/-! ### The exponential bound -/

/-- the labels `v` with `⌊v/m⌋ = π(i)` -/
def patBlock {k : ℕ} (π : Equiv.Perm (Fin k)) (n m : ℕ) (i : ℕ) : Finset (Fin n) :=
  if h : i < k then Finset.univ.filter fun v : Fin n => (v : ℕ) / m = (π ⟨i, h⟩ : ℕ) else ∅

lemma card_patBlock {k : ℕ} (π : Equiv.Perm (Fin k)) (n m i : ℕ) (hm : 1 ≤ m) (hn : k * m ≤ n)
    (hi : i < k) : (patBlock π n m i).card = m := by
  unfold patBlock
  rw [dite_eq_left hi]
  set a : ℕ := (π ⟨i, hi⟩ : ℕ) with ha
  have hak : a < k := (π ⟨i, hi⟩).2
  have hle : a * m + m ≤ n := by
    calc a * m + m = (a + 1) * m := by ring
      _ ≤ k * m := Nat.mul_le_mul_right _ hak
      _ ≤ n := hn
  have : ((Finset.univ.filter fun v : Fin n => (v : ℕ) / m = a).map Fin.valEmbedding)
      = Finset.Ico (a * m) (a * m + m) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico,
      Fin.valEmbedding_apply]
    have hdiv : x / m = a ↔ a * m ≤ x ∧ x < a * m + m := by
      rw [Nat.div_eq_iff (by omega)]
      omega
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hdiv.mp hv
    · intro hx
      exact ⟨⟨x, by omega⟩, hdiv.mpr hx, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, this, Nat.card_Ico]
  omega

/-- For every nonempty pattern `π`, the number of forests on `[n]` avoiding a set containing `π` is
at most `C c^⌊n/k⌋ (n+1)^n` with `c < 1`. -/
theorem forestCount_le {k : ℕ} (hk : 1 ≤ k) (π : Equiv.Perm (Fin k)) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ c < 1 ∧ ∀ (S : Set Pattern), (⟨k, π⟩ : Pattern) ∈ S →
      ∀ n : ℕ, k ≤ n → (forestCount n S : ℝ) ≤ C * c ^ (n / k) * ((n : ℝ) + 1) ^ n := by
  classical
  obtain ⟨L, C, c, hL, hC, hc0, hc1, H⟩ := layer_count (2 * k) (by omega) (k - 1)
  refine ⟨C, c, hC, hc0, hc1, ?_⟩
  intro S hS n hn
  set m := n / k with hm
  have hm1 : 1 ≤ m := Nat.div_pos hn hk
  have hkm : k * m ≤ n := Nat.mul_div_le n k
  have hB := H (Fin n) (patBlock π n m) m hm1 (by
      simp only [Fintype.card_option, Fintype.card_fin]
      have h1 : n < k * m + k := by
        have := Nat.div_add_mod n k
        have := Nat.mod_lt n (show 0 < k by omega)
        rw [hm]; omega
      nlinarith)
    (fun i hi => card_patBlock π n m i hm1 hkm (by omega))
    (by
      intro i hi i' hi' hne
      rw [Finset.disjoint_left]
      intro v hv hv'
      unfold patBlock at hv hv'
      rw [dite_eq_left (by omega)] at hv hv'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
      have := π.injective (Fin.ext (hv.symm.trans hv'))
      simp at this
      exact hne this)
  have hcount : forestCount n S ≤ ((Finset.univ : Finset (Fin n → Option (Fin n))).filter
      fun p => L * (layer (patBlock π n m) p (k - 1)).card ≤ m).card := by
    unfold forestCount
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective (fun F => ⟨F.1.parent, ?_⟩) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hempty : layer (patBlock π n m) F.1.parent (k - 1) = ∅ := by
        by_contra hne
        obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        obtain ⟨u, -, hu, hp⟩ := exists_chain _ _ _ v hv
        apply F.2 _ hS
        have hdiv : ∀ i : Fin k, (u i : ℕ) / m = (π i : ℕ) := by
          intro i
          have := hu i (by omega)
          unfold patBlock at this
          rw [dite_eq_left i.2] at this
          simpa using this
        have hlt : ∀ i j : Fin k, π i < π j → u i < u j := by
          intro i j hij
          by_contra hcon
          have h1 : (u j : ℕ) / m ≤ (u i : ℕ) / m := Nat.div_le_div_right (by
            exact not_lt.mp hcon)
          rw [hdiv, hdiv] at h1
          exact absurd hij (not_lt.mpr h1)
        refine ⟨fun i => u i, ?_, ?_⟩
        · intro i j hij
          apply isParent_ancestor
          rw [← parent_eq_some_iff]
          have := hp i (by have := j.2; simp only at this; omega)
          rwa [hij] at this
        · intro i j
          constructor
          · intro h
            rcases lt_trichotomy (π i) (π j) with h1 | h1 | h1
            · exact h1
            · rw [π.injective h1] at h
              exact absurd h (lt_irrefl _)
            · exact absurd h (not_lt.mpr (hlt j i h1).le)
          · exact hlt i j
      rw [hempty]; simp
    · intro F G h
      apply Subtype.ext
      apply parent_injective
      exact congrArg Subtype.val h
  calc (forestCount n S : ℝ) ≤ _ := by exact_mod_cast hcount
    _ ≤ _ := hB
    _ = _ := by simp

/-- Conjecture 4.2 holds. -/
theorem solution : Statement := by
  intro S hlim
  by_contra hne
  obtain ⟨⟨k, π⟩, hS⟩ := Set.nonempty_iff_ne_empty.mpr hne
  unfold HasForestStanleyWilfLimit at hlim
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : ∀ n, forestCount n S = 0 := by
      intro n
      unfold forestCount
      have : IsEmpty {F : RootedForest n // F.Avoids S} :=
        ⟨fun F => F.2 _ hS ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
      exact Nat.card_of_isEmpty
    have h1 : (fun n : ℕ => (forestCount n S : ℝ) ^ (1 / (n : ℝ)) / n) =ᶠ[atTop] fun _ => 0 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [h0, Nat.cast_zero, Real.zero_rpow (by positivity), zero_div]
    have h2 := tendsto_nhds_unique (hlim.congr' h1) tendsto_const_nhds
    norm_num at h2
  · obtain ⟨C, c, hC, hc0, hc1, H⟩ := forestCount_le hk π
    obtain ⟨b, hb0, hb1, hbc⟩ : ∃ b : ℝ, 0 < b ∧ b < 1 ∧ c = b ^ (2 * k) := by
      refine ⟨c ^ (1 / ((2 * k : ℕ) : ℝ)), by positivity,
        Real.rpow_lt_one hc0.le hc1 (by positivity), ?_⟩
      rw [one_div, Real.rpow_inv_natCast_pow hc0.le (by omega)]
    obtain ⟨d, hbd, hd1⟩ := exists_between hb1
    have hd0 : 0 < d := hb0.trans hbd
    have hsmall : Tendsto (fun n : ℕ => (C * Real.exp 1) * (b / d) ^ n) atTop (𝓝 0) := by
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := b / d) (by positivity)
        ((div_lt_one hd0).mpr hbd)
      simpa using this.const_mul (C * Real.exp 1)
    obtain ⟨n, hn1, hn2, hn3⟩ := ((hlim.eventually (lt_mem_nhds hd1)).and
      ((hsmall.eventually (gt_mem_nhds one_pos)).and (eventually_ge_atTop k))).exists
    have hnpos : 0 < n := by omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    have hf : (d * n) ^ n ≤ (forestCount n S : ℝ) := by
      rw [lt_div_iff₀ hnR] at hn1
      calc (d * n) ^ n ≤ ((forestCount n S : ℝ) ^ (1 / (n : ℝ))) ^ n :=
            pow_le_pow_left₀ (by positivity) hn1.le n
        _ = _ := by rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
    have hg := H S hS n hn3
    have h1 : c ^ (n / k) ≤ b ^ n := by
      rw [hbc, ← pow_mul]
      apply pow_le_pow_of_le_one hb0.le hb1.le
      have h2 := Nat.div_add_mod n k
      have h3 := Nat.mod_lt n hk
      have h4 : 1 ≤ n / k := Nat.div_pos hn3 hk
      nlinarith
    have h2 : ((n : ℝ) + 1) ^ n ≤ Real.exp 1 * (n : ℝ) ^ n := by
      have h3 : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
        calc (1 + 1 / (n : ℝ)) ^ n ≤ (Real.exp (1 / n)) ^ n := by
              apply pow_le_pow_left₀ (by positivity)
              linarith [Real.add_one_le_exp (1 / (n : ℝ))]
          _ = Real.exp 1 := by
              rw [← Real.exp_nat_mul]; congr 1; field_simp
      calc ((n : ℝ) + 1) ^ n = (1 + 1 / (n : ℝ)) ^ n * (n : ℝ) ^ n := by
            rw [← mul_pow]; congr 1; field_simp
        _ ≤ _ := by gcongr
    have h5 : (d * n) ^ n ≤ C * b ^ n * (Real.exp 1 * (n : ℝ) ^ n) := by
      refine hf.trans (hg.trans ?_)
      gcongr
    rw [mul_pow] at h5
    have h6 : d ^ n ≤ C * b ^ n * Real.exp 1 := by
      have : d ^ n * (n : ℝ) ^ n ≤ (C * b ^ n * Real.exp 1) * (n : ℝ) ^ n := by linarith
      exact le_of_mul_le_mul_right this (by positivity)
    have h7 : (1 : ℝ) ≤ C * Real.exp 1 * (b / d) ^ n := by
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      linarith
    linarith

end Swarm
