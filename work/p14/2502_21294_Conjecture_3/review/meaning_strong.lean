import Mathlib

namespace Swarm

open Finset

/-- The flag complex `X(G)` of a graph `G` on the vertices `0, ..., n-1`: its faces are the nonempty
cliques of `G`, so its `p`-simplices are the `(p+1)`-cliques of `G`. -/
def flagComplex {n : ℕ} (G : SimpleGraph (Fin n)) : AbstractSimplicialComplex (Fin n) where
  faces := {s | s.Nonempty ∧ G.IsClique (s : Set (Fin n))}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ ht hne => ⟨hne, hs.2.subset (Finset.coe_subset.mpr ht)⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by simp⟩

/-- The `p`-simplices of a simplicial complex `K` on `0, ..., n-1`, each written once, as its list of
`p+1` vertices in increasing order. -/
def Simplex {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (p : ℕ) : Type :=
  {f : Fin (p + 1) ↪o Fin n // Finset.univ.map f.toEmbedding ∈ K}

/-- The `i`-th face of a `(p+1)`-simplex: its `i`-th vertex is left out. -/
def face {n : ℕ} {K : AbstractSimplicialComplex (Fin n)} {p : ℕ} (s : Simplex K (p + 1))
    (i : Fin (p + 2)) : Simplex K p :=
  ⟨(Fin.succAboveOrderEmb i).trans s.1, by
    refine (K.isRelLowerSet_faces s.2).2 ?_ (by simp)
    intro x hx
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨j, rfl⟩ := hx
    exact ⟨i.succAbove j, rfl⟩⟩

/-- The simplicial boundary map from `(p+1)`-chains to `p`-chains with coefficients in `k`:
a simplex `s` goes to the alternating sum of its faces. -/
noncomputable def boundary (k : Type*) [Field k] {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (p : ℕ) : (Simplex K (p + 1) →₀ k) →ₗ[k] (Simplex K p →₀ k) :=
  Finsupp.linearCombination k fun s =>
    ∑ i : Fin (p + 2), (-1 : k) ^ (i : ℕ) • Finsupp.single (face s i) (1 : k)

/-- The dimension of the homology `ker f / im g` at the middle term of `L → M → N`, where `g : L → M`
and `f : M → N` (for a complex, `im g ⊆ ker f`). -/
noncomputable def homologyDim {k L M N : Type*} [Field k] [AddCommGroup L] [Module k L]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (g : L →ₗ[k] M) (f : M →ₗ[k] N) : ℕ :=
  Module.finrank k (LinearMap.ker f ⧸ (LinearMap.range g).comap (LinearMap.ker f).subtype)

/-- The first Betti number of `K` over `k`: the dimension of the simplicial homology group
`H₁(K; k)`, that is, 1-cycles modulo boundaries of 2-chains. (In degree 1 reduced and unreduced
homology agree.) -/
noncomputable def betti₁ (k : Type*) [Field k] {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) :
    ℕ :=
  homologyDim (boundary k K 1) (boundary k K 0)

/-- `G` contains a complete bipartite spanning subgraph: the vertices split into two nonempty
classes such that every vertex of one class is adjacent to every vertex of the other. -/
def HasCompleteBipartiteSpanningSubgraph {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ A : Set (Fin n), A.Nonempty ∧ Aᶜ.Nonempty ∧ ∀ a ∈ A, ∀ b ∈ Aᶜ, G.Adj a b

/-- `G` has the largest first Betti number `β₁(X(G))` over `k` among all graphs with the same number
of vertices and the same number of edges. -/
def IsMaximiser (k : Type*) [Field k] {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ H : SimpleGraph (Fin n), H.edgeSet.ncard = G.edgeSet.ncard →
    betti₁ k (flagComplex H) ≤ betti₁ k (flagComplex G)

/-- Conjecture 3 of Beers and Botnan for homology with coefficients in the field `k`: if `G` has `n`
vertices and `m` edges, and `β₁(X(G))` is the maximum of `β₁(X(H))` over all graphs `H` with `n`
vertices and `m` edges, then `G` contains a complete bipartite spanning subgraph. -/
def ConjectureOver (k : Type) [Field k] : Prop :=
  ∀ (n m : ℕ) (G : SimpleGraph (Fin n)), G.edgeSet.ncard = m → IsMaximiser k G →
    HasCompleteBipartiteSpanningSubgraph G

/-- Conjecture 3 of L. Beers and M. B. Botnan, "Extremal Betti Numbers and Persistence in Flag
Complexes", arXiv:2502.21294. The paper works over "a fixed, but arbitrary, field". `Statement` asks
only that the conjecture hold over at least one field, so its negation says that the conjecture
fails over every field. -/
def Statement : Prop := ∃ (k : Type) (_ : Field k), ConjectureOver k

section Algebra

variable {k L M N : Type*} [Field k] [AddCommGroup L] [Module k L]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (g : L →ₗ[k] M) (f : M →ₗ[k] N)

lemma homologyDim_le (W : Finset (M ⧸ LinearMap.range g))
    (h : ∀ z, f z = 0 → (LinearMap.range g).mkQ z ∈ Submodule.span k (W : Set (M ⧸ LinearMap.range g))) :
    homologyDim g f ≤ W.card := by
  let F : (LinearMap.ker f ⧸ (LinearMap.range g).comap (LinearMap.ker f).subtype) →ₗ[k]
      Submodule.span k (W : Set (M ⧸ LinearMap.range g)) :=
    LinearMap.codRestrict _ (Submodule.mapQ _ _ (LinearMap.ker f).subtype le_rfl) (by
      intro x
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact h z.1 z.2)
  have hF : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have h2 : Submodule.Quotient.mk (p := LinearMap.range g) z.1 = 0 := congrArg Subtype.val hx
    rw [Submodule.Quotient.mk_eq_zero] at h2 ⊢
    exact h2
  exact (LinearMap.finrank_le_finrank_of_injective hF).trans (finrank_span_finset_le_card W)

lemma le_homologyDim [FiniteDimensional k M] (d : ℕ) (φ : M →ₗ[k] (Fin d → k))
    (h0 : ∀ x, φ (g x) = 0) (h1 : ∀ c, ∃ z, f z = 0 ∧ φ z = c) : d ≤ homologyDim g f := by
  let F : (LinearMap.ker f ⧸ (LinearMap.range g).comap (LinearMap.ker f).subtype) →ₗ[k]
      (Fin d → k) :=
    Submodule.liftQ _ (φ ∘ₗ (LinearMap.ker f).subtype) (by
      rintro x ⟨y, hy⟩
      change φ x.1 = 0
      have hy : g y = x.1 := hy
      rw [← hy, h0])
  have hF : Function.Surjective F := by
    intro c
    obtain ⟨z, hz, hc⟩ := h1 c
    exact ⟨Submodule.Quotient.mk ⟨z, hz⟩, hc⟩
  have := LinearMap.finrank_le_finrank_of_surjective hF
  rwa [Module.finrank_fin_fun] at this

end Algebra

section Chains

variable (k : Type*) [Field k] {n : ℕ} (G : SimpleGraph (Fin n))

instance (p : ℕ) : Finite (Simplex (flagComplex G) p) := by
  unfold Simplex; infer_instance

/-- vertex as a 0-simplex -/
def vtx (v : Fin n) : Simplex (flagComplex G) 0 :=
  ⟨OrderEmbedding.ofStrictMono (fun _ => v) (fun i j h => by omega), by
    refine ⟨by simp, ?_⟩
    intro x hx y hy hxy
    simp at hx hy
    exact absurd (hx.trans hy.symm) hxy⟩

variable {G} in
/-- edge as a 1-simplex -/
def edg {u v : Fin n} (h : u < v) (ha : G.Adj u v) : Simplex (flagComplex G) 1 :=
  ⟨OrderEmbedding.ofStrictMono ![u, v] (by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all), by
    refine ⟨by simp, ?_⟩
    intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hy
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hxy
      | exact ha
      | exact ha.symm⟩

variable {G} in
/-- triangle as a 2-simplex -/
def tri {u v w : Fin n} (h : u < v) (h' : v < w) (a : G.Adj u v) (b : G.Adj v w) (c : G.Adj u w) :
    Simplex (flagComplex G) 2 :=
  ⟨OrderEmbedding.ofStrictMono ![u, v, w] (by
      have := h.trans h'
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all), by
    refine ⟨by simp, ?_⟩
    intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hy
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hxy
      | exact a
      | exact a.symm
      | exact b
      | exact b.symm
      | exact c
      | exact c.symm⟩

open Classical in
/-- oriented edge as a 1-chain -/
noncomputable def e (u v : Fin n) : Simplex (flagComplex G) 1 →₀ k :=
  if h : u < v ∧ G.Adj u v then Finsupp.single (edg h.1 h.2) 1
  else if h : v < u ∧ G.Adj v u then - Finsupp.single (edg h.1 h.2) 1 else 0

lemma e_lt {u v : Fin n} (h : u < v) (ha : G.Adj u v) : e k G u v = Finsupp.single (edg h ha) 1 := by
  rw [e, dite_eq_left ⟨h, ha⟩]

lemma e_anti (u v : Fin n) : e k G v u = - e k G u v := by
  unfold e
  by_cases h1 : u < v ∧ G.Adj u v
  · rw [dite_eq_left h1, dite_eq_right (fun h => absurd h.1 (not_lt.mpr h1.1.le)), dite_eq_left h1]
  · by_cases h2 : v < u ∧ G.Adj v u
    · rw [dite_eq_left h2, dite_eq_right h1, dite_eq_left h2, neg_neg]
    · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h2, dite_eq_right h1, neg_zero]

lemma simplex_eq_edg (s : Simplex (flagComplex G) 1) :
    ∃ (h : s.1 0 < s.1 1) (ha : G.Adj (s.1 0) (s.1 1)), s = edg h ha := by
  have h : s.1 0 < s.1 1 := s.1.strictMono (by decide)
  refine ⟨h, s.2.2 (by simp) (by simp) h.ne, ?_⟩
  apply Subtype.ext
  ext i
  fin_cases i <;> rfl

lemma simplex_eq_tri (s : Simplex (flagComplex G) 2) :
    G.Adj (s.1 0) (s.1 1) ∧ G.Adj (s.1 1) (s.1 2) ∧ G.Adj (s.1 0) (s.1 2) := by
  have h : s.1 0 < s.1 1 := s.1.strictMono (by decide)
  have h' : s.1 1 < s.1 2 := s.1.strictMono (by decide)
  exact ⟨s.2.2 (by simp) (by simp) h.ne, s.2.2 (by simp) (by simp) h'.ne,
    s.2.2 (by simp) (by simp) (h.trans h').ne⟩

lemma bd_e {u v : Fin n} (ha : G.Adj u v) :
    boundary k (flagComplex G) 0 (e k G u v)
      = Finsupp.single (vtx G v) 1 - Finsupp.single (vtx G u) 1 := by
  have key : ∀ {u v : Fin n} (h : u < v) (ha : G.Adj u v),
      boundary k (flagComplex G) 0 (e k G u v)
      = Finsupp.single (vtx G v) 1 - Finsupp.single (vtx G u) 1 := by
    intro u v h ha
    have h0 : face (edg h ha) 0 = vtx G v := by
      apply Subtype.ext; ext i; fin_cases i; rfl
    have h1 : face (edg h ha) 1 = vtx G u := by
      apply Subtype.ext; ext i; fin_cases i; rfl
    rw [e_lt k G h ha, boundary, Finsupp.linearCombination_single, one_smul, Fin.sum_univ_two,
      h0, h1]
    simp [sub_eq_add_neg]
  rcases lt_or_gt_of_ne ha.ne with h | h
  · exact key h ha
  · rw [e_anti k G v u, map_neg, key h ha.symm, neg_sub]

/-- class of a chain modulo boundaries -/
noncomputable abbrev q : (Simplex (flagComplex G) 1 →₀ k) →ₗ[k]
    ((Simplex (flagComplex G) 1 →₀ k) ⧸ LinearMap.range (boundary k (flagComplex G) 1)) :=
  Submodule.mkQ _

lemma q_lt {u v w : Fin n} (h : u < v) (h' : v < w) (a : G.Adj u v) (b : G.Adj v w)
    (c : G.Adj u w) : q k G (e k G u v) + q k G (e k G v w) = q k G (e k G u w) := by
  rw [← map_add, ← sub_eq_zero, ← map_sub]
  refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨Finsupp.single (tri h h' a b c) 1, ?_⟩
  have h0 : face (tri h h' a b c) 0 = edg h' b := by
    apply Subtype.ext; ext i; fin_cases i <;> rfl
  have h1 : face (tri h h' a b c) 1 = edg (h.trans h') c := by
    apply Subtype.ext; ext i; fin_cases i <;> rfl
  have h2 : face (tri h h' a b c) 2 = edg h a := by
    apply Subtype.ext; ext i; fin_cases i <;> rfl
  rw [boundary, Finsupp.linearCombination_single, one_smul, Fin.sum_univ_three, h0, h1, h2,
    e_lt k G h a, e_lt k G h' b, e_lt k G (h.trans h') c]
  simp
  abel

lemma q_tri {u v w : Fin n} (a : G.Adj u v) (b : G.Adj v w) (c : G.Adj u w) :
    q k G (e k G u v) + q k G (e k G v w) = q k G (e k G u w) := by
  have an : ∀ x y, q k G (e k G x y) = - q k G (e k G y x) := fun x y => by
    rw [e_anti k G y x, map_neg]
  rcases lt_or_gt_of_ne a.ne with h1 | h1 <;> rcases lt_or_gt_of_ne b.ne with h2 | h2 <;>
    rcases lt_or_gt_of_ne c.ne with h3 | h3
  · exact q_lt k G h1 h2 a b c
  · exact absurd (h1.trans h2) (not_lt.mpr h3.le)
  · rw [← q_lt k G h3 h2 c b.symm a, an v w]; abel
  · have := q_lt k G h3 h1 c.symm a b.symm
    rw [an v w, ← this, an u w]; abel
  · have := q_lt k G h1 h3 a.symm c b
    rw [← this, an u v]; abel
  · have := q_lt k G h2 h3 b c.symm a.symm
    rw [an u v, ← this, an u w]; abel
  · exact absurd (h2.trans h1) (not_lt.mpr h3.le)
  · have := q_lt k G h2 h1 b.symm a.symm c.symm
    rw [an u w, ← this, an u v, an v w]; abel

/-- The closed walk `a → b → a₀ → b₀ → a` as a class modulo boundaries. -/
noncomputable def ψ (a₀ b₀ a b : Fin n) :
    ((Simplex (flagComplex G) 1 →₀ k) ⧸ LinearMap.range (boundary k (flagComplex G) 1)) :=
  q k G (e k G a b) - q k G (e k G a₀ b) + q k G (e k G a₀ b₀) + q k G (e k G b₀ a)

/-- If `A` is completely joined to its complement, the first Betti number is at most the size of any
finite set whose span contains all square classes `ψ a₀ b₀ a b`. -/
lemma betti_le (A : Set (Fin n)) (hA : ∀ a ∈ A, ∀ b ∈ Aᶜ, G.Adj a b) (a₀ b₀ : Fin n)
    (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ Aᶜ) (W : Finset ((Simplex (flagComplex G) 1 →₀ k) ⧸
      LinearMap.range (boundary k (flagComplex G) 1)))
    (hW : ∀ a ∈ A, ∀ b ∈ Aᶜ, ψ k G a₀ b₀ a b ∈ Submodule.span k (W : Set _)) :
    betti₁ k (flagComplex G) ≤ W.card := by
  classical
  have an : ∀ x y, q k G (e k G x y) = - q k G (e k G y x) := fun x y => by
    rw [e_anti k G y x, map_neg]
  -- paths from the base point
  let t : Fin n → ((Simplex (flagComplex G) 1 →₀ k) ⧸
      LinearMap.range (boundary k (flagComplex G) 1)) := fun v =>
    if v ∈ A then q k G (e k G a₀ b₀) + q k G (e k G b₀ v) else q k G (e k G a₀ v)
  let T : (Simplex (flagComplex G) 0 →₀ k) →ₗ[k] _ :=
    Finsupp.linearCombination k (fun s => t (s.1 0))
  have hT : ∀ v, T (Finsupp.single (vtx G v) 1) = t v := fun v => by
    simp only [T, Finsupp.linearCombination_single, one_smul]; rfl
  have key : ∀ x, q k G x - T (boundary k (flagComplex G) 0 x) ∈ Submodule.span k (W : Set _) := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      have := Submodule.add_mem _ hf hg
      rw [map_add, map_add, map_add]
      convert this using 1
      abel
    | single s c =>
      obtain ⟨h, ha, hs⟩ := simplex_eq_edg G s
      have : Finsupp.single s c = c • e k G (s.1 0) (s.1 1) := by
        rw [e_lt k G h ha, ← hs]; simp
      rw [this, map_smul, map_smul, map_smul, ← smul_sub]
      apply Submodule.smul_mem
      rw [bd_e k G ha, map_sub, hT, hT]
      generalize s.1 0 = u at *
      generalize s.1 1 = v at *
      by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
      · have := q_tri k G (hA u hu b₀ hb₀).symm ha (hA v hv b₀ hb₀).symm
        simp only [t, hu, hv, ite_true]
        rw [← this]
        convert Submodule.zero_mem _ using 1
        abel
      · have := hW u hu v hv
        simp only [t, hu, hv, ite_true, ite_false]
        convert this using 1
        rw [ψ]; abel
      · have := Submodule.neg_mem _ (hW v hv u hu)
        simp only [t, hu, hv, ite_true, ite_false]
        convert this using 1
        rw [ψ, an u v]; abel
      · have := q_tri k G (hA a₀ ha₀ u hu) ha (hA a₀ ha₀ v hv)
        simp only [t, hu, hv, ite_false]
        rw [← this]
        convert Submodule.zero_mem _ using 1
        abel
  refine homologyDim_le _ _ W fun z hz => ?_
  have := key z
  rw [hz, map_zero, sub_zero] at this
  exact this

lemma edg_inj {u v p r : Fin n} (h : u < v) (ha : G.Adj u v) (h' : p < r) (ha' : G.Adj p r) :
    edg h ha = edg h' ha' ↔ u = p ∧ v = r := by
  constructor
  · intro he
    exact ⟨congrArg (fun s => s.1 0) he, congrArg (fun s => s.1 1) he⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma e_apply {u v p r : Fin n} (h : u < v) (ha : G.Adj u v) (h' : p < r) (ha' : G.Adj p r) :
    e k G u v (edg h' ha') = if u = p ∧ v = r then 1 else 0 := by
  classical
  rw [e_lt k G h ha, Finsupp.single_apply]
  simp only [edg_inj]

/-- The coefficient of an edge that lies in no triangle vanishes on all boundaries. -/
lemma coeff_bd {p r : Fin n} (h : p < r) (ha : G.Adj p r)
    (hno : ∀ w, ¬ (G.Adj p w ∧ G.Adj r w)) (x : Simplex (flagComplex G) 2 →₀ k) :
    boundary k (flagComplex G) 1 x (edg h ha) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, add_zero]
  | single s c =>
    obtain ⟨a, b, d⟩ := simplex_eq_tri G s
    have hne : ∀ i, face s i ≠ edg h ha := by
      intro i hi
      have h0 : s.1 (i.succAbove 0) = p := congrArg (fun s => s.1 0) hi
      have h1 : s.1 (i.succAbove 1) = r := congrArg (fun s => s.1 1) hi
      fin_cases i
      · have h0 : s.1 1 = p := h0
        have h1 : s.1 2 = r := h1
        exact hno (s.1 0) ⟨h0 ▸ a.symm, h1 ▸ d.symm⟩
      · have h0 : s.1 0 = p := h0
        have h1 : s.1 2 = r := h1
        exact hno (s.1 1) ⟨h0 ▸ a, h1 ▸ b.symm⟩
      · have h0 : s.1 0 = p := h0
        have h1 : s.1 1 = r := h1
        exact hno (s.1 2) ⟨h0 ▸ d, h1 ▸ b⟩
    classical
    rw [boundary, Finsupp.linearCombination_single]
    simp [hne]

end Chains

section Counting

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- The part of `G` inside `A`. -/
def inside (A : Set (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ u ∈ A ∧ v ∈ A
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- A chosen vertex in the component of `v` inside `A`. -/
noncomputable def rep (A : Set (Fin n)) (v : Fin n) : Fin n :=
  ((inside G A).connectedComponentMk v).out

lemma rep_reach (A : Set (Fin n)) (v : Fin n) : (inside G A).Reachable v (rep G A v) :=
  (SimpleGraph.ConnectedComponent.exact (Quot.out_eq _)).symm

lemma rep_eq {A : Set (Fin n)} {u v : Fin n} (h : (inside G A).Reachable u v) :
    rep G A u = rep G A v := by
  unfold rep; rw [SimpleGraph.ConnectedComponent.sound h]

lemma reach_ind {A : Set (Fin n)} {β : Type*} (f : Fin n → β)
    (hf : ∀ u ∈ A, ∀ v ∈ A, G.Adj u v → f u = f v) {u v : Fin n}
    (h : (inside G A).Reachable u v) : f u = f v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hf _ h.2.1 _ h.2.2 h.1).trans ih

lemma rep_mem {A : Set (Fin n)} {v : Fin n} (hv : v ∈ A) : rep G A v ∈ A := by
  have := reach_ind G (A := A) (fun x => x ∈ A) (fun u hu v hv _ => by simp [hu, hv])
    (rep_reach G A v)
  exact this ▸ hv

open Classical in
/-- Chosen vertices of the components inside `A`. -/
noncomputable def reps (A : Finset (Fin n)) : Finset (Fin n) := A.image (rep G (A : Set (Fin n)))

lemma reps_sub (A : Finset (Fin n)) : reps G A ⊆ A := by
  classical
  intro x hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
  exact rep_mem G (A := (A : Set (Fin n))) hv

lemma rep_of_reps {A : Finset (Fin n)} {r : Fin n} (hr : r ∈ reps G A) :
    rep G (A : Set (Fin n)) r = r := by
  classical
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hr
  exact (rep_eq G (rep_reach G _ v)).symm

open Classical in
/-- Non-neighbours inside `A`. -/
lemma missing (A : Finset (Fin n)) (x : ℕ) (hx : (reps G A).card = x + 1) :
    2 * A.card * x ≤ ∑ v ∈ A, (A.filter (fun w => Gᶜ.Adj v w)).card + x * (x + 1) := by
  have h1 : ∀ v ∈ A, x ≤ ((reps G A).filter (fun w => Gᶜ.Adj v w)).card := by
    intro v hv
    have hsub : (reps G A).erase (rep G (A : Set (Fin n)) v) ⊆
        (reps G A).filter (fun w => Gᶜ.Adj v w) := by
      intro r hr
      obtain ⟨hne, hr⟩ := Finset.mem_erase.mp hr
      refine Finset.mem_filter.mpr ⟨hr, ?_⟩
      rw [SimpleGraph.compl_adj]
      constructor
      · rintro rfl
        exact hne (rep_of_reps G hr).symm
      · intro hadj
        have : (inside G (A : Set (Fin n))).Reachable v r :=
          SimpleGraph.Adj.reachable ⟨hadj, hv, reps_sub G A hr⟩
        exact hne ((rep_of_reps G hr).symm.trans (rep_eq G this).symm)
    have := Finset.card_le_card hsub
    have h3 := Finset.pred_card_le_card_erase (s := reps G A) (a := rep G (A : Set (Fin n)) v)
    omega
  have hR : A.card * x ≤ ∑ r ∈ reps G A, (A.filter (fun w => Gᶜ.Adj r w)).card := by
    calc A.card * x = ∑ v ∈ A, x := by simp
      _ ≤ ∑ v ∈ A, ((reps G A).filter (fun w => Gᶜ.Adj v w)).card := Finset.sum_le_sum h1
      _ = ∑ r ∈ reps G A, (A.filter (fun w => Gᶜ.Adj r w)).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun v _ => ?_
        simp only [SimpleGraph.adj_comm]
  have hO : (A \ reps G A).card * x ≤
      ∑ v ∈ A \ reps G A, (A.filter (fun w => Gᶜ.Adj v w)).card := by
    calc (A \ reps G A).card * x = ∑ v ∈ A \ reps G A, x := by simp
      _ ≤ _ := Finset.sum_le_sum fun v hv => (h1 v (Finset.mem_sdiff.mp hv).1).trans
        (Finset.card_le_card (Finset.filter_subset_filter _ (reps_sub G A)))
  have hs := Finset.sum_sdiff (reps_sub G A)
    (f := fun v => (A.filter (fun w => Gᶜ.Adj v w)).card)
  have hc := Finset.card_sdiff_add_card_eq_card (reps_sub G A)
  rw [hx] at hc
  rw [← hs]
  have : A.card * x = (A \ reps G A).card * x + (x + 1) * x := by rw [← hc]; ring
  nlinarith

lemma arith (p q x y n : ℕ) (hn : 7 ≤ n) (hpq : p + q = n) (hp : x + 1 ≤ p) (hq : y + 1 ≤ q)
    (h : 2 * p * x + 2 * q * y ≤ 2 * n + x * (x + 1) + y * (y + 1)) : x * y ≤ 2 := by
  have aux : ∀ (c p x : ℕ), c ≤ x → x + 1 ≤ p →
      2 * p * c + x * (x + 1) ≤ 2 * p * x + c * (c + 1) := by
    intro c p x hc hp
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hp
    nlinarith [Nat.zero_le (d * r), Nat.zero_le (d * c), Nat.zero_le (d * d), Nat.zero_le d]
  by_contra hcon
  push Not at hcon
  rcases Nat.lt_or_ge x 2 with hx | hx
  · interval_cases x
    · omega
    · have := aux 3 q y (by omega) hq
      omega
  · rcases Nat.lt_or_ge y 2 with hy | hy
    · interval_cases y
      · omega
      · have := aux 3 p x (by omega) hp
        omega
    · have h1 := aux 2 p x hx hp
      have h2 := aux 2 q y hy hq
      omega

/-- A graph on `n ≥ 7` vertices with a complete bipartite spanning subgraph and exactly `n` missing
edges has first Betti number at most 2. -/
lemma betti_join_le (k : Type*) [Field k] (hn : 7 ≤ n) (hm : Gᶜ.edgeSet.ncard = n)
    (hG : HasCompleteBipartiteSpanningSubgraph G) : betti₁ k (flagComplex G) ≤ 2 := by
  classical
  obtain ⟨S, ⟨a, ha⟩, ⟨b, hb⟩, hS⟩ := hG
  obtain ⟨A, rfl⟩ : ∃ A : Finset (Fin n), (A : Set (Fin n)) = S := ⟨S.toFinset, by simp⟩
  set B : Finset (Fin n) := Aᶜ with hB
  have hBc : (B : Set (Fin n)) = (A : Set (Fin n))ᶜ := by simp [hB]
  rw [← hBc] at hb hS
  have hrA : rep G A a ∈ reps G A := Finset.mem_image_of_mem _ ha
  have hrB : rep G B b ∈ reps G B := Finset.mem_image_of_mem _ hb
  set a₀ := rep G A a
  set b₀ := rep G B b
  have ha₀ : a₀ ∈ (A : Set (Fin n)) := reps_sub G A hrA
  have hb₀ : b₀ ∈ (B : Set (Fin n)) := reps_sub G B hrB
  have an : ∀ x y, q k G (e k G x y) = - q k G (e k G y x) := fun x y => by
    rw [e_anti k G y x, map_neg]
  have hψA : ∀ b ∈ (B : Set (Fin n)), ∀ u ∈ (A : Set (Fin n)), ∀ v ∈ (A : Set (Fin n)), G.Adj u v →
      ψ k G a₀ b₀ u b = ψ k G a₀ b₀ v b := by
    intro b hb u hu v hv huv
    have h1 := q_tri k G huv (hS v hv b hb) (hS u hu b hb)
    have h2 := q_tri k G (hS u hu b₀ hb₀).symm huv (hS v hv b₀ hb₀).symm
    rw [ψ, ψ, ← h1, ← h2]; abel
  have hψB : ∀ a ∈ (A : Set (Fin n)), ∀ u ∈ (B : Set (Fin n)), ∀ v ∈ (B : Set (Fin n)), G.Adj u v →
      ψ k G a₀ b₀ a u = ψ k G a₀ b₀ a v := by
    intro a ha u hu v hv huv
    have h1 := q_tri k G (hS a ha u hu) huv (hS a ha v hv)
    have h2 := q_tri k G (hS a₀ ha₀ u hu) huv (hS a₀ ha₀ v hv)
    rw [ψ, ψ, ← h1, ← h2]; abel
  let W := (((reps G A).erase a₀) ×ˢ ((reps G B).erase b₀)).image
    (fun p => ψ k G a₀ b₀ p.1 p.2)
  have hle : betti₁ k (flagComplex G) ≤ W.card := by
    refine betti_le k G A (by rw [← hBc]; exact hS) a₀ b₀ ha₀ (by rw [← hBc]; exact hb₀) W ?_
    rw [← hBc]
    intro u hu v hv
    have h1 : ψ k G a₀ b₀ u v = ψ k G a₀ b₀ (rep G A u) v :=
      reach_ind G (fun x => ψ k G a₀ b₀ x v) (hψA v hv) (rep_reach G A u)
    have h2 : ψ k G a₀ b₀ (rep G A u) v = ψ k G a₀ b₀ (rep G A u) (rep G B v) :=
      reach_ind G (fun x => ψ k G a₀ b₀ (rep G A u) x) (hψB _ (rep_mem G hu)) (rep_reach G B v)
    rw [h1, h2]
    by_cases hua : rep G A u = a₀
    · rw [hua, ψ, an b₀ a₀]
      convert Submodule.zero_mem _ using 1
      abel
    by_cases hvb : rep G B v = b₀
    · rw [hvb, ψ, an b₀ (rep G A u)]
      convert Submodule.zero_mem _ using 1
      abel
    apply Submodule.subset_span
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(rep G A u, rep G B v), ?_, rfl⟩)
    exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hua, Finset.mem_image_of_mem _ hu⟩,
      Finset.mem_erase.mpr ⟨hvb, Finset.mem_image_of_mem _ hv⟩⟩
  obtain ⟨x, hx⟩ : ∃ x, (reps G A).card = x + 1 :=
    ⟨(reps G A).card - 1, by have := Finset.card_pos.mpr ⟨_, hrA⟩; omega⟩
  obtain ⟨y, hy⟩ : ∃ y, (reps G B).card = y + 1 :=
    ⟨(reps G B).card - 1, by have := Finset.card_pos.mpr ⟨_, hrB⟩; omega⟩
  have hW : W.card ≤ x * y := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_erase_of_mem hrA, Finset.card_erase_of_mem hrB, hx, hy]
    simp
  refine (hle.trans hW).trans (arith A.card B.card x y n hn ?_ ?_ ?_ ?_)
  · rw [hB, Finset.card_add_card_compl, Fintype.card_fin]
  · rw [← hx]; exact Finset.card_le_card (reps_sub G A)
  · rw [← hy]; exact Finset.card_le_card (reps_sub G B)
  · have mA := missing G A x hx
    have mB := missing G B y hy
    have hdeg := Gᶜ.sum_degrees_eq_twice_card_edges
    have hcard : Gᶜ.edgeFinset.card = n := by
      refine Eq.trans ?_ hm
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    rw [hcard, ← Finset.sum_add_sum_compl A, ← hB] at hdeg
    have dle : ∀ (C : Finset (Fin n)) (v : Fin n),
        (C.filter (fun w => Gᶜ.Adj v w)).card ≤ Gᶜ.degree v := by
      intro C v
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      apply Finset.card_le_card
      intro w hw
      simpa using (Finset.mem_filter.mp hw).2
    have sA := Finset.sum_le_sum (fun v (_ : v ∈ A) => dle A v)
    have sB := Finset.sum_le_sum (fun v (_ : v ∈ B) => dle B v)
    nlinarith

end Counting

section Example

/-- The vertex `i` of the counterexample, for `i < 7`. -/
def vx (N i : ℕ) (h : i < 7 := by decide) : Fin (N + 7) := ⟨i, by omega⟩

/-- The edges missing from the counterexample on `N + 7` vertices: the triangle `0 1 2`, the star
with centre `3` and leaves `4, ..., N+6`, and the edge `0 4`. -/
def missingEdges (N : ℕ) : Finset (Sym2 (Fin (N + 7))) :=
  {s(vx N 0, vx N 1), s(vx N 0, vx N 2), s(vx N 1, vx N 2), s(vx N 0, vx N 4)} ∪
    Finset.univ.image (fun j : Fin (N + 3) => s(vx N 3, ⟨j.val + 4, by omega⟩))

/-- The counterexample on `N + 7` vertices. -/
def ex (N : ℕ) : SimpleGraph (Fin (N + 7)) := (SimpleGraph.fromEdgeSet (missingEdges N : Set _))ᶜ

lemma missing_card (N : ℕ) : (missingEdges N).card = N + 7 := by
  rw [missingEdges, Finset.card_union_of_disjoint, Finset.card_image_of_injective]
  · have : ({s(vx N 0, vx N 1), s(vx N 0, vx N 2), s(vx N 1, vx N 2), s(vx N 0, vx N 4)} :
        Finset (Sym2 (Fin (N + 7)))).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton] <;> simp [vx, Fin.ext_iff]
    rw [this, Finset.card_univ, Fintype.card_fin]; omega
  · intro i j h
    simp only [Sym2.eq_iff, vx, Fin.ext_iff] at h
    apply Fin.ext
    omega
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx'
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, vx, Fin.ext_iff] at hx
    omega

lemma missing_mem (N : ℕ) (u v : Fin (N + 7)) : s(u, v) ∈ missingEdges N ↔
    (u.val = 0 ∧ v.val = 1 ∨ u.val = 1 ∧ v.val = 0 ∨ u.val = 0 ∧ v.val = 2 ∨
      u.val = 2 ∧ v.val = 0 ∨ u.val = 1 ∧ v.val = 2 ∨ u.val = 2 ∧ v.val = 1 ∨
      u.val = 0 ∧ v.val = 4 ∨ u.val = 4 ∧ v.val = 0 ∨
      u.val = 3 ∧ 4 ≤ v.val ∨ v.val = 3 ∧ 4 ≤ u.val) := by
  simp only [missingEdges, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and, Sym2.eq_iff, vx, Fin.ext_iff]
  constructor
  · rintro (((h | h) | (h | h) | (h | h) | (h | h)) | ⟨j, h⟩)
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · rcases h with h | h
      · have : u.val = 3 ∧ 4 ≤ v.val := by omega
        simp [this]
      · have : v.val = 3 ∧ 4 ≤ u.val := by omega
        simp [this]
  · rintro (h | h | h | h | h | h | h | h | h | h)
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · exact Or.inr ⟨⟨v.val - 4, by omega⟩, by simp only; omega⟩
    · exact Or.inr ⟨⟨u.val - 4, by omega⟩, by simp only; omega⟩

lemma ex_adj (N : ℕ) (u v : Fin (N + 7)) :
    (ex N).Adj u v ↔ u.val ≠ v.val ∧ ¬ s(u, v) ∈ missingEdges N := by
  simp only [ex, SimpleGraph.compl_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, ne_eq,
    Fin.ext_iff]
  tauto

lemma ex_compl (N : ℕ) : (ex N)ᶜ.edgeSet.ncard = N + 7 := by
  refine Eq.trans ?_ (missing_card N)
  rw [ex, compl_compl, SimpleGraph.edgeSet_fromEdgeSet, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [Set.mem_sdiff, Finset.mem_coe, and_iff_left_iff_imp]
  induction x using Sym2.ind with
  | _ u v =>
    rw [missing_mem]
    intro h hd
    have hd : u = v := by simpa using hd
    subst hd
    omega

/-- The missing edges connect all vertices, so there is no complete bipartite spanning subgraph. -/
lemma ex_no_split (N : ℕ) : ¬ HasCompleteBipartiteSpanningSubgraph (ex N) := by
  rintro ⟨A, ⟨a, ha⟩, ⟨b, hb⟩, h⟩
  have key : ∀ u v, s(u, v) ∈ missingEdges N → (u ∈ A ↔ v ∈ A) := by
    intro u v huv
    by_contra hcon
    by_cases hu : u ∈ A
    · have hv : v ∈ Aᶜ := fun hv => hcon ⟨fun _ => hv, fun _ => hu⟩
      exact ((ex_adj N u v).mp (h u hu v hv)).2 huv
    · have hv : v ∈ A := by
        by_contra hv; exact hcon ⟨fun h => absurd h hu, fun h => absurd h hv⟩
      exact ((ex_adj N v u).mp (h v hv u hu)).2 (Sym2.eq_swap ▸ huv)
  have all : ∀ v : Fin (N + 7), v ∈ A ↔ vx N 0 ∈ A := by
    have h1 := key (vx N 0) (vx N 1) (by rw [missing_mem]; simp [vx])
    have h2 := key (vx N 0) (vx N 2) (by rw [missing_mem]; simp [vx])
    have h4 := key (vx N 0) (vx N 4) (by rw [missing_mem]; simp [vx])
    have h3 := key (vx N 3) (vx N 4) (by rw [missing_mem]; simp [vx])
    intro v
    by_cases hv : 4 ≤ v.val
    · have := key (vx N 3) v (by rw [missing_mem]; simp [vx, hv])
      tauto
    · have : v = vx N 0 ∨ v = vx N 1 ∨ v = vx N 2 ∨ v = vx N 3 := by
        simp only [vx, Fin.ext_iff]; omega
      rcases this with rfl | rfl | rfl | rfl <;> tauto
  exact hb ((all b).mpr ((all a).mp ha))

lemma ex_betti (k : Type*) [Field k] (N : ℕ) : 2 ≤ betti₁ k (flagComplex (ex N)) := by
  have adj : ∀ u v : Fin (N + 7), u.val ≤ 2 → (v.val = 3 ∨ v.val = 5) → (ex N).Adj u v := by
    intro u v hu hv
    rw [ex_adj, missing_mem]
    omega
  have a03 := adj (vx N 0) (vx N 3) (by simp [vx]) (by simp [vx])
  have a13 := adj (vx N 1) (vx N 3) (by simp [vx]) (by simp [vx])
  have a23 := adj (vx N 2) (vx N 3) (by simp [vx]) (by simp [vx])
  have a05 := adj (vx N 0) (vx N 5) (by simp [vx]) (by simp [vx])
  have a15 := adj (vx N 1) (vx N 5) (by simp [vx]) (by simp [vx])
  have a25 := adj (vx N 2) (vx N 5) (by simp [vx]) (by simp [vx])
  have l03 : vx N 0 < vx N 3 := Fin.mk_lt_mk.mpr (by decide)
  have l13 : vx N 1 < vx N 3 := Fin.mk_lt_mk.mpr (by decide)
  have l23 : vx N 2 < vx N 3 := Fin.mk_lt_mk.mpr (by decide)
  have l05 : vx N 0 < vx N 5 := Fin.mk_lt_mk.mpr (by decide)
  have l15 : vx N 1 < vx N 5 := Fin.mk_lt_mk.mpr (by decide)
  have l25 : vx N 2 < vx N 5 := Fin.mk_lt_mk.mpr (by decide)
  -- the edges `13` and `23` lie in no triangle
  have no : ∀ u : Fin (N + 7), (u.val = 1 ∨ u.val = 2) → ∀ w,
      ¬ ((ex N).Adj u w ∧ (ex N).Adj (vx N 3) w) := by
    rintro u hu w ⟨h1, h2⟩
    rw [ex_adj, missing_mem] at h1 h2
    have h2 : w.val < 3 := by
      simp [vx] at h2
      omega
    have h1 : 3 ≤ w.val := by
      by_contra hlt
      have : w.val = 0 ∨ w.val = 1 ∨ w.val = 2 := by omega
      rcases hu with hu | hu <;> rcases this with h | h | h <;> simp [hu, h] at h1
    omega
  let φ : (Simplex (flagComplex (ex N)) 1 →₀ k) →ₗ[k] (Fin 2 → k) :=
    LinearMap.pi ![Finsupp.lapply (edg l13 a13), Finsupp.lapply (edg l23 a23)]
  -- the 4-cycles `i 3 0 5` for `i = 1, 2`
  let z : Fin (N + 7) → (Simplex (flagComplex (ex N)) 1 →₀ k) := fun i =>
    e k (ex N) i (vx N 3) - e k (ex N) (vx N 0) (vx N 3) + e k (ex N) (vx N 0) (vx N 5)
      - e k (ex N) i (vx N 5)
  refine le_homologyDim _ _ 2 φ ?_ ?_
  · intro x
    funext i
    fin_cases i
    · exact coeff_bd k _ l13 a13 (no _ (by simp [vx])) x
    · exact coeff_bd k _ l23 a23 (no _ (by simp [vx])) x
  · intro c
    refine ⟨c 0 • z (vx N 1) + c 1 • z (vx N 2), ?_, ?_⟩
    · have hz : ∀ i, (ex N).Adj i (vx N 3) → (ex N).Adj i (vx N 5) →
          boundary k (flagComplex (ex N)) 0 (z i) = 0 := by
        intro i h3 h5
        simp only [z, map_add, map_sub]
        rw [bd_e k _ h3, bd_e k _ h5, bd_e k _ a03, bd_e k _ a05]
        abel
      rw [map_add, map_smul, map_smul, hz _ a13 a15, hz _ a23 a25]
      simp
    · have v1 : z (vx N 1) (edg l13 a13) = 1 := by
        simp only [z, Finsupp.add_apply, Finsupp.sub_apply]
        rw [e_apply k _ l13 a13, e_apply k _ l03 a03, e_apply k _ l05 a05, e_apply k _ l15 a15]
        simp [vx]
      have v2 : z (vx N 2) (edg l13 a13) = 0 := by
        simp only [z, Finsupp.add_apply, Finsupp.sub_apply]
        rw [e_apply k _ l23 a23, e_apply k _ l03 a03, e_apply k _ l05 a05, e_apply k _ l25 a25]
        simp [vx]
      have v3 : z (vx N 1) (edg l23 a23) = 0 := by
        simp only [z, Finsupp.add_apply, Finsupp.sub_apply]
        rw [e_apply k _ l13 a13, e_apply k _ l03 a03, e_apply k _ l05 a05, e_apply k _ l15 a15]
        simp [vx]
      have v4 : z (vx N 2) (edg l23 a23) = 1 := by
        simp only [z, Finsupp.add_apply, Finsupp.sub_apply]
        rw [e_apply k _ l23 a23, e_apply k _ l03 a03, e_apply k _ l05 a05, e_apply k _ l25 a25]
        simp [vx]
      funext i
      fin_cases i
      · change (c 0 • z (vx N 1) + c 1 • z (vx N 2)) (edg l13 a13) = c 0
        rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, v1, v2]; simp
      · change (c 0 • z (vx N 1) + c 1 • z (vx N 2)) (edg l23 a23) = c 1
        rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, v3, v4]; simp

lemma ncard_compl {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.edgeSet.ncard + Gᶜ.edgeSet.ncard = n.choose 2 := by
  classical
  rw [← Set.ncard_union_eq (SimpleGraph.disjoint_edgeSet.mpr disjoint_compl_right),
    ← SimpleGraph.edgeSet_sup, sup_compl_eq_top, ← SimpleGraph.coe_edgeFinset,
    Set.ncard_coe_finset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- The conjecture fails for every `n ≥ 7` with `m = n(n-1)/2 - n` edges, over every field. Here
`m ≥ n²/4`, so `m` is at least the number of edges of the balanced complete bipartite graph. -/
theorem fails_for_all_n_ge_seven (k : Type*) [Field k] (n : ℕ) (hn : 7 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = n.choose 2 - n ∧
      n ^ 2 / 4 ≤ G.edgeSet.ncard ∧ IsMaximiser k G ∧
      ¬ HasCompleteBipartiteSpanningSubgraph G := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hex : (ex N).edgeSet.ncard = (N + 7).choose 2 - (N + 7) := by
    have := ncard_compl (ex N)
    rw [ex_compl] at this
    omega
  have hbig : (N + 7) ^ 2 / 4 ≤ (N + 7).choose 2 - (N + 7) := by
    have h : (N + 7) * (N + 6) = 2 * (N + 7).choose 2 := by
      have := Nat.triangle_succ (N + 6)
      rw [Nat.choose_two_right]
      have h2 := Nat.even_mul_pred_self (N + 7)
      exact (Nat.two_mul_div_two_of_even h2).symm
    have : (N + 7) ^ 2 ≤ 4 * ((N + 7).choose 2 - (N + 7)) := by
      have h3 : N + 7 ≤ (N + 7).choose 2 := by nlinarith
      zify [h3] at h ⊢
      nlinarith
    omega
  -- a graph with the largest Betti number exists
  let S : Set (SimpleGraph (Fin (N + 7))) := {H | H.edgeSet.ncard = (ex N).edgeSet.ncard}
  obtain ⟨M, hM, hmax⟩ := Set.exists_max_image S (fun H => betti₁ k (flagComplex H))
    (Set.toFinite S) ⟨ex N, rfl⟩
  by_cases hs : HasCompleteBipartiteSpanningSubgraph M
  · -- then the maximum is at most 2, and the example reaches it
    refine ⟨ex N, hex, hex ▸ hbig, ?_, ex_no_split N⟩
    intro H hH
    have hc : Mᶜ.edgeSet.ncard = N + 7 := by
      have h1 := ncard_compl M
      have h2 := ncard_compl (ex N)
      have hM : M.edgeSet.ncard = (ex N).edgeSet.ncard := hM
      rw [ex_compl] at h2
      omega
    exact (hmax H hH).trans ((betti_join_le M k (by omega) hc hs).trans (ex_betti k N))
  · have hM : M.edgeSet.ncard = (ex N).edgeSet.ncard := hM
    exact ⟨M, hM.trans hex, by rw [hM, hex]; exact hbig, fun H hH => hmax H (hH.trans hM), hs⟩

/-- Conjecture 3 is false, over every field. -/
theorem solution : ¬ Statement := by
  rintro ⟨k, _, h⟩
  obtain ⟨G, -, -, hmax, hno⟩ := fails_for_all_n_ge_seven k 7 le_rfl
  exact hno (h 7 _ G rfl hmax)

/-- Reviewer's restatement with both side conditions visible: the edge count lies in the range of
the paper's Figure 10 and the maximum is positive. -/
theorem fails_strong (k : Type*) [Field k] (n : ℕ) (hn : 7 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.edgeSet.ncard = n.choose 2 - n ∧ n ^ 2 / 4 ≤ G.edgeSet.ncard ∧
      IsMaximiser k G ∧ 2 ≤ betti₁ k (flagComplex G) ∧
      ¬ HasCompleteBipartiteSpanningSubgraph G := by
  obtain ⟨G, h1, h2, h3, h4⟩ := fails_for_all_n_ge_seven k n hn
  refine ⟨G, h1, h2, h3, ?_, h4⟩
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine (ex_betti k N).trans (h3 _ ?_)
  have a := ncard_compl (ex N)
  rw [ex_compl] at a
  omega

/-- Reviewer's remark: without side conditions the printed conjecture already fails for n = 1. -/
theorem trivial_failure : ¬ Statement := by
  rintro ⟨k, _, h⟩
  obtain ⟨A, ⟨a, ha⟩, ⟨b, hb⟩, -⟩ := h 1 _ ⊥ rfl (fun H _ => by rw [Subsingleton.elim H ⊥])
  exact hb (Subsingleton.elim a b ▸ ha)

end Example

end Swarm

#print axioms Swarm.fails_strong
#print axioms Swarm.trivial_failure
