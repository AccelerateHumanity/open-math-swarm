import Mathlib

namespace Swarm

open Finset

/-- There is a directed walk with exactly `k` arcs from `u` to `v` in the digraph `D`. -/
def HasWalk {V : Type} (D : Digraph V) (k : ℕ) (u v : V) : Prop :=
  ∃ f : ℕ → V, f 0 = u ∧ f k = v ∧ ∀ i < k, D.Adj (f i) (f (i + 1))

/-- The directed distance `d(u,v)`: the least number of arcs of a directed walk from `u` to `v`. -/
noncomputable def ddist {V : Type} (D : Digraph V) (u v : V) : ℕ :=
  sInf {k | HasWalk D k u v}

/-- The eccentricity `ecc(v) = max_x d(v,x)`. -/
noncomputable def ecc {V : Type} [Fintype V] (D : Digraph V) (v : V) : ℕ :=
  Finset.univ.sup (ddist D v)

/-- The average eccentricity `avec(D) = (1/n) ∑_v ecc(v)`. -/
noncomputable def avec {V : Type} [Fintype V] (D : Digraph V) : ℝ :=
  (∑ v : V, (ecc D v : ℝ)) / (Fintype.card V : ℝ)

/-- The out-degree of a vertex. -/
noncomputable def outDeg {V : Type} (D : Digraph V) (v : V) : ℕ := {w | D.Adj v w}.ncard

/-- The in-degree of a vertex. -/
noncomputable def inDeg {V : Type} (D : Digraph V) (v : V) : ℕ := {w | D.Adj w v}.ncard

/-- The minimum degree `δ(D) = min_v min(deg⁺(v), deg⁻(v))`. -/
noncomputable def minDeg {V : Type} (D : Digraph V) : ℕ := ⨅ v : V, min (outDeg D v) (inDeg D v)

/-- A digraph is Eulerian if it is strong (every vertex is reachable from every vertex by a
directed walk) and every vertex has equal out-degree and in-degree. -/
def IsEulerian {V : Type} (D : Digraph V) : Prop :=
  (∀ u v : V, ∃ k, HasWalk D k u v) ∧ ∀ v : V, outDeg D v = inDeg D v

/-- A digraph is bipartite if its underlying undirected graph is: the vertex set splits into a set
`X` and its complement such that every arc joins the two parts. (In particular there are no
loops.) -/
def IsBipartite {V : Type} (D : Digraph V) : Prop :=
  ∃ X : Set V, ∀ u v : V, D.Adj u v → (u ∈ X ↔ v ∉ X)

/-- Conjecture 5.1 of "On the average eccentricity of Eulerian and bipartite Eulerian digraphs"
(arXiv:2611.12951): there exists a constant `c` such that every (finite, nonempty) bipartite
Eulerian digraph `D` of order `n` and minimum degree `δ ≥ 3` satisfies
`avec(D) ≤ 2n/(δ+1) + c`. Mathlib's `Digraph` has no multiple arcs, opposite arcs are allowed, and
loops are excluded by bipartiteness. -/
def Statement : Prop :=
  ∃ c : ℝ, ∀ (V : Type) [Fintype V] [Nonempty V] (D : Digraph V),
    IsEulerian D → IsBipartite D → 3 ≤ minDeg D →
      avec D ≤ 2 * (Fintype.card V : ℝ) / ((minDeg D : ℝ) + 1) + c

section Core

set_option linter.unusedSectionVars false

open Classical

variable {V : Type} [Fintype V]

/-- number of arcs from `S` to `T` -/
noncomputable def ar (G : V → V → Prop) (S T : Finset V) : ℕ :=
  ((S ×ˢ T).filter fun p => G p.1 p.2).card

lemma ar_sum (G : V → V → Prop) (S T : Finset V) :
    ar G S T = ∑ x ∈ S, ∑ y ∈ T, if G x y then 1 else 0 := by
  unfold ar
  rw [Finset.card_filter, Finset.sum_product]

lemma ar_union_right (G : V → V → Prop) (S T T' : Finset V) (h : Disjoint T T') :
    ar G S (T ∪ T') = ar G S T + ar G S T' := by
  simp only [ar_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_union h

lemma ar_union_left (G : V → V → Prop) (S S' T : Finset V) (h : Disjoint S S') :
    ar G (S ∪ S') T = ar G S T + ar G S' T := by
  simp only [ar_sum]
  exact Finset.sum_union h

lemma ar_rev (G : V → V → Prop) (S T : Finset V) :
    ar (fun x y => G y x) S T = ar G T S := by
  simp only [ar_sum]
  exact Finset.sum_comm

lemma ar_le (G : V → V → Prop) (S T S' T' : Finset V)
    (h : ∀ x ∈ S, ∀ y ∈ T, G x y → x ∈ S' ∧ y ∈ T') : ar G S T ≤ S'.card * T'.card := by
  unfold ar
  rw [← Finset.card_product]
  apply Finset.card_le_card
  intro p hp
  simp only [mem_filter, mem_product] at hp ⊢
  exact h _ hp.1.1 _ hp.1.2 hp.2

lemma ar_full (G : V → V → Prop) (S T S' T' : Finset V)
    (h : ∀ x ∈ S, ∀ y ∈ T, G x y → x ∈ S' ∧ y ∈ T') (hc : S'.card * T'.card ≤ ar G S T) :
    ∀ x ∈ S', ∀ y ∈ T', G x y := by
  unfold ar at hc
  rw [← Finset.card_product] at hc
  have hsub : ((S ×ˢ T).filter fun p => G p.1 p.2) ⊆ S' ×ˢ T' := by
    intro p hp
    simp only [mem_filter, mem_product] at hp ⊢
    exact h _ hp.1.1 _ hp.1.2 hp.2
  have := Finset.eq_of_subset_of_card_le hsub hc
  intro x hx y hy
  have hm : (x, y) ∈ S' ×ˢ T' := by simp [hx, hy]
  rw [← this] at hm
  exact (mem_filter.1 hm).2

lemma ar_zero (G : V → V → Prop) (S T : Finset V) (h : ar G S T = 0) :
    ∀ x ∈ S, ∀ y ∈ T, ¬ G x y := by
  intro x hx y hy hg
  unfold ar at h
  rw [Finset.card_eq_zero] at h
  have : (x, y) ∈ ((S ×ˢ T).filter fun p => G p.1 p.2) := by simp [hx, hy, hg]
  rw [h] at this
  simp at this

lemma ar_eq_zero (G : V → V → Prop) (S T : Finset V)
    (h : ∀ x ∈ S, ∀ y ∈ T, ¬ G x y) : ar G S T = 0 := by
  unfold ar
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  simp only [mem_product] at hp
  exact h _ hp.1 _ hp.2

lemma ar_pos (G : V → V → Prop) (S T : Finset V) {x y : V} (hx : x ∈ S) (hy : y ∈ T)
    (h : G x y) : 1 ≤ ar G S T := by
  by_contra hc
  exact ar_zero G S T (by omega) x hx y hy h

/-- balanced, minimum degree at least `δ`, strong -/
structure Good (G : V → V → Prop) (δ : ℕ) : Prop where
  eul : ∀ v, ar G {v} univ = ar G univ {v}
  deg : ∀ v, δ ≤ ar G {v} univ
  strong : ∀ W : Finset V, W.Nonempty → W ≠ univ → ∃ x, x ∉ W ∧ ∃ y ∈ W, G x y

lemma Good.rev {G : V → V → Prop} {δ : ℕ} (h : Good G δ) : Good (fun x y => G y x) δ := by
  refine ⟨fun v => ?_, fun v => ?_, fun W h1 h2 => ?_⟩
  · rw [ar_rev, ar_rev, h.eul]
  · have e : ar (fun x y => G y x) {v} univ = ar G univ {v} := ar_rev G _ _
    rw [e, ← h.eul]; exact h.deg v
  · obtain ⟨x, hx, y, hy, hg⟩ := h.strong Wᶜ
      (by rw [Finset.nonempty_iff_ne_empty]; simpa using h2)
      (by simpa [Finset.compl_eq_univ_iff] using h1.ne_empty)
    exact ⟨y, by simpa using hy, x, by simpa using hx, hg⟩

lemma ar_left_sum (G : V → V → Prop) (S T : Finset V) :
    ar G S T = ∑ x ∈ S, ar G {x} T := by
  simp [ar_sum]

lemma ar_right_sum (G : V → V → Prop) (S T : Finset V) :
    ar G S T = ∑ y ∈ T, ar G S {y} := by
  simp only [ar_sum, sum_singleton]
  exact Finset.sum_comm

lemma Good.balance {G : V → V → Prop} {δ : ℕ} (h : Good G δ) (U : Finset V) :
    ar G U Uᶜ = ar G Uᶜ U := by
  have h1 : ar G U univ = ar G univ U := by
    rw [ar_left_sum G U univ, ar_right_sum G univ U]
    exact Finset.sum_congr rfl fun v _ => h.eul v
  have h2 : ar G U univ = ar G U U + ar G U Uᶜ := by
    rw [← ar_union_right _ _ _ _ disjoint_compl_right, Finset.union_compl]
  have h3 : ar G univ U = ar G U U + ar G Uᶜ U := by
    rw [← ar_union_left _ _ _ _ disjoint_compl_right, Finset.union_compl]
  omega

lemma Good.deg_sum {G : V → V → Prop} {δ : ℕ} (h : Good G δ) (F : Finset V) :
    δ * F.card ≤ ar G F univ := by
  rw [ar_left_sum, mul_comm]
  simpa using Finset.card_nsmul_le_sum F (fun x => ar G {x} univ) δ (fun v _ => h.deg v)

/-- the separator between the sides `X` and `Y` -/
noncomputable def sep (X Y : Finset V) : Finset V := (X ∪ Y)ᶜ

lemma mem_sep {X Y : Finset V} {s : V} : s ∈ sep X Y ↔ s ∉ X ∧ s ∉ Y := by
  simp [sep]

/-- a tight cut, directed from `X` through the separator to `Y` -/
structure Tight (G : V → V → Prop) (X Y : Finset V) : Prop where
  disj : Disjoint X Y
  neX : X.Nonempty
  neY : Y.Nonempty
  neS : (sep X Y).Nonempty
  noXY : ∀ x ∈ X, ∀ y ∈ Y, ¬ G x y
  noYX : ∀ x ∈ X, ∀ y ∈ Y, ¬ G y x
  cX : ∀ x ∈ X, ∀ s ∈ sep X Y, ∀ s' ∈ sep X Y, G x s → G x s'
  cY : ∀ y ∈ Y, ∀ s ∈ sep X Y, ∀ s' ∈ sep X Y, G s y → G s' y
  inX : ∀ s ∈ sep X Y, ∃ x ∈ X, G x s
  outY : ∀ s ∈ sep X Y, ∃ y ∈ Y, G s y
  outX : ∀ s ∈ sep X Y, ∃ x ∈ X, G s x
  inY : ∀ s ∈ sep X Y, ∃ y ∈ Y, G y s

lemma sep_comm (X Y : Finset V) : sep X Y = sep Y X := by
  simp [sep, Finset.union_comm]

lemma Tight.rev {G : V → V → Prop} {X Y : Finset V} (h : Tight (fun x y => G y x) X Y) :
    Tight G Y X := by
  have e := sep_comm X Y
  refine ⟨h.disj.symm, h.neY, h.neX, e ▸ h.neS, fun x hx y hy => h.noXY y hy x hx,
    fun x hx y hy => h.noYX y hy x hx, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← e]; exact h.cY
  · rw [← e]; exact h.cX
  · rw [← e]; exact h.outY
  · rw [← e]; exact h.inX
  · rw [← e]; exact h.inY
  · rw [← e]; exact h.outX

/-- level set -/
noncomputable def lv (Y : Finset V) (l : V → ℕ) (r : ℕ) : Finset V := Y.filter fun y => l y = r

lemma mem_lv {Y : Finset V} {l : V → ℕ} {r : ℕ} {x : V} : x ∈ lv Y l r ↔ x ∈ Y ∧ l x = r := by
  simp [lv]

/-- The level lemma. -/
lemma level {G : V → V → Prop} {δ : ℕ} (hG : Good G δ) (Y : Finset V) (l : V → ℕ) (r : ℕ)
    (hin : ∀ x y, G x y → y ∈ Y → r + 1 ≤ l y →
      (x ∈ Y ∧ r + 1 ≤ l x) ∨ (x ∈ Y ∧ l x = r ∧ l y = r + 1))
    (hstep : ∀ x ∈ Y, ∀ y ∈ Y, G x y → l x = r + 1 → l y ≤ r + 2)
    (hbip : ∀ x ∈ Y, ∀ y ∈ Y, l x = r + 1 → l y = r + 1 → ¬ G x y)
    (hfar : ∃ y ∈ Y, r + 2 ≤ l y) (hout : ∃ x, ¬ (x ∈ Y ∧ r + 1 ≤ l x)) :
    δ ≤ (lv Y l r).card + (lv Y l (r + 2)).card ∧
    ((lv Y l r).card + (lv Y l (r + 2)).card = δ →
      Tight G (Y.filter fun y => r + 1 ≤ l y)ᶜ (Y.filter fun y => r + 2 ≤ l y)) := by
  set F := lv Y l (r + 1) with hF
  set P := lv Y l r with hP
  set Q := lv Y l (r + 2) with hQ
  set T := Y.filter (fun y => r + 2 ≤ l y) with hT
  set U := Y.filter (fun y => r + 1 ≤ l y) with hU
  have mU : ∀ x, x ∈ U ↔ x ∈ Y ∧ r + 1 ≤ l x := by intro x; simp [hU]
  have mT : ∀ x, x ∈ T ↔ x ∈ Y ∧ r + 2 ≤ l x := by intro x; simp [hT]
  have mF : ∀ x, x ∈ F ↔ x ∈ Y ∧ l x = r + 1 := by intro x; simp [hF, lv]
  have mP : ∀ x, x ∈ P ↔ x ∈ Y ∧ l x = r := by intro x; simp [hP, lv]
  have mQ : ∀ x, x ∈ Q ↔ x ∈ Y ∧ l x = r + 2 := by intro x; simp [hQ, lv]
  have hUFT : U = F ∪ T := by
    ext x; rw [mem_union, mU, mF, mT]
    constructor
    · rintro ⟨a, b⟩
      rcases Nat.lt_or_ge (l x) (r + 2) with c | c
      · left; exact ⟨a, by omega⟩
      · right; exact ⟨a, c⟩
    · rintro (⟨a, b⟩ | ⟨a, b⟩) <;> exact ⟨a, by omega⟩
  have hdFT : Disjoint F T := by
    rw [Finset.disjoint_left]; intro x hx hx'
    rw [mF] at hx; rw [mT] at hx'; omega
  have hCU : ∀ x ∈ Uᶜ, ∀ y ∈ U, G x y → x ∈ P ∧ y ∈ F := by
    intro x hx y hy hg
    rw [mem_compl, mU] at hx
    rw [mU] at hy
    rcases hin x y hg hy.1 hy.2 with h | h
    · exact absurd h hx
    · exact ⟨(mP x).2 ⟨h.1, h.2.1⟩, (mF y).2 ⟨hy.1, h.2.2⟩⟩
  have hFT : ∀ x ∈ F, ∀ y ∈ T, G x y → x ∈ F ∧ y ∈ Q := by
    intro x hx y hy hg
    refine ⟨hx, ?_⟩
    rw [mF] at hx; rw [mT] at hy; rw [mQ]
    have := hstep x hx.1 y hy.1 hg hx.2
    exact ⟨hy.1, by omega⟩
  have hne : U.Nonempty := by
    obtain ⟨y, hy, h⟩ := hfar
    exact ⟨y, (mU y).2 ⟨hy, by omega⟩⟩
  have hTne : T.Nonempty := by
    obtain ⟨y, hy, h⟩ := hfar
    exact ⟨y, (mT y).2 ⟨hy, h⟩⟩
  obtain ⟨x0, hx0⟩ := hout
  have hx0U : x0 ∉ U := by rw [mU]; exact hx0
  obtain ⟨p, hp, f, hf, hpf⟩ := hG.strong U hne (fun h => hx0U (h ▸ mem_univ _))
  have hpf' := hCU p (mem_compl.2 hp) f hf hpf
  have hTU : T ⊆ U := by rw [hUFT]; exact subset_union_right
  obtain ⟨u, hu, q, hq, huq⟩ := hG.strong T hTne (fun h => hx0U (hTU (h ▸ mem_univ _)))
  have huF : u ∈ F := by
    by_contra hc
    have : u ∉ U := by rw [hUFT, mem_union]; tauto
    have h1 := (hCU u (mem_compl.2 this) q (hTU hq) huq).2
    exact Finset.disjoint_left.1 hdFT h1 hq
  have hqQ := (hFT u huF q hq huq).2
  have hFF : ar G F F = 0 := by
    apply ar_eq_zero
    intro x hx y hy
    rw [mF] at hx hy
    exact hbip x hx.1 y hy.1 hx.2 hy.2
  have e1 : ar G F univ = ar G F F + ar G F T + ar G F Uᶜ := by
    rw [← ar_union_right _ _ _ _ hdFT, ← hUFT, ← ar_union_right _ _ _ _ disjoint_compl_right,
      Finset.union_compl]
  have e2 : ar G U Uᶜ = ar G F Uᶜ + ar G T Uᶜ := by
    conv_lhs => rw [show ar G U Uᶜ = ar G (F ∪ T) Uᶜ by rw [← hUFT]]
    exact ar_union_left _ _ _ _ hdFT
  have e3 := hG.balance U
  have e4 := ar_le G Uᶜ U P F hCU
  have e5 := ar_le G F T F Q hFT
  have e6 := hG.deg_sum F
  have hFpos : 0 < F.card := Finset.card_pos.2 ⟨f, hpf'.2⟩
  have key : δ * F.card + ar G T Uᶜ ≤ (P.card + Q.card) * F.card := by nlinarith
  refine ⟨?_, fun heq => ?_⟩
  · by_contra hc
    push Not at hc
    have := Nat.mul_lt_mul_of_pos_right hc hFpos
    omega
  · rw [heq] at key
    have z1 : ar G T Uᶜ = 0 := by omega
    have hexp : δ * F.card = P.card * F.card + F.card * Q.card := by rw [← heq]; ring
    have full1 := ar_full G Uᶜ U P F hCU (by omega)
    have full2 := ar_full G F T F Q hFT (by omega)
    have hsep : sep Uᶜ T = F := by
      ext x
      rw [mem_sep, mem_compl, not_not, hUFT, mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact h1
        · exact absurd h1 h2
      · intro h; exact ⟨Or.inl h, Finset.disjoint_left.1 hdFT h⟩
    have hPC : ∀ x ∈ P, x ∈ Uᶜ := by
      intro x hx; rw [mem_compl, mU]; rw [mP] at hx; omega
    have hQT : ∀ x ∈ Q, x ∈ T := by
      intro x hx; rw [mT]; rw [mQ] at hx; exact ⟨hx.1, by omega⟩
    have hPpos : 0 < P.card := Finset.card_pos.2 ⟨p, hpf'.1⟩
    have hQpos : 0 < Q.card := Finset.card_pos.2 ⟨q, hqQ⟩
    have hdeg : ∀ s ∈ F, ar G {s} univ = ar G {s} T + ar G {s} Uᶜ := by
      intro s hs
      have : ar G {s} F = 0 := by
        apply ar_eq_zero; intro x hx y hy
        rw [mem_singleton] at hx; subst hx
        exact ar_zero G F F hFF x hs y hy
      have h2 : ar G {s} univ = ar G {s} F + ar G {s} T + ar G {s} Uᶜ := by
        rw [← ar_union_right _ _ _ _ hdFT, ← hUFT, ← ar_union_right _ _ _ _ disjoint_compl_right,
          Finset.union_compl]
      omega
    have hdeg' : ∀ s ∈ F, ar G univ {s} = ar G T {s} + ar G Uᶜ {s} := by
      intro s hs
      have : ar G F {s} = 0 := by
        apply ar_eq_zero; intro x hx y hy
        rw [mem_singleton] at hy; subst hy
        exact ar_zero G F F hFF x hx y hs
      have h2 : ar G univ {s} = ar G F {s} + ar G T {s} + ar G Uᶜ {s} := by
        rw [← ar_union_left _ _ _ _ hdFT, ← hUFT, ← ar_union_left _ _ _ _ disjoint_compl_right,
          Finset.union_compl]
      omega
    refine ⟨?_, ⟨x0, mem_compl.2 hx0U⟩, hTne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.disjoint_left.2 fun x hx hx' => (mem_compl.1 hx) (hTU hx')
    · rw [hsep]; exact ⟨f, hpf'.2⟩
    · intro x hx y hy hg
      exact Finset.disjoint_left.1 hdFT (hCU x hx y (hTU hy) hg).2 hy
    · intro x hx y hy hg
      exact ar_zero G T Uᶜ z1 y hy x hx hg
    · rw [hsep]; intro x hx s hs s' hs' hg
      exact full1 x (hCU x hx s (hUFT ▸ mem_union_left _ hs) hg).1 s' hs'
    · rw [hsep]; intro y hy s hs s' hs' hg
      exact full2 s' hs' y (hFT s hs y hy hg).2
    · rw [hsep]; intro s hs
      exact ⟨p, hPC p hpf'.1, full1 p hpf'.1 s hs⟩
    · rw [hsep]; intro s hs
      exact ⟨q, hQT q hqQ, full2 s hs q hqQ⟩
    · rw [hsep]; intro s hs
      have h1 := hG.deg s
      rw [hdeg s hs] at h1
      have h2 : ar G {s} T ≤ ({s} : Finset V).card * Q.card := by
        apply ar_le; intro x hx y hy hg
        refine ⟨hx, ?_⟩
        rw [mem_singleton] at hx; subst hx
        exact (hFT x hs y hy hg).2
      rw [card_singleton, one_mul] at h2
      by_contra hc
      push Not at hc
      have : ar G {s} Uᶜ = 0 := by
        apply ar_eq_zero; intro x hx y hy
        rw [mem_singleton] at hx; subst hx
        exact hc y hy
      omega
    · rw [hsep]; intro s hs
      have h1 := hG.deg s
      rw [hG.eul, hdeg' s hs] at h1
      have h2 : ar G Uᶜ {s} ≤ P.card * ({s} : Finset V).card := by
        apply ar_le; intro x hx y hy hg
        refine ⟨?_, hy⟩
        rw [mem_singleton] at hy; subst hy
        exact (hCU x hx y (hUFT ▸ mem_union_left _ hs) hg).1
      rw [card_singleton, mul_one] at h2
      by_contra hc
      push Not at hc
      have : ar G T {s} = 0 := by
        apply ar_eq_zero; intro x hx y hy
        rw [mem_singleton] at hy; subst hy
        exact hc x hx
      omega
