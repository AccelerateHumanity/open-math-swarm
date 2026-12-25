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

lemma len_base (n : ℕ → ℕ) (c p q : ℕ) (h : ∀ r, p ≤ r → r < q → c ≤ n r + n (r + 2)) :
    c * (q - p) ≤ 2 * ∑ i ∈ Ico p (q + 2), n i := by
  have h1 : c * (q - p) ≤ ∑ r ∈ Ico p q, (n r + n (r + 2)) := by
    have := Finset.card_nsmul_le_sum (Ico p q) (fun r => n r + n (r + 2)) c
      (fun r hr => by rw [mem_Ico] at hr; exact h r hr.1 hr.2)
    simpa [mul_comm] using this
  have h2 : ∑ r ∈ Ico p q, n r ≤ ∑ i ∈ Ico p (q + 2), n i :=
    Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico le_rfl (by omega))
  have h3 : ∑ r ∈ Ico p q, n (r + 2) ≤ ∑ i ∈ Ico p (q + 2), n i := by
    rw [Finset.sum_Ico_add' n p q 2]
    exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico (by omega) le_rfl)
  rw [Finset.sum_add_distrib] at h1
  omega

lemma sum_split (n : ℕ → ℕ) (p q s : ℕ) (h1 : p ≤ q) (h2 : q ≤ s) :
    ∑ i ∈ Ico p q, n i + ∑ i ∈ Ico q s, n i = ∑ i ∈ Ico p s, n i :=
  Finset.sum_Ico_consecutive n h1 h2

lemma len_arith (δ : ℕ) (hδ : 3 ≤ δ) (m1 m2 m a x y L : ℕ) (hx : (δ + 1) * x ≤ 2 * m1)
    (hy : δ * y ≤ 2 * m2) (hm : m1 + m2 ≤ m) (ha : m2 ≤ a) (hL : L ≤ x + y + 3) :
    3 * (δ + 1) * L ≤ 6 * m + 2 * min a m + 9 * (δ + 1) := by
  have h1 : 3 * (δ + 1) * y ≤ 4 * (δ * y) := by nlinarith
  have h2 : 3 * (δ + 1) * L ≤ 3 * (δ + 1) * (x + y + 3) := Nat.mul_le_mul_left _ hL
  have h3 : m2 ≤ min a m := le_min ha (by omega)
  nlinarith

lemma len_late (δ : ℕ) (hδ : 3 ≤ δ) (n : ℕ → ℕ) (lo hi a m : ℕ)
    (h1 : ∀ r, lo ≤ r → r < hi → δ ≤ n r + n (r + 2))
    (h2 : ∀ r, lo ≤ r → r < hi → n r + n (r + 2) = δ → ∑ i ∈ Ico (r + 2) (hi + 1), n i ≤ a)
    (hm : ∑ i ∈ Ico lo (hi + 2), n i ≤ m) :
    3 * (δ + 1) * (hi - lo) ≤ 6 * m + 2 * min a m + 9 * (δ + 1) := by
  by_cases hT : ∃ r, lo ≤ r ∧ r < hi ∧ n r + n (r + 2) = δ
  · have hs := Nat.find_spec hT
    have hmin := fun k => @Nat.find_min _ _ hT k
    set r1 := Nat.find hT
    have b1 := len_base n (δ + 1) lo r1 (fun r hr hr' => by
      have := h1 r hr (by omega)
      have h3 := hmin r hr'
      by_contra hc
      exact h3 ⟨hr, by omega, by omega⟩)
    have b2 := len_base n δ (r1 + 2) (hi - 1) (fun r hr hr' => h1 r (by omega) (by omega))
    have b3 := h2 r1 hs.1 hs.2.1 hs.2.2
    have e : hi - 1 + 2 = hi + 1 := by omega
    rw [e] at b2
    have b4 := sum_split n lo (r1 + 2) (hi + 1) (by omega) (by omega)
    have b5 : ∑ i ∈ Ico lo (hi + 1), n i ≤ ∑ i ∈ Ico lo (hi + 2), n i :=
      Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico le_rfl (by omega))
    exact len_arith δ hδ _ _ m a _ _ _ b1 b2 (by omega) b3 (by omega)
  · have b1 := len_base n (δ + 1) lo hi (fun r hr hr' => by
      have := h1 r hr hr'
      by_contra hc
      exact hT ⟨r, hr, hr', by omega⟩)
    exact len_arith δ hδ _ 0 m a _ 0 _ b1 (by simp) (by omega) (by omega) (by omega)

lemma len_early (δ : ℕ) (hδ : 3 ≤ δ) (n : ℕ → ℕ) (hi a m : ℕ)
    (h1 : ∀ r, r < hi → δ ≤ n r + n (r + 2))
    (h2 : ∀ r, r < hi → n r + n (r + 2) = δ → ∑ i ∈ Ico 0 (r + 1), n i ≤ a)
    (hm : ∑ i ∈ Ico 0 (hi + 2), n i ≤ m) :
    3 * (δ + 1) * hi ≤ 6 * m + 2 * min a m + 9 * (δ + 1) := by
  by_cases hT : ∃ r, r < hi ∧ n r + n (r + 2) = δ
  · obtain ⟨r0, hr0⟩ := hT
    let P := fun r => r < hi ∧ n r + n (r + 2) = δ
    have hs : P (Nat.findGreatest P hi) := Nat.findGreatest_spec (P := P) (le_of_lt hr0.1) hr0
    have hmax : ∀ k, Nat.findGreatest P hi < k → k ≤ hi → ¬ P k :=
      fun k h h' => Nat.findGreatest_is_greatest h h'
    set r1 := Nat.findGreatest P hi
    have b1 := len_base n (δ + 1) (r1 + 1) hi (fun r hr hr' => by
      have := h1 r (by omega)
      have h3 := hmax r (by omega) (by omega)
      by_contra hc
      exact h3 ⟨hr', by omega⟩)
    have hs1 : r1 < hi := hs.1
    have b2 := len_base n δ 0 (r1 - 1) (fun r hr hr' => h1 r (by omega))
    have b3 := h2 r1 hs.1 hs.2
    have b6 : ∑ i ∈ Ico 0 (r1 - 1 + 2), n i ≤ ∑ i ∈ Ico 0 (r1 + 1), n i ∨ r1 = 0 := by
      by_cases h0 : r1 = 0
      · right; exact h0
      · left; rw [show r1 - 1 + 2 = r1 + 1 by omega]
    have b4 := sum_split n 0 (r1 + 1) (hi + 2) (by omega) (by omega)
    have b7 : δ * (r1 - 1) ≤ 2 * ∑ i ∈ Ico 0 (r1 + 1), n i := by
      rcases b6 with h | h
      · simp only [Nat.sub_zero] at b2; omega
      · rw [h]; simp
    exact len_arith δ hδ _ _ m a _ _ _ b1 b7 (by omega) b3 (by omega)
  · have b1 := len_base n (δ + 1) 0 hi (fun r hr hr' => by
      have := h1 r hr'
      by_contra hc
      exact hT ⟨r, hr', by omega⟩)
    exact len_arith δ hδ _ 0 m a _ 0 _ b1 (by simp) (by omega) (by omega) (by omega)

lemma sum_lv (Y : Finset V) (l : V → ℕ) (p q : ℕ) :
    ∑ i ∈ Ico p q, (lv Y l i).card = (Y.filter fun y => p ≤ l y ∧ l y < q).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := l) (t := Ico p q)]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [mem_Ico] at hi
    congr 1
    ext x
    simp only [lv, mem_filter]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨⟨a, hi⟩, rfl⟩
    · rintro ⟨⟨a, _⟩, b⟩; exact ⟨a, b⟩
  · intro x hx
    simp only [coe_filter, Set.mem_setOf_eq] at hx
    simp only [coe_Ico, Set.mem_Ico]
    exact hx.2

/-- abstract properties of the distance function -/
structure IsDist (G : V → V → Prop) (d : V → V → ℕ) (c : V → Prop) : Prop where
  self : ∀ w, d w w = 0
  zero : ∀ w x, d w x = 0 → w = x
  step : ∀ w u v, G u v → d w v ≤ d w u + 1
  stepL : ∀ x y s, G x y → d x s ≤ d y s + 1
  pred : ∀ w v r, d w v = r + 1 → ∃ u, G u v ∧ d w u = r
  par : ∀ w x, (Even (d w x) ↔ (c w ↔ c x))
  col : ∀ x y, G x y → (c x ↔ ¬ c y)

/-- distance to the set `S` -/
noncomputable def dS (d : V → V → ℕ) (S : Finset V) (x : V) : ℕ := sInf {k | ∃ s ∈ S, d x s = k}

lemma dS_mem (d : V → V → ℕ) {S : Finset V} (hS : S.Nonempty) (x : V) :
    ∃ s ∈ S, d x s = dS d S x := by
  obtain ⟨s, hs⟩ := hS
  exact Nat.sInf_mem (s := {k | ∃ s ∈ S, d x s = k}) ⟨d x s, s, hs, rfl⟩

lemma dS_le (d : V → V → ℕ) {S : Finset V} {s : V} (hs : s ∈ S) (x : V) : dS d S x ≤ d x s :=
  Nat.sInf_le ⟨s, hs, rfl⟩

/-- a tight cut in one of the two directions -/
def Cut (G : V → V → Prop) (X Y : Finset V) : Prop := Tight G X Y ∨ Tight G Y X

/-- every tight cut with one side inside `Y` and `Yᶜ` in the other side has small first side -/
def Hs (G : V → V → Prop) (Y : Finset V) (a : ℕ) : Prop :=
  ∀ X' Y' : Finset V, Cut G X' Y' → Y' ⊆ Y → Yᶜ ⊆ X' → Y'.card ≤ a

lemma Cut.symm {G : V → V → Prop} {X Y : Finset V} (h : Cut G X Y) : Cut G Y X := Or.symm h

lemma Cut.neS {G : V → V → Prop} {X Y : Finset V} (h : Cut G X Y) : (sep X Y).Nonempty := by
  rcases h with h | h
  · exact h.neS
  · rw [sep_comm]; exact h.neS

lemma Cut.no {G : V → V → Prop} {X Y : Finset V} (h : Cut G X Y) :
    ∀ x ∈ X, ∀ y ∈ Y, ¬ G x y ∧ ¬ G y x := by
  intro x hx y hy
  rcases h with h | h
  · exact ⟨h.noXY x hx y hy, h.noYX x hx y hy⟩
  · exact ⟨h.noYX y hy x hx, h.noXY y hy x hx⟩

lemma Cut.disj {G : V → V → Prop} {X Y : Finset V} (h : Cut G X Y) : Disjoint X Y := by
  rcases h with h | h
  · exact h.disj
  · exact h.disj.symm

lemma par_level {G : V → V → Prop} {d : V → V → ℕ} {c : V → Prop} (hd : IsDist G d c)
    {w x y : V} (h : d w x = d w y) : ¬ G x y := by
  intro hg
  have h1 := hd.par w x
  have h2 := hd.par w y
  have h3 := hd.col x y hg
  rw [h] at h1
  tauto

variable {G : V → V → Prop} {δ : ℕ} {d : V → V → ℕ} {c : V → Prop}

/-- levels inside `Y` after the last entrance into `Y` -/
lemma late (hG : Good G δ) (hδ : 3 ≤ δ) (hd : IsDist G d c) {Y : Finset V} {a b : ℕ}
    (hY : Hs G Y a) (hne : Yᶜ.Nonempty) (w z : V) (hz : z ∈ Y)
    (hb : ∀ x y, G x y → y ∈ Y → x ∉ Y → d w y ≤ b) :
    3 * (δ + 1) * (d w z) ≤ 3 * (δ + 1) * b
      + 6 * (Y.filter fun y => b ≤ d w y).card
      + 2 * min a (Y.filter fun y => b ≤ d w y).card + 12 * (δ + 1) := by
  obtain ⟨o, ho⟩ := hne
  rw [mem_compl] at ho
  have L : ∀ r, b ≤ r → r < d w z - 1 → _ := fun r hr hr' =>
    level hG Y (d w) r
      (fun x y hg hy hl => by
        by_cases hx : x ∈ Y
        · have := hd.step w x y hg
          rcases Nat.lt_or_ge (d w x) (r + 1) with h | h
          · right; exact ⟨hx, by omega, by omega⟩
          · left; exact ⟨hx, h⟩
        · have := hb x y hg hy hx
          omega)
      (fun x _ y _ hg hl => by have := hd.step w x y hg; omega)
      (fun x _ y _ h1 h2 => par_level hd (h1.trans h2.symm))
      ⟨z, hz, by omega⟩ ⟨o, fun h => ho h.1⟩
  have := len_late δ hδ (fun i => (lv Y (d w) i).card) b (d w z - 1) a
    (Y.filter fun y => b ≤ d w y).card (fun r h h' => (L r h h').1)
    (fun r h h' he => by
      have ht := (L r h h').2 he
      have h3 := hY _ _ (Or.inl ht) (Finset.filter_subset _ _) (by
        intro x hx
        rw [mem_compl] at hx ⊢
        exact fun h => hx (Finset.mem_filter.1 h).1)
      rw [sum_lv]
      refine le_trans (Finset.card_le_card ?_) h3
      intro x hx
      rw [mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.1⟩)
    (by
      rw [sum_lv]
      apply Finset.card_le_card
      intro x hx
      rw [mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.1⟩)
  have h5 : d w z ≤ b + (d w z - 1 - b) + 1 := by omega
  have h6 := Nat.mul_le_mul_left (3 * (δ + 1)) h5
  nlinarith

/-- levels of `Y` before the entrance set of `S` is reached, for a tight cut directed `Y → X` -/
lemma mid (hG : Good G δ) (hd : IsDist G d c) {X Y : Finset V} (hT : Tight G Y X) (w : V)
    (r p : ℕ) (hr : dS d (sep Y X) w + 1 ≤ r) (hrp : r + 2 ≤ p)
    (hp : ∀ y ∈ Y, ∀ s ∈ sep Y X, G y s → p ≤ d w y) :
    δ + 1 ≤ (lv Y (d w) r).card + (lv Y (d w) (r + 2)).card := by
  set S := sep Y X with hS
  set P := lv Y (d w) r with hP
  set F := lv Y (d w) (r + 1) with hF
  set Q := lv Y (d w) (r + 2) with hQ
  set W := Y.filter (fun y => d w y < r + 1) with hW
  set T := Y.filter (fun y => r + 2 ≤ d w y) with hTt
  have mW : ∀ x, x ∈ W ↔ x ∈ Y ∧ d w x < r + 1 := by intro x; simp [hW]
  have mT : ∀ x, x ∈ T ↔ x ∈ Y ∧ r + 2 ≤ d w x := by intro x; simp [hTt]
  have mF : ∀ x, x ∈ F ↔ x ∈ Y ∧ d w x = r + 1 := by intro x; simp [hF, lv]
  have mP : ∀ x, x ∈ P ↔ x ∈ Y ∧ d w x = r := by intro x; simp [hP, lv]
  have mQ : ∀ x, x ∈ Q ↔ x ∈ Y ∧ d w x = r + 2 := by intro x; simp [hQ, lv]
  have dFT : Disjoint F T := by
    rw [Finset.disjoint_left]; intro x h h'; rw [mF] at h; rw [mT] at h'; omega
  have dWU : Disjoint W (F ∪ T) := by
    rw [Finset.disjoint_left]; intro x h h'
    rw [mW] at h; rw [mem_union, mF, mT] at h'; omega
  have hYu : Y = W ∪ (F ∪ T) := by
    ext x; rw [mem_union, mem_union, mW, mF, mT]
    constructor
    · intro h
      rcases Nat.lt_trichotomy (d w x) (r + 1) with h' | h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr (Or.inl ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h, h'⟩)
    · tauto
  have dSX : Disjoint S X := by
    rw [Finset.disjoint_left]; intro x h h'; exact (mem_sep.1 h).2 h'
  have hYc : Yᶜ = S ∪ X := by
    ext x; rw [mem_compl, mem_union, hS, mem_sep]
    have := fun h => Finset.disjoint_left.1 hT.disj (a := x) h
    tauto
  have hUc : (F ∪ T)ᶜ = W ∪ (S ∪ X) := by
    ext x
    rw [mem_compl, mem_union (s := W), ← hYc, mem_compl]
    have h1 : x ∈ Y ↔ x ∈ W ∨ x ∈ F ∪ T := by conv_lhs => rw [hYu, mem_union]
    have h2 := fun h => Finset.disjoint_left.1 dWU (a := x) h
    tauto
  have dWSX : Disjoint W (S ∪ X) := by
    rw [← hYc, Finset.disjoint_left]; intro x h h'
    exact (mem_compl.1 h') ((mW x).1 h).1
  -- balance of Y
  have b1 := hG.balance Y
  rw [hYc, ar_union_right _ _ _ _ dSX, ar_union_left _ _ _ _ dSX,
    ar_eq_zero G Y X hT.noXY, ar_eq_zero G X Y (fun x hx y hy => hT.noYX y hy x hx)] at b1
  -- balance of U
  have b2 := hG.balance (F ∪ T)
  rw [hUc, ar_union_left G W _ _ dWSX, ar_union_left G S X _ dSX,
    ar_union_left G F T _ dFT] at b2
  have z1 : ar G X (F ∪ T) = 0 := ar_eq_zero _ _ _ fun x hx y hy =>
    hT.noYX y (by rw [hYu]; exact mem_union_right _ hy) x hx
  have s1 : ar G Y S = ar G W S + (ar G F S + ar G T S) := by
    conv_lhs => rw [hYu]
    rw [ar_union_left _ _ _ _ dWU, ar_union_left _ _ _ _ dFT]
  have z2 : ar G W S = 0 := ar_eq_zero _ _ _ fun x hx y hy hg => by
    rw [mW] at hx; have := hp x hx.1 y hy hg; omega
  have z3 : ar G F S = 0 := ar_eq_zero _ _ _ fun x hx y hy hg => by
    rw [mF] at hx; have := hp x hx.1 y hy hg; omega
  have s2 : ar G S Y = ar G S W + ar G S (F ∪ T) := by
    conv_lhs => rw [hYu]
    rw [ar_union_right _ _ _ _ dWU]
  have s3 : ar G T (W ∪ (S ∪ X)) = ar G T W + (ar G T S + ar G T X) := by
    rw [ar_union_right _ _ _ _ dWSX, ar_union_right _ _ _ _ dSX]
  have p1 : 1 ≤ ar G S W := by
    obtain ⟨s, hs, hs'⟩ := dS_mem d (S := S) hT.neS w
    obtain ⟨y, hy, hg⟩ := hT.outX s hs
    refine ar_pos G S W hs ((mW y).2 ⟨hy, ?_⟩) hg
    have := hd.step w s y hg
    omega
  have l1 : ar G W (F ∪ T) ≤ P.card * F.card := by
    apply ar_le
    intro x hx y hy hg
    have h1 := hd.step w x y hg
    rw [mW] at hx
    rw [mem_union, mF, mT] at hy
    rw [mP, mF]
    rcases hy with hy | hy
    · exact ⟨⟨hx.1, by omega⟩, hy⟩
    · omega
  have l2 : ar G F T ≤ F.card * Q.card := by
    apply ar_le
    intro x hx y hy hg
    have h1 := hd.step w x y hg
    refine ⟨hx, ?_⟩
    rw [mF] at hx; rw [mT] at hy; rw [mQ]
    exact ⟨hy.1, by omega⟩
  have z4 : ar G F F = 0 := ar_eq_zero _ _ _ fun x hx y hy => by
    rw [mF] at hx hy; exact par_level hd (hx.2.trans hy.2.symm)
  have e1 : ar G F univ = ar G F F + ar G F T + ar G F (W ∪ (S ∪ X)) := by
    rw [← hUc, ← ar_union_right _ _ _ _ dFT, ← ar_union_right _ _ _ _ disjoint_compl_right,
      Finset.union_compl]
  have e6 := hG.deg_sum F
  have key : δ * F.card + 1 ≤ (P.card + Q.card) * F.card := by nlinarith
  by_contra hc
  have : P.card + Q.card ≤ δ := by omega
  have := Nat.mul_le_mul_right F.card this
  omega

/-- crossing a tight cut -/
lemma cross (hG : Good G δ) (hδ : 3 ≤ δ) (hd : IsDist G d c) {X Y : Finset V} {a : ℕ}
    (hC : Cut G X Y) (hY : Hs G Y a) (w z : V) (hz : z ∈ Y) :
    3 * (δ + 1) * d w z ≤ 3 * (δ + 1) * dS d (sep X Y) w + 6 * Y.card + 2 * a
      + 30 * (δ + 1) := by
  obtain ⟨s0, hs0, hs0'⟩ := dS_mem d hC.neS w
  have hne : Yᶜ.Nonempty := ⟨s0, mem_compl.2 (mem_sep.1 hs0).2⟩
  have hxS : ∀ x y, G x y → y ∈ Y → x ∉ Y → x ∈ sep X Y := by
    intro x y hg hy hx
    rw [mem_sep]
    exact ⟨fun h => (hC.no x h y hy).1 hg, hx⟩
  rcases hC with hT | hT
  · have := late hG hδ hd hY hne w z hz (b := dS d (sep X Y) w + 1) (by
      intro x y hg hy hx
      have h1 := hT.cY y hy x (hxS x y hg hy hx) s0 hs0 hg
      have := hd.step w s0 y h1
      omega)
    have h2 : (Y.filter fun y => dS d (sep X Y) w + 1 ≤ d w y).card ≤ Y.card :=
      Finset.card_filter_le _ _
    have h3 := min_le_left a (Y.filter fun y => dS d (sep X Y) w + 1 ≤ d w y).card
    nlinarith
  · have hsc := sep_comm X Y
    rw [hsc] at hs0 hs0' hxS ⊢
    have hex : ∃ k, ∃ y ∈ Y, ∃ s ∈ sep Y X, G y s ∧ d w y = k := by
      obtain ⟨y, hy, hg⟩ := hT.inX s0 hs0
      exact ⟨_, y, hy, s0, hs0, hg, rfl⟩
    obtain ⟨y0, hy0, s1, hs1, hg0, hp0⟩ := Nat.find_spec hex
    have hmin : ∀ y ∈ Y, ∀ s ∈ sep Y X, G y s → Nat.find hex ≤ d w y := fun y hy s hs hg =>
      Nat.find_min' hex ⟨y, hy, s, hs, hg, rfl⟩
    set p := Nat.find hex
    set h := dS d (sep Y X) w
    have h1 := late hG hδ hd hY hne w z hz (b := p + 2) (by
      intro x y hg hy hx
      have h1 := hT.cX y0 hy0 s1 hs1 x (hxS x y hg hy hx) hg0
      have h2 := hd.step w y0 x h1
      have h3 := hd.step w x y hg
      omega)
    have h2 := len_base (fun i => (lv Y (d w) i).card) (δ + 1) (h + 1) (p - 1) (fun r hr hr' =>
      mid hG hd hT w r p hr (by omega) hmin)
    rw [sum_lv] at h2
    have h3 : (Y.filter fun y => h + 1 ≤ d w y ∧ d w y < p - 1 + 2).card
        + (Y.filter fun y => p + 2 ≤ d w y).card ≤ Y.card := by
      rw [← Finset.card_union_of_disjoint]
      · apply Finset.card_le_card
        intro x hx
        rw [mem_union, mem_filter, mem_filter] at hx
        tauto
      · rw [Finset.disjoint_left]; intro x hx hx'
        rw [mem_filter] at hx hx'
        omega
    have h4 := min_le_left a (Y.filter fun y => p + 2 ≤ d w y).card
    have h5 : p ≤ h + (p - 1 - (h + 1)) + 2 := by omega
    have h6 := Nat.mul_le_mul_left (3 * (δ + 1)) h5
    nlinarith

/-- staying on one side of a tight cut -/
lemma stay (hG : Good G δ) (hδ : 3 ≤ δ) (hd : IsDist G d c) {X Y : Finset V} {a : ℕ}
    (hC : Cut G X Y) (hY : Hs G Y a) (w z : V) (hw : w ∈ Y) (hz : z ∈ Y) :
    3 * (δ + 1) * d w z ≤ 6 * Y.card + 2 * min (2 * a) Y.card + 40 * (δ + 1) := by
  obtain ⟨s0, hs0, hs0'⟩ := dS_mem d hC.neS w
  have hle : ∀ s ∈ sep X Y, dS d (sep X Y) w ≤ d w s := fun s hs => dS_le d hs w
  set ρ := dS d (sep X Y) w with hρ
  have hne : Yᶜ.Nonempty := ⟨s0, mem_compl.2 (mem_sep.1 hs0).2⟩
  have hin : ∀ k x, d w x = k → k < ρ → x ∈ Y := by
    intro k
    induction k with
    | zero => intro x hx _; exact hd.zero w x hx ▸ hw
    | succ k ih =>
      intro x hx hk
      obtain ⟨u, hg, hu⟩ := hd.pred w x k hx
      have huY := ih u hu (by omega)
      by_contra hc
      have hxX : x ∉ X := fun h => (hC.no x h u huY).2 hg
      have := hle x (mem_sep.2 ⟨hxX, hc⟩)
      omega
  have hρ0 : 0 < ρ := by
    by_contra h
    have := hd.zero w s0 (by omega)
    exact (mem_sep.1 hs0).2 (this ▸ hw)
  have hbd : ∀ x y, G x y → y ∈ Y → x ∉ Y → d w y ≤ ρ + 1 := by
    intro x y hg hy hx
    have hxS : x ∈ sep X Y := mem_sep.2 ⟨fun h => (hC.no x h y hy).1 hg, hx⟩
    rcases hC with hT | hT
    · have h1 := hT.cY y hy x hxS s0 hs0 hg
      have := hd.step w s0 y h1
      omega
    · obtain ⟨u, hg', hu⟩ := hd.pred w s0 (ρ - 1) (by omega)
      have huY := hin _ u hu (by omega)
      rw [sep_comm] at hxS hs0
      have h1 := hT.cX u huY s0 hs0 x hxS hg'
      have h2 := hd.step w u x h1
      have h3 := hd.step w x y hg
      omega
  have h1 := late hG hδ hd hY hne w z hz hbd
  have L : ∀ r, r < ρ - 2 → _ := fun r hr =>
    level hG univ (d w) r
      (fun x y hg _ hl => by
        have := hd.step w x y hg
        rcases Nat.lt_or_ge (d w x) (r + 1) with h | h
        · right; exact ⟨mem_univ _, by omega, by omega⟩
        · left; exact ⟨mem_univ _, h⟩)
      (fun x _ y _ hg hl => by have := hd.step w x y hg; omega)
      (fun x _ y _ h1 h2 => par_level hd (h1.trans h2.symm))
      ⟨s0, mem_univ _, by omega⟩ ⟨w, fun h => by have := hd.self w; omega⟩
  have hsub : (univ.filter fun y => 0 ≤ d w y ∧ d w y < ρ) ⊆ Y := by
    intro x hx
    rw [mem_filter] at hx
    exact hin _ x rfl hx.2.2
  have h2 := len_early δ hδ (fun i => (lv univ (d w) i).card) (ρ - 2) a
    ((univ.filter fun y => 0 ≤ d w y ∧ d w y < ρ).card + if ρ < 2 then Y.card else 0)
    (fun r h => (L r h).1)
    (fun r h he => by
      have ht := (L r h).2 he
      have h3 := hY _ _ (Or.inr ht) (by
          intro x hx
          rw [mem_compl, mem_filter] at hx
          refine hin _ x rfl ?_
          by_contra hc
          exact hx ⟨mem_univ _, by omega⟩) (by
        intro x hx
        rw [mem_compl] at hx
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        by_contra hc
        exact hx (hin _ x rfl (by omega)))
      rw [sum_lv]
      refine le_trans (Finset.card_le_card ?_) h3
      intro x hx
      rw [mem_compl, mem_filter]
      rw [mem_filter] at hx
      omega)
    (by
      rw [sum_lv]
      split_ifs with h
      · sorry
      · rw [show ρ - 2 + 2 = ρ by omega]; omega)
  sorry
end Core
end Swarm
