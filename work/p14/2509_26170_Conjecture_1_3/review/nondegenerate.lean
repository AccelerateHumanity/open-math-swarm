import Mathlib

namespace Swarm

/-- A graph on the vertex set `V`: undirected, without multiple edges, loops allowed. -/
@[ext] structure LGraph (V : Type) where
  /-- adjacency; `Adj v v` means that `v` carries a loop -/
  Adj : V → V → Prop
  symm : ∀ u v, Adj u v → Adj v u

namespace LGraph

variable {V W : Type}

/-- The direct product `Γ × Σ`: `(u, i) ~ (v, j)` iff `u ~ v` and `i ~ j`. -/
def prod (G : LGraph V) (H : LGraph W) : LGraph (V × W) where
  Adj x y := G.Adj x.1 y.1 ∧ H.Adj x.2 y.2
  symm _ _ h := ⟨G.symm _ _ h.1, H.symm _ _ h.2⟩

/-- Graph isomorphisms: bijections of the vertex sets preserving adjacency and non-adjacency. -/
structure Iso (G : LGraph V) (H : LGraph W) where
  /-- the underlying bijection -/
  toEquiv : V ≃ W
  adj_iff : ∀ u v, G.Adj u v ↔ H.Adj (toEquiv u) (toEquiv v)

/-- Automorphisms of a graph. -/
abbrev Aut (G : LGraph V) := Iso G G

/-- The complete graph `K₂` (two vertices, one edge, no loops). -/
def K2 : LGraph Bool where
  Adj a b := a ≠ b
  symm _ _ h := h.symm

/-- The pair `(Γ, Σ)` is stable: `Aut(Γ × Σ) = Aut(Γ) × Aut(Σ)`, that is, every automorphism of
the direct product acts componentwise by an automorphism of `Γ` and an automorphism of `Σ`. -/
def StablePair (G : LGraph V) (H : LGraph W) : Prop :=
  ∀ t : Aut (G.prod H), ∃ (s : Aut G) (r : Aut H),
    ∀ u i, t.toEquiv (u, i) = (s.toEquiv u, r.toEquiv i)

/-- The graph `Γ` is stable: the pair `(Γ, K₂)` is stable. -/
def Stable (G : LGraph V) : Prop := StablePair G K2

/-- No vertex carries a loop. -/
def Loopless (G : LGraph V) : Prop := ∀ v, ¬ G.Adj v v

/-- No two distinct vertices have the same neighbourhood. -/
def TwinFree (G : LGraph V) : Prop := ∀ u v, (∀ w, G.Adj u w ↔ G.Adj v w) → u = v

/-- Connected: nonempty, and any two vertices are joined by a walk. -/
def Connected (G : LGraph V) : Prop :=
  Nonempty V ∧ ∀ u v, Relation.ReflTransGen G.Adj u v

/-- Bipartite: there is a 2-colouring in which adjacent vertices get different colours. -/
def Bipartite (G : LGraph V) : Prop := ∃ c : V → Bool, ∀ u v, G.Adj u v → c u ≠ c v

/-- `Γ` and `Σ` are coprime for the direct product: there is no finite graph `Δ` (loops allowed)
of order greater than 1 with `Γ ≅ Γ' × Δ` and `Σ ≅ Σ' × Δ` for some graphs `Γ'`, `Σ'`. -/
def Coprime (G : LGraph V) (H : LGraph W) : Prop :=
  ¬ ∃ (D A B : Type) (_ : Finite D) (_ : Finite A) (_ : Finite B)
      (X : LGraph D) (G' : LGraph A) (H' : LGraph B),
      1 < Nat.card D ∧ Nonempty (Iso G (G'.prod X)) ∧ Nonempty (Iso H (H'.prod X))

/-- The pair `(Γ, Σ)` is nontrivial: `Γ` and `Σ` are coprime connected twin-free graphs and
exactly one of them is bipartite. -/
def NontrivialPair (G : LGraph V) (H : LGraph W) : Prop :=
  Coprime G H ∧ G.Connected ∧ H.Connected ∧ G.TwinFree ∧ H.TwinFree ∧
    ((G.Bipartite ∧ ¬ H.Bipartite) ∨ (H.Bipartite ∧ ¬ G.Bipartite))

end LGraph

open LGraph

/-- Conjecture 1.3 of X. Wang, Y.-L. Qin, B. Xia, "The existence of unexpected automorphisms in
direct product graphs" (arXiv:2509.26170): let `(Γ, Σ)` be a nontrivial graph pair without loops,
where `Σ` is bipartite. Then `(Γ, Σ)` is stable if and only if `Γ` is stable.
(All graphs are finite.) -/
def Statement : Prop :=
  ∀ (V W : Type) [Finite V] [Finite W] (G : LGraph V) (H : LGraph W),
    NontrivialPair G H → G.Loopless → H.Loopless → H.Bipartite →
      (StablePair G H ↔ G.Stable)

/-! ### The counterexample -/

/-- Vertices of the counterexample `Γ = Δ × K₃`. -/
abbrev VG := (Bool × Bool) × Fin 3

/-- `Γ = Δ × K₃`, where `Δ` has vertex set `{0,1}²` and `(a,b) ~ (c,d)` iff
`(a,d) ≠ (0,0)` and `(c,b) ≠ (0,0)`. -/
def Gam : LGraph VG where
  Adj x y := ((x.1.1 || y.1.2) = true ∧ (y.1.1 || x.1.2) = true) ∧ x.2 ≠ y.2
  symm _ _ h := ⟨⟨h.1.2, h.1.1⟩, h.2.symm⟩

/-- The path `P₄` on `0 - 1 - 2 - 3`. -/
def P4 : LGraph (Fin 4) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm _ _ h := h.symm

instance : DecidableRel Gam.Adj := fun x y => by unfold Gam; infer_instance
instance : DecidableRel P4.Adj := fun x y => by unfold P4; infer_instance

/-- `P₄ = K₂ × L`: the `L`-coordinate. -/
def ell (i : Fin 4) : Bool := i = 1 || i = 2
/-- `P₄ = K₂ × L`: the `K₂`-coordinate. -/
def side (i : Fin 4) : Bool := i = 1 || i = 3
/-- The vertex of `P₄` with given coordinates. -/
def mk4 : Bool → Bool → Fin 4
  | false, false => 0
  | true, true => 1
  | false, true => 2
  | true, false => 3

/-- The unexpected automorphism of `Γ × P₄`: on one side of `P₄` exchange the first coordinate of
`Δ` with the `L`-coordinate of `P₄`, on the other side exchange the second one. -/
def tw (x : VG × Fin 4) : VG × Fin 4 :=
  if side x.2 then (((x.1.1.1, ell x.2), x.1.2), mk4 true x.1.1.2)
  else (((ell x.2, x.1.1.2), x.1.2), mk4 false x.1.1.1)

lemma tw_tw : ∀ x, tw (tw x) = x := by decide +kernel

lemma tw_adj : ∀ x y : VG × Fin 4,
    (Gam.Adj x.1 y.1 ∧ P4.Adj x.2 y.2) ↔
      (Gam.Adj (tw x).1 (tw y).1 ∧ P4.Adj (tw x).2 (tw y).2) := by decide +kernel

/-- `tw` as an automorphism. -/
def twAut : Aut (Gam.prod P4) where
  toEquiv := ⟨tw, tw, tw_tw, tw_tw⟩
  adj_iff := tw_adj

lemma not_stablePair : ¬ StablePair Gam P4 := by
  intro h
  obtain ⟨s, r, h⟩ := h twAut
  have h0 : tw (((false, false), 0), 0) = _ := h ((false, false), 0) 0
  have h2 : tw (((false, false), 0), 2) = _ := h ((false, false), 0) 2
  have e := (congrArg Prod.fst h0).trans (congrArg Prod.fst h2).symm
  revert e; decide

/-! ### Stability of `Γ` -/

lemma deg_eq (f g : VG → VG) (hg : Function.Bijective g)
    (h : ∀ u v, Gam.Adj u v ↔ Gam.Adj (f u) (g v)) (u : VG) :
    (Finset.univ.filter fun v => Gam.Adj u v).card =
      (Finset.univ.filter fun v => Gam.Adj (f u) v).card := by
  apply Finset.card_bij (fun v _ => g v)
  · intro a ha; simpa [← h] using ha
  · intro a _ b _ hab; exact hg.1 hab
  · intro b hb
    obtain ⟨a, rfl⟩ := hg.2 b
    exact ⟨a, by simpa [← h] using hb, rfl⟩

lemma deg_top : ∀ (k : Fin 3) (v : VG),
    (Finset.univ.filter fun w => Gam.Adj ((true, true), k) w).card =
      (Finset.univ.filter fun w => Gam.Adj v w).card → v.1 = (true, true) := by decide +kernel
lemma deg_bot : ∀ (k : Fin 3) (v : VG),
    (Finset.univ.filter fun w => Gam.Adj ((false, false), k) w).card =
      (Finset.univ.filter fun w => Gam.Adj v w).card → v.1 = (false, false) := by decide +kernel
lemma deg_mid1 : ∀ (k : Fin 3) (v : VG),
    (Finset.univ.filter fun w => Gam.Adj ((false, true), k) w).card =
      (Finset.univ.filter fun w => Gam.Adj v w).card → v.1.1 ≠ v.1.2 := by decide +kernel
lemma deg_mid2 : ∀ (k : Fin 3) (v : VG),
    (Finset.univ.filter fun w => Gam.Adj ((true, false), k) w).card =
      (Finset.univ.filter fun w => Gam.Adj v w).card → v.1.1 ≠ v.1.2 := by decide +kernel

lemma top_adj : ∀ u v : VG, u.1 = (true, true) → v.1 = (true, true) → ¬ Gam.Adj u v → u = v := by
  decide +kernel
lemma mid_adj : ∀ u v : VG, u.1.1 ≠ u.1.2 → v.1.1 ≠ v.1.2 → Gam.Adj u v → u.1 = v.1 := by
  decide +kernel
lemma fin3 : ∀ p q a b : Fin 3, p ≠ q → a ≠ p → a ≠ q → b ≠ p → b ≠ q → a = b := by decide
lemma others : ∀ k : Fin 3, ∃ p q : Fin 3, p ≠ q ∧ k ≠ p ∧ k ≠ q := by decide
lemma adj_top : ∀ (x : Bool × Bool) (k p : Fin 3), k ≠ p → Gam.Adj (x, k) ((true, true), p) := by
  decide +kernel

/-- Every two-fold automorphism of `Γ` is diagonal. -/
lemma diag (f g : VG → VG) (hf : Function.Bijective f) (hg : Function.Bijective g)
    (h : ∀ u v, Gam.Adj u v ↔ Gam.Adj (f u) (g v)) : ∀ u, f u = g u := by
  have h' : ∀ u v, Gam.Adj u v ↔ Gam.Adj (g u) (f v) := fun u v =>
    ⟨fun e => Gam.symm _ _ ((h v u).1 (Gam.symm _ _ e)),
     fun e => Gam.symm _ _ ((h v u).2 (Gam.symm _ _ e))⟩
  have df := deg_eq f g hg h
  have dg := deg_eq g f hf h'
  have ft := fun k => deg_top k _ (df ((true, true), k))
  have gt := fun k => deg_top k _ (dg ((true, true), k))
  have top : ∀ k, f ((true, true), k) = g ((true, true), k) := fun k =>
    top_adj _ _ (ft k) (gt k) (fun e => ((h _ _).2 e).2 rfl)
  have third : ∀ x k, (f (x, k)).2 = (g (x, k)).2 := by
    intro x k
    obtain ⟨p, q, hpq, hp, hq⟩ := others k
    refine fin3 (f ((true, true), p)).2 (f ((true, true), q)).2 _ _ ?_ ?_ ?_ ?_ ?_
    · intro e
      have : f ((true, true), p) = f ((true, true), q) := Prod.ext ((ft p).trans (ft q).symm) e
      exact hpq (congrArg Prod.snd (hf.1 this))
    · rw [top]; exact ((h _ _).1 (adj_top x k p hp)).2
    · rw [top]; exact ((h _ _).1 (adj_top x k q hq)).2
    · exact ((h' _ _).1 (adj_top x k p hp)).2
    · exact ((h' _ _).1 (adj_top x k q hq)).2
  have mid : ∀ x : Bool × Bool, (∀ k, (f (x, k)).1.1 ≠ (f (x, k)).1.2) →
      (∀ k, (g (x, k)).1.1 ≠ (g (x, k)).1.2) → (∀ k p : Fin 3, k ≠ p → Gam.Adj (x, k) (x, p)) →
      ∀ k, (f (x, k)).1 = (g (x, k)).1 := by
    intro x m m' a k
    obtain ⟨p, q, hpq, hp, hq⟩ := others k
    have e1 := mid_adj _ _ (m k) (m' p) ((h _ _).1 (a k p hp))
    have e2 := mid_adj _ _ (m' p) (m q) ((h' _ _).1 (a p q hpq))
    have e3 := mid_adj _ _ (m q) (m' k) ((h _ _).1 (a q k hq.symm))
    exact e1.trans (e2.trans e3)
  rintro ⟨x, k⟩
  refine Prod.ext ?_ (third x k)
  match x with
  | (true, true) => exact congrArg Prod.fst (top k)
  | (false, false) => exact (deg_bot k _ (df _)).trans (deg_bot k _ (dg _)).symm
  | (false, true) =>
    exact mid _ (fun k => deg_mid1 k _ (df _)) (fun k => deg_mid1 k _ (dg _)) (by decide +kernel) k
  | (true, false) =>
    exact mid _ (fun k => deg_mid2 k _ (df _)) (fun k => deg_mid2 k _ (dg _)) (by decide +kernel) k

/-- Any two vertices of `Γ` are joined by a walk of length exactly 4. -/
lemma walk4 : ∀ u v : VG, ∃ p : Fin 3, ∃ q : Fin 3, ∃ r : Fin 3,
    Gam.Adj u ((true, true), p) ∧ Gam.Adj ((true, true), p) ((true, true), q) ∧
    Gam.Adj ((true, true), q) ((true, true), r) ∧ Gam.Adj ((true, true), r) v := by
  decide +kernel

lemma bool4 : ∀ a b c d e : Bool, a ≠ b → b ≠ c → c ≠ d → d ≠ e → a = e := by decide
lemma bool3 : ∀ a b c : Bool, a ≠ b → c ≠ b → a = c := by decide

lemma gam_stable : Gam.Stable := by
  intro t
  have ta : ∀ u v a b, (Gam.Adj u v ∧ a ≠ b) ↔
      (Gam.Adj (t.toEquiv (u, a)).1 (t.toEquiv (v, b)).1 ∧
        (t.toEquiv (u, a)).2 ≠ (t.toEquiv (v, b)).2) := fun u v a b => t.adj_iff (u, a) (v, b)
  -- the side of the image depends only on the side
  have side0 : ∀ u v a, (t.toEquiv (u, a)).2 = (t.toEquiv (v, a)).2 := by
    intro u v a
    obtain ⟨p, q, r, h1, h2, h3, h4⟩ := walk4 u v
    have n : a ≠ !a := by cases a <;> decide
    exact bool4 _ _ _ _ _ ((ta _ _ a (!a)).1 ⟨h1, n⟩).2 ((ta _ _ (!a) a).1 ⟨h2, n.symm⟩).2
      ((ta _ _ a (!a)).1 ⟨h3, n⟩).2 ((ta _ _ (!a) a).1 ⟨h4, n.symm⟩).2
  let o : VG := ((true, true), 0)
  have side1 : ∀ u v a b, a ≠ b → (t.toEquiv (u, a)).2 ≠ (t.toEquiv (v, b)).2 := by
    intro u v a b hab
    rw [side0 u ((true, true), 0) a, side0 v ((true, true), 1) b]
    exact ((ta ((true, true), 0) ((true, true), 1) a b).1 ⟨by decide, hab⟩).2
  have bij : ∀ a, Function.Bijective fun u => (t.toEquiv (u, a)).1 := by
    intro a
    refine Finite.injective_iff_bijective.1 fun u v e => ?_
    exact congrArg Prod.fst (t.toEquiv.injective (Prod.ext e (side0 u v a)))
  have tf : ∀ u v a b, a ≠ b →
      (Gam.Adj u v ↔ Gam.Adj (t.toEquiv (u, a)).1 (t.toEquiv (v, b)).1) := by
    intro u v a b hab
    exact ⟨fun e => ((ta u v a b).1 ⟨e, hab⟩).1, fun e => ((ta u v a b).2 ⟨e, side1 u v a b hab⟩).1⟩
  have dg := diag _ _ (bij false) (bij true) (fun u v => tf u v false true (by decide))
  have dg' : ∀ u a, (t.toEquiv (u, a)).1 = (t.toEquiv (u, false)).1 := by
    intro u a; cases a
    · rfl
    · exact (dg u).symm
  have rinj : Function.Injective fun a => (t.toEquiv (o, a)).2 := by
    intro a b e
    by_contra hab
    exact side1 o o a b hab e
  refine ⟨⟨Equiv.ofBijective _ (bij false), fun u v => ?_⟩,
    ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 rinj), fun a b => ?_⟩, fun u a => ?_⟩
  · have := tf u v false true (by decide)
    rw [dg' v true] at this
    exact this
  · exact (rinj.ne_iff (x := a) (y := b)).symm
  · exact Prod.ext (dg' u a) (side0 u o a)

/-! ### `(Γ, P₄)` is a nontrivial pair -/

lemma gam_not_bip : ¬ Gam.Bipartite := by
  rintro ⟨c, h⟩
  have h1 := h ((true, true), 0) ((true, true), 1) (by decide)
  have h2 := h ((true, true), 1) ((true, true), 2) (by decide)
  have h3 := h ((true, true), 2) ((true, true), 0) (by decide)
  revert h1 h2 h3
  generalize c ((true, true), 0) = x
  generalize c ((true, true), 1) = y
  generalize c ((true, true), 2) = z
  revert x y z; decide

lemma side_ne : ∀ i j, P4.Adj i j → side i ≠ side j := by decide
lemma p4_bip : P4.Bipartite := ⟨side, side_ne⟩
lemma p4_twinFree : P4.TwinFree := by unfold TwinFree; decide +kernel
lemma gam_twinFree : Gam.TwinFree := by unfold TwinFree; decide +kernel

lemma p4_const {α : Type} (f : Fin 4 → α) (h : ∀ i j, P4.Adj i j → f i = f j) :
    ∀ i j, f i = f j := by
  have h1 := h 0 1 (by decide)
  have h2 := h 1 2 (by decide)
  have h3 := h 2 3 (by decide)
  have : ∀ i, f i = f 0 := by
    intro i
    fin_cases i
    · rfl
    · exact h1.symm
    · exact (h1.trans h2).symm
    · exact (h1.trans (h2.trans h3)).symm
  exact fun i j => (this i).trans (this j).symm

lemma p4_conn : P4.Connected := by
  refine ⟨⟨0⟩, fun u v => ?_⟩
  have := p4_const (fun i => Relation.ReflTransGen P4.Adj u i) (fun i j hij =>
    propext ⟨fun a => a.tail hij, fun a => a.tail (P4.symm _ _ hij)⟩) u v
  exact this.mp .refl

lemma gam_conn : Gam.Connected := by
  refine ⟨⟨((true, true), 0)⟩, fun u v => ?_⟩
  obtain ⟨p, q, r, h1, h2, h3, h4⟩ := walk4 u v
  exact .tail (.tail (.tail (.single h1) h2) h3) h4

lemma bot_min : ∀ v : VG, (∀ w, Gam.Adj v w → Gam.Adj ((false, false), 0) w) →
    v = ((false, false), 0) := by decide +kernel
lemma bot_up : ∀ v : VG, v ≠ ((false, false), 0) →
    (∀ w, Gam.Adj ((false, false), 0) w → Gam.Adj v w) →
    ∃ x y : VG, Gam.Adj x y ∧ (Gam.Adj v x ∧ ¬ Gam.Adj ((false, false), 0) x) ∧
      (Gam.Adj v y ∧ ¬ Gam.Adj ((false, false), 0) y) := by decide +kernel

/-- The graph with vertices `a`, `b`, the edge `ab` and a loop at `b` is not a factor of `Γ`. -/
lemma no_L {A D : Type} (G' : LGraph A) (X : LGraph D) (e : Iso Gam (G'.prod X)) (a b : D)
    (hD : ∀ d, d = a ∨ d = b) (hne : a ≠ b)
    (haa : ¬ X.Adj a a) (hab : X.Adj a b) (hbb : X.Adj b b) : False := by
  have hba := X.symm _ _ hab
  have key : ∀ (x : A) (d : D) (w : VG),
      Gam.Adj (e.toEquiv.symm (x, d)) w ↔ G'.Adj x (e.toEquiv w).1 ∧ X.Adj d (e.toEquiv w).2 := by
    intro x d w
    rw [e.adj_iff, Equiv.apply_symm_apply]; rfl
  have low : ∀ x w, Gam.Adj (e.toEquiv.symm (x, a)) w → Gam.Adj (e.toEquiv.symm (x, b)) w := by
    intro x w h
    rw [key] at h ⊢
    refine ⟨h.1, ?_⟩
    rcases hD (e.toEquiv w).2 with q | q <;> rw [q] <;> assumption
  have diff : ∀ x w, Gam.Adj (e.toEquiv.symm (x, b)) w → ¬ Gam.Adj (e.toEquiv.symm (x, a)) w →
      (e.toEquiv w).2 = a := by
    intro x w h h'
    rw [key] at h h'
    rcases hD (e.toEquiv w).2 with q | q
    · exact q
    · exact absurd ⟨h.1, q ▸ hab⟩ h'
  obtain ⟨x, hx⟩ : ∃ x, x = (e.toEquiv ((false, false), 0)).1 := ⟨_, rfl⟩
  have hv : e.toEquiv.symm (x, a) = ((false, false), 0) := by
    rcases hD (e.toEquiv ((false, false), 0)).2 with q | q
    · rw [Equiv.symm_apply_eq]; exact Prod.ext hx q.symm
    · have hb : e.toEquiv.symm (x, b) = ((false, false), 0) := by
        rw [Equiv.symm_apply_eq]; exact Prod.ext hx q.symm
      exact bot_min _ (fun w h => hb ▸ low x w h)
  have hu : e.toEquiv.symm (x, b) ≠ ((false, false), 0) := by
    rw [← hv]
    intro h
    exact hne (congrArg Prod.snd (e.toEquiv.symm.injective h)).symm
  obtain ⟨y, z, hyz, hy, hz⟩ := bot_up _ hu (fun w h => low x w (hv ▸ h))
  have ey := diff x y hy.1 (hv ▸ hy.2)
  have ez := diff x z hz.1 (hv ▸ hz.2)
  have := ((e.adj_iff y z).1 hyz).2
  rw [ey, ez] at this
  exact haa this

lemma no_bip_factor {A D : Type} (G' : LGraph A) (X : LGraph D) (e : Iso Gam (G'.prod X))
    (h : X.Bipartite) : False := by
  obtain ⟨c, hc⟩ := h
  exact gam_not_bip ⟨fun v => c (e.toEquiv v).2, fun u v huv => hc _ _ ((e.adj_iff u v).1 huv).2⟩

lemma coprime : Coprime Gam P4 := by
  rintro ⟨D, A, B, _, _, _, X, G', H', hD, ⟨e⟩, ⟨p⟩⟩
  have hc : Nat.card B * Nat.card D = 4 := by
    rw [← Nat.card_prod, ← Nat.card_congr p.toEquiv]; simp
  have hB : Nonempty B := ⟨(p.toEquiv 0).1⟩
  have hBpos : 0 < Nat.card B := Nat.card_pos
  have hcase : Nat.card B = 1 ∨ Nat.card D = 2 := by
    have : Nat.card B ≤ 2 := by nlinarith
    interval_cases h : Nat.card B
    · exact Or.inl rfl
    · right; omega
  rcases hcase with h1 | h2
  · -- `Σ'` is one vertex, which carries a loop, so `Δ ≅ P₄` is bipartite
    have hs : Subsingleton B := (Nat.card_eq_one_iff_unique.1 h1).1
    have hl : ∀ b b', H'.Adj b b' := by
      intro b b'
      have := ((p.adj_iff 0 1).1 (by decide)).1
      rwa [Subsingleton.elim (p.toEquiv 0).1 b, Subsingleton.elim (p.toEquiv 1).1 b'] at this
    obtain ⟨b⟩ := hB
    refine no_bip_factor G' X e ⟨fun d => side (p.toEquiv.symm (b, d)), fun d d' h => ?_⟩
    have : P4.Adj (p.toEquiv.symm (b, d)) (p.toEquiv.symm (b, d')) := by
      rw [p.adj_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact ⟨hl _ _, h⟩
    exact side_ne _ _ this
  · obtain ⟨a, b, hne, huniv⟩ := Nat.card_eq_two_iff.1 h2
    have hD2 : ∀ d, d = a ∨ d = b := by
      intro d
      have : d ∈ ({a, b} : Set D) := huniv ▸ Set.mem_univ d
      simpa using this
    obtain ⟨s⟩ := hB
    by_cases hab : X.Adj a b
    · by_cases haa : X.Adj a a <;> by_cases hbb : X.Adj b b
      · -- all adjacent: twins in `P₄`
        have hall : ∀ d d', X.Adj d d' := by
          intro d d'
          rcases hD2 d with rfl | rfl <;> rcases hD2 d' with rfl | rfl <;>
            first | assumption | exact X.symm _ _ hab
        have := p4_twinFree (p.toEquiv.symm (s, a)) (p.toEquiv.symm (s, b)) (fun w => by
          rw [p.adj_iff, p.adj_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact ⟨fun h => ⟨h.1, hall _ _⟩, fun h => ⟨h.1, hall _ _⟩⟩)
        exact hne (congrArg Prod.snd (p.toEquiv.symm.injective this))
      · exact no_L G' X e b a (fun d => (hD2 d).symm) hne.symm hbb (X.symm _ _ hab) haa
      · exact no_L G' X e a b hD2 hne haa hab hbb
      · classical
        refine no_bip_factor G' X e ⟨fun d => decide (d = a), fun d d' h => ?_⟩
        rcases hD2 d with rfl | rfl <;> rcases hD2 d' with rfl | rfl
        · exact absurd h haa
        · simp [hne.symm]
        · simp [hne.symm]
        · exact absurd h hbb
    · -- no edge `ab`: `P₄` would be disconnected
      have hc := p4_const (fun i => (p.toEquiv i).2) (fun i j hij => by
        have h := ((p.adj_iff i j).1 hij).2
        rcases hD2 (p.toEquiv i).2 with q | q <;> rcases hD2 (p.toEquiv j).2 with q' | q' <;>
          rw [q, q'] at h
        · exact q.trans q'.symm
        · exact absurd h hab
        · exact absurd (X.symm _ _ h) hab
        · exact q.trans q'.symm) (p.toEquiv.symm (s, a)) (p.toEquiv.symm (s, b))
      simp only [Equiv.apply_symm_apply] at hc
      exact hne hc

/-- The conjecture is false: `Γ = Δ × K₃` is stable, but `(Γ, P₄)` is not. -/
theorem solution : ¬ Statement := by
  intro h
  have nt : NontrivialPair Gam P4 :=
    ⟨coprime, gam_conn, p4_conn, gam_twinFree, p4_twinFree, Or.inr ⟨p4_bip, gam_not_bip⟩⟩
  exact not_stablePair ((h VG (Fin 4) Gam P4 nt (fun _ h => h.2 rfl)
    (by unfold Loopless; decide) p4_bip).2 gam_stable)


/-- Conjecture 1.3 with the degenerate one-vertex `Σ` excluded. -/
def StatementND : Prop :=
  ∀ (V W : Type) [Finite V] [Finite W] (G : LGraph V) (H : LGraph W),
    1 < Nat.card W → NontrivialPair G H → G.Loopless → H.Loopless → H.Bipartite →
      (StablePair G H ↔ G.Stable)

theorem explicit : NontrivialPair Gam P4 ∧ Gam.Loopless ∧ P4.Loopless ∧ P4.Bipartite ∧
    Gam.Stable ∧ ¬ StablePair Gam P4 :=
  ⟨⟨coprime, gam_conn, p4_conn, gam_twinFree, p4_twinFree, Or.inr ⟨p4_bip, gam_not_bip⟩⟩,
    fun _ h => h.2 rfl, by unfold Loopless; decide, p4_bip, gam_stable, not_stablePair⟩

theorem solutionND : ¬ StatementND := by
  intro h
  obtain ⟨a, b, c, d, e, f⟩ := explicit
  exact f ((h VG (Fin 4) Gam P4 (by simp) a b c d).2 e)

def K1 : LGraph Unit := ⟨fun _ _ => False, fun _ _ h => h⟩

theorem degenerate : NontrivialPair Gam K1 ∧ Gam.Loopless ∧ K1.Loopless ∧ K1.Bipartite ∧
    Gam.Stable ∧ ¬ StablePair Gam K1 := by
  have bip : K1.Bipartite := ⟨fun _ => true, fun _ _ h => h.elim⟩
  refine ⟨⟨?_, gam_conn, ⟨⟨()⟩, fun _ _ => .refl⟩, gam_twinFree, fun _ _ _ => rfl,
    Or.inr ⟨bip, gam_not_bip⟩⟩, fun _ h => h.2 rfl, fun _ h => h, bip, gam_stable, ?_⟩
  · rintro ⟨D, A, B, _, _, _, X, G', H', hD, _, ⟨e⟩⟩
    have h1 := Nat.card_congr e.toEquiv
    rw [Nat.card_prod, Nat.card_unique] at h1
    have := Nat.eq_one_of_mul_eq_one_left h1.symm
    omega
  · intro h
    obtain ⟨s, r, hs⟩ := h ⟨Equiv.swap (((false, false), 0), ()) (((true, true), 0), ()),
      fun _ _ => ⟨fun h => h.2.elim, fun h => h.2.elim⟩⟩
    have e1 : s.toEquiv ((false, false), 0) = ((true, true), 0) := by
      have := hs ((false, false), 0) (); simpa using (congrArg Prod.fst this).symm
    have e2 : s.toEquiv ((false, true), 1) = ((false, true), 1) := by
      have := hs ((false, true), 1) ()
      rw [show (Equiv.swap (((false, false), (0 : Fin 3)), ()) (((true, true), 0), ()))
        (((false, true), 1), ()) = (((false, true), 1), ()) by decide] at this
      exact (congrArg Prod.fst this).symm
    have := (s.adj_iff ((false, false), 0) ((false, true), 1)).2 (by rw [e1, e2]; decide)
    exact absurd this (by decide)

#print axioms explicit
#print axioms solutionND
#print axioms degenerate
end Swarm
