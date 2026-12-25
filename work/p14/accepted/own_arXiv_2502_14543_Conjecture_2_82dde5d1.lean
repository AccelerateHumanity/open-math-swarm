import Mathlib

namespace Swarm

open Finset

/-- The Hamming graph `H(n,3)`: vertices are the words of length `n` over `ZMod 3`, two words
being adjacent iff they differ in exactly one coordinate. -/
def hamming (n : ℕ) : SimpleGraph (Fin n → ZMod 3) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun x y h => by rw [hammingDist_comm]; exact h⟩
  loopless := ⟨fun x h => by simp at h⟩

/-- `f` is a `μ`-eigenfunction of the Laplacian matrix `D - A` of the finite graph `G`:
`f` is not identically zero and `μ * f x = ∑ (f x - f y)`, the sum over the neighbours `y` of `x`,
for every vertex `x`. -/
def IsEigenfunction {V : Type*} [Fintype V] (G : SimpleGraph V) (μ : ℝ) (f : V → ℝ) : Prop :=
  f ≠ 0 ∧ ∀ x, μ * f x = ∑ᶠ y ∈ G.neighborSet x, (f x - f y)

/-- The number `SND(f)` of strong nodal domains of `f`: the number of connected components of the
subgraph of `G` induced on `{f > 0}` plus the number of those of the subgraph induced on
`{f < 0}`. -/
noncomputable def SND {V : Type*} (G : SimpleGraph V) (f : V → ℝ) : ℕ :=
  Nat.card (G.induce {x | 0 < f x}).ConnectedComponent +
    Nat.card (G.induce {x | f x < 0}).ConnectedComponent

/-- Conjecture 2 of A. Valyuzhenich and K. Vorob'ev, "On strong nodal domains for eigenfunctions of
Hamming graphs", arXiv:2502.14543: for any eigenfunction `f` of `H(n,3)`, `n ≥ 1`, with
eigenvalue `3n` we have `SND(f) ≥ n + 1`. -/
def Statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ f : (Fin n → ZMod 3) → ℝ,
    IsEigenfunction (hamming n) (3 * n) f → n + 1 ≤ SND (hamming n) f

/-! ### Adjacency and sums over lines -/

lemma adj_iff {n : ℕ} (x y : Fin n → ZMod 3) :
    (hamming n).Adj x y ↔ ∃ i, ∃ a, a ≠ x i ∧ y = Function.update x i a := by
  change hammingDist x y = 1 ↔ _
  unfold hammingDist
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    have h : ∀ j, x j ≠ y j ↔ j = i := fun j => by
      have := congrArg (fun s => j ∈ s) hi
      simpa using this
    refine ⟨i, y i, fun e => (h i).2 rfl e.symm, ?_⟩
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj]
      by_contra hc
      exact hj ((h j).1 fun e => hc e.symm)
  · rintro ⟨i, a, ha, rfl⟩
    refine ⟨i, ?_⟩
    ext j
    by_cases hj : j = i
    · subst hj; simp [ha.symm]
    · simp [hj]

/-- The sum of `f` over the line through `x` in direction `i`. -/
def line {n : ℕ} (f : (Fin n → ZMod 3) → ℝ) (i : Fin n) (x : Fin n → ZMod 3) : ℝ :=
  ∑ a, f (Function.update x i a)

lemma sum_nbr {n : ℕ} (f : (Fin n → ZMod 3) → ℝ) (x : Fin n → ZMod 3) :
    ∑ᶠ y ∈ (hamming n).neighborSet x, (f x - f y) = 3 * n * f x - ∑ i, line f i x := by
  classical
  have h1 : ∑ᶠ y ∈ (hamming n).neighborSet x, (f x - f y)
      = ∑ y ∈ univ.filter (fun y => (hamming n).Adj x y), (f x - f y) := by
    apply finsum_mem_eq_sum_of_inter_support_eq
    ext y; simp
  have h2 : ∑ y ∈ univ.filter (fun y => (hamming n).Adj x y), (f x - f y)
      = ∑ p ∈ (univ : Finset (Fin n)).sigma (fun i => univ.erase (x i)),
          (f x - f (Function.update x p.1 p.2)) := by
    symm
    apply Finset.sum_bij (fun p _ => Function.update x p.1 p.2)
    · rintro ⟨i, a⟩ h
      simp only [mem_sigma, mem_univ, mem_erase, true_and, and_true] at h
      simp only [mem_filter, mem_univ, true_and]
      exact (adj_iff _ _).2 ⟨i, a, h, rfl⟩
    · rintro ⟨i, a⟩ h ⟨j, b⟩ h' e
      simp only [mem_sigma, mem_univ, mem_erase, true_and, and_true] at h h'
      dsimp only at e
      have hij : i = j := by
        by_contra hc
        have := congrFun e i
        rw [Function.update_self, Function.update_of_ne hc] at this
        exact h this
      subst hij
      have := congrFun e i
      simp only [Function.update_self] at this
      subst this; rfl
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      obtain ⟨i, a, ha, rfl⟩ := (adj_iff _ _).1 hy
      exact ⟨⟨i, a⟩, by simp [ha], rfl⟩
    · intros; rfl
  rw [h1, h2, Finset.sum_sigma]
  have h3 : ∀ i : Fin n, ∑ a ∈ univ.erase (x i), (f x - f (Function.update x i a))
      = 3 * f x - line f i x := by
    intro i
    rw [Finset.sum_erase _ (by simp), Finset.sum_sub_distrib]
    simp [line, ZMod.card]
  rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_sub_distrib]
  simp; ring

lemma eigen_iff_sum {n : ℕ} (f : (Fin n → ZMod 3) → ℝ) :
    IsEigenfunction (hamming n) (3 * n) f ↔ f ≠ 0 ∧ ∀ x, ∑ i, line f i x = 0 := by
  unfold IsEigenfunction
  refine and_congr Iff.rfl (forall_congr' fun x => ?_)
  rw [sum_nbr]
  constructor <;> intro h <;> linarith

/-- Averaging: `∑ₓ g x = (1/3) ∑ₓ ∑ₐ g (x with coordinate i replaced by a)`. -/
lemma sum_update {n : ℕ} (g : (Fin n → ZMod 3) → ℝ) (i : Fin n) :
    ∑ x, ∑ a, g (Function.update x i a) = 3 * ∑ x, g x := by
  have shift : ∀ c : ZMod 3, ∑ x : Fin n → ZMod 3, g (Function.update x i (x i + c)) = ∑ x, g x := by
    intro c
    have hb : Function.Bijective
        (fun x : Fin n → ZMod 3 => Function.update x i (x i + c)) := by
      rw [← Finite.injective_iff_bijective]
      intro x y h
      funext j
      have hj := congrFun h j
      by_cases e : j = i
      · subst e; simpa using hj
      · simpa [Function.update_of_ne e] using hj
    exact hb.sum_comp g
  have h : ∀ x : Fin n → ZMod 3, ∑ a, g (Function.update x i a)
      = ∑ c, g (Function.update x i (x i + c)) := fun x =>
    (Equiv.sum_comp (Equiv.addLeft (x i)) (fun a => g (Function.update x i a))).symm
  simp_rw [h]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun c _ => shift c]
  simp [ZMod.card]

/-- An eigenfunction for the eigenvalue `3n` sums to zero on every line. -/
lemma line_eq_zero {n : ℕ} {f : (Fin n → ZMod 3) → ℝ}
    (h : IsEigenfunction (hamming n) (3 * n) f) (i : Fin n) (x : Fin n → ZMod 3) :
    line f i x = 0 := by
  have hs := ((eigen_iff_sum f).1 h).2
  have key : ∀ i : Fin n, ∑ x, (line f i x) ^ 2 = 3 * ∑ x, f x * line f i x := by
    intro i
    rw [← sum_update (fun x => f x * line f i x) i]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : ∀ a, line f i (Function.update x i a) = line f i x := fun a => by simp [line]
    simp_rw [this]
    rw [← Finset.sum_mul, sq]; rfl
  have tot : ∑ i, ∑ x, (line f i x) ^ 2 = 0 := by
    simp_rw [key]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hs]
    simp
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg fun x _ => sq_nonneg (line f i x))).1 tot i (mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (line f i x)).1 h1 x (mem_univ _)
  exact pow_eq_zero_iff (two_ne_zero) |>.1 h2

/-! ### Counting components -/

/-- Connectedness inside a set of vertices. -/
def Conn {V : Type*} (G : SimpleGraph V) (S : Set V) : V → V → Prop :=
  Relation.ReflTransGen fun a b => G.Adj a b ∧ a ∈ S ∧ b ∈ S

lemma Conn.symm {V : Type*} {G : SimpleGraph V} {S : Set V} {x y : V} (h : Conn G S x y) :
    Conn G S y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact Relation.ReflTransGen.head ⟨h.1.symm, h.2.2, h.2.1⟩ ih

lemma Conn.reachable {V : Type*} {G : SimpleGraph V} {S : Set V} {x y : V} (h : Conn G S x y)
    (hx : x ∈ S) : ∃ hy : y ∈ S, (G.induce S).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction h with
  | refl => exact ⟨hx, .refl _⟩
  | tail _ h ih =>
    obtain ⟨hb, r⟩ := ih
    refine ⟨h.2.2, r.trans (SimpleGraph.Adj.reachable ?_)⟩
    simpa using h.1

lemma card_le_one {V : Type*} {G : SimpleGraph V} {S : Set V}
    (h : ∀ x ∈ S, ∀ y ∈ S, Conn G S x y) : Nat.card (G.induce S).ConnectedComponent ≤ 1 := by
  have : Subsingleton (G.induce S).ConnectedComponent := by
    constructor
    intro c d
    induction c using SimpleGraph.ConnectedComponent.ind with | _ c =>
    induction d using SimpleGraph.ConnectedComponent.ind with | _ d =>
    obtain ⟨c, hc⟩ := c
    obtain ⟨d, hd⟩ := d
    exact SimpleGraph.ConnectedComponent.sound ((h c hc d hd).reachable hc).2
  exact Finite.card_le_one_iff_subsingleton.2 this

lemma card_le_two {V : Type*} [Finite V] {G : SimpleGraph V} {S : Set V} (v : V) (hv : v ∈ S)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ v → y ≠ v → Conn G S x y) :
    Nat.card (G.induce S).ConnectedComponent ≤ 2 := by
  classical
  let g : (G.induce S).ConnectedComponent → Bool :=
    fun c => decide (c = (G.induce S).connectedComponentMk ⟨v, hv⟩)
  have hg : Function.Injective g := by
    intro c d hcd
    induction c using SimpleGraph.ConnectedComponent.ind with | _ c =>
    induction d using SimpleGraph.ConnectedComponent.ind with | _ d =>
    obtain ⟨c, hc⟩ := c
    obtain ⟨d, hd⟩ := d
    by_cases h1 : (G.induce S).connectedComponentMk ⟨c, hc⟩
        = (G.induce S).connectedComponentMk ⟨v, hv⟩
    · have : g ((G.induce S).connectedComponentMk ⟨c, hc⟩) = true := by simp only [g, h1, decide_true]
      rw [hcd] at this
      rw [h1, of_decide_eq_true this]
    · have h2 : (G.induce S).connectedComponentMk ⟨d, hd⟩
          ≠ (G.induce S).connectedComponentMk ⟨v, hv⟩ := by
        intro h2
        have : g ((G.induce S).connectedComponentMk ⟨d, hd⟩) = true := by
          simp only [g, h2, decide_true]
        rw [← hcd] at this
        exact h1 (of_decide_eq_true this)
      have c1 : c ≠ v := by rintro rfl; exact h1 rfl
      have d1 : d ≠ v := by rintro rfl; exact h2 rfl
      exact SimpleGraph.ConnectedComponent.sound ((h c hc d hd c1 d1).reachable hc).2
  simpa using Nat.card_le_card_of_injective g hg

lemma one_le_card {V : Type*} [Finite V] {G : SimpleGraph V} {S : Set V} (v : V) (hv : v ∈ S) :
    1 ≤ Nat.card (G.induce S).ConnectedComponent := by
  have : Nonempty (G.induce S).ConnectedComponent :=
    ⟨(G.induce S).connectedComponentMk ⟨v, hv⟩⟩
  exact Nat.card_pos

/-- An isolated vertex and a further vertex give two components. -/
lemma two_le_card {V : Type*} [Finite V] {G : SimpleGraph V} {S : Set V} (v u : V) (hv : v ∈ S)
    (hu : u ∈ S) (huv : u ≠ v) (iso : ∀ w ∈ S, ¬ G.Adj v w) :
    2 ≤ Nat.card (G.induce S).ConnectedComponent := by
  have hne : (G.induce S).connectedComponentMk ⟨v, hv⟩ ≠ (G.induce S).connectedComponentMk ⟨u, hu⟩ := by
    intro h
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact h
    cases p with
    | nil => exact huv rfl
    | cons a _ => exact iso _ (Subtype.prop _) (by simpa using a)
  have : Nontrivial (G.induce S).ConnectedComponent := ⟨_, _, hne⟩
  exact Finite.one_lt_card

/-! ### The lower bound `SND ≥ 3` for `n ≥ 2` -/

lemma sum_zmod3 (g : ZMod 3 → ℝ) (a : ZMod 3) : ∑ b, g b = g a + g (a + 1) + g (a + 2) := by
  rw [← Equiv.sum_comp (Equiv.addLeft a) g]
  have : (univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [add_assoc]

/-- On a line on which `f` sums to zero, a point with maximal `|f| = f > 0` has no positive
neighbour. -/
lemma isolated_of_max {n : ℕ} {f : (Fin n → ZMod 3) → ℝ} (hl : ∀ i x, line f i x = 0)
    (v : Fin n → ZMod 3) (hmax : ∀ x, |f x| ≤ f v) (w : Fin n → ZMod 3)
    (hw : 0 < f w) : ¬ (hamming n).Adj v w := by
  intro h
  obtain ⟨i, a, ha, rfl⟩ := (adj_iff _ _).1 h
  have h0 := hl i v
  unfold line at h0
  rw [sum_zmod3 _ (v i), Function.update_eq_self] at h0
  have b1 := neg_le_of_abs_le (hmax (Function.update v i (v i + 1)))
  have b2 := neg_le_of_abs_le (hmax (Function.update v i (v i + 2)))
  have : ∀ p a : ZMod 3, a ≠ p → a = p + 1 ∨ a = p + 2 := by decide
  rcases this _ _ ha with e | e <;> rw [e] at hw <;> linarith

/-- On a line through a nonzero point there are a positive and a negative point. -/
lemma line_signs {n : ℕ} {f : (Fin n → ZMod 3) → ℝ} (hl : ∀ i x, line f i x = 0)
    (i : Fin n) (x : Fin n → ZMod 3) (hx : f x ≠ 0) :
    (∃ a, 0 < f (Function.update x i a)) ∧ ∃ a, f (Function.update x i a) < 0 := by
  have h0 := hl i x
  unfold line at h0
  constructor
  · by_contra hc
    push Not at hc
    have := (Finset.sum_eq_zero_iff_of_nonpos fun a _ => hc a).1 h0 (x i) (mem_univ _)
    simp at this; exact hx this
  · by_contra hc
    push Not at hc
    have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hc a).1 h0 (x i) (mem_univ _)
    simp at this; exact hx this

lemma lower_aux {n : ℕ} (hn : 2 ≤ n) {f : (Fin n → ZMod 3) → ℝ} (hl : ∀ i x, line f i x = 0)
    (v : Fin n → ZMod 3) (hv : 0 < f v) (hmax : ∀ x, |f x| ≤ f v) :
    3 ≤ SND (hamming n) f := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
  obtain ⟨-, a, ha⟩ := line_signs hl i0 v hv.ne'
  have hav : a ≠ v i0 := by
    rintro rfl
    rw [Function.update_eq_self] at ha
    linarith
  obtain ⟨⟨b, hb⟩, -⟩ := line_signs hl i1 _ ha.ne
  have hne : Function.update (Function.update v i0 a) i1 b ≠ v := by
    intro e
    have := congrFun e i0
    rw [Function.update_of_ne h01.symm, Function.update_self] at this
    exact hav this
  have p := two_le_card (G := hamming n) (S := {x | 0 < f x}) v _ hv hb hne
    (fun w hw => isolated_of_max hl v hmax w hw)
  have q := one_le_card (G := hamming n) (S := {x | f x < 0}) _ ha
  unfold SND
  omega

lemma SND_neg {V : Type*} (G : SimpleGraph V) (f : V → ℝ) : SND G (fun x => - f x) = SND G f := by
  have h1 : {x | 0 < - f x} = {x | f x < 0} := by ext x; simp
  have h2 : {x | - f x < 0} = {x | 0 < f x} := by ext x; simp
  unfold SND
  rw [h1, h2]
  exact Nat.add_comm _ _

/-- For `n ≥ 2` every eigenfunction of `H(n,3)` with eigenvalue `3n` has at least three strong
nodal domains. -/
theorem three_le_SND {n : ℕ} (hn : 2 ≤ n) {f : (Fin n → ZMod 3) → ℝ}
    (h : IsEigenfunction (hamming n) (3 * n) f) : 3 ≤ SND (hamming n) f := by
  have hl := line_eq_zero h
  obtain ⟨v, hv⟩ := Finite.exists_max fun x => |f x|
  obtain ⟨u, hu⟩ := Function.ne_iff.1 h.1
  have hpos : 0 < |f v| := lt_of_lt_of_le (abs_pos.2 hu) (hv u)
  rcases lt_or_gt_of_ne (abs_pos.1 hpos) with hneg | hp
  · rw [← SND_neg]
    refine lower_aux hn (fun i x => ?_) v (by simpa using hneg) fun x => ?_
    · have := hl i x
      unfold line at this ⊢
      rw [Finset.sum_neg_distrib, this, neg_zero]
    · rw [abs_neg]; have := hv x; rwa [abs_of_neg hneg] at this
  · refine lower_aux hn hl v hp fun x => ?_
    have := hv x; rwa [abs_of_pos hp] at this

/-! ### The construction -/

/-- The inductive invariant: `f` has no zero, sums to zero on lines, its positive set is connected,
its negative set is an isolated vertex `v` together with a connected set, and some line in
direction `i` contains two negative points `z` and `z + eᵢ`. -/
structure Good {n : ℕ} (f : (Fin n → ZMod 3) → ℝ) (v z : Fin n → ZMod 3) (i : Fin n) : Prop where
  lines : ∀ i x, line f i x = 0
  nz : ∀ x, f x ≠ 0
  neg_v : f v < 0
  iso : ∀ y, (hamming n).Adj v y → 0 < f y
  pos : ∀ x y, 0 < f x → 0 < f y → Conn (hamming n) {x | 0 < f x} x y
  neg : ∀ x y, f x < 0 → f y < 0 → x ≠ v → y ≠ v → Conn (hamming n) {x | f x < 0} x y
  z0 : f z < 0
  z1 : f (Function.update z i (z i + 1)) < 0

lemma Good.eigen {n : ℕ} {f : (Fin n → ZMod 3) → ℝ} {v z : Fin n → ZMod 3} {i : Fin n}
    (h : Good f v z i) : IsEigenfunction (hamming n) (3 * n) f :=
  (eigen_iff_sum f).2 ⟨fun e => h.nz v (by rw [e]; rfl),
    fun x => Finset.sum_eq_zero fun i _ => h.lines i x⟩

lemma Good.SND_le {n : ℕ} {f : (Fin n → ZMod 3) → ℝ} {v z : Fin n → ZMod 3} {i : Fin n}
    (h : Good f v z i) : SND (hamming n) f ≤ 3 := by
  have p := card_le_one (G := hamming n) (S := {x | 0 < f x}) fun x hx y hy => h.pos x y hx hy
  have q := card_le_two (G := hamming n) (S := {x | f x < 0}) v h.neg_v
    fun x hx y hy => h.neg x y hx hy
  unfold SND
  omega

/-- An explicit integer eigenfunction of `H(2,3)`. -/
def base (x : Fin 2 → ZMod 3) : ℤ :=
  (![![-4, 1, 3], ![1, 1, -2], ![3, -2, -1]] : Matrix (Fin 3) (Fin 3) ℤ) (x 0) (x 1)

instance (n : ℕ) : DecidableRel (hamming n).Adj := fun x y =>
  inferInstanceAs (Decidable (hammingDist x y = 1))

lemma conn_of_hub {V : Type*} {G : SimpleGraph V} {S : Set V} (c : V)
    {x y : V} (hx : Conn G S x c) (hy : Conn G S y c) : Conn G S x y :=
  Relation.ReflTransGen.trans hx hy.symm

lemma base_good : Good (fun x => (base x : ℝ)) ![0, 0] ![2, 1] 1 where
  lines := by
    have h : ∀ (i : Fin 2) (x : Fin 2 → ZMod 3), ∑ a, base (Function.update x i a) = 0 := by decide
    intro i x
    change ∑ a, ((base (Function.update x i a) : ℤ) : ℝ) = 0
    exact_mod_cast h i x
  nz := by
    have h : ∀ x, base x ≠ 0 := by decide
    intro x; exact_mod_cast h x
  neg_v := by
    have h : base ![0, 0] < 0 := by decide
    exact_mod_cast h
  iso := by
    have h : ∀ y, (hamming 2).Adj ![0, 0] y → 0 < base y := by decide
    intro y hy; exact_mod_cast h y hy
  pos := by
    have h : ∀ x, 0 < base x → ∃ y, 0 < base y ∧ (x = y ∨ (hamming 2).Adj x y) ∧
        (y = ![1, 1] ∨ (hamming 2).Adj y ![1, 1]) := by decide
    have hc : 0 < base ![1, 1] := by decide
    have k : ∀ x, 0 < base x →
        Conn (hamming 2) {x | 0 < (base x : ℝ)} x ![1, 1] := by
      intro x hx
      obtain ⟨y, hy, h1, h2⟩ := h x hx
      have e1 : Conn (hamming 2) {x | 0 < (base x : ℝ)} x y := by
        rcases h1 with rfl | h1
        · exact .refl
        · exact .single ⟨h1, by simpa using hx, by simpa using hy⟩
      rcases h2 with rfl | h2
      · exact e1
      · exact e1.tail ⟨h2, by simpa using hy, by simpa using hc⟩
    intro x y hx hy
    exact conn_of_hub _ (k x (by exact_mod_cast hx)) (k y (by exact_mod_cast hy))
  neg := by
    have h : ∀ x, base x < 0 → x ≠ ![0, 0] → (x = ![2, 2] ∨ (hamming 2).Adj x ![2, 2]) := by decide
    have hc : base ![2, 2] < 0 := by decide
    have k : ∀ x, base x < 0 → x ≠ ![0, 0] →
        Conn (hamming 2) {x | (base x : ℝ) < 0} x ![2, 2] := by
      intro x hx hv
      rcases h x hx hv with rfl | h2
      · exact .refl
      · exact .single ⟨h2, by simpa using hx, by simpa using hc⟩
    intro x y hx hy hxv hyv
    exact conn_of_hub _ (k x (by exact_mod_cast hx) hxv) (k y (by exact_mod_cast hy) hyv)
  z0 := by
    have h : base ![2, 1] < 0 := by decide
    exact_mod_cast h
  z1 := by
    have h : base (Function.update ![2, 1] 1 ((![2, 1] : Fin 2 → ZMod 3) 1 + 1)) < 0 := by decide
    exact_mod_cast h

/-- Translation by the `i`-th unit vector. -/
def T {n : ℕ} (i : Fin n) (x : Fin n → ZMod 3) : Fin n → ZMod 3 := Function.update x i (x i + 1)

lemma T_adj {n : ℕ} (i : Fin n) (x : Fin n → ZMod 3) : (hamming n).Adj x (T i x) :=
  (adj_iff _ _).2 ⟨i, x i + 1, by simp, rfl⟩

lemma T_T {n : ℕ} (i : Fin n) (x : Fin n → ZMod 3) : T i (T i x) = Function.update x i (x i + 2) := by
  simp only [T, Function.update_self, Function.update_idem, add_assoc]
  norm_num

lemma T_T_T {n : ℕ} (i : Fin n) (x : Fin n → ZMod 3) : T i (T i (T i x)) = x := by
  rw [T_T]
  have : ∀ a : ZMod 3, a + 1 + 2 = a := by decide
  simp [T, this]

lemma T_inj {n : ℕ} (i : Fin n) {x y : Fin n → ZMod 3} (h : T i x = T i y) : x = y := by
  rw [← T_T_T i x, h, T_T_T]

lemma T_adj_iff {n : ℕ} (i : Fin n) {x y : Fin n → ZMod 3} (h : (hamming n).Adj x y) :
    (hamming n).Adj (T i x) (T i y) := by
  obtain ⟨j, a, ha, rfl⟩ := (adj_iff _ _).1 h
  by_cases hj : j = i
  · subst hj
    exact (adj_iff _ _).2 ⟨j, a + 1, by simpa [T] using ha, by simp [T]⟩
  · refine (adj_iff _ _).2 ⟨j, a, by simpa [T, hj] using ha, ?_⟩
    simp only [T, Function.update_of_ne (Ne.symm hj)]
    exact Function.update_comm hj _ _ _

lemma line_T {n : ℕ} {f : (Fin n → ZMod 3) → ℝ} (hl : ∀ i x, line f i x = 0) (i j : Fin n)
    (x : Fin n → ZMod 3) : ∑ a, f (T i (Function.update x j a)) = 0 := by
  by_cases hj : j = i
  · subst hj
    have := hl j x
    unfold line at this
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod 3))] at this
    simpa [T] using this
  · have := hl j (T i x)
    unfold line at this
    rw [← this]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [T, Function.update_of_ne (Ne.symm hj)]
    rw [Function.update_comm hj]

/-- The new function on `H(n+1,3)`: its three layers are `f`, `-f - ε f∘T` and `ε f∘T`. -/
def ext {n : ℕ} (f : (Fin n → ZMod 3) → ℝ) (i : Fin n) (ε : ℝ) (y : Fin (n + 1) → ZMod 3) : ℝ :=
  if y 0 = 0 then f (Fin.tail y)
  else if y 0 = 1 then - f (Fin.tail y) - ε * f (T i (Fin.tail y))
  else ε * f (T i (Fin.tail y))

section
variable {n : ℕ} (f : (Fin n → ZMod 3) → ℝ) (i : Fin n) (ε : ℝ) (x : Fin n → ZMod 3)

lemma ext0 : ext f i ε (Fin.cons 0 x : Fin (n + 1) → ZMod 3) = f x := by simp [ext]

lemma ext1 : ext f i ε (Fin.cons 1 x : Fin (n + 1) → ZMod 3) = - f x - ε * f (T i x) := by
  simp [ext]

lemma ext2 : ext f i ε (Fin.cons 2 x : Fin (n + 1) → ZMod 3) = ε * f (T i x) := by
  have h1 : (2 : ZMod 3) ≠ 0 := by decide
  have h2 : (2 : ZMod 3) ≠ 1 := by decide
  simp [ext, h1, h2]

end

lemma cons_adj {n : ℕ} (a : ZMod 3) {x y : Fin n → ZMod 3} (h : (hamming n).Adj x y) :
    (hamming (n + 1)).Adj (Fin.cons a x : Fin (n + 1) → ZMod 3) (Fin.cons a y) := by
  obtain ⟨j, b, hb, rfl⟩ := (adj_iff _ _).1 h
  exact (adj_iff _ _).2 ⟨j.succ, b, by simpa using hb, by rw [Fin.cons_update]⟩

lemma cons_adj' {n : ℕ} {a b : ZMod 3} (hab : a ≠ b) (x : Fin n → ZMod 3) :
    (hamming (n + 1)).Adj (Fin.cons a x : Fin (n + 1) → ZMod 3) (Fin.cons b x) :=
  (adj_iff _ _).2 ⟨0, b, by simpa using hab.symm, by simp⟩

lemma conn_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {S : Set V} {R : Set W}
    (φ : V → W) (h1 : ∀ x y, G.Adj x y → H.Adj (φ x) (φ y)) (h2 : ∀ x ∈ S, φ x ∈ R) {x y : V}
    (h : Conn G S x y) : Conn H R (φ x) (φ y) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨h1 _ _ h.1, h2 _ h.2.1, h2 _ h.2.2⟩

lemma zcases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide

theorem Good.step {n : ℕ} {f : (Fin n → ZMod 3) → ℝ} {v z : Fin n → ZMod 3} {i : Fin n}
    (h : Good f v z i) :
    ∃ g : (Fin (n + 1) → ZMod 3) → ℝ, Good g (Fin.cons 0 v) (Fin.cons 0 z) i.succ := by
  -- a small `ε`
  obtain ⟨ε, he, hs⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x, ε * |f (T i x)| < |f x| := by
    have h1 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ x, ε * |f (T i x)| < |f x| := by
      rw [Filter.eventually_all]
      intro x
      have hc : Filter.Tendsto (fun ε : ℝ => ε * |f (T i x)|) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (0 * |f (T i x)|)) :=
        ((continuous_id.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [zero_mul] at hc
      exact hc.eventually (gt_mem_nhds (abs_pos.2 (h.nz x)))
    obtain ⟨ε, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨ε, h3, h2⟩
  have small : ∀ x, -|f x| < ε * f (T i x) ∧ ε * f (T i x) < |f x| := fun x => by
    apply abs_lt.1
    rw [abs_mul, abs_of_pos he]
    exact hs x
  -- signs of the middle layer
  have m1 : ∀ x, 0 < f x → - f x - ε * f (T i x) < 0 := fun x hx => by
    have := (small x).1; rw [abs_of_pos hx] at this; linarith
  have m2 : ∀ x, f x < 0 → 0 < - f x - ε * f (T i x) := fun x hx => by
    have := (small x).2; rw [abs_of_neg hx] at this; linarith
  have m1' : ∀ x, - f x - ε * f (T i x) < 0 → 0 < f x := fun x hx => by
    rcases lt_or_gt_of_ne (h.nz x) with h' | h'
    · linarith [m2 x h']
    · exact h'
  have m2' : ∀ x, 0 < - f x - ε * f (T i x) → f x < 0 := fun x hx => by
    rcases lt_or_gt_of_ne (h.nz x) with h' | h'
    · exact h'
    · linarith [m1 x h']
  -- the special line
  have vadj : ∀ x, (hamming n).Adj x v → 0 < f x := fun x hx => h.iso x hx.symm
  have z1 : f (T i z) < 0 := h.z1
  have zv : z ≠ v := by
    rintro rfl; linarith [h.iso _ (T_adj i z)]
  have z1v : T i z ≠ v := fun e => by
    linarith [vadj z (e ▸ T_adj i z), h.z0]
  have z2 : 0 < f (T i (T i z)) := by
    have := h.lines i z
    unfold line at this
    rw [sum_zmod3 _ (z i), Function.update_eq_self, ← T_T] at this
    have h1 := h.z0
    have h2 := h.z1
    linarith
  have Tv : 0 < f (T i v) := h.iso _ (T_adj i v)
  set F := ext f i ε with hF
  set Q : Set (Fin (n + 1) → ZMod 3) := {y | 0 < F y} with hQ
  set R : Set (Fin (n + 1) → ZMod 3) := {y | F y < 0} with hR
  have q0 : ∀ x, 0 < f x → (Fin.cons 0 x : Fin (n + 1) → ZMod 3) ∈ Q := fun x hx => by
    change 0 < F (Fin.cons 0 x); rw [hF, ext0]; exact hx
  have q1 : ∀ x, f x < 0 → (Fin.cons 1 x : Fin (n + 1) → ZMod 3) ∈ Q := fun x hx => by
    change 0 < F (Fin.cons 1 x); rw [hF, ext1]; exact m2 x hx
  have q2 : ∀ x, 0 < f (T i x) → (Fin.cons 2 x : Fin (n + 1) → ZMod 3) ∈ Q := fun x hx => by
    change 0 < F (Fin.cons 2 x); rw [hF, ext2]; exact mul_pos he hx
  have r0 : ∀ x, f x < 0 → (Fin.cons 0 x : Fin (n + 1) → ZMod 3) ∈ R := fun x hx => by
    change F (Fin.cons 0 x) < 0; rw [hF, ext0]; exact hx
  have r1 : ∀ x, 0 < f x → (Fin.cons 1 x : Fin (n + 1) → ZMod 3) ∈ R := fun x hx => by
    change F (Fin.cons 1 x) < 0; rw [hF, ext1]; exact m1 x hx
  have r2 : ∀ x, f (T i x) < 0 → (Fin.cons 2 x : Fin (n + 1) → ZMod 3) ∈ R := fun x hx => by
    change F (Fin.cons 2 x) < 0; rw [hF, ext2]; exact mul_neg_of_pos_of_neg he hx
  have a01 : (0 : ZMod 3) ≠ 1 := by decide
  have a02 : (0 : ZMod 3) ≠ 2 := by decide
  have a12 : (1 : ZMod 3) ≠ 2 := by decide
  -- the inverse translation
  have Tinv : ∀ x, T i (T i (T i x)) = x := T_T_T i
  have cT : ∀ (S : Set (Fin n → ZMod 3)) (U : Set (Fin (n + 1) → ZMod 3)),
      (∀ x, T i x ∈ S → (Fin.cons 2 x : Fin (n + 1) → ZMod 3) ∈ U) → ∀ x y,
      Conn (hamming n) S (T i x) (T i y) →
      Conn (hamming (n + 1)) U (Fin.cons 2 x) (Fin.cons 2 y) := by
    intro S U hU x y hxy
    have := conn_map (H := hamming (n + 1)) (R := U)
      (fun x => (Fin.cons 2 (T i (T i x)) : Fin (n + 1) → ZMod 3))
      (fun x y hh => cons_adj 2 (T_adj_iff i (T_adj_iff i hh)))
      (fun x hx => hU _ (by rw [Tinv]; exact hx)) hxy
    simpa only [Tinv] using this
  -- positive set: hub `(2, v)`
  have pos2 : ∀ x, 0 < f (T i x) → Conn (hamming (n + 1)) Q (Fin.cons 2 x) (Fin.cons 2 v) :=
    fun x hx => cT {x | 0 < f x} Q (fun x hx => q2 x hx) x v (h.pos _ _ hx Tv)
  have pos1v : Conn (hamming (n + 1)) Q (Fin.cons 1 v) (Fin.cons 2 v) :=
    .single ⟨cons_adj' a12 v, q1 v h.neg_v, q2 v Tv⟩
  have pos1 : ∀ x, f x < 0 → Conn (hamming (n + 1)) Q (Fin.cons 1 x) (Fin.cons 2 v) := by
    intro x hx
    by_cases hxv : x = v
    · subst hxv; exact pos1v
    · have c1 : Conn (hamming (n + 1)) Q (Fin.cons 1 x) (Fin.cons 1 (T i z)) :=
        conn_map (fun x => (Fin.cons 1 x : Fin (n + 1) → ZMod 3)) (fun _ _ => cons_adj 1)
          (fun x hx => q1 x hx) (h.neg x (T i z) hx z1 hxv z1v)
      exact (c1.tail ⟨cons_adj' a12 _, q1 _ z1, q2 _ z2⟩).trans (pos2 _ z2)
  have pos0 : ∀ x, 0 < f x → Conn (hamming (n + 1)) Q (Fin.cons 0 x) (Fin.cons 2 v) := by
    intro x hx
    -- `T v` and `T (T v)` are both positive
    have Tv2 : 0 < f (T i (T i v)) := by
      rw [T_T]; exact h.iso _ ((adj_iff _ _).2 ⟨i, v i + 2, by
        have : ∀ a : ZMod 3, a + 2 ≠ a := by decide
        exact this _, rfl⟩)
    have c1 : Conn (hamming (n + 1)) Q (Fin.cons 0 x) (Fin.cons 0 (T i v)) :=
      conn_map (fun x => (Fin.cons 0 x : Fin (n + 1) → ZMod 3)) (fun _ _ => cons_adj 0)
        (fun x hx => q0 x hx) (h.pos x (T i v) hx Tv)
    exact (c1.tail ⟨cons_adj' a02 _, q0 _ Tv, q2 _ Tv2⟩).trans (pos2 _ Tv2)
  -- negative set: hub `(2, z)`
  have neg0 : ∀ x, f x < 0 → x ≠ v → Conn (hamming (n + 1)) R (Fin.cons 0 x) (Fin.cons 2 z) := by
    intro x hx hxv
    have c1 : Conn (hamming (n + 1)) R (Fin.cons 0 x) (Fin.cons 0 z) :=
      conn_map (fun x => (Fin.cons 0 x : Fin (n + 1) → ZMod 3)) (fun _ _ => cons_adj 0)
        (fun x hx => r0 x hx) (h.neg x z hx h.z0 hxv zv)
    exact c1.tail ⟨cons_adj' a02 _, r0 _ h.z0, r2 _ z1⟩
  have neg2Q : ∀ x, f (T i x) < 0 → T i x ≠ v →
      Conn (hamming (n + 1)) R (Fin.cons 2 x) (Fin.cons 2 z) :=
    fun x hx hxv => cT {x | f x < 0} R (fun x hx => r2 x hx) x z (h.neg _ _ hx z1 hxv z1v)
  have neg1 : ∀ x, 0 < f x → Conn (hamming (n + 1)) R (Fin.cons 1 x) (Fin.cons 2 z) := by
    intro x hx
    have c1 : Conn (hamming (n + 1)) R (Fin.cons 1 x) (Fin.cons 1 (T i (T i z))) :=
      conn_map (fun x => (Fin.cons 1 x : Fin (n + 1) → ZMod 3)) (fun _ _ => cons_adj 1)
        (fun x hx => r1 x hx) (h.pos x _ hx z2)
    have e : f (T i (T i (T i z))) < 0 := by rw [Tinv]; exact h.z0
    exact (c1.tail ⟨cons_adj' a12 _, r1 _ z2, r2 _ e⟩).trans
      (neg2Q _ e (by rw [Tinv]; exact zv))
  have neg2 : ∀ x, f (T i x) < 0 → Conn (hamming (n + 1)) R (Fin.cons 2 x) (Fin.cons 2 z) := by
    intro x hx
    by_cases hxv : T i x = v
    · have hx0 : 0 < f x := vadj x (hxv ▸ T_adj i x)
      exact Relation.ReflTransGen.head ⟨cons_adj' a12.symm x, r2 x hx, r1 x hx0⟩ (neg1 x hx0)
    · exact neg2Q x hx hxv
  have posAll : ∀ y, 0 < F y → Conn (hamming (n + 1)) Q y (Fin.cons 2 v) := by
    intro y
    obtain ⟨a, x, rfl⟩ : ∃ a x, y = (Fin.cons a x : Fin (n + 1) → ZMod 3) :=
      ⟨y 0, Fin.tail y, (Fin.cons_self_tail y).symm⟩
    rcases zcases a with rfl | rfl | rfl
    · rw [hF, ext0]; exact pos0 x
    · rw [hF, ext1]; exact fun hy => pos1 x (m2' x hy)
    · rw [hF, ext2]; exact fun hy => pos2 x ((mul_pos_iff_of_pos_left he).1 hy)
  have negAll : ∀ y, F y < 0 → y ≠ Fin.cons 0 v →
      Conn (hamming (n + 1)) R y (Fin.cons 2 z) := by
    intro y
    obtain ⟨a, x, rfl⟩ : ∃ a x, y = (Fin.cons a x : Fin (n + 1) → ZMod 3) :=
      ⟨y 0, Fin.tail y, (Fin.cons_self_tail y).symm⟩
    rcases zcases a with rfl | rfl | rfl
    · rw [hF, ext0]; exact fun hy hv => neg0 x hy (by rintro rfl; exact hv rfl)
    · rw [hF, ext1]; exact fun hy _ => neg1 x (m1' x hy)
    · rw [hF, ext2]; exact fun hy _ => neg2 x (by
        by_contra hc
        push Not at hc
        linarith [mul_nonneg he.le hc])
  refine ⟨F, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j y
    obtain ⟨a, x, rfl⟩ : ∃ a x, y = (Fin.cons a x : Fin (n + 1) → ZMod 3) :=
      ⟨y 0, Fin.tail y, (Fin.cons_self_tail y).symm⟩
    unfold line
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Fin.update_cons_zero]
      rw [sum_zmod3 _ 0]
      simp only [zero_add]
      rw [hF, ext0, ext1, ext2]; ring
    · simp only [← Fin.cons_update]
      have l1 := h.lines j x
      have l2 := line_T h.lines i j x
      unfold line at l1
      rcases zcases a with rfl | rfl | rfl
      · simp only [hF, ext0]; exact l1
      · simp only [hF, ext1]
        rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, l1, l2]; simp
      · simp only [hF, ext2]
        rw [← Finset.mul_sum, l2, mul_zero]
  · intro y
    obtain ⟨a, x, rfl⟩ : ∃ a x, y = (Fin.cons a x : Fin (n + 1) → ZMod 3) :=
      ⟨y 0, Fin.tail y, (Fin.cons_self_tail y).symm⟩
    rcases zcases a with rfl | rfl | rfl
    · rw [hF, ext0]; exact h.nz x
    · rw [hF, ext1]
      rcases lt_or_gt_of_ne (h.nz x) with h' | h'
      · exact (m2 x h').ne'
      · exact (m1 x h').ne
    · rw [hF, ext2]; exact mul_ne_zero he.ne' (h.nz _)
  · rw [hF, ext0]; exact h.neg_v
  · intro y hy
    obtain ⟨j, a, ha, rfl⟩ := (adj_iff _ _).1 hy
    revert ha
    refine Fin.cases ?_ (fun j => ?_) j
    · intro ha
      simp only [Fin.update_cons_zero]
      rcases zcases a with rfl | rfl | rfl
      · exact absurd rfl ha
      · exact q1 v h.neg_v
      · exact q2 v Tv
    · intro ha
      rw [← Fin.cons_update]
      exact q0 _ (h.iso _ ((adj_iff _ _).2 ⟨j, a, by simpa using ha, rfl⟩))
  · exact fun x y hx hy => conn_of_hub _ (posAll x hx) (posAll y hy)
  · exact fun x y hx hy hxv hyv => conn_of_hub _ (negAll x hx hxv) (negAll y hy hyv)
  · rw [hF, ext0]; exact h.z0
  · simp only [Fin.cons_succ, ← Fin.cons_update]
    rw [hF, ext0]; exact h.z1

theorem exists_good (m : ℕ) :
    ∃ (f : (Fin (m + 2) → ZMod 3) → ℝ) (v z : Fin (m + 2) → ZMod 3) (i : Fin (m + 2)),
      Good f v z i := by
  induction m with
  | zero => exact ⟨_, _, _, _, base_good⟩
  | succ m ih =>
    obtain ⟨f, v, z, i, h⟩ := ih
    obtain ⟨g, hg⟩ := h.step
    exact ⟨g, _, _, _, hg⟩

/-- The remaining case of Problem 3 of the paper: for every `n ≥ 2` the minimum number of strong
nodal domains of an eigenfunction of `H(n,3)` with eigenvalue `3n` is exactly `3`. -/
theorem min_SND (n : ℕ) (hn : 2 ≤ n) :
    IsLeast {k | ∃ f, IsEigenfunction (hamming n) (3 * n) f ∧ SND (hamming n) f = k} 3 := by
  constructor
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨f, v, z, i, h⟩ := exists_good m
    exact ⟨f, h.eigen, le_antisymm h.SND_le (three_le_SND hn h.eigen)⟩
  · rintro k ⟨f, hf, rfl⟩
    exact three_le_SND hn hf

/-- Conjecture 2 is false; it fails for every `n ≥ 3` by `min_SND`. -/
theorem solution : ¬ Statement := by
  intro H
  obtain ⟨f, hf, h3⟩ := (min_SND 3 (by norm_num)).1
  have := H 3 (by norm_num) f hf
  omega

end Swarm
