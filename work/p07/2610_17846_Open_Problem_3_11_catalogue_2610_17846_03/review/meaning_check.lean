import Mathlib

namespace Swarm

universe u v

/-- A Riesz space (real vector lattice) `E` is Archimedean if `inf_n x/n = 0` for every `x ≥ 0`.
(Mathlib's class `Archimedean` is a different, stronger notion.) -/
def RieszArchimedean (E : Type u) [AddCommGroup E] [Lattice E] [Module ℝ E] : Prop :=
  ∀ x : E, 0 ≤ x → IsGLB (Set.range fun n : ℕ => ((1 : ℝ) / ((n : ℝ) + 1)) • x) 0

/-- `x ⊥ y`, that is `|x| ∧ |y| = 0`. -/
def Disj {E : Type u} [AddCommGroup E] [Lattice E] (x y : E) : Prop := |x| ⊓ |y| = 0

/-- A band: a linear subspace which is solid (an order ideal) and contains the supremum of each of
its subsets whose supremum exists in `E`. -/
def IsBand {E : Type u} [AddCommGroup E] [Lattice E] [Module ℝ E] (B : Submodule ℝ E) : Prop :=
  (∀ x y : E, y ∈ B → |x| ≤ |y| → x ∈ B) ∧
  (∀ (S : Set E) (s : E), S ⊆ B → IsLUB S s → s ∈ B)

/-- A projection band: a band `B` with `E = B ⊕ Bᵈ`, where `Bᵈ` is the disjoint complement. -/
def IsProjectionBand {E : Type u} [AddCommGroup E] [Lattice E] [Module ℝ E]
    (B : Submodule ℝ E) : Prop :=
  IsBand B ∧ ∀ x : E, ∃ y z : E, y ∈ B ∧ (∀ b ∈ B, Disj z b) ∧ x = y + z

/-- Definition 2.1: `E` has a cofinal family of projection bands, i.e. every nonzero band contains
a nonzero projection band. -/
def HasCofinalProjectionBands (E : Type u) [AddCommGroup E] [Lattice E] [Module ℝ E] : Prop :=
  ∀ B : Submodule ℝ E, IsBand B → B ≠ ⊥ →
    ∃ D : Submodule ℝ E, IsProjectionBand D ∧ D ≠ ⊥ ∧ D ≤ B

/-- Definition 2.6 (ii): the net `x` order converges to `a`: there is a net `z ↓ 0`, possibly over
another directed set `Λ`, such that for every `β` one has `|x i - a| ≤ z β` for all large `i`. -/
def OrderConv {E : Type u} [AddCommGroup E] [Lattice E] {I : Type*} [Preorder I]
    (x : I → E) (a : E) : Prop :=
  ∃ (Λ : Type u) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·)) (_ : Nonempty Λ) (z : Λ → E),
    Antitone z ∧ IsGLB (Set.range z) 0 ∧ ∀ β : Λ, ∃ i₀ : I, ∀ i, i₀ ≤ i → |x i - a| ≤ z β

/-- Definition 2.7 (i): order continuity, for all nets `x_α → x`. The directed index sets range
over the universe of `X`; this only makes the hypothesis weaker, hence the theorem stronger. -/
def OrderCont {X : Type u} {Y : Type v} [AddCommGroup X] [Lattice X] [AddCommGroup Y] [Lattice Y]
    (T : X → Y) : Prop :=
  ∀ (I : Type u) [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I] (x : I → X) (a : X),
    OrderConv x a → OrderConv (fun i => T (x i)) (T a)

/-- Definition 2.3: orthogonally additive maps. -/
def OrthAdditive {X : Type u} {Y : Type v} [AddCommGroup X] [Lattice X] [AddCommGroup Y]
    (T : X → Y) : Prop :=
  ∀ x y : X, Disj x y → T (x + y) = T x + T y

/-- Order bounded maps: order bounded sets are mapped to order bounded sets. -/
def OrderBdd {X : Type u} {Y : Type v} [Lattice X] [Lattice Y] (T : X → Y) : Prop :=
  ∀ A : Set X, BddAbove A → BddBelow A → BddAbove (T '' A) ∧ BddBelow (T '' A)

/-- Theorem 3.9 of arXiv:2610.17846, the theorem about which Open Problem 3.11 asks whether it has
a proof in ZF: if `X` is an Archimedean Riesz space with a cofinal family of projection bands and
`Y` is an Archimedean Riesz space, then every order continuous orthogonally additive operator
`T : X → Y` is order bounded.
This proposition is the theorem itself. That the proof below uses no choice principle is a statement
about the argument on paper: it is NOT expressed here, and Lean/Mathlib itself uses choice. -/
def Statement : Prop :=
  ∀ (X : Type u) (Y : Type v)
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X] [IsOrderedModule ℝ X]
    [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y] [IsOrderedModule ℝ Y],
    RieszArchimedean X → RieszArchimedean Y → HasCofinalProjectionBands X →
    ∀ T : X → Y, OrthAdditive T → OrderCont T → OrderBdd T

section basic
variable {E : Type u} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

lemma inf_add_le' {a b c : E} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a ⊓ (b + c) ≤ a ⊓ b + a ⊓ c := by
  have h1 : a ⊓ (b + c) - c ≤ a ⊓ b := by
    refine le_inf ?_ ?_
    · exact (sub_le_self _ hc).trans inf_le_left
    · rw [sub_le_iff_le_add]; exact inf_le_right
  have h2 : a ⊓ (b + c) - a ⊓ b ≤ a ⊓ c := by
    refine le_inf ?_ ?_
    · exact (sub_le_self _ (le_inf ha hb)).trans inf_le_left
    · exact sub_le_iff_le_add'.mpr (sub_le_iff_le_add.mp h1)
  exact sub_le_iff_le_add'.mp h2

lemma inf_add_zero {a b c : E} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h1 : a ⊓ b = 0) (h2 : a ⊓ c = 0) : a ⊓ (b + c) = 0 := by
  refine le_antisymm ?_ (le_inf ha (add_nonneg hb hc))
  simpa [h1, h2] using inf_add_le' ha hb hc

lemma inf_nsmul_zero {a b : E} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ⊓ b = 0) (n : ℕ) :
    a ⊓ n • b = 0 := by
  induction n with
  | zero => simpa using ha
  | succ n ih => rw [succ_nsmul]; exact inf_add_zero ha (nsmul_nonneg hb n) hb ih h

lemma inf_zero_mono {a b a' b' : E} (ha : 0 ≤ a') (hb : 0 ≤ b') (h1 : a' ≤ a) (h2 : b' ≤ b)
    (h : a ⊓ b = 0) : a' ⊓ b' = 0 :=
  le_antisymm ((inf_le_inf h1 h2).trans h.le) (le_inf ha hb)

lemma add_eq_sup' {a b : E} (h : a ⊓ b = 0) : a + b = a ⊔ b := by
  rw [← inf_add_sup a b, h, zero_add]

/-- `a ∧ (b + c) = a ∧ b + a ∧ c` for disjoint `b, c`. -/
lemma inf_add_disj {a b c : E} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : b ⊓ c = 0) :
    a ⊓ (b + c) = a ⊓ b + a ⊓ c := by
  refine le_antisymm (inf_add_le' ha hb hc) ?_
  have : (a ⊓ b) ⊓ (a ⊓ c) = 0 :=
    inf_zero_mono (le_inf ha hb) (le_inf ha hc) inf_le_right inf_le_right h
  rw [add_eq_sup' this]
  exact sup_le (inf_le_inf le_rfl (le_add_of_nonneg_right hc))
    (inf_le_inf le_rfl (le_add_of_nonneg_left hb))

lemma pos_inf_neg (g : E) : (g ⊔ 0) ⊓ ((-g) ⊔ 0) = 0 := by
  have h : (g ⊔ 0) - ((-g) ⊔ 0) = g := by
    have := posPart_sub_negPart g
    simpa [posPart_def, negPart_def] using this
  have h2 : (g ⊔ 0) ⊓ ((-g) ⊔ 0) = ((g ⊔ 0) - ((-g) ⊔ 0)) ⊓ 0 + ((-g) ⊔ 0) := by
    rw [inf_add]; simp
  rw [h2, h]
  have h3 : (-g) ⊔ 0 = -(g ⊓ 0) := by rw [neg_inf]; simp
  rw [h3]; simp

/-- `n ((a - n d)⁺ ∧ d) ≤ a`. -/
lemma key {a d v : E} (ha : 0 ≤ a) (hd : 0 ≤ d) (n : ℕ) (hv0 : 0 ≤ v) (hv : v ≤ a - a ⊓ n • d) :
    n • (v ⊓ d) ≤ a := by
  set g := a - n • d with hg
  have h0 : a - a ⊓ n • d = g ⊔ 0 := by
    rw [sub_eq_add_neg, neg_inf, add_sup]; simp [hg, sub_eq_add_neg, sup_comm]
  have hvg : v ≤ g ⊔ 0 := h0 ▸ hv
  have hs0 : 0 ≤ v ⊓ d := le_inf hv0 hd
  have h1 : ((-g) ⊔ 0) ⊓ (v ⊓ d) = 0 := by
    have := pos_inf_neg g
    rw [inf_comm] at this
    exact inf_zero_mono le_sup_right hs0 le_rfl (inf_le_left.trans hvg) this
  have h2 := inf_nsmul_zero le_sup_right hs0 h1 n
  have hn0 : 0 ≤ n • (v ⊓ d) := nsmul_nonneg hs0 n
  have h3 : n • (v ⊓ d) ≤ a + ((-g) ⊔ 0) := by
    have : n • (v ⊓ d) ≤ n • d := nsmul_le_nsmul_right inf_le_right n
    refine this.trans ?_
    have h4 : -g ≤ (-g) ⊔ 0 := le_sup_left
    have : n • d = a + -g := by rw [hg]; abel
    rw [this]; exact add_le_add_right h4 a
  calc n • (v ⊓ d) = n • (v ⊓ d) ⊓ (a + ((-g) ⊔ 0)) := (inf_eq_left.mpr h3).symm
    _ ≤ n • (v ⊓ d) ⊓ a + n • (v ⊓ d) ⊓ ((-g) ⊔ 0) := inf_add_le' hn0 ha le_sup_right
    _ = n • (v ⊓ d) ⊓ a := by rw [inf_comm (n • (v ⊓ d)) ((-g) ⊔ 0), h2, add_zero]
    _ ≤ a := inf_le_right

lemma arch_zero [Module ℝ E] [IsOrderedModule ℝ E] (hE : RieszArchimedean E) {a v : E}
    (ha : 0 ≤ a) (hv : 0 ≤ v) (h : ∀ n : ℕ, n • v ≤ a) : v = 0 := by
  refine le_antisymm ((hE a ha).2 ?_) hv
  rintro _ ⟨n, rfl⟩
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 := h (n + 1)
  have h2 := smul_le_smul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1))
  have h3 : ((1 : ℝ) / ((n : ℝ) + 1)) • ((n + 1) • v) = v := by
    rw [← Nat.cast_smul_eq_nsmul ℝ (n + 1) v, smul_smul]
    push_cast
    rw [one_div_mul_cancel hpos.ne', one_smul]
  rwa [h3] at h2

/-- The index set: `n ∈ ℕ` and `u ∈ [0,c]` disjoint from `d`. -/
abbrev Idx (c d : E) := ℕ × {u : E // 0 ≤ u ∧ u ⊓ d = 0 ∧ u ≤ c}

lemma idx_directed {c d : E} (hd : 0 ≤ d) : IsDirected (Idx c d) (· ≤ ·) := by
  refine ⟨fun i j => ⟨(max i.1 j.1, ⟨i.2.1 ⊔ j.2.1, ?_, ?_, ?_⟩), ?_, ?_⟩⟩
  · exact i.2.2.1.trans le_sup_left
  · have h := inf_add_zero hd i.2.2.1 j.2.2.1 (by rw [inf_comm]; exact i.2.2.2.1)
      (by rw [inf_comm]; exact j.2.2.2.1)
    rw [inf_comm] at h
    refine inf_zero_mono (i.2.2.1.trans le_sup_left) hd ?_ le_rfl h
    exact sup_le (le_add_of_nonneg_right j.2.2.1) (le_add_of_nonneg_left i.2.2.1)
  · exact sup_le i.2.2.2.2 j.2.2.2.2
  · exact ⟨le_max_left _ _, Subtype.mk_le_mk.mpr le_sup_left⟩
  · exact ⟨le_max_right _ _, Subtype.mk_le_mk.mpr le_sup_right⟩

/-- `a ∧ n d + u ↑ a`, where `n → ∞` and `u` runs through the elements of `[0,a]` disjoint
from `d`. -/
lemma approx [Module ℝ E] [IsOrderedModule ℝ E] (hE : RieszArchimedean E) {a c d : E}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (hac : ∀ u, 0 ≤ u → u ⊓ d = 0 → (u ≤ c ↔ u ≤ a)) :
    OrderConv (fun i : Idx c d => a ⊓ i.1 • d + (i.2 : E)) a := by
  have hle : ∀ i : Idx c d, a ⊓ i.1 • d + (i.2 : E) ≤ a := by
    intro i
    have h1 : (a ⊓ i.1 • d) ⊓ (i.2 : E) = 0 := by
      have := inf_nsmul_zero i.2.2.1 hd i.2.2.2.1 i.1
      rw [inf_comm] at this
      exact inf_zero_mono (le_inf ha (nsmul_nonneg hd _)) i.2.2.1 inf_le_right le_rfl this
    rw [add_eq_sup' h1]
    exact sup_le inf_le_left ((hac _ i.2.2.1 i.2.2.2.1).1 i.2.2.2.2)
  have hmono : ∀ i j : Idx c d, i ≤ j → a ⊓ i.1 • d + (i.2 : E) ≤ a ⊓ j.1 • d + (j.2 : E) := by
    intro i j hij
    exact add_le_add (inf_le_inf le_rfl (nsmul_le_nsmul_left hd hij.1)) hij.2
  refine ⟨Idx c d, inferInstance, idx_directed hd, ⟨(0, ⟨0, le_rfl, by simpa using hd, hc⟩)⟩,
    fun i => a - (a ⊓ i.1 • d + (i.2 : E)), ?_, ⟨?_, ?_⟩, ?_⟩
  · intro i j hij; exact sub_le_sub_left (hmono i j hij) a
  · rintro _ ⟨i, rfl⟩; exact sub_nonneg.mpr (hle i)
  · intro w hw
    have hw' : ∀ i : Idx c d, w ⊔ 0 ≤ a - (a ⊓ i.1 • d + (i.2 : E)) := fun i =>
      sup_le (hw ⟨i, rfl⟩) (sub_nonneg.mpr (hle i))
    set v := w ⊔ 0 with hv
    have hv0 : 0 ≤ v := le_sup_right
    have hvd : v ⊓ d = 0 := by
      refine arch_zero hE ha (le_inf hv0 hd) fun n => ?_
      refine key ha hd n hv0 ?_
      simpa using hw' (n, ⟨0, le_rfl, by simpa using hd, hc⟩)
    have hk : ∀ k : ℕ, k • v ≤ a := by
      intro k
      induction k with
      | zero => simpa using ha
      | succ k ih =>
        have h1 : (k • v) ⊓ d = 0 := by
          rw [inf_comm]; exact inf_nsmul_zero hd hv0 (by rw [inf_comm]; exact hvd) k
        have h0 := nsmul_nonneg hv0 k
        have h2 := hw' (0, ⟨k • v, h0, h1, (hac _ h0 h1).2 ih⟩)
        have h3 : v ≤ a - k • v := by simpa [ha] using h2
        rw [succ_nsmul, add_comm]
        exact le_sub_iff_add_le.mp h3
    have := arch_zero hE ha hv0 hk
    exact le_sup_left.trans this.le
  · intro i
    refine ⟨i, fun j hij => ?_⟩
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hle j))]
    exact sub_le_sub_left (hmono i j hij) a

/-- If four order convergent nets satisfy `p i + q i = r i + s i` for all `i`, then so do their
limits. -/
lemma limit_identity {I : Type*} [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    {p q r s : I → E} {a b c d : E} (hp : OrderConv p a) (hq : OrderConv q b)
    (hr : OrderConv r c) (hs : OrderConv s d) (h : ∀ i, p i + q i = r i + s i) :
    a + b = c + d := by
  obtain ⟨Λ₁, _, _, _, z₁, _, g₁, e₁⟩ := hp
  obtain ⟨Λ₂, _, _, _, z₂, _, g₂, e₂⟩ := hq
  obtain ⟨Λ₃, _, _, _, z₃, _, g₃, e₃⟩ := hr
  obtain ⟨Λ₄, _, _, _, z₄, _, g₄, e₄⟩ := hs
  have main : ∀ i j k l, |(a + b) - (c + d)| ≤ z₁ i + z₂ j + z₃ k + z₄ l := by
    intro i j k l
    obtain ⟨i₁, h₁⟩ := e₁ i
    obtain ⟨i₂, h₂⟩ := e₂ j
    obtain ⟨i₃, h₃⟩ := e₃ k
    obtain ⟨i₄, h₄⟩ := e₄ l
    obtain ⟨m₁, a₁, a₂⟩ := exists_ge_ge i₁ i₂
    obtain ⟨m₂, a₃, a₄⟩ := exists_ge_ge i₃ i₄
    obtain ⟨m, b₁, b₂⟩ := exists_ge_ge m₁ m₂
    have k₁ := h₁ m (a₁.trans b₁)
    have k₂ := h₂ m (a₂.trans b₁)
    have k₃ := h₃ m (a₃.trans b₂)
    have k₄ := h₄ m (a₄.trans b₂)
    have e : (a + b) - (c + d) = -(p m - a) + -(q m - b) + (r m - c) + (s m - d) := by
      have : (a + b) - (c + d) = -(p m - a) + -(q m - b) + (r m - c) + (s m - d)
        + ((p m + q m) - (r m + s m)) := by abel
      rw [this, h m, sub_self, add_zero]
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ?_ ?_)) k₃)) k₄)
    · rwa [abs_neg]
    · rwa [abs_neg]
  set t := |(a + b) - (c + d)| with ht
  have s1 : ∀ j k l, t ≤ z₂ j + z₃ k + z₄ l := by
    intro j k l
    have : t - (z₂ j + z₃ k + z₄ l) ≤ 0 := by
      refine g₁.2 ?_
      rintro _ ⟨i, rfl⟩
      rw [sub_le_iff_le_add]
      calc t ≤ _ := main i j k l
        _ = _ := by abel
    exact sub_nonpos.mp this
  have s2 : ∀ k l, t ≤ z₃ k + z₄ l := by
    intro k l
    have : t - (z₃ k + z₄ l) ≤ 0 := by
      refine g₂.2 ?_
      rintro _ ⟨i, rfl⟩
      rw [sub_le_iff_le_add]
      calc t ≤ _ := s1 i k l
        _ = _ := by abel
    exact sub_nonpos.mp this
  have s3 : ∀ l, t ≤ z₄ l := by
    intro l
    have : t - z₄ l ≤ 0 := by
      refine g₃.2 ?_
      rintro _ ⟨i, rfl⟩
      rw [sub_le_iff_le_add]
      exact s2 i l
    exact sub_nonpos.mp this
  have s4 : t ≤ 0 := g₄.2 (by rintro _ ⟨i, rfl⟩; exact s3 i)
  have : (a + b) - (c + d) = 0 := by
    exact le_antisymm ((le_abs_self _).trans s4) (neg_nonpos.mp ((neg_le_abs _).trans s4))
  exact sub_eq_zero.mp this

end basic

section main
variable {X : Type u} {Y : Type v}
  [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X] [IsOrderedModule ℝ X]
  [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y]

lemma split3 {T : X → Y} (hT : OrthAdditive T) {α β γ : X} (h1 : 0 ≤ α) (h2 : 0 ≤ β)
    (h3 : 0 ≤ γ) (h12 : α ⊓ β = 0) (h13 : γ ⊓ α = 0) (h23 : γ ⊓ β = 0) :
    T (α + β + γ) = T α + T β + T γ := by
  rw [hT (α + β) γ, hT α β]
  · rw [Disj, abs_of_nonneg h1, abs_of_nonneg h2, h12]
  · rw [Disj, abs_of_nonneg (add_nonneg h1 h2), abs_of_nonneg h3, inf_comm]
    exact inf_add_zero h3 h1 h2 h13 h23

/-- The valuation identity `T(x ∨ y) + T(x ∧ y) = T x + T y` on the positive cone. -/
lemma valuation (hX : RieszArchimedean X) {T : X → Y} (hT : OrthAdditive T) (hc : OrderCont T)
    {x y : X} (hx : 0 ≤ x) (hy : 0 ≤ y) : T (x ⊔ y) + T (x ⊓ y) = T x + T y := by
  set p := (x - y) ⊔ 0 with hp
  set q := (y - x) ⊔ 0 with hq
  have hp0 : 0 ≤ p := le_sup_right
  have hq0 : 0 ≤ q := le_sup_right
  have hpq : p ⊓ q = 0 := by
    have := pos_inf_neg (x - y)
    rwa [neg_sub] at this
  have hd0 : 0 ≤ p + q := add_nonneg hp0 hq0
  have hxy0 : 0 ≤ x ⊓ y := le_inf hx hy
  have hxp : x ≤ y + p := by
    have : x - y ≤ p := le_sup_left
    rwa [sub_le_iff_le_add, add_comm] at this
  have hyq : y ≤ x + q := by
    have : y - x ≤ q := le_sup_left
    rwa [sub_le_iff_le_add, add_comm] at this
  -- elements below `a + r` and disjoint from `r` are below `a`
  have drop : ∀ {w a r : X}, 0 ≤ w → 0 ≤ a → 0 ≤ r → w ⊓ r = 0 → w ≤ a + r → w ≤ a := by
    intro w a r hw ha hr h1 h2
    calc w = w ⊓ (a + r) := (inf_eq_left.mpr h2).symm
      _ ≤ w ⊓ a + w ⊓ r := inf_add_le' hw ha hr
      _ = w ⊓ a := by rw [h1, add_zero]
      _ ≤ a := inf_le_right
  have udp : ∀ {w : X}, 0 ≤ w → w ⊓ (p + q) = 0 → w ⊓ p = 0 := fun hw h =>
    inf_zero_mono hw hp0 le_rfl (le_add_of_nonneg_right hq0) h
  have udq : ∀ {w : X}, 0 ≤ w → w ⊓ (p + q) = 0 → w ⊓ q = 0 := fun hw h =>
    inf_zero_mono hw hq0 le_rfl (le_add_of_nonneg_left hp0) h
  have ux : ∀ w, 0 ≤ w → w ⊓ (p + q) = 0 → (w ≤ x ⊓ y ↔ w ≤ x) := fun w hw h =>
    ⟨fun k => k.trans inf_le_left, fun k => le_inf k (drop hw hy hp0 (udp hw h) (k.trans hxp))⟩
  have uy : ∀ w, 0 ≤ w → w ⊓ (p + q) = 0 → (w ≤ x ⊓ y ↔ w ≤ y) := fun w hw h =>
    ⟨fun k => k.trans inf_le_right, fun k => le_inf (drop hw hx hq0 (udq hw h) (k.trans hyq)) k⟩
  have us : ∀ w, 0 ≤ w → w ⊓ (p + q) = 0 → (w ≤ x ⊓ y ↔ w ≤ x ⊔ y) := fun w hw h =>
    ⟨fun k => k.trans (inf_le_left.trans le_sup_left), fun k => (ux w hw h).2
      (drop hw hx hq0 (udq hw h) (k.trans (sup_le (le_add_of_nonneg_right hq0) hyq)))⟩
  have hs0 : 0 ≤ x ⊔ y := hx.trans le_sup_left
  have : IsDirected (Idx (x ⊓ y) (p + q)) (· ≤ ·) := idx_directed hd0
  have : Nonempty (Idx (x ⊓ y) (p + q)) := ⟨(0, ⟨0, le_rfl, by simpa using hd0, hxy0⟩)⟩
  have cx := hc _ _ _ (approx hX hx hxy0 hd0 ux)
  have cy := hc _ _ _ (approx hX hy hxy0 hd0 uy)
  have cs := hc _ _ _ (approx hX hs0 hxy0 hd0 us)
  have ci := hc _ _ _ (approx hX hxy0 hxy0 hd0 (fun _ _ _ => Iff.rfl))
  refine limit_identity cs ci cx cy ?_
  rintro ⟨n, w, hw, hwd, hwc⟩
  have np0 : 0 ≤ n • p := nsmul_nonneg hp0 n
  have nq0 : 0 ≤ n • q := nsmul_nonneg hq0 n
  have wp : w ⊓ n • p = 0 := inf_nsmul_zero hw hp0 (udp hw hwd) n
  have wq : w ⊓ n • q = 0 := inf_nsmul_zero hw hq0 (udq hw hwd) n
  have h1 : p ⊓ n • q = 0 := inf_nsmul_zero hp0 hq0 hpq n
  have npq : n • p ⊓ n • q = 0 := by
    rw [inf_comm]; exact inf_nsmul_zero nq0 hp0 (by rw [inf_comm]; exact h1) n
  have h2 : n • p ⊓ q = 0 := by
    rw [inf_comm]; exact inf_nsmul_zero hq0 hp0 (by rw [inf_comm]; exact hpq) n
  have dec : ∀ a : X, 0 ≤ a →
      T (a ⊓ n • (p + q) + w) = T (a ⊓ n • p) + T (a ⊓ n • q) + T w := by
    intro a ha
    rw [nsmul_add, inf_add_disj ha np0 nq0 npq]
    refine split3 hT (le_inf ha np0) (le_inf ha nq0) hw ?_ ?_ ?_
    · exact inf_zero_mono (le_inf ha np0) (le_inf ha nq0) inf_le_right inf_le_right npq
    · exact inf_zero_mono hw (le_inf ha np0) le_rfl inf_le_right wp
    · exact inf_zero_mono hw (le_inf ha nq0) le_rfl inf_le_right wq
  -- on the part `n p` we have `y ≤ x`, on the part `n q` we have `x ≤ y`
  have yp : y ⊓ n • p ≤ x := by
    refine drop (le_inf hy np0) hx hq0 ?_ (inf_le_left.trans hyq)
    exact inf_zero_mono (le_inf hy np0) hq0 inf_le_right le_rfl h2
  have xq : x ⊓ n • q ≤ y := by
    refine drop (le_inf hx nq0) hy hp0 ?_ (inf_le_left.trans hxp)
    refine inf_zero_mono (le_inf hx nq0) hp0 inf_le_right le_rfl ?_
    rw [inf_comm]; exact h1
  have sp : (x ⊔ y) ⊓ n • p = x ⊓ n • p := by
    refine le_antisymm (le_inf ?_ inf_le_right) (inf_le_inf le_sup_left le_rfl)
    refine drop (le_inf hs0 np0) hx hq0 ?_
      (inf_le_left.trans (sup_le (le_add_of_nonneg_right hq0) hyq))
    exact inf_zero_mono (le_inf hs0 np0) hq0 inf_le_right le_rfl h2
  have sq : (x ⊔ y) ⊓ n • q = y ⊓ n • q := by
    refine le_antisymm (le_inf ?_ inf_le_right) (inf_le_inf le_sup_right le_rfl)
    refine drop (le_inf hs0 nq0) hy hp0 ?_
      (inf_le_left.trans (sup_le hxp (le_add_of_nonneg_right hp0)))
    refine inf_zero_mono (le_inf hs0 nq0) hp0 inf_le_right le_rfl ?_
    rw [inf_comm]; exact h1
  have ip : (x ⊓ y) ⊓ n • p = y ⊓ n • p :=
    le_antisymm (inf_le_inf inf_le_right le_rfl)
      (le_inf (le_inf yp inf_le_left) inf_le_right)
  have iq : (x ⊓ y) ⊓ n • q = x ⊓ n • q :=
    le_antisymm (inf_le_inf inf_le_left le_rfl)
      (le_inf (le_inf inf_le_left xq) inf_le_right)
  show T ((x ⊔ y) ⊓ n • (p + q) + w) + T ((x ⊓ y) ⊓ n • (p + q) + w)
    = T (x ⊓ n • (p + q) + w) + T (y ⊓ n • (p + q) + w)
  rw [dec _ hs0, dec _ hxy0, dec _ hx, dec _ hy, sp, sq, ip, iq]
  abel

/-- The index set for local boundedness at `c`: a number `n` and a point within `e/(n+1)`
of `c`. -/
structure LIdx (c e : X) where
  n : ℕ
  pt : X
  near : |pt - c| ≤ ((1 : ℝ) / ((n : ℝ) + 1)) • e

instance (c e : X) : Preorder (LIdx c e) where
  le i j := i = j ∨ i.n < j.n
  le_refl i := Or.inl rfl
  le_trans i j k h1 h2 := by
    rcases h1 with rfl | h1
    · exact h2
    · rcases h2 with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (h1.trans h2)

lemma frac_mono {e : X} (he : 0 ≤ e) {m n : ℕ} (h : m ≤ n) :
    ((1 : ℝ) / ((n : ℝ) + 1)) • e ≤ ((1 : ℝ) / ((m : ℝ) + 1)) • e := by
  refine smul_le_smul_of_nonneg_right ?_ he
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)

/-- An order continuous map is bounded on an order interval `[c - e/(n+1), c + e/(n+1)]`. -/
lemma local_bdd (hX : RieszArchimedean X) {T : X → Y} (hc : OrderCont T) (c : X) {e : X}
    (he : 0 ≤ e) : ∃ (n : ℕ) (w : Y), ∀ x, |x - c| ≤ ((1 : ℝ) / ((n : ℝ) + 1)) • e → |T x| ≤ w := by
  have hz : ∀ n : ℕ, |c - c| ≤ ((1 : ℝ) / ((n : ℝ) + 1)) • e := fun n => by
    rw [sub_self, abs_zero]; exact smul_nonneg (by positivity) he
  have : Nonempty (LIdx c e) := ⟨⟨0, c, hz 0⟩⟩
  have : IsDirected (LIdx c e) (· ≤ ·) :=
    ⟨fun i j => ⟨⟨max i.n j.n + 1, c, hz _⟩, Or.inr (Nat.lt_succ_of_le (le_max_left _ _)),
      Or.inr (Nat.lt_succ_of_le (le_max_right _ _))⟩⟩
  have conv : OrderConv (fun i : LIdx c e => i.pt) c := by
    refine ⟨ULift ℕ, inferInstance, inferInstance, inferInstance,
      fun n => ((1 : ℝ) / ((n.down : ℝ) + 1)) • e, fun m n h => frac_mono he h, ?_, ?_⟩
    · have := hX e he
      convert this using 1
      ext x; constructor
      · rintro ⟨n, rfl⟩; exact ⟨n.down, rfl⟩
      · rintro ⟨n, rfl⟩; exact ⟨⟨n⟩, rfl⟩
    · intro n
      refine ⟨⟨n.down, c, hz _⟩, fun i hi => ?_⟩
      have : n.down ≤ i.n := by
        rcases hi with h | h
        · rw [← h]
        · exact le_of_lt h
      exact i.near.trans (frac_mono he this)
  obtain ⟨Λ, _, _, hne, z, _, _, hz'⟩ := hc _ _ _ conv
  obtain ⟨β⟩ := hne
  obtain ⟨i₀, h₀⟩ := hz' β
  refine ⟨i₀.n + 1, z β + |T c|, fun x hx => ?_⟩
  have h1 : |T x - T c| ≤ z β := h₀ ⟨i₀.n + 1, x, hx⟩ (Or.inr (Nat.lt_succ_self _))
  calc |T x| = |(T x - T c) + T c| := by rw [sub_add_cancel]
    _ ≤ |T x - T c| + |T c| := abs_add_le _ _
    _ ≤ _ := by gcongr

lemma abs_sub_le_of {x c r : X} (h1 : c - r ≤ x) (h2 : x ≤ c + r) : |x - c| ≤ r := by
  refine abs_le'.mpr ⟨?_, ?_⟩
  · rw [sub_le_iff_le_add, add_comm]; exact h2
  · rw [neg_sub, sub_le_comm]; exact h1

/-- `T` is bounded on `[0, e]`. -/
lemma bdd_pos (hX : RieszArchimedean X) {T : X → Y} (hT : OrthAdditive T) (hc : OrderCont T)
    {e : X} (he : 0 ≤ e) : ∃ w : Y, ∀ x, 0 ≤ x → x ≤ e → |T x| ≤ w := by
  let S : Set ℝ := {s | 0 ≤ s ∧ s ≤ 1 ∧ ∃ w : Y, ∀ x, 0 ≤ x → x ≤ s • e → |T x| ≤ w}
  have h0 : (0 : ℝ) ∈ S := by
    refine ⟨le_rfl, zero_le_one, |T 0|, fun x h1 h2 => ?_⟩
    rw [zero_smul] at h2
    rw [le_antisymm h2 h1]
  have hb : BddAbove S := ⟨1, fun s hs => hs.2.1⟩
  set σ := sSup S with hσ
  have hσ0 : 0 ≤ σ := le_csSup hb h0
  have hσ1 : σ ≤ 1 := csSup_le ⟨0, h0⟩ fun s hs => hs.2.1
  obtain ⟨n, w, hw⟩ := local_bdd hX hc (σ • e) he
  set δ : ℝ := 1 / ((n : ℝ) + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨s, hs, hsσ⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ (show σ - δ < sSup S by linarith)
  have hsle : s ≤ σ := le_csSup hb hs
  obtain ⟨hs0, hs1, w', hw'⟩ := hs
  have near : ∀ x, s • e ≤ x → x ≤ (min (σ + δ) 1) • e → |T x| ≤ w := by
    intro x h1 h2
    refine hw x (abs_sub_le_of ?_ ?_)
    · rw [← sub_smul]
      exact (smul_le_smul_of_nonneg_right hsσ.le he).trans h1
    · rw [← add_smul]
      exact h2.trans (smul_le_smul_of_nonneg_right (min_le_left _ _) he)
  have hst : s ≤ min (σ + δ) 1 := le_min (by linarith) hs1
  have ht : min (σ + δ) 1 ∈ S := by
    refine ⟨hs0.trans hst, min_le_right _ _, w + w' + |T (s • e)|, fun x h1 h2 => ?_⟩
    have hse : 0 ≤ s • e := smul_nonneg hs0 he
    have hv := valuation hX hT hc h1 hse
    have e1 : T x = T (x ⊔ s • e) + T (x ⊓ s • e) + -T (s • e) := by rw [hv]; abel
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · exact near _ le_sup_right (sup_le h2 (smul_le_smul_of_nonneg_right hst he))
    · exact hw' _ (le_inf h1 hse) inf_le_right
    · rw [abs_neg]
  have h1 : min (σ + δ) 1 = 1 := by
    have := le_csSup hb ht
    rcases min_choice (σ + δ) 1 with h | h
    · rw [h] at this; linarith
    · exact h
  rw [h1] at ht
  obtain ⟨_, _, w₁, hw₁⟩ := ht
  exact ⟨w₁, fun x a b => hw₁ x a (by rwa [one_smul])⟩

/-- The general theorem: no assumption on bands is needed. (This is the affirmative answer to Open
Problem 3.10 of the paper.) -/
theorem general (hX : RieszArchimedean X) {T : X → Y} (hT : OrthAdditive T) (hc : OrderCont T) :
    OrderBdd T := by
  have hT' : OrthAdditive (fun x => T (-x)) := by
    intro x y h
    show T (-(x + y)) = _
    rw [neg_add, hT]
    simpa [Disj] using h
  have hc' : OrderCont (fun x => T (-x)) := by
    intro I _ _ _ x a h
    refine hc I (fun i => -x i) (-a) ?_
    obtain ⟨Λ, i1, i2, i3, z, z1, z2, z3⟩ := h
    refine ⟨Λ, i1, i2, i3, z, z1, z2, fun β => ?_⟩
    obtain ⟨i₀, h₀⟩ := z3 β
    refine ⟨i₀, fun i hi => ?_⟩
    rw [show -x i - -a = -(x i - a) by abel, abs_neg]
    exact h₀ i hi
  rintro A ⟨b, hb⟩ ⟨a, ha⟩
  have he : 0 ≤ |a| + |b| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  obtain ⟨w₁, h₁⟩ := bdd_pos hX hT hc he
  obtain ⟨w₂, h₂⟩ := bdd_pos hX hT' hc' he
  have key : ∀ x ∈ A, |T x| ≤ w₁ + w₂ := by
    intro x hx
    have x1 : x ≤ |a| + |b| :=
      (hb hx).trans ((le_abs_self b).trans (le_add_of_nonneg_left (abs_nonneg _)))
    have x2 : -x ≤ |a| + |b| :=
      (neg_le_neg (ha hx)).trans ((neg_le_abs a).trans (le_add_of_nonneg_right (abs_nonneg _)))
    have d : x = (x ⊔ 0) + -((-x) ⊔ 0) := by
      have := posPart_sub_negPart x
      simpa [posPart_def, negPart_def, sub_eq_add_neg] using this.symm
    have t : T x = T (x ⊔ 0) + T (-((-x) ⊔ 0)) := by
      conv_lhs => rw [d]
      refine hT _ _ ?_
      rw [Disj, abs_neg, abs_of_nonneg (le_sup_right : 0 ≤ x ⊔ 0),
        abs_of_nonneg (le_sup_right : 0 ≤ (-x) ⊔ 0)]
      exact pos_inf_neg x
    rw [t]
    exact (abs_add_le _ _).trans (add_le_add (h₁ _ le_sup_right (sup_le x1 he))
      (h₂ _ le_sup_right (sup_le x2 he)))
  constructor
  · refine ⟨w₁ + w₂, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (le_abs_self _).trans (key x hx)
  · refine ⟨-(w₁ + w₂), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact neg_le.mp ((neg_le_abs _).trans (key x hx))

end main

/-- Theorem 3.9 holds; the hypothesis on projection bands and the Archimedean property of `Y` are
not used. -/
theorem solution : Statement.{u, v} := by
  intro X Y _ _ _ _ _ _ _ _ _ _ hX _ _ T hT hc
  exact general hX hT hc

end Swarm

/-! Reviewer's additions (meaning check). -/
namespace Swarm

universe u v

/-- Theorem 3.9 without the hypothesis on projection bands (Open Problem 3.10). -/
def StatementGeneral : Prop :=
  ∀ (X : Type u) (Y : Type v)
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X] [IsOrderedModule ℝ X]
    [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y] [IsOrderedModule ℝ Y],
    RieszArchimedean X → RieszArchimedean Y →
    ∀ T : X → Y, OrthAdditive T → OrderCont T → OrderBdd T

theorem statementGeneral : StatementGeneral.{u, v} := by
  intro X Y _ _ _ _ _ _ _ _ _ _ hX _ T hT hc
  exact general hX hT hc

/-- The accepted statement is a special case of it. -/
theorem general_imp : StatementGeneral.{u, v} → Statement.{u, v} :=
  fun h X Y _ _ _ _ _ _ _ _ _ _ hX hY _ => h X Y hX hY

/-- The universe of the dominating net in `OrderConv` is harmless: a dominating net over a directed
set in any universe gives one over a set of elements of `E`. -/
theorem orderConv_of_any {E : Type u} [AddCommGroup E] [Lattice E] {I : Type*} [Preorder I]
    (x : I → E) (a : E) (Λ : Type*) [Preorder Λ] [IsDirected Λ (· ≤ ·)] [Nonempty Λ] (z : Λ → E)
    (hz : Antitone z) (h0 : IsGLB (Set.range z) 0)
    (h : ∀ β, ∃ i₀ : I, ∀ i, i₀ ≤ i → |x i - a| ≤ z β) : OrderConv x a := by
  refine ⟨(Set.range z)ᵒᵈ, inferInstance, ⟨?_⟩, ?_, fun p => (OrderDual.ofDual p).1, ?_, ?_, ?_⟩
  · rintro ⟨_, b, rfl⟩ ⟨_, c, rfl⟩
    obtain ⟨d, h1, h2⟩ := exists_ge_ge b c
    exact ⟨OrderDual.toDual ⟨z d, d, rfl⟩, hz h1, hz h2⟩
  · exact ⟨OrderDual.toDual ⟨z (Classical.arbitrary Λ), _, rfl⟩⟩
  · intro p q hpq; exact hpq
  · convert h0 using 1
    ext y; constructor
    · rintro ⟨p, rfl⟩; exact (OrderDual.ofDual p).2
    · rintro ⟨b, rfl⟩; exact ⟨OrderDual.toDual ⟨z b, b, rfl⟩, rfl⟩
  · rintro ⟨_, b, rfl⟩; exact h b

/-- `OrderBdd` is boundedness of images of subsets of order intervals. -/
theorem orderBdd_iff {X : Type u} {Y : Type v} [Lattice X] [Lattice Y] [Nonempty X] (T : X → Y) :
    OrderBdd T ↔ ∀ a b : X, ∃ c d : Y, T '' Set.Icc a b ⊆ Set.Icc c d := by
  constructor
  · intro h a b
    obtain ⟨⟨d, hd⟩, ⟨c, hc⟩⟩ := h (Set.Icc a b) bddAbove_Icc bddBelow_Icc
    exact ⟨c, d, fun y hy => ⟨hc hy, hd hy⟩⟩
  · rintro h A ⟨b, hb⟩ ⟨a, ha⟩
    obtain ⟨c, d, hcd⟩ := h a b
    have hA : T '' A ⊆ Set.Icc c d :=
      (Set.image_mono (show A ⊆ Set.Icc a b from fun x hx => ⟨ha hx, hb hx⟩)).trans hcd
    exact ⟨⟨d, fun y hy => (hA hy).2⟩, ⟨c, fun y hy => (hA hy).1⟩⟩

#print axioms statementGeneral
#print axioms orderConv_of_any
#print axioms orderBdd_iff
end Swarm
