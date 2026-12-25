import Mathlib

namespace Swarm

open CoxeterSystem

section Definitions

variable {B : Type} [Fintype B] [DecidableEq B]

/-- The Gram matrix of the standard symmetric bilinear form of the geometric representation:
`(α_i, α_j) = -cos (π / m_ij)`, read as `-1` when `m_ij = ∞` (Mathlib encodes `∞` as `0`). -/
noncomputable def gram (M : CoxeterMatrix B) (i j : B) : ℝ :=
  if M i j = 0 then -1 else -Real.cos (Real.pi / (M i j : ℝ))

/-- The simple reflection `v ↦ v - 2 (α_i, v) α_i` of the geometric representation, on the space
`B → ℝ` with basis the simple roots `α_i = Pi.single i 1`. -/
noncomputable def simpleRefl (M : CoxeterMatrix B) (i : B) (v : B → ℝ) : B → ℝ :=
  v - (2 * ∑ j, gram M i j * v j) • (Pi.single i 1 : B → ℝ)

/-- The action of the element `s_{i₁} ⋯ s_{i_k}` on the geometric representation, for a word
`[i₁, …, i_k]`. -/
noncomputable def wordAct (M : CoxeterMatrix B) (ω : List B) (v : B → ℝ) : B → ℝ :=
  ω.foldr (simpleRefl M) v

/-- `RootRefl cs α t`: `α` is a root and `t = s_α` is its reflection. That is, for some
`w = s_{i₁} ⋯ s_{i_k}` in `W` and some simple root `α_i`, `α = w α_i` and `t = w s_i w⁻¹`. -/
def RootRefl {M : CoxeterMatrix B} {W : Type} [Group W] (cs : CoxeterSystem M W)
    (α : B → ℝ) (t : W) : Prop :=
  ∃ (ω : List B) (i : B), α = wordAct M ω (Pi.single i 1) ∧
    t = cs.wordProd ω * cs.simple i * (cs.wordProd ω)⁻¹

/-- The set `Φ⁺` of positive roots: the roots `w α_i` with nonnegative coordinates in the basis of
simple roots. -/
def posRoots (M : CoxeterMatrix B) : Set (B → ℝ) :=
  {α | (∃ (ω : List B) (i : B), α = wordAct M ω (Pi.single i 1)) ∧ ∀ j, 0 ≤ α j}

/-- `A` is 2-closed: `α, β ∈ A`, `a, b ≥ 0` and `a α + b β ∈ Φ⁺` imply `a α + b β ∈ A`. -/
def TwoClosed (M : CoxeterMatrix B) (A : Set (B → ℝ)) : Prop :=
  ∀ α ∈ A, ∀ β ∈ A, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    a • α + b • β ∈ posRoots M → a • α + b • β ∈ A

/-- The 2-closure of `A ⊆ Φ⁺`: the intersection of all 2-closed subsets of `Φ⁺` containing `A`. -/
def twoClosure (M : CoxeterMatrix B) (A : Set (B → ℝ)) : Set (B → ℝ) :=
  ⋂₀ {C | C ⊆ posRoots M ∧ TwoClosed M C ∧ A ⊆ C}

/-- The Bruhat preclosure of `A ⊆ Φ⁺`: the positive roots `β` for which there are reflections
`t₁, …, t_m` of roots in `A` with `s_β = t₁ ⋯ t_m` and
`ℓ(t₁ ⋯ t_r) < ℓ(t₁ ⋯ t_{r+1})` for `0 ≤ r ≤ m - 1`. -/
def bruhatPreclosure {M : CoxeterMatrix B} {W : Type} [Group W] (cs : CoxeterSystem M W)
    (A : Set (B → ℝ)) : Set (B → ℝ) :=
  {β | β ∈ posRoots M ∧ ∃ L : List W, (∀ t ∈ L, ∃ α ∈ A, RootRefl cs α t) ∧
    RootRefl cs β L.prod ∧
    ∀ r < L.length, cs.length (L.take r).prod < cs.length (L.take (r + 1)).prod}

end Definitions

/-- Conjecture 4.1 of Ming Yean Lim, "On inversion sets of joins in weak Bruhat order"
(arXiv:2609.25395): for every Coxeter system `(W, S)` (of finite rank) and every set `A` of
reflections, identified with a set of positive roots, the Bruhat preclosure of `A` is contained in
the 2-closure of `A`. -/
def Statement : Prop :=
  ∀ (B : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (W : Type) [Group W]
    (cs : CoxeterSystem M W) (A : Set (B → ℝ)), A ⊆ posRoots M →
    bruhatPreclosure cs A ⊆ twoClosure M A

/-! ### The counterexample: `W = ⟨a, b, c | a², b², c², (ac)²⟩` -/

/-- Coxeter matrix with `m₀₁ = m₁₂ = ∞`, `m₀₂ = 2`. -/
def M₀ : CoxeterMatrix (Fin 3) where
  M := !![1, 0, 2; 0, 1, 0; 2, 0, 1]
  isSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  diagonal := by decide
  off_diagonal := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide

/-- The simple reflections in integer coordinates. -/
def sZ (i : Fin 3) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  match i with
  | 0 => (-v.1 + 2 * v.2.1, v.2.1, v.2.2)
  | 1 => (v.1, -v.2.1 + 2 * v.1 + 2 * v.2.2, v.2.2)
  | 2 => (v.1, v.2.1, -v.2.2 + 2 * v.2.1)

/-- Action of a word in integer coordinates. -/
def aZ (ω : List (Fin 3)) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := ω.foldr sZ v

/-- Integer simple roots. -/
def eZ (i : Fin 3) : ℤ × ℤ × ℤ :=
  match i with
  | 0 => (1, 0, 0)
  | 1 => (0, 1, 0)
  | 2 => (0, 0, 1)

/-- Integer vectors as real vectors. -/
def toR (v : ℤ × ℤ × ℤ) : Fin 3 → ℝ := ![(v.1 : ℝ), (v.2.1 : ℝ), (v.2.2 : ℝ)]

/-- Half the norm. -/
def nZ (v : ℤ × ℤ × ℤ) : ℤ :=
  v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 - 2 * v.1 * v.2.1 - 2 * v.2.1 * v.2.2

lemma toR_eZ (i : Fin 3) : toR (eZ i) = Pi.single i 1 := by
  ext j; fin_cases i <;> fin_cases j <;> simp [toR, eZ]

lemma simpleRefl_toR (i : Fin 3) (v : ℤ × ℤ × ℤ) :
    simpleRefl M₀ i (toR v) = toR (sZ i v) := by
  have h (i j : Fin 3) : gram M₀ i j = !![(1:ℝ), -1, 0; -1, 1, -1; 0, -1, 1] i j := by
    fin_cases i <;> fin_cases j <;> simp [gram, M₀]
  ext j
  simp only [simpleRefl, h, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [toR, sZ] <;> ring

lemma wordAct_toR (ω : List (Fin 3)) (v : ℤ × ℤ × ℤ) :
    wordAct M₀ ω (toR v) = toR (aZ ω v) := by
  induction ω with
  | nil => rfl
  | cons i ω ih =>
    change simpleRefl M₀ i (wordAct M₀ ω (toR v)) = _
    rw [ih, simpleRefl_toR]; rfl

lemma nZ_sZ (i : Fin 3) (v : ℤ × ℤ × ℤ) : nZ (sZ i v) = nZ v := by
  fin_cases i <;> simp [nZ, sZ] <;> ring

lemma nZ_aZ (ω : List (Fin 3)) (v : ℤ × ℤ × ℤ) : nZ (aZ ω v) = nZ v := by
  induction ω with
  | nil => rfl
  | cons i ω ih => exact (nZ_sZ i _).trans ih

lemma root_int {α : Fin 3 → ℝ} (h : α ∈ posRoots M₀) : ∃ v, α = toR v ∧ nZ v = 1 := by
  obtain ⟨⟨ω, i, rfl⟩, -⟩ := h
  refine ⟨aZ ω (eZ i), ?_, ?_⟩
  · rw [← toR_eZ, wordAct_toR]
  · rw [nZ_aZ]; fin_cases i <;> rfl

/-! ### Lower bound for the length -/

/-- All coordinates nonnegative. -/
def Pos (v : ℤ × ℤ × ℤ) : Prop := 0 ≤ v.1 ∧ 0 ≤ v.2.1 ∧ 0 ≤ v.2.2

/-- All coordinates nonpositive. -/
def Neg (v : ℤ × ℤ × ℤ) : Prop := v.1 ≤ 0 ∧ v.2.1 ≤ 0 ∧ v.2.2 ≤ 0

instance (v) : Decidable (Pos v) := by unfold Pos; infer_instance
instance (v) : Decidable (Neg v) := by unfold Neg; infer_instance

/-- Every norm one vector is sign coherent. -/
lemma coherent (v : ℤ × ℤ × ℤ) (h : nZ v = 1) : Pos v ∨ Neg v := by
  obtain ⟨x, y, z⟩ := v
  simp only [nZ, Pos, Neg] at *
  rcases lt_trichotomy y 0 with hy | hy | hy
  · right
    refine ⟨?_, hy.le, ?_⟩
    · by_contra hx; push Not at hx
      nlinarith [sq_nonneg (z - y), mul_pos hx (neg_pos.2 hy), sq_nonneg x]
    · by_contra hx; push Not at hx
      nlinarith [sq_nonneg (x - y), mul_pos hx (neg_pos.2 hy)]
  · subst hy
    have h1 : x ≤ 1 := by nlinarith [sq_nonneg z]
    have h2 : -1 ≤ x := by nlinarith [sq_nonneg z]
    have h3 : z ≤ 1 := by nlinarith [sq_nonneg x]
    have h4 : -1 ≤ z := by nlinarith [sq_nonneg x]
    interval_cases x <;> interval_cases z <;> simp_all
  · left
    refine ⟨?_, hy.le, ?_⟩
    · by_contra hx; push Not at hx
      nlinarith [sq_nonneg (z - y), mul_pos (neg_pos.2 hx) hy, sq_nonneg x]
    · by_contra hx; push Not at hx
      nlinarith [sq_nonneg (x - y), mul_pos (neg_pos.2 hx) hy]

/-- A simple reflection keeps every positive root other than its own simple root positive. -/
lemma pos_sZ (i : Fin 3) (v : ℤ × ℤ × ℤ) (h : nZ v = 1) (hp : Pos v) (hne : v ≠ eZ i) :
    Pos (sZ i v) := by
  rcases coherent (sZ i v) (by rw [nZ_sZ, h]) with h' | h'
  · exact h'
  · exfalso
    obtain ⟨x, y, z⟩ := v
    fin_cases i <;> simp only [nZ, Pos, Neg, sZ, eZ, ne_eq, Prod.mk.injEq] at *
    · have hy : y = 0 := by lia
      have hz : z = 0 := by lia
      subst hy; subst hz
      have : x = 1 := by nlinarith
      simp_all
    · have hy : x = 0 := by lia
      have hz : z = 0 := by lia
      subst hy; subst hz
      have : y = 1 := by nlinarith
      simp_all
    · have hy : x = 0 := by lia
      have hz : y = 0 := by lia
      subst hy; subst hz
      have : z = 1 := by nlinarith
      simp_all

lemma sZ_sZ (i : Fin 3) (v) : sZ i (sZ i v) = v := by
  obtain ⟨x, y, z⟩ := v
  fin_cases i <;> simp [sZ] <;> ring

lemma aZ_append (ω ω' : List (Fin 3)) (v) : aZ (ω ++ ω') v = aZ ω (aZ ω' v) := by
  simp [aZ, List.foldr_append]

/-- A word making the members of `F` negative has at least `F.card` letters. -/
lemma card_le_word (ω : List (Fin 3)) : ∀ F : Finset (ℤ × ℤ × ℤ),
    (∀ v ∈ F, nZ v = 1 ∧ Pos v ∧ Neg (aZ ω v)) → F.card ≤ ω.length := by
  induction ω using List.reverseRecOn with
  | nil =>
    intro F hF
    rcases F.eq_empty_or_nonempty with rfl | ⟨⟨x, y, z⟩, hv⟩
    · simp
    · exfalso
      obtain ⟨h1, h2, h3⟩ := hF _ hv
      simp only [aZ, List.foldr_nil, Pos, Neg, nZ] at *
      have hx : x = 0 := by lia
      have hy : y = 0 := by lia
      have hz : z = 0 := by lia
      subst hx; subst hy; subst hz; simp at h1
  | append_singleton ω i ih =>
    intro F hF
    have h := ih ((F.erase (eZ i)).image (sZ i)) (by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨hne, hv⟩ := Finset.mem_erase.1 hv
      obtain ⟨h1, h2, h3⟩ := hF v hv
      refine ⟨by rw [nZ_sZ, h1], pos_sZ i v h1 h2 hne, ?_⟩
      rw [aZ_append] at h3; exact h3)
    rw [Finset.card_image_of_injective _
      (Function.LeftInverse.injective (g := sZ i) (sZ_sZ i))] at h
    have := Finset.pred_card_le_card_erase (s := F) (a := eZ i)
    simp only [List.length_append, List.length_singleton]
    lia

/-- The Coxeter system. -/
def cs₀ : CoxeterSystem M₀ M₀.Group := M₀.toCoxeterSystem

/-- The simple reflections as elements of the monoid of self-maps. -/
def gZ (i : Fin 3) : Function.End (ℤ × ℤ × ℤ) := sZ i

lemma gZ_mul (i j : Fin 3) (v) : (gZ i * gZ j) v = sZ i (sZ j v) := rfl

lemma liftable : M₀.IsLiftable gZ := by
  intro i j
  have h2 (g : Function.End (ℤ × ℤ × ℤ)) (h : ∀ v, g (g v) = v) : g ^ 2 = 1 := by
    rw [pow_two]; funext v; exact h v
  have h1 (i : Fin 3) : (gZ i * gZ i) ^ 1 = 1 := by
    rw [pow_one]; funext v; exact sZ_sZ i v
  fin_cases i <;> fin_cases j
  · exact h1 0
  · exact pow_zero _
  · refine h2 _ fun v => ?_
    simp only [gZ_mul]; obtain ⟨x, y, z⟩ := v; simp [sZ]
  · exact pow_zero _
  · exact h1 1
  · exact pow_zero _
  · refine h2 _ fun v => ?_
    simp only [gZ_mul]; obtain ⟨x, y, z⟩ := v; simp [sZ]
  · exact pow_zero _
  · exact h1 2

/-- The action on integer vectors. -/
def rho : M₀.Group →* Function.End (ℤ × ℤ × ℤ) := cs₀.lift ⟨gZ, liftable⟩

lemma rho_word (ω : List (Fin 3)) : rho (cs₀.wordProd ω) = aZ ω := by
  induction ω with
  | nil => simp [CoxeterSystem.wordProd]; rfl
  | cons i ω ih =>
    rw [CoxeterSystem.wordProd_cons, map_mul, ih]
    have : rho (cs₀.simple i) = sZ i := cs₀.lift_apply_simple liftable i
    rw [this]; rfl

lemma card_le_length (ω : List (Fin 3)) (F : Finset (ℤ × ℤ × ℤ))
    (hF : ∀ v ∈ F, nZ v = 1 ∧ Pos v ∧ Neg (aZ ω v)) : F.card ≤ cs₀.length (cs₀.wordProd ω) := by
  obtain ⟨ω', h1, h2⟩ := cs₀.exists_isReduced (cs₀.wordProd ω)
  have h3 : aZ ω = aZ ω' := by rw [← rho_word, h2, rho_word]
  rw [h2, h1.eq]
  exact card_le_word ω' F (by rwa [← h3])

/-! ### The set `A` -/

/-- The five roots of `A`. -/
def AZ : Finset (ℤ × ℤ × ℤ) := {(1, 0, 0), (0, 0, 1), (2, 1, 2), (20, 12, 21), (21, 12, 20)}

/-- The counterexample set. -/
def A₀ : Set (Fin 3 → ℝ) := {α | ∃ v ∈ AZ, α = toR v}

lemma root_word (ω : List (Fin 3)) (i : Fin 3) : toR (aZ ω (eZ i)) =
    wordAct M₀ ω (Pi.single i 1) := by rw [← toR_eZ, wordAct_toR]

lemma toR_nonneg {v} (h : Pos v) (j : Fin 3) : 0 ≤ toR v j := by
  obtain ⟨h1, h2, h3⟩ := h
  fin_cases j <;> simp [toR, h1, h2, h3]

lemma word_pos (ω : List (Fin 3)) (i : Fin 3) (h : Pos (aZ ω (eZ i))) :
    toR (aZ ω (eZ i)) ∈ posRoots M₀ :=
  ⟨⟨ω, i, root_word ω i⟩, toR_nonneg h⟩

lemma A₀_sub : A₀ ⊆ posRoots M₀ := by
  rintro α ⟨v, hv, rfl⟩
  simp only [AZ, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact word_pos [] 0 (by decide)
  · exact word_pos [] 2 (by decide)
  · exact word_pos [0, 2] 1 (by decide)
  · exact word_pos [0, 2, 1, 0, 2, 1] 2 (by decide)
  · exact word_pos [0, 2, 1, 0, 2, 1] 0 (by decide)

/-- The arithmetic core: `m² + n² + k m n = d²` with `k + 2 > d²` forces `m = 0` or `n = 0`. -/
lemma core {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (k : ℝ) (d : ℕ) (hd : 0 < d) (m n : ℤ)
    (hm : d * p = m) (hn : d * q = n) (hk : (d : ℝ) ^ 2 < k + 2)
    (hk0 : 0 ≤ k) (h : p ^ 2 + q ^ 2 + k * (p * q) = 1) : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0 : 0 ≤ m := by
    have : (0 : ℝ) ≤ m := by rw [← hm]; positivity
    exact_mod_cast this
  have hn0 : 0 ≤ n := by
    have : (0 : ℝ) ≤ n := by rw [← hn]; positivity
    exact_mod_cast this
  rcases hm0.eq_or_lt with h0 | h0
  · left
    have : p = 0 := by
      rw [← h0] at hm; simpa [hd'.ne'] using hm
    subst this
    exact ⟨rfl, by nlinarith⟩
  rcases hn0.eq_or_lt with h1 | h1
  · right
    have : q = 0 := by
      rw [← h1] at hn; simpa [hd'.ne'] using hn
    subst this
    exact ⟨by nlinarith, rfl⟩
  exfalso
  have a1 : (1 : ℝ) ≤ m := by exact_mod_cast h0
  have a2 : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have a3 : (m : ℝ) ^ 2 + n ^ 2 + k * (m * n) = d ^ 2 := by
    rw [← hm, ← hn]; linear_combination (d : ℝ) ^ 2 * h
  have a4 : (1 : ℝ) ≤ m * n := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left a4 hk0]

/-- Pairs of members of `A`: only the two ends of the cone contain roots. -/
lemma pair (x y : ℤ × ℤ × ℤ) (hxy : x ∈ AZ) (hy : y ∈ AZ) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (v : ℤ × ℤ × ℤ) (hv : nZ v = 1) (h : p • toR x + q • toR y = toR v) :
    toR v = toR x ∨ toR v = toR y := by
  obtain ⟨X, Y, Z⟩ := v
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  have hn : (X : ℝ) ^ 2 + Y ^ 2 + Z ^ 2 - 2 * X * Y - 2 * Y * Z = 1 := by exact_mod_cast hv
  have fin : ((p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)) →
      toR (X, Y, Z) = toR x ∨ toR (X, Y, Z) = toR y := by
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · right; rw [← h]; simp
    · left; rw [← h]; simp
  have same : x = y → toR (X, Y, Z) = toR x ∨ toR (X, Y, Z) = toR y := by
    rintro rfl
    left
    have hs : (p + q) ^ 2 = 1 := by
      simp only [AZ, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp [toR] at e0 e1 e2 <;>
        rw [← e0, ← e1, ← e2] at hn <;> linear_combination hn
    have : p + q = 1 := by nlinarith
    rw [← h, ← add_smul, this, one_smul]
  simp only [AZ, Finset.mem_insert, Finset.mem_singleton] at hxy hy
  rcases hxy with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
  · exact same rfl
  · apply fin
    simp [toR] at e0 e1 e2
    refine core hp hq 0 1 (by norm_num) ((1) * X + (0) * Y + (0) * Z) ((0) * X + (0) * Y + (1) * Z) ?_ ?_ (by norm_num) (by norm_num) ?_
    · push_cast; linarith
    · push_cast; linarith
    · rw [← e0, ← e1, ← e2] at hn; linear_combination hn
  · apply fin
    simp [toR] at e0 e1 e2
    refine core hp hq 2 1 (by norm_num) ((1) * X + (0) * Y + (-1) * Z) ((0) * X + (1) * Y + (0) * Z) ?_ ?_ (by norm_num) (by norm_num) ?_
    · push_cast; linarith
    · push_cast; linarith
    · rw [← e0, ← e1, ← e2] at hn; linear_combination hn
  · apply fin
    simp [toR] at e0 e1 e2
    refine core hp hq 16 3 (by norm_num) ((3) * X + (-5) * Y + (0) * Z) ((0) * X + (2) * Y + (-1) * Z) ?_ ?_ (by norm_num) (by norm_num) ?_
    · push_cast; linarith
    · push_cast; linarith
    · rw [← e0, ← e1, ← e2] at hn; linear_combination hn
  · apply fin
    simp [toR] at e0 e1 e2
    refine core hp hq 18 4 (by norm_num) ((4) * X + (-2) * Y + (-3) * Z) ((0) * X + (2) * Y + (-1) * Z) ?_ ?_ (by norm_num) (by norm_num) ?_
    · push_cast; linarith
    · push_cast; linarith
    · rw [← e0, ← e1, ← e2] at hn; linear_combination hn
  · apply fin
    simp [toR] at e0 e1 e2
    refine core hp hq 0 1 (by norm_num) ((0) * X + (0) * Y + (1) * Z) ((1) * X + (0) * Y + (0) * Z) ?_ ?_ (by norm_num) (by norm_num) ?_
    · push_cast; linarith
    · push_cast; linarith
    · rw [← e0, ← e1, ← e2] at hn; linear_combination hn
  · exact same rfl
  · apply fin
    simp [toR] at e0 e1 e2
    refine core hp hq 2 1 (by norm_num) ((-1) * X + (0) * Y + (1) * Z) ((0) * X + (1) * Y + (0) * Z) ?_ ?_ (by norm_num) (by norm_num) ?_
    · push_cast; linarith
    · push_cast; linarith
    · rw [← e0, ← e1, ← e2] at hn; linear_combination hn
  · apply fin
    simp [toR] at e0 e1 e2
    refine core hp hq 18 4 (by norm_num) ((-3) * X + (-2) * Y + (4) * Z) ((-1) * X + (2) * Y + (0) * Z) ?_ ?_ (by norm_num) (by norm_num) ?_
    · push_cast; linarith
    · push_cast; linarith
    · rw [← e0, ← e1, ← e2] at hn; linear_combination hn
  · apply fin
    simp [toR] at e0 e1 e2
    refine core hp hq 16 3 (by norm_num) ((0) * X + (-5) * Y + (3) * Z) ((-1) * X + (2) * Y + (0) * Z) ?_ ?_ (by norm_num) (by norm_num) ?_
    · push_cast; linarith
    · push_cast; linarith
    · rw [← e0, ← e1, ← e2] at hn; linear_combination hn
  · apply fin
    simp [toR] at e0 e1 e2
    refine core hp hq 2 1 (by norm_num) ((0) * X + (1) * Y + (0) * Z) ((1) * X + (0) * Y + (-1) * Z) ?_ ?_ (by norm_num) (by norm_num) ?_
    · push_cast; linarith
    · push_cast; linarith
    · rw [← e0, ← e1, ← e2] at hn; linear_combination hn
  · apply fin
    simp [toR] at e0 e1 e2
    refine core hp hq 2 1 (by norm_num) ((0) * X + (1) * Y + (0) * Z) ((-1) * X + (0) * Y + (1) * Z) ?_ ?_ (by norm_num) (by norm_num) ?_
    · push_cast; linarith
    · push_cast; linarith
    · rw [← e0, ← e1, ← e2] at hn; linear_combination hn
  · exact same rfl
  · apply fin
    simp [toR] at e0 e1 e2
    refine core hp hq 10 1 (by norm_num) ((3) * X + (-5) * Y + (0) * Z) ((-1) * X + (0) * Y + (1) * Z) ?_ ?_ (by norm_num) (by norm_num) ?_
    · push_cast; linarith
    · push_cast; linarith
    · rw [← e0, ← e1, ← e2] at hn; linear_combination hn
  · apply fin
    simp [toR] at e0 e1 e2
    refine core hp hq 10 1 (by norm_num) ((0) * X + (-5) * Y + (3) * Z) ((1) * X + (0) * Y + (-1) * Z) ?_ ?_ (by norm_num) (by norm_num) ?_
    · push_cast; linarith
    · push_cast; linarith
    · rw [← e0, ← e1, ← e2] at hn; linear_combination hn
  · apply fin
    simp [toR] at e0 e1 e2
    refine core hp hq 16 3 (by norm_num) ((0) * X + (2) * Y + (-1) * Z) ((3) * X + (-5) * Y + (0) * Z) ?_ ?_ (by norm_num) (by norm_num) ?_
    · push_cast; linarith
    · push_cast; linarith
    · rw [← e0, ← e1, ← e2] at hn; linear_combination hn
  · apply fin
    simp [toR] at e0 e1 e2
    refine core hp hq 18 4 (by norm_num) ((-1) * X + (2) * Y + (0) * Z) ((-3) * X + (-2) * Y + (4) * Z) ?_ ?_ (by norm_num) (by norm_num) ?_
    · push_cast; linarith
    · push_cast; linarith
    · rw [← e0, ← e1, ← e2] at hn; linear_combination hn
  · apply fin
    simp [toR] at e0 e1 e2
    refine core hp hq 10 1 (by norm_num) ((-1) * X + (0) * Y + (1) * Z) ((3) * X + (-5) * Y + (0) * Z) ?_ ?_ (by norm_num) (by norm_num) ?_
    · push_cast; linarith
    · push_cast; linarith
    · rw [← e0, ← e1, ← e2] at hn; linear_combination hn
  · exact same rfl
  · apply fin
    simp [toR] at e0 e1 e2
    refine core hp hq 0 1 (by norm_num) ((-4) * X + (12) * Y + (-3) * Z) ((-3) * X + (12) * Y + (-4) * Z) ?_ ?_ (by norm_num) (by norm_num) ?_
    · push_cast; linarith
    · push_cast; linarith
    · rw [← e0, ← e1, ← e2] at hn; linear_combination hn
  · apply fin
    simp [toR] at e0 e1 e2
    refine core hp hq 18 4 (by norm_num) ((0) * X + (2) * Y + (-1) * Z) ((4) * X + (-2) * Y + (-3) * Z) ?_ ?_ (by norm_num) (by norm_num) ?_
    · push_cast; linarith
    · push_cast; linarith
    · rw [← e0, ← e1, ← e2] at hn; linear_combination hn
  · apply fin
    simp [toR] at e0 e1 e2
    refine core hp hq 16 3 (by norm_num) ((-1) * X + (2) * Y + (0) * Z) ((0) * X + (-5) * Y + (3) * Z) ?_ ?_ (by norm_num) (by norm_num) ?_
    · push_cast; linarith
    · push_cast; linarith
    · rw [← e0, ← e1, ← e2] at hn; linear_combination hn
  · apply fin
    simp [toR] at e0 e1 e2
    refine core hp hq 10 1 (by norm_num) ((1) * X + (0) * Y + (-1) * Z) ((0) * X + (-5) * Y + (3) * Z) ?_ ?_ (by norm_num) (by norm_num) ?_
    · push_cast; linarith
    · push_cast; linarith
    · rw [← e0, ← e1, ← e2] at hn; linear_combination hn
  · apply fin
    simp [toR] at e0 e1 e2
    refine core hp hq 0 1 (by norm_num) ((-3) * X + (12) * Y + (-4) * Z) ((-4) * X + (12) * Y + (-3) * Z) ?_ ?_ (by norm_num) (by norm_num) ?_
    · push_cast; linarith
    · push_cast; linarith
    · rw [← e0, ← e1, ← e2] at hn; linear_combination hn
  · exact same rfl

lemma A₀_closed : TwoClosed M₀ A₀ := by
  rintro α ⟨x, hx, rfl⟩ β ⟨y, hy, rfl⟩ p q hp hq h
  obtain ⟨v, hv, hn⟩ := root_int h
  rw [hv]
  rcases pair x y hx hy p q hp hq v hn hv with h | h
  · exact ⟨x, hx, h⟩
  · exact ⟨y, hy, h⟩

lemma beta_not_mem : toR (12, 7, 12) ∉ A₀ := by
  rintro ⟨v, hv, h⟩
  have h1 := congrFun h 1
  simp only [AZ, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl <;> norm_num [toR] at h1

/-! ### The increasing path -/

local notation "a" => cs₀.simple 0
local notation "b" => cs₀.simple 1
local notation "c" => cs₀.simple 2

lemma aa : a * a = 1 := cs₀.simple_mul_simple_self 0
lemma bb : b * b = 1 := cs₀.simple_mul_simple_self 1
lemma cc : c * c = 1 := cs₀.simple_mul_simple_self 2
lemma ca : c * a = a * c := by
  have h : (a * c) ^ 2 = 1 := cs₀.simple_mul_simple_pow 0 2
  rw [pow_two] at h
  have h' : a * c = (a * c)⁻¹ := eq_inv_of_mul_eq_one_left h
  rw [h', mul_inv_rev, cs₀.inv_simple, cs₀.inv_simple]
lemma aa' (x) : a * (a * x) = x := by rw [← mul_assoc, aa, one_mul]
lemma bb' (x) : b * (b * x) = x := by rw [← mul_assoc, bb, one_mul]
lemma cc' (x) : c * (c * x) = x := by rw [← mul_assoc, cc, one_mul]
lemma ca' (x) : c * (a * x) = a * (c * x) := by rw [← mul_assoc, ca, mul_assoc]

/-- The reflection of the root `ω α_i`. -/
def rfl' (ω : List (Fin 3)) (i : Fin 3) : M₀.Group :=
  cs₀.wordProd ω * cs₀.simple i * (cs₀.wordProd ω)⁻¹

lemma rootRefl (ω : List (Fin 3)) (i : Fin 3) (v) (h : aZ ω (eZ i) = v) :
    RootRefl cs₀ (toR v) (rfl' ω i) := ⟨ω, i, by rw [← h, root_word], rfl⟩

lemma p1 : rfl' [] 2 = cs₀.wordProd [2] := by simp [rfl', CoxeterSystem.wordProd]
lemma p2 : rfl' [] 2 * rfl' [] 0 = cs₀.wordProd [2, 0] := by simp [rfl', CoxeterSystem.wordProd]
lemma p3 : rfl' [] 2 * (rfl' [] 0 * rfl' [0, 2] 1) = cs₀.wordProd [1, 0, 2] := by
  simp [rfl', CoxeterSystem.wordProd, mul_assoc, aa', bb', cc', ca', aa, bb, cc, ca]
lemma p4 : rfl' [] 2 * (rfl' [] 0 * (rfl' [0, 2] 1 * rfl' [0, 2, 1, 0, 2, 1] 2)) =
    cs₀.wordProd [0, 2, 1, 2, 1, 0, 2, 1, 0, 2] := by
  simp [rfl', CoxeterSystem.wordProd, mul_assoc, aa', bb', cc', ca', aa, bb, cc, ca]
lemma p5 : rfl' [] 2 * (rfl' [] 0 * (rfl' [0, 2] 1 * (rfl' [0, 2, 1, 0, 2, 1] 2 *
    rfl' [0, 2, 1, 0, 2, 1] 0))) = cs₀.wordProd [0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2] := by
  simp [rfl', CoxeterSystem.wordProd, mul_assoc, aa', bb', cc', ca', aa, bb, cc, ca]
lemma p6 : rfl' [0, 2, 1, 0, 2] 1 = cs₀.wordProd [0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2] := by
  simp [rfl', CoxeterSystem.wordProd, mul_assoc, aa', bb', cc', ca', aa, bb, cc, ca]

/-- The path. -/
def L₀ : List M₀.Group :=
  [rfl' [] 2, rfl' [] 0, rfl' [0, 2] 1, rfl' [0, 2, 1, 0, 2, 1] 2, rfl' [0, 2, 1, 0, 2, 1] 0]

lemma path_increasing : ∀ r < L₀.length,
    cs₀.length (L₀.take r).prod < cs₀.length (L₀.take (r + 1)).prod := by
  have u1 := cs₀.length_wordProd_le [2]
  have u2 := cs₀.length_wordProd_le [2, 0]
  have u3 := cs₀.length_wordProd_le [1, 0, 2]
  have u4 := cs₀.length_wordProd_le [0, 2, 1, 2, 1, 0, 2, 1, 0, 2]
  have l1 := card_le_length [2] {(0, 0, 1)} (by decide)
  have l2 := card_le_length [2, 0] {(0, 0, 1), (1, 0, 0)} (by decide)
  have l3 := card_le_length [1, 0, 2] {(2, 1, 2), (1, 0, 0), (0, 0, 1)} (by decide)
  have l4 := card_le_length [0, 2, 1, 2, 1, 0, 2, 1, 0, 2]
    {(77, 46, 80), (36, 22, 39), (28, 17, 30), (20, 12, 21), (12, 7, 12), (3, 2, 4), (4, 2, 3),
      (2, 1, 2), (1, 0, 0), (0, 0, 1)} (by decide)
  have l5 := card_le_length [0, 2, 1, 0, 2, 1, 0, 2, 1, 0, 2]
    {(119, 70, 120), (120, 70, 119), (70, 41, 70), (21, 12, 20), (20, 12, 21), (12, 7, 12),
      (3, 2, 4), (4, 2, 3), (2, 1, 2), (1, 0, 0), (0, 0, 1)} (by decide)
  simp only [List.length_cons, List.length_nil] at u1 u2 u3 u4
  replace l1 : 1 ≤ _ := l1
  replace l2 : 2 ≤ _ := l2
  replace l3 : 3 ≤ _ := l3
  replace l4 : 10 ≤ _ := l4
  replace l5 : 11 ≤ _ := l5
  intro r hr
  have hr' : r < 5 := hr
  interval_cases r <;>
    simp only [L₀, List.take_succ_cons, List.take_zero, List.prod_cons, List.prod_nil, mul_one,
      p2, p3, p4, p5, cs₀.length_one, zero_add] <;> (try rw [p1]) <;> omega

/-- Conjecture 4.1 fails, in the infinite right-angled Coxeter group `(C₂ × C₂) * C₂`. -/
theorem solution : ¬ Statement := by
  intro H
  have hb : toR (12, 7, 12) ∈ bruhatPreclosure cs₀ A₀ := by
    refine ⟨word_pos [0, 2, 1, 0, 2] 1 (by decide), L₀, ?_, ?_, path_increasing⟩
    · intro t ht
      simp only [L₀, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, ⟨(0, 0, 1), by decide, rfl⟩, rootRefl _ _ _ (by decide)⟩
      · exact ⟨_, ⟨(1, 0, 0), by decide, rfl⟩, rootRefl _ _ _ (by decide)⟩
      · exact ⟨_, ⟨(2, 1, 2), by decide, rfl⟩, rootRefl _ _ _ (by decide)⟩
      · exact ⟨_, ⟨(20, 12, 21), by decide, rfl⟩, rootRefl _ _ _ (by decide)⟩
      · exact ⟨_, ⟨(21, 12, 20), by decide, rfl⟩, rootRefl _ _ _ (by decide)⟩
    · have : L₀.prod = rfl' [0, 2, 1, 0, 2] 1 := by
        rw [p6, ← p5]; simp [L₀]
      rw [this]
      exact rootRefl _ _ _ (by decide)
  exact beta_not_mem (H (Fin 3) M₀ M₀.Group cs₀ A₀ A₀_sub hb A₀ ⟨A₀_sub, A₀_closed, subset_rfl⟩)

end Swarm
