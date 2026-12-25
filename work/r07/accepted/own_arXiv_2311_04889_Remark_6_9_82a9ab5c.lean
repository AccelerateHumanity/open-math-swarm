import Mathlib

/-!
# The homogeneous solution group of `M_{A_n}` is `A_n` for all `n ≥ 8`

Source: J. van Dobben de Bruyn, D. E. Roberson, S. Schmidt, *Asymmetric graphs with quantum
symmetry*, arXiv:2311.04889, Definitions 3.1 and 6.1 and Remark 6.9.
-/

namespace Swarm

open scoped commutatorElement

/-- The defining relators of the homogeneous solution group `Γ(M, 0)` of the linear system `M x = 0`
over `ℤ/2` (Definition 3.1 of the paper with `b = 0`, i.e. with `γ = 1`), where the rows (equations)
are indexed by `E` and the columns (variables) by `V`:
(1) `x_i ^ 2 = 1` for all `i`;
(2) `x_i x_j = x_j x_i` whenever `x_i` and `x_j` occur in a common equation;
(3) for every equation `k` the product of all `x_i` with `M k i = 1` is `1`
(the factors commute by (2); the product is written in every possible order). -/
def solutionRels {E V : Type*} (M : Matrix E V (ZMod 2)) : Set (FreeGroup V) :=
  {r | ∃ i, r = FreeGroup.of i ^ 2} ∪
  {r | ∃ i j k, M k i = 1 ∧ M k j = 1 ∧ r = ⁅FreeGroup.of i, FreeGroup.of j⁆} ∪
  {r | ∃ k, ∃ l : List V, l.Nodup ∧ (∀ i, i ∈ l ↔ M k i = 1) ∧ r = (l.map FreeGroup.of).prod}

/-- The homogeneous solution group `Γ(M, 0)` of the linear system `M x = 0` over `ℤ/2`. -/
abbrev SolutionGroup {E V : Type*} (M : Matrix E V (ZMod 2)) : Type _ :=
  PresentedGroup (solutionRels M)

/-- `O₂(H)`: the elements of order `2` of a group `H`. -/
abbrev O2 (H : Type*) [Group H] : Type _ := {h : H // orderOf h = 2}

/-- `T₂(H)`: the sets `{h₁, h₂, h₃}` of elements of order `2` of `H` that commute pairwise and
multiply to the identity (Definition 6.1). -/
def T2 (H : Type*) [Group H] : Set (Set (O2 H)) :=
  {s | ∃ h₁ h₂ h₃ : O2 H, s = {h₁, h₂, h₃} ∧ Commute (h₁ : H) h₂ ∧ Commute (h₁ : H) h₃ ∧
    Commute (h₂ : H) h₃ ∧ (h₁ : H) * h₂ * h₃ = 1}

open Classical in
/-- The matrix `M_H` of the linear system `x_{h₁} + x_{h₂} + x_{h₃} ≡ 0 (mod 2)`, one equation for
every `{h₁, h₂, h₃} ∈ T₂(H)` (Definition 6.1). -/
noncomputable def matrixM (H : Type*) [Group H] : Matrix (T2 H) (O2 H) (ZMod 2) :=
  fun s h => if h ∈ (s : Set (O2 H)) then 1 else 0

/-- Remark 6.9 of arXiv:2311.04889: "we suspect that `Γ(M_{A_n}, 0) ≅ A_n` for all `n ≥ 8`",
where `A_n` is the alternating group on `n` points. -/
def Statement : Prop :=
  ∀ n : ℕ, 8 ≤ n →
    Nonempty (SolutionGroup (matrixM (alternatingGroup (Fin n))) ≃* alternatingGroup (Fin n))

section Alg
variable {α W : Type*} [Group W]

structure Rel (t : α → α → W) : Prop where
  symm : ∀ a b, t a b = t b a
  sq : ∀ a b, a ≠ b → t a b * t a b = 1
  comm : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    t a b * t c d = t c d * t a b
  v4 : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    t a b * t c d * (t a c * t b d) = t a d * t b c

variable {t : α → α → W}

theorem Rel.inv (h : Rel t) {a b : α} (hab : a ≠ b) : (t a b)⁻¹ = t a b :=
  inv_eq_of_mul_eq_one_left (h.sq a b hab)

theorem Rel.c1 (h : Rel t) {a b : α} (hab : a ≠ b) (y : W) : t a b * (t a b * y) = y := by
  rw [← mul_assoc, h.sq a b hab, one_mul]

/-- `T34 T13 = T12 T14 T23 T24` -/
theorem Rel.A1 (h : Rel t) {a b c d : α} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c)
    (bd : b ≠ d) (cd : c ≠ d) : t c d * t a c = t a b * t a d * (t b c * t b d) := by
  have e := h.v4 a b c d ab ac ad bc bd cd
  calc t c d * t a c = t a b * (t a b * t c d * (t a c * t b d)) * t b d := by
        simp only [mul_assoc, h.sq b d bd, h.c1 ab, mul_one]
    _ = _ := by rw [e]; simp only [mul_assoc]

theorem Rel.zindep (h : Rel t) {a b c d e : α} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (ae : a ≠ e) (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e) :
    t a d * t a c * (t c d * t a c) = t c e * t c d * (t b d * t b e) * (t b c * t b d) := by
  have e1 := h.A1 ab ac ad bc bd cd
  have e2 := h.A1 (a := a) (b := b) (c := e) (d := d) ab ae ad be bd de.symm
  have e3 := h.A1 (a := a) (b := c) (c := e) (d := d) ac ae ad ce cd de.symm
  have e4 : t a d * t a c * (t a b * t a d) = t c e * t c d * (t b d * t b e) := by
    have := e2.symm.trans e3
    calc t a d * t a c * (t a b * t a d)
        = t a d * t a c * (t a b * t a d * (t b e * t b d)) * (t b d * t b e) := by
          simp only [mul_assoc, h.c1 bd, h.sq b e be, mul_one]
      _ = _ := by rw [this]; simp only [mul_assoc, h.c1 ac, h.c1 ad]
  rw [e1, ← mul_assoc, e4]

variable [Fintype α]

theorem fresh (F : List α) (h : F.length < Fintype.card α) : ∃ a, a ∉ F := by
  classical
  by_contra hc
  push Not at hc
  have : (Finset.univ : Finset α) ⊆ F.toFinset := fun x _ => List.mem_toFinset.2 (hc x)
  have := (Finset.card_le_card this).trans F.toFinset_card_le
  rw [Finset.card_univ] at this
  omega

theorem Rel.exz (h : Rel t) (hn : 6 ≤ Fintype.card α) (x w : α) (xw : x ≠ w) :
    ∃ z : W, ∀ a, a ≠ x → a ≠ w → t a x * t x w * t a x = t a w * z := by
  obtain ⟨a0, h0⟩ := fresh [x, w] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h0
  refine ⟨t a0 w * t a0 x * (t x w * t a0 x), fun a ax aw => ?_⟩
  obtain ⟨b, hb⟩ := fresh [x, w, a0, a] (by simp; omega)
  obtain ⟨e, he⟩ := fresh [x, w, a0, a, b] (by simp; omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb he
  obtain ⟨b1, b2, b3, b4⟩ := hb
  obtain ⟨e1, e2, e3, e4, e5⟩ := he
  rw [h.zindep (b := b) (e := e) (Ne.symm b3) h0.1 h0.2 (Ne.symm e3) b1 b2 (Ne.symm e5) xw
      (Ne.symm e1) (Ne.symm e2),
    ← h.zindep (a := a) (b := b) (e := e) (Ne.symm b4) ax aw (Ne.symm e4) b1 b2 (Ne.symm e5) xw
      (Ne.symm e1) (Ne.symm e2)]
  simp only [mul_assoc, h.c1 aw]

theorem Rel.conj (h : Rel t) (hn : 6 ≤ Fintype.card α) {x y w : α} (xy : x ≠ y) (xw : x ≠ w)
    (yw : y ≠ w) : t x y * t y w * t x y = t x w := by
  classical
  have hz : ∀ x w, ∃ z : W, x ≠ w → ∀ a, a ≠ x → a ≠ w → t a x * t x w * t a x = t a w * z := by
    intro x w
    by_cases hh : x = w
    · exact ⟨1, fun h => absurd hh h⟩
    · obtain ⟨z, hz⟩ := h.exz hn x w hh
      exact ⟨z, fun _ => hz⟩
  choose z hz using hz
  have P0 : ∀ {a x w}, x ≠ w → a ≠ x → a ≠ w → t a x * t x w * t a x = t a w * z x w :=
    fun h1 h2 h3 => hz _ _ h1 _ h2 h3
  have zdef : ∀ {a x w}, x ≠ w → a ≠ x → a ≠ w →
      z x w = t a w * (t a x * t x w * t a x) := by
    intro a x w h1 h2 h3
    rw [P0 h1 h2 h3, h.c1 h3]
  have P1 : ∀ {i j x w}, x ≠ w → i ≠ j → i ≠ x → i ≠ w → j ≠ x → j ≠ w →
      Commute (t i j) (z x w) := by
    intro i j x w xw ij ix iw jx jw
    obtain ⟨a, ha⟩ := fresh [x, w, i, j] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
    obtain ⟨ax, aw, ai, aj⟩ := ha
    rw [zdef xw ax aw]
    have c1 : Commute (t i j) (t a w) := h.comm _ _ _ _ ij (Ne.symm ai) iw (Ne.symm aj) jw aw
    have c2 : Commute (t i j) (t a x) := h.comm _ _ _ _ ij (Ne.symm ai) ix (Ne.symm aj) jx ax
    have c3 : Commute (t i j) (t x w) := h.comm _ _ _ _ ij ix iw jx jw xw
    exact c1.mul_right ((c2.mul_right c3).mul_right c2)
  -- `T_aw` inverts `z x w`
  have Pi : ∀ {a x w}, x ≠ w → a ≠ x → a ≠ w → t a w * z x w * t a w = (z x w)⁻¹ := by
    intro a x w xw ax aw
    rw [eq_inv_iff_mul_eq_one]
    calc t a w * z x w * t a w * z x w = (t a w * z x w) * (t a w * z x w) := by
          simp only [mul_assoc]
      _ = 1 := by
          rw [← P0 xw ax aw]
          simp only [mul_assoc, h.c1 ax, h.c1 xw, h.sq a x ax]
  have cz : ∀ {g u : W}, Commute g u → g * g = 1 → g * u * g = u := by
    intro g u hc hg
    rw [hc.eq, mul_assoc, hg, mul_one]
  have Psq : ∀ {x w}, x ≠ w → z x w * z x w = 1 := by
    intro x w xw
    obtain ⟨a, ha⟩ := fresh [x, w] (by simp; omega)
    obtain ⟨b, hb⟩ := fresh [x, w, a] (by simp; omega)
    obtain ⟨c, hc⟩ := fresh [x, w, a, b] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha hb hc
    obtain ⟨ax, aw⟩ := ha
    obtain ⟨bx, bw, ba⟩ := hb
    obtain ⟨cx, cw, ca, cb⟩ := hc
    have ab := Ne.symm ba
    have ac := Ne.symm ca
    have bc := Ne.symm cb
    -- each product `T_iw T_jk` inverts `z`
    have key : ∀ {i j k}, i ≠ x → i ≠ w → j ≠ x → j ≠ w → k ≠ x → k ≠ w → j ≠ k →
        (t i w * t j k) * z x w * (t i w * t j k)⁻¹ = (z x w)⁻¹ := by
      intro i j k ix iw jx jw kx kw jk
      have := (P1 xw jk jx jw kx kw).eq
      rw [mul_inv_rev, h.inv iw, h.inv jk]
      calc t i w * t j k * z x w * (t j k * t i w)
          = t i w * (t j k * z x w * t j k) * t i w := by simp only [mul_assoc]
        _ = _ := by rw [cz (P1 xw jk jx jw kx kw) (h.sq _ _ jk), Pi xw ix iw]
    have ka := key ax aw bx bw cx cw bc
    have kb := key bx bw ax aw cx cw ac
    have kc := key cx cw ax aw bx bw ab
    have v := h.v4 w a b c (Ne.symm aw) (Ne.symm bw) (Ne.symm cw) ab ac bc
    rw [h.symm w a, h.symm w b, h.symm w c] at v
    rw [← v] at kc
    have k2 : (t a w * t b c * (t b w * t a c)) * z x w * (t a w * t b c * (t b w * t a c))⁻¹
        = z x w := by
      calc _ = (t a w * t b c) * ((t b w * t a c) * z x w * (t b w * t a c)⁻¹) *
            (t a w * t b c)⁻¹ := by group
        _ = (t a w * t b c * z x w * (t a w * t b c)⁻¹)⁻¹ := by rw [kb]; group
        _ = z x w := by rw [ka, inv_inv]
    rw [k2] at kc
    exact mul_eq_one_iff_eq_inv.2 kc
  have P2 : ∀ {a x w}, x ≠ w → a ≠ x → a ≠ w → Commute (t a w) (z x w) := by
    intro a x w xw ax aw
    have e := Pi xw ax aw
    rw [inv_eq_of_mul_eq_one_left (Psq xw)] at e
    calc t a w * z x w = t a w * z x w * t a w * t a w := by
          rw [mul_assoc _ (t a w) (t a w), h.sq a w aw, mul_one]
      _ = _ := by rw [e]
  have P3 : ∀ {b x w}, x ≠ w → b ≠ x → b ≠ w → t b x * z x w * t b x = z b w := by
    intro b x w xw bx bw
    have e : t b x * z x w * t b x = t x w * z b w * t x w := by
      rw [← P0 bw (Ne.symm bx) xw, zdef xw bx bw, h.symm x b]
      simp only [mul_assoc, h.sq b x bx, mul_one]
    rw [e]
    exact cz (P2 bw (Ne.symm bx) xw) (h.sq _ _ xw)
  have star : ∀ {x b w c}, x ≠ b → x ≠ w → x ≠ c → b ≠ w → b ≠ c → w ≠ c →
      z b c * z w b = z w x * z b w := by
    intro x b w c xb xw xc bw bc wc
    have E1 : t x b * t b w * t x b = t x w * z b w := P0 bw xb xw
    have L : t c w * (t x b * t b w * t x b) * t c w = t x c * (z b c * z w b) := by
      have k1 : t c w * t x b = t x b * t c w :=
        h.comm _ _ _ _ (Ne.symm wc) (Ne.symm xc) (Ne.symm bc) (Ne.symm xw) (Ne.symm bw) xb
      have k2 : t c w * t b w * t c w = t c b * z w b := by
        rw [h.symm b w]; exact P0 (Ne.symm bw) (Ne.symm wc) (Ne.symm bc)
      have k3 : t x b * z w b = z w b * t x b := (P2 (Ne.symm bw) xw xb).eq
      have k4 : t x b * t b c * t x b = t x c * z b c := P0 bc xb xc
      calc t c w * (t x b * t b w * t x b) * t c w
          = (t c w * t x b) * t b w * (t x b * t c w) := by simp only [mul_assoc]
        _ = t x b * (t c w * t b w * t c w) * t x b := by
            rw [← k1, k1]; simp only [mul_assoc]; rw [← k1]
        _ = t x b * t b c * (z w b * t x b) := by rw [k2, h.symm c b]; simp only [mul_assoc]
        _ = (t x b * t b c * t x b) * z w b := by rw [← k3]; simp only [mul_assoc]
        _ = _ := by rw [k4, mul_assoc]
    have R : t c w * (t x w * z b w) * t c w = t x c * (z w x * z b w) := by
      have k1 : t c w * z b w = z b w * t c w := (P2 bw (Ne.symm bc) (Ne.symm wc)).eq
      have k2 : t c w * t x w * t c w = t c x * z w x := by
        rw [h.symm x w]; exact P0 (Ne.symm xw) (Ne.symm wc) (Ne.symm xc)
      calc _ = t c w * t x w * (z b w * t c w) := by simp only [mul_assoc]
        _ = (t c w * t x w * t c w) * z b w := by rw [← k1]; simp only [mul_assoc]
        _ = _ := by rw [k2, h.symm c x, mul_assoc]
    rw [E1, R] at L
    exact (mul_left_cancel L).symm
  have Q : ∀ {w x y}, w ≠ x → w ≠ y → z w x = z w y := by
    intro w x y wx wy
    obtain ⟨b, hb⟩ := fresh [x, w, y] (by simp; omega)
    obtain ⟨c, hc⟩ := fresh [x, w, y, b] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb hc
    obtain ⟨bx, bw, bY⟩ := hb
    obtain ⟨cx, cw, cy, cb⟩ := hc
    have s1 := star (Ne.symm bx) (Ne.symm wx) (Ne.symm cx) bw (Ne.symm cb) (Ne.symm cw)
    have s2 := star (Ne.symm bY) (Ne.symm wy) (Ne.symm cy) bw (Ne.symm cb) (Ne.symm cw)
    exact mul_right_cancel (s1.symm.trans s2)
  -- all `z` agree
  have R : ∀ {c d u v}, c ≠ d → c ≠ u → d ≠ v → z c u = z d v := by
    intro c d u v cd cu dv
    obtain ⟨a, ha⟩ := fresh [c, d] (by simp; omega)
    obtain ⟨b, hb⟩ := fresh [c, d, a] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha hb
    obtain ⟨ac, ad⟩ := ha
    obtain ⟨bc, bd, ba⟩ := hb
    have ab := Ne.symm ba
    have v1 := h.v4 a b c d ab ac ad bc bd cd
    have v2 := h.v4 a b d c ab ad ac bd bc (Ne.symm cd)
    rw [h.symm d c] at v2
    have U := h.sq a b ab
    have k1 : t a b * t a c * t a b = t b c * z a c := by
      rw [h.symm a b]; exact P0 ac ba bc
    have k2 : t a b * t b d * t a b = t a d * z b d := P0 bd ab ad
    have k3 : t a b * t a d * t a b = t b d * z a d := by
      rw [h.symm a b]; exact P0 ad ba bd
    have k4 : t a b * t b c * t a b = t a c * z b c := P0 bc ab ac
    have m1 : z a c * t a d = t a d * z d c := by
      rw [← P3 ac (Ne.symm ad) (Ne.symm cd), h.symm d a]
      simp only [← mul_assoc, h.sq a d ad, one_mul]
    have m2 : z a d * t a c = t a c * z c d := by
      rw [← P3 ad (Ne.symm ac) cd, h.symm c a]
      simp only [← mul_assoc, h.sq a c ac, one_mul]
    have L : t a b * (t a b * t c d * (t a c * t b d)) * t a b
        = t a c * t b d * (z d c * z b d) := by
      have k5 : t a b * t c d = t c d * t a b := h.comm _ _ _ _ ab ac ad bc bd cd
      have k6 : t b c * t a d = t a d * t b c :=
        h.comm _ _ _ _ bc ba bd (Ne.symm ac) cd ad
      calc _ = t a b * t c d * ((t a b * t a c * t a b) * (t a b * t b d * t a b)) := by
            rw [k5]
            simp only [mul_assoc, h.c1 ab]
            rw [← mul_assoc (t a b) (t c d), k5, mul_assoc, h.c1 ab]
        _ = t a b * t c d * (t b c * (z a c * t a d) * z b d) := by
            rw [k1, k2]; simp only [mul_assoc]
        _ = t a b * t c d * (t b c * t a d) * (z d c * z b d) := by
            rw [m1]; simp only [mul_assoc]
        _ = _ := by rw [k6, v2]
    have M : t a b * (t a d * t b c) * t a b = t a c * t b d * (z c d * z b d) := by
      have k6 : t b d * t a c = t a c * t b d :=
        h.comm _ _ _ _ bd ba bc (Ne.symm ad) (Ne.symm cd) ac
      calc _ = (t a b * t a d * t a b) * (t a b * t b c * t a b) := by
            simp only [mul_assoc, h.c1 ab]
        _ = t b d * (z a d * t a c) * z b c := by rw [k3, k4]; simp only [mul_assoc]
        _ = t b d * t a c * (z c d * z b d) := by
            rw [m2, Q bc bd]; simp only [mul_assoc]
        _ = _ := by rw [k6]
    rw [v1, M] at L
    have e := mul_right_cancel (mul_left_cancel L)
    rw [Q cu cd, e, Q (Ne.symm cd) dv]
  have cube : ∀ {x y w}, x ≠ y → x ≠ w → y ≠ w → (t x y * t y w) ^ 3 = 1 := by
    intro x y w xy xw yw
    have e1 : t x y * t y w * t x y = t x w * z y w := P0 yw xy xw
    have e2 : t y w * t x y * t y w = t x w * z y w := by
      rw [h.symm y w, h.symm x y, P0 (Ne.symm xy) (Ne.symm yw) (Ne.symm xw), h.symm w x,
        Q (Ne.symm xy) yw]
    calc _ = (t x y * t y w * t x y) * (t y w * t x y * t y w) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = t x w * z y w * t x w * z y w := by rw [e1, e2]; simp only [mul_assoc]
      _ = 1 := by
          rw [mul_assoc (t x w), ← (P2 yw xy xw).eq, ← mul_assoc, h.sq x w xw, one_mul, Psq yw]
  have e1 : t x y * t y w * t x y = t x w * z y w := P0 yw xy xw
  have c1 : Commute (t x w) (z y w) := P2 yw xy xw
  have c2 : Commute (t x y) (z y w) := by
    rw [R yw yw (Ne.symm yw)]
    exact P2 (Ne.symm yw) xw xy
  have e2 : t x y * t y w = (t w x * t x y) * z y w := by
    calc _ = (t x y * t y w * t x y) * t x y := by rw [mul_assoc _ (t x y) (t x y), h.sq _ _ xy,
            mul_one]
      _ = _ := by rw [e1, mul_assoc, ← c2.eq, h.symm w x, mul_assoc]
  have c3 : Commute (t w x * t x y) (z y w) := by
    rw [h.symm w x]; exact c1.mul_left c2
  have e3 := cube xy xw yw
  rw [e2, c3.mul_pow, cube (Ne.symm xw) (Ne.symm yw) xy, one_mul, pow_succ, pow_two, Psq yw,
    one_mul] at e3
  rw [e1, e3, mul_one]

/-- words in the `t`'s that are trivial as permutations are trivial -/
def gens [DecidableEq α] (t : α → α → W) (S : Finset α) : Set (W × Equiv.Perm α) :=
  {p | ∃ a b, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ p = (t a b, Equiv.swap a b)}

theorem fixes [DecidableEq α] (S : Finset α) (a : α) (ha : a ∉ S) :
    ∀ p ∈ Subgroup.closure (gens t S), p.2 a = a := by
  intro p hp
  induction hp using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨c, d, hc, hd, _, rfl⟩ := hx
    exact Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hc)) (fun h => ha (h ▸ hd))
  | one => rfl
  | mul x y _ _ hx hy => simp [hx, hy]
  | inv x _ hx => exact Equiv.Perm.inv_eq_iff_eq.2 hx.symm

theorem Rel.faithful [DecidableEq α] (h : Rel t) (hn : 6 ≤ Fintype.card α) (S : Finset α) :
    ∀ p ∈ Subgroup.closure (gens t S), p.2 = 1 → p.1 = 1 := by
  induction S using Finset.induction_on with
  | empty =>
    intro p hp _
    have : gens t (∅ : Finset α) = ∅ := by
      ext p; simp [gens]
    rw [this, Subgroup.closure_empty, Subgroup.mem_bot] at hp
    simp [hp]
  | insert a S ha ih =>
    set K := Subgroup.closure (gens t S) with hK
    let τ : α → α → W × Equiv.Perm α := fun a b => (t a b, Equiv.swap a b)
    have τs : ∀ a b, τ a b = τ b a := fun a b => Prod.ext (h.symm a b) (Equiv.swap_comm a b)
    have τq : ∀ {a b}, a ≠ b → τ a b * τ a b = 1 := fun hab =>
      Prod.ext (h.sq _ _ hab) (Equiv.swap_mul_self _ _)
    have τK : ∀ {c d}, c ∈ S → d ∈ S → c ≠ d → τ c d ∈ K := fun hc hd hcd =>
      Subgroup.subset_closure ⟨_, _, hc, hd, hcd, rfl⟩
    -- `T_ac T_ab = T_ab T_bc`
    have τc : ∀ {a b c}, a ≠ b → a ≠ c → b ≠ c → τ a c * τ a b = τ a b * τ b c := by
      intro a b c ab ac bc
      refine Prod.ext ?_ ?_
      · change t a c * t a b = t a b * t b c
        rw [← h.conj hn ab ac bc, mul_assoc, h.sq _ _ ab, mul_one]
      · change Equiv.swap a c * Equiv.swap a b = Equiv.swap a b * Equiv.swap b c
        rw [Equiv.swap_comm a b, Equiv.swap_comm a c, Equiv.swap_comm b c]
        ext x
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
        grind
    have main : ∀ p ∈ Subgroup.closure (gens t (insert a S)),
        ∃ k ∈ K, p = k ∨ ∃ b ∈ S, p = τ a b * k := by
      have step : ∀ c d, c ∈ insert a S → d ∈ insert a S → c ≠ d → ∀ p,
          (∃ k ∈ K, p = k ∨ ∃ b ∈ S, p = τ a b * k) →
          ∃ k ∈ K, τ c d * p = k ∨ ∃ b ∈ S, τ c d * p = τ a b * k := by
        have s1 : ∀ c ∈ S, ∀ p, (∃ k ∈ K, p = k ∨ ∃ b ∈ S, p = τ a b * k) →
            ∃ k ∈ K, τ a c * p = k ∨ ∃ b ∈ S, τ a c * p = τ a b * k := by
          rintro c hc p ⟨k, hk, rfl | ⟨b, hb, rfl⟩⟩
          · exact ⟨p, hk, Or.inr ⟨c, hc, rfl⟩⟩
          · have ab : a ≠ b := fun h => ha (h ▸ hb)
            have ac : a ≠ c := fun h => ha (h ▸ hc)
            by_cases bc : b = c
            · subst bc
              exact ⟨k, hk, Or.inl (by rw [← mul_assoc, τq ab, one_mul])⟩
            · exact ⟨τ b c * k, K.mul_mem (τK hb hc bc) hk,
                Or.inr ⟨b, hb, by rw [← mul_assoc, τc ab ac bc, mul_assoc]⟩⟩
        intro c d hc hd hcd p hp
        rcases Finset.mem_insert.1 hc with rfl | hc
        · rcases Finset.mem_insert.1 hd with rfl | hd
          · exact absurd rfl hcd
          · exact s1 d hd p hp
        · rcases Finset.mem_insert.1 hd with rfl | hd
          · rw [τs c]; exact s1 c (by assumption) p hp
          · obtain ⟨k, hk, rfl | ⟨b, hb, rfl⟩⟩ := hp
            · exact ⟨_, K.mul_mem (τK hc hd hcd) hk, Or.inl rfl⟩
            · have ab : a ≠ b := fun h => ha (h ▸ hb)
              have ac : a ≠ c := fun h => ha (h ▸ hc)
              have ad : a ≠ d := fun h => ha (h ▸ hd)
              have two : ∀ {d}, d ∈ S → b ≠ d → a ≠ d →
                  ∃ k' ∈ K, τ b d * (τ a b * k) = k' ∨
                    ∃ e ∈ S, τ b d * (τ a b * k) = τ a e * k' := by
                intro d hd bd ad
                refine ⟨τ b d * k, K.mul_mem (τK hb hd bd) hk, Or.inr ⟨d, hd, ?_⟩⟩
                rw [← mul_assoc, ← mul_assoc]
                congr 1
                have h1 := τc (a := b) (b := a) (c := d) (Ne.symm ab) bd ad
                have h2 := τc (a := a) (b := d) (c := b) ad ab (Ne.symm bd)
                rw [τs b a] at h1
                rw [h1, h2, τs d b]
              by_cases bc : b = c
              · subst bc; exact two hd hcd ad
              by_cases bd : b = d
              · subst bd; rw [τs c b]; exact two hc bc ac
              refine ⟨τ c d * k, K.mul_mem (τK hc hd hcd) hk, Or.inr ⟨b, hb, ?_⟩⟩
              rw [← mul_assoc, ← mul_assoc]
              congr 1
              refine Prod.ext (h.comm _ _ _ _ hcd (Ne.symm ac) (Ne.symm bc) (Ne.symm ad)
                (Ne.symm bd) ab) ?_
              refine (Equiv.Perm.disjoint_swap_swap ?_).commute.eq
              simp [hcd, Ne.symm ac, Ne.symm bc, Ne.symm ad, Ne.symm bd, ab]
      intro p hp
      induction hp using Subgroup.closure_induction_left with
      | one => exact ⟨1, K.one_mem, Or.inl rfl⟩
      | mul_left x hx y _ hy =>
        obtain ⟨c, d, hc, hd, hcd, rfl⟩ := hx
        exact step c d hc hd hcd y hy
      | inv_mul_cancel x hx y _ hy =>
        obtain ⟨c, d, hc, hd, hcd, rfl⟩ := hx
        have : (τ c d)⁻¹ = τ c d := inv_eq_of_mul_eq_one_left (τq hcd)
        change ∃ k ∈ K, (τ c d)⁻¹ * y = k ∨ ∃ b ∈ S, (τ c d)⁻¹ * y = τ a b * k
        rw [this]
        exact step c d hc hd hcd y hy
    intro p hp h1
    obtain ⟨k, hk, rfl | ⟨b, hb, rfl⟩⟩ := main p hp
    · exact ih p hk h1
    · exfalso
      have f := fixes S a ha k hk
      have := congrArg (fun σ : Equiv.Perm α => σ a) h1
      simp only [Prod.snd_mul, Equiv.Perm.mul_apply, f] at this
      change Equiv.swap a b a = a at this
      rw [Equiv.swap_apply_left] at this
      exact ha (this ▸ hb)
end Alg

section Lift
open Equiv Equiv.Perm
variable {α G : Type*} [DecidableEq α] [Fintype α] [Group G]

/-- even permutations of order two -/
structure Inv2 (h : Perm α) : Prop where
  sq : h * h = 1
  ne : h ≠ 1
  even : sign h = 1

/-- the relations of the solution group, for a function on all permutations -/
structure Sol (X : Perm α → G) : Prop where
  sq : ∀ h, Inv2 h → X h * X h = 1
  mul : ∀ h k, Inv2 h → Inv2 k → h ≠ k → Commute h k → X h * X k = X (h * k)

theorem swap_sq {s : Perm α} (hs : IsSwap s) : s * s = 1 := by
  obtain ⟨a, b, _, rfl⟩ := hs
  exact swap_mul_self a b

theorem dself {s : Perm α} (d : Disjoint s s) : s = 1 := by
  ext x
  rcases d x with h | h <;> simpa using h

theorem inv2_mul {s t : Perm α} (hs : IsSwap s) (ht : IsSwap t) (d : Disjoint s t) :
    Inv2 (s * t) := by
  refine ⟨?_, ?_, ?_⟩
  · have := d.commute.eq
    calc s * t * (s * t) = s * (t * s) * t := by simp only [mul_assoc]
      _ = (s * s) * (t * t) := by rw [← this]; simp only [mul_assoc]
      _ = 1 := by rw [swap_sq hs, swap_sq ht, one_mul]
  · intro h
    have e : s = t := by
      calc s = s * t * t := by rw [mul_assoc, swap_sq ht, mul_one]
        _ = t := by rw [h, one_mul]
    subst e
    have d := dself d
    obtain ⟨a, b, hab, rfl⟩ := ht
    exact hab (swap_eq_one_iff.1 d)
  · rw [Perm.sign_mul, hs.sign_eq, ht.sign_eq]; rfl

theorem swap_ne {s t : Perm α} (hs : IsSwap s) (d : Disjoint s t) : s ≠ t := by
  rintro rfl
  have d := dself d
  obtain ⟨a, b, hab, rfl⟩ := hs
  exact hab (swap_eq_one_iff.1 d)

variable {X : Perm α → G}

theorem Sol.tri (hX : Sol X) {s t u : Perm α} (hs : IsSwap s) (ht : IsSwap t) (hu : IsSwap u)
    (st : Disjoint s t) (tu : Disjoint t u) (su : Disjoint s u) :
    X (s * t) * X (t * u) = X (s * u) := by
  rw [hX.mul _ _ (inv2_mul hs ht st) (inv2_mul ht hu tu)]
  · congr 1
    calc s * t * (t * u) = s * (t * t) * u := by simp only [mul_assoc]
      _ = _ := by rw [swap_sq ht, mul_one]
  · intro h
    rw [st.commute.eq] at h
    exact swap_ne hs su (mul_left_cancel h)
  · have c1 : Commute s (t * u) := st.commute.mul_right su.commute
    have c2 : Commute t (t * u) := (Commute.refl t).mul_right tu.commute
    exact c1.mul_left c2

theorem Sol.sq' (hX : Sol X) {s t : Perm α} (hs : IsSwap s) (ht : IsSwap t)
    (st : Disjoint s t) : X (s * t) * X (t * s) = 1 := by
  rw [← st.commute.eq]
  exact hX.sq _ (inv2_mul hs ht st)

theorem disj {a b c d : α} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (cd : c ≠ d) : Disjoint (swap a b) (swap c d) := by
  apply disjoint_swap_swap
  simp [ab, ac, ad, bc, bd, cd]

theorem v4perm {a b c d : α} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (cd : c ≠ d) : swap a b * swap c d * (swap a c * swap b d) = swap a d * swap b c := by
  ext x
  simp only [Perm.mul_apply, swap_apply_def]
  grind

theorem Sol.v4 (hX : Sol X) {a b c d : α} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c)
    (bd : b ≠ d) (cd : c ≠ d) :
    X (swap a b * swap c d) * X (swap a c * swap b d) = X (swap a d * swap b c) := by
  have i1 := inv2_mul ⟨a, b, ab, rfl⟩ ⟨c, d, cd, rfl⟩ (disj ab ac ad bc bd cd)
  have i2 := inv2_mul ⟨a, c, ac, rfl⟩ ⟨b, d, bd, rfl⟩ (disj ac ab ad bc.symm cd bd)
  have i3 := inv2_mul ⟨a, d, ad, rfl⟩ ⟨b, c, bc, rfl⟩ (disj ad ab ac bd.symm cd.symm bc)
  have e := v4perm ab ac ad bc bd cd
  rw [hX.mul _ _ i1 i2, e]
  · intro h
    rw [← h, i1.sq] at e
    exact i3.ne e.symm
  · have e2 := v4perm ac ab ad bc.symm cd bd
    rw [swap_comm c b] at e2
    exact e.trans e2.symm

theorem exSwap (F : Finset α) (h : F.card + 2 ≤ Fintype.card α) :
    ∃ f : Perm α, IsSwap f ∧ ∀ s : Perm α, s.support ⊆ F → Disjoint s f := by
  have h1 : 1 < Fᶜ.card := by rw [Finset.card_compl]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h1
  refine ⟨swap a b, ⟨a, b, hab, rfl⟩, fun s hs => ?_⟩
  rw [disjoint_iff_disjoint_support, support_swap hab, Finset.disjoint_left]
  intro x hx hx2
  rw [Finset.mem_compl] at ha hb
  rcases Finset.mem_insert.1 hx2 with rfl | hx2
  · exact ha (hs hx)
  · rw [Finset.mem_singleton] at hx2
    subst hx2
    exact hb (hs hx)

theorem exSwap3 (hn : 8 ≤ Fintype.card α) {s t u : Perm α} (hs : IsSwap s) (ht : IsSwap t)
    (hu : IsSwap u) : ∃ f, IsSwap f ∧ Disjoint s f ∧ Disjoint t f ∧ Disjoint u f := by
  have h1 := card_support_eq_two.2 hs
  have h2 := card_support_eq_two.2 ht
  have h3 := card_support_eq_two.2 hu
  obtain ⟨f, hf, h⟩ := exSwap (s.support ∪ t.support ∪ u.support) (by
    have := Finset.card_union_le (s.support ∪ t.support) u.support
    have := Finset.card_union_le s.support t.support
    omega)
  exact ⟨f, hf, h s (by intro x; simp +contextual), h t (by intro x; simp +contextual),
    h u (by intro x; simp +contextual)⟩

theorem card3 {s t : Perm α} (hs : IsSwap s) (ht : IsSwap t) (h : ¬ Disjoint s t) :
    (s.support ∪ t.support).card ≤ 3 := by
  have h1 := card_support_eq_two.2 hs
  have h2 := card_support_eq_two.2 ht
  have h3 := Finset.card_union_add_card_inter s.support t.support
  have : (s.support ∩ t.support).card ≠ 0 := by
    intro h0
    rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty] at h0
    exact h (disjoint_iff_disjoint_support.2 h0)
  omega

theorem Sol.indep (hX : Sol X) (hn : 8 ≤ Fintype.card α) {s u f f' : Perm α} (hs : IsSwap s)
    (hu : IsSwap u) (hf : IsSwap f) (hf' : IsSwap f') (sf : Disjoint s f) (uf : Disjoint u f)
    (sf' : Disjoint s f') (uf' : Disjoint u f') :
    X (s * f) * X (f * u) = X (s * f') * X (f' * u) := by
  by_cases su : Disjoint s u
  · rw [hX.tri hs hf hu sf uf.symm su, hX.tri hs hf' hu sf' uf'.symm su]
  have key : ∀ {f f'}, IsSwap f → IsSwap f' → Disjoint s f → Disjoint u f → Disjoint s f' →
      Disjoint u f' → Disjoint f f' → X (s * f) * X (f * u) = X (s * f') * X (f' * u) := by
    intro f f' hf hf' sf uf sf' uf' ff
    rw [← hX.tri hs hf' hf sf' ff.symm sf, ← hX.tri hf hf' hu ff uf'.symm uf.symm]
    calc _ = X (s * f') * (X (f' * f) * X (f * f')) * X (f' * u) := by simp only [mul_assoc]
      _ = _ := by rw [hX.sq' hf' hf ff.symm, mul_one]
  by_cases ff : Disjoint f f'
  · exact key hf hf' sf uf sf' uf' ff
  · obtain ⟨h, hh, H⟩ := exSwap ((s.support ∪ u.support) ∪ (f.support ∪ f'.support)) (by
      have := Finset.card_union_le (s.support ∪ u.support) (f.support ∪ f'.support)
      have := card3 hs hu su
      have := card3 hf hf' ff
      omega)
    have sh := H s (by intro x; simp +contextual)
    have uh := H u (by intro x; simp +contextual)
    have fh := H f (by intro x; simp +contextual)
    have fh' := H f' (by intro x; simp +contextual)
    exact (key hf hh sf uf sh uh fh).trans (key hh hf' sh uh sf' uf' fh'.symm)

/-- `X (s t) = g s * (g t)⁻¹` for disjoint transpositions `s, t` -/
theorem Sol.exg (hX : Sol X) (hn : 8 ≤ Fintype.card α) :
    ∃ g : Perm α → G, ∀ s t, IsSwap s → IsSwap t → Disjoint s t → X (s * t) = g s * (g t)⁻¹ := by
  obtain ⟨u, hu, -⟩ := exSwap (∅ : Finset α) (by simp; omega)
  have : ∀ s : Perm α, ∃ f, IsSwap s → IsSwap f ∧ Disjoint s f ∧ Disjoint u f := by
    intro s
    by_cases hs : IsSwap s
    · obtain ⟨f, hf, h1, h2, _⟩ := exSwap3 hn hs hu hu
      exact ⟨f, fun _ => ⟨hf, h1, h2⟩⟩
    · exact ⟨1, fun h => absurd h hs⟩
  choose f hf using this
  refine ⟨fun s => X (s * f s) * X (f s * u), fun s t hs ht st => ?_⟩
  obtain ⟨h, hh, sh, th, uh⟩ := exSwap3 hn hs ht hu
  obtain ⟨a1, a2, a3⟩ := hf s hs
  obtain ⟨b1, b2, b3⟩ := hf t ht
  change _ = X (s * f s) * X (f s * u) * (X (t * f t) * X (f t * u))⁻¹
  rw [hX.indep hn hs hu a1 hh a2 a3 sh uh, hX.indep hn ht hu b1 hh b2 b3 th uh, mul_inv_rev,
    ← hX.tri hs hh ht sh th.symm st, ← inv_eq_of_mul_eq_one_right (hX.sq' ht hh th)]
  group

/-- the involution of `G × Bool` attached to `g` -/
def flip (g : G) : Perm (G × Bool) where
  toFun p := (cond p.2 (g * p.1) (g⁻¹ * p.1), !p.2)
  invFun p := (cond p.2 (g * p.1) (g⁻¹ * p.1), !p.2)
  left_inv := by rintro ⟨x, _ | _⟩ <;> simp
  right_inv := by rintro ⟨x, _ | _⟩ <;> simp

theorem flip_flip (g h x : G) : (flip g * flip h) (x, false) = (g * h⁻¹ * x, false) ∧
    (flip g * flip h) (x, true) = (g⁻¹ * h * x, true) := by
  constructor <;> simp [flip, Perm.mul_apply, mul_assoc]

theorem Sol.rel (hX : Sol X) (hn : 8 ≤ Fintype.card α) {g : Perm α → G}
    (hg : ∀ s t, IsSwap s → IsSwap t → Disjoint s t → X (s * t) = g s * (g t)⁻¹) :
    Rel (fun a b => flip (g (swap a b))) := by
  have sec : ∀ {s t e}, IsSwap s → IsSwap t → IsSwap e → Disjoint s t → Disjoint s e →
      Disjoint t e → (g s)⁻¹ * g t = (g e)⁻¹ * X (s * t) * g e := by
    intro s t e hs ht he st se te
    have h1 := hX.tri hs he ht se te.symm st
    have h2 := hX.sq _ (inv2_mul hs he se)
    have h3 := hX.sq _ (inv2_mul ht he te)
    have e1 : g s = X (s * e) * g e := by rw [hg s e hs he se]; group
    have e2 : g t = X (t * e) * g e := by rw [hg t e ht he te]; group
    rw [e1, e2, ← h1, mul_inv_rev, inv_eq_of_mul_eq_one_left h2, te.commute.eq]
    simp only [mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    rw [swap_comm]
  · intro a b _
    ext1 ⟨x, _ | _⟩
    · rw [(flip_flip _ _ _).1]; simp
    · rw [(flip_flip _ _ _).2]; simp
  · intro a b c d ab ac ad bc bd cd
    have hs : IsSwap (swap a b) := ⟨a, b, ab, rfl⟩
    have ht : IsSwap (swap c d) := ⟨c, d, cd, rfl⟩
    have st := disj ab ac ad bc bd cd
    obtain ⟨e, he, se, te, _⟩ := exSwap3 hn hs ht ht
    ext1 ⟨x, _ | _⟩
    · rw [(flip_flip _ _ _).1, (flip_flip _ _ _).1, ← hg _ _ hs ht st, ← hg _ _ ht hs st.symm,
        st.commute.eq]
    · rw [(flip_flip _ _ _).2, (flip_flip _ _ _).2, sec hs ht he st se te,
        sec ht hs he st.symm te se, st.commute.eq]
  · intro a b c d ab ac ad bc bd cd
    have s1 : IsSwap (swap a b) := ⟨a, b, ab, rfl⟩
    have s2 : IsSwap (swap c d) := ⟨c, d, cd, rfl⟩
    have s3 : IsSwap (swap a c) := ⟨a, c, ac, rfl⟩
    have s4 : IsSwap (swap b d) := ⟨b, d, bd, rfl⟩
    have s5 : IsSwap (swap a d) := ⟨a, d, ad, rfl⟩
    have s6 : IsSwap (swap b c) := ⟨b, c, bc, rfl⟩
    have d1 := disj ab ac ad bc bd cd
    have d2 := disj ac ab ad bc.symm cd bd
    have d3 := disj ad ab ac bd.symm cd.symm bc
    have v := hX.v4 ab ac ad bc bd cd
    obtain ⟨e, he, H⟩ := exSwap ({a, b, c, d} : Finset α) (by
      have : ({a, b, c, d} : Finset α).card ≤ 4 := Finset.card_le_four
      omega)
    have H' : ∀ x y, x ≠ y → x ∈ ({a, b, c, d} : Finset α) → y ∈ ({a, b, c, d} : Finset α) →
        Disjoint (swap x y) e := by
      intro x y xy hx hy
      apply H
      rw [support_swap xy]
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hx
      · rw [Finset.mem_singleton.1 hz]; exact hy
    have e1 := H' a b ab (by simp) (by simp)
    have e2 := H' c d cd (by simp) (by simp)
    have e3 := H' a c ac (by simp) (by simp)
    have e4 := H' b d bd (by simp) (by simp)
    have e5 := H' a d ad (by simp) (by simp)
    have e6 := H' b c bc (by simp) (by simp)
    ext1 ⟨x, _ | _⟩
    · rw [Perm.mul_apply, (flip_flip _ _ _).1, (flip_flip _ _ _).1, (flip_flip _ _ _).1,
        ← hg _ _ s1 s2 d1, ← hg _ _ s3 s4 d2, ← hg _ _ s5 s6 d3, ← v, mul_assoc]
    · rw [Perm.mul_apply, (flip_flip _ _ _).2, (flip_flip _ _ _).2, (flip_flip _ _ _).2,
        sec s1 s2 he d1 e1 e2, sec s3 s4 he d2 e3 e4, sec s5 s6 he d3 e5 e6, ← v]
      congr 1
      group

theorem gen_mem {W : Type*} [Group W] (t : α → α → W) {a b : α} (ab : a ≠ b) :
    (t a b, swap a b) ∈ Subgroup.closure (gens t Finset.univ) :=
  Subgroup.subset_closure ⟨a, b, Finset.mem_univ _, Finset.mem_univ _, ab, rfl⟩

/-- `γ` acts on the first sheet like a word in the `T`'s lying over `σ` -/
def Lies (t : α → α → Perm (G × Bool)) (γ : G) (σ : Perm α) : Prop :=
  ∃ w, (w, σ) ∈ Subgroup.closure (gens t Finset.univ) ∧ ∀ y, w (y, false) = (γ * y, false)

theorem Lies.one {t : α → α → Perm (G × Bool)} : Lies t 1 1 :=
  ⟨1, Subgroup.one_mem _, fun y => by simp⟩

theorem Lies.mul {t : α → α → Perm (G × Bool)} {γ δ : G} {σ τ : Perm α} (h1 : Lies t γ σ)
    (h2 : Lies t δ τ) : Lies t (γ * δ) (σ * τ) := by
  obtain ⟨v, hv, h1⟩ := h1
  obtain ⟨w, hw, h2⟩ := h2
  exact ⟨v * w, Subgroup.mul_mem _ hv hw, fun y => by rw [Perm.mul_apply, h2, h1, mul_assoc]⟩

theorem Sol.lies (hX : Sol X) {g : Perm α → G}
    (hg : ∀ s t, IsSwap s → IsSwap t → Disjoint s t → X (s * t) = g s * (g t)⁻¹) :
    ∀ (m : ℕ) (h : Perm α), h.support.card ≤ m → Inv2 h →
      Lies (fun a b => flip (g (swap a b))) (X h) h := by
  intro m
  induction m with
  | zero =>
    intro h hm hh
    exact absurd (card_support_eq_zero.1 (Nat.le_zero.1 hm)) hh.ne
  | succ m ih =>
    intro h hm hh
    have hhx : ∀ x, h (h x) = x := fun x => by rw [← Perm.mul_apply, hh.sq, Perm.one_apply]
    obtain ⟨a, ha⟩ : ∃ a, h a ≠ a := by
      by_contra hc
      push Not at hc
      exact hh.ne (Equiv.ext hc)
    obtain ⟨b, hb⟩ : ∃ b, b = h a := ⟨_, rfl⟩
    have hba : h b = a := by rw [hb, hhx]
    have ab : a ≠ b := fun e => ha (by rw [← hb, ← e])
    obtain ⟨c, hc⟩ : ∃ c, (swap a b * h) c ≠ c := by
      by_contra hc
      push Not at hc
      have e : swap a b * h = 1 := Equiv.ext hc
      have := congrArg sign e
      rw [Perm.sign_mul, sign_swap ab, hh.even, Perm.sign_one] at this
      exact absurd this (by decide)
    have ca : c ≠ a := by
      rintro rfl
      apply hc
      rw [Perm.mul_apply, ← hb, swap_apply_right]
    have cb : c ≠ b := by
      rintro rfl
      apply hc
      rw [Perm.mul_apply, hba, swap_apply_left]
    have hcc : h c ≠ c := by
      intro e
      apply hc
      rw [Perm.mul_apply, e, swap_apply_of_ne_of_ne ca cb]
    obtain ⟨d, hd⟩ : ∃ d, d = h c := ⟨_, rfl⟩
    have hdc : h d = c := by rw [hd, hhx]
    have cd : c ≠ d := fun e => hcc (by rw [← hd, ← e])
    have ad : a ≠ d := fun e => cb (by rw [← hdc, ← e, hb])
    have bd : b ≠ d := fun e => ca (by rw [← hdc, ← e, hba])
    have s1 : IsSwap (swap a b) := ⟨a, b, ab, rfl⟩
    have s2 : IsSwap (swap c d) := ⟨c, d, cd, rfl⟩
    have dd := disj ab ca.symm ad cb.symm bd cd
    have ik := inv2_mul s1 s2 dd
    have base : Lies (fun a b => flip (g (swap a b))) (X (swap a b * swap c d))
        (swap a b * swap c d) := by
      refine ⟨flip (g (swap a b)) * flip (g (swap c d)), ?_, fun y => ?_⟩
      · exact Subgroup.mul_mem _
          (gen_mem _ ab)
          (gen_mem _ cd)
      · rw [(flip_flip _ _ _).1, ← hg _ _ s1 s2 dd]
    set k := swap a b * swap c d with hk
    by_cases e : h = k
    · rw [e]; exact base
    have comm : Commute k h := by
      have c1 : Commute (swap a b) h := by
        have := mul_swap_eq_swap_mul h a b
        rw [← hb, hba, swap_comm b a] at this
        exact this.symm
      have c2 : Commute (swap c d) h := by
        have := mul_swap_eq_swap_mul h c d
        rw [← hd, hdc, swap_comm d c] at this
        exact this.symm
      exact c1.mul_left c2
    have ikh : Inv2 (k * h) := by
      refine ⟨?_, ?_, ?_⟩
      · calc k * h * (k * h) = k * (h * k) * h := by simp only [mul_assoc]
          _ = (k * k) * (h * h) := by rw [← comm.eq]; simp only [mul_assoc]
          _ = 1 := by rw [ik.sq, hh.sq, one_mul]
      · intro h1
        apply e
        calc h = k * k * h := by rw [ik.sq, one_mul]
          _ = k := by rw [mul_assoc, h1, mul_one]
      · rw [Perm.sign_mul, ik.even, hh.even, one_mul]
    have kk : k * (k * h) = h := by rw [← mul_assoc, ik.sq, one_mul]
    have hlt : (k * h).support.card < h.support.card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨a, mem_support.2 ha, ?_⟩
        rw [notMem_support, Perm.mul_apply, ← hb, hk, Perm.mul_apply,
          swap_apply_of_ne_of_ne cb.symm bd, swap_apply_right]
      · intro x hx
        rw [mem_support] at hx ⊢
        intro hx1
        apply hx
        rw [Perm.mul_apply, hx1, hk, Perm.mul_apply, swap_apply_of_ne_of_ne (a := c) (b := d),
          swap_apply_of_ne_of_ne]
        · rintro rfl; exact ha hx1
        · rintro rfl; exact ab (hba.symm.trans hx1)
        · rintro rfl; exact hcc hx1
        · rintro rfl; exact cd (hdc.symm.trans hx1)
    have L := base.mul (ih (k * h) (by omega) ikh)
    rwa [hX.mul k (k * h) ik ikh (fun h1 => hh.ne (by
      have : k * 1 = k * h := by rw [mul_one]; exact h1
      exact (mul_left_cancel this).symm)) ((Commute.refl k).mul_right comm), kk] at L

end Lift

section Final
open Equiv Equiv.Perm

/-- Proposition 6.2 and Corollary 6.3: the homomorphism `x_h ↦ h`. -/
theorem rels_hold (H : Type*) [Group H] :
    ∀ r ∈ solutionRels (matrixM H), FreeGroup.lift (fun h : O2 H => (h : H)) r = 1 := by
  have two : ∀ h : O2 H, (h : H) * h = 1 := fun h => by
    have := pow_orderOf_eq_one (h : H)
    rwa [h.2, pow_two] at this
  rintro r ((⟨i, rfl⟩ | ⟨i, j, k, hi, hj, rfl⟩) | ⟨k, l, nd, hl, rfl⟩)
  · rw [map_pow, FreeGroup.lift_apply_of, pow_two, two]
  · rw [map_commutatorElement, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
      commutatorElement_eq_one_iff_commute]
    obtain ⟨s, a, b, c, rfl, ab, ac, bc, _⟩ := k
    simp only [matrixM, Set.mem_insert_iff, Set.mem_singleton_iff, ite_eq_left_iff, zero_ne_one,
      imp_false, not_not] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      first | exact Commute.refl _ | assumption | (apply Commute.symm; assumption)
  · obtain ⟨s, a, b, c, rfl, ab, ac, bc, e⟩ := k
    simp only [matrixM, Set.mem_insert_iff, Set.mem_singleton_iff, ite_eq_left_iff, zero_ne_one,
      imp_false, not_not] at hl
    have ne : ∀ {x y z : O2 H}, (x : H) * y * z = 1 → x ≠ y := by
      rintro x y z h rfl
      rw [two, one_mul] at h
      have := z.2
      rw [h, orderOf_one] at this
      omega
    have nab : a ≠ b := ne e
    have nbc : b ≠ c := by
      apply ne (z := a)
      rw [← (ab.mul_right ac).eq, ← mul_assoc]; exact e
    have nac : a ≠ c := by
      apply ne (z := b)
      rw [mul_assoc, ← bc.eq, ← mul_assoc]; exact e
    have p : l.Perm [a, b, c] := by
      rw [List.perm_ext_iff_of_nodup nd (by simp [nab, nbc, nac])]
      intro x
      rw [hl]; simp
    have hm : (FreeGroup.lift (fun h : O2 H => (h : H))) (l.map FreeGroup.of).prod
        = (l.map (fun h : O2 H => (h : H))).prod := by
      rw [map_list_prod, List.map_map]
      congr 1
      apply List.map_congr_left
      intro x _
      simp
    rw [hm, (p.map _).prod_eq']
    · simpa [mul_assoc] using e
    · rw [List.pairwise_map]
      apply List.Pairwise.imp_of_mem (R := fun _ _ => True) _ (List.pairwise_of_forall (by simp))
      intro x y hx hy _
      rw [hl] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | exact Commute.refl _ | assumption | (apply Commute.symm; assumption)

/-- The canonical homomorphism `Γ(M_H, 0) → H`, `x_h ↦ h` (Corollary 6.3). -/
noncomputable def toH (H : Type*) [Group H] : SolutionGroup (matrixM H) →* H :=
  PresentedGroup.toGroup (rels_hold H)

theorem toH_of (H : Type*) [Group H] (h : O2 H) : toH H (PresentedGroup.of h) = h :=
  PresentedGroup.toGroup.of _

theorem gen_sq (H : Type*) [Group H] (h : O2 H) :
    (PresentedGroup.of h : SolutionGroup (matrixM H)) * PresentedGroup.of h = 1 := by
  rw [← pow_two]
  exact PresentedGroup.one_of_mem (Or.inl (Or.inl ⟨h, rfl⟩))

theorem gen_mul (H : Type*) [Group H] (h k l : O2 H) (c : Commute (h : H) k) (hk : h ≠ k)
    (e : (h : H) * k = l) :
    (PresentedGroup.of h : SolutionGroup (matrixM H)) * PresentedGroup.of k
      = PresentedGroup.of l := by
  have two : ∀ h : O2 H, (h : H) * h = 1 := fun h => by
    have := pow_orderOf_eq_one (h : H)
    rwa [h.2, pow_two] at this
  have ne1 : ∀ h : O2 H, (h : H) ≠ 1 := fun h h1 => by
    have := h.2
    rw [h1, orderOf_one] at this
    omega
  have hl : h ≠ l := by
    rintro rfl
    exact ne1 k (mul_eq_left.1 e)
  have kl : k ≠ l := by
    rintro rfl
    exact ne1 h (mul_eq_right.1 e)
  have hT : ({h, k, l} : Set (O2 H)) ∈ T2 H := by
    refine ⟨h, k, l, rfl, c, ?_, ?_, ?_⟩
    · rw [← e]; exact (Commute.refl _).mul_right c
    · rw [← e]; exact c.symm.mul_right (Commute.refl _)
    · rw [e, two]
  have : (PresentedGroup.of h : SolutionGroup (matrixM H)) * PresentedGroup.of k
      * PresentedGroup.of l = 1 := by
    have := PresentedGroup.one_of_mem (rels := solutionRels (matrixM H))
      (x := ([h, k, l].map FreeGroup.of).prod)
      (Or.inr ⟨⟨_, hT⟩, [h, k, l], by simp [hk, hl, kl], by
        intro i
        simp only [matrixM, List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff,
          Set.mem_singleton_iff, ite_eq_left_iff, zero_ne_one, imp_false, not_not], rfl⟩)
    simpa [mul_assoc] using! this
  calc _ = PresentedGroup.of h * PresentedGroup.of k
      * (PresentedGroup.of l * PresentedGroup.of l) := by rw [gen_sq, mul_one]
    _ = _ := by rw [← mul_assoc, this, one_mul]

theorem inv2_iff {n : ℕ} (h : alternatingGroup (Fin n)) (hh : Inv2 (h : Perm (Fin n))) :
    orderOf h = 2 := by
  rw [← Subgroup.orderOf_coe]
  exact orderOf_eq_prime (by rw [pow_two]; exact hh.sq) hh.ne

/-- The generators of the solution group, extended by `1` to a function on all permutations. -/
noncomputable def bigX (n : ℕ) (h : Perm (Fin n)) :
    SolutionGroup (matrixM (alternatingGroup (Fin n))) :=
  open Classical in
  if hh : Inv2 h then PresentedGroup.of ⟨⟨h, mem_alternatingGroup.2 hh.even⟩, inv2_iff _ hh⟩ else 1

theorem bigX_sol (n : ℕ) : Sol (bigX n) := by
  constructor
  · intro h hh
    rw [bigX, dite_eq_left hh, gen_sq]
  · intro h k hh hk ne c
    have hhk : Inv2 (h * k) := by
      refine ⟨?_, ?_, ?_⟩
      · calc h * k * (h * k) = h * (k * h) * k := by simp only [mul_assoc]
          _ = (h * h) * (k * k) := by rw [← c.eq]; simp only [mul_assoc]
          _ = 1 := by rw [hh.sq, hk.sq, one_mul]
      · intro h1
        apply ne
        calc h = h * k * k := by rw [mul_assoc, hk.sq, mul_one]
          _ = k := by rw [h1, one_mul]
      · rw [Perm.sign_mul, hh.even, hk.even, one_mul]
    rw [bigX, bigX, bigX, dite_eq_left hh, dite_eq_left hk, dite_eq_left hhk]
    apply gen_mul
    · exact Subtype.ext c
    · intro h1
      exact ne (congrArg (fun x : O2 (alternatingGroup (Fin n)) => ((x : alternatingGroup (Fin n)) : Perm (Fin n))) h1)
    · rfl

theorem toH_injective {n : ℕ} (hn : 8 ≤ n) :
    Function.Injective (toH (alternatingGroup (Fin n))) := by
  have hc : 8 ≤ Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  have hX := bigX_sol n
  obtain ⟨g, hg⟩ := hX.exg hc
  have hR := hX.rel hc hg
  have hgen : ∀ h : O2 (alternatingGroup (Fin n)),
      Lies (fun a b => flip (g (swap a b))) (PresentedGroup.of h)
        ((h : alternatingGroup (Fin n)) : Perm (Fin n)) := by
    intro h
    have h2 : (h : alternatingGroup (Fin n)) * h = 1 := by
      have := pow_orderOf_eq_one (h : alternatingGroup (Fin n))
      rwa [h.2, pow_two] at this
    have hh : Inv2 ((h : alternatingGroup (Fin n)) : Perm (Fin n)) := by
      refine ⟨congrArg Subtype.val h2, ?_, mem_alternatingGroup.1 h.1.2⟩
      intro h1
      have h3 : (h : alternatingGroup (Fin n)) = 1 := Subtype.ext h1
      have := h.2
      rw [h3, orderOf_one] at this
      omega
    have := hX.lies hg _ _ le_rfl hh
    rwa [bigX, dite_eq_left hh] at this
  have all : ∀ γ : SolutionGroup (matrixM (alternatingGroup (Fin n))),
      Lies (fun a b => flip (g (swap a b))) γ ((toH (alternatingGroup (Fin n)) γ : alternatingGroup (Fin n)) : Perm (Fin n)) := by
    intro γ
    have hγ : γ ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels :=
        solutionRels (matrixM (alternatingGroup (Fin n)))))) := by
      rw [PresentedGroup.closure_range_of]; trivial
    induction hγ using Subgroup.closure_induction_left with
    | one => rw [map_one]; exact Lies.one
    | mul_left x hx y _ hy =>
      obtain ⟨h, rfl⟩ := hx
      rw [map_mul, toH_of]
      exact (hgen h).mul hy
    | inv_mul_cancel x hx y _ hy =>
      obtain ⟨h, rfl⟩ := hx
      rw [inv_eq_of_mul_eq_one_left (gen_sq _ h), map_mul, toH_of]
      exact (hgen h).mul hy
  rw [injective_iff_map_eq_one]
  intro γ h1
  obtain ⟨w, hw, h2⟩ := all γ
  have := hR.faithful (by omega) _ _ hw (by rw [h1]; rfl)
  have h3 := h2 1
  change w = 1 at this
  rw [this, Perm.one_apply, mul_one] at h3
  exact (congrArg Prod.fst h3).symm

theorem toH_surjective {n : ℕ} (hn : 5 ≤ n) :
    Function.Surjective (toH (alternatingGroup (Fin n))) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff,
    ← alternatingGroup.closure_cycleType_eq_two_two_eq_top (by simpa using hn),
    Subgroup.closure_le]
  intro h hh
  have : orderOf h = 2 := by
    rw [← Subgroup.orderOf_coe, ← lcm_cycleType]
    have hh' : cycleType (h : Perm (Fin n)) = {2, 2} := hh
    rw [hh']; decide
  exact ⟨PresentedGroup.of ⟨h, this⟩, toH_of _ _⟩

/-- The canonical map `x_h ↦ h` is an isomorphism `Γ(M_{A_n}, 0) ≅ A_n` for all `n ≥ 8`. -/
theorem toH_bijective {n : ℕ} (hn : 8 ≤ n) :
    Function.Bijective (toH (alternatingGroup (Fin n))) :=
  ⟨toH_injective hn, toH_surjective (by omega)⟩

theorem solution : Statement := fun _ hn =>
  ⟨MulEquiv.ofBijective _ (toH_bijective hn)⟩

end Final

end Swarm
