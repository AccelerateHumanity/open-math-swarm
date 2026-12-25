import Mathlib
namespace Swarm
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
end Swarm
