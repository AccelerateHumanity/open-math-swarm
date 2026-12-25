import Mathlib

namespace Swarm

open Equiv

/-- The relations (13), (14), (15) of Proposition 6.2 of arXiv:2311.04889, on generators indexed
by the elements of order `2` of a group `H`:
`x_h ^ 2 = 1`; `x_h x_k = x_k x_h` whenever `h k = k h`; and `x_h x_k x_l = 1` whenever
`h, k, l` commute pairwise and `h k l = 1`. -/
def solutionRels (H : Type*) [Group H] : Set (FreeGroup {h : H // orderOf h = 2}) :=
  {r | (∃ h, r = FreeGroup.of h ^ 2) ∨
    (∃ h k, Commute (h : H) (k : H) ∧ r = ⁅FreeGroup.of h, FreeGroup.of k⁆) ∨
    (∃ h k l, Commute (h : H) (k : H) ∧ Commute (h : H) (l : H) ∧ Commute (k : H) (l : H) ∧
      (h : H) * k * l = 1 ∧ r = FreeGroup.of h * FreeGroup.of k * FreeGroup.of l)}

/-- The homogeneous solution group `Γ(M_H, 0)` of the linear system
`x_h + x_k + x_l = 0 (mod 2)`, one equation for each triple of pairwise commuting elements of
order two of `H` with product `1`, in the presentation of Proposition 6.2 of arXiv:2311.04889. -/
abbrev SolutionGroup (H : Type*) [Group H] : Type _ := PresentedGroup (solutionRels H)

/-- Remark 6.9 of arXiv:2311.04889 (van Dobben de Bruyn, Roberson, Schmidt): for every `n ≥ 8`
the homogeneous solution group `Γ(M_{A_n}, 0)` is isomorphic to the alternating group `A_n`;
more precisely, the canonical map `x_h ↦ h` is an isomorphism. -/
def Statement : Prop :=
  ∀ n : ℕ, 8 ≤ n → ∃ e : SolutionGroup (alternatingGroup (Fin n)) ≃* alternatingGroup (Fin n),
    ∀ h : {h : alternatingGroup (Fin n) // orderOf h = 2}, e (PresentedGroup.of h) = h

section Alg
variable {α W : Type*} [Group W]

/-- Elements `t a b` indexed by transpositions: involutions, commuting when disjoint, and
satisfying the Klein four-group relation. -/
structure Rel (t : α → α → W) : Prop where
  symm : ∀ a b, t a b = t b a
  sq : ∀ a b, a ≠ b → t a b * t a b = 1
  comm : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    t a b * t c d = t c d * t a b
  v4 : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    t a b * t c d * (t a c * t b d) = t a d * t b c

variable {t : α → α → W}

theorem Rel.c1 (h : Rel t) {a b : α} (hab : a ≠ b) (y : W) : t a b * (t a b * y) = y := by
  rw [← mul_assoc, h.sq a b hab, one_mul]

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

/-- The relations force the conjugation rule for transpositions (at least six points). -/
theorem Rel.conj (h : Rel t) (hn : 6 ≤ Fintype.card α) {a x w : α} (ax : a ≠ x) (aw : a ≠ w)
    (xw : x ≠ w) : t a x * t x w * t a x = t a w := by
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
  -- `t a w` inverts `z x w`
  have Pi : ∀ {a x w}, x ≠ w → a ≠ x → a ≠ w → SemiconjBy (t a w) (z x w) (z x w)⁻¹ := by
    intro a x w xw ax aw
    have : (t a w * z x w) * (t a w * z x w) = 1 := by
      rw [← P0 xw ax aw]
      simp only [mul_assoc, h.c1 ax, h.c1 xw, h.sq a x ax]
    unfold SemiconjBy
    rw [eq_inv_mul_iff_mul_eq, ← mul_left_inj (z x w * t a w), ← mul_left_inj (z x w)]
    have k : z x w * (t a w * z x w) * (z x w * t a w) * z x w
        = z x w * (t a w * z x w) * z x w * (t a w * z x w) := by simp only [mul_assoc]
    have k3 : z x w * t a w * z x w = t a w := by
      calc _ = t a w * ((t a w * z x w) * (t a w * z x w)) := by
            simp only [mul_assoc, h.c1 aw]
        _ = _ := by rw [this, mul_one]
    rw [← mul_assoc, k3]
  have Pinv : ∀ {x w}, x ≠ w → z x w = (z x w)⁻¹ := by
    intro x w xw
    obtain ⟨a, ha⟩ := fresh [x, w] (by simp; omega)
    obtain ⟨b, hb⟩ := fresh [x, w, a] (by simp; omega)
    obtain ⟨c, hc⟩ := fresh [x, w, a, b] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha hb hc
    obtain ⟨ax, aw⟩ := ha
    obtain ⟨bx, bw, ba⟩ := hb
    obtain ⟨cx, cw, ca, cb⟩ := hc
    have key : ∀ {i j k}, i ≠ x → i ≠ w → j ≠ x → j ≠ w → k ≠ x → k ≠ w → j ≠ k →
        SemiconjBy (t i w * t j k) (z x w) (z x w)⁻¹ := by
      intro i j k ix iw jx jw kx kw jk
      exact (Pi xw ix iw).mul_left (P1 xw jk jx jw kx kw)
    have ka := key ax aw bx bw cx cw (Ne.symm cb)
    have kb := key bx bw ax aw cx cw (Ne.symm ca)
    have kc := key cx cw ax aw bx bw (Ne.symm ba)
    have v := h.v4 w a b c (Ne.symm aw) (Ne.symm bw) (Ne.symm cw) (Ne.symm ba) (Ne.symm ca)
      (Ne.symm cb)
    rw [h.symm w a, h.symm w b, h.symm w c] at v
    rw [← v] at kc
    have k2 := ka.inv_right.mul_left kb
    rw [inv_inv] at k2
    exact mul_right_cancel (k2.eq.symm.trans kc.eq)
  have P2 : ∀ {a x w}, x ≠ w → a ≠ x → a ≠ w → Commute (t a w) (z x w) := by
    intro a x w xw ax aw
    have e := Pi xw ax aw
    rwa [← Pinv xw] at e
  have P2' : ∀ {a x w}, x ≠ w → a ≠ x → a ≠ w → Commute (t w a) (z x w) := by
    intro a x w xw ax aw
    rw [h.symm]; exact P2 xw ax aw
  -- `z x b` does not depend on `b`
  have star : ∀ {x b w a}, x ≠ b → x ≠ w → x ≠ a → b ≠ w → b ≠ a → w ≠ a →
      z x b * z w x = z w a * z x w := by
    intro x b w a xb xw xa bw ba wa
    have L : t b w * (t a x * t x w * t a x) * t b w = t a b * (z x b * z w x) := by
      have k1 := h.comm b w a x bw ba (Ne.symm xb) wa (Ne.symm xw) (Ne.symm xa)
      have k2 : t b w * t x w * t b w = t b x * z w x := by
        rw [h.symm x w]; exact P0 (Ne.symm xw) bw (Ne.symm xb)
      have k3 := (P2 (Ne.symm xw) (Ne.symm wa) (Ne.symm xa)).eq
      have k4 := P0 (a := a) xb (Ne.symm xa) (Ne.symm ba)
      calc _ = (t b w * t a x) * t x w * (t a x * t b w) := by simp only [mul_assoc]
        _ = t a x * (t b w * t x w * t b w) * t a x := by
            rw [← k1, k1]; simp only [mul_assoc]; rw [← k1]
        _ = t a x * t x b * (z w x * t a x) := by rw [k2, h.symm b x]; simp only [mul_assoc]
        _ = t a x * t x b * t a x * z w x := by rw [← k3]; simp only [mul_assoc]
        _ = _ := by rw [k4, mul_assoc]
    have R : t b w * (t a w * z x w) * t b w = t a b * (z w a * z x w) := by
      have k1 := (P2 xw (Ne.symm xb) bw).eq
      have k2 := P0 (a := b) wa bw ba
      calc _ = t b w * t w a * (z x w * t b w) := by rw [h.symm w a]; simp only [mul_assoc]
        _ = t b w * t w a * t b w * z x w := by rw [← k1]; simp only [mul_assoc]
        _ = _ := by rw [k2, h.symm b a, mul_assoc]
    rw [P0 xw (Ne.symm xa) (Ne.symm wa), R] at L
    exact (mul_left_cancel L).symm
  have Q : ∀ {x b c}, x ≠ b → x ≠ c → z x b = z x c := by
    intro x b c xb xc
    obtain ⟨w, hw⟩ := fresh [x, b, c] (by simp; omega)
    obtain ⟨a, ha⟩ := fresh [x, b, c, w] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hw ha
    obtain ⟨wx, wb, wc⟩ := hw
    obtain ⟨a1, a2, a3, a4⟩ := ha
    exact mul_right_cancel ((star xb (Ne.symm wx) (Ne.symm a1) (Ne.symm wb) (Ne.symm a2)
      (Ne.symm a4)).trans (star xc (Ne.symm wx) (Ne.symm a1) (Ne.symm wc) (Ne.symm a3)
      (Ne.symm a4)).symm)
  -- conjugating the Klein four-group relation kills `z`
  have Z : ∀ {a u}, a ≠ u → z a u = 1 := by
    intro a u au
    obtain ⟨b, hb⟩ := fresh [a] (by simp; omega)
    obtain ⟨c, hc⟩ := fresh [a, b] (by simp; omega)
    obtain ⟨d, hd⟩ := fresh [a, b, c] (by simp; omega)
    obtain ⟨e, he⟩ := fresh [a, b, c, d] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb hc hd he
    obtain ⟨ca, cb⟩ := hc
    obtain ⟨da, db, dc⟩ := hd
    obtain ⟨ea, eb, ec, ed⟩ := he
    rw [Q au (Ne.symm hb)]
    set y := z a b with hy
    have p : ∀ {i}, a ≠ i → e ≠ i → t e a * t a i * t e a = t e i * y := by
      intro i ai ei
      rw [P0 ai ea ei, Q ai (Ne.symm hb)]
    have q : ∀ {i j}, i ≠ a → j ≠ a → i ≠ j → Commute (t i j) y := by
      intro i j ia ja ij
      rw [hy, Q (Ne.symm hb) (Ne.symm ja)]
      exact P2 (Ne.symm ja) ia ij
    have r : ∀ {i j}, i ≠ a → j ≠ a → i ≠ j → e ≠ i → e ≠ j →
        t e a * t i j * t e a = t i j := by
      intro i j ia ja ij ei ej
      rw [h.comm e a i j ea ei ej (Ne.symm ia) (Ne.symm ja) ij, mul_assoc, h.sq _ _ ea, mul_one]
    have yy : y * y = 1 := by
      have := Pinv (Ne.symm hb)
      rw [← hy] at this
      exact mul_eq_one_iff_eq_inv.2 this
    have v := h.v4 a b c d (Ne.symm hb) (Ne.symm ca) (Ne.symm da) (Ne.symm cb) (Ne.symm db)
      (Ne.symm dc)
    have v' := h.v4 e b c d eb ec ed (Ne.symm cb) (Ne.symm db) (Ne.symm dc)
    have L : t e a * (t a b * t c d * (t a c * t b d)) * t e a
        = t e b * t c d * (t e c * t b d) := by
      calc _ = (t e a * t a b * t e a) * (t e a * t c d * t e a) *
            ((t e a * t a c * t e a) * (t e a * t b d * t e a)) := by
              simp only [mul_assoc, h.c1 ea]
        _ = t e b * (y * (t c d * t e c)) * (y * t b d) := by
              rw [p (Ne.symm hb) eb, p (Ne.symm ca) ec, r ca da (Ne.symm dc) ec ed,
                r hb da (Ne.symm db) eb ed]
              simp only [mul_assoc]
        _ = t e b * (t c d * t e c) * (y * y) * t b d := by
              rw [← ((q ca da (Ne.symm dc)).mul_left (q ea ca ec)).eq]
              simp only [mul_assoc]
        _ = _ := by rw [yy, mul_one]; simp only [mul_assoc]
    have R : t e a * (t a d * t b c) * t e a = t e d * t b c * y := by
      calc _ = (t e a * t a d * t e a) * (t e a * t b c * t e a) := by
              simp only [mul_assoc, h.c1 ea]
        _ = t e d * (y * t b c) := by
              rw [p (Ne.symm da) ed, r hb ca (Ne.symm cb) eb ec, mul_assoc]
        _ = _ := by rw [← (q hb ca (Ne.symm cb)).eq, mul_assoc]
    rw [v, R, v'] at L
    exact mul_eq_left.1 L
  rw [P0 xw ax aw, Z xw, mul_one]

variable [DecidableEq α]

/-- The graph subgroup of `swap a b ↦ t a b` for transpositions inside `S`. -/
def grph (t : α → α → W) (S : Set α) : Subgroup (Perm α × W) :=
  Subgroup.closure {p | ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ p = (swap a b, t a b)}

theorem grph_fix {S : Set α} {p : Perm α × W} (hp : p ∈ grph t S) : ∀ m ∉ S, p.1 m = m := by
  induction hp using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hx
    intro m hm
    exact swap_apply_of_ne_of_ne (fun e => hm (e ▸ ha)) (fun e => hm (e ▸ hb))
  | one => intro m _; rfl
  | mul x y _ _ hx hy => intro m hm; simp [hx m hm, hy m hm]
  | inv x _ hx => intro m hm; simp [Perm.inv_eq_iff_eq, hx m hm]

theorem grph_inj (h : Rel t) (hn : 6 ≤ Fintype.card α) (S : Finset α) :
    ∀ w : W, ((1 : Perm α), w) ∈ grph t (S : Set α) → w = 1 := by
  induction S using Finset.induction_on with
  | empty =>
    intro w hw
    have : grph t ((∅ : Finset α) : Set α) = ⊥ := by simp [grph]
    rw [this, Subgroup.mem_bot] at hw
    exact congrArg Prod.snd hw
  | insert m S hm ih =>
    have gen : ∀ {a b}, a ∈ S → b ∈ S → a ≠ b → (swap a b, t a b) ∈ grph t (S : Set α) :=
      fun ha hb hab => Subgroup.subset_closure ⟨_, ha, _, hb, hab, rfl⟩
    have key : ∀ p ∈ grph t ((insert m S : Finset α) : Set α),
        p ∈ grph t (S : Set α) ∨ ∃ i ∈ S, ∃ q ∈ grph t (S : Set α), p = (swap i m, t i m) * q := by
      have step : ∀ a b, a ∈ insert m S → b ∈ insert m S → a ≠ b → ∀ p : Perm α × W,
          (p ∈ grph t (S : Set α) ∨ ∃ i ∈ S, ∃ q ∈ grph t (S : Set α),
            p = (swap i m, t i m) * q) →
          ((swap a b, t a b) * p ∈ grph t (S : Set α) ∨ ∃ i ∈ S, ∃ q ∈ grph t (S : Set α),
            (swap a b, t a b) * p = (swap i m, t i m) * q) := by
        have stepm : ∀ a, a ∈ S → ∀ p : Perm α × W,
            (p ∈ grph t (S : Set α) ∨ ∃ i ∈ S, ∃ q ∈ grph t (S : Set α),
              p = (swap i m, t i m) * q) →
            ((swap a m, t a m) * p ∈ grph t (S : Set α) ∨ ∃ i ∈ S, ∃ q ∈ grph t (S : Set α),
              (swap a m, t a m) * p = (swap i m, t i m) * q) := by
          rintro a ha p (hp | ⟨i, hi, q, hq, rfl⟩)
          · exact Or.inr ⟨a, ha, p, hp, rfl⟩
          · have am : a ≠ m := fun e => hm (e ▸ ha)
            have im : i ≠ m := fun e => hm (e ▸ hi)
            by_cases hai : a = i
            · subst hai
              left
              have : ((swap a m, t a m) : Perm α × W) * ((swap a m, t a m) * q) = q := by
                ext1
                · simp
                · simp [h.c1 am]
              rwa [this]
            · right
              refine ⟨i, hi, (swap i a, t i a) * q, mul_mem (gen hi ha (Ne.symm hai)) hq, ?_⟩
              have e1 : t a m * t i m = t i m * t i a := by
                have := h.conj hn (a := i) (x := m) (w := a) im (Ne.symm hai) (Ne.symm am)
                rw [← this, h.symm m a]; simp only [mul_assoc, h.c1 im]
              have e2 : swap a m * swap i m = swap i m * swap i a := by
                rw [swap_comm i m, ← swap_mul_swap_mul_swap (x := i) (y := m) (z := a) im
                  (Ne.symm hai)]
                sorry
              rw [← mul_assoc, ← mul_assoc]
              congr 1
              ext1
              · exact e2
              · exact e1
        intro a b ha hb hab p hp
        rcases Finset.mem_insert.1 ha with rfl | ha'
        · rcases Finset.mem_insert.1 hb with rfl | hb'
          · exact absurd rfl hab
          · rw [swap_comm, h.symm]; exact stepm b hb' p hp
        · rcases Finset.mem_insert.1 hb with rfl | hb'
          · exact stepm a ha' p hp
          · rcases hp with hp | ⟨i, hi, q, hq, rfl⟩
            · exact Or.inl (mul_mem (gen ha' hb' hab) hp)
            · right
              have am : a ≠ m := fun e => hm (e ▸ ha')
              have bm : b ≠ m := fun e => hm (e ▸ hb')
              have im : i ≠ m := fun e => hm (e ▸ hi)
              have main : ∃ j ∈ S, t a b * t i m = t j m * t a b ∧
                  swap a b * swap i m = swap j m * swap a b := by
                have cj : ∀ {a b}, a ≠ b → a ≠ m → b ≠ m → t a b * t b m = t a m * t a b := by
                  intro a b ab am bm
                  rw [← h.conj hn ab am bm]
                  simp only [mul_assoc, h.sq a b ab, mul_one]
                have sj : ∀ i, swap a b * swap i m = swap (swap a b i) m * swap a b := by
                  intro i
                  have := swap_apply_of_ne_of_ne (Ne.symm am) (Ne.symm bm)
                  have k := Equiv.mul_swap_eq_swap_mul (swap a b) i m
                  rwa [this] at k
                by_cases hia : i = a
                · subst hia
                  refine ⟨b, hb', ?_, ?_⟩
                  · rw [h.symm i b]; exact cj (Ne.symm hab) bm am
                  · simpa using sj i
                · by_cases hib : i = b
                  · subst hib
                    exact ⟨a, ha', cj hab am bm, by simpa using sj i⟩
                  · refine ⟨i, hi, h.comm _ _ _ _ hab (Ne.symm hia) am (Ne.symm hib) bm im, ?_⟩
                    simpa [swap_apply_of_ne_of_ne hia hib] using sj i
              obtain ⟨j, hj, e1, e2⟩ := main
              refine ⟨j, hj, (swap a b, t a b) * q, mul_mem (gen ha' hb' hab) hq, ?_⟩
              rw [← mul_assoc, ← mul_assoc]
              congr 1
              ext1
              · exact e2
              · exact e1
      intro p hp
      induction hp using Subgroup.closure_induction_left with
      | one => exact Or.inl (one_mem _)
      | mul_left x hx y _ hy =>
        obtain ⟨a, ha, b, hb, hab, rfl⟩ := hx
        exact step a b (by exact_mod_cast ha) (by exact_mod_cast hb) hab y hy
      | inv_mul_cancel x hx y _ hy =>
        obtain ⟨a, ha, b, hb, hab, rfl⟩ := hx
        have : ((swap a b, t a b) : Perm α × W)⁻¹ = (swap a b, t a b) := by
          ext1
          · simp
          · exact inv_eq_of_mul_eq_one_left (h.sq a b hab)
        rw [this]
        exact step a b (by exact_mod_cast ha) (by exact_mod_cast hb) hab y hy
    intro w hw
    rcases key _ hw with h1 | ⟨i, hi, q, hq, e⟩
    · exact ih w h1
    · exfalso
      have im : i ≠ m := fun e => hm (e ▸ hi)
      have h2 := grph_fix hq m (by exact_mod_cast hm)
      have h3 := congrArg (fun p : Perm α × W => p.1 m) e
      simp [h2] at h3
      exact im h3.symm

end Alg

section Glue
variable {G : Type*} [Group G]

/-- The involution `(x,0) ↦ (g⁻¹x,1)`, `(x,1) ↦ (gx,0)` of `G × {0,1}`. -/
def flip (g : G) : Perm (G × Bool) :=
  Function.Involutive.toPerm (fun p => if p.2 then (g * p.1, false) else (g⁻¹ * p.1, true)) (by
    rintro ⟨x, _ | _⟩ <;> simp)

@[simp] theorem flip_false (g x : G) : flip g (x, false) = (g⁻¹ * x, true) := rfl
@[simp] theorem flip_true (g x : G) : flip g (x, true) = (g * x, false) := rfl

theorem flip_sq (g : G) : flip g * flip g = 1 := by
  ext1 ⟨x, _ | _⟩ <;> simp

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Even permutations of order two. -/
def Inv2 (h : Perm α) : Prop := Perm.sign h = 1 ∧ h * h = 1 ∧ h ≠ 1

theorem inv2_mk {a b c d : α} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c)
    (bd : b ≠ d) (cd : c ≠ d) : Inv2 (swap a b * swap c d) := by
  have hc : swap a b * swap c d = swap c d * swap a b := by
    ext x; simp only [Perm.mul_apply, swap_apply_def]; split_ifs <;> simp_all
  refine ⟨by simp [Perm.sign_swap ab, Perm.sign_swap cd], ?_, fun e => ?_⟩
  · calc _ = swap a b * swap c d * (swap c d * swap a b) := by rw [← hc]
      _ = 1 := by simp [mul_assoc]
  · have := congrArg (fun p : Perm α => p a) e
    simp [swap_apply_of_ne_of_ne ac ad] at this
    exact ab this.symm

/-- A system of elements satisfying the relations of the solution group. -/
structure Sys (X : Perm α → G) : Prop where
  sq : ∀ h, Inv2 h → X h * X h = 1
  mul : ∀ h k, Inv2 h → Inv2 k → h ≠ k → h * k = k * h → X h * X k = X (h * k)

variable {X : Perm α → G}

/-- `X ((a b)(c d))`. -/
def D (X : Perm α → G) (a b c d : α) : G := X (swap a b * swap c d)

theorem D_l (a b c d : α) : D X a b c d = D X b a c d := by rw [D, D, swap_comm]
theorem D_r (a b c d : α) : D X a b c d = D X a b d c := by rw [D, D, swap_comm c d]

theorem D_s {a b c d : α} (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c)
    (bd : b ≠ d) : D X a b c d = D X c d a b := by
  rw [D, D]; congr 1
  ext x; simp only [Perm.mul_apply, swap_apply_def]; split_ifs <;> simp_all

theorem D_sq (h : Sys X) {a b c d : α} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c)
    (bd : b ≠ d) (cd : c ≠ d) : D X a b c d * D X a b c d = 1 :=
  h.sq _ (inv2_mk ab ac ad bc bd cd)

end Glue
end Swarm
