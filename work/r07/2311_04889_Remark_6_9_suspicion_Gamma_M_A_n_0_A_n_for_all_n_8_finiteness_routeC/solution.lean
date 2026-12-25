import Mathlib

namespace Swarm

open Equiv

/-- The relations (13), (14), (15) of Proposition 6.2 of arXiv:2311.04889, on generators indexed
by the elements of order `2` of a group `H`:
`x_h ^ 2 = 1`; `x_h x_k = x_k x_h` whenever `h k = k h`; and `x_h x_k x_l = 1` whenever
`h, k, l` commute pairwise and `h k l = 1`. -/
def solutionRels (H : Type*) [Group H] : Set (FreeGroup {h : H // orderOf h = 2}) :=
  {r | (∃ h, r = FreeGroup.of h ^ 2) ∨
    (∃ h k : {h : H // orderOf h = 2}, Commute (h : H) (k : H) ∧ 
      r = FreeGroup.of h * FreeGroup.of k * (FreeGroup.of h)⁻¹ * (FreeGroup.of k)⁻¹) ∨
    (∃ h k l : {h : H // orderOf h = 2}, Commute (h : H) (k : H) ∧ Commute (h : H) (l : H) ∧ Commute (k : H) (l : H) ∧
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
    have k3 : z x w * t a w * z x w = t a w := by
      calc _ = t a w * ((t a w * z x w) * (t a w * z x w)) := by
            simp only [mul_assoc, h.c1 aw]
        _ = _ := by rw [this, mul_one]
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, k3]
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

omit [Fintype α] in
theorem grph_fix {S : Set α} {p : Perm α × W} (hp : p ∈ grph t S) : ∀ m ∉ S, p.1 m = m := by
  induction hp using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hx
    intro m hm
    exact swap_apply_of_ne_of_ne (fun e => hm (e ▸ ha)) (fun e => hm (e ▸ hb))
  | one => intro m _; rfl
  | mul x y _ _ hx hy => intro m hm; simp [hx m hm, hy m hm]
  | inv x _ hx => intro m hm; exact Perm.inv_eq_iff_eq.2 (hx m hm).symm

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
                have k := Equiv.mul_swap_eq_swap_mul (swap i m) i a
                rw [swap_apply_left, swap_apply_of_ne_of_ne (Ne.symm hai |>.symm) am] at k
                rw [k, swap_comm a m]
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

omit [Fintype α] in
theorem sc {a b c d : α} (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    Commute (swap a b) (swap c d) := by
  change swap a b * swap c d = swap c d * swap a b
  rw [Equiv.mul_swap_eq_swap_mul, swap_apply_of_ne_of_ne (Ne.symm ac) (Ne.symm bc),
    swap_apply_of_ne_of_ne (Ne.symm ad) (Ne.symm bd)]

omit [Group G] [Fintype α] in
theorem D_l (a b c d : α) : D X a b c d = D X b a c d := by rw [D, D, swap_comm]
omit [Group G] [Fintype α] in
theorem D_s {a b c d : α} (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c)
    (bd : b ≠ d) : D X a b c d = D X c d a b := by
  rw [D, D, (sc ac ad bc bd).eq]

theorem D_sq (h : Sys X) {a b c d : α} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c)
    (bd : b ≠ d) (cd : c ≠ d) : D X a b c d * D X a b c d = 1 :=
  h.sq _ (inv2_mk ab ac ad bc bd cd)

theorem D_m (h : Sys X) {a b c d e f : α} (ab : a ≠ b) (cd : c ≠ d) (ef : e ≠ f)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (ce : c ≠ e) (cf : c ≠ f) (de : d ≠ e) (df : d ≠ f)
    (ae : a ≠ e) (af : a ≠ f) (be : b ≠ e) (bf : b ≠ f) :
    D X a b c d * D X c d e f = D X a b e f := by
  have k1 := sc ac ad bc bd
  have k2 := sc ce cf de df
  have k3 := sc ae af be bf
  have e1 : swap a b * swap c d * (swap c d * swap e f) = swap a b * swap e f := by
    rw [mul_assoc, ← mul_assoc (swap c d) (swap c d), swap_mul_self, one_mul]
  unfold D
  rw [h.mul _ _ (inv2_mk ab ac ad bc bd cd) (inv2_mk cd ce cf de df ef), e1]
  · intro e
    have := congrArg (fun p : Perm α => p a) e
    simp only [Perm.mul_apply, swap_apply_of_ne_of_ne ac ad, swap_apply_of_ne_of_ne ae af,
      swap_apply_left] at this
    exact ab this.symm
  · exact ((k1.mul_right k3).mul_left ((Commute.refl _).mul_right k2)).eq

theorem D_v4 (h : Sys X) {a b c d : α} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c)
    (bd : b ≠ d) (cd : c ≠ d) : D X a b c d * D X a c b d = D X a d b c := by
  have e1 : swap a b * swap c d * (swap a c * swap b d) = swap a d * swap b c := by
    ext x; simp only [Perm.mul_apply, swap_apply_def]; grind
  have e2 : swap a c * swap b d * (swap a b * swap c d) = swap a d * swap b c := by
    ext x; simp only [Perm.mul_apply, swap_apply_def]; grind
  unfold D
  rw [h.mul _ _ (inv2_mk ab ac ad bc bd cd) (inv2_mk ac ab ad (Ne.symm bc) cd bd), e1]
  · intro e
    have := congrArg (fun p : Perm α => p a) e
    simp only [Perm.mul_apply, swap_apply_of_ne_of_ne ac ad, swap_apply_of_ne_of_ne ab ad,
      swap_apply_left] at this
    exact bc this
  · rw [e1, e2]

/-- `c d` is a transposition avoiding `a`, `b`. -/
def Av (a b c d : α) : Prop := a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d

theorem ex_gamma (h : Sys X) (hn : 8 ≤ Fintype.card α) {o p : α} (op : o ≠ p) (a b : α) :
    ∃ g : G, a ≠ b → ∀ c d, c ≠ d → Av a b c d → Av o p c d →
      D X a b c d * D X c d o p = g := by
  by_cases ab : a = b
  · exact ⟨1, fun h => absurd ab h⟩
  have step : ∀ c d c' d', c ≠ d → c' ≠ d' → Av a b c d → Av o p c d → Av a b c' d' →
      Av o p c' d' → Av c d c' d' →
      D X a b c d * D X c d o p = D X a b c' d' * D X c' d' o p := by
    rintro c d c' d' cd cd' ⟨h1, h2, h3, h4⟩ ⟨i1, i2, i3, i4⟩ ⟨j1, j2, j3, j4⟩ ⟨k1, k2, k3, k4⟩
      ⟨l1, l2, l3, l4⟩
    rw [← D_m h ab cd' cd j1 j2 j3 j4 l1.symm l3.symm l2.symm l4.symm h1 h2 h3 h4, mul_assoc,
      D_m h cd' cd op l1.symm l3.symm l2.symm l4.symm i1.symm i3.symm i2.symm i4.symm
        k1.symm k3.symm k2.symm k4.symm]
  by_cases dis : Av a b o p
  · refine ⟨D X a b o p, fun _ c d cd => ?_⟩
    rintro ⟨h1, h2, h3, h4⟩ ⟨i1, i2, i3, i4⟩
    obtain ⟨j1, j2, j3, j4⟩ := dis
    exact D_m h ab cd op h1 h2 h3 h4 i1.symm i3.symm i2.symm i4.symm j1 j2 j3 j4
  have short : ∀ {a b c d : α}, ¬ Av a b c d → ∃ L : List α, L.length = 3 ∧ a ∈ L ∧ b ∈ L ∧
      c ∈ L ∧ d ∈ L := by
    intro a b c d hh
    by_cases h1 : a = c
    · exact ⟨[a, b, d], by simp [← h1]⟩
    by_cases h2 : a = d
    · exact ⟨[a, b, c], by simp [← h2]⟩
    by_cases h3 : b = c
    · exact ⟨[a, b, d], by simp [← h3]⟩
    by_cases h4 : b = d
    · exact ⟨[a, b, c], by simp [← h4]⟩
    exact absurd ⟨h1, h2, h3, h4⟩ hh
  obtain ⟨L, hL, La, Lb, Lo, Lp⟩ := short dis
  obtain ⟨c0, hc0⟩ := fresh L (by omega)
  obtain ⟨d0, hd0⟩ := fresh (c0 :: L) (by simp; omega)
  have nm : ∀ {L : List α} {x y : α}, x ∈ L → y ∉ L → x ≠ y := fun hx hy e => hy (e ▸ hx)
  have hd0' : d0 ∉ L := fun e => hd0 (List.mem_cons_of_mem _ e)
  refine ⟨D X a b c0 d0 * D X c0 d0 o p, fun _ c d cd h1 h2 => ?_⟩
  have cd0 : c0 ≠ d0 := nm List.mem_cons_self hd0
  have A0 : Av a b c0 d0 := ⟨nm La hc0, nm La hd0', nm Lb hc0, nm Lb hd0'⟩
  have O0 : Av o p c0 d0 := ⟨nm Lo hc0, nm Lo hd0', nm Lp hc0, nm Lp hd0'⟩
  by_cases dis2 : Av c d c0 d0
  · exact step _ _ _ _ cd cd0 h1 h2 A0 O0 dis2
  obtain ⟨L', hL', c1, c2, c3, c4⟩ := short dis2
  obtain ⟨e, he⟩ := fresh (L ++ L') (by simp; omega)
  obtain ⟨f, hf⟩ := fresh (e :: (L ++ L')) (by simp; omega)
  have ef : e ≠ f := nm List.mem_cons_self hf
  simp only [List.mem_cons, List.mem_append, not_or] at he hf
  obtain ⟨-, hf1, hf2⟩ := hf
  have A1 : Av a b e f := ⟨nm La he.1, nm La hf1, nm Lb he.1, nm Lb hf1⟩
  have O1 : Av o p e f := ⟨nm Lo he.1, nm Lo hf1, nm Lp he.1, nm Lp hf1⟩
  rw [step c d e f cd ef h1 h2 A1 O1 ⟨nm c1 he.2, nm c1 hf2, nm c2 he.2, nm c2 hf2⟩]
  exact (step c0 d0 e f cd0 ef A0 O0 A1 O1 ⟨nm c3 he.2, nm c3 hf2, nm c4 he.2, nm c4 hf2⟩).symm

/-- The solution group relations produce a representation of the transposition relations in the
permutations of `G × {0,1}`, compatible with left multiplication. -/
theorem ex_rel (h : Sys X) (hn : 8 ≤ Fintype.card α) :
    ∃ t : α → α → Perm (G × Bool), Rel t ∧ ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      c ≠ d → ∀ y, (t a b * t c d) (y, false) = (D X a b c d * y, false) := by
  obtain ⟨o, -⟩ := fresh ([] : List α) (by simp; omega)
  obtain ⟨p, hp⟩ := fresh [o] (by simp; omega)
  have op : o ≠ p := fun e => hp (by simp [e])
  have hg := ex_gamma h hn op
  choose g hg using hg
  -- a transposition avoiding six given points
  have fr : ∀ a b c d : α, ∃ e f, e ≠ f ∧ Av a b e f ∧ Av c d e f ∧ Av o p e f := by
    intro a b c d
    obtain ⟨e, he⟩ := fresh [a, b, c, d, o, p] (by simp; omega)
    obtain ⟨f, hf⟩ := fresh [a, b, c, d, o, p, e] (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at he hf
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := he
    obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hf
    exact ⟨e, f, Ne.symm f7, ⟨Ne.symm e1, Ne.symm f1, Ne.symm e2, Ne.symm f2⟩,
      ⟨Ne.symm e3, Ne.symm f3, Ne.symm e4, Ne.symm f4⟩,
      ⟨Ne.symm e5, Ne.symm f5, Ne.symm e6, Ne.symm f6⟩⟩
  have pr : ∀ {a b c d e f : α}, a ≠ b → c ≠ d → Av a b c d → e ≠ f → Av a b e f → Av c d e f →
      Av o p e f → g a b * (g c d)⁻¹ = D X a b c d ∧
        (g a b)⁻¹ * g c d = (D X e f o p)⁻¹ * D X a b c d * D X e f o p := by
    rintro a b c d e f ab cd ⟨h1, h2, h3, h4⟩ ef A B O
    rw [← hg a b ab e f ef A O, ← hg c d cd e f ef B O]
    obtain ⟨a1, a2, a3, a4⟩ := A
    obtain ⟨b1, b2, b3, b4⟩ := B
    have m := D_m h ab ef cd a1 a2 a3 a4 b1.symm b3.symm b2.symm b4.symm h1 h2 h3 h4
    rw [← D_s (X := X) b1 b2 b3 b4] at m
    have i1 : (D X a b e f)⁻¹ = D X a b e f :=
      inv_eq_of_mul_eq_one_left (D_sq h ab a1 a2 a3 a4 ef)
    have i2 : (D X c d e f)⁻¹ = D X c d e f :=
      inv_eq_of_mul_eq_one_left (D_sq h cd b1 b2 b3 b4 ef)
    constructor
    · rw [mul_inv_rev, i2, ← m]; group
    · rw [mul_inv_rev, i1, ← m]; group
  have pr1 : ∀ {a b c d : α}, a ≠ b → c ≠ d → Av a b c d → g a b * (g c d)⁻¹ = D X a b c d := by
    intro a b c d ab cd A
    obtain ⟨e, f, ef, h1, h2, h3⟩ := fr a b c d
    exact (pr ab cd A ef h1 h2 h3).1
  refine ⟨fun a b => flip (g a b), ⟨?_, fun a b _ => flip_sq _, ?_, ?_⟩, ?_⟩
  · intro a b
    by_cases ab : a = b
    · rw [ab]
    · obtain ⟨e, f, ef, h1, -, h3⟩ := fr a b a b
      have : g a b = g b a := by
        rw [← hg a b ab e f ef h1 h3, ← hg b a (Ne.symm ab) e f ef ⟨h1.2.2.1, h1.2.2.2, h1.1, h1.2.1⟩ h3,
          D_l a b]
      simp only [this]
  · intro a b c d ab ac ad bc bd cd
    obtain ⟨e, f, ef, h1, h2, h3⟩ := fr a b c d
    have A : Av a b c d := ⟨ac, ad, bc, bd⟩
    have B : Av c d a b := ⟨ac.symm, bc.symm, ad.symm, bd.symm⟩
    have p1 := pr ab cd A ef h1 h2 h3
    have p2 := pr cd ab B ef h2 h1 h3
    rw [← D_s (X := X) ac ad bc bd] at p2
    ext1 ⟨x, _ | _⟩
    · simp only [Perm.mul_apply, flip_false, flip_true, ← mul_assoc, p1.1, p2.1]
    · simp only [Perm.mul_apply, flip_false, flip_true, ← mul_assoc, p1.2, p2.2]
  · intro a b c d ab ac ad bc bd cd
    obtain ⟨e, f, ef, h1, h2, h3⟩ := fr a b c d
    have p1 := pr ab cd ⟨ac, ad, bc, bd⟩ ef h1 h2 h3
    have p2 := pr ac bd ⟨ab, ad, bc.symm, cd⟩ ef ⟨h1.1, h1.2.1, h2.1, h2.2.1⟩
      ⟨h1.2.2.1, h1.2.2.2, h2.2.2.1, h2.2.2.2⟩ h3
    have p3 := pr ad bc ⟨ab, ac, bd.symm, cd.symm⟩ ef ⟨h1.1, h1.2.1, h2.2.2.1, h2.2.2.2⟩
      ⟨h1.2.2.1, h1.2.2.2, h2.1, h2.2.1⟩ h3
    have v := D_v4 h ab ac ad bc bd cd
    ext1 ⟨x, _ | _⟩
    · simp only [Perm.mul_apply, flip_false, flip_true]
      rw [← mul_assoc (g a c), p2.1, ← mul_assoc (g a b), p1.1, ← mul_assoc (g a d), p3.1, ← v,
        mul_assoc]
    · simp only [Perm.mul_apply, flip_false, flip_true]
      rw [← mul_assoc (g a c)⁻¹, p2.2, ← mul_assoc (g a b)⁻¹, p1.2, ← mul_assoc (g a d)⁻¹, p3.2,
        ← v]
      congr 1
      group
  · intro a b c d ab ac ad bc bd cd y
    simp only [Perm.mul_apply, flip_false, flip_true]
    rw [← mul_assoc, pr1 ab cd ⟨ac, ad, bc, bd⟩]

/-- `(p, x)` is realised by a word in the transposition elements. -/
def Good (t : α → α → Perm (G × Bool)) (p : Perm α) (x : G) : Prop :=
  ∃ w, (p, w) ∈ grph t ((Finset.univ : Finset α) : Set α) ∧ ∀ y, w (y, false) = (x * y, false)

variable {t : α → α → Perm (G × Bool)}

theorem Good.one : Good t 1 1 := ⟨1, one_mem _, fun y => by simp⟩

theorem Good.mul {p q : Perm α} {x y : G} (h : Good t p x) (k : Good t q y) :
    Good t (p * q) (x * y) := by
  obtain ⟨w, hw, h⟩ := h
  obtain ⟨v, hv, k⟩ := k
  exact ⟨w * v, mul_mem hw hv, fun z => by rw [Perm.mul_apply, k, h, mul_assoc]⟩

theorem Good.inv {p : Perm α} {x : G} (h : Good t p x) : Good t p⁻¹ x⁻¹ := by
  obtain ⟨w, hw, h⟩ := h
  refine ⟨w⁻¹, inv_mem hw, fun z => Perm.inv_eq_iff_eq.2 ?_⟩
  rw [h, mul_inv_cancel_left]

theorem good_inv (h : Sys X)
    (ht : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
      c ≠ d → ∀ y, (t a b * t c d) (y, false) = (D X a b c d * y, false)) :
    ∀ (n : ℕ) (k : Perm α), k.support.card = n → Inv2 k → Good t k (X k) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk hk2
    obtain ⟨ks, kk, k1⟩ := hk2
    have kk' : ∀ x, k (k x) = x := fun x => congrArg (fun p : Perm α => p x) kk
    obtain ⟨a, ha⟩ : ∃ a, k a ≠ a := by
      by_contra hc
      push Not at hc
      exact k1 (Equiv.ext hc)
    have ex : ∃ c, k c ≠ c ∧ c ≠ a ∧ c ≠ k a := by
      by_contra hc
      push Not at hc
      have : k = swap a (k a) := by
        ext1 x
        by_cases h1 : x = a
        · rw [h1, swap_apply_left]
        by_cases h2 : x = k a
        · rw [h2, swap_apply_right, kk']
        rw [swap_apply_of_ne_of_ne h1 h2]
        by_contra h3
        exact h2 (hc x h3 h1)
      rw [this, Perm.sign_swap (Ne.symm ha)] at ks
      exact absurd ks (by decide)
    obtain ⟨c, hc, ca, cb⟩ := ex
    have ab : a ≠ k a := Ne.symm ha
    have cd : c ≠ k c := Ne.symm hc
    have ad : a ≠ k c := fun e => cb (by rw [e, kk'])
    have bd : k a ≠ k c := fun e => ca (k.injective e).symm
    have i2 := inv2_mk ab (Ne.symm ca) ad (Ne.symm cb) bd cd
    have g2 : Good t (swap a (k a) * swap c (k c)) (X (swap a (k a) * swap c (k c))) := by
      refine ⟨t a (k a) * t c (k c), ?_, ht _ _ _ _ ab (Ne.symm ca) ad (Ne.symm cb) bd cd⟩
      have m1 : (swap a (k a), t a (k a)) ∈ grph t ((Finset.univ : Finset α) : Set α) :=
        Subgroup.subset_closure ⟨a, by simp, k a, by simp, ab, rfl⟩
      have m2 : (swap c (k c), t c (k c)) ∈ grph t ((Finset.univ : Finset α) : Set α) :=
        Subgroup.subset_closure ⟨c, by simp, k c, by simp, cd, rfl⟩
      exact mul_mem m1 m2
    set s := swap a (k a) * swap c (k c) with hs
    have cm : ∀ x, Commute k (swap x (k x)) := by
      intro x
      have := Equiv.mul_swap_eq_swap_mul k x (k x)
      rw [kk', swap_comm (k x) x] at this
      exact this
    have cs : Commute k s := (cm a).mul_right (cm c)
    by_cases e : k = s
    · rw [e]; exact g2
    · have ss := i2.2.1
      have i3 : Inv2 (k * s) := by
        refine ⟨by rw [Perm.sign_mul, ks, i2.1, one_mul], ?_, fun h1 => e ?_⟩
        · rw [cs.symm.mul_mul_mul_comm, kk, ss, one_mul]
        · calc k = k * s * s := by rw [mul_assoc, ss, mul_one]
            _ = s := by rw [h1, one_mul]
      have e2 : k * s * s = k := by rw [mul_assoc, ss, mul_one]
      have ne : k * s ≠ s := fun h1 => k1 (mul_eq_right.1 h1)
      have cc : k * s * s = s * (k * s) := (cs.mul_left (Commute.refl s)).eq
      have lt : (k * s).support.card < n := by
        rw [← hk]
        apply Finset.card_lt_card
        have sa : s a = k a := by
          rw [hs, Perm.mul_apply, swap_apply_of_ne_of_ne (Ne.symm ca) ad, swap_apply_left]
        refine ⟨fun x hx => ?_, fun hh => ?_⟩
        · rw [Perm.mem_support] at hx ⊢
          intro hx2
          apply hx
          have n1 : x ≠ a := fun e => ha (e ▸ hx2)
          have n2 : x ≠ k a := fun e => ha (by rw [e, kk'] at hx2; exact hx2.symm)
          have n3 : x ≠ c := fun e => hc (e ▸ hx2)
          have n4 : x ≠ k c := fun e => hc (by rw [e, kk'] at hx2; exact hx2.symm)
          rw [Perm.mul_apply, hs, Perm.mul_apply, swap_apply_of_ne_of_ne n3 n4,
            swap_apply_of_ne_of_ne n1 n2, hx2]
        · have := hh (Perm.mem_support.2 ha)
          rw [Perm.mem_support, Perm.mul_apply, sa, kk'] at this
          exact this rfl
      have g3 := (ih _ lt _ rfl i3).mul g2
      rwa [h.mul _ _ i3 i2 ne cc, e2] at g3

end Glue

theorem solution : Statement := by
  intro n hn
  classical
  let I := {h : alternatingGroup (Fin n) // orderOf h = 2}
  let G := SolutionGroup (alternatingGroup (Fin n))
  have sq1 : ∀ h : I, (h : alternatingGroup (Fin n)) * h = 1 := fun h => by
    have := pow_orderOf_eq_one (h : alternatingGroup (Fin n))
    rwa [h.2, pow_two] at this
  have rel : ∀ r ∈ solutionRels (alternatingGroup (Fin n)),
      FreeGroup.lift (fun h : I => (h : alternatingGroup (Fin n))) r = 1 := by
    rintro r (⟨h, rfl⟩ | ⟨h, k, hk, rfl⟩ | ⟨h, k, l, -, -, -, e, rfl⟩)
    · rw [map_pow, FreeGroup.lift_apply_of, pow_two]; exact sq1 h
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [hk.eq, mul_inv_cancel_right, mul_inv_cancel]
    · simpa only [map_mul, FreeGroup.lift_apply_of] using e
  let φ : G →* alternatingGroup (Fin n) := PresentedGroup.toGroup rel
  have φof : ∀ h : I, φ (PresentedGroup.of h) = h := fun h => PresentedGroup.toGroup.of rel
  let X : Perm (Fin n) → G := fun p =>
    if h : ∃ q : I, ((q : alternatingGroup (Fin n)) : Perm (Fin n)) = p
      then PresentedGroup.of h.choose else 1
  have Xof : ∀ q : I, X ((q : alternatingGroup (Fin n)) : Perm (Fin n)) = PresentedGroup.of q := by
    intro q
    have h : ∃ q' : I, ((q' : alternatingGroup (Fin n)) : Perm (Fin n))
      = ((q : alternatingGroup (Fin n)) : Perm (Fin n)) := ⟨q, rfl⟩
    have e : h.choose = q := Subtype.ext (Subtype.ext h.choose_spec)
    simp only [X]
    rw [dite_eq_left h, e]
  have lft : ∀ p : Perm (Fin n), Inv2 p →
      ∃ q : I, ((q : alternatingGroup (Fin n)) : Perm (Fin n)) = p := by
    rintro p ⟨h1, h2, h3⟩
    refine ⟨⟨⟨p, Perm.mem_alternatingGroup.2 h1⟩, ?_⟩, rfl⟩
    refine orderOf_eq_prime (Subtype.ext ?_) (fun e => h3 (congrArg Subtype.val e))
    simpa [pow_two] using h2
  have inv2 : ∀ q : I, Inv2 ((q : alternatingGroup (Fin n)) : Perm (Fin n)) := by
    intro q
    refine ⟨Perm.mem_alternatingGroup.1 q.1.2, congrArg Subtype.val (sq1 q), fun e => ?_⟩
    have h1 : (q : alternatingGroup (Fin n)) = 1 := Subtype.ext e
    have h2 := q.2
    rw [h1, orderOf_one] at h2
    exact absurd h2 (by decide)
  have osq : ∀ h : I, (PresentedGroup.of h : G) * PresentedGroup.of h = 1 := by
    intro h
    have := PresentedGroup.one_of_mem (rels := solutionRels (alternatingGroup (Fin n)))
      (Or.inl ⟨h, rfl⟩)
    rwa [map_pow, pow_two] at this
  have sys : Sys X := by
    constructor
    · intro p hp
      obtain ⟨q, rfl⟩ := lft p hp
      rw [Xof]; exact osq q
    · intro p q hp hq hne hc
      have hpq : Inv2 (p * q) := by
        refine ⟨by rw [Perm.sign_mul, hp.1, hq.1, one_mul], ?_, fun e => hne ?_⟩
        · rw [(show Commute q p from hc.symm).mul_mul_mul_comm, hp.2.1, hq.2.1, one_mul]
        · calc p = p * q * q := by rw [mul_assoc, hq.2.1, mul_one]
            _ = q := by rw [e, one_mul]
      obtain ⟨a, ha⟩ := lft p hp
      obtain ⟨b, hb⟩ := lft q hq
      obtain ⟨c, hc'⟩ := lft _ hpq
      rw [← hc', ← ha, ← hb, Xof, Xof, Xof]
      have cab : Commute (a : alternatingGroup (Fin n)) (b : alternatingGroup (Fin n)) :=
        Subtype.ext (by simpa [ha, hb] using hc)
      have ec : (c : alternatingGroup (Fin n)) = a * b := Subtype.ext (by simp [ha, hb, hc'])
      have := PresentedGroup.one_of_mem (rels := solutionRels (alternatingGroup (Fin n)))
        (Or.inr (Or.inr ⟨a, b, c, cab, by rw [ec]; exact (Commute.refl _).mul_right cab,
          by rw [ec]; exact cab.symm.mul_right (Commute.refl _),
          by rw [ec, ← ec]; exact sq1 c, rfl⟩))
      rw [map_mul, map_mul] at this
      exact (eq_inv_of_mul_eq_one_left this).trans (inv_eq_of_mul_eq_one_left (osq c))
  have card : 8 ≤ Fintype.card (Fin n) := by simpa using hn
  obtain ⟨t, ht, hD⟩ := ex_rel sys card
  have good : ∀ x : G, Good t ((φ x : alternatingGroup (Fin n)) : Perm (Fin n)) x := by
    intro x
    have hx : x ∈ Subgroup.closure (Set.range (PresentedGroup.of :
        I → SolutionGroup (alternatingGroup (Fin n)))) := by
      rw [PresentedGroup.closure_range_of]; trivial
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨q, rfl⟩ := hx
      have := good_inv sys hD _ _ rfl (inv2 q)
      rw [Xof] at this
      rw [φof]; exact this
    | one => rw [map_one]; exact Good.one
    | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy
    | inv x _ hx => rw [map_inv]; exact hx.inv
  have inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨w, hw, e⟩ := good x
    rw [hx] at hw
    have w1 := grph_inj ht (by omega) Finset.univ w hw
    have := e 1
    rw [w1] at this
    simpa using (congrArg Prod.fst this).symm
  have surj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff,
      ← alternatingGroup.closure_cycleType_eq_two_two_eq_top (α := Fin n) (by simp; omega),
      Subgroup.closure_le]
    intro g hg
    have hg' : Perm.cycleType (g : Perm (Fin n)) = {2, 2} := hg
    have ho : orderOf g = 2 := by
      rw [← Subgroup.orderOf_coe, ← Perm.lcm_cycleType, hg']
      decide
    exact ⟨PresentedGroup.of ⟨g, ho⟩, φof ⟨g, ho⟩⟩
  exact ⟨MulEquiv.ofBijective φ ⟨inj, surj⟩, φof⟩

end Swarm
