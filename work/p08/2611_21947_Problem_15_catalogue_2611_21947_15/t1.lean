import Mathlib
namespace Swarm

/-! ### A finite combinatorial lemma on sign patterns -/

/-- Signs of four vertices of the cube forming a regular tetrahedron. -/
def sg : Fin 4 → Fin 3 → ℤ := ![![1,1,1], ![1,-1,-1], ![-1,1,-1], ![-1,-1,1]]

/-- The 14 sign patterns of a vector of `ℝ³`, up to a global sign. -/
def T : Fin 14 → Fin 3 → ℤ := ![![0,0,0], ![1,0,0], ![0,1,0], ![0,0,1], ![0,1,1], ![0,1,-1],
  ![1,0,1], ![1,0,-1], ![1,1,0], ![1,-1,0], ![1,1,1], ![1,-1,-1], ![-1,1,-1], ![-1,-1,1]]

/-- Bit `n` of `m`, in a form that the kernel evaluates fast. -/
def bit (m n : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m n) 1) 1

/-- Pattern `r` is nonzero and compatible with the sign vector `sg j` (bit table). -/
def act (r : Fin 14) (j : Fin 4) : Bool := bit 37191434562174960 (4 * r.val + j.val)
/-- Pattern `r` is active at `j` and has nonzero coordinate `k` (bit table). -/
def cv (r : Fin 14) (j : Fin 4) (k : Fin 3) : Bool := bit 327386357800873570971914193387002906082030116966400 (12 * r.val + 3 * j.val + k.val)
/-- Pattern `r` is nonzero and its coordinate `k` is zero (bit table). -/
def tz (r : Fin 14) (k : Fin 3) : Bool := bit 608737136 (3 * r.val + k.val)
/-- `T r l * T r m = 1` (bit table). -/
def ps (r : Fin 14) (l m : Fin 3) : Bool := bit 47132376256672465362332803200135987712 (9 * r.val + 3 * l.val + m.val)
/-- `T r l * T r m = -1` (bit table). -/
def ng (r : Fin 14) (l m : Fin 3) : Bool := bit 37938215472389622965845516702065885184 (9 * r.val + 3 * l.val + m.val)

lemma act_spec : ∀ r j, act r j = (decide (r ≠ 0) &&
    (decide (∀ k, 0 ≤ sg j k * T r k) || decide (∀ k, sg j k * T r k ≤ 0))) := by decide +kernel
lemma cv_spec : ∀ r j k, cv r j k = (act r j && decide (T r k ≠ 0)) := by decide +kernel
lemma tz_spec : ∀ r k, tz r k = true → r ≠ 0 ∧ T r k = 0 := by decide +kernel
lemma ps_spec : ∀ r l m, ps r l m = true → T r l * T r m = 1 := by decide +kernel
lemma ng_spec : ∀ r l m, ng r l m = true → T r l * T r m = -1 := by decide +kernel

def e4 (f : Fin 4 → Bool) : Bool := f ⟨0, by decide⟩ || f ⟨1, by decide⟩ || f ⟨2, by decide⟩ || f ⟨3, by decide⟩
def a4 (f : Fin 4 → Bool) : Bool := f ⟨0, by decide⟩ && f ⟨1, by decide⟩ && f ⟨2, by decide⟩ && f ⟨3, by decide⟩
def e3 (f : Fin 3 → Bool) : Bool := f ⟨0, by decide⟩ || f ⟨1, by decide⟩ || f ⟨2, by decide⟩
def a14 (f : Fin 14 → Bool) : Bool :=
  f ⟨0, by decide⟩ && f ⟨1, by decide⟩ && f ⟨2, by decide⟩ && f ⟨3, by decide⟩ &&
  f ⟨4, by decide⟩ && f ⟨5, by decide⟩ && f ⟨6, by decide⟩ && f ⟨7, by decide⟩ &&
  f ⟨8, by decide⟩ && f ⟨9, by decide⟩ && f ⟨10, by decide⟩ && f ⟨11, by decide⟩ &&
  f ⟨12, by decide⟩ && f ⟨13, by decide⟩

lemma e4_iff (f : Fin 4 → Bool) : e4 f = true ↔ ∃ i, f i = true := by
  constructor
  · intro h
    simp only [e4, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h <;> exact ⟨_, h⟩
  · rintro ⟨i, h⟩
    simp only [e4, Bool.or_eq_true]
    fin_cases i <;> simp_all
lemma a4_iff (f : Fin 4 → Bool) : a4 f = true ↔ ∀ i, f i = true := by
  constructor
  · intro h i
    simp only [a4, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
    fin_cases i <;> assumption
  · intro h
    simp only [a4, h, Bool.and_self]
lemma e3_iff (f : Fin 3 → Bool) : e3 f = true ↔ ∃ i, f i = true := by
  constructor
  · intro h
    simp only [e3, Bool.or_eq_true] at h
    rcases h with (h | h) | h <;> exact ⟨_, h⟩
  · rintro ⟨i, h⟩
    simp only [e3, Bool.or_eq_true]
    fin_cases i <;> simp_all
lemma a14_iff (f : Fin 14 → Bool) (h : a14 f = true) : ∀ i, f i = true := by
  intro i
  simp only [a14, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
  fin_cases i <;> assumption

/-- boolean disequality -/
def nq {n : ℕ} (i j : Fin n) : Bool := !(Nat.beq i.val j.val)
lemma nq_iff {n : ℕ} (i j : Fin n) : nq i j = true ↔ i ≠ j := by
  unfold nq
  rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq, Fin.ext_iff.not.symm]
  simp [Fin.ext_iff]
/-- boolean strict order -/
def ltb (l m : Fin 3) : Bool := Nat.ble (l.val + 1) m.val

section
variable (r : Fin 4 → Fin 14)

/-- Coordinate `k` is served at `j` by nobody but possibly `i`. -/
def only (j : Fin 4) (k : Fin 3) (i : Fin 4) : Bool := a4 fun i' => !(nq i' i) || !(cv (r i') j k)
def single (i : Fin 4) (l m : Fin 3) : Bool := e4 fun j => only r j l i && only r j m i
def dbl (i : Fin 4) (l : Fin 3) (q : Fin 4) (k : Fin 3) : Bool :=
  e4 fun j => only r j l i && only r j k q && a4 fun i' => !(nq i' i) || !(nq i' q) || !(act (r i') j)
def vert (i : Fin 4) (k : Fin 3) : Bool := a4 fun q' => Nat.ble 3 q'.val || Nat.beq q'.val k.val ||
  tz (r i) ⟨q'.val % 3, Nat.mod_lt _ (by decide)⟩
def cDep : Bool := e4 fun i4 => e3 fun k => a4 fun i => !(nq i i4) || tz (r i) k
def cA : Bool := e4 fun i0 => vert r i0 ⟨0, by decide⟩ && e4 fun i1 => nq i1 i0 && vert r i1 ⟨1, by decide⟩ &&
  e4 fun i2 => nq i2 i0 && nq i2 i1 && vert r i2 ⟨2, by decide⟩
def cE : Bool := a4 fun i => single r i ⟨0, by decide⟩ ⟨1, by decide⟩ && single r i ⟨1, by decide⟩ ⟨2, by decide⟩
def opp (r r' : Fin 14) (l m : Fin 3) : Bool := (ps r l m && ng r' l m) || (ng r l m && ps r' l m)
def cB : Bool := e3 fun l => e3 fun m => ltb l m && e4 fun i1 => single r i1 l m && a4 fun i =>
  !(nq i i1) || (tz (r i) l && tz (r i) m) || (opp (r i) (r i1) l m && single r i l m)
def cC : Bool := e3 fun k => e3 fun l => nq k l && e3 fun m => ltb l m && nq k m &&
  e4 fun i0 => vert r i0 k && e4 fun i1 => nq i1 i0 && tz (r i1) k && single r i1 l m &&
  e4 fun i2 => nq i2 i0 && nq i2 i1 && tz (r i2) k && opp (r i1) (r i2) l m && single r i2 l m
def cG : Bool := e3 fun k => e3 fun l => nq k l && e4 fun i1 => tz (r i1) k && e4 fun i2 =>
  nq i2 i1 && tz (r i2) k && e4 fun i3 => nq i3 i1 && nq i3 i2 && tz (r i3) l && e4 fun i4 =>
  nq i4 i1 && nq i4 i2 && nq i4 i3 && tz (r i4) l && dbl r i1 l i3 k && dbl r i2 l i3 k && dbl r i1 l i4 k
def cF : Bool := e4 fun i1 => tz (r i1) ⟨0, by decide⟩ && e4 fun i2 => nq i2 i1 && tz (r i2) ⟨1, by decide⟩ &&
  e4 fun i3 => nq i3 i1 && nq i3 i2 && tz (r i3) ⟨2, by decide⟩ &&
  dbl r i1 ⟨1, by decide⟩ i2 ⟨0, by decide⟩ && dbl r i1 ⟨2, by decide⟩ i3 ⟨0, by decide⟩ &&
  dbl r i2 ⟨2, by decide⟩ i3 ⟨1, by decide⟩
def cls : Bool := cDep r || (cA r || (cC r || (cB r || (cG r || (cF r || cE r)))))

def Cover : Prop := ∀ j k, ∃ i, cv (r i) j k = true
def Only (j : Fin 4) (k : Fin 3) (i : Fin 4) : Prop := ∀ i', i' ≠ i → cv (r i') j k = false
def Single (i : Fin 4) (l m : Fin 3) : Prop := ∃ j, Only r j l i ∧ Only r j m i
def Dbl (i : Fin 4) (l : Fin 3) (q : Fin 4) (k : Fin 3) : Prop :=
  ∃ j, Only r j l i ∧ Only r j k q ∧ ∀ i', i' ≠ i → i' ≠ q → act (r i') j = false
def Vert (i : Fin 4) (k : Fin 3) : Prop := r i ≠ 0 ∧ ∀ q, q ≠ k → T (r i) q = 0
def Zer (i : Fin 4) (k : Fin 3) : Prop := r i ≠ 0 ∧ T (r i) k = 0

lemma only_iff (j k i) : only r j k i = true ↔ Only r j k i := by
  unfold only Only; rw [a4_iff]
  refine forall_congr' fun i' => ?_
  rw [← nq_iff]
  cases nq i' i <;> cases cv (r i') j k <;> simp
lemma single_iff (i l m) : single r i l m = true ↔ Single r i l m := by
  unfold single Single; rw [e4_iff]
  simp only [Bool.and_eq_true, only_iff]
lemma dbl_iff (i l q k) : dbl r i l q k = true ↔ Dbl r i l q k := by
  unfold dbl Dbl; rw [e4_iff]
  simp only [Bool.and_eq_true, only_iff, a4_iff, and_assoc]
  refine exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun i' => ?_))
  rw [← nq_iff, ← nq_iff]
  cases nq i' i <;> cases nq i' q <;> cases act (r i') j <;> simp
lemma tz_imp {i k} (h : tz (r i) k = true) : Zer r i k := tz_spec _ _ h
lemma vert_imp {i k} (h : vert r i k = true) : Vert r i k := by
  unfold vert at h; rw [a4_iff] at h
  have h' : ∀ q, q ≠ k → tz (r i) q = true := by
    intro q hq
    have := h ⟨q.val, by omega⟩
    simp only [Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at this
    rcases this with (h | h) | h
    · omega
    · exact absurd (Fin.ext h) hq
    · have e : (⟨q.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = q := Fin.ext (Nat.mod_eq_of_lt q.isLt)
      rwa [e] at h
  have hk : ∀ k : Fin 3, ∃ q, q ≠ k := by decide
  obtain ⟨q, hq⟩ := hk k
  exact ⟨(tz_spec _ _ (h' q hq)).1, fun q hq => (tz_spec _ _ (h' q hq)).2⟩
lemma ltb_imp {l m : Fin 3} (h : ltb l m = true) : l < m := by
  unfold ltb at h; rw [Nat.ble_eq] at h; exact h
end

lemma opp_imp {r r' : Fin 14} {l m : Fin 3} (h : opp r r' l m = true) :
    T r l * T r m = - (T r' l * T r' m) := by
  unfold opp at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ps_spec _ _ _ h1, ng_spec _ _ _ h2]; norm_num
  · rw [ng_spec _ _ _ h1, ps_spec _ _ _ h2]

section
variable (r : Fin 4 → Fin 14)
def CDep : Prop := ∃ i4 k, ∀ i, i ≠ i4 → Zer r i k
def CA : Prop :=
  ∃ i0 i1, i1 ≠ i0 ∧ ∃ i2, i2 ≠ i0 ∧ i2 ≠ i1 ∧ Vert r i0 0 ∧ Vert r i1 1 ∧ Vert r i2 2
def CE : Prop := ∀ i, Single r i 0 1 ∧ Single r i 1 2
def CB : Prop :=
  ∃ l m, l < m ∧ ∃ i1, Single r i1 l m ∧ ∀ i, i ≠ i1 →
    (Zer r i l ∧ Zer r i m) ∨ (Single r i l m ∧
      T (r i) l * T (r i) m = - (T (r i1) l * T (r i1) m))
def CC : Prop :=
  ∃ k l m, l < m ∧ k ≠ l ∧ k ≠ m ∧ ∃ i0, Vert r i0 k ∧ ∃ i1, i1 ≠ i0 ∧ Zer r i1 k ∧ Single r i1 l m ∧
    ∃ i2, i2 ≠ i0 ∧ i2 ≠ i1 ∧ Zer r i2 k ∧ Single r i2 l m ∧
      T (r i1) l * T (r i1) m = - (T (r i2) l * T (r i2) m)
def CG : Prop :=
  ∃ k l, k ≠ l ∧ ∃ i1, Zer r i1 k ∧ ∃ i2, i2 ≠ i1 ∧ Zer r i2 k ∧ ∃ i3, i3 ≠ i1 ∧ i3 ≠ i2 ∧
    Zer r i3 l ∧ ∃ i4, i4 ≠ i1 ∧ i4 ≠ i2 ∧ i4 ≠ i3 ∧ Zer r i4 l ∧
      Dbl r i1 l i3 k ∧ Dbl r i2 l i3 k ∧ Dbl r i1 l i4 k
def CF : Prop :=
  ∃ i1, Zer r i1 0 ∧ ∃ i2, i2 ≠ i1 ∧ Zer r i2 1 ∧ ∃ i3, i3 ≠ i1 ∧ i3 ≠ i2 ∧ Zer r i3 2 ∧
    Dbl r i1 1 i2 0 ∧ Dbl r i1 2 i3 0 ∧ Dbl r i2 2 i3 1

lemma cls_imp (h : cls r = true) :
    CDep r ∨ CA r ∨ CE r ∨ CB r ∨ CC r ∨ CG r ∨ CF r := by
  unfold cls at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h | h | h | h | h | h
  · left
    simp only [cDep, e4_iff, e3_iff, a4_iff] at h
    obtain ⟨i4, k, h⟩ := h
    refine ⟨i4, k, fun i hi => ?_⟩
    have := h i
    rw [(nq_iff _ _).2 hi] at this
    exact tz_imp r (by simpa using this)
  · right; left
    simp only [cA, e4_iff, Bool.and_eq_true, nq_iff] at h
    obtain ⟨i0, v0, i1, ⟨n1, v1⟩, i2, ⟨n2, n3⟩, v2⟩ := h
    exact ⟨i0, i1, n1, i2, n2, n3, vert_imp r v0, vert_imp r v1, vert_imp r v2⟩
  · right; right; right; right; left
    simp only [cC, e4_iff, e3_iff, Bool.and_eq_true, nq_iff, single_iff] at h
    obtain ⟨k, l, n1, m, ⟨hlm, n2⟩, i0, v0, i1, ⟨⟨m1, z1⟩, s1⟩, i2, ⟨⟨⟨m2, m3⟩, z2⟩, o⟩, s2⟩ := h
    exact ⟨k, l, m, ltb_imp hlm, n1, n2, i0, vert_imp r v0, i1, m1, tz_imp r z1, s1, i2, m2, m3,
      tz_imp r z2, s2, opp_imp o⟩
  · right; right; right; left
    simp only [cB, e4_iff, e3_iff, a4_iff, Bool.and_eq_true, single_iff] at h
    obtain ⟨l, m, hlm, i1, s1, h⟩ := h
    refine ⟨l, m, ltb_imp hlm, i1, s1, fun i hi => ?_⟩
    have := h i
    rw [(nq_iff _ _).2 hi] at this
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, single_iff] at this
    rcases this with h | h
    · exact Or.inl ⟨tz_imp r h.1, tz_imp r h.2⟩
    · exact Or.inr ⟨h.2, opp_imp h.1⟩
  · right; right; right; right; right; left
    simp only [cG, e4_iff, e3_iff, Bool.and_eq_true, nq_iff, dbl_iff] at h
    obtain ⟨k, l, n, i1, z1, i2, ⟨n2, z2⟩, i3, ⟨⟨n3, n4⟩, z3⟩, i4,
      ⟨⟨⟨⟨⟨⟨n5, n6⟩, n7⟩, z4⟩, d1⟩, d2⟩, d3⟩⟩ := h
    exact ⟨k, l, n, i1, tz_imp r z1, i2, n2, tz_imp r z2, i3, n3, n4, tz_imp r z3, i4, n5, n6, n7,
      tz_imp r z4, d1, d2, d3⟩
  · right; right; right; right; right; right
    simp only [cF, e4_iff, Bool.and_eq_true, nq_iff, dbl_iff] at h
    obtain ⟨i1, z1, i2, ⟨n2, z2⟩, i3, ⟨⟨⟨⟨⟨n3, n4⟩, z3⟩, d1⟩, d2⟩, d3⟩⟩ := h
    exact ⟨i1, tz_imp r z1, i2, n2, tz_imp r z2, i3, n3, n4, tz_imp r z3, d1, d2, d3⟩
  · right; right; left
    simp only [cE, a4_iff, Bool.and_eq_true, single_iff] at h
    exact h
end

/-- `mask r` has bit `3 * j + k` set iff `cv r j k`. -/
def mask : Fin 14 → ℕ := ![0, 585, 1170, 2340, 54, 3456, 325, 2600, 1539, 216, 7, 56, 448, 3584]

lemma mask_spec : ∀ (r : Fin 14) (j : Fin 4) (k : Fin 3),
    (mask r).testBit (3 * j.val + k.val) = cv r j k := by decide +kernel

lemma cover_mask (r : Fin 4 → Fin 14) (h : Cover r) :
    mask (r 0) ||| mask (r 1) ||| mask (r 2) ||| mask (r 3) = 4095 := by
  have hb : ∀ r, mask r < 2 ^ 12 := by decide +kernel
  apply Nat.eq_of_testBit_eq
  intro n
  by_cases hn : n < 12
  · have h1 : (4095 : ℕ).testBit n = true := by interval_cases n <;> decide
    rw [h1]
    obtain ⟨i, hi⟩ := h ⟨n / 3, by omega⟩ ⟨n % 3, by omega⟩
    have h2 := mask_spec (r i) ⟨n / 3, by omega⟩ ⟨n % 3, by omega⟩
    rw [hi] at h2
    have h3 : 3 * (n / 3) + n % 3 = n := by omega
    simp only [h3] at h2
    simp only [Nat.testBit_or, Bool.or_eq_true]
    fin_cases i <;> simp_all
  · have h0 : ∀ m, m < 2 ^ 12 → m.testBit n = false := fun m hm =>
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp only [Nat.testBit_or, h0 _ (hb _), h0 4095 (by norm_num), Bool.or_false]

/-- Four patterns as a function. -/
def quad (r0 r1 r2 r3 : Fin 14) (i : Fin 4) : Fin 14 :=
  match i with
  | ⟨0, _⟩ => r0
  | ⟨1, _⟩ => r1
  | ⟨2, _⟩ => r2
  | ⟨3, _⟩ => r3

/-- All quadruples with first pattern `r0` (whose mask is `m0`) are covered by the seven cases. -/
def slice (m0 : ℕ) (r0 : Fin 14) : Bool :=
  a14 fun r1 => a14 fun r2 => a14 fun r3 =>
    !(Nat.beq (Nat.lor (Nat.lor (Nat.lor m0 (mask r1)) (mask r2)) (mask r3)) 4095) ||
      cls (quad r0 r1 r2 r3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma slice1 : slice 585 1 = true := by decide +kernel
end Swarm
