import Mathlib

namespace Swarm

open Finset Pointwise

/-- `B` is a subfactor of `Z_n` relative to `A` (condition (1) of the paper):
`(A - A) ∩ (B - B) = {0}` and `(A - A) + B = Z_n`. Equivalently, `B` is inclusion-maximal among the
sets for which the sum `A + B` is direct. -/
def IsSubfactor {n : ℕ} [NeZero n] (A B : Finset (ZMod n)) : Prop :=
  (A - A) ∩ (B - B) = {0} ∧ (A - A) + B = Finset.univ

/-- The lower subindex `|Z_n : A|⁻`: the minimum of `|B|` over the subfactors `B` relative to `A`. -/
noncomputable def lowerIndex {n : ℕ} [NeZero n] (A : Finset (ZMod n)) : ℕ :=
  sInf {k | ∃ B : Finset (ZMod n), IsSubfactor A B ∧ B.card = k}

/-- The upper subindex `|Z_n : A|⁺`: the maximum of `|B|` over the subfactors `B` relative to `A`. -/
noncomputable def upperIndex {n : ℕ} [NeZero n] (A : Finset (ZMod n)) : ℕ :=
  sSup {k | ∃ B : Finset (ZMod n), IsSubfactor A B ∧ B.card = k}

/-- `A` is index stable in `Z_n` if its lower and upper subindices agree; otherwise it is index
unstable. -/
def IndexStable {n : ℕ} [NeZero n] (A : Finset (ZMod n)) : Prop :=
  lowerIndex A = upperIndex A

/-- M.H. Hooshmand, "Subindices and subfactors of Z_n and k-index stability of finite groups",
arXiv:2607.08805, Question 1 (answered affirmatively): for every composite `n > 11`, the number of
index unstable 3-subsets of `Z_n` is at least `n φ(n) (n - 2) / 6`. -/
def Statement : Prop :=
  ∀ (n : ℕ) [NeZero n], 11 < n → ¬ n.Prime →
    ((n : ℚ) * (Nat.totient n : ℚ) * ((n : ℚ) - 2)) / 6 ≤
      (({A : Finset (ZMod n) | A.card = 3 ∧ ¬ IndexStable A}.ncard : ℕ) : ℚ)

/-! ### Independent sets and the exchange lemma -/

/-- Differences of distinct elements of `B` avoid `D`. -/
def Ind {n : ℕ} (D B : Finset (ZMod n)) : Prop := ∀ x ∈ B, ∀ y ∈ B, x - y ∈ D → x = y

lemma neg_mem_diff {n : ℕ} {A : Finset (ZMod n)} {d : ZMod n} (h : d ∈ A - A) : -d ∈ A - A := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.1 h
  exact Finset.mem_sub.2 ⟨b, hb, a, ha, by ring⟩

lemma exists_subfactor {n : ℕ} [NeZero n] {A B₀ : Finset (ZMod n)} (hA : A.Nonempty)
    (h : Ind (A - A) B₀) : ∃ B, B₀ ⊆ B ∧ Ind (A - A) B ∧ IsSubfactor A B := by
  classical
  have h0 : (0 : ZMod n) ∈ A - A := by
    obtain ⟨a, ha⟩ := hA
    exact Finset.mem_sub.2 ⟨a, ha, a, ha, by ring⟩
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset (ZMod n))).filter fun B => B₀ ⊆ B ∧ Ind (A - A) B) Finset.card
    ⟨B₀, by simp [h]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB hmax
  have dom : ∀ z, ∃ b ∈ B, z - b ∈ A - A := by
    intro z
    by_contra hz
    push Not at hz
    have hzB : z ∉ B := fun hh => hz z hh (by simpa using h0)
    have := hmax (insert z B) ⟨hB.1.trans (Finset.subset_insert _ _), by
      intro x hx y hy hxy
      rcases Finset.mem_insert.1 hx with h1 | h1 <;> rcases Finset.mem_insert.1 hy with h2 | h2
      · rw [h1, h2]
      · rw [h1] at hxy; exact absurd hxy (hz y h2)
      · rw [h2] at hxy; exact absurd (by simpa using neg_mem_diff hxy) (hz x h1)
      · exact hB.2 x h1 y h2 hxy⟩
    rw [Finset.card_insert_of_notMem hzB] at this
    omega
  refine ⟨B, hB.1, hB.2, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.1 h2
      rw [hB.2 a ha b hb h1, sub_self]
    · rintro rfl
      obtain ⟨b, hb, -⟩ := dom 0
      exact ⟨h0, Finset.mem_sub.2 ⟨b, hb, b, hb, by ring⟩⟩
  · ext z
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨b, hb, hd⟩ := dom z
    exact Finset.mem_add.2 ⟨_, hd, b, hb, by ring⟩

lemma unstable_of_card_lt {n : ℕ} [NeZero n] {A B C : Finset (ZMod n)} (hB : IsSubfactor A B)
    (hC : IsSubfactor A C) (h : B.card < C.card) : ¬ IndexStable A := by
  intro hs
  have h1 : lowerIndex A ≤ B.card := Nat.sInf_le ⟨B, hB, rfl⟩
  have h2 : C.card ≤ upperIndex A := by
    refine le_csSup ⟨Fintype.card (ZMod n), ?_⟩ ⟨C, hC, rfl⟩
    rintro k ⟨B, -, rfl⟩
    exact Finset.card_le_univ B
  unfold IndexStable at hs
  omega

/-- The exchange lemma. -/
lemma exchange {n : ℕ} [NeZero n] {A S R T : Finset (ZMod n)} (hA : A.Nonempty)
    (hX : Ind (A - A) (S ∪ R)) (hY : Ind (A - A) (S ∪ T)) (hST : Disjoint S T)
    (hc : ∀ q ∈ T, ∀ d ∈ A - A, ∃ x ∈ S ∪ R, q + d - x ∈ A - A)
    (hcard : R.card < T.card) : ¬ IndexStable A := by
  classical
  have h0 : (0 : ZMod n) ∈ A - A := by
    obtain ⟨a, ha⟩ := hA
    exact Finset.mem_sub.2 ⟨a, ha, a, ha, by ring⟩
  obtain ⟨M, hXM, hM, hMs⟩ := exists_subfactor hA hX
  have key : ∀ m ∈ M \ R, ∀ q ∈ T, m - q ∈ A - A → m = q := by
    intro m hm q hq hd
    obtain ⟨hm1, hm2⟩ := Finset.mem_sdiff.1 hm
    obtain ⟨x, hx, hxd⟩ := hc q hq _ hd
    have hmx : m = x := hM m hm1 x (hXM hx) (by simpa using hxd)
    subst hmx
    have hmS : m ∈ S := (Finset.mem_union.1 hx).resolve_right hm2
    exact hY m (Finset.mem_union_left _ hmS) q (Finset.mem_union_right _ hq) hd
  have hdisj : Disjoint (M \ R) T := by
    rw [Finset.disjoint_left]
    intro m hm hq
    obtain ⟨hm1, hm2⟩ := Finset.mem_sdiff.1 hm
    obtain ⟨x, hx, hxd⟩ := hc m hq 0 h0
    have hmx : m = x := hM m hm1 x (hXM hx) (by simpa using hxd)
    subst hmx
    exact Finset.disjoint_left.1 hST ((Finset.mem_union.1 hx).resolve_right hm2) hq
  have hI : Ind (A - A) ((M \ R) ∪ T) := by
    intro x hx y hy hxy
    rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
    · exact hM x (Finset.mem_sdiff.1 hx).1 y (Finset.mem_sdiff.1 hy).1 hxy
    · exact key x hx y hy hxy
    · exact (key y hy x hx (by simpa using neg_mem_diff hxy)).symm
    · exact hY x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy) hxy
  obtain ⟨M', hM', -, hMs'⟩ := exists_subfactor hA hI
  refine unstable_of_card_lt hMs hMs' ?_
  have h1 := Finset.card_le_card hM'
  rw [Finset.card_union_of_disjoint hdisj] at h1
  have h2 := Finset.le_card_sdiff R M
  omega

/-! ### Lattice points and the checker -/

/-- A point `(x, y)` stands for the element `x g + y h` of `ZMod n`. -/
abbrev Pt := ℤ × ℤ

def sb (a b : Pt) : Pt := (a.1 - b.1, a.2 - b.2)
def ad (a b : Pt) : Pt := (a.1 + b.1, a.2 + b.2)

def val {n : ℕ} (g h : ZMod n) (w : Pt) : ZMod n := (w.1 : ZMod n) * g + (w.2 : ZMod n) * h

lemma val_sb {n : ℕ} (g h : ZMod n) (a b : Pt) : val g h (sb a b) = val g h a - val g h b := by
  simp only [val, sb]; push_cast; ring
lemma val_ad {n : ℕ} (g h : ZMod n) (a b : Pt) : val g h (ad a b) = val g h a + val g h b := by
  simp only [val, ad]; push_cast; ring
lemma val_zero {n : ℕ} (g h : ZMod n) : val g h (0, 0) = 0 := by simp [val]

/-- The differences of `{0, p, q}`. -/
def dif (p q : Pt) : List Pt := [(0, 0), p, sb (0, 0) p, q, sb (0, 0) q, sb p q, sb q p]

lemma mem_dif {n : ℕ} (g h a : ZMod n) (p q : Pt) (d : ZMod n) :
    d ∈ (({a, a + val g h p, a + val g h q} : Finset (ZMod n)) -
      ({a, a + val g h p, a + val g h q} : Finset (ZMod n))) ↔ ∃ e ∈ dif p q, d = val g h e := by
  simp only [Finset.mem_sub, Finset.mem_insert, Finset.mem_singleton, dif, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact ⟨_, Or.inl rfl, by rw [val_zero]; ring⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by rw [val_sb, val_zero]; ring⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by rw [val_sb, val_zero]; ring⟩
    · exact ⟨_, Or.inr (Or.inl rfl), by ring⟩
    · exact ⟨_, Or.inl rfl, by rw [val_zero]; ring⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), by rw [val_sb]; ring⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by ring⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), by rw [val_sb]; ring⟩
    · exact ⟨_, Or.inl rfl, by rw [val_zero]; ring⟩
  · rintro ⟨e, he, rfl⟩
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨a, Or.inl rfl, a, Or.inl rfl, by rw [val_zero]; ring⟩
    · exact ⟨_, Or.inr (Or.inl rfl), a, Or.inl rfl, by ring⟩
    · exact ⟨a, Or.inl rfl, _, Or.inr (Or.inl rfl), by rw [val_sb, val_zero]; ring⟩
    · exact ⟨_, Or.inr (Or.inr rfl), a, Or.inl rfl, by ring⟩
    · exact ⟨a, Or.inl rfl, _, Or.inr (Or.inr rfl), by rw [val_sb, val_zero]; ring⟩
    · exact ⟨_, Or.inr (Or.inl rfl), _, Or.inr (Or.inr rfl), by rw [val_sb]; ring⟩
    · exact ⟨_, Or.inr (Or.inr rfl), _, Or.inr (Or.inl rfl), by rw [val_sb]; ring⟩

/-- All differences of distinct points of `X`, shifted by `dif p q`, pass the test `nz`. -/
def chkInd (p q : Pt) (nz : Pt → Bool) (X : List Pt) : Bool :=
  X.all fun x => X.all fun y => x == y || (dif p q).all fun e => nz (sb (sb x y) e)

/-- The Boolean check of an exchange; `nz` certifies nonvanishing, `z` certifies vanishing. -/
def chk (p q : Pt) (nz z : Pt → Bool) (S R T : List Pt) : Bool :=
  decide (R.length < T.length) && decide (S ++ T).Nodup && chkInd p q nz (S ++ R) &&
  chkInd p q nz (S ++ T) &&
  T.all fun t => (dif p q).all fun e => (S ++ R).any fun x => (dif p q).any fun f =>
    z (sb (sb (ad t e) x) f)

lemma chkInd_inj {n : ℕ} {g h : ZMod n} {p q : Pt} {nz : Pt → Bool} {X : List Pt}
    (hnz : ∀ w, nz w = true → val g h w ≠ 0) (hX : chkInd p q nz X = true) :
    ∀ x ∈ X, ∀ y ∈ X, ∀ e ∈ dif p q, val g h x - val g h y = val g h e → x = y := by
  intro x hx y hy e he hxy
  simp only [chkInd, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hX
  rcases hX x hx y hy with h1 | h1
  · exact h1
  · exact absurd (by rw [val_sb, val_sb, hxy, sub_self]) (hnz _ (h1 e he))

lemma chk_sound {n : ℕ} [NeZero n] (g h a : ZMod n) (p q : Pt) (nz z : Pt → Bool)
    (S R T : List Pt) (hnz : ∀ w, nz w = true → val g h w ≠ 0)
    (hz : ∀ w, z w = true → val g h w = 0) (hc : chk p q nz z S R T = true) :
    ¬ IndexStable ({a, a + val g h p, a + val g h q} : Finset (ZMod n)) := by
  classical
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hlen, hnd⟩, hX⟩, hY⟩, hcov⟩ := hc
  have iX := chkInd_inj hnz hX
  have iY := chkInd_inj hnz hY
  have h0 : ((0, 0) : Pt) ∈ dif p q := by simp [dif]
  have injT : ∀ x ∈ T, ∀ y ∈ T, val g h x = val g h y → x = y := fun x hx y hy hxy =>
    iY x (List.mem_append_right _ hx) y (List.mem_append_right _ hy) _ h0
      (by rw [hxy, val_zero, sub_self])
  have mem_im : ∀ (L : List Pt) (v : ZMod n),
      v ∈ L.toFinset.image (val g h) ↔ ∃ x ∈ L, val g h x = v := by
    intro L v; simp
  have mem_un : ∀ (L L' : List Pt) (v : ZMod n),
      v ∈ L.toFinset.image (val g h) ∪ L'.toFinset.image (val g h) ↔
        ∃ x ∈ L ++ L', val g h x = v := by
    intro L L' v
    rw [Finset.mem_union, mem_im, mem_im]
    constructor
    · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
      · exact ⟨x, List.mem_append_left _ hx, h⟩
      · exact ⟨x, List.mem_append_right _ hx, h⟩
    · rintro ⟨x, hx, h⟩
      rcases List.mem_append.1 hx with hx | hx
      · exact Or.inl ⟨x, hx, h⟩
      · exact Or.inr ⟨x, hx, h⟩
  refine exchange (S := S.toFinset.image (val g h)) (R := R.toFinset.image (val g h))
    (T := T.toFinset.image (val g h)) ⟨a, by simp⟩ ?_ ?_ ?_ ?_ ?_
  · intro x hx y hy hxy
    obtain ⟨x', hx', rfl⟩ := (mem_un _ _ _).1 hx
    obtain ⟨y', hy', rfl⟩ := (mem_un _ _ _).1 hy
    obtain ⟨e, he, h⟩ := (mem_dif _ _ _ _ _ _).1 hxy
    rw [iX x' hx' y' hy' e he h]
  · intro x hx y hy hxy
    obtain ⟨x', hx', rfl⟩ := (mem_un _ _ _).1 hx
    obtain ⟨y', hy', rfl⟩ := (mem_un _ _ _).1 hy
    obtain ⟨e, he, h⟩ := (mem_dif _ _ _ _ _ _).1 hxy
    rw [iY x' hx' y' hy' e he h]
  · rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨x, hx, rfl⟩ := (mem_im _ _).1 hv
    obtain ⟨y, hy, hxy⟩ := (mem_im _ _).1 hv'
    have : x = y := iY x (List.mem_append_left _ hx) y (List.mem_append_right _ hy) _ h0
      (by rw [hxy, val_zero, sub_self])
    subst this
    exact (List.nodup_append.1 hnd).2.2 x hx x hy rfl
  · intro v hv d hd
    obtain ⟨t, ht, rfl⟩ := (mem_im _ _).1 hv
    obtain ⟨e, he, rfl⟩ := (mem_dif _ _ _ _ _ _).1 hd
    simp only [List.all_eq_true, List.any_eq_true] at hcov
    obtain ⟨x, hx, f, hf, hzz⟩ := hcov t ht e he
    refine ⟨val g h x, (mem_un _ _ _).2 ⟨x, hx, rfl⟩, (mem_dif _ _ _ _ _ _).2 ⟨f, hf, ?_⟩⟩
    have := hz _ hzz
    rw [val_sb, val_sb, val_ad] at this
    exact sub_eq_zero.1 this
  · calc (R.toFinset.image (val g h)).card ≤ R.toFinset.card := Finset.card_image_le
      _ ≤ R.length := List.toFinset_card_le R
      _ < T.length := hlen
      _ = T.toFinset.card := (List.toFinset_card_of_nodup (List.nodup_append.1 hnd).2.1).symm
      _ = _ := (Finset.card_image_of_injOn (by
          intro x hx y hy hxy
          exact injT x (by simpa using hx) y (by simpa using hy) hxy)).symm

/-! ### The certificate for large `n` -/

/-- `w` is an integer multiple of `v`. -/
def isMul (v w : Pt) : Bool :=
  let k := if v.1 = 0 then w.2 / v.2 else w.1 / v.1
  w.1 == k * v.1 && w.2 == k * v.2

/-- `w` cannot vanish if `v` vanishes, the members of `K` do not vanish, and `n > 28`. -/
def safe (K : List Pt) (v w : Pt) : Bool :=
  (decide (v.1 * w.2 - v.2 * w.1 ≠ 0) && decide ((v.1 * w.2 - v.2 * w.1).natAbs ≤ 28)) ||
    K.any fun k => k == w || sb (0, 0) k == w

/-- Run through the certificate; each `v` that has been treated joins the nonvanishing list. -/
def chkAll : List Pt → List (Pt × List Pt × List Pt × List Pt) → Bool
  | _, [] => false
  | K, (v, S, R, T) :: L =>
    chk (1, 0) (0, 1) (safe K v) (isMul v) S R T && (v == (0, 0) || chkAll (v :: K) L)

--DATA--

lemma cert_ok : chkAll [(1, 0), (0, 1), (1, -1)] cert = true := by decide +kernel

lemma isMul_sound {n : ℕ} {g h : ZMod n} {v w : Pt} (hv : val g h v = 0)
    (hw : isMul v w = true) : val g h w = 0 := by
  simp only [isMul, Bool.and_eq_true, beq_iff_eq] at hw
  generalize (if v.1 = 0 then w.2 / v.2 else w.1 / v.1) = k at hw
  have : val g h w = (k : ZMod n) * val g h v := by
    simp only [val]; rw [hw.1, hw.2]; push_cast; ring
  rw [this, hv, mul_zero]

lemma safe_sound {n : ℕ} (hn : 28 < n) {g h : ZMod n} (hg : IsUnit g) {K : List Pt}
    (hK : ∀ k ∈ K, val g h k ≠ 0) {v w : Pt} (hv : val g h v = 0) (hw : safe K v w = true) :
    val g h w ≠ 0 := by
  intro h0
  simp only [safe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    beq_iff_eq] at hw
  rcases hw with ⟨h1, h2⟩ | ⟨k, hk, h1 | h1⟩
  · have h3 : (((v.1 * w.2 - v.2 * w.1 : ℤ)) : ZMod n) * g = 0 := by
      have : (((v.1 * w.2 - v.2 * w.1 : ℤ)) : ZMod n) * g =
          (w.2 : ZMod n) * val g h v - (v.2 : ZMod n) * val g h w := by
        simp only [val]; push_cast; ring
      rw [this, hv, h0]; ring
    have h4 := (hg.mul_left_eq_zero).1 h3
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h4
    have h5 := Nat.le_of_dvd (Int.natAbs_pos.2 h1) (Int.natCast_dvd.1 h4)
    omega
  · subst h1; exact hK _ hk h0
  · subst h1
    rw [val_sb, val_zero, zero_sub, neg_eq_zero] at h0
    exact hK _ hk h0

lemma chkAll_sound {n : ℕ} [NeZero n] (hn : 28 < n) {g h : ZMod n} (hg : IsUnit g) (a : ZMod n) :
    ∀ (L : List (Pt × List Pt × List Pt × List Pt)) (K : List Pt), (∀ k ∈ K, val g h k ≠ 0) →
      chkAll K L = true → ¬ IndexStable ({a, a + g, a + h} : Finset (ZMod n)) := by
  intro L
  induction L with
  | nil => intro K _ hc; simp [chkAll] at hc
  | cons c L ih =>
    obtain ⟨v, S, R, T⟩ := c
    intro K hK hc
    simp only [chkAll, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
    by_cases hv : val g h v = 0
    · have := chk_sound g h a (1, 0) (0, 1) (safe K v) (isMul v) S R T
        (fun w hw => safe_sound hn hg hK hv hw) (fun w hw => isMul_sound hv hw) hc.1
      simpa [val] using this
    · rcases hc.2 with h1 | h1
      · exact absurd (by rw [h1, val_zero]) hv
      · refine ih (v :: K) ?_ h1
        intro k hk
        rcases List.mem_cons.1 hk with rfl | hk
        · exact hv
        · exact hK k hk

lemma unstable_large {n : ℕ} [NeZero n] (hn : 28 < n) {p q : ZMod n} (hp : IsUnit p) (hq : q ≠ 0)
    (hpq : p ≠ q) (a : ZMod n) : ¬ IndexStable ({a, a + p, a + q} : Finset (ZMod n)) := by
  have : Fact (1 < n) := ⟨by omega⟩
  refine chkAll_sound hn hp a cert _ ?_ cert_ok
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · simpa [val] using hp.ne_zero
  · simpa [val] using hq
  · simpa [val, ← sub_eq_add_neg, sub_eq_zero] using hpq

/-! ### The certificates for small `n` -/

def chkSmall (n : ℕ) (c : ℤ × ℤ × List Pt × List Pt) : Bool :=
  chk (c.1, 0) (c.2.1, 0) (fun w => decide (w.1 % (n : ℤ) ≠ 0))
    (fun w => w.2 == 0 && decide (w.1 % (n : ℤ) = 0)) [] c.2.2.1 c.2.2.2

lemma chkSmall_sound {n : ℕ} [NeZero n] {u : ZMod n} (hu : IsUnit u) (a : ZMod n)
    (c : ℤ × ℤ × List Pt × List Pt) (hc : chkSmall n c = true) :
    ¬ IndexStable ({a, a + (c.1 : ZMod n) * u, a + (c.2.1 : ZMod n) * u} : Finset (ZMod n)) := by
  have := chk_sound u 0 a _ _ _ _ _ _ _ ?_ ?_ hc
  · simpa [val] using this
  · intro w hw h0
    simp only [decide_eq_true_eq] at hw
    simp only [val, mul_zero, add_zero] at h0
    have h4 := (hu.mul_left_eq_zero).1 h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h4
    exact hw (Int.emod_eq_zero_of_dvd h4)
  · intro w hw
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
    have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd w.1 n).2 (Int.dvd_of_emod_eq_zero hw.2)
    simp [val, h4]

/-- Every `{0, 1, t}` with `2 ≤ t < n` has a valid entry in the table. -/
def smallAll (n : ℕ) : Bool :=
  (List.range n).all fun t => decide (t < 2) ||
    (small n).any fun c => c.1 == 1 && c.2.1 == (t : ℤ) && chkSmall n c

lemma smallAll_ok : ∀ n ∈ [12, 16, 18, 20, 21, 22, 24, 25, 26, 27, 28], smallAll n = true := by
  decide +kernel

lemma unstable_small {n : ℕ} [NeZero n] (hn : 11 < n) (h : smallAll n = true) {p q : ZMod n}
    (hp : IsUnit p) (hq : q ≠ 0) (hpq : p ≠ q) (a : ZMod n) :
    ¬ IndexStable ({a, a + p, a + q} : Finset (ZMod n)) := by
  have : Fact (1 < n) := ⟨by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t : ZMod n, q = t * p := by
    obtain ⟨u, rfl⟩ := hp
    exact ⟨q * (u⁻¹ : (ZMod n)ˣ), by simp⟩
  have h0 : t ≠ 0 := by rintro rfl; simp at hq
  have h1 : t ≠ 1 := by rintro rfl; simp at hpq
  have hv : ((t.val : ℕ) : ZMod n) = t := ZMod.natCast_zmod_val t
  simp only [smallAll, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h t.val (ZMod.val_lt t) with h2 | ⟨c, -, ⟨hc1, hc2⟩, hc⟩
  · exfalso
    have : t.val = 0 ∨ t.val = 1 := by omega
    rcases this with h3 | h3
    · exact h0 (by rw [← hv, h3]; simp)
    · exact h1 (by rw [← hv, h3]; simp)
  · have := chkSmall_sound hp a c hc
    rw [hc1, hc2] at this
    simpa [hv] using this

/-! ### Counting -/

lemma count {n : ℕ} [NeZero n] (R : Finset (ZMod n × ZMod n))
    (hR : ∀ r ∈ R, r.1 ≠ 0 ∧ r.2 ≠ 0 ∧ r.1 ≠ r.2)
    (hU : ∀ r ∈ R, ∀ a, ¬ IndexStable ({a, a + r.1, a + r.2} : Finset (ZMod n))) :
    n * R.card ≤ 6 * {A : Finset (ZMod n) | A.card = 3 ∧ ¬ IndexStable A}.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  set U := {A : Finset (ZMod n) | A.card = 3 ∧ ¬ IndexStable A}.toFinset with hUdef
  have h1 := Finset.card_le_mul_card_image_of_maps_to
    (s := (Finset.univ : Finset (ZMod n)) ×ˢ R) (t := U)
    (f := fun x => ({x.1, x.1 + x.2.1, x.1 + x.2.2} : Finset (ZMod n))) ?_ 6 ?_
  · simpa [Finset.card_product, ZMod.card] using h1
  · rintro ⟨a, r⟩ hx
    have hr := (Finset.mem_product.1 hx).2
    obtain ⟨h1, h2, h3⟩ := hR r hr
    simp only [hUdef, Set.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩, hU r hr a⟩
    · simpa using h1
    · simpa using h2
    · simpa using h3
  · intro A hA
    simp only [hUdef, Set.mem_toFinset, Set.mem_ofPred_eq] at hA
    obtain ⟨x, y, z, -, -, -, rfl⟩ := Finset.card_eq_three.1 hA.1
    refine (Finset.card_le_card (t := {(x, y - x, z - x), (x, z - x, y - x), (y, x - y, z - y),
      (y, z - y, x - y), (z, x - z, y - z), (z, y - z, x - z)}) ?_).trans Finset.card_le_six
    rintro ⟨a, p, q⟩ hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    obtain ⟨h1, h2, h3⟩ := hR _ (Finset.mem_product.1 hx1).2
    simp only at hx2 h1 h2 h3
    have ma : a ∈ ({x, y, z} : Finset (ZMod n)) := by rw [← hx2]; simp
    have mp : a + p ∈ ({x, y, z} : Finset (ZMod n)) := by rw [← hx2]; simp
    have mq : a + q ∈ ({x, y, z} : Finset (ZMod n)) := by rw [← hx2]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ma mp mq
    have ep : ∀ w, a + p = w → p = w - a := by rintro w rfl; ring
    have eq : ∀ w, a + q = w → q = w - a := by rintro w rfl; ring
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rcases ma with rfl | rfl | rfl <;> rcases mp with mp | mp | mp <;>
      rcases mq with mq | mq | mq <;> have e1 := ep _ mp <;> have e2 := eq _ mq <;>
      first
      | exact absurd (e1.trans (sub_self _)) h1
      | exact absurd (e2.trans (sub_self _)) h2
      | exact absurd (e1.trans e2.symm) h3
      | simp [e1, e2]

/-- The pairs `(p, q)` with `p` a unit and `q ≠ 0, p`. -/
lemma card_unit_pairs {n : ℕ} [NeZero n] (hn : 11 < n) (R : Finset (ZMod n × ZMod n))
    (hR : ∀ p q : ZMod n, IsUnit p → q ≠ 0 → p ≠ q → (p, q) ∈ R) :
    Nat.totient n * (n - 2) ≤ R.card := by
  classical
  have : Fact (1 < n) := ⟨by omega⟩
  have h1 : ((Finset.univ : Finset (ZMod n)ˣ) ×ˢ ((Finset.univ : Finset (ZMod n)) \ {0, 1})).card =
      Nat.totient n * (n - 2) := by
    rw [Finset.card_product, Finset.card_univ, ZMod.card_units_eq_totient,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
      Finset.card_pair zero_ne_one]
  rw [← h1]
  refine Finset.card_le_card_of_injOn
    (fun x : (ZMod n)ˣ × ZMod n => ((x.1 : ZMod n), (x.1 : ZMod n) * x.2)) ?_ ?_
  · rintro ⟨u, t⟩ hx
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    refine hR _ _ u.isUnit ?_ ?_
    · simpa using hx.1
    · intro h
      apply hx.2
      have h' : (u : ZMod n) * 1 = u * t := by simpa using h
      exact (u.mul_right_inj.1 h').symm
  · rintro ⟨u, t⟩ - ⟨u', t'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h3 : u = u' := Units.ext h1
    subst h3
    rw [u.mul_right_inj.1 h2]

lemma final {n : ℕ} [NeZero n] (hn : 11 < n) (c m : ℕ) (hm : Nat.totient n * (n - 2) ≤ m)
    (h : n * m ≤ 6 * c) :
    ((n : ℚ) * (Nat.totient n : ℚ) * ((n : ℚ) - 2)) / 6 ≤ (c : ℚ) := by
  have h1 : n * (Nat.totient n * (n - 2)) ≤ 6 * c := (Nat.mul_le_mul_left n hm).trans h
  have h2 : ((n * (Nat.totient n * (n - 2)) : ℕ) : ℚ) ≤ ((6 * c : ℕ) : ℚ) := by exact_mod_cast h1
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ n)] at h2
  push_cast at h2
  linarith

lemma of_units {n : ℕ} [NeZero n] (hn : 11 < n)
    (h : ∀ p q : ZMod n, IsUnit p → q ≠ 0 → p ≠ q → ∀ a,
      ¬ IndexStable ({a, a + p, a + q} : Finset (ZMod n))) :
    ((n : ℚ) * (Nat.totient n : ℚ) * ((n : ℚ) - 2)) / 6 ≤
      (({A : Finset (ZMod n) | A.card = 3 ∧ ¬ IndexStable A}.ncard : ℕ) : ℚ) := by
  classical
  have : Fact (1 < n) := ⟨by omega⟩
  let R : Finset (ZMod n × ZMod n) :=
    Finset.univ.filter fun r => IsUnit r.1 ∧ r.2 ≠ 0 ∧ r.1 ≠ r.2
  refine final hn _ R.card (card_unit_pairs hn R ?_) (count R ?_ ?_)
  · intro p q h1 h2 h3
    simp [R, h1, h2, h3]
  · intro r hr
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact ⟨hr.1.ne_zero, hr.2.1, hr.2.2⟩
  · intro r hr
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact h _ _ hr.1 hr.2.1 hr.2.2

/-- For `n = 14, 15` the table lists enough pairs directly. -/
lemma of_table {n : ℕ} [NeZero n] (hn : 11 < n) (h1 : ∀ c ∈ small n, chkSmall n c = true)
    (R : Finset (ZMod n × ZMod n))
    (hRd : R = ((small n).map fun c => ((c.1 : ZMod n), (c.2.1 : ZMod n))).toFinset)
    (h2 : ∀ r ∈ R, r.1 ≠ 0 ∧ r.2 ≠ 0 ∧ r.1 ≠ r.2) (h3 : Nat.totient n * (n - 2) ≤ R.card) :
    ((n : ℚ) * (Nat.totient n : ℚ) * ((n : ℚ) - 2)) / 6 ≤
      (({A : Finset (ZMod n) | A.card = 3 ∧ ¬ IndexStable A}.ncard : ℕ) : ℚ) := by
  refine final hn _ R.card h3 (count R h2 ?_)
  intro r hr a
  rw [hRd, List.mem_toFinset, List.mem_map] at hr
  obtain ⟨c, hc, rfl⟩ := hr
  simpa using chkSmall_sound (isUnit_one) a c (h1 c hc)

lemma fourteen : ((14 : ℕ) : ℚ) * (Nat.totient 14 : ℚ) * (((14 : ℕ) : ℚ) - 2) / 6 ≤
    (({A : Finset (ZMod 14) | A.card = 3 ∧ ¬ IndexStable A}.ncard : ℕ) : ℚ) :=
  of_table (by norm_num) (by decide +kernel) _ rfl (by decide +kernel) (by decide +kernel)

lemma fifteen : ((15 : ℕ) : ℚ) * (Nat.totient 15 : ℚ) * (((15 : ℕ) : ℚ) - 2) / 6 ≤
    (({A : Finset (ZMod 15) | A.card = 3 ∧ ¬ IndexStable A}.ncard : ℕ) : ℚ) :=
  of_table (by norm_num) (by decide +kernel) _ rfl (by decide +kernel) (by decide +kernel)

theorem solution : Statement := by
  intro n _ hn hp
  by_cases h28 : 28 < n
  · exact of_units hn fun p q h1 h2 h3 a => unstable_large h28 h1 h2 h3 a
  · by_cases h : n ∈ [12, 16, 18, 20, 21, 22, 24, 25, 26, 27, 28]
    · exact of_units hn fun p q h1 h2 h3 a => unstable_small hn (smallAll_ok n h) h1 h2 h3 a
    · have : n = 14 ∨ n = 15 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
        have h13 : n ≠ 13 := by rintro rfl; exact hp (by norm_num)
        have h17 : n ≠ 17 := by rintro rfl; exact hp (by norm_num)
        have h19 : n ≠ 19 := by rintro rfl; exact hp (by norm_num)
        have h23 : n ≠ 23 := by rintro rfl; exact hp (by norm_num)
        omega
      rcases this with rfl | rfl
      · convert fourteen
      · convert fifteen

end Swarm
