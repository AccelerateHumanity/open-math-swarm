import Mathlib

open FirstOrder

namespace Swarm

universe u

/-! ### Notions used in the statement -/

/-- The function symbols of the language of semigroups: one binary symbol, multiplication. -/
inductive MulFunc : ℕ → Type
  | mul : MulFunc 2

/-- The first-order language of semigroups: one binary function symbol, no relation symbols. -/
def semigroupLang : Language := ⟨MulFunc, fun _ => Empty⟩

/-- Every semigroup is a structure for the language of semigroups; the function symbol is
interpreted as the multiplication. -/
instance semigroupStructure (S : Type u) [Semigroup S] : semigroupLang.Structure S where
  funMap := fun f v => match f, v with
    | MulFunc.mul, v => v 0 * v 1
  RelMap := fun r _ => nomatch r

/-- A rule that assigns to every semigroup `S` a binary relation on `S`. -/
abbrev SemigroupRel : Type (u + 1) := ∀ (S : Type u) [Semigroup S], S → S → Prop

/-- A notion of conjugacy for semigroups (arXiv:2301.04252, Section 1.1): in every semigroup it is
an equivalence relation, and in every group it is ordinary group conjugacy. -/
def IsConjugacyNotion (r : SemigroupRel.{u}) : Prop :=
  (∀ (S : Type u) [Semigroup S], Equivalence (r S)) ∧
  ∀ (G : Type u) [Group G] (a b : G), r G a b ↔ IsConj a b

/-- `r` is first-order definable: a single first-order formula with two free variables in the
language of semigroups (without parameters) defines `r S` in every semigroup `S`. -/
def FirstOrderDefinable (r : SemigroupRel.{u}) : Prop :=
  ∃ φ : semigroupLang.Formula (Fin 2),
    ∀ (S : Type u) [Semigroup S] (a b : S), r S a b ↔ φ.Realize ![a, b]

/-- Inclusion of notions: `r` is contained in `s` in every semigroup. -/
def Included (r s : SemigroupRel.{u}) : Prop :=
  ∀ (S : Type u) [Semigroup S] (a b : S), r S a b → s S a b

/-- Problem 7.16 of J. Araújo et al., "Conjugacy in Abstract Semigroups, Transformation and Diagram
Monoids, and Conjugacy Growth", arXiv:2301.04252: "Is it possible to find an infinite set of
first-order definable notions of conjugacy for semigroups such that these notions form an infinite
anti-chain?" The statement is the affirmative answer; the order is inclusion. -/
def Statement : Prop :=
  ∃ F : Set SemigroupRel.{u}, F.Infinite ∧
    (∀ r ∈ F, IsConjugacyNotion r ∧ FirstOrderDefinable r) ∧ IsAntichain Included F

/-! ### Natural conjugacy -/

/-- Natural conjugacy `a ~n b` (arXiv:2301.04252, equation (1.8)): there are `g, h ∈ S¹` with
`ag = gb`, `bh = ha`, `hag = b`, `gbh = a`. If `g` or `h` is the identity then `a = b`, so this is
the same as `a = b` or the existence of such `g, h` in `S`; see `natConj_iff_withOne`. -/
def NatConj {S : Type*} [Semigroup S] (a b : S) : Prop :=
  a = b ∨ ∃ g h : S, a * g = g * b ∧ b * h = h * a ∧ h * a * g = b ∧ g * b * h = a

/-- `NatConj` is the relation (1.8) of the paper, with `S¹` written as `WithOne S`. -/
theorem natConj_iff_withOne {S : Type*} [Semigroup S] (a b : S) :
    NatConj a b ↔ ∃ g h : WithOne S, (a : WithOne S) * g = g * b ∧ (b : WithOne S) * h = h * a ∧
      h * a * g = b ∧ g * b * h = a := by
  constructor
  · rintro (rfl | ⟨g, h, h1, h2, h3, h4⟩)
    · exact ⟨1, 1, by simp⟩
    · exact ⟨g, h, by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3,
        by exact_mod_cast h4⟩
  · rintro ⟨g, h, h1, h2, h3, h4⟩
    induction g using WithOne.cases_on with
    | one => left; simpa using h1
    | coe g =>
      induction h using WithOne.cases_on with
      | one => left; symm; simpa using h2
      | coe h =>
        exact Or.inr ⟨g, h, by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3,
          by exact_mod_cast h4⟩

theorem NatConj.symm {S : Type*} [Semigroup S] {a b : S} (h : NatConj a b) : NatConj b a := by
  rcases h with rfl | ⟨g, h, h1, h2, h3, h4⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨h, g, h2, h1, h4, h3⟩

theorem NatConj.trans {S : Type*} [Semigroup S] {a b c : S} (h : NatConj a b)
    (h' : NatConj b c) : NatConj a c := by
  rcases h with rfl | ⟨g, h, h1, h2, h3, h4⟩
  · exact h'
  rcases h' with rfl | ⟨p, q, k1, k2, k3, k4⟩
  · exact Or.inr ⟨g, h, h1, h2, h3, h4⟩
  refine Or.inr ⟨g * p, q * h, ?_, ?_, ?_, ?_⟩
  · rw [← mul_assoc, h1, mul_assoc, k1, mul_assoc]
  · rw [← mul_assoc, k2, mul_assoc, h2, mul_assoc]
  · calc q * h * a * (g * p) = q * (h * a * g) * p := by simp only [mul_assoc]
      _ = c := by rw [h3, k3]
  · calc g * p * c * (q * h) = g * (p * c * q) * h := by simp only [mul_assoc]
      _ = a := by rw [k4, h4]

/-- In a commutative semigroup natural conjugacy is equality. -/
theorem natConj_comm {S : Type*} [CommSemigroup S] {a b : S} (h : NatConj a b) : a = b := by
  rcases h with rfl | ⟨g, h, h1, h2, h3, h4⟩
  · rfl
  · calc a = g * b * h := h4.symm
      _ = a * g * h := by rw [h1]
      _ = h * a * g := by rw [mul_comm h a, mul_assoc, mul_assoc, mul_comm g h]
      _ = b := h3

/-! ### Powers and index -/

/-- `pw a n` is the power `a ^ (n + 1)`, which makes sense in every semigroup. -/
def pw {S : Type*} [Semigroup S] (a : S) : ℕ → S
  | 0 => a
  | n + 1 => pw a n * a

/-- `a` has index `n + 2` and period one: `a ^ (n+2) = a ^ (n+3)` and `a ^ (n+1) ≠ a ^ (n+2)`. -/
def Idx {S : Type*} [Semigroup S] (n : ℕ) (a : S) : Prop :=
  pw a (n + 1) = pw a (n + 2) ∧ pw a n ≠ pw a (n + 1)

theorem pw_eq_pow {M : Type*} [Monoid M] (a : M) (n : ℕ) : pw a n = a ^ (n + 1) := by
  induction n with
  | zero => simp [pw]
  | succ n ih => rw [pw, ih, pow_succ a (n + 1)]

theorem NatConj.pw {S : Type*} [Semigroup S] {a b : S} (h : NatConj a b) (n : ℕ) :
    NatConj (pw a n) (pw b n) := by
  rcases h with rfl | ⟨g, h, h1, h2, h3, h4⟩
  · exact Or.inl rfl
  have e1 : ∀ n, Swarm.pw a n * g = g * Swarm.pw b n := by
    intro n
    induction n with
    | zero => exact h1
    | succ n ih => rw [Swarm.pw, Swarm.pw, mul_assoc, h1, ← mul_assoc, ih, mul_assoc]
  have e2 : ∀ n, Swarm.pw b n * h = h * Swarm.pw a n := by
    intro n
    induction n with
    | zero => exact h2
    | succ n ih => rw [Swarm.pw, Swarm.pw, mul_assoc, h2, ← mul_assoc, ih, mul_assoc]
  have e3 : ∀ n, h * Swarm.pw a n * g = Swarm.pw b n := by
    intro n
    cases n with
    | zero => exact h3
    | succ n =>
      calc h * (Swarm.pw a n * a) * g = (h * Swarm.pw a n) * (a * g) := by simp only [mul_assoc]
        _ = Swarm.pw b n * (h * a * g) := by rw [← e2]; simp only [mul_assoc]
        _ = _ := by rw [h3]; rfl
  have e4 : ∀ n, g * Swarm.pw b n * h = Swarm.pw a n := by
    intro n
    cases n with
    | zero => exact h4
    | succ n =>
      calc g * (Swarm.pw b n * b) * h = (g * Swarm.pw b n) * (b * h) := by simp only [mul_assoc]
        _ = Swarm.pw a n * (g * b * h) := by rw [← e1]; simp only [mul_assoc]
        _ = _ := by rw [h4]; rfl
  exact Or.inr ⟨g, h, e1 n, e2 n, e3 n, e4 n⟩

/-- Elements whose `i`-th and `j`-th powers agree: the property is invariant under `~n`. -/
theorem pw_eq_of_natConj {S : Type*} [Semigroup S] {a b : S} (h : NatConj a b) {i j : ℕ}
    (e : pw a i = pw a j) : pw b i = pw b j := by
  rcases h with rfl | ⟨g, h, h1, h2, h3, h4⟩
  · exact e
  have key : ∀ n, h * pw a n * g = pw b n := by
    have e2 : ∀ n, pw b n * h = h * pw a n := by
      intro n
      induction n with
      | zero => exact h2
      | succ n ih => rw [pw, pw, mul_assoc, h2, ← mul_assoc, ih, mul_assoc]
    intro n
    cases n with
    | zero => exact h3
    | succ n =>
      calc h * (pw a n * a) * g = (h * pw a n) * (a * g) := by simp only [mul_assoc]
        _ = pw b n * (h * a * g) := by rw [← e2]; simp only [mul_assoc]
        _ = _ := by rw [h3]; rfl
  rw [← key i, ← key j, e]

theorem Idx.of_natConj {S : Type*} [Semigroup S] {a b : S} {n : ℕ} (ha : Idx n a)
    (h : NatConj a b) : Idx n b :=
  ⟨pw_eq_of_natConj h ha.1, fun e => ha.2 (pw_eq_of_natConj h.symm e)⟩

/-! ### The antichain -/

/-- The `n`-th notion: `a ~n b`, or both `a` and `b` have index `k = n + 2` and period one and
`a ^ k ~n b ^ k`. -/
def rel (n : ℕ) : SemigroupRel.{u} := fun S _ a b =>
  NatConj a b ∨ (Idx n a ∧ Idx n b ∧ NatConj (pw a (n + 1)) (pw b (n + 1)))

theorem rel_equivalence (n : ℕ) (S : Type u) [Semigroup S] : Equivalence (rel n S) where
  refl a := Or.inl (Or.inl rfl)
  symm := by
    rintro a b (h | ⟨h1, h2, h3⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨h2, h1, h3.symm⟩
  trans := by
    rintro a b c (h | ⟨h1, h2, h3⟩) (k | ⟨k1, k2, k3⟩)
    · exact Or.inl (h.trans k)
    · exact Or.inr ⟨k1.of_natConj h.symm, k2, (h.pw _).trans k3⟩
    · exact Or.inr ⟨h1, h2.of_natConj k, h3.trans (k.pw _)⟩
    · exact Or.inr ⟨h1, k2, h3.trans k3⟩

theorem rel_group (n : ℕ) (G : Type u) [Group G] (a b : G) : rel n G a b ↔ IsConj a b := by
  constructor
  · rintro (h | ⟨h, -, -⟩)
    · rcases h with rfl | ⟨g, h, h1, -⟩
      · exact IsConj.refl _
      · rw [isConj_comm, isConj_iff]
        exact ⟨g, by rw [← h1]; group⟩
    · exfalso
      apply h.2
      have h1 : pw a n * a = pw a (n + 1) * a := h.1
      exact mul_right_cancel h1
  · intro h
    rw [isConj_comm, isConj_iff] at h
    obtain ⟨g, rfl⟩ := h
    exact Or.inl (Or.inr ⟨g, g⁻¹, by group, by group, by group, by group⟩)

/-! ### First-order definability -/

/-- Product of two terms. -/
def tmul {α : Type} (s t : semigroupLang.Term α) : semigroupLang.Term α :=
  Language.Term.func (l := 2) MulFunc.mul ![s, t]

theorem realize_tmul {α : Type} {S : Type u} [Semigroup S] (s t : semigroupLang.Term α)
    (v : α → S) : (tmul s t).realize v = s.realize v * t.realize v := rfl

/-- The term for `pw`. -/
def tpw {α : Type} (s : semigroupLang.Term α) : ℕ → semigroupLang.Term α
  | 0 => s
  | n + 1 => tmul (tpw s n) s

theorem realize_tpw {α : Type} {S : Type u} [Semigroup S] (s : semigroupLang.Term α)
    (v : α → S) (n : ℕ) : (tpw s n).realize v = pw (s.realize v) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tpw, realize_tmul, ih, pw]

/-- The formula expressing `s ~n t` for two terms `s, t`. -/
def natF (s t : semigroupLang.Term (Fin 2)) : semigroupLang.Formula (Fin 2) :=
  let a : semigroupLang.Term (Fin 2 ⊕ Fin 2) := s.relabel Sum.inl
  let b : semigroupLang.Term (Fin 2 ⊕ Fin 2) := t.relabel Sum.inl
  let g : semigroupLang.Term (Fin 2 ⊕ Fin 2) := Language.Term.var (Sum.inr 0)
  let h : semigroupLang.Term (Fin 2 ⊕ Fin 2) := Language.Term.var (Sum.inr 1)
  (s.equal t) ⊔
    (((tmul a g).bdEqual (tmul g b) ⊓ ((tmul b h).bdEqual (tmul h a) ⊓
      ((tmul (tmul h a) g).bdEqual b ⊓ (tmul (tmul g b) h).bdEqual a)) :
        semigroupLang.BoundedFormula (Fin 2) 2).exs)

theorem realize_natF {S : Type u} [Semigroup S] (s t : semigroupLang.Term (Fin 2))
    (v : Fin 2 → S) : (natF s t).Realize v ↔ NatConj (s.realize v) (t.realize v) := by
  unfold natF NatConj
  rw [Language.Formula.realize_sup, Language.Formula.realize_equal,
    Language.BoundedFormula.realize_exs]
  refine or_congr Iff.rfl ?_
  simp only [Language.BoundedFormula.realize_inf, Language.BoundedFormula.realize_bdEqual,
    realize_tmul, Language.Term.realize_relabel, Language.Term.realize_var, Sum.elim_comp_inl,
    Sum.elim_inr]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x 0, x 1, hx⟩
  · rintro ⟨g, h, hx⟩
    exact ⟨![g, h], hx⟩

/-- The formula expressing `Idx n s`. -/
def idxF (n : ℕ) (s : semigroupLang.Term (Fin 2)) : semigroupLang.Formula (Fin 2) :=
  (tpw s (n + 1)).equal (tpw s (n + 2)) ⊓ ((tpw s n).equal (tpw s (n + 1))).not

theorem realize_idxF {S : Type u} [Semigroup S] (n : ℕ) (s : semigroupLang.Term (Fin 2))
    (v : Fin 2 → S) : (idxF n s).Realize v ↔ Idx n (s.realize v) := by
  unfold idxF Idx
  rw [Language.Formula.realize_inf, Language.Formula.realize_not, Language.Formula.realize_equal,
    Language.Formula.realize_equal]
  simp only [realize_tpw, ne_eq]

theorem rel_definable (n : ℕ) : FirstOrderDefinable (rel.{u} n) := by
  let x : semigroupLang.Term (Fin 2) := Language.Term.var 0
  let y : semigroupLang.Term (Fin 2) := Language.Term.var 1
  refine ⟨natF x y ⊔ (idxF n x ⊓ (idxF n y ⊓ natF (tpw x (n + 1)) (tpw y (n + 1)))), ?_⟩
  intro S _ a b
  rw [Language.Formula.realize_sup, Language.Formula.realize_inf, Language.Formula.realize_inf,
    realize_natF, realize_natF, realize_idxF, realize_idxF, realize_tpw, realize_tpw]
  exact Iff.rfl

/-! ### Incomparability -/

theorem idx_iff {R : Type*} [CommRing R] {k : ℕ} (a : R) (h0 : a ^ (k + 2) = 0)
    (h1 : a ^ (k + 1) ≠ 0) (n : ℕ) : Idx n a ↔ n = k := by
  unfold Idx
  simp only [pw_eq_pow]
  constructor
  · rintro ⟨e, ne⟩
    rcases lt_trichotomy n k with h | h | h
    · exfalso
      -- `a ^ (n+2)` is fixed by multiplication by `a`, hence equals `a ^ (k+2) = 0`
      have st : ∀ i, a ^ (n + 2 + i) = a ^ (n + 2) := by
        intro i
        induction i with
        | zero => rfl
        | succ i ih => rw [← add_assoc, pow_succ, ih, ← pow_succ]; exact e.symm
      apply h1
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt h
      have e1 := st i
      have e2 := st (i + 1)
      rw [show n + i + 1 + 1 = n + 2 + i by ring, e1, ← e2, ← h0]
      congr 1
      omega
    · exact h
    · exfalso
      apply ne
      rw [pow_eq_zero_of_le (show k + 2 ≤ n + 1 by omega) h0,
        pow_eq_zero_of_le (show k + 2 ≤ n + 1 + 1 by omega) h0]
  · rintro rfl
    refine ⟨?_, ?_⟩
    · rw [pow_eq_zero_of_le (show n + 2 ≤ n + 1 + 1 by omega) h0,
        pow_eq_zero_of_le (show n + 2 ≤ n + 2 + 1 by omega) h0]
    · rw [show n + 1 + 1 = n + 2 by ring, h0]
      exact h1

theorem pow_succ_eq_self {M : Type*} [Monoid M] (a : M) (h : a ^ 1 = a ^ 2) (i : ℕ) :
    a ^ (i + 1) = a := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, ih, ← pow_two, ← h, pow_one]

/-- In the multiplicative semigroup of integers modulo `3 ^ (k + 2)`, the elements `3` and `-3` are
related by `rel k` and by no other `rel n`. -/
theorem rel_witness (k n : ℕ) :
    rel.{u} n (ULift.{u} (ZMod (3 ^ (k + 2)))) (3 : ULift.{u} (ZMod (3 ^ (k + 2)))) (-3) ↔
      n = k := by
  have hz : ∀ m : ℕ, ((3 : ZMod (3 ^ (k + 2))) ^ m = 0 ↔ k + 2 ≤ m) := by
    intro m
    have : ((3 : ZMod (3 ^ (k + 2))) ^ m) = ((3 ^ m : ℕ) : ZMod (3 ^ (k + 2))) := by push_cast; rfl
    rw [this, ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right (by norm_num)]
  have hz' : ∀ m : ℕ, ((3 : ULift.{u} (ZMod (3 ^ (k + 2)))) ^ m = 0 ↔ k + 2 ≤ m) := by
    intro m
    rw [← hz m, ← ULift.down_inj]
    rfl
  have a0 := (hz' (k + 2)).2 le_rfl
  have a1 : (3 : ULift.{u} (ZMod (3 ^ (k + 2)))) ^ (k + 1) ≠ 0 := fun h => by
    have := (hz' (k + 1)).1 h
    omega
  have b0 : (-3 : ULift.{u} (ZMod (3 ^ (k + 2)))) ^ (k + 2) = 0 := by rw [neg_pow, a0, mul_zero]
  have b1 : (-3 : ULift.{u} (ZMod (3 ^ (k + 2)))) ^ (k + 1) ≠ 0 := by
    intro h
    apply a1
    rcases neg_one_pow_eq_or (ULift.{u} (ZMod (3 ^ (k + 2)))) (k + 1) with e | e <;>
      rw [neg_pow, e] at h <;> simpa using h
  constructor
  · rintro (h | ⟨h, -, -⟩)
    · exfalso
      have e := natConj_comm h
      -- `3 = -3` gives `6 = 0`, and `3 = 9 - 6`, so `3 = 3 ^ 2`, which is false
      have h6 : (3 : ULift.{u} (ZMod (3 ^ (k + 2)))) + 3 = 0 := by
        nth_rewrite 2 [e]
        exact add_neg_cancel _
      have h9 : (3 : ULift.{u} (ZMod (3 ^ (k + 2)))) ^ 1 = 3 ^ 2 := by
        have : (3 : ULift.{u} (ZMod (3 ^ (k + 2)))) ^ 2 = 3 + (3 + 3) := by norm_num
        rw [this, h6, add_zero, pow_one]
      have st := pow_succ_eq_self (3 : ULift.{u} (ZMod (3 ^ (k + 2)))) h9
      apply a1
      rw [st k, ← st (k + 1)]
      exact a0
    · exact (idx_iff _ a0 a1 n).1 h
  · rintro rfl
    refine Or.inr ⟨(idx_iff _ a0 a1 n).2 rfl, (idx_iff _ b0 b1 n).2 rfl, Or.inl ?_⟩
    rw [pw_eq_pow, pw_eq_pow]
    exact a0.trans b0.symm

theorem rel_included {m n : ℕ} (h : Included (rel.{u} m) (rel.{u} n)) : m = n :=
  ((rel_witness m n).1 (h _ _ _ ((rel_witness m m).2 rfl))).symm

/-- Problem 7.16 has an affirmative answer. -/
theorem solution : Statement.{u} := by
  refine ⟨Set.range rel, Set.infinite_range_of_injective ?_, ?_, ?_⟩
  · intro m n h
    exact rel_included (fun _ _ _ _ hab => h ▸ hab)
  · rintro _ ⟨n, rfl⟩
    exact ⟨⟨fun _ _ => rel_equivalence n _, fun G _ a b => rel_group n G a b⟩, rel_definable n⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne h
    exact hne (by rw [rel_included h])

end Swarm
