import FormalConjectures.Other.EquationalTheories_677_255

/-!
# A finite magma satisfying Equation 677 but not Equation 255

This file refutes `EquationalTheories_677_255.Finite.Equation677_implies_Equation255`.

The magma has order `377`. It was announced in issue 1538 of the `teorth/equational_theories`
repository (December 2026); a smaller model, of order `197`, was then merged there in pull request
1544. The proof below is an independent formalisation of the order-`377` model.

The carrier is `Pt = G ⊔ A ⊔ B`, where `G = ℤ/11 × ℤ/5 × ℤ/5` acts by translation on itself, on
`A = Fin 7 × ℤ/11` through its first coordinate, and on `B = ℤ/5 × ℤ/5` through its last two.
The operation is equivariant for this action, so it is determined by the products `y ◇ x` with
`y` in a set of nine orbit representatives. Up to the stabilisers of these representatives there
are `377 + 84 + 32` such products; they are stored in the tables `T0`, `TA`, `TAB`, `TB`, `TBA`,
with `9` bits for each entry. On `A` and on `B` the operation is given by linear formulas.

By equivariance, Equation 677 needs to be checked only when `y` is one of the nine
representatives, which leaves `9 * 377` pairs `(y, x)`. The kernel evaluates these.
-/

set_option linter.style.copyright.formalConjectures false
set_option linter.style.moduleDocstring false

namespace Swarm

/-- The carrier: `275 + 77 + 25 = 377` points. -/
inductive Pt : Type
  | g (s : Fin 11) (v w : Fin 5)
  | a (j : Fin 7) (s : Fin 11)
  | b (v w : Fin 5)
  deriving DecidableEq

/-- Translation by `(s, v, w)` in `ℤ/11 × ℤ/5 × ℤ/5`. -/
def act (s : Fin 11) (v w : Fin 5) : Pt → Pt
  | .g s' v' w' => .g (s + s') (v + v') (w + w')
  | .a j s' => .a j (s + s')
  | .b v' w' => .b (v + v') (w + w')

/-- The point with label `c < 377`. -/
def pt (c : ℕ) : Pt :=
  if c < 275 then
    .g ⟨c % 11, Nat.mod_lt _ (by decide)⟩ ⟨c / 11 % 5, Nat.mod_lt _ (by decide)⟩
      ⟨c / 55 % 5, Nat.mod_lt _ (by decide)⟩
  else if c < 352 then
    .a ⟨(c - 275) / 11 % 7, Nat.mod_lt _ (by decide)⟩ ⟨(c - 275) % 11, Nat.mod_lt _ (by decide)⟩
  else
    .b ⟨(c - 352) % 5, Nat.mod_lt _ (by decide)⟩ ⟨(c - 352) / 5 % 5, Nat.mod_lt _ (by decide)⟩

/-- Entry `i` of a table with `9`-bit entries. -/
def look (T i : ℕ) : Pt := pt ((T >>> (9 * i)) % 512)

/-- The products `0 ◇ x`, for `0 = g 0 0 0` and all `x`. -/
def T0 : ℕ := 0x14a5c12e166e641dd9734102e8a4346a108cb29aacfe3c3e898d9d6401fa0d3654282bd2a5a0a01ece7f3d3e114be7c8d44a087f5e16894613155a0e3f04888e5b31d102e91d988cc8e768bdbb705c889187b0d008ec6d752dad098263859ea00ca34543c8159494a215aa54d0677079fefab19c606536e16c5cd5ba9048a9a2cc60c29f88c7d3ae28ad2d102c55c529f5209975b6040abf1d0ae51c5e6e93b0cae78f13181a800b61c024c574f2c26b0f7a9910c0921ac6196b791201e9c92b4c6e39b8acd4f732f1368c7571d1c3eb73cd40f84f47dba6777604a8d549652a9acdead3c28a0d7daca347d64c64e09777c7047248237e02d0aec20492852126b348761b0f0895dce2453133d4520fd10b645046af41e7a33aa50d50bd9854d7e91b94b5893e3787624a539dd2589228ad4602d45ce6d2da73cea0a032e31dec5f875600ae470030315c885b4d75b5e3398d27bb4752cd20ba1213416bdaa1560afd9003209d939981166d8a9d6c4039874699b434d0278dc841485190029a9950cc8216f60c58e43843cbe465523871e7577bd08b01668d115856130a5b14cab0c504f4304b87a1b

/-- The products `a j 0 ◇ g s 0 0`. -/
def TA : ℕ := 0xaa4e17a12fa3c5b960b924a76e2f450ae0b6a61bbe0c273703aed8c90d934506d464248903b5a8580b92ca5c1c30213e214cf47355da6a7f206de6e2929cf60804b9ca17384c0db64635326eac18525d26c047124580c

/-- The products `a j 0 ◇ b 0 0`. -/
def TAB : ℕ := 0x2d132cf6d9c4fc6c

/-- The products `b 0 0 ◇ g 0 v w`. -/
def TB : ℕ := 0xcf5a1c46e7e4dc2a89040136c8732713e8313daea65cf228e9b2a2ae

/-- The products `b 0 0 ◇ a k 0`. -/
def TBA : ℕ := 0x1401ec12d2186622

/-- Left multiplication by `g 0 0 0`. -/
def rowG : Pt → Pt
  | .g s v w => look T0 (s.val + 11 * v.val + 55 * w.val)
  | .a k t => look T0 (275 + 11 * k.val + t.val)
  | .b v w => look T0 (352 + v.val + 5 * w.val)

/-- Left multiplication by `a j 0`. -/
def rowA (j : Fin 7) : Pt → Pt
  | .g s v w => act 0 v w (look TA (11 * j.val + s.val))
  | .a k t => .a (4 * j + k) (2 * t)
  | .b v w => act 0 v w (look TAB j.val)

/-- Left multiplication by `b 0 0`. -/
def rowB : Pt → Pt
  | .g s v w => act s 0 0 (look TB (v.val + 5 * w.val))
  | .a k t => act t 0 0 (look TBA k.val)
  | .b v w => .b (-v) (-w)

/-- The operation `y ◇ x`. -/
def op : Pt → Pt → Pt
  | .g s v w, x => act s v w (rowG (act (-s) (-v) (-w) x))
  | .a j s, x => act s 0 0 (rowA j (act (-s) 0 0 x))
  | .b v w, x => act 0 v w (rowB (act 0 (-v) (-w) x))

/- ### Equivariance -/

lemma assoc11 : ∀ a b c : Fin 11, a + (b + c) = a + b + c := by decide +kernel
lemma assoc5 : ∀ a b c : Fin 5, a + (b + c) = a + b + c := by decide +kernel
lemma zadd11 : ∀ a : Fin 11, 0 + a = a := by decide
lemma zadd5 : ∀ a : Fin 5, 0 + a = a := by decide
lemma addz11 : ∀ a : Fin 11, a + 0 = a := by decide
lemma addz5 : ∀ a : Fin 5, a + 0 = a := by decide
lemma canc11 : ∀ a b : Fin 11, -(a + b) + a = -b := by decide +kernel
lemma canc5 : ∀ a b : Fin 5, -(a + b) + a = -b := by decide +kernel
lemma addneg11 : ∀ a : Fin 11, a + -a = 0 := by decide
lemma addneg5 : ∀ a : Fin 5, a + -a = 0 := by decide

lemma act_g (s s' : Fin 11) (v w v' w' : Fin 5) :
    act s v w (.g s' v' w') = .g (s + s') (v + v') (w + w') := rfl

lemma act_a (s s' : Fin 11) (v w : Fin 5) (j : Fin 7) :
    act s v w (.a j s') = .a j (s + s') := rfl

lemma act_b (s : Fin 11) (v w v' w' : Fin 5) :
    act s v w (.b v' w') = .b (v + v') (w + w') := rfl

lemma act_act (s s' : Fin 11) (v w v' w' : Fin 5) (x : Pt) :
    act s v w (act s' v' w' x) = act (s + s') (v + v') (w + w') x := by
  cases x <;> simp only [act_g, act_a, act_b, assoc11, assoc5]

lemma act_zero (x : Pt) : act 0 0 0 x = x := by
  cases x <;> simp only [act_g, act_a, act_b, zadd11, zadd5]

lemma rowA_act (j : Fin 7) (v w : Fin 5) (x : Pt) :
    rowA j (act 0 v w x) = act 0 v w (rowA j x) := by
  cases x with
  | g s v' w' => simp only [act_g, rowA, act_act, zadd11]
  | a k t => simp only [act_a, rowA, zadd11]
  | b v' w' => simp only [act_b, rowA, act_act, zadd11]

lemma rowB_act (s : Fin 11) (x : Pt) : rowB (act s 0 0 x) = act s 0 0 (rowB x) := by
  cases x with
  | g s' v w => simp only [act_g, rowB, act_act, zadd5]
  | a k t => simp only [act_a, rowB, act_act, zadd5]
  | b v w => simp only [act_b, rowB, zadd5]

/-- The operation commutes with translations. -/
lemma op_act (s : Fin 11) (v w : Fin 5) (y x : Pt) :
    op (act s v w y) (act s v w x) = act s v w (op y x) := by
  cases y with
  | g s' v' w' =>
    show act (s + s') (v + v') (w + w')
        (rowG (act (-(s + s')) (-(v + v')) (-(w + w')) (act s v w x))) =
      act s v w (act s' v' w' (rowG (act (-s') (-v') (-w') x)))
    rw [act_act, act_act, canc11, canc5, canc5]
  | a j s' =>
    show act (s + s') 0 0 (rowA j (act (-(s + s')) 0 0 (act s v w x))) =
      act s v w (act s' 0 0 (rowA j (act (-s') 0 0 x)))
    have h : act (-(s + s')) 0 0 (act s v w x) = act 0 v w (act (-s') 0 0 x) := by
      rw [act_act, act_act, canc11, zadd11, zadd5, zadd5, addz5, addz5]
    rw [h, rowA_act, act_act, act_act, addz11, zadd5, zadd5, addz5, addz5]
  | b v' w' =>
    show act 0 (v + v') (w + w') (rowB (act 0 (-(v + v')) (-(w + w')) (act s v w x))) =
      act s v w (act 0 v' w' (rowB (act 0 (-v') (-w') x)))
    have h : act 0 (-(v + v')) (-(w + w')) (act s v w x) =
        act s 0 0 (act 0 (-v') (-w') x) := by
      rw [act_act, act_act, canc5, canc5, zadd11, addz11, zadd5, zadd5]
    rw [h, rowB_act, act_act, act_act, zadd11, addz11, addz5, addz5]

/- ### Equation 677 -/

/-- Equation 677 at the pair `(y, x)`. -/
def P (y x : Pt) : Prop := op y (op x (op (op y x) y)) = x

instance (y x : Pt) : Decidable (P y x) :=
  inferInstanceAs (Decidable (op y (op x (op (op y x) y)) = x))

lemma P_act (s : Fin 11) (v w : Fin 5) {y x : Pt} (h : P y x) :
    P (act s v w y) (act s v w x) := by
  unfold P at h ⊢
  rw [op_act, op_act, op_act, op_act, h]

lemma gg : ∀ (s : Fin 11) (v w : Fin 5), P (.g 0 0 0) (.g s v w) := by decide +kernel
lemma ga : ∀ (k : Fin 7) (t : Fin 11), P (.g 0 0 0) (.a k t) := by decide +kernel
lemma gb : ∀ v w : Fin 5, P (.g 0 0 0) (.b v w) := by decide +kernel
lemma ag : ∀ (j : Fin 7) (s : Fin 11) (v w : Fin 5), P (.a j 0) (.g s v w) := by decide +kernel
lemma aa : ∀ (j k : Fin 7) (t : Fin 11), P (.a j 0) (.a k t) := by decide +kernel
lemma ab : ∀ (j : Fin 7) (v w : Fin 5), P (.a j 0) (.b v w) := by decide +kernel
lemma bg : ∀ (s : Fin 11) (v w : Fin 5), P (.b 0 0) (.g s v w) := by decide +kernel
lemma ba : ∀ (k : Fin 7) (t : Fin 11), P (.b 0 0) (.a k t) := by decide +kernel
lemma bb : ∀ v w : Fin 5, P (.b 0 0) (.b v w) := by decide +kernel

lemma baseG (x : Pt) : P (.g 0 0 0) x := by
  cases x with
  | g s v w => exact gg s v w
  | a k t => exact ga k t
  | b v w => exact gb v w

lemma baseA (j : Fin 7) (x : Pt) : P (.a j 0) x := by
  cases x with
  | g s v w => exact ag j s v w
  | a k t => exact aa j k t
  | b v w => exact ab j v w

lemma baseB (x : Pt) : P (.b 0 0) x := by
  cases x with
  | g s v w => exact bg s v w
  | a k t => exact ba k t
  | b v w => exact bb v w

lemma act_act_neg (s : Fin 11) (v w : Fin 5) (x : Pt) :
    act s v w (act (-s) (-v) (-w) x) = x := by
  rw [act_act, addneg11, addneg5, addneg5, act_zero]

/-- The magma satisfies Equation 677. -/
theorem e677 (y x : Pt) : P y x := by
  cases y with
  | g s v w =>
    have h := P_act s v w (baseG (act (-s) (-v) (-w) x))
    rw [act_act_neg] at h
    simpa only [act_g, addz11, addz5] using h
  | a j s =>
    have h := P_act s 0 0 (baseA j (act (-s) (-0) (-0) x))
    rw [act_act_neg] at h
    simpa only [act_a, addz11] using h
  | b v w =>
    have h := P_act 0 v w (baseB (act (-0) (-v) (-w) x))
    rw [act_act_neg] at h
    simpa only [act_b, addz5] using h

/- ### Conclusion -/

instance : Finite Pt := by
  let f : Pt → (Fin 11 × Fin 5 × Fin 5) ⊕ ((Fin 7 × Fin 11) ⊕ (Fin 5 × Fin 5)) := fun p =>
    match p with
    | .g s v w => Sum.inl (s, v, w)
    | .a j s => Sum.inr (Sum.inl (j, s))
    | .b v w => Sum.inr (Sum.inr (v, w))
  refine Finite.of_injective f ?_
  intro p q h
  cases p <;> cases q <;> simp_all [f]

/-- Equation 255 fails at `g 0 0 0`. -/
lemma not_e255 : ¬ (Pt.g 0 0 0 =
    op (op (op (Pt.g 0 0 0) (Pt.g 0 0 0)) (Pt.g 0 0 0)) (Pt.g 0 0 0)) := by
  decide +kernel

/-- Equation 677 does not imply Equation 255 for finite magmas. -/
theorem solution :
    ¬ (type_of% @EquationalTheories_677_255.Finite.Equation677_implies_Equation255) := by
  intro h
  exact not_e255 (h Pt ⟨op⟩ inferInstance (fun x y => Eq.symm (e677 y x)) (Pt.g 0 0 0))

end Swarm
