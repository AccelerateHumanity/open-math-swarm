import Mathlib

/-!
Monk algebras `E_n({2,3})`: a representation over 40 points (not a prime power), for `n = 5`.
Source of the question: arXiv:2501.07332, Problem 3.

Idea: in Comer's 4-colour representation over the field with 41 elements every required triangle
has at least two witnesses, so one point can be deleted.
-/

namespace Swarm

/-- The atoms of the relation algebra `E_n({2,3})`: `none` is the identity atom `1'`, and the
`n - 1` atoms `some i` are the diversity atoms ("colours"). For `n ≥ 1` there are `n` atoms. -/
abbrev Atom (n : ℕ) : Type := Option (Fin (n - 1))

/-- `Cycle a b c` says that the atom `c` lies below the relative product `a ; b` in `E_n({2,3})`.
If one of the three is the identity atom, the other two must be equal (all atoms are symmetric).
A triple of diversity atoms is forbidden exactly when it is a 1-cycle `aaa`. -/
def Cycle {n : ℕ} : Atom n → Atom n → Atom n → Prop
  | none, b, c => b = c
  | a, none, c => a = c
  | a, b, none => a = b
  | some a, some b, some c => ¬ (a = b ∧ b = c)

/-- Relative product in `E_n({2,3})`. The elements of the algebra are the sets of atoms, and
`X ; Y` is the join of all products of an atom of `X` with an atom of `Y`. -/
def relProd {n : ℕ} (X Y : Set (Atom n)) : Set (Atom n) :=
  {c | ∃ a ∈ X, ∃ b ∈ Y, Cycle a b c}

/-- `IsRepresentation n U h`: the map `h` is a representation of the relation algebra
`E_n({2,3})` over the set of points `U`, i.e. an embedding of `E_n({2,3})` into the algebra of
all binary relations on `U`. It is injective and preserves union, complement (relative to
`U × U`), the identity, converse (every element of `E_n({2,3})` is its own converse) and
relative product. -/
structure IsRepresentation (n : ℕ) (U : Type) (h : Set (Atom n) → SetRel U U) : Prop where
  injective : Function.Injective h
  map_union : ∀ X Y, h (X ∪ Y) = h X ∪ h Y
  map_compl : ∀ X, h Xᶜ = (h X)ᶜ
  map_identity : h {none} = {p | p.1 = p.2}
  map_converse : ∀ X, h X = (h X).inv
  map_relProd : ∀ X Y, h (relProd X Y) = (h X).comp (h Y)

/-- arXiv:2501.07332 (J. F. Alm, "Monk Algebras and Representability"), Problem 3:
"Are there any representations of `E_n({2,3})` for `n > 4` that are not finite field
representations? In particular, are there any representations over a number of points not equal
to a prime or prime power?" The statement below is the affirmative answer to the second
question: for some `n > 4` there is a representation over a finite set whose number of points is
not a prime power (`IsPrimePow` includes the primes). Such a representation is not over a finite
field, because every finite field has prime power order. -/
def Statement : Prop :=
  ∃ n : ℕ, 4 < n ∧ ∃ (U : Type) (_ : Fintype U) (h : Set (Atom n) → SetRel U U),
    IsRepresentation n U h ∧ ¬ IsPrimePow (Fintype.card U)

instance {n : ℕ} (a b c : Atom n) : Decidable (Cycle a b c) := by
  cases a <;> cases b <;> cases c <;> unfold Cycle <;> infer_instance

/-- Comer's colouring of the nonzero residues modulo 41: the colour of `d` is the coset of `d`
modulo the fourth powers, read off from `d ^ 10 ∈ {1, 9, 40, 32}`; `0` gets the identity atom. -/
def col (d : ZMod 41) : Atom 5 :=
  if d = 0 then none else
  if d ^ 10 = 1 then some (0 : Fin 4) else
  if d ^ 10 = 32 then some (1 : Fin 4) else
  if d ^ 10 = 40 then some (2 : Fin 4) else some (3 : Fin 4)

lemma col_eq_none : ∀ d, col d = none ↔ d = 0 := by decide +kernel

lemma col_neg : ∀ d, col (-d) = col d := by decide +kernel

lemma col_cycle : ∀ d z, Cycle (col z) (col (d - z)) (col d) := by decide +kernel

/-- Every required triangle has two different witnesses. -/
lemma col_two : ∀ (d : ZMod 41) (a b : Fin 4), Cycle (some a : Atom 5) (some b) (col d) →
    1 < (Finset.univ.filter fun z => col z = some a ∧ col (d - z) = some b).card := by
  decide +kernel

/-- The 40 points: all residues modulo 41 except `0`. -/
abbrev Pt : Type := {x : ZMod 41 // x ≠ 0}

lemma pt_surj : ∀ a : Atom 5, ∃ x y : Pt, col (x.1 - y.1) = a := by decide +kernel

/-- An edge `x y` of colour `c` has a witness for `(a, b)` exactly when `Cycle a b c`. -/
lemma cycle_iff (x y : Pt) (a b : Atom 5) :
    Cycle a b (col (x.1 - y.1)) ↔ ∃ z : Pt, col (x.1 - z.1) = a ∧ col (z.1 - y.1) = b := by
  constructor
  · intro h
    rcases a with _ | a
    · refine ⟨x, by rw [sub_self]; exact (col_eq_none 0).2 rfl, ?_⟩
      cases b <;> exact Eq.symm h
    rcases b with _ | b
    · exact ⟨y, Eq.symm h, by rw [sub_self]; exact (col_eq_none 0).2 rfl⟩
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 (col_two _ a b h)
    have key : ∀ w : ZMod 41, w ≠ x.1 → (col w = some a ∧ col (x.1 - y.1 - w) = some b) →
        ∃ z : Pt, col (x.1 - z.1) = some a ∧ col (z.1 - y.1) = some b := by
      intro w hw hc
      refine ⟨⟨x.1 - w, fun h0 => hw (sub_eq_zero.1 h0).symm⟩, ?_, ?_⟩
      · rw [sub_sub_cancel]; exact hc.1
      · rw [sub_right_comm]; exact hc.2
    by_cases hx : u = x.1
    · exact key v (fun h' => huv (hx.trans h'.symm)) (Finset.mem_filter.1 hv).2
    · exact key u hx (Finset.mem_filter.1 hu).2
  · rintro ⟨z, rfl, rfl⟩
    have := col_cycle (x.1 - y.1) (x.1 - z.1)
    rwa [sub_sub_sub_cancel_left] at this

/-- The representation: `X` goes to the set of pairs whose difference has its colour in `X`. -/
def rep (X : Set (Atom 5)) : SetRel Pt Pt := {p | col (p.1.1 - p.2.1) ∈ X}

lemma rep_isRepresentation : IsRepresentation 5 Pt rep where
  injective := by
    intro X Y h
    ext a
    obtain ⟨x, y, rfl⟩ := pt_surj a
    exact Set.ext_iff.1 h (x, y)
  map_union _ _ := rfl
  map_compl _ := rfl
  map_identity := by
    ext ⟨x, y⟩
    change col (x.1 - y.1) = none ↔ x = y
    rw [col_eq_none, sub_eq_zero, Subtype.ext_iff]
  map_converse X := by
    ext ⟨x, y⟩
    change col (x.1 - y.1) ∈ X ↔ col (y.1 - x.1) ∈ X
    rw [← col_neg (x.1 - y.1), neg_sub]
  map_relProd X Y := by
    ext ⟨x, y⟩
    change (∃ a ∈ X, ∃ b ∈ Y, Cycle a b (col (x.1 - y.1))) ↔
      ∃ z : Pt, col (x.1 - z.1) ∈ X ∧ col (z.1 - y.1) ∈ Y
    constructor
    · rintro ⟨a, ha, b, hb, h⟩
      obtain ⟨z, rfl, rfl⟩ := (cycle_iff x y a b).1 h
      exact ⟨z, ha, hb⟩
    · rintro ⟨z, ha, hb⟩
      exact ⟨_, ha, _, hb, (cycle_iff x y _ _).2 ⟨z, rfl, rfl⟩⟩

lemma card_pt : Fintype.card Pt = 40 := by decide +kernel

lemma not_isPrimePow_forty : ¬ IsPrimePow 40 := by
  intro h
  have h2 := (isPrimePow_iff_unique_prime_dvd.1 h).unique (y₁ := 2) (y₂ := 5)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  omega

theorem solution : Statement :=
  ⟨5, by norm_num, Pt, inferInstance, rep, rep_isRepresentation, by
    rw [card_pt]; exact not_isPrimePow_forty⟩

end Swarm
