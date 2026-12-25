import Mathlib

namespace Swarm

/-- Natural conjugacy `a ~n b` in a semigroup `S` (arXiv:2301.04252, equation (1.8)):
there are `g, h ∈ S¹` with `ag = gb`, `bh = ha`, `hag = b` and `gbh = a`.
Here `S¹` is `WithOne S`. If `S` already has an identity the paper takes `S¹ = S`; this makes no
difference, see `natConj_iff_of_identity` below. -/
def NatConj {S : Type*} [Semigroup S] (a b : S) : Prop :=
  ∃ g h : WithOne S, (a : WithOne S) * g = g * b ∧ (b : WithOne S) * h = h * a ∧
    h * a * g = b ∧ g * b * h = a

/-- The natural (Mitsch) partial order `a ≤ b` on a semigroup `S` (arXiv:2301.04252, Section 2.4):
there are `s, t ∈ S¹` with `sa = a = sb` and `at = a = bt`. -/
def MitschLE {S : Type*} [Semigroup S] (a b : S) : Prop :=
  ∃ s t : WithOne S, s * a = a ∧ s * b = a ∧ (a : WithOne S) * t = a ∧ (b : WithOne S) * t = a

/-- `S` is left stable: `a ∈ S¹ab` implies `ab ∈ S¹a`, for all `a, b ∈ S`. -/
def LeftStable (S : Type*) [Semigroup S] : Prop :=
  ∀ a b : S, (∃ x : WithOne S, (a : WithOne S) = x * (a * b)) →
    ∃ y : WithOne S, (a : WithOne S) * b = y * a

/-- `S` is right stable (the dual of left stable): `a ∈ baS¹` implies `ba ∈ aS¹`,
for all `a, b ∈ S`. -/
def RightStable (S : Type*) [Semigroup S] : Prop :=
  ∀ a b : S, (∃ x : WithOne S, (a : WithOne S) = b * a * x) →
    ∃ y : WithOne S, (b : WithOne S) * a = a * y

/-- `S` is stable: both left stable and right stable. Condition (1) of Theorem 2.16. -/
def Stable (S : Type*) [Semigroup S] : Prop := LeftStable S ∧ RightStable S

/-- The intersection of natural conjugacy and the natural partial order is the identity relation.
Condition (2) of Theorem 2.16. -/
def ConjInterOrderTrivial (S : Type*) [Semigroup S] : Prop :=
  ∀ a b : S, (NatConj a b ∧ MitschLE a b) ↔ a = b

/-- The bicyclic monoid, with the monoid presentation `⟨a, b | ab = 1⟩`
(`a` is `true`, `b` is `false`). -/
abbrev Bicyclic : Type :=
  PresentedMonoid (fun u v : FreeMonoid Bool =>
    u = FreeMonoid.of true * FreeMonoid.of false ∧ v = 1)

/-- `S` does not contain an isomorphic copy of the bicyclic monoid (as a subsemigroup): there is no
injective semigroup homomorphism from the bicyclic monoid to `S`. Condition (3) of Theorem 2.16. -/
def NoBicyclic (S : Type*) [Semigroup S] : Prop :=
  ¬ ∃ f : Bicyclic →ₙ* S, Function.Injective f

/-- Problem 7.18 of J. Araújo et al., "Conjugacy in Abstract Semigroups, Transformation and Diagram
Monoids, and Conjugacy Growth", arXiv:2301.04252: "Regarding Theorem 2.16, do either of the converse
implications (2) ⟹ (1) or (3) ⟹ (2) hold?" Here, for a semigroup `S`, (1) says that `S` is
stable, (2) that `~n ∩ ≤` is the identity relation, and (3) that `S` contains no isomorphic copy
of the bicyclic monoid. The statement is that at least one of the two converses holds for all
semigroups; its negation says that both converses fail. -/
def Statement : Prop :=
  (∀ (S : Type) [Semigroup S], ConjInterOrderTrivial S → Stable S) ∨
  (∀ (S : Type) [Semigroup S], NoBicyclic S → ConjInterOrderTrivial S)

/-! ### The convention for `S¹` does not matter -/

/-- Evaluation `S¹ → S` when `S` has an identity `e`. -/
def collapse {S : Type*} (e : S) : WithOne S → S := fun x => WithOne.recOneCoe e id x

theorem collapse_mul {S : Type*} [Semigroup S] (e : S) (he : ∀ x, e * x = x ∧ x * e = x)
    (x y : WithOne S) : collapse e (x * y) = collapse e x * collapse e y := by
  induction x using WithOne.cases_on with
  | one => rw [one_mul]; exact ((he _).1).symm
  | coe x =>
    induction y using WithOne.cases_on with
    | one => rw [mul_one]; exact ((he _).2).symm
    | coe y => rfl

theorem collapse_coe {S : Type*} (e x : S) : collapse e (x : WithOne S) = x := rfl

/-- If `S` has an identity, natural conjugacy may be computed with conjugators in `S`. -/
theorem natConj_iff_of_identity {S : Type*} [Semigroup S] (e : S)
    (he : ∀ x, e * x = x ∧ x * e = x) (a b : S) :
    NatConj a b ↔ ∃ g h : S, a * g = g * b ∧ b * h = h * a ∧ h * a * g = b ∧ g * b * h = a := by
  constructor
  · rintro ⟨g, h, h1, h2, h3, h4⟩
    refine ⟨collapse e g, collapse e h, ?_, ?_, ?_, ?_⟩
    · simpa only [collapse_mul e he, collapse_coe] using congrArg (collapse e) h1
    · simpa only [collapse_mul e he, collapse_coe] using congrArg (collapse e) h2
    · simpa only [collapse_mul e he, collapse_coe] using congrArg (collapse e) h3
    · simpa only [collapse_mul e he, collapse_coe] using congrArg (collapse e) h4
  · rintro ⟨g, h, h1, h2, h3, h4⟩
    exact ⟨g, h, by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3,
      by exact_mod_cast h4⟩

theorem natConj_refl {S : Type*} [Semigroup S] (a : S) : NatConj a a :=
  ⟨1, 1, by simp, by simp, by simp, by simp⟩

theorem mitschLE_refl {S : Type*} [Semigroup S] (a : S) : MitschLE a a :=
  ⟨1, 1, by simp, by simp, by simp, by simp⟩

/-! ### First example: injective, non-surjective maps `ℕ → ℕ` -/

/-- The semigroup of injective, non-surjective maps `ℕ → ℕ` under composition. -/
def Inj : Type := {f : ℕ → ℕ // Function.Injective f ∧ ¬ Function.Surjective f}

instance : Semigroup Inj where
  mul f g := ⟨f.1 ∘ g.1, f.2.1.comp g.2.1, fun h => f.2.2 h.of_comp⟩
  mul_assoc _ _ _ := rfl

theorem Inj.mul_val (f g : Inj) (n : ℕ) : (f * g).1 n = f.1 (g.1 n) := rfl

/-- In `Inj` the natural partial order is equality. -/
theorem Inj.eq_of_le {a b : Inj} (h : MitschLE a b) : a = b := by
  obtain ⟨_, t, -, -, h1, h2⟩ := h
  induction t using WithOne.cases_on with
  | one => rw [mul_one] at h2; exact (WithOne.coe_inj.1 h2).symm
  | coe t =>
    exfalso
    have h3 : a * t = a := by exact_mod_cast h1
    apply t.2.2
    intro n
    refine ⟨n, a.2.1 ?_⟩
    rw [← Inj.mul_val, h3]

theorem Inj.trivial : ConjInterOrderTrivial Inj := by
  intro a b
  constructor
  · exact fun h => Inj.eq_of_le h.2
  · rintro rfl
    exact ⟨natConj_refl _, mitschLE_refl _⟩

/-- `n ↦ 4n`. -/
def Inj.a : Inj := ⟨fun n => 4 * n, fun x y h => by simp only at h; omega, fun h => by
  obtain ⟨n, hn⟩ := h 1
  simp only at hn; omega⟩

/-- `n ↦ 2n`. -/
def Inj.s : Inj := ⟨fun n => 2 * n, fun x y h => by simp only at h; omega, fun h => by
  obtain ⟨n, hn⟩ := h 1
  simp only at hn; omega⟩

/-- `n ↦ n/2` if `4 ∣ n`, and `n ↦ 2n+1` otherwise. -/
def Inj.b : Inj := ⟨fun n => if n % 4 = 0 then n / 2 else 2 * n + 1,
  fun x y h => by simp only at h; split_ifs at h <;> omega, fun h => by
  obtain ⟨n, hn⟩ := h 1
  simp only at hn; split_ifs at hn <;> omega⟩

theorem Inj.not_stable : ¬ Stable Inj := by
  rintro ⟨-, h⟩
  have key : Inj.a = Inj.b * Inj.a * Inj.s := by
    apply Subtype.ext
    funext n
    change 4 * n = if (4 * (2 * n)) % 4 = 0 then (4 * (2 * n)) / 2 else 2 * (4 * (2 * n)) + 1
    split_ifs <;> omega
  obtain ⟨y, hy⟩ := h Inj.a Inj.b ⟨(Inj.s : WithOne Inj), by exact_mod_cast key⟩
  have hval : (Inj.b * Inj.a).1 1 = 2 := rfl
  induction y using WithOne.cases_on with
  | one =>
    rw [mul_one] at hy
    have h1 : Inj.b * Inj.a = Inj.a := by exact_mod_cast hy
    rw [h1] at hval
    change 4 * 1 = 2 at hval
    omega
  | coe y =>
    have h1 : Inj.b * Inj.a = Inj.a * y := by exact_mod_cast hy
    rw [h1] at hval
    change 4 * y.1 1 = 2 at hval
    omega

/-! ### Second example: `(ℕ → ℕ) × T` with `T` idempotent-free -/

/-- The set `T = {x₁, x₂, …} ∪ {y₁, y₂, …}`; `x n` and `y n` stand for `xₙ₊₁` and `yₙ₊₁`. -/
inductive T : Type
  | x : ℕ → T
  | y : ℕ → T

/-- The product `xᵢxⱼ = xᵢ₊ⱼ`, `xᵢyⱼ = yⱼ = yⱼxᵢ`, `yᵢyⱼ = yᵢ₊ⱼ` on `T`. -/
def T.mul : T → T → T
  | .x i, .x j => .x (i + j + 1)
  | .x _, .y j => .y j
  | .y i, .x _ => .y i
  | .y i, .y j => .y (i + j + 1)

instance : Semigroup T where
  mul := T.mul
  mul_assoc a b c := by
    change T.mul (T.mul a b) c = T.mul a (T.mul b c)
    cases a <;> cases b <;> cases c <;> simp only [T.mul] <;> congr 1 <;> omega

theorem T.no_idem (a : T) : a * a ≠ a := by
  intro h
  change T.mul a a = a at h
  cases a <;> simp only [T.mul, T.x.injEq, T.y.injEq] at h <;> omega

/-- The second example: the direct product of the monoid of all maps `ℕ → ℕ` with `T`. -/
abbrev P : Type := Function.End ℕ × T

theorem P.noBicyclic : NoBicyclic P := by
  rintro ⟨f, -⟩
  have h : f 1 * f 1 = f 1 := by rw [← map_mul, one_mul]
  exact T.no_idem _ (congrArg Prod.snd h)

/-- The predecessor map. -/
def pr : Function.End ℕ := fun n => n - 1
/-- The successor map. -/
def su : Function.End ℕ := fun n => n + 1

theorem pr_su : pr * su = 1 := by
  funext n
  change n + 1 - 1 = n
  omega

theorem su_pr : su * pr ≠ 1 := by
  intro h
  have := congrFun h 0
  change 0 - 1 + 1 = 0 at this
  omega

theorem su_pr_su : su * pr * su = su := by rw [mul_assoc, pr_su, mul_one]
theorem pr_su_pr : pr * (su * pr) = pr := by rw [← mul_assoc, pr_su, one_mul]
theorem su_pr_idem : su * pr * (su * pr) = su * pr := by rw [← mul_assoc, su_pr_su]

theorem P.not_trivial : ¬ ConjInterOrderTrivial P := by
  intro h
  have xy : T.x 0 * T.y 0 = T.y 0 := rfl
  have yx : T.y 0 * T.x 0 = T.y 0 := rfl
  let a : P := (su * pr, T.y 0)
  let b : P := (1, T.y 0)
  let g : P := (su, T.x 0)
  let k : P := (pr, T.x 0)
  let s : P := (su * pr, T.x 0)
  have e1 : a * g = g * b := Prod.ext (by simp [a, b, g, su_pr_su]) (by simp [a, b, g, xy, yx])
  have e2 : b * k = k * a := Prod.ext (by simp [a, b, k, pr_su_pr]) (by simp [a, b, k, xy, yx])
  have e3 : k * a * g = b :=
    Prod.ext (by simp [a, b, g, k, pr_su_pr, pr_su]) (by simp [a, b, g, k, xy, yx])
  have e4 : g * b * k = a := Prod.ext (by simp [a, b, g, k]) (by simp [a, b, g, k, xy, yx])
  have o1 : s * a = a := Prod.ext (by simp [a, s, su_pr_idem]) (by simp [a, s, xy])
  have o2 : s * b = a := Prod.ext (by simp [a, b, s]) (by simp [a, b, s, xy])
  have o3 : a * s = a := Prod.ext (by simp [a, s, su_pr_idem]) (by simp [a, s, yx])
  have o4 : b * s = a := Prod.ext (by simp [a, b, s]) (by simp [a, b, s, yx])
  have hab : a = b := (h a b).1
    ⟨⟨g, k, by exact_mod_cast e1, by exact_mod_cast e2, by exact_mod_cast e3,
      by exact_mod_cast e4⟩,
     ⟨s, s, by exact_mod_cast o1, by exact_mod_cast o2, by exact_mod_cast o3,
      by exact_mod_cast o4⟩⟩
  exact su_pr (congrArg Prod.fst hab)

/-- Both converse implications fail. -/
theorem solution : ¬ Statement := by
  rintro (h | h)
  · exact Inj.not_stable (h Inj Inj.trivial)
  · exact P.not_trivial (h P P.noBicyclic)

end Swarm
