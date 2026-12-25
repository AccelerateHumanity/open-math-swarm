import Mathlib

namespace Swarm

open scoped Classical in
/-- `|E(X, H ∖ X)|` for a finite set `X` of vertices of the Cayley graph of a marked group
`(H, s)`, `s : ι → H`: the number of edges `(x, x * s i)`, `i : ι`, with `x ∈ X` and
`x * s i ∉ X`. Edges are counted with the multiplicity of the generators. -/
noncomputable def boundary {H ι : Type} [Group H] [Fintype ι] (s : ι → H) (X : Finset H) : ℕ :=
  ((X ×ˢ (Finset.univ : Finset ι)).filter fun p => p.1 * s p.2 ∉ X).card

/-- The Cheeger constant `φ(H, s) = inf |E(X, H ∖ X)| / (k |X|)`, the infimum being over all
nonempty finite `X ⊆ H`, where `k = |ι|` is the size of the generating tuple `s : ι → H`. -/
noncomputable def cheeger {H ι : Type} [Group H] [Fintype ι] (s : ι → H) : ℝ :=
  ⨅ X : {X : Finset H // X.Nonempty}, (boundary s X.1 : ℝ) / (Fintype.card ι * X.1.card)

/-- Amenability (von Neumann): there is a finitely additive, left-invariant probability
measure defined on all subsets of the group. -/
def Amenable (H : Type) [Group H] : Prop :=
  ∃ μ : Set H → ℝ, (∀ A, 0 ≤ μ A) ∧ μ Set.univ = 1 ∧
    (∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B) ∧
    ∀ (g : H) (A : Set H), μ ((fun x => g * x) '' A) = μ A

/-- Conjecture 6.2 exactly as printed, `φ(G, S) < φ(G/N, S')` iff `N` is nonamenable.
`S` is a finite symmetric generating set of `G`, `N` a finitely generated normal subgroup, and
`S'` is the projection of `S` to `G/N`, a tuple indexed by `S` (as always for marked groups). -/
def PrintedConjecture : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G), (∀ s ∈ S, s⁻¹ ∈ S) →
    Subgroup.closure (S : Set G) = ⊤ → ∀ (N : Subgroup G) [N.Normal], N.FG →
      (cheeger (fun s : S => (s : G)) < cheeger (fun s : S => ((s : G) : G ⧸ N)) ↔
        ¬ Amenable N)

/-- Conjecture 6.2 with the inequality in the direction the authors intend (they say that the
Cheeger constant is increasing, `φ(G/N, S') ≤ φ(G, S)`, and ask whether it is sharply
increasing): `φ(G/N, S') < φ(G, S)` iff `N` is nonamenable. -/
def IntendedConjecture : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G), (∀ s ∈ S, s⁻¹ ∈ S) →
    Subgroup.closure (S : Set G) = ⊤ → ∀ (N : Subgroup G) [N.Normal], N.FG →
      (cheeger (fun s : S => ((s : G) : G ⧸ N)) < cheeger (fun s : S => (s : G)) ↔
        ¬ Amenable N)

/-- Kassabov and Pak, "Monotone parameters on Cayley graphs of finitely generated groups"
(arXiv:2404.10870), Conjecture 6.2: for `G = ⟨S⟩` and a finitely generated normal subgroup `N`,
the Cheeger constants of `(G, S)` and `(G/N, S')` satisfy a strict inequality if and only if `N`
is nonamenable. The inequality sign is printed in the direction opposite to the one meant, so the
statement is taken in the weakest form: at least one of the two readings holds. Its negation says
that both readings are false. -/
def Statement : Prop := PrintedConjecture ∨ IntendedConjecture

/-! ### Words in the free group of rank two -/

/-- The free group of rank two, on `true` and `false`. -/
abbrev F := FreeGroup Bool

/-- The letter `p.1 ^ ±1`. -/
def letter (p : Bool × Bool) : F := FreeGroup.mk [p]

lemma toWord_letter_mul (p : Bool × Bool) (y : F) :
    (letter p * y).toWord =
      if y.toWord.head? = some (p.1, !p.2) then y.toWord.tail else p :: y.toWord := by
  have h : letter p * y = FreeGroup.mk (p :: y.toWord) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := y)]
    simp [letter, FreeGroup.mul_mk]
  rw [h, FreeGroup.toWord_mk, FreeGroup.reduce.cons, FreeGroup.reduce_toWord]
  rcases y.toWord with _ | ⟨q, l⟩
  · simp
  · obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> simp

/-- The reduced word of `y` starts with the letter `p`. -/
def Starts (y : F) (p : Bool × Bool) : Prop := y.toWord.head? = some p

lemma starts_mul (p : Bool × Bool) (y : F) :
    Starts (letter p * y) p ↔ ¬ Starts y (p.1, !p.2) := by
  unfold Starts
  constructor
  · intro h1 h2
    have e1 := toWord_letter_mul p y
    rw [ite_eq_left h2] at e1
    have hy : letter (p.1, !p.2) * (letter p * y) = y := by
      rw [← mul_assoc]
      have : letter (p.1, !p.2) * letter p = 1 := by
        obtain ⟨p1, p2⟩ := p
        cases p1 <;> cases p2 <;> decide
      rw [this, one_mul]
    have e2 := toWord_letter_mul (p.1, !p.2) (letter p * y)
    rw [hy, ite_eq_left (by simpa using h1)] at e2
    have l1 := congrArg List.length e1
    have l2 := congrArg List.length e2
    have : y.toWord ≠ [] := by intro h; simp [h] at h2
    have := List.length_pos_iff.mpr this
    simp only [List.length_tail] at l1 l2
    omega
  · intro h
    rw [toWord_letter_mul, ite_eq_right h]
    rfl

/-- Minus the exponent of the initial power of `true`. -/
def run : List (Bool × Bool) → ℤ
  | [] => 0
  | (true, true) :: l => run l - 1
  | (true, false) :: l => run l + 1
  | (false, _) :: _ => 0

lemma run_mul (y : F) : run (letter (true, false) * y).toWord = run y.toWord + 1 := by
  rw [toWord_letter_mul]
  split_ifs with h
  · rcases hw : y.toWord with _ | ⟨q, l⟩
    · simp [hw] at h
    · simp only [hw, List.head?_cons, Option.some.injEq] at h
      subst h
      simp [run]
  · simp [run]

lemma run_of_starts {y : F} {e : Bool} (h : Starts y (false, e)) : run y.toWord = 0 := by
  unfold Starts at h
  rcases hw : y.toWord with _ | ⟨q, l⟩
  · simp [run]
  · simp only [hw, List.head?_cons, Option.some.injEq] at h
    subst h
    simp [run]

/-! ### The free group of rank two is not amenable -/

lemma not_amenable_F : ¬ Amenable F := by
  rintro ⟨μ, h0, h1, hadd, hinv⟩
  have mono : ∀ A B : Set F, A ⊆ B → μ A ≤ μ B := by
    intro A B h
    have := hadd A (B \ A) Set.disjoint_sdiff_right
    rw [Set.union_sdiff_cancel h] at this
    linarith [h0 (B \ A)]
  let W : Bool × Bool → Set F := fun p => {y | Starts y p}
  have key : ∀ p : Bool × Bool, 1 ≤ μ (W p) + μ (W (p.1, !p.2)) := by
    intro p
    have e1 := hadd (W (p.1, !p.2)) (W (p.1, !p.2))ᶜ disjoint_compl_right
    rw [Set.union_compl_self, h1] at e1
    have e2 : μ (W (p.1, !p.2))ᶜ ≤ μ (W p) := by
      rw [← hinv (letter p)]
      apply mono
      rintro _ ⟨y, hy, rfl⟩
      exact (starts_mul p y).2 hy
    linarith
  have dis : ∀ p q : Bool × Bool, p ≠ q → Disjoint (W p) (W q) := by
    intro p q hpq
    rw [Set.disjoint_left]
    intro y hy hy'
    apply hpq
    have hy1 : y.toWord.head? = some p := hy
    have hy2 : y.toWord.head? = some q := hy'
    rw [hy1] at hy2
    exact Option.some.inj hy2
  have k1 := key (true, true)
  have k2 := key (false, true)
  simp only [Bool.not_true] at k1 k2
  have d1 := hadd _ _ (dis (true, true) (true, false) (by decide))
  have d2 := hadd _ _ (dis (false, true) (false, false) (by decide))
  have d3 := hadd (W (true, true) ∪ W (true, false)) (W (false, true) ∪ W (false, false)) (by
    rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    exact ⟨⟨dis _ _ (by decide), dis _ _ (by decide)⟩, dis _ _ (by decide), dis _ _ (by decide)⟩)
  have := mono _ _ (Set.subset_univ
    ((W (true, true) ∪ W (true, false)) ∪ (W (false, true) ∪ W (false, false))))
  linarith

lemma Amenable.of_equiv {H K : Type} [Group H] [Group K] (e : H ≃* K) (h : Amenable H) :
    Amenable K := by
  obtain ⟨μ, h0, h1, hadd, hinv⟩ := h
  refine ⟨fun A => μ (e ⁻¹' A), fun A => h0 _, by simpa using h1, ?_, ?_⟩
  · intro A B hAB
    simpa using hadd _ _ (hAB.preimage e)
  · intro g A
    have : e ⁻¹' ((fun x => g * x) '' A) = (fun x => e.symm g * x) '' (e ⁻¹' A) := by
      ext x
      constructor
      · rintro ⟨y, hy, hyx⟩
        refine ⟨e.symm y, by simpa using hy, ?_⟩
        apply e.injective
        simpa using hyx
      · rintro ⟨y, hy, rfl⟩
        exact ⟨e y, hy, by simp⟩
    simp only [this, hinv]

/-! ### The generators -/

/-- Index set of the eight generators. -/
abbrev I := Fin 4 × Bool

/-- The generator `a` (or `c`). -/
def a : F := letter (true, true)
/-- The generator `b` (or `d`). -/
def b : F := letter (false, true)

/-- `a, a², b, ab` in the quotient. -/
def baseQ : Fin 4 → F := ![a, a ^ 2, b, a * b]
/-- `1, c, 1, d`, the second coordinates. -/
def baseN : Fin 4 → F := ![1, a, 1, b]

/-- The eight generators `a^±1, a^±2, b^±1, (ab)^±1` of the quotient. -/
def genQ (p : I) : F := if p.2 then baseQ p.1 else (baseQ p.1)⁻¹
/-- The second coordinates of the eight generators. -/
def genN (p : I) : F := if p.2 then baseN p.1 else (baseN p.1)⁻¹
/-- The eight generators `(a,1), (a²,c), (b,1), (ab,d)` and inverses of `F × F`. -/
def gen (p : I) : F × F := (genQ p, genN p)

lemma genQ_injective : Function.Injective genQ := by decide

lemma gen_injective : Function.Injective gen := fun p q h =>
  genQ_injective (congrArg Prod.fst h)

/-! ### Lower bound: a flow -/

lemma letter_inv_a : a⁻¹ = letter (true, false) := by decide
lemma letter_inv_b : b⁻¹ = letter (false, false) := by decide

/-- Position of `x` in its coset `x⟨a⟩`. -/
def pos (x : F) : ℤ := run (x⁻¹).toWord
/-- `x` ends with `b⁻¹`. -/
def P (x : F) : Prop := Starts x⁻¹ (false, true)
/-- `x` ends with `b`. -/
def Q (x : F) : Prop := Starts x⁻¹ (false, false)

lemma pos_mul_a (x : F) : pos (x * a) = pos x + 1 := by
  unfold pos
  rw [mul_inv_rev, letter_inv_a, run_mul]

lemma Q_mul_b (x : F) : Q (x * b) ↔ ¬ P x := by
  unfold P Q
  rw [mul_inv_rev, letter_inv_b, starts_mul]
  rfl

lemma P_pos {x : F} (h : P x) : pos x = 0 := run_of_starts h
lemma Q_pos {x : F} (h : Q x) : pos x = 0 := run_of_starts h
lemma not_P_and_Q {x : F} (h : P x) : ¬ Q x := by
  intro h'
  unfold P Q Starts at *
  rw [h] at h'
  simp at h'

open scoped Classical in
/-- The flow along the edge from `x` with label `p`. -/
noncomputable def flow (x : F) : I → ℤ
  | (0, true) => if 0 ≤ pos x then 1 else -1
  | (0, false) => if 0 ≤ pos x - 1 then -1 else 1
  | (1, true) => if -1 ≤ pos x then 1 else -1
  | (1, false) => if -1 ≤ pos x - 2 then -1 else 1
  | (2, true) => if P x then -1 else 1
  | (2, false) => if Q x then -1 else 1
  | (3, true) => if P (x * a) then -1 else 1
  | (3, false) => if Q x then -1 else 1

lemma flow_le (x : F) (p : I) : flow x p ≤ 1 := by
  obtain ⟨k, e⟩ := p
  fin_cases k <;> cases e <;> simp only [flow] <;> split_ifs <;> norm_num

lemma flow_div (x : F) : 4 ≤ ∑ p : I, flow x p := by
  have h1 := pos_mul_a x
  have hP := @P_pos x
  have hQ := @Q_pos x
  have hPQ := @not_P_and_Q x
  have hP' := @P_pos (x * a)
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four, Fintype.sum_bool, flow]
  by_cases p1 : P x <;> by_cases p2 : Q x <;> by_cases p3 : P (x * a) <;>
    simp only [p1, p2, p3, ite_true, ite_false, forall_const, not_true, not_false_iff] at * <;>
    split_ifs <;> omega

/-- The label of the reversed edge. -/
def rev (p : I) : I := (p.1, !p.2)

lemma flow_rev_true (x : F) (k : Fin 4) :
    flow (x * genQ (k, true)) (k, false) = - flow x (k, true) := by
  have h1 := pos_mul_a x
  have h2 := pos_mul_a (x * a)
  fin_cases k
  · simp only [genQ, baseQ, flow]
    simp [h1]
    split_ifs <;> simp
  · simp only [genQ, baseQ, flow]
    simp [pow_two, ← mul_assoc, h1, h2]
    split_ifs <;> first | rfl | omega
  · simp only [genQ, baseQ, flow]
    by_cases h : P x <;> simp [Q_mul_b, h]
  · simp only [genQ, baseQ, flow]
    by_cases h : P (x * a) <;> simp [← mul_assoc, Q_mul_b, h]

lemma genQ_rev (p : I) : genQ (rev p) = (genQ p)⁻¹ := by
  obtain ⟨k, e⟩ := p
  cases e <;> simp [genQ, rev]

lemma flow_rev (x : F) (p : I) : flow (x * genQ p) (rev p) = - flow x p := by
  obtain ⟨k, e⟩ := p
  cases e
  · have := flow_rev_true (x * genQ (k, false)) k
    have h : genQ (k, false) = (genQ (k, true))⁻¹ := genQ_rev (k, true)
    rw [h, inv_mul_cancel_right] at this
    rw [h]
    change flow _ (k, true) = _
    rw [this, neg_neg]
  · exact flow_rev_true x k

lemma four_mul_card_le {H : Type} [Group H] (π : H →* F) (s : I → H)
    (hs : ∀ p, π (s p) = genQ p) (hr : ∀ p, s (rev p) = (s p)⁻¹) (X : Finset H) :
    4 * X.card ≤ boundary s X := by
  classical
  let f : H × I → ℤ := fun q => flow (π q.1) q.2
  have e1 : (4 * X.card : ℤ) ≤ ∑ q ∈ X ×ˢ (Finset.univ : Finset I), f q := by
    rw [Finset.sum_product]
    calc (4 * X.card : ℤ) = ∑ _x ∈ X, (4 : ℤ) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun x _ => flow_div (π x)
  have e2 := Finset.sum_filter_add_sum_filter_not (X ×ˢ (Finset.univ : Finset I))
    (fun q => q.1 * s q.2 ∉ X) f
  have e3 : ∑ q ∈ (X ×ˢ (Finset.univ : Finset I)).filter (fun q => ¬ q.1 * s q.2 ∉ X), f q = 0 := by
    apply Finset.sum_involution (fun q _ => (q.1 * s q.2, rev q.2))
    · intro q _
      simp only [f, map_mul, hs, flow_rev]
      ring
    · intro q _ _ h
      have := congrArg (fun z : H × I => z.2.2) h
      simp [rev] at this
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, not_not] at hq ⊢
      rw [hr, mul_inv_cancel_right]
      exact ⟨hq.2, hq.1⟩
    · intro q _
      have h : rev (rev q.2) = q.2 := by simp [rev]
      simp only [hr, h, mul_inv_cancel_right]
  have e4 : ∑ q ∈ (X ×ˢ (Finset.univ : Finset I)).filter (fun q => q.1 * s q.2 ∉ X), f q
      ≤ boundary s X := by
    unfold boundary
    calc _ ≤ ∑ q ∈ (X ×ˢ (Finset.univ : Finset I)).filter (fun q => q.1 * s q.2 ∉ X), (1 : ℤ) :=
          Finset.sum_le_sum fun q _ => flow_le _ _
      _ = _ := by simp
  have : (4 * X.card : ℤ) ≤ boundary s X := by linarith
  exact_mod_cast this

lemma half_le_cheeger {H : Type} [Group H] (π : H →* F) (s : I → H)
    (hs : ∀ p, π (s p) = genQ p) (hr : ∀ p, s (rev p) = (s p)⁻¹) : 1 / 2 ≤ cheeger s := by
  have : Nonempty {X : Finset H // X.Nonempty} := ⟨⟨{1}, by simp⟩⟩
  apply le_ciInf
  rintro ⟨X, hX⟩
  have h : (4 * X.card : ℝ) ≤ boundary s X := by exact_mod_cast four_mul_card_le π s hs hr X
  have hc : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hI : (Fintype.card I : ℝ) = 8 := by simp [I]
  simp only [hI]
  rw [le_div_iff₀ (by positivity)]
  linarith

/-! ### Upper bound: boxes -/

lemma cheeger_le {H ι : Type} [Group H] [Fintype ι] (s : ι → H) (X : Finset H)
    (hX : X.Nonempty) : cheeger s ≤ (boundary s X : ℝ) / (Fintype.card ι * X.card) := by
  apply ciInf_le (f := fun X : {X : Finset H // X.Nonempty} =>
    (boundary s X.1 : ℝ) / (Fintype.card ι * X.1.card)) _ ⟨X, hX⟩
  exact ⟨0, by rintro _ ⟨Y, rfl⟩; positivity⟩

open scoped Classical in
lemma boundary_eq_sum {H ι : Type} [Group H] [Fintype ι] (s : ι → H) (X : Finset H) :
    boundary s X = ∑ i : ι, (X.filter fun x => x * s i ∉ X).card := by
  unfold boundary
  rw [Finset.card_filter, Finset.sum_product_right]
  simp only [Finset.card_filter]

open scoped Classical in
lemma cheeger_le_half {H : Type} [Group H] (s : I → H) (C : ℕ)
    (h : ∀ n : ℕ, 0 < n → ∃ X : Finset H, X.Nonempty ∧ ∀ (k : Fin 4) (e : Bool), k < 2 →
      ∃ E : Finset H, n * E.card ≤ C * X.card ∧ ∀ x ∈ X, x * s (k, e) ∉ X → x ∈ E) : cheeger s ≤ 1 / 2 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (C / ε)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  obtain ⟨X, hX, hb⟩ := h n (by exact_mod_cast hn0)
  refine (cheeger_le s X hX).trans ?_
  have hc : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hI : (Fintype.card I : ℝ) = 8 := by simp [I]
  have small : ∀ (k : Fin 4) (e : Bool), k < 2 →
      ((X.filter fun x => x * s (k, e) ∉ X).card : ℝ) ≤ ε * X.card := by
    intro k e hk
    have h1 : (n : ℝ) * (X.filter fun x => x * s (k, e) ∉ X).card ≤ C * X.card := by
      obtain ⟨E, hE, hE'⟩ := hb k e hk
      have hs : (X.filter fun x => x * s (k, e) ∉ X).card ≤ E.card :=
        Finset.card_le_card fun x hx => hE' x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2
      exact_mod_cast (Nat.mul_le_mul_left n hs).trans hE
    have h2 : (C : ℝ) ≤ n * ε := by
      rw [div_lt_iff₀ hε] at hn
      exact hn.le
    have h3 : (n : ℝ) * (X.filter fun x => x * s (k, e) ∉ X).card ≤ n * (ε * X.card) := by
      calc _ ≤ _ := h1
        _ ≤ (n * ε) * X.card := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left h3 hn0
  have big : ∀ p : I, ((X.filter fun x => x * s p ∉ X).card : ℝ) ≤ X.card := by
    intro p
    exact_mod_cast Finset.card_filter_le _ _
  rw [hI, div_le_iff₀ (by positivity), boundary_eq_sum, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four, Fintype.sum_bool]
  push_cast
  have := small 0 true (by decide)
  have := small 0 false (by decide)
  have := small 1 true (by decide)
  have := small 1 false (by decide)
  have := big (2, true)
  have := big (2, false)
  have := big (3, true)
  have := big (3, false)
  nlinarith

lemma zpow_a_injective : Function.Injective fun n : ℤ => a ^ n := by
  apply injective_zpow_iff_not_isOfFinOrder.2
  intro h
  exact FreeGroup.of_ne_one true ((isOfFinOrder_iff_eq_one _).1 h)

/-- The exponents of `a` in the first two generators. -/
def expQ (k : Fin 4) (e : Bool) : ℤ := (if k = 0 then 1 else 2) * (if e then 1 else -1)
/-- The exponents of `c` in the first two generators. -/
def expN (k : Fin 4) (e : Bool) : ℤ := (if k = 0 then 0 else 1) * (if e then 1 else -1)

lemma genQ_eq (k : Fin 4) (e : Bool) (hk : k < 2) : genQ (k, e) = a ^ expQ k e := by
  fin_cases k <;> cases e <;> first | (exfalso; revert hk; decide) | decide

lemma genN_eq (k : Fin 4) (e : Bool) (hk : k < 2) : genN (k, e) = a ^ expN k e := by
  fin_cases k <;> cases e <;> first | (exfalso; revert hk; decide) | decide

lemma expQ_bd (k : Fin 4) (e : Bool) : -2 ≤ expQ k e ∧ expQ k e ≤ 2 := by
  unfold expQ; split_ifs <;> norm_num
lemma expN_bd (k : Fin 4) (e : Bool) : -1 ≤ expN k e ∧ expN k e ≤ 1 := by
  unfold expN; split_ifs <;> norm_num

lemma cheeger_genQ_le : cheeger genQ ≤ 1 / 2 := by
  classical
  apply cheeger_le_half genQ 4
  intro n hn
  have hcard : ((Finset.Ico (0 : ℤ) n).image fun i => a ^ i).card = n := by
    rw [Finset.card_image_of_injective _ zpow_a_injective]; simp
  refine ⟨(Finset.Ico (0 : ℤ) n).image fun i => a ^ i, ?_, ?_⟩
  · rw [← Finset.card_pos, hcard]; exact hn
  · intro k e hk
    refine ⟨({0, 1, (n : ℤ) - 2, (n : ℤ) - 1} : Finset ℤ).image fun i => a ^ i, ?_, ?_⟩
    · rw [hcard, mul_comm]
      exact Nat.mul_le_mul_right _ (Finset.card_image_le.trans Finset.card_le_four)
    intro x hx1 hx2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx1
    have hb := expQ_bd k e
    rw [genQ_eq k e hk, ← zpow_add] at hx2
    have h3 : i + expQ k e ∉ Finset.Ico (0 : ℤ) n := fun h =>
      hx2 (Finset.mem_image_of_mem (fun i : ℤ => a ^ i) h)
    apply Finset.mem_image_of_mem (fun i : ℤ => a ^ i)
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton] at *
    omega

lemma cheeger_gen_le : cheeger gen ≤ 1 / 2 := by
  classical
  apply cheeger_le_half gen 6
  intro n hn
  let θ : ℤ × ℤ → F × F := fun q => (a ^ q.1, a ^ q.2)
  have hθ : Function.Injective θ := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have h1 := zpow_a_injective (congrArg Prod.fst h)
    have h2 := zpow_a_injective (congrArg Prod.snd h)
    simp only at h1 h2
    rw [h1, h2]
  let J := Finset.Ico (0 : ℤ) n
  have hJ : J.card = n := by simp [J]
  have hcard : ((J ×ˢ J).image θ).card = n * n := by
    rw [Finset.card_image_of_injective _ hθ, Finset.card_product, hJ]
  refine ⟨(J ×ˢ J).image θ, ?_, ?_⟩
  · rw [← Finset.card_pos, hcard]; positivity
  · intro k e hk
    refine ⟨(((({0, 1, (n : ℤ) - 2, (n : ℤ) - 1} : Finset ℤ) ×ˢ J) ∪
      (J ×ˢ ({0, (n : ℤ) - 1} : Finset ℤ))).image θ), ?_, ?_⟩
    · have hle := (Finset.card_image_le (f := θ)
        (s := (({0, 1, (n : ℤ) - 2, (n : ℤ) - 1} : Finset ℤ) ×ˢ J) ∪
        (J ×ˢ ({0, (n : ℤ) - 1} : Finset ℤ)))).trans (Finset.card_union_le _ _)
      rw [Finset.card_product, Finset.card_product, hJ] at hle
      have h4 : ({0, 1, (n : ℤ) - 2, (n : ℤ) - 1} : Finset ℤ).card ≤ 4 := Finset.card_le_four
      have h2 : ({0, (n : ℤ) - 1} : Finset ℤ).card ≤ 2 := Finset.card_le_two
      have h6 := hle.trans (Nat.add_le_add (Nat.mul_le_mul_right n h4) (Nat.mul_le_mul_left n h2))
      rw [hcard]
      calc _ ≤ n * (4 * n + n * 2) := Nat.mul_le_mul_left _ h6
        _ = _ := by ring
    · intro x hx1 hx2
      obtain ⟨⟨i, j⟩, hi, rfl⟩ := Finset.mem_image.1 hx1
      have hb := expQ_bd k e
      have hb' := expN_bd k e
      have hm : θ (i, j) * gen (k, e) = θ (i + expQ k e, j + expN k e) := by
        simp only [θ, gen, genQ_eq k e hk, genN_eq k e hk, Prod.mk_mul_mk, zpow_add]
      rw [hm] at hx2
      have h3 : (i + expQ k e, j + expN k e) ∉ J ×ˢ J := fun h =>
        hx2 (Finset.mem_image_of_mem θ h)
      apply Finset.mem_image_of_mem θ
      clear hx2 hx1 hm hcard hθ hJ
      simp only [J, Finset.mem_union, Finset.mem_product, Finset.mem_Ico, Finset.mem_insert,
        Finset.mem_singleton] at *
      omega

/-! ### Reindexing, and the final argument -/

lemma cheeger_comp_equiv {H ι κ : Type} [Group H] [Fintype ι] [Fintype κ] (e : κ ≃ ι)
    (s : ι → H) : cheeger (fun j => s (e j)) = cheeger s := by
  classical
  unfold cheeger
  congr 1
  ext X
  rw [Fintype.card_congr e, boundary_eq_sum, boundary_eq_sum,
    ← e.sum_comp (fun i => (X.1.filter fun x => x * s i ∉ X.1).card)]

lemma cheeger_mulEquiv_le {H K ι : Type} [Group H] [Group K] [Fintype ι] (φ : H ≃* K)
    (s : ι → H) : cheeger s ≤ cheeger (fun i => φ (s i)) := by
  classical
  have : Nonempty {X : Finset K // X.Nonempty} := ⟨⟨{1}, by simp⟩⟩
  apply le_ciInf
  rintro ⟨X, hX⟩
  have hc : (X.map φ.symm.toEquiv.toEmbedding).card = X.card := Finset.card_map _
  have hm : ∀ x : H, x ∈ X.map φ.symm.toEquiv.toEmbedding ↔ φ x ∈ X := by
    intro x
    simp only [Finset.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro h
      exact ⟨φ x, h, by simp⟩
  have hb : boundary s (X.map φ.symm.toEquiv.toEmbedding) = boundary (fun i => φ (s i)) X := by
    rw [boundary_eq_sum, boundary_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.card_bij (fun x _ => φ x) ?_ (fun _ _ _ _ h => φ.injective h) ?_
    · intro x hx
      simpa only [Finset.mem_filter, hm, map_mul] using hx
    · intro y hy
      refine ⟨φ.symm y, ?_, by simp⟩
      simpa only [Finset.mem_filter, hm, map_mul, MulEquiv.apply_symm_apply] using hy
  have := cheeger_le s (X.map φ.symm.toEquiv.toEmbedding) (by simpa using hX)
  rwa [hb, hc] at this

/-- The generating set, eight distinct elements of `F × F`. -/
def S : Finset (F × F) := Finset.univ.image gen

/-- The normal subgroup `1 × F`. -/
def N : Subgroup (F × F) := (MonoidHom.fst F F).ker

instance : N.Normal := by unfold N; infer_instance

lemma gen_rev (p : I) : gen (rev p) = (gen p)⁻¹ := by
  obtain ⟨k, e⟩ := p
  cases e <;> simp [gen, genQ, genN, rev]

lemma S_symm : ∀ s ∈ S, s⁻¹ ∈ S := by
  intro s hs
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hs
  rw [← gen_rev]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma closure_letters : Subgroup.closure ({a, b} : Set F) = ⊤ := by
  rw [← FreeGroup.closure_range_of Bool]
  congr 1
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Bool.exists_bool]
  constructor
  · rintro (h | h)
    · exact Or.inr h.symm
    · exact Or.inl h.symm
  · rintro (h | h)
    · exact Or.inr h.symm
    · exact Or.inl h.symm

lemma S_gen : Subgroup.closure (S : Set (F × F)) = ⊤ := by
  set K := Subgroup.closure (S : Set (F × F)) with hK
  have hg : ∀ p, gen p ∈ K := fun p =>
    Subgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ p)))
  have h1 : (a, (1 : F)) ∈ K := hg (0, true)
  have h2 : (a ^ 2, a) ∈ K := hg (1, true)
  have h3 : (b, (1 : F)) ∈ K := hg (2, true)
  have h4 : (a * b, b) ∈ K := hg (3, true)
  have h5 : ((1 : F), a) ∈ K := by
    have := K.mul_mem (K.inv_mem (K.pow_mem h1 2)) h2
    simpa using this
  have h6 : ((1 : F), b) ∈ K := by
    have := K.mul_mem (K.inv_mem (K.mul_mem h1 h3)) h4
    simpa using this
  have l : ∀ x : F, (x, (1 : F)) ∈ K := by
    have : (⊤ : Subgroup F) ≤ K.comap (MonoidHom.inl F F) := by
      rw [← closure_letters, Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact h1
      · exact h3
    exact fun x => this (Subgroup.mem_top x)
  have r : ∀ x : F, ((1 : F), x) ∈ K := by
    have : (⊤ : Subgroup F) ≤ K.comap (MonoidHom.inr F F) := by
      rw [← closure_letters, Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact h5
      · exact h6
    exact fun x => this (Subgroup.mem_top x)
  rw [eq_top_iff]
  rintro ⟨x, y⟩ -
  have := K.mul_mem (l x) (r y)
  simpa using this

/-- `N` is a free group of rank two. -/
def equivN : N ≃* F where
  toFun x := x.1.2
  invFun y := ⟨(1, y), MonoidHom.mem_ker.2 rfl⟩
  left_inv x := by
    obtain ⟨⟨u, v⟩, h⟩ := x
    have : u = 1 := h
    subst this
    rfl
  right_inv y := rfl
  map_mul' x y := rfl

lemma N_fg : N.FG := by
  rw [← Group.fg_iff_subgroup_fg]
  exact Group.fg_of_surjective (f := equivN.symm.toMonoidHom) equivN.symm.surjective

lemma not_amenable_N : ¬ Amenable N := fun h => not_amenable_F (h.of_equiv equivN)

/-- The generating set is indexed by `I`. -/
noncomputable def equivS : I ≃ S :=
  Equiv.ofBijective (fun p => ⟨gen p, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩) (by
    constructor
    · intro p q h
      exact gen_injective (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨p, rfl⟩)

lemma cheeger_G : cheeger (fun s : S => (s : F × F)) = 1 / 2 := by
  rw [← cheeger_comp_equiv equivS]
  change cheeger gen = 1 / 2
  exact le_antisymm cheeger_gen_le
    (half_le_cheeger (MonoidHom.fst F F) gen (fun _ => rfl) gen_rev)

/-- The quotient by `N` is the first factor. -/
noncomputable def equivQ : (F × F) ⧸ N ≃* F :=
  QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.fst F F) Prod.fst_surjective

lemma cheeger_Q : cheeger (fun s : S => ((s : F × F) : (F × F) ⧸ N)) = 1 / 2 := by
  rw [← cheeger_comp_equiv equivS]
  change cheeger (fun p => ((gen p : F × F) : (F × F) ⧸ N)) = 1 / 2
  have h : ∀ p, equivQ ((gen p : F × F) : (F × F) ⧸ N) = genQ p := fun _ => rfl
  apply le_antisymm
  · refine (cheeger_mulEquiv_le equivQ _).trans ?_
    simp only [h]
    exact cheeger_genQ_le
  · refine half_le_cheeger equivQ.toMonoidHom _ h ?_
    intro p
    rw [gen_rev]
    rfl

/-- Both readings of the conjecture fail for `G = F₂ × F₂`, `N = 1 × F₂` and
`S = {(a,1), (a²,c), (b,1), (ab,d)}^±1`: both Cheeger constants equal `1/2`. The projections of the
eight elements of `S` to `G/N` are again distinct and nontrivial, so the example does not depend on
how repeated generators or loops in the quotient are treated. -/
theorem solution : ¬ Statement := by
  rintro (h | h)
  · have := (h (F × F) S S_symm S_gen N N_fg).2 not_amenable_N
    rw [cheeger_G, cheeger_Q] at this
    exact lt_irrefl _ this
  · have := (h (F × F) S S_symm S_gen N N_fg).2 not_amenable_N
    rw [cheeger_G, cheeger_Q] at this
    exact lt_irrefl _ this

end Swarm
