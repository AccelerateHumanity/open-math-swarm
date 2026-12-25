import Mathlib

namespace Swarm

/-- The two tie-breaking types of a player: friendly or antagonistic. -/
inductive PlayerType
  | friendly
  | antagonistic
  deriving DecidableEq

/-- The legal removals from a heap of size `h`: the (positive) `s ∈ S` with `s ≤ h`.
(In the statement below all elements of `S` are assumed positive.) -/
def moves (S : Finset ℕ) (h : ℕ) : Finset ℕ := S.filter fun s => 0 < s ∧ s ≤ h

lemma sub_lt_of_mem_moves {S : Finset ℕ} {h s : ℕ} (hs : s ∈ moves S h) : h - s < h := by
  have := (Finset.mem_filter.1 hs).2
  omega

/-- The self-interest outcome `(o¹_X(h), o²_X(h))` of the cumulative subtraction game `S` under
the tie-breaking convention `X = (type of the player to move, type of the other player)`.
If there is no legal move it is `(0, 0)`. Otherwise the first component is
`max_s (s + o²_{X swapped}(h - s))`; among the maximising `s`, the second component
`o¹_{X swapped}(h - s)` is the largest possible if the mover is friendly, and the least possible
if the mover is antagonistic. -/
noncomputable def outcome (S : Finset ℕ) (X : PlayerType × PlayerType) (h : ℕ) : ℕ × ℕ :=
  if (moves S h).Nonempty then
    let best : ℕ := (moves S h).attach.sup fun s => s.1 + (outcome S X.swap (h - s.1)).2
    let others : Set ℕ := {y | ∃ s : {s // s ∈ moves S h},
      s.1 + (outcome S X.swap (h - s.1)).2 = best ∧ y = (outcome S X.swap (h - s.1)).1}
    (best, match X.1 with
      | .friendly => sSup others
      | .antagonistic => sInf others)
  else (0, 0)
termination_by h
decreasing_by all_goals exact sub_lt_of_mem_moves s.2

/-- The zero-sum (scoring play) value: `max_s (s - ozs(h - s))` over the legal moves, and `0` if
there is no legal move. -/
noncomputable def zeroSum (S : Finset ℕ) (h : ℕ) : ℤ :=
  if hne : (moves S h).Nonempty then
    (moves S h).attach.sup' (Finset.attach_nonempty_iff.2 hne)
      fun s => (s.1 : ℤ) - zeroSum S (h - s.1)
  else 0
termination_by h
decreasing_by exact sub_lt_of_mem_moves s.2

/-- The convention AvA: both players are antagonistic. -/
def AvA : PlayerType × PlayerType := (.antagonistic, .antagonistic)

/-- Conjecture 15 of Bhagat, Kulkarni, Larsson, Murali, "Tie-breaking in self interest cumulative
subtraction games" (arXiv:2510.24280v2): for every subtraction set `S` of two positive integers and
every heap size `h`, the zero-sum value equals `o¹_AvA(h) - o²_AvA(h)`. -/
def Statement : Prop :=
  ∀ S : Finset ℕ, S.card = 2 → (∀ s ∈ S, 0 < s) → ∀ h : ℕ,
    zeroSum S h = ((outcome S AvA h).1 : ℤ) - ((outcome S AvA h).2 : ℤ)

lemma outcome_none {S : Finset ℕ} {h : ℕ} (hn : ¬ (moves S h).Nonempty) :
    outcome S AvA h = (0, 0) := by
  rw [outcome, ite_eq_right hn]

lemma outcome_spec {S : Finset ℕ} {h : ℕ} (hn : (moves S h).Nonempty) :
    (∃ s ∈ moves S h, (outcome S AvA h).1 = s + (outcome S AvA (h - s)).2 ∧
      (outcome S AvA h).2 = (outcome S AvA (h - s)).1) ∧
    ∀ t ∈ moves S h, t + (outcome S AvA (h - t)).2 ≤ (outcome S AvA h).1 ∧
      (t + (outcome S AvA (h - t)).2 = (outcome S AvA h).1 →
        (outcome S AvA h).2 ≤ (outcome S AvA (h - t)).1) := by
  have hsw : AvA.swap = AvA := rfl
  have e := outcome.eq_1 S AvA h
  rw [ite_eq_left hn, hsw] at e
  set best : ℕ := (moves S h).attach.sup fun s => s.1 + (outcome S AvA (h - s.1)).2 with hb
  set others : Set ℕ := {y | ∃ s : {s // s ∈ moves S h},
      s.1 + (outcome S AvA (h - s.1)).2 = best ∧ y = (outcome S AvA (h - s.1)).1} with ho
  have e1 : (outcome S AvA h).1 = best := by rw [e]
  have e2 : (outcome S AvA h).2 = sInf others := by rw [e]; rfl
  have hne : others.Nonempty := by
    obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup _ (Finset.attach_nonempty_iff.2 hn)
      (fun s : {s // s ∈ moves S h} => s.1 + (outcome S AvA (h - s.1)).2)
    exact ⟨_, s, hs.symm, rfl⟩
  constructor
  · obtain ⟨s, hs1, hs2⟩ := Nat.sInf_mem hne
    exact ⟨s.1, s.2, by rw [e1, hs1], by rw [e2, hs2]⟩
  · intro t ht
    refine ⟨?_, fun h1 => ?_⟩
    · rw [e1]
      exact Finset.le_sup (f := fun s : {s // s ∈ moves S h} =>
        s.1 + (outcome S AvA (h - s.1)).2) (Finset.mem_attach _ ⟨t, ht⟩)
    · rw [e2]
      exact Nat.sInf_le ⟨⟨t, ht⟩, by rw [← e1]; exact h1, rfl⟩

lemma zeroSum_none {S : Finset ℕ} {h : ℕ} (hn : ¬ (moves S h).Nonempty) : zeroSum S h = 0 := by
  rw [zeroSum, dite_eq_right hn]

lemma zeroSum_spec {S : Finset ℕ} {h : ℕ} (hn : (moves S h).Nonempty) :
    (∃ s ∈ moves S h, zeroSum S h = (s : ℤ) - zeroSum S (h - s)) ∧
    ∀ t ∈ moves S h, (t : ℤ) - zeroSum S (h - t) ≤ zeroSum S h := by
  have e := zeroSum.eq_1 S h
  rw [dite_eq_left hn] at e
  constructor
  · obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup' (Finset.attach_nonempty_iff.2 hn)
      (fun s : {s // s ∈ moves S h} => (s.1 : ℤ) - zeroSum S (h - s.1))
    exact ⟨s.1, s.2, by rw [e, hs]⟩
  · intro t ht
    rw [e]
    exact Finset.le_sup' (fun s : {s // s ∈ moves S h} => (s.1 : ℤ) - zeroSum S (h - s.1))
      (Finset.mem_attach _ ⟨t, ht⟩)

/-- The recursions for `S = {a, b}`, `a < b`, unfolded (`f`, `g` are the two outcome components and
`z` is the zero-sum value). -/
structure Rec (a b : ℕ) (f g : ℕ → ℕ) (z : ℕ → ℤ) : Prop where
  pos : 0 < a
  lt : a < b
  small : ∀ h, h < a → f h = 0 ∧ g h = 0 ∧ z h = 0
  mid : ∀ h, h < b - a → a + h < b →
    f (h + a) = a + g h ∧ g (h + a) = f h ∧ z (h + a) = a - z h
  /-- `h` is the heap after removing `b`, and `h + (b - a)` the heap after removing `a`. -/
  big : ∀ h, 
    ((f (h + b) = b + g h ∧ g (h + b) = f h) ∨
      (f (h + b) = a + g (h + (b - a)) ∧ g (h + b) = f (h + (b - a)))) ∧
    b + g h ≤ f (h + b) ∧ a + g (h + (b - a)) ≤ f (h + b) ∧
    (b + g h = f (h + b) → g (h + b) ≤ f h) ∧
    (a + g (h + (b - a)) = f (h + b) → g (h + b) ≤ f (h + (b - a))) ∧
    (z (h + b) = b - z h ∨ z (h + b) = a - z (h + (b - a))) ∧
    b - z h ≤ z (h + b) ∧ a - z (h + (b - a)) ≤ z (h + b)

lemma rec_pair {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    Rec a b (fun h => (outcome {a, b} AvA h).1) (fun h => (outcome {a, b} AvA h).2)
      (zeroSum {a, b}) := by
  have hm : ∀ h s, s ∈ moves {a, b} h ↔ (s = a ∨ s = b) ∧ 0 < s ∧ s ≤ h := by
    intro h s; simp [moves]
  refine ⟨ha, hab, ?_, ?_, ?_⟩
  · intro h hh
    have hn : ¬ (moves {a, b} h).Nonempty := by
      rintro ⟨s, hs⟩
      rw [hm] at hs
      omega
    simp [outcome_none hn, zeroSum_none hn]
  · intro h _ hh
    have hma : a ∈ moves {a, b} (h + a) := by rw [hm]; omega
    have hs1 : ∀ s ∈ moves {a, b} (h + a), s = a := by
      intro s hs; rw [hm] at hs; omega
    obtain ⟨⟨s, hs, h1, h2⟩, -⟩ := outcome_spec ⟨a, hma⟩
    obtain ⟨⟨t, ht, h3⟩, -⟩ := zeroSum_spec ⟨a, hma⟩
    obtain rfl := hs1 s hs
    obtain rfl := hs1 t ht
    rw [Nat.add_sub_cancel] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · intro h
    have hma : a ∈ moves {a, b} (h + b) := by rw [hm]; omega
    have hmb : b ∈ moves {a, b} (h + b) := by rw [hm]; omega
    have ea : h + b - a = h + (b - a) := by omega
    have eb : h + b - b = h := by omega
    obtain ⟨⟨s, hs, h1, h2⟩, h3⟩ := outcome_spec ⟨a, hma⟩
    obtain ⟨⟨t, ht, h4⟩, h5⟩ := zeroSum_spec ⟨a, hma⟩
    have h3a := h3 a hma
    have h3b := h3 b hmb
    have h5a := h5 a hma
    have h5b := h5 b hmb
    rw [ea] at h3a h5a
    rw [eb] at h3b h5b
    rw [hm] at hs ht
    refine ⟨?_, h3b.1, h3a.1, h3b.2, h3a.2, ?_, h5b, h5a⟩
    · rcases hs.1 with rfl | rfl
      · right; rw [ea] at h1 h2; exact ⟨h1, h2⟩
      · left; rw [eb] at h1 h2; exact ⟨h1, h2⟩
    · rcases ht.1 with rfl | rfl
      · right; rw [ea] at h4; exact h4
      · left; rw [eb] at h4; exact h4

variable {a b : ℕ} {f g : ℕ → ℕ} {z : ℕ → ℤ}

/-- First half of a block, case `b < 2a`; `H = 2kb`, `K = kb`. -/
def First (a b : ℕ) (f g : ℕ → ℕ) (z : ℕ → ℤ) (H K : ℕ) : Prop :=
  ∀ r, r < b → g (H + r) = K ∧ K ≤ f (H + r) ∧ f (H + r) ≤ K + r ∧
    (a ≤ r → f (H + r) = K + a) ∧ (r < a → f (H + r) ≤ f (H + r + (b - a)) + (b - a)) ∧
    z (H + r) = f (H + r) - g (H + r)

/-- Second half of a block, case `b < 2a`. -/
def Second (b : ℕ) (f g : ℕ → ℕ) (z : ℕ → ℤ) (H K : ℕ) : Prop :=
  ∀ r, r < b → f (H + r + b) = K + b ∧ g (H + r + b) = f (H + r) ∧
    z (H + r + b) = f (H + r + b) - g (H + r + b)

lemma first_zero (R : Rec a b f g z) (hd : b < 2 * a) : First a b f g z 0 0 := by
  have hp := R.pos
  have hl := R.lt
  have key : ∀ r, r < b → g r = 0 ∧ (a ≤ r → f r = a) ∧ (r < a → f r = 0) ∧
      z r = f r - g r := by
    intro r hr
    by_cases h : r < a
    · have := R.small r h
      omega
    · have h1 := R.small (r - a) (by omega)
      have h2 := R.mid (r - a) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h2
      omega
  intro r hr
  have h1 := key r hr
  simp only [Nat.zero_add]
  omega

lemma second_of_first (R : Rec a b f g z) {H K : ℕ}
    (h1 : First a b f g z H K) : Second b f g z H K := by
  have hp := R.pos
  have hl := R.lt
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr
    have hB := R.big (H + r)
    have hr1 := h1 r hr
    by_cases h : r < a
    · have hr2 := h1 (r + (b - a)) (by omega)
      rw [← Nat.add_assoc] at hr2
      omega
    · have hr2 := ih (r - a) (by omega) (by omega)
      have hr3 := h1 (r - a) (by omega)
      have e : H + (r - a) + b = H + r + (b - a) := by omega
      rw [e] at hr2
      omega

lemma first_succ (R : Rec a b f g z) {H K : ℕ}
    (h1 : First a b f g z H K) (h2 : Second b f g z H K) :
    First a b f g z (H + 2 * b) (K + b) := by
  have hp := R.pos
  have hl := R.lt
  -- values without the comparison clause
  have key : ∀ r, r < b → g (H + r + b + b) = K + b ∧ K + b ≤ f (H + r + b + b) ∧
      f (H + r + b + b) ≤ K + b + r ∧ (a ≤ r → f (H + r + b + b) = K + b + a) ∧
      z (H + r + b + b) = f (H + r + b + b) - g (H + r + b + b) ∧
      f (H + r) + b ≤ f (H + r + b + b) ∧
      (r < a → f (H + r + b + b) = f (H + r) + b ∨
        f (H + r + b + b) + (b - a) = f (H + r + (b - a)) + b) := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro hr
      have hB := R.big (H + r + b)
      have a1 := h1 r hr
      have a2 := h2 r hr
      by_cases h : r < a
      · have b1 := h1 (r + (b - a)) (by omega)
        have b2 := h2 (r + (b - a)) (by omega)
        have e : H + (r + (b - a)) + b = H + r + b + (b - a) := by omega
        rw [e] at b2
        rw [← Nat.add_assoc] at b1 b2
        obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hB
        obtain ⟨a11, a12, a13, a14, a15, a16⟩ := a1
        obtain ⟨b11, b12, b13, b14, b15, b16⟩ := b1
        have a15 := a15 h
        clear ih h1 h2 a14 b14 b15 R
        have q1 : g (H + r + b + b) = K + b := by omega
        have q2 : f (H + r + b + b) = f (H + r) + b ∨
            f (H + r + b + b) + (b - a) = f (H + r + (b - a)) + b := by omega
        have q3 : z (H + r + b + b) = f (H + r + b + b) - g (H + r + b + b) := by omega
        clear p1 p3 p4 p5 p6 p7 p8 b16 a16
        refine ⟨q1, ?_, ?_, ?_, q3, ?_, fun _ => q2⟩ <;> omega
      · have b1 := ih (r - a) (by omega) (by omega)
        have e : H + (r - a) + b + b = H + r + b + (b - a) := by omega
        rw [e] at b1
        obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hB
        obtain ⟨a11, a12, a13, a14, a15, a16⟩ := a1
        obtain ⟨b11, b12, b13, b14, b15, b16, b17⟩ := b1
        have a14 := a14 (by omega)
        clear ih h1 h2 a15 b17 b14 R
        have q1 : f (H + r + b + b) = K + b + a := by omega
        have q2 : g (H + r + b + b) = K + b := by omega
        have q3 : z (H + r + b + b) = f (H + r + b + b) - g (H + r + b + b) := by omega
        clear p1 p2 p3 p4 p5 p6 p7 p8
        refine ⟨q2, ?_, ?_, ?_, q3, ?_, ?_⟩ <;> omega
  intro r hr
  have k1 := key r hr
  have a1 := h1 r hr
  have e : H + 2 * b + r = H + r + b + b := by omega
  rw [e]
  refine ⟨k1.1, k1.2.1, k1.2.2.1, k1.2.2.2.1, ?_, k1.2.2.2.2.1⟩
  intro h
  have k2 := key (r + (b - a)) (by omega)
  have e2 : H + (r + (b - a)) + b + b = H + r + b + b + (b - a) := by omega
  have e3 : H + (r + (b - a)) = H + r + (b - a) := by omega
  rw [e2, e3] at k2
  omega

/-- The block structure in the case `2a ≤ b`: greedy play. -/
def Block (b : ℕ) (f g : ℕ → ℕ) (z : ℕ → ℤ) (H K : ℕ) : Prop :=
  ∀ r, r < b → f (H + r) = K + f r ∧ g (H + r) = K + g r ∧
    z (H + r) = f (H + r) - g (H + r) ∧
    f (H + r + b) = K + b + g r ∧ g (H + r + b) = K + f r ∧
    z (H + r + b) = f (H + r + b) - g (H + r + b)

lemma base_dom (R : Rec a b f g z) : ∀ r, r < b →
    g r ≤ f r ∧ f r ≤ g r + a ∧ f r + g r ≤ r ∧ (f r ≤ a ∨ a ≤ g r) ∧ z r = f r - g r ∧
    (r < a → f r = 0 ∧ g r = 0) ∧ (a ≤ r → f r = a + g (r - a) ∧ g r = f (r - a)) := by
  have hp := R.pos
  have hl := R.lt
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr
    by_cases h : r < a
    · have := R.small r h
      omega
    · have h1 := ih (r - a) (by omega) (by omega)
      have h2 := R.mid (r - a) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h2
      omega

lemma second_dom (R : Rec a b f g z) (hd : 2 * a ≤ b) {H K : ℕ}
    (h1 : ∀ r, r < b → f (H + r) = K + f r ∧ g (H + r) = K + g r ∧
      z (H + r) = f (H + r) - g (H + r)) : Block b f g z H K := by
  have hp := R.pos
  have hl := R.lt
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr
    have hB := R.big (H + r)
    have c1 := h1 r hr
    have d1 := base_dom R r hr
    by_cases h : r < a
    · have c2 := h1 (r + (b - a)) (by omega)
      have d2 := base_dom R (r + (b - a)) (by omega)
      rw [← Nat.add_assoc] at c2
      omega
    · have c2 := ih (r - a) (by omega) (by omega)
      have e : H + (r - a) + b = H + r + (b - a) := by omega
      rw [e] at c2
      omega

lemma block_succ (R : Rec a b f g z) (hd : 2 * a ≤ b) {H K : ℕ}
    (h1 : Block b f g z H K) : Block b f g z (H + 2 * b) (K + b) := by
  have hp := R.pos
  have hl := R.lt
  apply second_dom R hd
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr
    have hB := R.big (H + r + b)
    have e0 : H + 2 * b + r = H + r + b + b := by omega
    rw [e0]
    have c1 := h1 r hr
    have d1 := base_dom R r hr
    by_cases h : r < a
    · have c2 := h1 (r + (b - a)) (by omega)
      have d2 := base_dom R (r + (b - a)) (by omega)
      have e : H + (r + (b - a)) + b = H + r + b + (b - a) := by omega
      rw [e] at c2
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hB
      obtain ⟨-, -, -, c4, c5, c6⟩ := c1
      obtain ⟨-, -, -, c7, c8, c9⟩ := c2
      obtain ⟨-, -, -, -, -, d3, -⟩ := d1
      obtain ⟨d4, d5, d6, d7, -, -, -⟩ := d2
      have d3 := d3 h
      clear ih h1 R
      have q1 : f (H + r + b + b) = K + b + f r := by omega
      have q2 : g (H + r + b + b) = K + b + g r := by omega
      have q3 : z (H + r + b + b) = f (H + r + b + b) - g (H + r + b + b) := by omega
      exact ⟨q1, q2, q3⟩
    · have c2 := ih (r - a) (by omega) (by omega)
      have e : H + 2 * b + (r - a) = H + r + b + (b - a) := by omega
      rw [e] at c2
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hB
      obtain ⟨-, -, -, c4, c5, c6⟩ := c1
      obtain ⟨c7, c8, c9⟩ := c2
      obtain ⟨-, -, -, -, -, -, d3⟩ := d1
      have d3 := d3 (by omega)
      clear ih h1 R
      have q1 : f (H + r + b + b) = K + b + f r := by omega
      have q2 : g (H + r + b + b) = K + b + g r := by omega
      have q3 : z (H + r + b + b) = f (H + r + b + b) - g (H + r + b + b) := by omega
      exact ⟨q1, q2, q3⟩

lemma rec_main (R : Rec a b f g z) (h : ℕ) : z h = f h - g h := by
  have hp := R.pos
  have hl := R.lt
  have hdiv : h = 2 * (h / (2 * b) * b) + h % (2 * b) := by
    have := Nat.div_add_mod h (2 * b)
    calc h = 2 * b * (h / (2 * b)) + h % (2 * b) := this.symm
      _ = _ := by ring
  have hlt : h % (2 * b) < 2 * b := Nat.mod_lt _ (by omega)
  have hs : ∀ k : ℕ, 2 * ((k + 1) * b) = 2 * (k * b) + 2 * b := fun k => by ring
  have ht : ∀ k : ℕ, (k + 1) * b = k * b + b := fun k => by ring
  by_cases hd : 2 * a ≤ b
  · have hall : ∀ k : ℕ, Block b f g z (2 * (k * b)) (k * b) := by
      intro k
      induction k with
      | zero =>
        apply second_dom R hd
        intro r hr
        have h0 := (base_dom R r hr).2.2.2.2.1
        rw [Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.zero_add, Nat.zero_add]
        exact ⟨rfl, rfl, h0⟩
      | succ k ih =>
        rw [hs k, ht k]
        exact block_succ R hd ih
    by_cases hr : h % (2 * b) < b
    · have := (hall (h / (2 * b)) _ hr).2.2.1
      rwa [← hdiv] at this
    · have := (hall (h / (2 * b)) (h % (2 * b) - b) (by omega)).2.2.2.2.2
      have e : 2 * (h / (2 * b) * b) + (h % (2 * b) - b) + b = h := by omega
      rwa [e] at this
  · have hall : ∀ k : ℕ, First a b f g z (2 * (k * b)) (k * b) := by
      intro k
      induction k with
      | zero =>
        have := first_zero R (by omega)
        simpa using this
      | succ k ih =>
        rw [hs k, ht k]
        exact first_succ R ih (second_of_first R ih)
    by_cases hr : h % (2 * b) < b
    · have := (hall (h / (2 * b)) _ hr).2.2.2.2.2
      rwa [← hdiv] at this
    · have := (second_of_first R (hall (h / (2 * b))) (h % (2 * b) - b) (by omega)).2.2
      have e : 2 * (h / (2 * b) * b) + (h % (2 * b) - b) + b = h := by omega
      rwa [e] at this

theorem solution : Statement := by
  intro S hS hpos h
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hS
  have hx : 0 < x := hpos x (by simp)
  have hy : 0 < y := hpos y (by simp)
  rcases Nat.lt_or_gt_of_ne hxy with hlt | hlt
  · exact rec_main (rec_pair hx hlt) h
  · rw [Finset.pair_comm]
    exact rec_main (rec_pair hy hlt) h

end Swarm
