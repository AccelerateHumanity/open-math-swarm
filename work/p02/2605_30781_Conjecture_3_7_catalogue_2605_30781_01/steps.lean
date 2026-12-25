import Mathlib
namespace Swarm

/-- `P` at the type `(a,b,i,j)` holds and fails after raising any one coordinate inside the box. -/
def LocMax (p q : ℕ) (P : ℕ → ℕ → ℕ → ℕ → Prop) (a b i j : ℕ) : Prop :=
  P a b i j ∧ (a < 1 → ¬ P (a+1) b i j) ∧ (b < 1 → ¬ P a (b+1) i j) ∧
    (i < p → ¬ P a b (i+1) j) ∧ (j < q → ¬ P a b i (j+1))

/-- `P'` describes the image under the NF-operator of the complex described by `P`. -/
def Step (p q : ℕ) (P P' : ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ a b i j, a ≤ 1 → b ≤ 1 → i ≤ p → j ≤ q →
    ((∀ a' b' i' j', a' ≤ a → b' ≤ b → i' ≤ i → j' ≤ j →
        LocMax p q P a' b' i' j' → ¬ P' a b i j) ∧
     (¬ P' a b i j → ∃ a' b' i' j', a' ≤ a ∧ b' ≤ b ∧ i' ≤ i ∧ j' ≤ j ∧
        LocMax p q P a' b' i' j'))

def I0 (a b i j : ℕ) : Prop :=
  a + b + i + j ≤ 2 ∧ (a = 0 ∨ j = 0) ∧ (b = 0 ∨ i = 0) ∧ (i = 0 ∨ j = 0)
def I1 (a b i j : ℕ) : Prop :=
  i ≤ 1 ∧ j ≤ 1 ∧ a + b ≤ 1 ∧ (a = 0 ∨ i = 0) ∧ (b = 0 ∨ j = 0)
def I2 (a b i j : ℕ) : Prop :=
  (b = 0 ∧ j = 0) ∨ (a = 0 ∧ i = 0) ∨ (i = 0 ∧ j = 0)
def I3 (p q a b i j : ℕ) : Prop :=
  a + b ≤ 1 ∧ (b = 0 ∨ j ≠ q) ∧ (a = 0 ∨ i ≠ p)
def I4 (p q a b i j : ℕ) : Prop :=
  (a = 1 ∧ b = 1 ∧ i + j + 2 ≤ p + q) ∨ (a = 0 ∧ b = 1 ∧ (i < p ∨ j + 2 ≤ q)) ∨
  (a = 1 ∧ b = 0 ∧ (j < q ∨ i + 2 ≤ p)) ∨ (a = 0 ∧ b = 0 ∧ (i < p ∨ j < q))
/-- The generic iterate. -/
def J (p q r a b i j : ℕ) : Prop :=
  (a = 1 ∧ b = 1 ∧ i + j + 2 ≤ r) ∨
  (a = 0 ∧ b = 1 ∧ (i + j ≤ r ∨ (i = 0 ∧ j ≤ r + 1)) ∧ ¬ (j = q ∧ i + j = r)) ∨
  (a = 1 ∧ b = 0 ∧ (i + j ≤ r ∨ (j = 0 ∧ i ≤ r + 1)) ∧ ¬ (i = p ∧ i + j = r)) ∨
  (a = 0 ∧ b = 0 ∧ (i + j ≤ r + 1 ∨ (i = 0 ∧ j ≤ r + 2) ∨ (j = 0 ∧ i ≤ r + 2)))

lemma step01 {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) : Step p q I0 I1 := by
  intro a b i j ha hb hi hj
  constructor
  · intro a' b' i' j' h1 h2 h3 h4 h
    unfold LocMax I0 at h; unfold I1; omega
  · intro h
    unfold I1 at h
    by_cases c0 : 2 ≤ i
    · exact ⟨0, 0, 2, 0, by omega, by omega, by omega, by omega, by unfold LocMax I0; omega⟩
    by_cases c1 : 2 ≤ j
    · exact ⟨0, 0, 0, 2, by omega, by omega, by omega, by omega, by unfold LocMax I0; omega⟩
    by_cases c2 : a + b = 2
    · exact ⟨1, 1, 0, 0, by omega, by omega, by omega, by omega, by unfold LocMax I0; omega⟩
    by_cases c3 : a = 1 ∧ 1 ≤ i
    · exact ⟨1, 0, 1, 0, by omega, by omega, by omega, by omega, by unfold LocMax I0; omega⟩
    exact ⟨0, 1, 0, 1, by omega, by omega, by omega, by omega, by unfold LocMax I0; omega⟩

lemma step12 {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) : Step p q I1 I2 := by
  intro a b i j ha hb hi hj
  constructor
  · intro a' b' i' j' h1 h2 h3 h4 h
    unfold LocMax I1 at h; unfold I2; omega
  · intro h
    unfold I2 at h
    by_cases c0 : 1 ≤ i ∧ 1 ≤ j
    · exact ⟨0, 0, 1, 1, by omega, by omega, by omega, by omega, by unfold LocMax I1; omega⟩
    by_cases c1 : 1 ≤ i
    · exact ⟨0, 1, 1, 0, by omega, by omega, by omega, by omega, by unfold LocMax I1; omega⟩
    exact ⟨1, 0, 0, 1, by omega, by omega, by omega, by omega, by unfold LocMax I1; omega⟩

lemma step23 {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) : Step p q I2 (I3 p q) := by
  intro a b i j ha hb hi hj
  constructor
  · intro a' b' i' j' h1 h2 h3 h4 h
    unfold LocMax I2 at h; unfold I3; omega
  · intro h
    unfold I3 at h
    by_cases c0 : a + b = 2
    · exact ⟨1, 1, 0, 0, by omega, by omega, by omega, by omega, by unfold LocMax I2; omega⟩
    by_cases c1 : b = 1 ∧ j = q
    · exact ⟨0, 1, 0, q, by omega, by omega, by omega, by omega, by unfold LocMax I2; omega⟩
    exact ⟨1, 0, p, 0, by omega, by omega, by omega, by omega, by unfold LocMax I2; omega⟩

lemma step34 {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) : Step p q (I3 p q) (I4 p q) := by
  intro a b i j ha hb hi hj
  constructor
  · intro a' b' i' j' h1 h2 h3 h4 h
    unfold LocMax I3 at h; unfold I4; omega
  · intro h
    unfold I4 at h
    by_cases c0 : a = 0 ∧ b = 0
    · exact ⟨0, 0, p, q, by omega, by omega, by omega, by omega, by unfold LocMax I3; omega⟩
    by_cases c1 : b = 1 ∧ i = p ∧ q ≤ j + 1
    · exact ⟨0, 1, p, q - 1, by omega, by omega, by omega, by omega, by unfold LocMax I3; omega⟩
    exact ⟨1, 0, p - 1, q, by omega, by omega, by omega, by omega, by unfold LocMax I3; omega⟩

lemma step45 {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : 3 ≤ p + q) : Step p q (I4 p q) (J p q (p + q - 1)) := by
  intro a b i j ha hb hi hj
  constructor
  · intro a' b' i' j' h1 h2 h3 h4 h
    unfold LocMax I4 at h; unfold J; omega
  · intro h
    unfold J at h
    by_cases c0 : a = 1 ∧ b = 1 ∧ i = p ∧ j = q
    · exact ⟨1, 1, p - 1, q - 1, by omega, by omega, by omega, by omega, by unfold LocMax I4; omega⟩
    by_cases c1 : a = 1 ∧ b = 1 ∧ i + j + 2 = p + q
    · exact ⟨1, 1, i, j, by omega, by omega, by omega, by omega, by unfold LocMax I4; omega⟩
    by_cases c2 : a = 1 ∧ b = 1 ∧ 1 ≤ i
    · exact ⟨1, 1, i - 1, j, by omega, by omega, by omega, by omega, by unfold LocMax I4; omega⟩
    by_cases c3 : a = 1 ∧ b = 1
    · exact ⟨1, 1, i, j - 1, by omega, by omega, by omega, by omega, by unfold LocMax I4; omega⟩
    by_cases c4 : b = 1
    · exact ⟨0, 1, p - 1, q, by omega, by omega, by omega, by omega, by unfold LocMax I4; omega⟩
    exact ⟨1, 0, p, q - 1, by omega, by omega, by omega, by omega, by unfold LocMax I4; omega⟩

lemma stepJ {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hr' : r + 2 ≤ p + q) : Step p q (J p q (r + 1)) (J p q r) := by
  intro a b i j ha hb hi hj
  constructor
  · intro a' b' i' j' h1 h2 h3 h4 h
    unfold LocMax J at h; unfold J; omega
  · intro h
    unfold J at h
    by_cases c0 : a = 1 ∧ b = 1 ∧ r ≤ i + 1
    · exact ⟨1, 1, r - 1, 0, by omega, by omega, by omega, by omega, by unfold LocMax J; omega⟩
    by_cases c1 : a = 1 ∧ b = 1
    · exact ⟨1, 1, i, r - 1 - i, by omega, by omega, by omega, by omega, by unfold LocMax J; omega⟩
    by_cases c2 : b = 1 ∧ j = q ∧ i + j = r
    · exact ⟨0, 1, i, j, by omega, by omega, by omega, by omega, by unfold LocMax J; omega⟩
    by_cases c3 : b = 1 ∧ i = 0
    · exact ⟨0, 1, 0, r + 2, by omega, by omega, by omega, by omega, by unfold LocMax J; omega⟩
    by_cases c4 : b = 1 ∧ j = q ∧ i + j = r + 1
    · exact ⟨0, 1, i - 1, j, by omega, by omega, by omega, by omega, by unfold LocMax J; omega⟩
    by_cases c5 : b = 1 ∧ r + 1 ≤ i
    · exact ⟨0, 1, r + 1, 0, by omega, by omega, by omega, by omega, by unfold LocMax J; omega⟩
    by_cases c6 : b = 1
    · exact ⟨0, 1, i, r + 1 - i, by omega, by omega, by omega, by omega, by unfold LocMax J; omega⟩
    by_cases c7 : a = 1 ∧ i = p ∧ i + j = r
    · exact ⟨1, 0, i, j, by omega, by omega, by omega, by omega, by unfold LocMax J; omega⟩
    by_cases c8 : a = 1 ∧ j = 0
    · exact ⟨1, 0, r + 2, 0, by omega, by omega, by omega, by omega, by unfold LocMax J; omega⟩
    by_cases c9 : a = 1 ∧ i = p ∧ i + j = r + 1
    · exact ⟨1, 0, i, j - 1, by omega, by omega, by omega, by omega, by unfold LocMax J; omega⟩
    by_cases c10 : a = 1 ∧ r + 1 ≤ j
    · exact ⟨1, 0, 0, r + 1, by omega, by omega, by omega, by omega, by unfold LocMax J; omega⟩
    by_cases c11 : a = 1
    · exact ⟨1, 0, r + 1 - j, j, by omega, by omega, by omega, by omega, by unfold LocMax J; omega⟩
    by_cases c12 : i = 0
    · exact ⟨0, 0, 0, r + 3, by omega, by omega, by omega, by omega, by unfold LocMax J; omega⟩
    by_cases c13 : j = 0
    · exact ⟨0, 0, r + 3, 0, by omega, by omega, by omega, by omega, by unfold LocMax J; omega⟩
    by_cases c14 : r + 1 ≤ i
    · exact ⟨0, 0, r + 1, 1, by omega, by omega, by omega, by omega, by unfold LocMax J; omega⟩
    exact ⟨0, 0, i, r + 2 - i, by omega, by omega, by omega, by omega, by unfold LocMax J; omega⟩

lemma stepLast {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : 3 ≤ p + q) : Step p q (J p q 1) I0 := by
  intro a b i j ha hb hi hj
  constructor
  · intro a' b' i' j' h1 h2 h3 h4 h
    unfold LocMax J at h; unfold I0; omega
  · intro h
    unfold I0 at h
    by_cases c0 : 1 ≤ i ∧ 1 ≤ j
    · exact ⟨0, 0, 1, 1, by omega, by omega, by omega, by omega, by unfold LocMax J; omega⟩
    by_cases c1 : b = 1 ∧ 1 ≤ i
    · exact ⟨0, 1, 1, 0, by omega, by omega, by omega, by omega, by unfold LocMax J; omega⟩
    by_cases c2 : a = 1 ∧ 1 ≤ j
    · exact ⟨1, 0, 0, 1, by omega, by omega, by omega, by omega, by unfold LocMax J; omega⟩
    by_cases c3 : a = 1
    · exact ⟨1, 0, 2, 0, by omega, by omega, by omega, by omega, by unfold LocMax J; omega⟩
    by_cases c4 : b = 1
    · exact ⟨0, 1, 0, 2, by omega, by omega, by omega, by omega, by unfold LocMax J; omega⟩
    by_cases c5 : j = 0
    · exact ⟨0, 0, 3, 0, by omega, by omega, by omega, by omega, by unfold LocMax J; omega⟩
    exact ⟨0, 0, 0, 3, by omega, by omega, by omega, by omega, by unfold LocMax J; omega⟩

end Swarm
