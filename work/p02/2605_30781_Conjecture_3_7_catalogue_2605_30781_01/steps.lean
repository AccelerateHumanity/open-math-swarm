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

set_option maxHeartbeats 1000000 in
lemma step01 {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) : Step p q I0 I1 := by
  intro a b i j ha hb hi hj
  have ea : a = 0 ∨ a = 1 := by omega
  have eb : b = 0 ∨ b = 1 := by omega
  clear ha hb
  constructor
  · intro a' b' i' j' h1 h2 h3 h4 h
    have ea' : a' = 0 ∨ a' = 1 := by omega
    have eb' : b' = 0 ∨ b' = 1 := by omega
    rcases ea with rfl | rfl <;> rcases eb with rfl | rfl <;> rcases ea' with rfl | rfl <;>
      rcases eb' with rfl | rfl <;> first
        | omega
        | (simp [LocMax, I0] at h; done)
        | (simp [LocMax, I0] at h; simp [I1]; done)
        | (simp [LocMax, I0] at h; simp [I1]; omega)
        | (simp [LocMax, I0] at h; unfold I1; omega)
  · intro h
    rcases ea with rfl | rfl <;> rcases eb with rfl | rfl
    · simp [I1] at h
      by_cases c0 : 2 ≤ i
      · refine ⟨0, 0, 2, 0, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, I0] <;> omega
      by_cases c1 : 2 ≤ j
      · refine ⟨0, 0, 0, 2, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, I0] <;> omega
      omega
    · simp [I1] at h
      by_cases c0 : 2 ≤ i
      · refine ⟨0, 0, 2, 0, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, I0] <;> omega
      by_cases c1 : 2 ≤ j
      · refine ⟨0, 0, 0, 2, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, I0] <;> omega
      refine ⟨0, 1, 0, 1, by omega, by omega, by omega, by omega, ?_⟩
      simp [LocMax, I0] <;> omega
    · simp [I1] at h
      by_cases c0 : 2 ≤ i
      · refine ⟨0, 0, 2, 0, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, I0] <;> omega
      by_cases c1 : 2 ≤ j
      · refine ⟨0, 0, 0, 2, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, I0] <;> omega
      by_cases c2 : 1 ≤ i
      · refine ⟨1, 0, 1, 0, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, I0] <;> omega
      omega
    · simp [I1] at h
      by_cases c0 : 2 ≤ i
      · refine ⟨0, 0, 2, 0, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, I0] <;> omega
      by_cases c1 : 2 ≤ j
      · refine ⟨0, 0, 0, 2, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, I0] <;> omega
      refine ⟨1, 1, 0, 0, by omega, by omega, by omega, by omega, ?_⟩
      simp [LocMax, I0] <;> omega

set_option maxHeartbeats 1000000 in
lemma step12 {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) : Step p q I1 I2 := by
  intro a b i j ha hb hi hj
  have ea : a = 0 ∨ a = 1 := by omega
  have eb : b = 0 ∨ b = 1 := by omega
  clear ha hb
  constructor
  · intro a' b' i' j' h1 h2 h3 h4 h
    have ea' : a' = 0 ∨ a' = 1 := by omega
    have eb' : b' = 0 ∨ b' = 1 := by omega
    rcases ea with rfl | rfl <;> rcases eb with rfl | rfl <;> rcases ea' with rfl | rfl <;>
      rcases eb' with rfl | rfl <;> first
        | omega
        | (simp [LocMax, I1] at h; done)
        | (simp [LocMax, I1] at h; simp [I2]; done)
        | (simp [LocMax, I1] at h; simp [I2]; omega)
        | (simp [LocMax, I1] at h; unfold I2; omega)
  · intro h
    rcases ea with rfl | rfl <;> rcases eb with rfl | rfl
    · simp [I2] at h
      by_cases c0 : 1 ≤ i ∧ 1 ≤ j
      · refine ⟨0, 0, 1, 1, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, I1] <;> omega
      omega
    · simp [I2] at h
      by_cases c0 : 1 ≤ i ∧ 1 ≤ j
      · refine ⟨0, 0, 1, 1, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, I1] <;> omega
      by_cases c1 : 1 ≤ i
      · refine ⟨0, 1, 1, 0, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, I1] <;> omega
      omega
    · simp [I2] at h
      by_cases c0 : 1 ≤ i ∧ 1 ≤ j
      · refine ⟨0, 0, 1, 1, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, I1] <;> omega
      refine ⟨1, 0, 0, 1, by omega, by omega, by omega, by omega, ?_⟩
      simp [LocMax, I1] <;> omega
    · simp [I2] at h
      by_cases c0 : 1 ≤ i ∧ 1 ≤ j
      · refine ⟨0, 0, 1, 1, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, I1] <;> omega
      by_cases c1 : 1 ≤ i
      · refine ⟨0, 1, 1, 0, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, I1] <;> omega
      refine ⟨1, 0, 0, 1, by omega, by omega, by omega, by omega, ?_⟩
      simp [LocMax, I1] <;> omega

set_option maxHeartbeats 1000000 in
lemma step23 {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) : Step p q I2 (I3 p q) := by
  intro a b i j ha hb hi hj
  have ea : a = 0 ∨ a = 1 := by omega
  have eb : b = 0 ∨ b = 1 := by omega
  clear ha hb
  constructor
  · intro a' b' i' j' h1 h2 h3 h4 h
    have ea' : a' = 0 ∨ a' = 1 := by omega
    have eb' : b' = 0 ∨ b' = 1 := by omega
    rcases ea with rfl | rfl <;> rcases eb with rfl | rfl <;> rcases ea' with rfl | rfl <;>
      rcases eb' with rfl | rfl <;> first
        | omega
        | (simp [LocMax, I2] at h; done)
        | (simp [LocMax, I2] at h; simp [I3]; done)
        | (simp [LocMax, I2] at h; simp [I3]; omega)
        | (simp [LocMax, I2] at h; unfold I3; omega)
  · intro h
    rcases ea with rfl | rfl <;> rcases eb with rfl | rfl
    · simp [I3] at h
      omega
    · simp [I3] at h
      refine ⟨0, 1, 0, q, by omega, by omega, by omega, by omega, ?_⟩
      simp [LocMax, I2] <;> omega
    · simp [I3] at h
      refine ⟨1, 0, p, 0, by omega, by omega, by omega, by omega, ?_⟩
      simp [LocMax, I2] <;> omega
    · simp [I3] at h
      refine ⟨1, 1, 0, 0, by omega, by omega, by omega, by omega, ?_⟩
      simp [LocMax, I2] <;> omega

set_option maxHeartbeats 1000000 in
lemma step34 {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) : Step p q (I3 p q) (I4 p q) := by
  intro a b i j ha hb hi hj
  have ea : a = 0 ∨ a = 1 := by omega
  have eb : b = 0 ∨ b = 1 := by omega
  clear ha hb
  constructor
  · intro a' b' i' j' h1 h2 h3 h4 h
    have ea' : a' = 0 ∨ a' = 1 := by omega
    have eb' : b' = 0 ∨ b' = 1 := by omega
    rcases ea with rfl | rfl <;> rcases eb with rfl | rfl <;> rcases ea' with rfl | rfl <;>
      rcases eb' with rfl | rfl <;> first
        | omega
        | (simp [LocMax, I3] at h; done)
        | (simp [LocMax, I3] at h; simp [I4]; done)
        | (simp [LocMax, I3] at h; simp [I4]; omega)
        | (simp [LocMax, I3] at h; unfold I4; omega)
  · intro h
    rcases ea with rfl | rfl <;> rcases eb with rfl | rfl
    · simp [I4] at h
      refine ⟨0, 0, p, q, by omega, by omega, by omega, by omega, ?_⟩
      simp [LocMax, I3] <;> omega
    · simp [I4] at h
      by_cases c0 : i = p ∧ q ≤ j + 1
      · refine ⟨0, 1, p, q - 1, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, I3] <;> omega
      omega
    · simp [I4] at h
      refine ⟨1, 0, p - 1, q, by omega, by omega, by omega, by omega, ?_⟩
      simp [LocMax, I3] <;> omega
    · simp [I4] at h
      by_cases c0 : i = p ∧ q ≤ j + 1
      · refine ⟨0, 1, p, q - 1, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, I3] <;> omega
      refine ⟨1, 0, p - 1, q, by omega, by omega, by omega, by omega, ?_⟩
      simp [LocMax, I3] <;> omega

set_option maxHeartbeats 1000000 in
lemma step45 {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : 3 ≤ p + q) : Step p q (I4 p q) (J p q (p + q - 1)) := by
  intro a b i j ha hb hi hj
  have ea : a = 0 ∨ a = 1 := by omega
  have eb : b = 0 ∨ b = 1 := by omega
  clear ha hb
  constructor
  · intro a' b' i' j' h1 h2 h3 h4 h
    have ea' : a' = 0 ∨ a' = 1 := by omega
    have eb' : b' = 0 ∨ b' = 1 := by omega
    rcases ea with rfl | rfl <;> rcases eb with rfl | rfl <;> rcases ea' with rfl | rfl <;>
      rcases eb' with rfl | rfl <;> first
        | omega
        | (simp [LocMax, I4] at h; done)
        | (simp [LocMax, I4] at h; simp [J]; done)
        | (simp [LocMax, I4] at h; simp [J]; omega)
        | (simp [LocMax, I4] at h; unfold J; omega)
  · intro h
    rcases ea with rfl | rfl <;> rcases eb with rfl | rfl
    · simp [J] at h
      omega
    · simp [J] at h
      refine ⟨0, 1, p - 1, q, by omega, by omega, by omega, by omega, ?_⟩
      simp [LocMax, I4] <;> omega
    · simp [J] at h
      refine ⟨1, 0, p, q - 1, by omega, by omega, by omega, by omega, ?_⟩
      simp [LocMax, I4] <;> omega
    · simp [J] at h
      by_cases c0 : i = p ∧ j = q
      · refine ⟨1, 1, p - 1, q - 1, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, I4] <;> omega
      by_cases c1 : i + j + 2 = p + q
      · refine ⟨1, 1, i, j, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, I4] <;> omega
      by_cases c2 : 1 ≤ i
      · refine ⟨1, 1, i - 1, j, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, I4] <;> omega
      refine ⟨1, 1, i, j - 1, by omega, by omega, by omega, by omega, ?_⟩
      simp [LocMax, I4] <;> omega

set_option maxHeartbeats 1000000 in
lemma stepJ {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hr' : r + 2 ≤ p + q) : Step p q (J p q (r + 1)) (J p q r) := by
  intro a b i j ha hb hi hj
  have ea : a = 0 ∨ a = 1 := by omega
  have eb : b = 0 ∨ b = 1 := by omega
  clear ha hb
  constructor
  · intro a' b' i' j' h1 h2 h3 h4 h
    have ea' : a' = 0 ∨ a' = 1 := by omega
    have eb' : b' = 0 ∨ b' = 1 := by omega
    rcases ea with rfl | rfl <;> rcases eb with rfl | rfl <;> rcases ea' with rfl | rfl <;>
      rcases eb' with rfl | rfl <;> first
        | omega
        | (simp [LocMax, J] at h; done)
        | (simp [LocMax, J] at h; simp [J]; done)
        | (simp [LocMax, J] at h; simp [J]; omega)
        | (simp [LocMax, J] at h; unfold J; omega)
  · intro h
    rcases ea with rfl | rfl <;> rcases eb with rfl | rfl
    · simp [J] at h
      by_cases c0 : i = 0
      · refine ⟨0, 0, 0, r + 3, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, J] <;> omega
      by_cases c1 : j = 0
      · refine ⟨0, 0, r + 3, 0, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, J] <;> omega
      by_cases c2 : r + 1 ≤ i
      · refine ⟨0, 0, r + 1, 1, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, J] <;> omega
      refine ⟨0, 0, i, r + 2 - i, by omega, by omega, by omega, by omega, ?_⟩
      simp [LocMax, J] <;> omega
    · simp [J] at h
      by_cases c0 : j = q ∧ i + j = r
      · refine ⟨0, 1, i, j, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, J] <;> omega
      by_cases c1 : i = 0
      · refine ⟨0, 1, 0, r + 2, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, J] <;> omega
      by_cases c2 : j = q ∧ i + j = r + 1
      · refine ⟨0, 1, i - 1, j, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, J] <;> omega
      by_cases c3 : r + 1 ≤ i
      · refine ⟨0, 1, r + 1, 0, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, J] <;> omega
      refine ⟨0, 1, i, r + 1 - i, by omega, by omega, by omega, by omega, ?_⟩
      simp [LocMax, J] <;> omega
    · simp [J] at h
      by_cases c0 : i = p ∧ i + j = r
      · refine ⟨1, 0, i, j, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, J] <;> omega
      by_cases c1 : j = 0
      · refine ⟨1, 0, r + 2, 0, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, J] <;> omega
      by_cases c2 : i = p ∧ i + j = r + 1
      · refine ⟨1, 0, i, j - 1, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, J] <;> omega
      by_cases c3 : r + 1 ≤ j
      · refine ⟨1, 0, 0, r + 1, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, J] <;> omega
      refine ⟨1, 0, r + 1 - j, j, by omega, by omega, by omega, by omega, ?_⟩
      simp [LocMax, J] <;> omega
    · simp [J] at h
      by_cases c0 : r ≤ i + 1
      · refine ⟨1, 1, r - 1, 0, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, J] <;> omega
      refine ⟨1, 1, i, r - 1 - i, by omega, by omega, by omega, by omega, ?_⟩
      simp [LocMax, J] <;> omega

set_option maxHeartbeats 1000000 in
lemma stepLast {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : 3 ≤ p + q) : Step p q (J p q 1) I0 := by
  intro a b i j ha hb hi hj
  have ea : a = 0 ∨ a = 1 := by omega
  have eb : b = 0 ∨ b = 1 := by omega
  clear ha hb
  constructor
  · intro a' b' i' j' h1 h2 h3 h4 h
    have ea' : a' = 0 ∨ a' = 1 := by omega
    have eb' : b' = 0 ∨ b' = 1 := by omega
    rcases ea with rfl | rfl <;> rcases eb with rfl | rfl <;> rcases ea' with rfl | rfl <;>
      rcases eb' with rfl | rfl <;> first
        | omega
        | (simp [LocMax, J] at h; done)
        | (simp [LocMax, J] at h; simp [I0]; done)
        | (simp [LocMax, J] at h; simp [I0]; omega)
        | (simp [LocMax, J] at h; unfold I0; omega)
  · intro h
    rcases ea with rfl | rfl <;> rcases eb with rfl | rfl
    · simp [I0] at h
      by_cases c0 : 1 ≤ i ∧ 1 ≤ j
      · refine ⟨0, 0, 1, 1, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, J] <;> omega
      by_cases c1 : j = 0
      · refine ⟨0, 0, 3, 0, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, J] <;> omega
      refine ⟨0, 0, 0, 3, by omega, by omega, by omega, by omega, ?_⟩
      simp [LocMax, J] <;> omega
    · simp [I0] at h
      by_cases c0 : 1 ≤ i ∧ 1 ≤ j
      · refine ⟨0, 0, 1, 1, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, J] <;> omega
      by_cases c1 : 1 ≤ i
      · refine ⟨0, 1, 1, 0, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, J] <;> omega
      refine ⟨0, 1, 0, 2, by omega, by omega, by omega, by omega, ?_⟩
      simp [LocMax, J] <;> omega
    · simp [I0] at h
      by_cases c0 : 1 ≤ i ∧ 1 ≤ j
      · refine ⟨0, 0, 1, 1, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, J] <;> omega
      by_cases c1 : 1 ≤ j
      · refine ⟨1, 0, 0, 1, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, J] <;> omega
      refine ⟨1, 0, 2, 0, by omega, by omega, by omega, by omega, ?_⟩
      simp [LocMax, J] <;> omega
    · simp [I0] at h
      by_cases c0 : 1 ≤ i ∧ 1 ≤ j
      · refine ⟨0, 0, 1, 1, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, J] <;> omega
      by_cases c1 : 1 ≤ i
      · refine ⟨0, 1, 1, 0, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, J] <;> omega
      by_cases c2 : 1 ≤ j
      · refine ⟨1, 0, 0, 1, by omega, by omega, by omega, by omega, ?_⟩
        simp [LocMax, J] <;> omega
      refine ⟨1, 0, 2, 0, by omega, by omega, by omega, by omega, ?_⟩
      simp [LocMax, J] <;> omega

end Swarm
