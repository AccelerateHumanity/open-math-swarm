import Mathlib
namespace Swarm

/-! ### Run-pair lists -/

/-- Multiplicity minus one and drop minus one of each distinct part, largest part first. -/
abbrev W := List (ℕ × ℕ)

/-- One row, odd drop. -/
def AG (x : ℕ × ℕ) : Prop := x.1 = 0 ∧ Even x.2
/-- Odd multiplicity, drop one. -/
def BG (x : ℕ × ℕ) : Prop := Even x.1 ∧ x.2 = 0

/-- Weight; it has the parity of the boundary length. -/
def wt : W → ℕ
  | [] => 0
  | x :: t => x.1 + x.2 + wt t

@[simp] theorem wt_nil : wt [] = 0 := rfl
@[simp] theorem wt_cons (x : ℕ × ℕ) (t : W) : wt (x :: t) = x.1 + x.2 + wt t := rfl
@[simp] theorem wt_append (p q : W) : wt (p ++ q) = wt p + wt q := by
  induction p with
  | nil => simp
  | cons x t ih => simp [ih]; omega

/-- Moves on run-pair lists. -/
inductive PM : W → W → Prop
  | decA (A B : W) (a b : ℕ) : PM (A ++ (a+1, b) :: B) (A ++ (a, b) :: B)
  | decB (A B : W) (a b : ℕ) : PM (A ++ (a, b+1) :: B) (A ++ (a, b) :: B)
  | dropL (B : W) (b : ℕ) : PM ((0, b) :: B) B
  | dropR (A : W) (a : ℕ) : PM (A ++ [(a, 0)]) A
  | mergeL (A B : W) (a b b' : ℕ) : PM (A ++ (a, b) :: (0, b') :: B) (A ++ (a, b + b' + 1) :: B)
  | mergeR (A B : W) (a a' b : ℕ) : PM (A ++ (a, 0) :: (a', b) :: B) (A ++ (a + a' + 1, b) :: B)

/-- Conjugation. -/
def dual (p : W) : W := (p.map Prod.swap).reverse

@[simp] theorem dual_nil : dual [] = [] := rfl
@[simp] theorem dual_cons (x : ℕ × ℕ) (t : W) : dual (x :: t) = dual t ++ [x.swap] := by simp [dual]
@[simp] theorem dual_append (p q : W) : dual (p ++ q) = dual q ++ dual p := by simp [dual]
@[simp] theorem dual_dual (p : W) : dual (dual p) = p := by
  simp [dual, List.map_reverse]
@[simp] theorem length_dual (p : W) : (dual p).length = p.length := by simp [dual]
@[simp] theorem wt_dual (p : W) : wt (dual p) = wt p := by
  induction p with
  | nil => rfl
  | cons x t ih => simp [ih]; omega
@[simp] theorem AG_swap (x : ℕ × ℕ) : AG x.swap ↔ BG x := by simp [AG, BG, and_comm]
@[simp] theorem BG_swap (x : ℕ × ℕ) : BG x.swap ↔ AG x := by simp [AG, BG, and_comm]
theorem allA_dual {p : W} (h : ∀ x ∈ p, BG x) : ∀ x ∈ dual p, AG x := by
  intro x hx
  simp only [dual, List.mem_reverse, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact (AG_swap y).2 (h y hy)
theorem allB_dual {p : W} (h : ∀ x ∈ p, AG x) : ∀ x ∈ dual p, BG x := by
  intro x hx
  simp only [dual, List.mem_reverse, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact (BG_swap y).2 (h y hy)

theorem PM_dual {p q : W} (h : PM p q) : PM (dual p) (dual q) := by
  cases h with
  | decA A B a b => simpa using PM.decB (dual B) (dual A) b a
  | decB A B a b => simpa using PM.decA (dual B) (dual A) b a
  | dropL B b => simpa using PM.dropR (dual q) b
  | dropR A a => simpa using PM.dropL (dual q) a
  | mergeL A B a b b' =>
    have := PM.mergeR (dual B) (dual A) b' b a
    simpa [show b' + b + 1 = b + b' + 1 by omega] using this
  | mergeR A B a a' b =>
    have := PM.mergeL (dual B) (dual A) b a' a
    simpa [show a' + a + 1 = a + a' + 1 by omega] using this

theorem PM_dual_iff {p q : W} : PM (dual p) q ↔ PM p (dual q) :=
  ⟨fun h => by simpa using PM_dual h, fun h => by simpa using PM_dual h⟩

/-- Boundary length. -/
def sz (p : W) : ℕ := wt p + 2 * p.length

theorem PM_sz {p q : W} (h : PM p q) : sz q < sz p := by
  cases h <;> simp [sz] <;> omega

theorem PM_len {p q : W} (h : PM p q) : p.length ≤ q.length + 1 := by
  cases h <;> simp <;> omega

/-- A move that keeps the parity removes a good end pair. -/
theorem PM_even {p q : W} (h : PM p q) (e : (wt p + wt q) % 2 = 0) :
    (∃ x, AG x ∧ p = x :: q) ∨ (∃ x, BG x ∧ p = q ++ [x]) := by
  cases h with
  | decA A B a b => simp at e; omega
  | decB A B a b => simp at e; omega
  | dropL B b =>
    left; refine ⟨(0, b), ⟨rfl, ?_⟩, rfl⟩
    simp at e; rw [Nat.even_iff]; show b % 2 = 0; omega
  | dropR A a =>
    right; refine ⟨(a, 0), ⟨?_, rfl⟩, rfl⟩
    simp at e; rw [Nat.even_iff]; show a % 2 = 0; omega
  | mergeL A B a b b' => simp at e; omega
  | mergeR A B a a' b => simp at e; omega

theorem PM_dropA {x : ℕ × ℕ} {q : W} (h : AG x) : PM (x :: q) q := by
  obtain ⟨a, b⟩ := x
  obtain ⟨h1, -⟩ := h
  simp only at h1; subst h1
  exact PM.dropL q b
theorem PM_dropB {x : ℕ × ℕ} {q : W} (h : BG x) : PM (q ++ [x]) q := by
  obtain ⟨a, b⟩ := x
  obtain ⟨-, h1⟩ := h
  simp only at h1; subst h1
  exact PM.dropR q a

open Classical in
/-- Length of the longest prefix of `AG` pairs. -/
noncomputable def Lc : W → ℕ
  | [] => 0
  | x :: t => if AG x then Lc t + 1 else 0

/-- Length of the longest suffix of `BG` pairs. -/
noncomputable def Rc (p : W) : ℕ := Lc (dual p)

theorem Lc_le (p : W) : Lc p ≤ p.length := by
  induction p with
  | nil => simp [Lc]
  | cons x t ih => simp only [Lc, List.length_cons]; split_ifs <;> omega

theorem Lc_app {P : W} (h : ∀ x ∈ P, AG x) (T : W) : Lc (P ++ T) = P.length + Lc T := by
  induction P with
  | nil => simp
  | cons x t ih =>
    have := ih (fun y hy => h y (by simp [hy]))
    simp [Lc, h x (by simp), this]; omega

theorem Lc_snoc (T : W) (y : ℕ × ℕ) :
    (Lc T < T.length ∧ Lc (T ++ [y]) = Lc T) ∨
      (Lc T = T.length ∧ T.length ≤ Lc (T ++ [y])) := by
  induction T with
  | nil => simp [Lc]
  | cons x t ih =>
    simp only [List.cons_append, Lc, List.length_cons]
    split_ifs <;> omega

theorem Rc_app {S : W} (h : ∀ x ∈ S, BG x) (T : W) : Rc (T ++ S) = S.length + Rc T := by
  simp [Rc, Lc_app (allA_dual h)]

/-- Covered lists. -/
def Cov (p : W) : Prop := p.length ≤ Lc p + Rc p
/-- The statistic of the classification. -/
noncomputable def D (p : W) : ℕ := min p.length (Lc p + Rc p)

theorem D_dual (p : W) : D (dual p) = D p := by simp [D, Rc, add_comm]
theorem Cov_dual (p : W) : Cov (dual p) ↔ Cov p := by simp [Cov, Rc, add_comm]

theorem dropA {x : ℕ × ℕ} (h : AG x) (q : W) : D (x :: q) = D q + 1 ∧ (Cov (x :: q) ↔ Cov q) := by
  have h1 : Lc (x :: q) = Lc q + 1 := by simp [Lc, h]
  have h2 := Lc_snoc (dual q) x.swap
  have h3 : Rc (x :: q) = Lc (dual q ++ [x.swap]) := by simp [Rc]
  have h4 : Rc q = Lc (dual q) := rfl
  rw [length_dual] at h2
  simp only [D, Cov, List.length_cons]
  constructor <;> omega

theorem dropB {x : ℕ × ℕ} (h : BG x) (q : W) : D (q ++ [x]) = D q + 1 ∧ (Cov (q ++ [x]) ↔ Cov q) := by
  have := dropA ((AG_swap x).2 h) (dual q)
  rw [← D_dual (q ++ [x]), ← Cov_dual (q ++ [x]), ← D_dual q, ← Cov_dual q]
  simpa using this

theorem dropBs {S : W} (h : ∀ x ∈ S, BG x) (q : W) :
    D (q ++ S) = D q + S.length ∧ (Cov (q ++ S) ↔ Cov q) := by
  induction S generalizing q with
  | nil => simp
  | cons x t ih =>
    have h1 := ih (fun y hy => h y (by simp [hy])) (q ++ [x])
    have h2 := dropB (h x (by simp)) q
    rw [List.append_assoc, List.singleton_append] at h1
    rw [h1.1, h1.2, h2.1, h2.2]
    simp; omega

/-- A nonempty list whose first pair is not `AG` and whose last pair is not `BG`. -/
def Core (K : W) : Prop := K ≠ [] ∧ (∀ x ∈ K.head?, ¬ AG x) ∧ (∀ x ∈ K.getLast?, ¬ BG x)

theorem Core_dual {K : W} (h : Core K) : Core (dual K) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simpa [dual] using h1, ?_, ?_⟩
  · intro x hx
    simp only [dual, List.head?_reverse, List.getLast?_map, Option.mem_def, Option.map_eq_some_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [AG_swap]; exact h3 y hy
  · intro x hx
    simp only [dual, List.getLast?_reverse, List.head?_map, Option.mem_def, Option.map_eq_some_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [BG_swap]; exact h2 y hy

theorem Lc_core {K : W} (h : Core K) (S : W) : Lc (K ++ S) = 0 := by
  obtain ⟨h1, h2, -⟩ := h
  cases K with
  | nil => exact absurd rfl h1
  | cons x t => simp [Lc, h2 x (by simp)]

theorem core_inv {P K S : W} (hP : ∀ x ∈ P, AG x) (hK : Core K) (hS : ∀ x ∈ S, BG x) :
    D (P ++ K ++ S) = P.length + S.length ∧ ¬ Cov (P ++ K ++ S) := by
  have h1 : Lc (P ++ K ++ S) = P.length := by
    rw [List.append_assoc, Lc_app hP, Lc_core hK]; rfl
  have h2 : Rc (P ++ K ++ S) = S.length := by
    rw [Rc_app hS]
    simp [Rc, Lc_core (Core_dual hK)]
  have h3 : 0 < K.length := List.length_pos_iff.2 hK.1
  simp only [D, Cov, h1, h2, List.length_append]
  constructor <;> omega

theorem splitA (p : W) : ∃ P T, p = P ++ T ∧ (∀ x ∈ P, AG x) ∧ ∀ x ∈ T.head?, ¬ AG x := by
  induction p with
  | nil => exact ⟨[], [], by simp⟩
  | cons x t ih =>
    by_cases hx : AG x
    · obtain ⟨P, T, rfl, h1, h2⟩ := ih
      exact ⟨x :: P, T, by simp, by simpa [hx] using h1, h2⟩
    · exact ⟨[], x :: t, by simp, by simp, by simpa using hx⟩

theorem splitB (p : W) : ∃ T S, p = T ++ S ∧ (∀ x ∈ S, BG x) ∧ ∀ x ∈ T.getLast?, ¬ BG x := by
  obtain ⟨P, T, h, h1, h2⟩ := splitA (dual p)
  refine ⟨dual T, dual P, by rw [← dual_append, ← h, dual_dual], allB_dual h1, ?_⟩
  intro x hx
  simp only [dual, List.getLast?_reverse, List.head?_map, Option.mem_def, Option.map_eq_some_iff] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [BG_swap]; exact h2 y hy

theorem decomp (p : W) :
    (∃ P S, p = P ++ S ∧ (∀ x ∈ P, AG x) ∧ (∀ x ∈ S, BG x) ∧ ∀ x ∈ P.getLast?, ¬ BG x) ∨
    (∃ P K S, p = P ++ K ++ S ∧ (∀ x ∈ P, AG x) ∧ Core K ∧ ∀ x ∈ S, BG x) := by
  obtain ⟨T, S, rfl, hS, hT⟩ := splitB p
  obtain ⟨P, K, rfl, hP, hK⟩ := splitA T
  by_cases h : K = []
  · subst h; left; exact ⟨P, S, by simp, hP, hS, by simpa using hT⟩
  · right; refine ⟨P, K, S, rfl, hP, ⟨h, hK, ?_⟩, hS⟩
    intro x hx
    apply hT x
    rw [List.getLast?_append]
    simp only [Option.mem_def] at hx ⊢
    simp [hx]

theorem wtA {P : W} (h : ∀ x ∈ P, AG x) : wt P % 2 = 0 := by
  induction P with
  | nil => rfl
  | cons x t ih =>
    have h1 := ih (fun y hy => h y (by simp [hy]))
    obtain ⟨h2, h3⟩ := h x (by simp)
    rw [Nat.even_iff] at h3
    simp; omega
theorem wtB {P : W} (h : ∀ x ∈ P, BG x) : wt P % 2 = 0 := by
  have := wtA (allA_dual h); simpa using this

/-! ### Outcome classes -/

/-- Normal play: the previous player wins. -/
def Z (p : W) : Prop := wt p % 2 = 0 ∧ D p % 2 = 0
/-- Misère play: the previous player wins. -/
def Q (p : W) : Prop := wt p % 2 = 0 ∧ (D p % 2 = 0 ↔ ¬ Cov p)

theorem Z_dual (p : W) : Z (dual p) ↔ Z p := by simp [Z, D_dual]
theorem Q_dual (p : W) : Q (dual p) ↔ Q p := by simp [Q, D_dual, Cov_dual]

/-- There are moves to `Z` and to `Q`. -/
def Both (p : W) : Prop := (∃ q, PM p q ∧ Z q) ∧ ∃ q, PM p q ∧ Q q

theorem Both_dual {p : W} (h : Both (dual p)) : Both p := by
  obtain ⟨⟨q, h1, h2⟩, ⟨r, h3, h4⟩⟩ := h
  exact ⟨⟨dual q, PM_dual_iff.1 h1, (Z_dual q).2 h2⟩, ⟨dual r, PM_dual_iff.1 h3, (Q_dual r).2 h4⟩⟩

theorem both_X {A S : W} {a : ℕ} (ha : a % 2 = 1) (hS : ∀ x ∈ S, BG x)
    (hw : wt (A ++ (a, 0) :: S) % 2 = 1) : Both (A ++ (a, 0) :: S) := by
  have key : ∃ q1 q2, PM (A ++ (a, 0) :: S) q1 ∧ PM (A ++ (a, 0) :: S) q2 ∧
      wt q1 % 2 = 0 ∧ wt q2 % 2 = 0 ∧ D q2 = D q1 + 1 ∧ (Cov q2 ↔ Cov q1) := by
    have hA : wt A % 2 = 0 := by have := wtB hS; simp at hw; omega
    have hS0 := wtB hS
    obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    have hB : BG (c, 0) := ⟨by rw [Nat.even_iff]; show c % 2 = 0; omega, rfl⟩
    have h2 := dropBs (S := (c, 0) :: S) (by simpa [hB] using hS) A
    cases S with
    | nil =>
      refine ⟨A, A ++ [(c, 0)], PM.dropR _ _, PM.decA A [] c 0, hA, ?_, ?_, ?_⟩
      · simp; omega
      · simpa using h2.1
      · exact h2.2
    | cons y S =>
      obtain ⟨d, e⟩ := y
      obtain ⟨hd, he⟩ := hS (d, e) (by simp)
      simp only at he hd; subst he
      rw [Nat.even_iff] at hd
      have hB' : BG (c + 1 + d + 1, 0) :=
        ⟨by rw [Nat.even_iff]; show (c + 1 + d + 1) % 2 = 0; omega, rfl⟩
      have h1 := dropBs (S := (c + 1 + d + 1, 0) :: S)
        (by intro x hx; rcases List.mem_cons.1 hx with rfl | hx
            · exact hB'
            · exact hS x (by simp [hx])) A
      refine ⟨_, _, PM.mergeR A S (c+1) d 0, PM.decA A _ c 0, ?_, ?_, ?_, ?_⟩
      · simp at hS0 ⊢; omega
      · simp at hS0 ⊢; omega
      · rw [h1.1, h2.1]; simp; omega
      · rw [h1.2, h2.2]
  obtain ⟨q1, q2, m1, m2, w1, w2, hD, hC⟩ := key
  constructor
  · by_cases h : D q1 % 2 = 0
    · exact ⟨q1, m1, w1, h⟩
    · exact ⟨q2, m2, w2, by omega⟩
  · by_cases h : (D q1 % 2 = 0 ↔ ¬ Cov q1)
    · exact ⟨q1, m1, w1, h⟩
    · refine ⟨q2, m2, w2, ?_⟩
      rw [hC, hD]
      by_cases h' : Cov q1
      · simp only [h', not_true, iff_false] at h ⊢; omega
      · simp only [h', not_false_iff, iff_true] at h ⊢; omega

/-- Lists with a core that is not a single run-pair with an entry one, and an even number of
pairs outside the core. -/
def Gen (q : W) : Prop := ∃ P K S, q = P ++ K ++ S ∧ (∀ x ∈ P, AG x) ∧ Core K ∧ (∀ x ∈ S, BG x) ∧
  (∀ a b, K = [(a, b)] → a ≠ 0 ∧ b ≠ 0) ∧ (P.length + S.length) % 2 = 0

theorem Gen_dual {q : W} (h : Gen q) : Gen (dual q) := by
  obtain ⟨P, K, S, rfl, h1, h2, h3, h4, h5⟩ := h
  refine ⟨dual S, dual K, dual P, by simp, allA_dual h3, Core_dual h2, allB_dual h1, ?_, by simp; omega⟩
  intro a b hab
  have := congrArg dual hab
  simp at this
  exact (h4 b a this).symm

theorem Gen_ZQ {q : W} (h : Gen q) (hw : wt q % 2 = 0) : Z q ∧ Q q := by
  obtain ⟨P, K, S, rfl, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨i1, i2⟩ := core_inv h1 h2 h3
  exact ⟨⟨hw, by omega⟩, ⟨hw, iff_of_true (by omega) i2⟩⟩

theorem PM_ctx {P K K' S : W} (h : ∃ A B u v, K = A ++ u ++ B ∧ K' = A ++ v ++ B ∧
    ∀ A' B', PM (A' ++ u ++ B') (A' ++ v ++ B')) : PM (P ++ K ++ S) (P ++ K' ++ S) := by
  obtain ⟨A, B, u, v, rfl, rfl, h⟩ := h
  simpa using h (P ++ A) (B ++ S)

theorem c2L {P K S : W} {x : ℕ × ℕ} (hP : ∀ y ∈ P, AG y) (hx : AG x) (hK : Core K)
    (hS : ∀ y ∈ S, BG y) (hs : (P.length + S.length) % 2 = 0)
    (hn : ∀ a, K = [(a, 0)] → a % 2 = 0) :
    ∃ q, PM (P ++ [x] ++ K ++ S) q ∧ Gen q ∧ wt (P ++ [x] ++ K ++ S) = wt q + 1 := by
  obtain ⟨z, b⟩ := x
  obtain ⟨hz, hb⟩ := hx
  simp only at hz hb; subst hz
  rw [Nat.even_iff] at hb
  obtain ⟨k1, k2, k3⟩ := hK
  rcases Nat.eq_zero_or_pos b with rfl | hbp
  · obtain _ | ⟨⟨a, d⟩, K⟩ := K
    · exact absurd rfl k1
    refine ⟨P ++ ((0 + a + 1, d) :: K) ++ S, ?_, ⟨P, _, S, rfl, hP, ⟨by simp, ?_, ?_⟩, hS, ?_, hs⟩, ?_⟩
    · simpa using PM.mergeR P (K ++ S) 0 a d
    · simp [AG]
    · intro y hy
      cases K with
      | nil =>
        simp at hy; subst hy
        rintro ⟨h1, h2⟩
        simp only at h1 h2; subst h2
        have := hn a rfl
        rw [Nat.even_iff] at h1; omega
      | cons w K => exact k3 y (by simpa [List.getLast?_cons_cons] using hy)
    · intro a' b' h
      simp only [List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, rfl⟩ := h
      refine ⟨by omega, ?_⟩
      rintro rfl
      subst h2
      have := hn a rfl
      exact k3 (a, 0) (by simp) ⟨by rw [Nat.even_iff]; exact this, rfl⟩
    · simp; omega
  · obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    refine ⟨P ++ ((0, c) :: K) ++ S, ?_, ⟨P, _, S, rfl, hP, ⟨by simp, ?_, ?_⟩, hS, ?_, hs⟩, ?_⟩
    · simpa using PM.decB P (K ++ S) 0 c
    · simp only [List.head?_cons, Option.mem_def, Option.some.injEq]
      rintro y rfl ⟨-, h⟩
      rw [Nat.even_iff] at h; simp only at h; omega
    · intro y hy
      cases K with
      | nil => exact absurd rfl k1
      | cons w K => exact k3 y (by simpa [List.getLast?_cons_cons] using hy)
    · intro a' b' h
      simp only [List.cons.injEq] at h
      exact absurd h.2 k1
    · simp; omega

/-- An uncovered list with odd score has a move to `Gen`, unless its core is `[(odd,0)]` or
`[(0,odd)]`. -/
theorem c2 {P K S : W} (hP : ∀ y ∈ P, AG y) (hK : Core K)
    (hS : ∀ y ∈ S, BG y) (hs : (P.length + S.length) % 2 = 1)
    (hn : ∀ a, K = [(a, 0)] → a % 2 = 0) (hn' : ∀ a, K = [(0, a)] → a % 2 = 0) :
    ∃ q, PM (P ++ K ++ S) q ∧ Gen q ∧ wt (P ++ K ++ S) = wt q + 1 := by
  rcases List.eq_nil_or_concat P with rfl | ⟨P, x, rfl⟩
  · obtain _ | ⟨x, S⟩ := S
    · simp at hs
    · have := c2L (P := dual S) (K := dual K) (S := []) (x := x.swap)
        (allA_dual (fun y hy => hS y (by simp [hy]))) ((AG_swap x).2 (hS x (by simp)))
        (Core_dual hK) (by simp) (by simp at hs ⊢; omega) (by
          intro a ha
          have := congrArg dual ha
          simp at this
          exact hn' a this)
      obtain ⟨q, h1, h2, h3⟩ := this
      have e : dual S ++ [x.swap] ++ dual K ++ [] = dual ([] ++ K ++ x :: S) := by simp
      rw [e] at h1 h3
      exact ⟨dual q, PM_dual_iff.1 h1, Gen_dual h2, by simp at h3 ⊢; omega⟩
  · simp only [List.concat_eq_append] at hP hs ⊢
    refine c2L (fun y hy => hP y (by simp [hy])) (hP x (by simp)) hK hS (by simp at hs; omega) hn

theorem both_1B {P K1 K2 S : W} {a : ℕ} (ha : a % 2 = 1) (hP : ∀ y ∈ P, AG y)
    (hK : Core (K1 ++ (a, 0) :: K2)) (hS : ∀ y ∈ S, BG y)
    (hw : wt (P ++ (K1 ++ (a, 0) :: K2) ++ S) % 2 = 1) (hs : (P.length + S.length) % 2 = 0) :
    Both (P ++ (K1 ++ (a, 0) :: K2) ++ S) := by
  obtain ⟨k1, k2, k3⟩ := hK
  obtain _ | ⟨⟨c, d⟩, K2⟩ := K2
  · have := both_X (A := P ++ K1) (S := S) ha hS (by simp at hw ⊢; omega)
    simpa using this
  · have hc : Core (K1 ++ (a + c + 1, d) :: K2) := by
      refine ⟨by simp, ?_, ?_⟩
      · cases K1 with
        | nil => simp [AG]
        | cons y K1 => simpa using k2
      · intro y hy
        rw [List.getLast?_append_cons] at hy
        rw [List.getLast?_append_cons, List.getLast?_cons_cons] at k3
        cases K2 with
        | nil =>
          have h0 := k3 (c, d) (by simp)
          simp at hy; subst hy
          rintro ⟨h1, h2⟩
          simp only at h1 h2
          apply h0
          refine ⟨?_, h2⟩
          rw [Nat.even_iff] at h1 ⊢; show c % 2 = 0; omega
        | cons w K2 => exact k3 y (by simpa [List.getLast?_cons_cons] using hy)
    have hm : PM (P ++ (K1 ++ (a, 0) :: (c, d) :: K2) ++ S)
        (P ++ (K1 ++ (a + c + 1, d) :: K2) ++ S) := by
      simpa using PM.mergeR (P ++ K1) (K2 ++ S) a c d
    obtain ⟨i1, i2⟩ := core_inv hP hc hS
    have w : wt (P ++ (K1 ++ (a + c + 1, d) :: K2) ++ S) % 2 = 0 := by
      simp at hw ⊢; omega
    exact ⟨⟨_, hm, w, by omega⟩, ⟨_, hm, w, iff_of_true (by omega) i2⟩⟩

/-- An odd list has moves to both losing classes. -/
theorem both_odd {p : W} (hw : wt p % 2 = 1) : Both p := by
  rcases decomp p with ⟨P, S, rfl, hP, hS, -⟩ | ⟨P, K, S, rfl, hP, hK, hS⟩
  · have := wtA hP; have := wtB hS; simp at hw; omega
  have wP := wtA hP
  have wS := wtB hS
  have wK : wt K % 2 = 1 := by simp at hw; omega
  by_cases hs : (P.length + S.length) % 2 = 0
  · -- a pair of odd total
    have : ∃ K1 a b K2, K = K1 ++ (a, b) :: K2 ∧ (a + b) % 2 = 1 := by
      clear hw hK
      induction K with
      | nil => simp at wK
      | cons x K ih =>
        by_cases hx : (x.1 + x.2) % 2 = 1
        · exact ⟨[], x.1, x.2, K, by simp, hx⟩
        · obtain ⟨K1, a, b, K2, rfl, h⟩ := ih (by simp at wK; omega)
          exact ⟨x :: K1, a, b, K2, by simp, h⟩
    obtain ⟨K1, a, b, K2, rfl, hab⟩ := this
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact both_1B (by omega) hP hK hS hw hs
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · apply Both_dual
      have e : dual (P ++ (K1 ++ (0, b) :: K2) ++ S) =
          dual S ++ (dual K2 ++ (b, 0) :: dual K1) ++ dual P := by simp
      have hK' := Core_dual hK
      have e' : dual (K1 ++ (0, b) :: K2) = dual K2 ++ (b, 0) :: dual K1 := by simp
      rw [e'] at hK'
      have hw' := hw
      rw [← wt_dual, e] at hw'
      rw [e]
      exact both_1B (by omega) (allA_dual hS) hK' (allB_dual hP) hw' (by simp; omega)
    · obtain ⟨a', b', ha', hb', hm, hsum⟩ : ∃ a' b', 0 < a' ∧ 0 < b' ∧
          (∀ A B : W, PM (A ++ (a, b) :: B) (A ++ (a', b') :: B)) ∧ a + b = a' + b' + 1 := by
        by_cases h : a % 2 = 0
        · obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
          exact ⟨c, b, by omega, hb, fun A B => PM.decA A B c b, by omega⟩
        · obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
          exact ⟨a, c, ha, by omega, fun A B => PM.decB A B a c, by omega⟩
      obtain ⟨k1, k2, k3⟩ := hK
      have hc : Core (K1 ++ (a', b') :: K2) := by
        refine ⟨by simp, ?_, ?_⟩
        · cases K1 with
          | nil => simp [AG]; omega
          | cons y K1 => simpa using k2
        · intro y hy
          rw [List.getLast?_append_cons] at hy k3
          cases K2 with
          | nil => simp at hy; subst hy; rintro ⟨-, h⟩; simp only at h; omega
          | cons w K2 => exact k3 y (by simpa [List.getLast?_cons_cons] using hy)
      have hm' : PM (P ++ (K1 ++ (a, b) :: K2) ++ S) (P ++ (K1 ++ (a', b') :: K2) ++ S) := by
        simpa using hm (P ++ K1) (K2 ++ S)
      obtain ⟨i1, i2⟩ := core_inv hP hc hS
      have w : wt (P ++ (K1 ++ (a', b') :: K2) ++ S) % 2 = 0 := by
        simp at hw ⊢; omega
      exact ⟨⟨_, hm', w, by omega⟩, ⟨_, hm', w, iff_of_true (by omega) i2⟩⟩
  · by_cases h1 : ∃ a, K = [(a, 0)]
    · obtain ⟨a, rfl⟩ := h1
      have := both_X (A := P) (S := S) (a := a) (by simpa using wK) hS (by simpa using hw)
      simpa using this
    by_cases h2 : ∃ a, K = [(0, a)]
    · obtain ⟨a, rfl⟩ := h2
      apply Both_dual
      have := both_X (A := dual S) (S := dual P) (a := a) (by simpa using wK) (allB_dual hP)
        (by simp at hw ⊢; omega)
      simpa using this
    obtain ⟨q, m, g, w⟩ := c2 hP hK hS (by omega) (fun a h => absurd ⟨a, h⟩ h1)
      (fun a h => absurd ⟨a, h⟩ h2)
    obtain ⟨z1, z2⟩ := Gen_ZQ g (by omega)
    exact ⟨⟨q, m, z1⟩, ⟨q, m, z2⟩⟩

theorem drop_exists {p : W} (h : 0 < D p) (hw : wt p % 2 = 0) :
    ∃ q, PM p q ∧ wt q % 2 = 0 ∧ D p = D q + 1 ∧ (Cov p ↔ Cov q) := by
  have h' : 0 < Lc p ∨ 0 < Rc p := by simp only [D] at h; omega
  have key : ∀ p : W, 0 < Lc p → ∃ x q, AG x ∧ p = x :: q := by
    intro p hp
    cases p with
    | nil => simp [Lc] at hp
    | cons x q =>
      refine ⟨x, q, ?_, rfl⟩
      by_contra hx
      simp [Lc, hx] at hp
  rcases h' with h' | h'
  · obtain ⟨x, q, hx, rfl⟩ := key p h'
    have h1 := dropA hx q
    have h2 := hx.2
    rw [Nat.even_iff] at h2
    have h3 := hx.1
    exact ⟨q, PM_dropA hx, by simp at hw; omega, h1.1, h1.2⟩
  · obtain ⟨x, q, hx, hq⟩ := key (dual p) h'
    have hp : p = dual q ++ [x.swap] := by
      have := congrArg dual hq; simpa using this
    subst hp
    have hx' := (BG_swap x).2 hx
    have h1 := dropB hx' (dual q)
    have h2 := hx.2
    rw [Nat.even_iff] at h2
    have h3 := hx.1
    exact ⟨dual q, PM_dropB hx', by simp at hw ⊢; omega, h1.1, h1.2⟩

theorem even_move {p q : W} (h : PM p q) (hp : wt p % 2 = 0) (hq : wt q % 2 = 0) :
    D p = D q + 1 ∧ (Cov p ↔ Cov q) := by
  rcases PM_even h (by omega) with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · exact dropA hx q
  · exact dropB hx q

theorem Z_iff (p : W) : Z p ↔ ∀ q, PM p q → ¬ Z q := by
  constructor
  · rintro ⟨h1, h2⟩ q hm ⟨h3, h4⟩
    have := even_move hm h1 h3
    omega
  · intro h
    by_contra hz
    by_cases hw : wt p % 2 = 0
    · obtain ⟨q, m, w, d, -⟩ := drop_exists (p := p) (by
        by_contra h0; exact hz ⟨hw, by omega⟩) hw
      exact h q m ⟨w, by have : ¬ D p % 2 = 0 := fun h' => hz ⟨hw, h'⟩
                         omega⟩
    · obtain ⟨⟨q, m, z⟩, -⟩ := both_odd (p := p) (by omega)
      exact h q m z

theorem Q_ne {p : W} (h : Q p) : p ≠ [] := by
  rintro rfl
  have := h.2
  simp [D, Cov] at this

theorem Q_iff (p : W) : Q p ↔ p ≠ [] ∧ ∀ q, PM p q → ¬ Q q := by
  constructor
  · intro hQ
    refine ⟨Q_ne hQ, ?_⟩
    obtain ⟨h1, h2⟩ := hQ
    rintro q hm ⟨h3, h4⟩
    obtain ⟨e1, e2⟩ := even_move hm h1 h3
    rw [e1, e2] at h2
    by_cases hc : Cov q
    · simp only [hc, not_true, iff_false] at h2 h4; omega
    · simp only [hc, not_false_iff, iff_true] at h2 h4; omega
  · rintro ⟨hne, h⟩
    by_contra hz
    by_cases hw : wt p % 2 = 0
    · have hz' : ¬ (D p % 2 = 0 ↔ ¬ Cov p) := fun h' => hz ⟨hw, h'⟩
      obtain ⟨q, m, w, d, c⟩ := drop_exists (p := p) (by
        by_contra h0
        apply hz'
        have h0' : D p = 0 := by omega
        have : 0 < p.length := List.length_pos_iff.2 hne
        simp only [h0', D, Cov] at h0' ⊢
        simp; omega) hw
      refine h q m ⟨w, ?_⟩
      rw [d, c] at hz'
      by_cases hc : Cov q
      · simp only [hc, not_true, iff_false] at hz' ⊢; omega
      · simp only [hc, not_false_iff, iff_true] at hz' ⊢; omega
    · obtain ⟨-, ⟨q, m, z⟩⟩ := both_odd (p := p) (by omega)
      exact h q m z

end Swarm
