import Mathlib

/-!
# CRIM: a nonempty partition has Conway pair (0,1) iff it is an even-by-even hook

The outcome criteria `Z_iff` (normal play) and `Q_iff` (misère play) are known: the first is due to
Zeng and, independently, Denyven; the second appears in public notes of `umaia1234/agentic-conjectures`
(PR 76) and `Destopirow/crim-hook-conjectures`. They are reproved here. The new part is the
determination of the positions with misère value one (`main`).
-/

namespace Swarm

/-! ### The game -/

/-- Delete column `j` of the Young diagram with multiset of parts `s`: every part `≥ j` is lowered
by one, and parts that become zero are dropped. -/
def removeColumn (s : Multiset ℕ) (j : ℕ) : Multiset ℕ :=
  (s.map fun x => if j ≤ x then x - 1 else x).filter (0 < ·)

/-- The moves of CRIM: `t` arises from `s` by deleting one row (one part), or by deleting one
column `j` with `1 ≤ j ≤ λ₁` (`j` is at most some part). -/
def IsOption (s t : Multiset ℕ) : Prop :=
  (∃ a ∈ s, t = s.erase a) ∨ (∃ j, 1 ≤ j ∧ (∃ a ∈ s, j ≤ a) ∧ t = removeColumn s j)

theorem IsOption.lt {s t : Multiset ℕ} (h : IsOption s t) :
    t.sum + Multiset.card t < s.sum + Multiset.card s := by
  rcases h with ⟨a, ha, rfl⟩ | ⟨j, hj, ⟨a, ha, hja⟩, rfl⟩
  · obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem ha
    simp; omega
  · have key : ∀ u : Multiset ℕ, (removeColumn u j).sum + Multiset.card (removeColumn u j) ≤
        u.sum + Multiset.card u := by
      intro u
      induction u using Multiset.induction_on with
      | empty => simp [removeColumn]
      | cons b u ih =>
        simp only [removeColumn, Multiset.map_cons, Multiset.filter_cons] at ih ⊢
        split_ifs <;> simp <;> omega
    obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem ha
    have := key r
    simp only [removeColumn, Multiset.map_cons, Multiset.filter_cons] at this ⊢
    split_ifs <;> simp <;> omega

open Classical in
/-- Grundy value of the position `s`, where the terminal (empty) position has value `e` and any
other position has the least natural number that is not the value of an option.
`e = 0` is the Sprague-Grundy value, `e = 1` the misère Grundy value of the paper. -/
noncomputable def grundy (e : ℕ) (s : Multiset ℕ) : ℕ :=
  if s = 0 then e else sInf {n | ∀ t, (_h : IsOption s t) → grundy e t ≠ n}
termination_by s.sum + Multiset.card s
decreasing_by exact IsOption.lt _h

/-- The Conway pair: Sprague-Grundy value and misère Grundy value. -/
noncomputable def conwayPair (s : Multiset ℕ) : ℕ × ℕ := (grundy 0 s, grundy 1 s)

/-- `s` is the hook `Γ_{r,c} = [c, 1^(r-1)]` with `r, c ≥ 1` both even. -/
def IsEvenByEvenHook (s : Multiset ℕ) : Prop :=
  ∃ r c : ℕ, 1 ≤ r ∧ 1 ≤ c ∧ Even r ∧ Even c ∧ s = c ::ₘ Multiset.replicate (r - 1) 1

/-- Conjecture 6 of I. Bašić, E. Gottlieb, M. Krnc, "CRIM: A Natural Game on Integer Partitions",
arXiv:2606.16828: a partition `λ` has Conway pair `(0,1)` if and only if `λ` is an even-by-even
hook. As the empty partition is terminal, it has Conway pair `(0,1)` by definition; the statement
is about nonempty partitions, i.e. partitions of `n ≠ 0`. -/
def Statement : Prop :=
  ∀ (n : ℕ) (lam : n.Partition), n ≠ 0 →
    (conwayPair lam.parts = (0, 1) ↔ IsEvenByEvenHook lam.parts)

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
    ∃ q, PM (P ++ [x] ++ K ++ S) q ∧ Gen q ∧ (wt (P ++ [x] ++ K ++ S) + wt q) % 2 = 1 := by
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
    ∃ q, PM (P ++ K ++ S) q ∧ Gen q ∧ (wt (P ++ K ++ S) + wt q) % 2 = 1 := by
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

/-! ### Misère value one -/

/-- Run-pair lists of the even-by-even hooks. -/
def Hk (p : W) : Prop := ∃ b a, b % 2 = 0 ∧ a % 2 = 0 ∧ p = [(0, b), (a, 0)]

/-- `Gen` with the number `m` of pairs outside the core. -/
def GenM (q : W) (m : ℕ) : Prop := ∃ P K S, q = P ++ K ++ S ∧ (∀ x ∈ P, AG x) ∧ Core K ∧
  (∀ x ∈ S, BG x) ∧ (∀ a b, K = [(a, b)] → a ≠ 0 ∧ b ≠ 0) ∧ P.length + S.length = m

/-- Core `(1, even)`, followed by `(1,1)`. -/
def F1 (p : W) (n : ℕ) : Prop := ∃ e S, e % 2 = 1 ∧ p = (0, e) :: (0, 0) :: S ∧
  (∀ x ∈ S, BG x) ∧ S.length = n
/-- Core `(2,1)`. -/
def F2 (p : W) (n : ℕ) : Prop := ∃ S, p = (1, 0) :: S ∧ (∀ x ∈ S, BG x) ∧ S.length = n

theorem PM_hook {p h : W} (hm : PM p h) (hh : Hk h) :
    p.length ≤ 3 ∧ ((∃ x ∈ p.head?, AG x) ∨ (∃ x ∈ p.getLast?, BG x)) ∧
    (p.length = 3 → (∃ x ∈ p.head?, x.1 = 0) ∧ ∀ x ∈ p, x.1 = 0 ∨ x.2 = 0) := by
  obtain ⟨b, a, hb, ha, e⟩ := hh
  have hb' : Even b := Nat.even_iff.2 hb
  have ha' : Even a := Nat.even_iff.2 ha
  cases hm with
  | decA A B c d =>
    rcases A with _ | ⟨x, _ | ⟨y, A⟩⟩ <;> simp at e
    · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
      simp [AG, BG, ha']
    · obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := e
      simp [AG, BG, hb']
  | decB A B c d =>
    rcases A with _ | ⟨x, _ | ⟨y, A⟩⟩ <;> simp at e
    · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
      simp [AG, BG, ha']
    · obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := e
      simp [AG, BG, hb']
  | dropL B c => subst e; simp [AG, BG, ha']
  | dropR A c => subst e; simp [AG, BG, hb']
  | mergeL A B c d d' =>
    rcases A with _ | ⟨x, _ | ⟨y, A⟩⟩ <;> simp at e
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
    simp [AG, BG, ha']
  | mergeR A B c c' d =>
    rcases A with _ | ⟨x, _ | ⟨y, A⟩⟩ <;> simp at e
    obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := e
    simp [AG, BG, hb']

theorem getLast?_core {P K S : W} (hK : Core K) (h : ∃ x ∈ (P ++ K ++ S).getLast?, BG x) :
    S ≠ [] := by
  rintro rfl
  obtain ⟨x, hx, hB⟩ := h
  obtain ⟨k1, -, k3⟩ := hK
  apply k3 x _ hB
  rw [List.append_nil, List.getLast?_append] at hx
  cases hl : K.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 hl) k1
  | some y => simpa [hl] using hx

theorem head?_core {P K S : W} (hK : Core K) (h : ∃ x ∈ (P ++ K ++ S).head?, AG x) :
    P ≠ [] := by
  rintro rfl
  obtain ⟨x, hx, hA⟩ := h
  obtain ⟨k1, k2, -⟩ := hK
  cases K with
  | nil => exact k1 rfl
  | cons y K => exact k2 x (by simpa using hx) hA

/-- A generic list with an even number of outer pairs has no move to a hook. -/
theorem GenM_hook {p h : W} {m : ℕ} (hg : GenM p m) (hm : m % 2 = 0) (hp : PM p h) : ¬ Hk h := by
  intro hh
  obtain ⟨l1, l2, l3⟩ := PM_hook hp hh
  obtain ⟨P, K, S, rfl, hP, hK, hS, hn, rfl⟩ := hg
  have hKl : 0 < K.length := List.length_pos_iff.2 hK.1
  have hpos : 0 < P.length + S.length := by
    rcases l2 with l2 | l2
    · have := List.length_pos_iff.2 (head?_core hK l2); omega
    · have := List.length_pos_iff.2 (getLast?_core hK l2); omega
  simp only [List.length_append] at l1 l3
  obtain ⟨-, l4⟩ := l3 (by omega)
  obtain ⟨⟨a, b⟩, rfl⟩ := List.length_eq_one_iff.1 (show K.length = 1 by omega)
  have h1 := hn a b rfl
  have h2 := l4 (a, b) (by simp)
  simp only at h2
  omega

theorem GenM_nil {p : W} {m : ℕ} (hg : GenM p m) (hm : m % 2 = 0) : ¬ PM p [] := by
  intro hp
  have h1 := PM_len hp
  obtain ⟨P, K, S, rfl, hP, hK, hS, hn, rfl⟩ := hg
  have hKl : 0 < K.length := List.length_pos_iff.2 hK.1
  simp only [List.length_append, List.length_nil] at h1
  obtain rfl := List.length_eq_zero_iff.1 (show P.length = 0 by omega)
  obtain rfl := List.length_eq_zero_iff.1 (show S.length = 0 by omega)
  obtain ⟨⟨a, b⟩, rfl⟩ := List.length_eq_one_iff.1 (show K.length = 1 by omega)
  have h2 := hn a b rfl
  have h3 : ∀ {p q : W}, PM p q → q = [] → ∀ x ∈ p, x.1 = 0 ∨ x.2 = 0 := by
    intro p q h e
    cases h with
    | decA A B a b => simp at e
    | decB A B a b => simp at e
    | dropL B b => subst e; simp
    | dropR A a => subst e; simp
    | mergeL A B a b b' => simp at e
    | mergeR A B a a' b => simp at e
  have := h3 hp rfl (a, b) (by simp)
  simp only at this; omega

/-- Moves of a covered list with an even number of pairs. -/
theorem covU {P S : W} {a c : ℕ} (hP : ∀ x ∈ P, AG x) (hS : ∀ x ∈ S, BG x) (ha : a % 2 = 0)
    (ha0 : a ≠ 0) (hc : c % 2 = 0) (hl : (P.length + S.length) % 2 = 0) :
    ∃ q, PM (P ++ (a, 0) :: (c, 0) :: S) q ∧ (wt (P ++ (a, 0) :: (c, 0) :: S) + wt q) % 2 = 1 ∧
      Gen q := by
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  · refine ⟨_, PM.mergeL P S a 0 0, by simp; omega, P, [(a, 0 + 0 + 1)], S, by simp, hP, ?_, hS, ?_, hl⟩
    · refine ⟨by simp, by simp [AG, ha0], by simp [BG]⟩
    · intro a' b' h; simp at h; omega
  · obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    refine ⟨P ++ [(a, 0), (d, 0)] ++ S, ?_, by simp; omega, P, [(a, 0), (d, 0)], S, rfl, hP, ?_, hS, ?_, hl⟩
    · have h := PM.decA (P ++ [(a, 0)]) S d 0
      simp only [List.append_assoc, List.cons_append, List.nil_append] at h ⊢
      exact h
    · refine ⟨by simp, by simp [AG, ha0], ?_⟩
      simp [BG, Nat.even_iff]; omega
    · intro a' b' h; simp at h

theorem covX {S : W} {b : ℕ} (hb : b % 2 = 0) (hS : ∀ x ∈ S, BG x) (hl : S.length % 2 = 1) :
    Hk ((0, b) :: S) ∨ ∃ q, PM ((0, b) :: S) q ∧ (wt ((0, b) :: S) + wt q) % 2 = 1 ∧
      (Gen q ∨ ∃ n, 2 ≤ n ∧ n % 2 = 0 ∧ (F1 q n ∨ F2 q n)) := by
  obtain _ | ⟨⟨a, z⟩, S⟩ := S
  · simp at hl
  obtain ⟨ha, hz⟩ := hS (a, z) (by simp)
  simp only at ha hz; subst hz
  rw [Nat.even_iff] at ha
  obtain _ | ⟨⟨c, z⟩, S⟩ := S
  · left; exact ⟨b, a, hb, ha, rfl⟩
  obtain ⟨hc, hz⟩ := hS (c, z) (by simp)
  simp only at hc hz; subst hz
  right
  have hl' : S.length % 2 = 1 := by simp at hl; omega
  have hS' : ∀ x ∈ S, BG x := fun x hx => hS x (by simp [hx])
  have hS2 : ∀ x ∈ (c, 0) :: S, BG x := fun x hx => hS x (by
    rcases List.mem_cons.1 hx with rfl | hx
    · simp
    · simp [hx])
  by_cases ha0 : a = 0
  · subst ha0
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · refine ⟨_, PM.mergeR [] ((c, 0) :: S) 0 0 0, by simp; omega, Or.inr ⟨S.length + 1, by omega, by omega, Or.inr ?_⟩⟩
      exact ⟨(c, 0) :: S, by simp, hS2, by simp⟩
    · obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 := ⟨b - 1, by omega⟩
      refine ⟨_, PM.decB [] ((0, 0) :: (c, 0) :: S) 0 d, by simp; omega, Or.inr ⟨S.length + 1, by omega, by omega, Or.inl ?_⟩⟩
      exact ⟨d, (c, 0) :: S, by omega, by simp, hS2, by simp⟩
  · obtain ⟨q, h1, h2, h3⟩ := covU (P := [(0, b)]) (S := S) (a := a) (c := c)
      (by simpa [AG] using Nat.even_iff.2 hb) hS' ha ha0 (Nat.even_iff.1 hc) (by simp; omega)
    exact ⟨q, h1, h2, Or.inl h3⟩

theorem cov_move {P S : W} (hP : ∀ x ∈ P, AG x) (hS : ∀ x ∈ S, BG x)
    (hPl : ∀ x ∈ P.getLast?, ¬ BG x) (hl : (P.length + S.length) % 2 = 0) (hne : P ++ S ≠ []) :
    Hk (P ++ S) ∨ ∃ q, PM (P ++ S) q ∧ (wt (P ++ S) + wt q) % 2 = 1 ∧
      (Gen q ∨ ∃ n, 2 ≤ n ∧ n % 2 = 0 ∧ (F1 q n ∨ F2 q n)) := by
  rcases List.eq_nil_or_concat P with rfl | ⟨P, x, rfl⟩
  · obtain _ | ⟨⟨a, z⟩, S⟩ := S
    · simp at hne
    obtain ⟨ha, hz⟩ := hS (a, z) (by simp)
    simp only at ha hz; subst hz
    rw [Nat.even_iff] at ha
    have hS' : ∀ x ∈ S, BG x := fun x hx => hS x (by simp [hx])
    by_cases ha0 : a = 0
    · subst ha0
      exact covX (by omega) hS' (by simp at hl; omega)
    · obtain _ | ⟨⟨c, z⟩, S⟩ := S
      · simp at hl
      obtain ⟨hc, hz⟩ := hS (c, z) (by simp)
      simp only at hc hz; subst hz
      right
      obtain ⟨q, h1, h2, h3⟩ := covU (P := []) (S := S) (a := a) (c := c) (by simp)
        (fun x hx => hS x (by simp [hx])) ha ha0 (Nat.even_iff.1 hc) (by simp at hl ⊢; omega)
      exact ⟨q, h1, h2, Or.inl h3⟩
  · simp only [List.concat_eq_append] at hP hPl hl hne ⊢
    obtain ⟨z, b⟩ := x
    obtain ⟨hz, hb⟩ := hP (z, b) (by simp)
    simp only at hz hb; subst hz
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact hPl (0, 0) (by simp) ⟨by simp, rfl⟩
    rw [Nat.even_iff] at hb
    rcases List.eq_nil_or_concat P with rfl | ⟨P, y, rfl⟩
    · exact covX (S := S) hb hS (by simp at hl; omega)
    · simp only [List.concat_eq_append] at hP hPl hl hne ⊢
      right
      obtain ⟨z, c⟩ := y
      obtain ⟨hz, hc⟩ := hP (z, c) (by simp)
      simp only at hz hc; subst hz
      rw [Nat.even_iff] at hc
      have hP' : ∀ x ∈ P, AG x := fun x hx => hP x (by simp [hx])
      rcases Nat.eq_zero_or_pos c with rfl | hc0
      · refine ⟨P ++ [(0 + 0 + 1, b)] ++ S, ?_, by simp; omega, Or.inl
          ⟨P, [(0 + 0 + 1, b)], S, rfl, hP', ⟨by simp, by simp [AG], by simp [BG]⟩, hS, ?_, by simp at hl; omega⟩⟩
        · simpa using PM.mergeR P S 0 0 b
        · intro a' b' h; simp at h; omega
      · obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
        refine ⟨P ++ [(0, d), (0, b)] ++ S, ?_, by simp; omega, Or.inl
          ⟨P, [(0, d), (0, b)], S, rfl, hP', ⟨by simp, ?_, by simp [BG, hb0]⟩, hS, ?_, by simp at hl; omega⟩⟩
        · simpa using PM.decB P ((0, b) :: S) 0 d
        · simp [AG, Nat.even_iff]; omega
        · intro a' b' h; simp at h

section values

variable {g : W → ℕ} (h0 : ∀ p, g p = 0 ↔ p ≠ [] ∧ ∀ q, PM p q → g q ≠ 0)
  (h1 : ∀ p, g p = 1 ↔ p = [] ∨ ((∃ q, PM p q ∧ g q = 0) ∧ ∀ q, PM p q → g q ≠ 1))

include h0 in
theorem g_zero : ∀ p, g p = 0 ↔ Q p := by
  suffices ∀ n p, sz p < n → (g p = 0 ↔ Q p) from fun p => this _ p (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro p hp; omega
  | succ n ih =>
    intro p hp
    rw [h0, Q_iff]
    refine and_congr_right fun _ => forall_congr' fun q => forall_congr' fun hq => ?_
    have := PM_sz hq
    exact not_congr (ih q (by omega))

include h0 h1 in
theorem odd_V {p : W} (hw : wt p % 2 = 1) : g p = 1 ↔ ∀ q, PM p q → g q ≠ 1 := by
  rw [h1]
  constructor
  · rintro (rfl | ⟨-, h⟩)
    · simp at hw
    · exact h
  · intro h
    obtain ⟨-, q, hq, hQ⟩ := both_odd hw
    exact Or.inr ⟨⟨q, hq, (g_zero h0 q).2 hQ⟩, h⟩

theorem Q_one {a : ℕ} (ha : a % 2 = 0) : Q [(a, 0)] := by
  have h := dropB (x := (a, 0)) ⟨Nat.even_iff.2 ha, rfl⟩ []
  simp only [List.nil_append] at h
  have h1 : D [] = 0 := by simp [D]
  have h2 : Cov [] := by simp [Cov]
  exact ⟨by simpa using ha, by rw [h.1, h.2, h1]; simp [h2]⟩

theorem two_inv {b a : ℕ} {q : W} (h : PM [(0, b), (a, 0)] q) :
    (∃ c, b = c + 1 ∧ q = [(0, c), (a, 0)]) ∨ (∃ c, a = c + 1 ∧ q = [(0, b), (c, 0)]) ∨
    q = [(a, 0)] ∨ q = [(0, b)] ∨ (a = 0 ∧ q = [(0, b + 1)]) ∨ (b = 0 ∧ q = [(a + 1, 0)]) := by
  generalize e : [(0, b), (a, 0)] = p at h
  cases h with
  | decA A B c d =>
    rcases A with _ | ⟨x, _ | ⟨y, A⟩⟩ <;> simp at e
    obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := e
    simp
  | decB A B c d =>
    rcases A with _ | ⟨x, _ | ⟨y, A⟩⟩ <;> simp at e
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
    simp
  | dropL B c => simp at e; obtain ⟨rfl, rfl⟩ := e; simp
  | dropR _ c =>
    rcases q with _ | ⟨x, _ | ⟨y, A⟩⟩ <;> simp at e
    obtain ⟨rfl, rfl⟩ := e; simp
  | mergeL A B c d d' =>
    rcases A with _ | ⟨x, _ | ⟨y, A⟩⟩ <;> simp at e
    obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := e
    simp
  | mergeR A B c c' d =>
    rcases A with _ | ⟨x, _ | ⟨y, A⟩⟩ <;> simp at e
    obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := e
    simp

include h0 h1 in
/-- Positions with misère value one: the full description that the induction needs. -/
theorem main : ∀ n p, sz p < n →
    (wt p % 2 = 0 → (g p = 1 ↔ p = [] ∨ Hk p)) ∧
    (wt p % 2 = 1 → ∀ m, GenM p m → (g p = 1 ↔ m % 2 = 0)) ∧
    (∀ m, F1 p m → (g p = 1 ↔ 2 ≤ m ∧ m % 2 = 0)) ∧
    (∀ m, F2 p m → (g p = 1 ↔ 2 ≤ m ∧ m % 2 = 0)) := by
  intro n
  induction n with
  | zero => intro p hp; omega
  | succ n ih =>
  intro p hp
  have IH : ∀ q, PM p q → _ := fun q hq => ih q (by have := PM_sz hq; omega)
  have hnil : g [] = 1 := (h1 []).2 (Or.inl rfl)
  have hdropA : ∀ (x : ℕ × ℕ) , AG x → (x.1 + x.2) % 2 = 0 := by
    rintro x ⟨u, v⟩; rw [Nat.even_iff] at v; omega
  have hdropB : ∀ (x : ℕ × ℕ) , BG x → (x.1 + x.2) % 2 = 0 := by
    rintro x ⟨u, v⟩; rw [Nat.even_iff] at u; omega
  refine ⟨fun hw => ?_, fun hw => ?_, ?_, ?_⟩
  · -- even weight
    constructor
    · intro hV
      by_contra hcon
      push Not at hcon
      obtain ⟨hne, hH⟩ := hcon
      have hQ : ¬ Q p := by rw [← g_zero h0]; omega
      have hno : ∀ q, PM p q → g q ≠ 1 := by
        rcases (h1 p).1 hV with h | h
        · exact absurd h hne
        · exact h.2
      rcases decomp p with ⟨P, S, rfl, hP, hS, hPl⟩ | ⟨P, K, S, rfl, hP, hK, hS⟩
      · have hl : (P.length + S.length) % 2 = 0 := by
          by_contra hl
          apply hQ
          have e1 := dropBs hS P
          have e2 : D P = P.length ∧ Cov P := by
            have := Lc_app hP []
            simp only [List.append_nil] at this
            simp only [D, Cov]; omega
          refine ⟨hw, ?_⟩
          rw [e1.1, e1.2, e2.1]
          simp [e2.2]; omega
        rcases cov_move hP hS hPl hl hne with h | ⟨q, hq, hqw, h⟩
        · exact hH h
        · obtain ⟨-, i2, i3, i4⟩ := IH q hq
          apply hno q hq
          rcases h with ⟨P', K', S', a1, a2, a3, a4, a5, a6⟩ | ⟨m, a1, a2, a3 | a3⟩
          · exact (i2 (by omega) _ ⟨P', K', S', a1, a2, a3, a4, a5, rfl⟩).2 a6
          · exact (i3 m a3).2 ⟨a1, a2⟩
          · exact (i4 m a3).2 ⟨a1, a2⟩
      · have wP := wtA hP
        have wS := wtB hS
        have wK : wt K % 2 = 0 := by simp at hw; omega
        have hl : (P.length + S.length) % 2 = 1 := by
          by_contra hl
          obtain ⟨e1, e2⟩ := core_inv hP hK hS
          exact hQ ⟨hw, iff_of_true (by omega) e2⟩
        obtain ⟨q, hq, ⟨P', K', S', a1, a2, a3, a4, a5, a6⟩, hqw⟩ := c2 hP hK hS hl
          (by rintro a rfl; simpa using wK) (by rintro a rfl; simpa using wK)
        obtain ⟨-, i2, -, -⟩ := IH q hq
        exact hno q hq ((i2 (by omega) _ ⟨P', K', S', a1, a2, a3, a4, a5, rfl⟩).2 a6)
    · rintro (rfl | ⟨b, a, hb, ha, rfl⟩)
      · exact hnil
      · refine (h1 _).2 (Or.inr ⟨⟨[(a, 0)], PM.dropL _ b, (g_zero h0 _).2 (Q_one ha)⟩, ?_⟩)
        intro q hq hV
        have hsz := PM_sz hq
        have hk1 : ∀ x : ℕ × ℕ, ¬ Hk [x] := by rintro x ⟨_, _, -, -, h⟩; simp at h
        rcases two_inv hq with ⟨c, rfl, rfl⟩ | ⟨c, rfl, rfl⟩ | rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hd : PM [(0, c), (a, 0)] [(0, c - 1), (a, 0)] := by
            have := PM.decB [] [(a, 0)] 0 (c - 1)
            simpa [show c - 1 + 1 = c by omega] using this
          refine (odd_V h0 h1 (by simp; omega)).1 hV _ hd ?_
          exact ((ih _ (by have := PM_sz hd; omega)).1 (by simp; omega)).2
            (Or.inr ⟨c - 1, a, by omega, ha, rfl⟩)
        · have hd : PM [(0, b), (c, 0)] [(0, b), (c - 1, 0)] := by
            have := PM.decA [(0, b)] [] (c - 1) 0
            simpa [show c - 1 + 1 = c by omega] using this
          refine (odd_V h0 h1 (by simp; omega)).1 hV _ hd ?_
          exact ((ih _ (by have := PM_sz hd; omega)).1 (by simp; omega)).2
            (Or.inr ⟨b, c - 1, hb, by omega, rfl⟩)
        · have := ((IH _ hq).1 (by simpa using ha)).1 hV
          simp [hk1] at this
        · have := ((IH _ hq).1 (by simpa using hb)).1 hV
          simp [hk1] at this
        · exact (odd_V h0 h1 (by simp; omega)).1 hV _ (PM.dropL [] _) hnil
        · exact (odd_V h0 h1 (by simp; omega)).1 hV _ (PM.dropR [] _) hnil
  · -- generic lists
    intro m hG
    rw [odd_V h0 h1 hw]
    constructor
    · intro hno
      by_contra hm
      obtain ⟨P, K, S, rfl, hP, hK, hS, hn, rfl⟩ := hG
      obtain _ | ⟨x, P⟩ := P
      · rcases List.eq_nil_or_concat S with rfl | ⟨S, x, rfl⟩
        · simp at hm
        · simp only [List.concat_eq_append] at *
          have hx := hS x (by simp)
          have hq : PM ([] ++ K ++ (S ++ [x])) ([] ++ K ++ S) := by
            simpa using PM_dropB (q := K ++ S) hx
          have := hdropB x hx
          exact hno _ hq (((IH _ hq).2.1 (by simp at hw ⊢; omega) _
            ⟨[], K, S, rfl, by simp, hK, fun y hy => hS y (by simp [hy]), hn, rfl⟩).2
              (by simp at hm ⊢; omega))
      · have hx := hP x (by simp)
        have hq : PM (x :: P ++ K ++ S) (P ++ K ++ S) := by
          simpa using PM_dropA (q := P ++ K ++ S) hx
        have := hdropA x hx
        exact hno _ hq (((IH _ hq).2.1 (by simp at hw ⊢; omega) _
          ⟨P, K, S, rfl, fun y hy => hP y (by simp [hy]), hK, hS, hn, rfl⟩).2
            (by simp at hm ⊢; omega))
    · intro hm q hq hV
      by_cases hqw : wt q % 2 = 0
      · rcases ((IH q hq).1 hqw).1 hV with rfl | h
        · exact GenM_nil hG hm hq
        · exact GenM_hook hG hm hq h
      · obtain ⟨P, K, S, rfl, hP, hK, hS, hn, rfl⟩ := hG
        rcases PM_even hq (by omega) with ⟨x, hx, e⟩ | ⟨x, hx, e⟩
        · have hPn := head?_core (S := S) (P := P) hK ⟨x, by rw [e]; simp, hx⟩
          obtain _ | ⟨y, P⟩ := P
          · exact hPn rfl
          simp only [List.cons_append, List.cons.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          have := ((IH _ hq).2.1 (by omega) _
            ⟨P, K, S, rfl, fun z hz => hP z (by simp [hz]), hK, hS, hn, rfl⟩).1 hV
          simp at hm; omega
        · have hSn := getLast?_core (S := S) (P := P) hK ⟨x, by rw [e]; simp, hx⟩
          rcases List.eq_nil_or_concat S with rfl | ⟨S, y, rfl⟩
          · exact hSn rfl
          simp only [List.concat_eq_append] at *
          rw [← List.append_assoc] at e
          obtain ⟨rfl, e⟩ := List.append_inj' e rfl
          have := ((IH _ hq).2.1 (by omega) _
            ⟨P, K, S, rfl, hP, hK, fun z hz => hS z (by simp [hz]), hn, rfl⟩).1 hV
          simp at hm; omega
  · -- core (1, even), then (1,1)
    rintro m ⟨e, S, he, rfl, hS, rfl⟩
    have wS := wtB hS
    have hw : wt ((0, e) :: (0, 0) :: S) % 2 = 1 := by simp; omega
    rw [odd_V h0 h1 hw]
    constructor
    · intro hno
      by_contra hm
      rcases List.eq_nil_or_concat S with rfl | ⟨S, x, rfl⟩
      · have hq : PM [(0, e), (0, 0)] [(0, e - 1), (0, 0)] := by
          have := PM.decB [] [(0, 0)] 0 (e - 1)
          simpa [show e - 1 + 1 = e by omega] using this
        exact hno _ hq (((IH _ hq).1 (by simp; omega)).2 (Or.inr ⟨e - 1, 0, by omega, rfl, rfl⟩))
      · simp only [List.concat_eq_append] at *
        have hx := hS x (by simp)
        rcases S with _ | ⟨y, S⟩
        · obtain ⟨a, z⟩ := x
          obtain ⟨ha, hz⟩ := hx
          simp only at ha hz; subst hz
          rw [Nat.even_iff] at ha
          have hq : PM ((0, e) :: (0, 0) :: ([] ++ [(a, 0)])) [(0, 0), (a, 0)] := PM.dropL _ e
          exact hno _ hq (((IH _ hq).1 (by simpa using ha)).2 (Or.inr ⟨0, a, rfl, ha, rfl⟩))
        · have hq : PM ((0, e) :: (0, 0) :: (y :: S ++ [x])) ((0, e) :: (0, 0) :: (y :: S)) :=
            PM_dropB (q := (0, e) :: (0, 0) :: (y :: S)) hx
          exact hno _ hq (((IH _ hq).2.2.1 _ ⟨e, y :: S, he, rfl,
            fun z hz => hS z (List.mem_append_left _ hz), rfl⟩).2 (by simp at hm ⊢; omega))
    · rintro ⟨hm2, hm⟩ q hq hV
      have hlen := PM_len hq
      simp only [List.length_cons] at hlen
      by_cases hqw : wt q % 2 = 0
      · rcases ((IH q hq).1 hqw).1 hV with rfl | ⟨_, _, -, -, rfl⟩
        · simp at hlen
        · simp at hlen; omega
      · rcases PM_even hq (by omega) with ⟨x, hx, e'⟩ | ⟨x, hx, e'⟩
        · simp only [List.cons.injEq] at e'
          obtain ⟨rfl, -⟩ := e'
          have := hdropA _ hx
          simp only at this; omega
        · rcases List.eq_nil_or_concat S with rfl | ⟨S, y, rfl⟩
          · simp at hm2
          simp only [List.concat_eq_append] at *
          rw [← List.cons_append, ← List.cons_append] at e'
          obtain ⟨rfl, e'⟩ := List.append_inj' e' rfl
          have := ((IH _ hq).2.2.1 _ ⟨e, S, he, rfl, fun z hz => hS z (by simp [hz]), rfl⟩).1 hV
          simp at hm; omega
  · -- core (2,1)
    rintro m ⟨S, rfl, hS, rfl⟩
    have wS := wtB hS
    have hw : wt ((1, 0) :: S) % 2 = 1 := by simp; omega
    rw [odd_V h0 h1 hw]
    constructor
    · intro hno
      by_contra hm
      rcases List.eq_nil_or_concat S with rfl | ⟨S, x, rfl⟩
      · exact hno _ (PM.dropR [] 1) hnil
      · simp only [List.concat_eq_append] at *
        have hx := hS x (by simp)
        rcases S with _ | ⟨y, S⟩
        · obtain ⟨a, z⟩ := x
          obtain ⟨ha, hz⟩ := hx
          simp only at ha hz; subst hz
          rw [Nat.even_iff] at ha
          have hq : PM ((1, 0) :: ([] ++ [(a, 0)])) [(0, 0), (a, 0)] := PM.decA [] [(a, 0)] 0 0
          exact hno _ hq (((IH _ hq).1 (by simpa using ha)).2 (Or.inr ⟨0, a, rfl, ha, rfl⟩))
        · have hq : PM ((1, 0) :: (y :: S ++ [x])) ((1, 0) :: (y :: S)) :=
            PM_dropB (q := (1, 0) :: (y :: S)) hx
          exact hno _ hq (((IH _ hq).2.2.2 _ ⟨y :: S, rfl,
            fun z hz => hS z (List.mem_append_left _ hz), rfl⟩).2 (by simp at hm ⊢; omega))
    · rintro ⟨hm2, hm⟩ q hq hV
      have hlen := PM_len hq
      simp only [List.length_cons] at hlen
      by_cases hqw : wt q % 2 = 0
      · rcases ((IH q hq).1 hqw).1 hV with rfl | h
        · simp only [List.length_nil] at hlen; omega
        · obtain ⟨l1, -, l3⟩ := PM_hook hq h
          simp only [List.length_cons] at l1 l3
          obtain ⟨⟨x, hx, hx0⟩, -⟩ := l3 (by omega)
          simp at hx; subst hx; simp at hx0
      · rcases PM_even hq (by omega) with ⟨x, hx, e'⟩ | ⟨x, hx, e'⟩
        · simp only [List.cons.injEq] at e'
          obtain ⟨rfl, -⟩ := e'
          have := hdropA _ hx
          simp at this
        · rcases List.eq_nil_or_concat S with rfl | ⟨S, y, rfl⟩
          · simp at hm2
          simp only [List.concat_eq_append] at *
          rw [← List.cons_append] at e'
          obtain ⟨rfl, e'⟩ := List.append_inj' e' rfl
          have := ((IH _ hq).2.2.2 _ ⟨S, rfl, fun z hz => hS z (by simp [hz]), rfl⟩).1 hV
          simp at hm; omega

end values

theorem Z_zero {g : W → ℕ} (h : ∀ p, g p = 0 ↔ ∀ q, PM p q → g q ≠ 0) : ∀ p, g p = 0 ↔ Z p := by
  suffices ∀ n p, sz p < n → (g p = 0 ↔ Z p) from fun p => this _ p (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro p hp; omega
  | succ n ih =>
    intro p hp
    rw [h, Z_iff]
    refine forall_congr' fun q => forall_congr' fun hq => ?_
    have := PM_sz hq
    exact not_congr (ih q (by omega))

theorem Z_hook {p : W} (h : Hk p) : Z p := by
  obtain ⟨b, a, hb, ha, rfl⟩ := h
  have e1 := dropA (x := (0, b)) ⟨rfl, Nat.even_iff.2 hb⟩ [(a, 0)]
  have e2 := dropB (x := (a, 0)) ⟨Nat.even_iff.2 ha, rfl⟩ []
  simp only [List.nil_append] at e2
  have h1 : D [] = 0 := by simp [D]
  exact ⟨by simp; omega, by rw [e1.1, e2.1, h1]⟩

/-! ### From partitions to run-pair lists -/

/-- Largest part. -/
def bs : W → ℕ
  | [] => 0
  | x :: t => x.2 + 1 + bs t
/-- The multiset of parts. -/
def ofP : W → Multiset ℕ
  | [] => 0
  | x :: t => Multiset.replicate (x.1 + 1) (x.2 + 1 + bs t) + ofP t

@[simp] theorem bs_nil : bs [] = 0 := rfl
@[simp] theorem bs_cons (x : ℕ × ℕ) (t : W) : bs (x :: t) = x.2 + 1 + bs t := rfl
@[simp] theorem ofP_nil : ofP [] = 0 := rfl
theorem ofP_cons (x : ℕ × ℕ) (t : W) :
    ofP (x :: t) = Multiset.replicate (x.1 + 1) (x.2 + 1 + bs t) + ofP t := rfl
@[simp] theorem bs_append (p q : W) : bs (p ++ q) = bs p + bs q := by
  induction p with
  | nil => simp
  | cons x t ih => simp [ih]; omega

theorem ofP_append (A B : W) : ofP (A ++ B) = (ofP A).map (· + bs B) + ofP B := by
  induction A with
  | nil => simp
  | cons x t ih =>
    simp only [List.cons_append, ofP_cons, ih, bs_append, Multiset.map_add,
      Multiset.map_replicate, add_assoc]

theorem ofP_mem {p : W} {x : ℕ} (h : x ∈ ofP p) :
    x ≤ bs p ∧ ∃ A a b B, p = A ++ (a, b) :: B ∧ x = b + 1 + bs B := by
  induction p with
  | nil => simp at h
  | cons y t ih =>
    rw [ofP_cons, Multiset.mem_add] at h
    rcases h with h | h
    · obtain rfl := Multiset.eq_of_mem_replicate h
      exact ⟨by simp, [], y.1, y.2, t, rfl, rfl⟩
    · obtain ⟨h1, A, a, b, B, rfl, h2⟩ := ih h
      exact ⟨by rw [bs_cons]; omega, y :: A, a, b, B, rfl, h2⟩

theorem bs_mem {p : W} (h : p ≠ []) : bs p ∈ ofP p := by
  cases p with
  | nil => exact absurd rfl h
  | cons x t => rw [ofP_cons]; simp [Multiset.replicate_succ]

theorem ofP_eq_zero {p : W} : ofP p = 0 ↔ p = [] := by
  constructor
  · intro h
    by_contra hp
    have := bs_mem hp
    rw [h] at this; simp at this
  · rintro rfl; rfl

theorem col_split {p : W} {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ bs p) :
    ∃ A a b B, p = A ++ (a, b) :: B ∧ bs B < j ∧ j ≤ b + 1 + bs B := by
  induction p with
  | nil => simp at h2; omega
  | cons y t ih =>
    by_cases h : j ≤ bs t
    · obtain ⟨A, a, b, B, rfl, h3⟩ := ih h
      exact ⟨y :: A, a, b, B, rfl, h3⟩
    · exact ⟨[], y.1, y.2, t, rfl, by omega, h2⟩

theorem row_del (A B : W) (a b : ℕ) : (ofP (A ++ (a, b) :: B)).erase (b + 1 + bs B) =
    (ofP A).map (· + (b + 1 + bs B)) + Multiset.replicate a (b + 1 + bs B) + ofP B := by
  have : ofP (A ++ (a, b) :: B) = (b + 1 + bs B) ::ₘ
      ((ofP A).map (· + (b + 1 + bs B)) + Multiset.replicate a (b + 1 + bs B) + ofP B) := by
    rw [ofP_append, ofP_cons, Multiset.replicate_succ, bs_cons]
    simp only [Multiset.cons_add, Multiset.add_cons, add_assoc]
  rw [this, Multiset.erase_cons_head]

theorem col_del (A B : W) (a b j : ℕ) (h1 : bs B < j) (h2 : j ≤ b + 1 + bs B) :
    removeColumn (ofP (A ++ (a, b) :: B)) j = (ofP A).map (· + (b + bs B)) +
      (Multiset.replicate (a + 1) (b + bs B)).filter (0 < ·) + ofP B := by
  have e1 : ∀ x ∈ ofP B, (if j ≤ x then x - 1 else x) = x := by
    intro x hx
    have := (ofP_mem hx).1
    rw [ite_eq_right (by omega)]
  have e3 : ∀ x ∈ ofP B, 0 < x := by
    intro x hx
    obtain ⟨-, _, _, b, _, -, h⟩ := ofP_mem hx
    omega
  have e4 : ∀ x ∈ ofP A, 0 < x := by
    intro x hx
    obtain ⟨-, _, _, b, _, -, h⟩ := ofP_mem hx
    omega
  rw [ofP_append, ofP_cons, removeColumn, Multiset.map_add, Multiset.map_add, Multiset.map_map,
    Multiset.map_replicate, Multiset.filter_add, Multiset.filter_add,
    Multiset.map_congr rfl e1, Multiset.map_id', Multiset.filter_eq_self.2 e3, bs_cons,
    ite_eq_left h2, show b + 1 + bs B - 1 = b + bs B by omega, ← add_assoc]
  congr 2
  rw [Multiset.map_congr rfl (g := (· + (b + bs B)))]
  · apply Multiset.filter_eq_self.2
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    have := e4 y hy
    omega
  · intro x _
    simp only [Function.comp]
    rw [ite_eq_left (by omega)]; omega

theorem ms_mergeL (A B : W) (a b b' : ℕ) :
    (ofP (A ++ [(a, b)])).map (· + (b' + 1 + bs B)) + ofP B =
      ofP (A ++ (a, b + b' + 1) :: B) := by
  simp only [ofP_append, ofP_cons, bs_cons, ofP_nil, bs_nil, Multiset.map_add, Multiset.map_map,
    Multiset.map_replicate, add_zero, add_assoc]
  congr 2
  · funext x; simp only [Function.comp]; omega
  · congr 1; omega

theorem ms_mergeR (A B : W) (a a' b : ℕ) :
    (ofP A).map (· + (b + 1 + bs B)) + Multiset.replicate (a + 1) (b + 1 + bs B) +
      ofP ((a', b) :: B) = ofP (A ++ (a + a' + 1, b) :: B) := by
  simp only [ofP_append, ofP_cons, bs_cons]
  rw [show a + a' + 1 + 1 = (a + 1) + (a' + 1) by omega, Multiset.replicate_add (a + 1) (a' + 1)]
  simp only [add_assoc]

theorem ms_mid (A B : W) (a b : ℕ) :
    (ofP A).map (· + (b + 1 + bs B)) + Multiset.replicate (a + 1) (b + 1 + bs B) + ofP B =
      ofP (A ++ (a, b) :: B) := by
  simp only [ofP_append, ofP_cons, bs_cons, ← add_assoc]

theorem filter_rep (n v : ℕ) (h : 0 < v) :
    (Multiset.replicate n v).filter (0 < ·) = Multiset.replicate n v := by
  apply Multiset.filter_eq_self.2
  intro x hx
  rw [Multiset.eq_of_mem_replicate hx]; exact h

/-- The options of a partition are the moves on its run-pair list. -/
theorem option_iff (p : W) (t : Multiset ℕ) : IsOption (ofP p) t ↔ ∃ q, PM p q ∧ t = ofP q := by
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨j, hj, ⟨x, hx, hjx⟩, rfl⟩)
    · obtain ⟨-, A, a, b, B, rfl, rfl⟩ := ofP_mem hx
      rw [row_del]
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · rcases List.eq_nil_or_concat A with rfl | ⟨A, ⟨c, d⟩, rfl⟩
        · exact ⟨B, PM.dropL B b, by simp⟩
        · simp only [List.concat_eq_append]
          refine ⟨A ++ (c, d + b + 1) :: B, by simpa using PM.mergeL A B c d b, ?_⟩
          rw [← ms_mergeL]; simp
      · obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
        exact ⟨_, PM.decA A B c b, ms_mid A B c b⟩
    · obtain ⟨A, a, b, B, rfl, h1, h2⟩ := col_split hj (hjx.trans (ofP_mem hx).1)
      rw [col_del A B a b j h1 h2]
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · obtain _ | ⟨⟨c, d⟩, B⟩ := B
        · refine ⟨A, PM.dropR A a, ?_⟩
          have : (Multiset.replicate (a + 1) (0 + bs [])).filter (0 < ·) = 0 := by
            apply Multiset.filter_eq_nil.2
            intro x hx
            rw [Multiset.eq_of_mem_replicate hx]; simp
          rw [this]; simp
        · refine ⟨_, PM.mergeR A B a c d, ?_⟩
          rw [filter_rep _ _ (by simp), ← ms_mergeR]
          simp only [zero_add, bs_cons]
      · obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
        refine ⟨_, PM.decB A B a c, ?_⟩
        rw [filter_rep _ _ (by omega)]
        exact ms_mid A B a c
  · rintro ⟨q, hq, rfl⟩
    have hrow : ∀ (A B : W) (a b : ℕ), b + 1 + bs B ∈ ofP (A ++ (a, b) :: B) := by
      intro A B a b
      rw [ofP_append, ofP_cons]; simp [Multiset.replicate_succ]
    cases hq with
    | decA A B a b =>
      left; exact ⟨_, hrow A B (a+1) b, by rw [row_del, ms_mid]⟩
    | decB A B a b =>
      right
      refine ⟨b + 1 + 1 + bs B, by omega, ⟨_, hrow A B a (b+1), le_rfl⟩, ?_⟩
      rw [col_del A B a (b+1) _ (by omega) le_rfl, filter_rep _ _ (by omega)]
      exact (ms_mid A B a b).symm
    | dropL B b =>
      left; exact ⟨_, hrow [] q 0 b, by have := row_del [] q 0 b; simpa using this.symm⟩
    | dropR A a =>
      right
      refine ⟨1, le_rfl, ⟨_, hrow q [] a 0, by simp⟩, ?_⟩
      rw [col_del q [] a 0 1 (by simp) (by simp)]
      have : (Multiset.replicate (a + 1) (0 + bs [])).filter (0 < ·) = 0 := by
        apply Multiset.filter_eq_nil.2
        intro x hx
        rw [Multiset.eq_of_mem_replicate hx]; simp
      rw [this]; simp
    | mergeL A B a b b' =>
      left
      have e : A ++ (a, b) :: (0, b') :: B = (A ++ [(a, b)]) ++ (0, b') :: B := by simp
      rw [e]
      refine ⟨_, hrow (A ++ [(a, b)]) B 0 b', ?_⟩
      rw [row_del, ← ms_mergeL]; simp
    | mergeR A B a a' b =>
      right
      refine ⟨0 + 1 + bs ((a', b) :: B), by omega, ⟨_, hrow A _ a 0, le_rfl⟩, ?_⟩
      rw [col_del A _ a 0 _ (by omega) le_rfl, filter_rep _ _ (by simp), ← ms_mergeR]
      simp only [zero_add, bs_cons]

theorem exists_ofP : ∀ (n : ℕ) (s : Multiset ℕ), Multiset.card s < n → (∀ x ∈ s, 0 < x) →
    ∃ p, ofP p = s := by
  intro n
  induction n with
  | zero => intro s h; omega
  | succ n ih =>
    intro s hs hpos
    by_cases h0 : s = 0
    · exact ⟨[], h0.symm⟩
    obtain ⟨m, hm, hmax⟩ : ∃ m ∈ s, ∀ x ∈ s, x ≤ m := by
      obtain ⟨m, h1, h2⟩ := Finset.exists_max_image s.toFinset id
        (by rw [Finset.nonempty_iff_ne_empty]; simpa using h0)
      exact ⟨m, by simpa using h1, fun x hx => h2 x (by simpa using hx)⟩
    have hsplit := Multiset.filter_add_not (fun x => x = m) s
    have hc : 0 < s.count m := Multiset.count_pos.2 hm
    rw [Multiset.filter_eq'] at hsplit
    set r := s.filter (fun x => ¬ x = m) with hr
    have hcard := congrArg Multiset.card hsplit
    simp only [Multiset.card_add, Multiset.card_replicate] at hcard
    obtain ⟨q, hq⟩ := ih r (by omega) (fun x hx => hpos x (Multiset.mem_of_mem_filter hx))
    have hlt : bs q < m := by
      by_cases hq0 : q = []
      · subst hq0; exact hpos m hm
      · have h1 := bs_mem hq0
        rw [hq, hr, Multiset.mem_filter] at h1
        exact lt_of_le_of_ne (hmax _ h1.1) h1.2
    refine ⟨(s.count m - 1, m - bs q - 1) :: q, ?_⟩
    rw [ofP_cons, hq]
    simp only
    rw [show s.count m - 1 + 1 = s.count m by omega, show m - bs q - 1 + 1 + bs q = m by omega]
    exact hsplit

/-! ### Grundy values -/

theorem finite_options (s : Multiset ℕ) : {t | IsOption s t}.Finite := by
  apply Set.Finite.subset (Set.Finite.union (s.toFinset.finite_toSet.image fun a => s.erase a)
    ((Finset.range (s.sum + 1)).finite_toSet.image fun j => removeColumn s j))
  rintro t (⟨a, ha, rfl⟩ | ⟨j, hj, ⟨a, ha, hja⟩, rfl⟩)
  · left; exact ⟨a, by simpa using ha, rfl⟩
  · right
    refine ⟨j, ?_, rfl⟩
    have := Multiset.single_le_sum (fun x _ => Nat.zero_le x) a ha
    simp; omega

theorem mex_spec (e : ℕ) {s : Multiset ℕ} (hs : s ≠ 0) :
    (∀ t, IsOption s t → grundy e t ≠ grundy e s) ∧
    ∀ m, m < grundy e s → ∃ t, IsOption s t ∧ grundy e t = m := by
  have hd : grundy e s = sInf {n | ∀ t, IsOption s t → grundy e t ≠ n} := by
    rw [grundy, ite_eq_right hs]
  have hne : {n | ∀ t, IsOption s t → grundy e t ≠ n}.Nonempty := by
    obtain ⟨n, hn⟩ := ((finite_options s).image (grundy e)).infinite_compl.nonempty
    exact ⟨n, fun t ht h => hn ⟨t, ht, h⟩⟩
  constructor
  · rw [hd]; exact Nat.sInf_mem hne
  · intro m hm
    rw [hd] at hm
    have := Nat.notMem_of_lt_sInf hm
    simp only [Set.mem_ofPred_eq] at this
    push Not at this
    exact this

theorem grundy_eq_zero (e : ℕ) {s : Multiset ℕ} (hs : s ≠ 0) :
    grundy e s = 0 ↔ ∀ t, IsOption s t → grundy e t ≠ 0 := by
  obtain ⟨h1, h2⟩ := mex_spec e hs
  constructor
  · intro h t ht; rw [← h]; exact h1 t ht
  · intro h
    by_contra h0
    obtain ⟨t, ht, h3⟩ := h2 0 (by omega)
    exact h t ht h3

theorem grundy_eq_one (e : ℕ) {s : Multiset ℕ} (hs : s ≠ 0) :
    grundy e s = 1 ↔ (∃ t, IsOption s t ∧ grundy e t = 0) ∧ ∀ t, IsOption s t → grundy e t ≠ 1 := by
  obtain ⟨h1, h2⟩ := mex_spec e hs
  constructor
  · intro h; exact ⟨h2 0 (by omega), fun t ht => by rw [← h]; exact h1 t ht⟩
  · rintro ⟨⟨t, ht, h3⟩, h4⟩
    have h5 := h1 t ht
    by_contra h6
    obtain ⟨u, hu, h7⟩ := h2 1 (by omega)
    exact h4 u hu h7

theorem grundy_empty (e : ℕ) : grundy e 0 = e := by rw [grundy, ite_eq_left rfl]

theorem val0 (p : W) : grundy 0 (ofP p) = 0 ↔ Z p := by
  apply Z_zero (g := fun p => grundy 0 (ofP p))
  intro p
  by_cases hp : p = []
  · subst hp
    simp only [ofP_nil, grundy_empty, true_iff]
    intro q hq; have := PM_sz hq; simp [sz] at this
  · rw [grundy_eq_zero 0 (mt ofP_eq_zero.1 hp)]
    simp only [option_iff]
    exact ⟨fun h q hq => h _ ⟨q, hq, rfl⟩, by rintro h t ⟨q, hq, rfl⟩; exact h q hq⟩

theorem val1 {p : W} (hw : wt p % 2 = 0) : grundy 1 (ofP p) = 1 ↔ p = [] ∨ Hk p := by
  refine (main (g := fun p => grundy 1 (ofP p)) ?_ ?_ _ p (Nat.lt_succ_self _)).1 hw
  · intro p
    by_cases hp : p = []
    · subst hp; simp [grundy_empty]
    · rw [grundy_eq_zero 1 (mt ofP_eq_zero.1 hp)]
      simp only [option_iff]
      exact ⟨fun h => ⟨hp, fun q hq => h _ ⟨q, hq, rfl⟩⟩,
        by rintro ⟨-, h⟩ t ⟨q, hq, rfl⟩; exact h q hq⟩
  · intro p
    by_cases hp : p = []
    · subst hp; simp [grundy_empty]
    · simp only [hp, false_or]
      rw [grundy_eq_one 1 (mt ofP_eq_zero.1 hp)]
      simp only [option_iff]
      constructor
      · rintro ⟨⟨t, ⟨q, hq, rfl⟩, h⟩, h'⟩
        exact ⟨⟨q, hq, h⟩, fun q hq => h' _ ⟨q, hq, rfl⟩⟩
      · rintro ⟨⟨q, hq, h⟩, h'⟩
        exact ⟨⟨_, ⟨q, hq, rfl⟩, h⟩, by rintro t ⟨q, hq, rfl⟩; exact h' q hq⟩

theorem ofP_hook (b a : ℕ) : ofP [(0, b), (a, 0)] = (b + 2) ::ₘ Multiset.replicate (a + 1) 1 := by
  change Multiset.replicate 1 (b + 2) + (Multiset.replicate (a + 1) 1 + 0) = _
  rw [add_zero, Multiset.replicate_one, Multiset.singleton_add]

/-- **Conjecture 6 holds.** -/
theorem solution : Statement := by
  intro n lam hn
  obtain ⟨p, hp⟩ := exists_ofP _ lam.parts (Nat.lt_succ_self _) (fun x hx => lam.parts_pos hx)
  have hne : lam.parts ≠ 0 := by
    intro h
    have := lam.parts_sum
    rw [h] at this; simp at this; omega
  constructor
  · intro h
    simp only [conwayPair, Prod.mk.injEq] at h
    rw [← hp] at h hne ⊢
    have hZ := (val0 p).1 h.1
    rcases (val1 hZ.1).1 h.2 with rfl | ⟨b, a, hb, ha, rfl⟩
    · exact absurd rfl hne
    · exact ⟨a + 2, b + 2, by omega, by omega, by rw [Nat.even_iff]; omega,
        by rw [Nat.even_iff]; omega, by rw [ofP_hook]; rfl⟩
  · rintro ⟨r, c, hr, hc, hr2, hc2, e⟩
    rw [Nat.even_iff] at hr2 hc2
    have hH : Hk [(0, c - 2), (r - 2, 0)] := ⟨c - 2, r - 2, by omega, by omega, rfl⟩
    have e' : lam.parts = ofP [(0, c - 2), (r - 2, 0)] := by
      rw [e, ofP_hook, show c - 2 + 2 = c by omega, show r - 2 + 1 = r - 1 by omega]
    have hZ := Z_hook hH
    rw [e', conwayPair, (val0 _).2 hZ, (val1 hZ.1).2 (Or.inr hH)]

end Swarm
