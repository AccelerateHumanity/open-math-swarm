import Mathlib
namespace Swarm
open Finset

universe u

variable {𝕜 : Type} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- `(e n)` is a basis of `X` with biorthogonal functionals `(f n)`, in the sense of the paper:
the linear span of the `e n` is dense, `f i (e j) = δ_{ij}`, and both sequences are bounded. -/
def IsBasis (e : ℕ → X) (f : ℕ → StrongDual 𝕜 X) : Prop :=
  Dense (Submodule.span 𝕜 (Set.range e) : Set X) ∧
  (∀ i j, f i (e j) = if i = j then 1 else 0) ∧
  (∃ M : ℝ, ∀ n, ‖e n‖ ≤ M) ∧ (∃ M : ℝ, ∀ n, ‖f n‖ ≤ M)

/-- `A` is a greedy set of `x` (an element of `G(x, |A|)`): every coefficient of `x` with index
in `A` is at least as large in modulus as every coefficient with index outside `A`. -/
def IsGreedySet (f : ℕ → StrongDual 𝕜 X) (x : X) (A : Finset ℕ) : Prop :=
  ∀ i ∈ A, ∀ l ∉ A, ‖f l x‖ ≤ ‖f i x‖

/-- `k` is a greedy ordering of `x`: for every `m` the first `m` terms of `k` are distinct and form
a greedy set of `x`. The paper's `k_1, k_2, …` are `k 0, k 1, …` here. -/
def IsGreedyOrdering (f : ℕ → StrongDual 𝕜 X) (x : X) (k : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ((range m).image k).card = m ∧ IsGreedySet f x ((range m).image k)

/-- The `n`-th greedy Cesàro sum `C_n(x) = ∑_{j=1}^n ((n+1-j)/n) x*_{k_j}(x) x_{k_j}`. -/
noncomputable def cesaro (e : ℕ → X) (f : ℕ → StrongDual 𝕜 X) (x : X) (k : ℕ → ℕ) (n : ℕ) : X :=
  ∑ j ∈ Icc 1 n, ((((n : ℝ) + 1 - j) / n : ℝ) : 𝕜) • (f (k (j - 1)) x • e (k (j - 1)))

/-- `C`-Cesàro quasi-greedy. -/
def IsCQG (e : ℕ → X) (f : ℕ → StrongDual 𝕜 X) (C : ℝ) : Prop :=
  ∀ (x : X) (k : ℕ → ℕ), IsGreedyOrdering f x k → ∀ n : ℕ, 1 ≤ n →
    ‖cesaro e f x k n‖ ≤ C * ‖x‖

/-- `C`-de la Vallée-Poussin quasi-greedy. -/
def IsVPQG (e : ℕ → X) (f : ℕ → StrongDual 𝕜 X) (C : ℝ) : Prop :=
  ∀ (x : X) (k : ℕ → ℕ), IsGreedyOrdering f x k → ∀ n : ℕ, 1 ≤ n →
    ‖(2 : 𝕜) • cesaro e f x k (2 * n) - cesaro e f x k n‖ ≤ C * ‖x‖

/-- `C`-quasi-greedy: the projection onto every greedy set of `x` has norm at most `C ‖x‖`. -/
def IsQG (e : ℕ → X) (f : ℕ → StrongDual 𝕜 X) (C : ℝ) : Prop :=
  ∀ (x : X) (A : Finset ℕ), IsGreedySet f x A → ‖∑ i ∈ A, f i x • e i‖ ≤ C * ‖x‖

/-- Questions 1 and 2 of Berasategui, Berná, Dilworth and Kutzarova, "Summability methods for the
greedy algorithm in Banach spaces", arXiv:2504.13350, answered in the affirmative: for every
basis of a real or complex Banach space, (1) if it is Cesàro quasi-greedy or de la Vallée-Poussin
quasi-greedy, then it is quasi-greedy; (2) if it is 1-Cesàro quasi-greedy, then it is
`C`-quasi-greedy for some `C ≥ 1`. -/
def Statement : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (e : ℕ → X) (f : ℕ → StrongDual 𝕜 X), IsBasis e f →
    (((∃ C : ℝ, 0 < C ∧ IsCQG e f C) ∨ (∃ C : ℝ, 0 < C ∧ IsVPQG e f C)) →
      ∃ C : ℝ, 0 < C ∧ IsQG e f C) ∧
    (IsCQG e f 1 → ∃ C : ℝ, 1 ≤ C ∧ IsQG e f C)

/-! ### Greedy orderings with a prescribed beginning -/

/-- `k` is a greedy ordering of `x` up to place `N`. -/
def Pref (f : ℕ → StrongDual 𝕜 X) (x : X) (N : ℕ) (k : ℕ → ℕ) : Prop :=
  ∀ m ≤ N, ((range m).image k).card = m ∧ IsGreedySet f x ((range m).image k)

lemma Pref.succ {f : ℕ → StrongDual 𝕜 X} {x : X} {N : ℕ} {k : ℕ → ℕ} (h : Pref f x N k)
    (h1 : k N ∉ (range N).image k) (h2 : ∀ l ∉ (range N).image k, ‖f l x‖ ≤ ‖f (k N) x‖) :
    Pref f x (N + 1) k := by
  intro m hm
  rcases Nat.lt_or_ge m (N + 1) with h' | h'
  · exact h m (by omega)
  · obtain rfl : m = N + 1 := by omega
    obtain ⟨hc, hg⟩ := h N le_rfl
    rw [range_add_one, image_insert]
    refine ⟨by rw [card_insert_of_notMem h1, hc], ?_⟩
    intro i hi l hl
    rw [mem_insert, not_or] at hl
    rcases mem_insert.1 hi with rfl | hi
    · exact h2 l hl.2
    · exact hg i hi l hl.2

lemma Pref.congr {f : ℕ → StrongDual 𝕜 X} {x : X} {N : ℕ} {k k' : ℕ → ℕ} (h : Pref f x N k)
    (hk : ∀ j < N, k' j = k j) : Pref f x N k' := by
  intro m hm
  have : (range m).image k' = (range m).image k :=
    image_congr (fun j hj => hk j (by have := mem_range.1 (mem_coe.1 hj); omega))
  rw [this]; exact h m hm

lemma pref_of_set (f : ℕ → StrongDual 𝕜 X) (x : X) (n : ℕ) : ∀ P : Finset ℕ, P.card = n →
    IsGreedySet f x P → ∃ k, Pref f x n k ∧ (range n).image k = P := by
  induction n with
  | zero =>
    intro P hP _
    refine ⟨id, ?_, by simp [card_eq_zero.1 hP]⟩
    intro m hm
    obtain rfl : m = 0 := by omega
    simp [IsGreedySet]
  | succ n ih =>
    intro P hP hg
    obtain ⟨i, hi, hmin⟩ := P.exists_min_image (fun i => ‖f i x‖) (card_pos.1 (by omega))
    obtain ⟨k, hk, him⟩ := ih (P.erase i) (by rw [card_erase_of_mem hi]; omega) (by
      intro a ha l hl
      by_cases hli : l = i
      · subst hli; exact hmin a (mem_of_mem_erase ha)
      · exact hg a (mem_of_mem_erase ha) l (fun h => hl (mem_erase.2 ⟨hli, h⟩)))
    have himg : (range n).image (Function.update k n i) = P.erase i := by
      rw [← him]
      exact image_congr (fun j hj => Function.update_of_ne
        (by have := mem_range.1 (mem_coe.1 hj); omega) _ _)
    refine ⟨Function.update k n i, Pref.succ (hk.congr ?_) ?_ ?_, ?_⟩
    · intro j hj; exact Function.update_of_ne (by omega) _ _
    · rw [himg]; simp
    · rw [himg]
      intro l hl
      simp only [Function.update_self]
      by_cases hli : l = i
      · rw [hli]
      · exact hg i hi l (fun h => hl (mem_erase.2 ⟨hli, h⟩))
    · rw [range_add_one, image_insert, himg]; simp [insert_erase hi]

lemma pref_append {f : ℕ → StrongDual 𝕜 X} {x : X} {N : ℕ} {k : ℕ → ℕ} (h : Pref f x N k)
    (q : ℕ → ℕ) (n : ℕ) (hq : Set.InjOn q (range n)) (hd : ∀ j < n, q j ∉ (range N).image k)
    (hdom : ∀ j < n, ∀ l ∉ (range N).image k, ‖f l x‖ ≤ ‖f (q j) x‖) :
    Pref f x (N + n) (fun j => if j < N then k j else q (j - N)) := by
  set k' : ℕ → ℕ := fun j => if j < N then k j else q (j - N) with hk'
  have key : ∀ i ≤ n, Pref f x (N + i) k' := by
    intro i
    induction i with
    | zero => intro _; exact h.congr (fun j hj => by simp [hk', hj])
    | succ i ih =>
      intro hi
      have hval : k' (N + i) = q i := by simp [hk']
      have hsub : (range N).image k ⊆ (range (N + i)).image k' := by
        intro a ha
        obtain ⟨j, hj, rfl⟩ := mem_image.1 ha
        have := mem_range.1 hj
        exact mem_image.2 ⟨j, mem_range.2 (by omega), by simp [hk', this]⟩
      show Pref f x ((N + i) + 1) k'
      refine Pref.succ (ih (by omega)) ?_ ?_
      · rw [hval]
        intro hmem
        obtain ⟨j, hj, hje⟩ := mem_image.1 hmem
        have hj := mem_range.1 hj
        by_cases hjN : j < N
        · refine hd i (by omega) (mem_image.2 ⟨j, mem_range.2 hjN, ?_⟩)
          simpa [hk', hjN] using hje
        · have h1 : q (j - N) = q i := by simpa [hk', hjN] using hje
          have := hq (by simp; omega) (by simp; omega) h1
          omega
      · rw [hval]
        intro l hl
        exact hdom i (by omega) l (fun h => hl (hsub h))
  exact key n le_rfl

lemma pref_extend {f : ℕ → StrongDual 𝕜 X} {x : X}
    (hfin : ∀ δ : ℝ, 0 < δ → {i | δ ≤ ‖f i x‖}.Finite) {N : ℕ} {k : ℕ → ℕ} (h : Pref f x N k) :
    ∃ k', IsGreedyOrdering f x k' ∧ ∀ j < N, k' j = k j := by
  have hnext : ∀ S : Finset ℕ, ∃ i, i ∉ S ∧ ∀ l ∉ S, ‖f l x‖ ≤ ‖f i x‖ := by
    intro S
    by_cases hz : ∃ i ∉ S, 0 < ‖f i x‖
    · obtain ⟨i, hi, hpos⟩ := hz
      have hF := hfin _ hpos
      obtain ⟨a, ha, hmax⟩ := (hF.toFinset \ S).exists_max_image (fun i => ‖f i x‖)
        ⟨i, by simp [hi]⟩
      simp only [mem_sdiff, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ha hmax
      refine ⟨a, ha.2, fun l hl => ?_⟩
      by_cases hl2 : ‖f i x‖ ≤ ‖f l x‖
      · exact hmax l ⟨hl2, hl⟩
      · exact (not_le.1 hl2).le.trans ha.1
    · push Not at hz
      obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset S
      exact ⟨i, hi, fun l hl => (hz l hl).trans (norm_nonneg _)⟩
  choose o ho1 ho2 using hnext
  let S : ℕ → Finset ℕ := fun i => Nat.rec ((range N).image k) (fun _ T => insert (o T) T) i
  have hS : ∀ i, S (i + 1) = insert (o (S i)) (S i) := fun i => rfl
  let k' : ℕ → ℕ := fun j => if j < N then k j else o (S (j - N))
  have hval : ∀ i, k' (N + i) = o (S i) := by intro i; simp [k']
  have himg : ∀ i, (range (N + i)).image k' = S i := by
    intro i
    induction i with
    | zero =>
      exact image_congr (fun j hj => by
        have : j < N := mem_range.1 (mem_coe.1 hj)
        simp [k', this])
    | succ i ih => rw [← add_assoc, range_add_one, image_insert, ih, hval, hS]
  have hpref : ∀ i, Pref f x (N + i) k' := by
    intro i
    induction i with
    | zero => exact h.congr (fun j hj => by have hj : j < N := hj; simp [k', hj])
    | succ i ih =>
      show Pref f x ((N + i) + 1) k'
      refine Pref.succ ih ?_ ?_
      · rw [himg, hval]; exact ho1 _
      · rw [himg, hval]; exact ho2 _
  exact ⟨k', fun m => hpref m m (by omega), fun j hj => by simp [k', hj]⟩

/-! ### The working hypotheses -/

/-- The weights of the de la Vallée-Poussin sums, places counted from `0`. -/
noncomputable def vw (n j : ℕ) : ℝ := if j < n then 1 else (2 * n - j) / n

/-- What the proof uses. -/
structure Ctx (e : ℕ → X) (f : ℕ → StrongDual 𝕜 X) (α K : ℝ) : Prop where
  bi : ∀ i j, f i (e j) = if i = j then 1 else 0
  coord : ∀ (i : ℕ) (x : X) (c : 𝕜), ‖c‖ ≤ ‖f i x‖ → ‖c • e i‖ ≤ α * ‖x‖
  fin : ∀ (x : X) (δ : ℝ), 0 < δ → {i | δ ≤ ‖f i x‖}.Finite
  α0 : 0 ≤ α
  K0 : 0 ≤ K
  V : ∀ (x : X) (k : ℕ → ℕ), IsGreedyOrdering f x k → ∀ n : ℕ, 1 ≤ n →
    ‖∑ j ∈ range (2 * n), ((vw n j : ℝ) : 𝕜) • (f (k j) x • e (k j))‖ ≤ K * ‖x‖

lemma isGreedyOrdering_inj {f : ℕ → StrongDual 𝕜 X} {x : X} {k : ℕ → ℕ}
    (h : IsGreedyOrdering f x k) : Function.Injective k := by
  intro a b hab
  have := (h (max a b + 1)).1
  have hi := card_image_iff.1 (this.trans (card_range _).symm)
  exact hi (by simp) (by simp) hab

variable {e : ℕ → X} {f : ℕ → StrongDual 𝕜 X} {α K : ℝ}

lemma Ctx.coeff (h : Ctx e f α K) (A : Finset ℕ) (c : ℕ → 𝕜) (i : ℕ) :
    f i (∑ j ∈ A, c j • e j) = if i ∈ A then c i else 0 := by
  simp [map_sum, h.bi]

/-- The de la Vallée-Poussin inequality for a greedy set `P`, followed by a flat set
enumerated by `q`. -/
lemma Ctx.H (h : Ctx e f α K) (y : X) (τ : ℝ) (n : ℕ) (hn : 1 ≤ n) (P : Finset ℕ)
    (hP : P.card = n) (q : ℕ → ℕ) (hq : Set.InjOn q (range n)) (hd : ∀ j < n, q j ∉ P)
    (h1 : ∀ i ∈ P, τ ≤ ‖f i y‖) (h2 : ∀ j < n, ‖f (q j) y‖ = τ) (h3 : ∀ i ∉ P, ‖f i y‖ ≤ τ) :
    ‖∑ i ∈ P, f i y • e i +
      ∑ j ∈ range n, ((((n : ℝ) - j) / n : ℝ) : 𝕜) • (f (q j) y • e (q j))‖ ≤ K * ‖y‖ := by
  obtain ⟨k, hk, him⟩ := pref_of_set f y n P hP (fun i hi l hl => (h3 l hl).trans (h1 i hi))
  have ha := pref_append hk q n hq (by rwa [him])
    (by rw [him]; intro j hj l hl; rw [h2 j hj]; exact h3 l hl)
  obtain ⟨k', hk', hag⟩ := pref_extend (h.fin y) ha
  have hV := h.V y k' hk' n hn
  rw [two_mul, sum_range_add] at hV
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have e1 : ∑ j ∈ range n, ((vw n j : ℝ) : 𝕜) • (f (k' j) y • e (k' j)) = ∑ i ∈ P, f i y • e i := by
    rw [← him, sum_image]
    · refine sum_congr rfl fun j hj => ?_
      have hj := mem_range.1 hj
      rw [hag j (by omega)]
      simp [vw, hj]
    · exact card_image_iff.1 (by rw [him, hP, card_range])
  have e2 : ∑ j ∈ range n, ((vw n (n + j) : ℝ) : 𝕜) • (f (k' (n + j)) y • e (k' (n + j))) =
      ∑ j ∈ range n, ((((n : ℝ) - j) / n : ℝ) : 𝕜) • (f (q j) y • e (q j)) := by
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    rw [hag (n + j) (by omega)]
    have : vw n (n + j) = ((n : ℝ) - j) / n := by
      simp only [vw, not_lt.2 (Nat.le_add_right n j), ite_false]
      push_cast; ring
    simp [this]
  rwa [e1, e2] at hV

/-- The de la Vallée-Poussin inequality along a greedy ordering, with the weights carried by the
indices. -/
lemma Ctx.V' (h : Ctx e f α K) (x : X) (k : ℕ → ℕ) (hk : IsGreedyOrdering f x k) (n : ℕ)
    (hn : 1 ≤ n) : ∃ w : ℕ → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ (∀ j < n, w (k j) = 1) ∧
      ‖∑ i ∈ (range (2 * n)).image k, ((w i : ℝ) : 𝕜) • (f i x • e i)‖ ≤ K * ‖x‖ := by
  have hi := isGreedyOrdering_inj hk
  have hn0 : (0 : ℝ) < n := by positivity
  have hinv : ∀ j, Function.invFun k (k j) = j := Function.leftInverse_invFun hi
  refine ⟨fun i => max 0 (vw n (Function.invFun k i)), fun i => ⟨le_max_left _ _, ?_⟩, ?_, ?_⟩
  · refine max_le zero_le_one ?_
    unfold vw
    split_ifs with h'
    · exact le_rfl
    · rw [div_le_one hn0]
      have : (n : ℝ) ≤ (Function.invFun k i : ℕ) := by exact_mod_cast not_lt.1 h'
      linarith
  · intro j hj
    simp [hinv, vw, hj]
  · rw [sum_image (fun a _ b _ hab => hi hab)]
    have := h.V x k hk n hn
    convert this using 2
    refine sum_congr rfl fun j hj => ?_
    have hj : (j : ℝ) ≤ 2 * n := by exact_mod_cast (mem_range.1 hj).le
    have : 0 ≤ vw n j := by
      unfold vw
      split_ifs
      · exact zero_le_one
      · exact div_nonneg (by linarith) hn0.le
    simp only [hinv, max_eq_right this]

lemma norm_le_re_im (z : 𝕜) : ‖z‖ ≤ |RCLike.re z| + |RCLike.im z| := by
  have h : z = (RCLike.re z : 𝕜) + (RCLike.im z : 𝕜) * RCLike.I := (RCLike.re_add_im z).symm
  calc ‖z‖ = ‖(RCLike.re z : 𝕜) + (RCLike.im z : 𝕜) * RCLike.I‖ := by rw [← h]
    _ ≤ ‖(RCLike.re z : 𝕜)‖ + ‖(RCLike.im z : 𝕜) * RCLike.I‖ := norm_add_le _ _
    _ ≤ |RCLike.re z| + |RCLike.im z| * 1 := by
        rw [norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal]
        gcongr
        exact RCLike.norm_I_le_one
    _ = _ := by rw [mul_one]

lemma quad (A : Finset ℕ) (v : ℕ → X) (M : ℝ) (hM : ∀ B ⊆ A, ‖∑ i ∈ B, v i‖ ≤ M)
    (c : ℕ → 𝕜) (hc : ∀ i ∈ A, ‖c i‖ ≤ 1) : ‖∑ i ∈ A, c i • v i‖ ≤ 4 * M := by
  obtain ⟨g, hg1, hg2⟩ := exists_dual_vector'' 𝕜 (∑ i ∈ A, c i • v i)
  have hB : ∀ B ⊆ A, ‖∑ i ∈ B, g (v i)‖ ≤ M := by
    intro B hBA
    rw [← map_sum]
    calc ‖g (∑ i ∈ B, v i)‖ ≤ ‖g‖ * ‖∑ i ∈ B, v i‖ := g.le_opNorm _
      _ ≤ 1 * ‖∑ i ∈ B, v i‖ := by gcongr
      _ ≤ M := by rw [one_mul]; exact hM B hBA
  have habs : ∀ r : ℕ → ℝ, (∀ B ⊆ A, |∑ i ∈ B, r i| ≤ M) → ∑ i ∈ A, |r i| ≤ 2 * M := by
    intro r hr
    rw [← sum_filter_add_sum_filter_not A (fun i => 0 ≤ r i)]
    have h1 := (abs_le.1 (hr _ (filter_subset (fun i => 0 ≤ r i) A))).2
    have h2 := (abs_le.1 (hr _ (filter_subset (fun i => ¬ 0 ≤ r i) A))).1
    have e1 : ∑ i ∈ A with 0 ≤ r i, |r i| = ∑ i ∈ A with 0 ≤ r i, r i :=
      sum_congr rfl fun i hi => abs_of_nonneg (mem_filter.1 hi).2
    have e2 : ∑ i ∈ A with ¬ 0 ≤ r i, |r i| = - ∑ i ∈ A with ¬ 0 ≤ r i, r i := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i hi => abs_of_neg (not_le.1 (mem_filter.1 hi).2)
    linarith
  have hre := habs (fun i => RCLike.re (g (v i))) (fun B hBA => by
    rw [← map_sum]; exact (RCLike.abs_re_le_norm _).trans (hB B hBA))
  have him := habs (fun i => RCLike.im (g (v i))) (fun B hBA => by
    rw [← map_sum]; exact (RCLike.abs_im_le_norm _).trans (hB B hBA))
  have hn : ‖∑ i ∈ A, c i • v i‖ = ‖g (∑ i ∈ A, c i • v i)‖ := by
    rw [hg2]; simp
  rw [hn, map_sum]
  calc ‖∑ i ∈ A, g (c i • v i)‖ ≤ ∑ i ∈ A, ‖g (c i • v i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ A, (|RCLike.re (g (v i))| + |RCLike.im (g (v i))|) := by
        refine sum_le_sum fun i hi => ?_
        rw [map_smul, smul_eq_mul, norm_mul]
        calc ‖c i‖ * ‖g (v i)‖ ≤ 1 * ‖g (v i)‖ := by gcongr; exact hc i hi
          _ ≤ _ := by rw [one_mul]; exact norm_le_re_im _
    _ ≤ 4 * M := by rw [sum_add_distrib]; linarith

lemma exists_enum (Q : Finset ℕ) : ∃ q : ℕ → ℕ, Set.InjOn q (range Q.card) ∧
    (range Q.card).image q = Q := by
  obtain ⟨k, hk, him⟩ := pref_of_set (𝕜 := ℝ) (X := ℝ) (fun _ => 0) 0 Q.card Q rfl
    (by intro i _ l _; simp)
  exact ⟨k, card_image_iff.1 (by rw [him, card_range]), him⟩

lemma Ctx.half (h : Ctx e f α K) (y : X) (τ : ℝ) (n : ℕ) (hn : 1 ≤ n) (P Q : Finset ℕ)
    (hP : P.card = n) (hQ : Q.card = n) (hd : Disjoint P Q)
    (h1 : ∀ i ∈ P, ‖f i y‖ = τ) (h2 : ∀ i ∈ Q, ‖f i y‖ = τ) (h3 : ∀ i, ‖f i y‖ ≤ τ) :
    ‖(2 : 𝕜) • ∑ i ∈ P, f i y • e i + ((((n : ℝ) + 1) / n : ℝ) : 𝕜) • ∑ i ∈ Q, f i y • e i‖
      ≤ 2 * K * ‖y‖ := by
  obtain ⟨q, hq, him⟩ := exists_enum Q
  rw [hQ] at hq him
  have hmem : ∀ j < n, q j ∈ Q := fun j hj => him ▸ mem_image_of_mem q (mem_range.2 hj)
  have a1 := h.H y τ n hn P hP q hq (fun j hj hp => disjoint_left.1 hd hp (hmem j hj))
    (fun i hi => (h1 i hi).ge) (fun j hj => h2 _ (hmem j hj)) (fun i _ => h3 i)
  have a2 := h.H y τ n hn P hP (fun j => q (n - 1 - j))
    (fun a ha b hb hab => by
      simp only [coe_range, Set.mem_Iio] at ha hb
      have := hq (by simp; omega) (by simp; omega) hab
      omega)
    (fun j hj hp => disjoint_left.1 hd hp (hmem _ (by omega)))
    (fun i hi => (h1 i hi).ge) (fun j hj => h2 _ (hmem _ (by omega))) (fun i _ => h3 i)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hrefl : ∑ j ∈ range n, ((((n : ℝ) - j) / n : ℝ) : 𝕜) •
      (f (q (n - 1 - j)) y • e (q (n - 1 - j))) =
      ∑ j ∈ range n, ((((j : ℝ) + 1) / n : ℝ) : 𝕜) • (f (q j) y • e (q j)) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    have h1 : n - 1 - (n - 1 - j) = j := by omega
    have h2 : ((n - 1 - j : ℕ) : ℝ) = n - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hn]; simp
    rw [h1, h2]
    congr 3
    ring
  rw [hrefl] at a2
  have key : (2 : 𝕜) • ∑ i ∈ P, f i y • e i +
      ((((n : ℝ) + 1) / n : ℝ) : 𝕜) • ∑ i ∈ Q, f i y • e i =
      (∑ i ∈ P, f i y • e i +
        ∑ j ∈ range n, ((((n : ℝ) - j) / n : ℝ) : 𝕜) • (f (q j) y • e (q j))) +
      (∑ i ∈ P, f i y • e i +
        ∑ j ∈ range n, ((((j : ℝ) + 1) / n : ℝ) : 𝕜) • (f (q j) y • e (q j))) := by
    have : ((((n : ℝ) + 1) / n : ℝ) : 𝕜) • ∑ i ∈ Q, f i y • e i =
        ∑ j ∈ range n, ((((n : ℝ) - j) / n : ℝ) : 𝕜) • (f (q j) y • e (q j)) +
        ∑ j ∈ range n, ((((j : ℝ) + 1) / n : ℝ) : 𝕜) • (f (q j) y • e (q j)) := by
      rw [← him, sum_image hq, smul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [← add_smul, ← RCLike.ofReal_add]
      congr 3
      ring
    rw [this, two_smul]
    abel
  rw [key]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ 2 * K * ‖y‖ := by linarith

/-- Flat top parts are bounded. -/
lemma Ctx.flat (h : Ctx e f α K) (y : X) (τ : ℝ) (A : Finset ℕ)
    (h1 : ∀ i ∈ A, ‖f i y‖ = τ) (h3 : ∀ i, ‖f i y‖ ≤ τ) :
    ‖∑ i ∈ A, f i y • e i‖ ≤ (2 * K + α) * ‖y‖ := by
  have hy := norm_nonneg y
  have heven : ∀ A : Finset ℕ, (∀ i ∈ A, ‖f i y‖ = τ) → ∀ n, A.card = 2 * n →
      ‖∑ i ∈ A, f i y • e i‖ ≤ 2 * K * ‖y‖ := by
    intro A h1 n hA
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain rfl : A = ∅ := card_eq_zero.1 (by simpa using hA)
      simp only [sum_empty, norm_zero]
      have := h.K0; positivity
    obtain ⟨P, hPA, hP⟩ := exists_subset_card_eq (s := A) (n := n) (by omega)
    have hQ : (A \ P).card = n := by rw [card_sdiff_of_subset hPA]; omega
    have a1 := h.half y τ n hn P (A \ P) hP hQ disjoint_sdiff (fun i hi => h1 i (hPA hi))
      (fun i hi => h1 i (sdiff_subset hi)) h3
    have a2 := h.half y τ n hn (A \ P) P hQ hP sdiff_disjoint
      (fun i hi => h1 i (sdiff_subset hi)) (fun i hi => h1 i (hPA hi)) h3
    have hn0 : (0 : ℝ) < n := by positivity
    have key : ((2 + ((n : ℝ) + 1) / n : ℝ) : 𝕜) • ∑ i ∈ A, f i y • e i =
      ((2 : 𝕜) • ∑ i ∈ P, f i y • e i +
        ((((n : ℝ) + 1) / n : ℝ) : 𝕜) • ∑ i ∈ A \ P, f i y • e i) +
      ((2 : 𝕜) • ∑ i ∈ A \ P, f i y • e i +
        ((((n : ℝ) + 1) / n : ℝ) : 𝕜) • ∑ i ∈ P, f i y • e i) := by
      rw [← sum_sdiff hPA, RCLike.ofReal_add, add_smul, smul_add, smul_add]
      simp only [RCLike.ofReal_ofNat]
      abel
    have hle : ‖((2 + ((n : ℝ) + 1) / n : ℝ) : 𝕜) • ∑ i ∈ A, f i y • e i‖ ≤ 4 * K * ‖y‖ := by
      rw [key]
      exact (norm_add_le _ _).trans (by linarith)
    have hpos : 0 < ((n : ℝ) + 1) / n := by positivity
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (by linarith)] at hle
    nlinarith [norm_nonneg (∑ i ∈ A, f i y • e i)]
  rcases Nat.even_or_odd' A.card with ⟨n, hn | hn⟩
  · have := heven A h1 n hn
    nlinarith [h.α0]
  · obtain ⟨i, hi⟩ := card_pos.1 (show 0 < A.card by omega)
    have := heven (A.erase i) (fun j hj => h1 j (mem_of_mem_erase hj)) n
      (by rw [card_erase_of_mem hi]; omega)
    rw [← add_sum_erase A _ hi]
    have h2 := h.coord i y (f i y) le_rfl
    refine (norm_add_le _ _).trans ?_
    linarith

/-! ### Near unconditionality -/

lemma Ctx.top (h : Ctx e f α K) (z : X) (S : ℝ) (hS : 0 < S) (hz : ∀ i, ‖f i z‖ ≤ S)
    (A : Finset ℕ) (hA : ∀ i ∈ A, (1 - 1 / (8 * (2 * K + α + 1))) * S ≤ ‖f i z‖)
    (c : ℕ → 𝕜) (hc : ∀ i ∈ A, ‖c i‖ ≤ S) :
    ‖∑ i ∈ A, c i • e i‖ ≤ 8 * (2 * K + α + 1) * ‖z‖ := by
  have hK := h.K0
  have hα := h.α0
  set Q := 2 * K + α + 1 with hQ
  have hQ1 : 1 ≤ Q := by linarith
  set η := 1 / (8 * Q) with hη
  have hη0 : 0 < η := by positivity
  have hηQ : η * (8 * Q) = 1 := by rw [hη]; field_simp
  have hη1 : η < 1 := by nlinarith
  have hne : ∀ i ∈ A, 0 < ‖f i z‖ := fun i hi =>
    lt_of_lt_of_le (mul_pos (by linarith) hS) (hA i hi)
  set sg : ℕ → 𝕜 := fun i => f i z / (‖f i z‖ : 𝕜) with hsg
  have hsgn : ∀ i ∈ A, ‖sg i‖ = 1 := by
    intro i hi
    have := (hne i hi).ne'
    simp [hsg, this]
  have hsgm : ∀ i ∈ A, f i z = (‖f i z‖ : 𝕜) * sg i := by
    intro i hi
    have : (‖f i z‖ : 𝕜) ≠ 0 := by exact_mod_cast (hne i hi).ne'
    rw [hsg]; field_simp
  have hS' : (S : 𝕜) ≠ 0 := by exact_mod_cast hS.ne'
  set v : ℕ → X := fun i => ((S : 𝕜) * sg i) • e i with hv
  obtain ⟨B, hB, hmax⟩ := A.powerset.exists_max_image (fun B => ‖∑ i ∈ B, v i‖)
    ⟨∅, by simp⟩
  have hBA := mem_powerset.1 hB
  set M := ‖∑ i ∈ B, v i‖ with hM
  have hmax' : ∀ B' ⊆ A, ‖∑ i ∈ B', v i‖ ≤ M := fun B' hB' => hmax B' (mem_powerset.2 hB')
  have hz0 := norm_nonneg z
  -- flattening
  set d : ℕ → 𝕜 := fun i => (S : 𝕜) * sg i - f i z with hd
  have hdv : ∀ i ∈ A, d i • e i = (((S - ‖f i z‖) / S : ℝ) : 𝕜) • v i := by
    intro i hi
    rw [hv, smul_smul, hd]
    congr 1
    simp only []
    rw [hsgm i hi]
    push_cast
    have : ‖((‖f i z‖ : 𝕜)) * sg i‖ = ‖f i z‖ := by rw [← hsgm i hi]
    rw [this]
    field_simp
  have hdiff : ‖∑ i ∈ B, d i • e i‖ ≤ η * (4 * M) := by
    have e1 : ∑ i ∈ B, d i • e i =
        (η : 𝕜) • ∑ i ∈ B, (((S - ‖f i z‖) / S / η : ℝ) : 𝕜) • v i := by
      rw [smul_sum]
      refine sum_congr rfl fun i hi => ?_
      have h' : (((S - ‖f i z‖) / S : ℝ) : 𝕜) =
          (η : 𝕜) * (((S - ‖f i z‖) / S / η : ℝ) : 𝕜) := by
        rw [← RCLike.ofReal_mul]
        congr 1
        field_simp
      rw [hdv i (hBA hi), h', mul_smul]
    rw [e1, norm_smul, RCLike.norm_ofReal, abs_of_pos hη0]
    refine mul_le_mul_of_nonneg_left (quad B v M (fun B' hB' => hmax' B' (hB'.trans hBA)) _ ?_)
      hη0.le
    intro i hi
    have h1 := hA i (hBA hi)
    have h2 := hz i
    rw [RCLike.norm_ofReal, abs_of_nonneg (by
      have : 0 ≤ S - ‖f i z‖ := by linarith
      positivity), div_div, div_le_one (by positivity)]
    nlinarith
  have hy : ∀ i, f i (z + ∑ j ∈ B, d j • e j) = if i ∈ B then (S : 𝕜) * sg i else f i z := by
    intro i
    rw [map_add, h.coeff]
    split_ifs with hi
    · simp [hd]
    · simp
  have hyB : ∀ i ∈ B, ‖f i (z + ∑ j ∈ B, d j • e j)‖ = S := by
    intro i hi
    rw [hy, ite_eq_left hi, norm_mul, hsgn i (hBA hi), RCLike.norm_ofReal, abs_of_pos hS, mul_one]
  have hfl := h.flat (z + ∑ j ∈ B, d j • e j) S B hyB (by
    intro i
    by_cases hi : i ∈ B
    · exact (hyB i hi).le
    · rw [hy, ite_eq_right hi]; exact hz i)
  have e2 : ∑ i ∈ B, f i (z + ∑ j ∈ B, d j • e j) • e i = ∑ i ∈ B, v i :=
    sum_congr rfl fun i hi => by rw [hy, ite_eq_left hi]
  rw [e2] at hfl
  have hny : ‖z + ∑ j ∈ B, d j • e j‖ ≤ ‖z‖ + η * (4 * M) :=
    (norm_add_le _ _).trans (by linarith)
  have hM2 : M ≤ 2 * Q * ‖z‖ := by
    have : M ≤ Q * (‖z‖ + η * (4 * M)) := by
      refine hfl.trans ?_
      refine mul_le_mul (by linarith) hny (norm_nonneg _) (by linarith)
    have e3 : Q * (‖z‖ + η * (4 * M)) = Q * ‖z‖ + (η * (8 * Q)) * M / 2 := by ring
    rw [e3, hηQ] at this
    linarith
  have e4 : ∑ i ∈ A, c i • e i = ∑ i ∈ A, (c i / ((S : 𝕜) * sg i)) • v i := by
    refine sum_congr rfl fun i hi => ?_
    have : sg i ≠ 0 := by
      intro h0
      have := hsgn i hi
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    rw [hv, smul_smul]
    congr 1
    field_simp
  rw [e4]
  refine (quad A v M hmax' _ ?_).trans (by linarith)
  intro i hi
  rw [norm_div, norm_mul, hsgn i hi, RCLike.norm_ofReal, abs_of_pos hS, mul_one,
    div_le_one hS]
  exact hc i hi

lemma Ctx.near (h : Ctx e f α K) (s : ℝ) (hs : 0 < s) : ∃ N : ℝ, 0 ≤ N ∧
    ∀ (z : X) (S : ℝ), 0 < S → (∀ i, ‖f i z‖ ≤ S) → ∀ B : Finset ℕ,
      (∀ i ∈ B, s * S ≤ ‖f i z‖) → ∀ c : ℕ → 𝕜, (∀ i ∈ B, ‖c i‖ ≤ S) →
        ‖∑ i ∈ B, c i • e i‖ ≤ N * ‖z‖ := by
  have hK := h.K0
  have hα := h.α0
  set Q := 2 * K + α + 1 with hQ
  have hQ1 : 1 ≤ Q := by linarith
  have hη0 : 0 < 1 / (8 * Q) := by positivity
  have hη1 : 1 / (8 * Q) ≤ 1 / 8 := by
    apply one_div_le_one_div_of_le <;> linarith
  set ρ := 1 - 1 / (8 * Q) with hρ
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : ρ < 1 := by linarith
  have main : ∀ n : ℕ, ∃ N : ℝ, 0 ≤ N ∧
    ∀ (z : X) (S : ℝ), 0 < S → (∀ i, ‖f i z‖ ≤ S) → ∀ B : Finset ℕ,
      (∀ i ∈ B, ρ ^ n * S ≤ ‖f i z‖) → ∀ c : ℕ → 𝕜, (∀ i ∈ B, ‖c i‖ ≤ S) →
        ‖∑ i ∈ B, c i • e i‖ ≤ N * ‖z‖ := by
    intro n
    induction n with
    | zero =>
      refine ⟨8 * Q, by linarith, fun z S hS hz B hB c hc => ?_⟩
      refine h.top z S hS hz B (fun i hi => le_trans ?_ (hB i hi)) c hc
      have : ρ * S ≤ 1 * S := by gcongr
      rw [pow_zero]
      exact this
    | succ n ih =>
      obtain ⟨N, hN0, hN⟩ := ih
      refine ⟨8 * Q + N * (1 + 8 * Q) / ρ, by positivity, fun z S hS hz B hB c hc => ?_⟩
      have hfin := h.fin z (ρ * S) (by positivity)
      set A := hfin.toFinset with hA
      have hAm : ∀ i, i ∈ A ↔ ρ * S ≤ ‖f i z‖ := by intro i; simp [hA]
      have a1 := h.top z S hS hz A (fun i hi => (hAm i).1 hi) (fun i => f i z) (fun i _ => hz i)
      have a2 := h.top z S hS hz (B ∩ A) (fun i hi => (hAm i).1 (mem_inter.1 hi).2) c
        (fun i hi => hc i (mem_inter.1 hi).1)
      set z' := z - ∑ i ∈ A, f i z • e i with hz'
      have hzc : ∀ i, f i z' = if i ∈ A then 0 else f i z := by
        intro i
        rw [hz', map_sub, h.coeff]
        split_ifs <;> simp
      have hzn : ‖z'‖ ≤ (1 + 8 * Q) * ‖z‖ := by
        have := norm_sub_le z (∑ i ∈ A, f i z • e i)
        linarith
      have a3 := hN z' (ρ * S) (by positivity) (by
        intro i
        rw [hzc]
        split_ifs with hi
        · rw [norm_zero]; positivity
        · exact (not_le.1 (fun h' => hi ((hAm i).2 h'))).le) (B \ A) (by
        intro i hi
        obtain ⟨hi1, hi2⟩ := mem_sdiff.1 hi
        rw [hzc, ite_eq_right hi2]
        have := hB i hi1
        rw [pow_succ] at this
        linarith) (fun i => (ρ : 𝕜) * c i) (by
        intro i hi
        rw [norm_mul, RCLike.norm_ofReal, abs_of_pos hρ0]
        have := hc i (mem_sdiff.1 hi).1
        gcongr)
      have e1 : ∑ i ∈ B \ A, ((ρ : 𝕜) * c i) • e i = (ρ : 𝕜) • ∑ i ∈ B \ A, c i • e i := by
        rw [smul_sum]; exact sum_congr rfl fun i _ => by rw [smul_smul]
      rw [e1, norm_smul, RCLike.norm_ofReal, abs_of_pos hρ0] at a3
      have a4 : ‖∑ i ∈ B \ A, c i • e i‖ ≤ N * (1 + 8 * Q) / ρ * ‖z‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hρ0]
        have : N * ‖z'‖ ≤ N * ((1 + 8 * Q) * ‖z‖) := by gcongr
        linarith
      rw [← sum_inter_add_sum_sdiff B A]
      refine (norm_add_le _ _).trans ?_
      rw [add_mul]
      linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hs hρ1
  obtain ⟨N, hN0, hN⟩ := main n
  exact ⟨N, hN0, fun z S hS hz B hB c hc => hN z S hS hz B
    (fun i hi => le_trans (by gcongr) (hB i hi)) c hc⟩
end Swarm
