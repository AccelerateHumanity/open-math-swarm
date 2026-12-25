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
        rcases eq_or_ne (RCLike.I : 𝕜) 0 with h0 | h0
        · rw [h0, norm_zero]; exact zero_le_one
        · exact (RCLike.norm_I_of_ne_zero h0).le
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

/-! ### Truncation quasi-greediness -/

lemma greedy_anti {x : X} {k : ℕ → ℕ} (hk : IsGreedyOrdering f x k) {j : ℕ} {l : ℕ}
    (hl : ∀ i < j + 1, k i ≠ l) : ‖f l x‖ ≤ ‖f (k j) x‖ :=
  (hk (j + 1)).2 (k j) (mem_image_of_mem k (by simp)) l (by
    intro h'
    obtain ⟨i, hi, hil⟩ := mem_image.1 h'
    exact hl i (mem_range.1 hi) hil)

lemma greedy_anti' {x : X} {k : ℕ → ℕ} (hk : IsGreedyOrdering f x k) {i j : ℕ} (hij : i ≤ j) :
    ‖f (k j) x‖ ≤ ‖f (k i) x‖ := by
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  · exact greedy_anti hk (fun a ha h' => by have := isGreedyOrdering_inj hk h'; omega)

/-- Removal of the (at most `n`) coefficients that exceed `τ`, when `q` enumerates `L` indices,
`L` their number, at which the modulus of the coefficient is `τ`. -/
lemma Ctx.kill (h : Ctx e f α K) (y : X) (τ : ℝ) (n : ℕ) (P : Finset ℕ)
    (hP : P.card = n) (q : ℕ → ℕ) (hq : Set.InjOn q (range n)) (hd : ∀ j < n, q j ∉ P)
    (h1 : ∀ i ∈ P, τ ≤ ‖f i y‖) (h2 : ∀ j < n, ‖f (q j) y‖ = τ) (h3 : ∀ i ∉ P, ‖f i y‖ ≤ τ)
    (hτ : 0 ≤ τ) :
    ∃ z, ‖z‖ ≤ (1 + K) * ‖y‖ ∧ (∀ i, ‖f i z‖ ≤ τ) ∧
      ∀ i ∉ P, (∀ j < n, q j ≠ i) → f i z = f i y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : P = ∅ := card_eq_zero.1 hP
    refine ⟨y, ?_, fun i => h3 i (by simp), fun _ _ _ => rfl⟩
    nlinarith [h.K0, norm_nonneg y]
  have hH := h.H y τ n hn P hP q hq hd h1 h2 h3
  set W := ∑ i ∈ P, f i y • e i +
      ∑ j ∈ range n, ((((n : ℝ) - j) / n : ℝ) : 𝕜) • (f (q j) y • e (q j)) with hW
  have hcoef : ∀ i, f i W = (if i ∈ P then f i y else 0) +
      ∑ j ∈ range n, (((((n : ℝ) - j) / n : ℝ) : 𝕜) * f (q j) y) * (if i = q j then 1 else 0) := by
    intro i
    rw [hW, map_add, h.coeff, map_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, h.bi, smul_eq_mul, smul_eq_mul, mul_assoc]
  have hout : ∀ i ∉ P, (∀ j < n, q j ≠ i) → f i (y - W) = f i y := by
    intro i hi hj
    rw [map_sub, hcoef, ite_eq_right hi, sum_eq_zero, add_zero, sub_zero]
    intro j hj'
    rw [ite_eq_right (fun h' => hj j (mem_range.1 hj') h'.symm), mul_zero]
  refine ⟨y - W, ?_, ?_, hout⟩
  · have := norm_sub_le y W
    linarith
  intro i
  by_cases hi : i ∈ P
  · have : f i (y - W) = 0 := by
      rw [map_sub, hcoef, ite_eq_left hi, sum_eq_zero, add_zero, sub_self]
      intro j hj'
      rw [ite_eq_right (fun h' : i = q j => hd j (mem_range.1 hj') (by rw [← h']; exact hi)), mul_zero]
    rw [this, norm_zero]; exact hτ
  by_cases hj : ∃ j < n, q j = i
  · obtain ⟨j, hj, rfl⟩ := hj
    have : f (q j) (y - W) = (((1 - ((n : ℝ) - j) / n) : ℝ) : 𝕜) * f (q j) y := by
      rw [map_sub, hcoef, ite_eq_right hi, zero_add, sum_eq_single j]
      · rw [ite_eq_left rfl, mul_one, RCLike.ofReal_sub, RCLike.ofReal_one, sub_mul, one_mul]
      · intro b hb hbj
        rw [ite_eq_right, mul_zero]
        intro h'
        exact hbj (hq (by simpa using hb) (by simpa using hj) h'.symm)
      · intro h'; exact absurd (mem_range.2 hj) h'
    have hn0 : (0 : ℝ) < n := by positivity
    have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    have e1 : 1 - ((n : ℝ) - j) / n = j / n := by field_simp; ring
    rw [this, norm_mul, h2 j hj, e1, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    have : (j : ℝ) / n ≤ 1 := (div_le_one hn0).2 hjn
    nlinarith
  · push Not at hj
    rw [hout i hi hj]; exact h3 i hi

lemma Ctx.tqg (h : Ctx e f α K) : ∃ T : ℝ, 0 ≤ T ∧ ∀ (m : ℕ) (x : X) (k : ℕ → ℕ),
    IsGreedyOrdering f x k → ∀ t : ℝ, (∀ j < m, t ≤ ‖f (k j) x‖) → ∀ c : ℕ → 𝕜,
      (∀ j < m, ‖c j‖ ≤ t) → ‖∑ j ∈ range m, c j • e (k j)‖ ≤ T * ‖x‖ := by
  have hK := h.K0
  have hα := h.α0
  obtain ⟨N2, hN20, hN2⟩ := h.near (1 / 2) (by norm_num)
  set R : ℝ := 8 * (N2 + 1) * (1 + K) with hR
  have hR8 : 8 ≤ R := by nlinarith [mul_nonneg hN20 hK]
  obtain ⟨N3, hN30, hN3⟩ := h.near (1 / R) (by positivity)
  set T : ℝ := 4 * (α + N2 * (1 + K) ^ 2 + N3 * (1 + K)) with hT
  have hT0 : 0 ≤ T := by positivity
  refine ⟨T, hT0, fun m => ?_⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro x k hk t ht c hc
  have hx := norm_nonneg x
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [range_zero, sum_empty, norm_zero]; positivity
  have hinj := isGreedyOrdering_inj hk
  set t0 := ‖f (k (m - 1)) x‖ with ht0
  have htt : t ≤ t0 := ht (m - 1) (by omega)
  have hc' : ∀ j < m, ‖c j‖ ≤ t0 := fun j hj => (hc j hj).trans htt
  have hge : ∀ j < m, t0 ≤ ‖f (k j) x‖ := fun j hj => greedy_anti' hk (by omega)
  rcases (norm_nonneg (f (k (m - 1)) x)).eq_or_lt with h0 | hpos
  · rw [sum_eq_zero]
    · rw [norm_zero]; positivity
    · intro j hj
      have := hc' j (mem_range.1 hj)
      rw [ht0, ← h0] at this
      rw [norm_le_zero_iff.1 this, zero_smul]
  rw [← ht0] at hpos
  have hex : ∃ j, ‖f (k j) x‖ ≤ 2 * t0 := ⟨m - 1, by rw [← ht0]; linarith⟩
  classical
  set p := Nat.find hex with hp
  have hpm : p < m := by
    have : p ≤ m - 1 := Nat.find_min' hex (by rw [← ht0]; linarith)
    omega
  have hp1 : ‖f (k p) x‖ ≤ 2 * t0 := Nat.find_spec hex
  have hp2 : ∀ j < p, 2 * t0 < ‖f (k j) x‖ := fun j hj => not_le.1 (Nat.find_min hex hj)
  have hp3 : ∀ l, (∀ j < p, k j ≠ l) → ‖f l x‖ ≤ 2 * t0 := by
    intro l hl
    by_cases hlp : k p = l
    · rw [← hlp]; exact hp1
    · refine (greedy_anti hk (j := p) (fun i hi => ?_)).trans hp1
      rcases Nat.lt_or_ge i p with h' | h'
      · exact hl i h'
      · obtain rfl : i = p := by omega
        exact hlp
  -- the part above `2 t0`
  have b1 : ‖∑ j ∈ range p, c j • e (k j)‖ ≤ T / 2 * ‖x‖ := by
    have := ih p hpm x k hk (2 * t0) (fun j hj => (hp2 j hj).le) (fun j => (2 : 𝕜) * c j)
      (fun j hj => by
        rw [norm_mul, RCLike.norm_ofNat]
        have := hc' j (by omega)
        linarith)
    have e1 : ∑ j ∈ range p, ((2 : 𝕜) * c j) • e (k j) =
        (2 : 𝕜) • ∑ j ∈ range p, c j • e (k j) := by
      rw [smul_sum]; exact sum_congr rfl fun j _ => by rw [smul_smul]
    rw [e1, norm_smul, RCLike.norm_ofNat] at this
    linarith
  obtain ⟨n, hn1, hn2⟩ : ∃ n, p ≤ 2 * n ∧ 2 * n ≤ p + 1 := ⟨(p + 1) / 2, by omega, by omega⟩
  -- the possible single place `p`
  have b2 : ‖∑ j ∈ Ico p (2 * n), c j • e (k j)‖ ≤ α * ‖x‖ := by
    rcases hn1.eq_or_lt with h' | h'
    · rw [← h', Ico_self, sum_empty, norm_zero]; positivity
    · have : 2 * n = p + 1 := by omega
      rw [this, Nat.Ico_succ_singleton, sum_singleton]
      exact h.coord _ x _ ((hc' p hpm).trans (hge p hpm))
  -- the rest
  have b3 : ‖∑ j ∈ Ico (2 * n) m, c j • e (k j)‖ ≤
      (N2 * (1 + K) ^ 2 + N3 * (1 + K) + T / 4) * ‖x‖ := by
    have hinv : ∀ j, Function.invFun k (k j) = j := Function.leftInverse_invFun hinj
    have tr : ∑ j ∈ Ico (2 * n) m, c j • e (k j) =
        ∑ i ∈ (Ico (2 * n) m).image k, c (Function.invFun k i) • e i := by
      rw [sum_image (fun a _ b _ hab => hinj hab)]
      exact sum_congr rfl fun j _ => by rw [hinv]
    have use : ∀ (N s S : ℝ) (z : X), (∀ (z : X) (S : ℝ), 0 < S → (∀ i, ‖f i z‖ ≤ S) →
        ∀ B : Finset ℕ, (∀ i ∈ B, s * S ≤ ‖f i z‖) → ∀ c : ℕ → 𝕜, (∀ i ∈ B, ‖c i‖ ≤ S) →
        ‖∑ i ∈ B, c i • e i‖ ≤ N * ‖z‖) → t0 ≤ S → s * S = t0 → (∀ i, ‖f i z‖ ≤ S) →
        (∀ j, 2 * n ≤ j → j < m → f (k j) z = f (k j) x) →
        ‖∑ j ∈ Ico (2 * n) m, c j • e (k j)‖ ≤ N * ‖z‖ := by
      intro N s S z hN hS hsS hz hag
      rw [tr]
      refine hN z S (by linarith) hz _ ?_ _ ?_
      · intro i hi
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
        obtain ⟨hj1, hj2⟩ := mem_Ico.1 hj
        rw [hag j hj1 hj2, hsS]; exact hge j hj2
      · intro i hi
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
        rw [hinv]; exact (hc' j (mem_Ico.1 hj).2).trans hS
    have hN3x : 0 ≤ N3 * (1 + K) * ‖x‖ := by positivity
    have hN2x : 0 ≤ N2 * (1 + K) ^ 2 * ‖x‖ := by positivity
    have hTx : 0 ≤ T / 4 * ‖x‖ := by positivity
    rcases Nat.eq_zero_or_pos n with hn | hn
    · have hp0 : p = 0 := by omega
      have := use N2 (1 / 2) (2 * t0) x hN2 (by linarith) (by ring)
        (fun i => hp3 i (by intro j hj; omega)) (fun _ _ _ => rfl)
      refine this.trans ?_
      have h1 : N2 * ‖x‖ ≤ N2 * (1 + K) ^ 2 * ‖x‖ := by
        have : 1 ≤ (1 + K) ^ 2 := by nlinarith
        have h2 : N2 * 1 ≤ N2 * (1 + K) ^ 2 := by gcongr
        nlinarith
      rw [add_mul, add_mul]; linarith
    obtain ⟨w, hw01, hw1, hwn⟩ := h.V' x k hk n hn
    set Vx := ∑ i ∈ (range (2 * n)).image k, ((w i : ℝ) : 𝕜) • (f i x • e i) with hVx
    have hVc : ∀ i, f i Vx = if i ∈ (range (2 * n)).image k then ((w i : ℝ) : 𝕜) * f i x
        else 0 := by
      intro i
      rw [hVx, ← h.coeff (e := e) _ (fun i => ((w i : ℝ) : 𝕜) * f i x)]
      congr 1
      exact sum_congr rfl fun i _ => by rw [smul_smul]
    have hun : ‖x - Vx‖ ≤ (1 + K) * ‖x‖ := by
      have := norm_sub_le x Vx
      linarith
    have hu1 : ∀ i, ‖f i (x - Vx)‖ ≤ ‖f i x‖ := by
      intro i
      rw [map_sub, hVc]
      split_ifs
      · have e1 : f i x - ((w i : ℝ) : 𝕜) * f i x = ((1 - w i : ℝ) : 𝕜) * f i x := by
          push_cast; ring
        rw [e1, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (by linarith [(hw01 i).2])]
        nlinarith [norm_nonneg (f i x), (hw01 i).1]
      · rw [sub_zero]
    have hu2 : ∀ j < n, f (k j) (x - Vx) = 0 := by
      intro j hj
      rw [map_sub, hVc, ite_eq_left (mem_image_of_mem k (mem_range.2 (by omega))), hw1 j hj]
      simp
    have hu3 : ∀ j, 2 * n ≤ j → f (k j) (x - Vx) = f (k j) x := by
      intro j hj
      rw [map_sub, hVc, ite_eq_right, sub_zero]
      intro h'
      obtain ⟨a, ha, hab⟩ := mem_image.1 h'
      have := mem_range.1 ha
      have := hinj hab
      omega
    by_cases hcase : ‖f (k (n - 1)) x‖ ≤ R * t0
    · have := use N3 (1 / R) (R * t0) (x - Vx) hN3 (by nlinarith) (by field_simp) (by
        intro i
        by_cases hi : ∃ j < n, k j = i
        · obtain ⟨j, hj, rfl⟩ := hi
          rw [hu2 j hj, norm_zero]; positivity
        · push Not at hi
          exact (hu1 i).trans ((greedy_anti hk (fun a ha => hi a (by omega))).trans hcase))
        (fun j hj _ => hu3 j hj)
      have h1 : N3 * ‖x - Vx‖ ≤ N3 * ((1 + K) * ‖x‖) := by gcongr
      rw [add_mul, add_mul]; linarith
    · -- the first `n` places become cheap filling at height `2 t0`
      have hcase := (not_le.1 hcase).le
      set J := ∑ j ∈ range n, ((2 * t0 : ℝ) : 𝕜) • e (k j) with hJ
      have hJn : ‖J‖ ≤ 2 * T / R * ‖x‖ := by
        have := ih n (by omega) x k hk (R * t0)
          (fun j hj => hcase.trans (greedy_anti' hk (by omega)))
          (fun _ => ((R * t0 : ℝ) : 𝕜))
          (fun j _ => by rw [RCLike.norm_ofReal, abs_of_nonneg (by positivity)])
        have e1 : ∑ j ∈ range n, ((R * t0 : ℝ) : 𝕜) • e (k j) = ((R / 2 : ℝ) : 𝕜) • J := by
          rw [hJ, smul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [smul_smul, ← RCLike.ofReal_mul]
          congr 2
          ring
        rw [e1, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)] at this
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      have hJc : ∀ i, f i J = if i ∈ (range n).image k then ((2 * t0 : ℝ) : 𝕜) else 0 := by
        intro i
        rw [← h.coeff (e := e) ((range n).image k) (fun _ => ((2 * t0 : ℝ) : 𝕜)) i, hJ,
          sum_image (fun a _ b _ hab => hinj hab)]
      set y := x - Vx + J with hy
      have hyn : ‖y‖ ≤ (1 + K + 2 * T / R) * ‖x‖ := by
        have := norm_add_le (x - Vx) J
        rw [add_mul]; linarith
      have hy1 : ∀ j < n, f (k j) y = ((2 * t0 : ℝ) : 𝕜) := by
        intro j hj
        rw [hy, map_add, hu2 j hj, hJc, ite_eq_left (mem_image_of_mem k (mem_range.2 hj)), zero_add]
      have hy1n : ∀ j < n, ‖f (k j) y‖ = 2 * t0 := by
        intro j hj
        rw [hy1 j hj, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
      have hy2 : ∀ i, (∀ j < n, k j ≠ i) → f i y = f i (x - Vx) := by
        intro i hi
        rw [hy, map_add, hJc, ite_eq_right, add_zero]
        intro h'
        obtain ⟨a, ha, hab⟩ := mem_image.1 h'
        exact hi a (mem_range.1 ha) hab
      set P := ((Ico n p).image k).filter (fun i => 2 * t0 < ‖f i y‖) with hPdef
      have hPc : P.card ≤ n := by
        refine (card_filter_le _ _).trans (card_image_le.trans ?_)
        rw [Nat.card_Ico]; omega
      have hPmem : ∀ i ∈ P, ∃ j, n ≤ j ∧ j < p ∧ k j = i := by
        intro i hi
        obtain ⟨j, hj, hji⟩ := mem_image.1 (mem_filter.1 hi).1
        exact ⟨j, (mem_Ico.1 hj).1, (mem_Ico.1 hj).2, hji⟩
      obtain ⟨z, hz1, hz2, hz3⟩ := h.kill y (2 * t0) P.card P rfl k hinj.injOn
        (by
          intro j hj hjP
          obtain ⟨a, ha, _, hab⟩ := hPmem _ hjP
          have := hinj hab
          omega)
        (fun i hi => (mem_filter.1 hi).2.le)
        (fun j hj => hy1n j (by omega))
        (by
          intro i hi
          by_cases h1 : ∃ j < n, k j = i
          · obtain ⟨j, hj, rfl⟩ := h1
            exact (hy1n j hj).le
          push Not at h1
          by_cases h2 : ∃ j < p, k j = i
          · obtain ⟨j, hj, rfl⟩ := h2
            have hnj : n ≤ j := by
              by_contra h'
              exact h1 j (by omega) rfl
            by_contra h'
            exact hi (mem_filter.2 ⟨mem_image_of_mem k (mem_Ico.2 ⟨hnj, hj⟩), not_le.1 h'⟩)
          push Not at h2
          rw [hy2 i h1]
          exact (hu1 i).trans (hp3 i h2)) (by positivity)
      have := use N2 (1 / 2) (2 * t0) z hN2 (by linarith) (by ring) hz2 (by
        intro j hj _
        have hne : ∀ a < n, k a ≠ k j := fun a ha hab => by have := hinj hab; omega
        rw [hz3 (k j) ?_ (fun a ha => hne a (by omega)), hy2 _ hne, hu3 j hj]
        intro hjP
        obtain ⟨a, _, ha, hab⟩ := hPmem _ hjP
        have := hinj hab
        omega)
      have h1 : N2 * ‖z‖ ≤ N2 * ((1 + K) * ((1 + K + 2 * T / R) * ‖x‖)) := by
        gcongr
        exact hz1.trans (by gcongr)
      have h2 : N2 * (1 + K) * (2 * T / R) ≤ T / 4 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity), hR]
        nlinarith [mul_nonneg hT0 (by linarith : (0 : ℝ) ≤ 1 + K)]
      have h3 : N2 * ((1 + K) * ((1 + K + 2 * T / R) * ‖x‖)) =
        N2 * (1 + K) ^ 2 * ‖x‖ + N2 * (1 + K) * (2 * T / R) * ‖x‖ := by ring
      have h4 : N2 * (1 + K) * (2 * T / R) * ‖x‖ ≤ T / 4 * ‖x‖ := by gcongr
      rw [add_mul, add_mul]; linarith
  have split : ∑ j ∈ range m, c j • e (k j) = ∑ j ∈ range p, c j • e (k j) +
      ∑ j ∈ Ico p (2 * n), c j • e (k j) + ∑ j ∈ Ico (2 * n) m, c j • e (k j) := by
    rw [range_eq_Ico, range_eq_Ico, sum_Ico_consecutive _ (Nat.zero_le p) hn1,
      sum_Ico_consecutive _ (Nat.zero_le _) (by omega)]
  rw [split]
  refine (norm_add₃_le).trans ?_
  have : T * ‖x‖ = T / 2 * ‖x‖ + α * ‖x‖ +
      (N2 * (1 + K) ^ 2 + N3 * (1 + K) + T / 4) * ‖x‖ := by rw [hT]; ring
  linarith

/-! ### Quasi-greediness -/

lemma Ctx.qg_even (h : Ctx e f α K) (T : ℝ) (hT0 : 0 ≤ T)
    (hT : ∀ (m : ℕ) (x : X) (k : ℕ → ℕ),
    IsGreedyOrdering f x k → ∀ t : ℝ, (∀ j < m, t ≤ ‖f (k j) x‖) → ∀ c : ℕ → 𝕜,
      (∀ j < m, ‖c j‖ ≤ t) → ‖∑ j ∈ range m, c j • e (k j)‖ ≤ T * ‖x‖)
    (x : X) (k : ℕ → ℕ) (hk : IsGreedyOrdering f x k) (n : ℕ) :
    ‖∑ j ∈ range (2 * n), f (k j) x • e (k j)‖ ≤ (K + K * (1 + K + T) + 2 * T) * ‖x‖ := by
  have hK := h.K0
  have hx := norm_nonneg x
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [mul_zero, range_zero, sum_empty, norm_zero]; positivity
  have hinj := isGreedyOrdering_inj hk
  obtain ⟨w, hw01, hw1, hwn⟩ := h.V' x k hk n hn
  rw [sum_image (fun a _ b _ hab => hinj hab)] at hwn
  set t := ‖f (k (2 * n - 1)) x‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  have hge : ∀ j < 2 * n, t ≤ ‖f (k j) x‖ := fun j hj => greedy_anti' hk (by omega)
  -- unimodular signs (or zero)
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → 𝕜, ∀ j, ‖σ j‖ = 1 ∧ f (k j) x = (‖f (k j) x‖ : 𝕜) * σ j := by
    refine ⟨fun j => if f (k j) x = 0 then 1 else f (k j) x / (‖f (k j) x‖ : 𝕜), fun j => ?_⟩
    by_cases h0 : f (k j) x = 0
    · simp [h0]
    · have h1 : ‖f (k j) x‖ ≠ 0 := norm_ne_zero_iff.2 h0
      have h2 : (‖f (k j) x‖ : 𝕜) ≠ 0 := by exact_mod_cast h1
      simp only [h0, ite_false]
      refine ⟨by simp [h1], by field_simp⟩
  -- coefficients of the modified vector on the first `2 n` places
  set b : ℕ → 𝕜 := fun j =>
    (((1 - w (k j)) * ‖f (k j) x‖ + w (k j) * t : ℝ) : 𝕜) * σ j with hb
  set Fl := ∑ j ∈ range (2 * n), (((w (k j) * t : ℝ) : 𝕜) * σ j) • e (k j) with hFl
  have hFln : ‖Fl‖ ≤ T * ‖x‖ := by
    refine hT (2 * n) x k hk t hge _ (fun j _ => ?_)
    rw [norm_mul, (hσ j).1, mul_one, RCLike.norm_ofReal,
      abs_of_nonneg (mul_nonneg (hw01 _).1 ht0)]
    nlinarith [(hw01 (k j)).2]
  set Vx := ∑ j ∈ range (2 * n), ((w (k j) : ℝ) : 𝕜) • (f (k j) x • e (k j)) with hVx
  set y := x - Vx + Fl with hy
  have hyn : ‖y‖ ≤ (1 + K + T) * ‖x‖ := by
    have h1 := norm_add_le (x - Vx) Fl
    have h2 := norm_sub_le x Vx
    rw [add_mul, add_mul]; linarith
  have hsumc : ∀ (g : ℕ → 𝕜) (i : ℕ), f i (∑ j ∈ range (2 * n), g j • e (k j)) =
      ∑ j ∈ range (2 * n), if i = k j then g j else 0 := by
    intro g i
    simp [map_sum, h.bi]
  have hsum1 : ∀ (g : ℕ → 𝕜) (j : ℕ), j < 2 * n →
      f (k j) (∑ j ∈ range (2 * n), g j • e (k j)) = g j := by
    intro g j hj
    rw [hsumc, sum_eq_single j]
    · simp
    · intro a _ haj
      rw [ite_eq_right]
      intro h'; exact haj (hinj h').symm
    · intro h'; exact absurd (mem_range.2 hj) h'
  have hsum2 : ∀ (g : ℕ → 𝕜) (i : ℕ), (∀ j < 2 * n, k j ≠ i) →
      f i (∑ j ∈ range (2 * n), g j • e (k j)) = 0 := by
    intro g i hi
    rw [hsumc]
    refine sum_eq_zero fun j hj => ?_
    rw [ite_eq_right]
    intro h'; exact hi j (mem_range.1 hj) h'.symm
  have hVx' : Vx = ∑ j ∈ range (2 * n), (((w (k j) : ℝ) : 𝕜) * f (k j) x) • e (k j) :=
    sum_congr rfl fun j _ => by rw [smul_smul]
  have hyb : ∀ j < 2 * n, f (k j) y = b j := by
    intro j hj
    rw [hy, map_add, map_sub, hVx', hFl, hsum1 _ j hj, hsum1 _ j hj, hb]
    simp only []
    generalize hr : ‖f (k j) x‖ = r
    have h1 := (hσ j).2
    rw [hr] at h1
    rw [h1]
    push_cast
    ring
  have hbn : ∀ j, ‖b j‖ = (1 - w (k j)) * ‖f (k j) x‖ + w (k j) * t := by
    intro j
    have h1 := hw01 (k j)
    rw [hb, norm_mul, (hσ j).1, mul_one, RCLike.norm_ofReal, abs_of_nonneg]
    have : 0 ≤ (1 - w (k j)) * ‖f (k j) x‖ := mul_nonneg (by linarith) (norm_nonneg _)
    have := mul_nonneg h1.1 ht0
    linarith
  have hbt : ∀ j < 2 * n, t ≤ ‖b j‖ := by
    intro j hj
    rw [hbn]
    have h1 := hw01 (k j)
    have := mul_le_mul_of_nonneg_left (hge j hj) (by linarith : 0 ≤ 1 - w (k j))
    linarith
  have hH := h.H y t n hn ((Ico n (2 * n)).image k)
    (by rw [card_image_of_injective _ hinj, Nat.card_Ico]; omega) k hinj.injOn
    (by
      intro j hj h'
      obtain ⟨a, ha, hab⟩ := mem_image.1 h'
      have := (mem_Ico.1 ha).1
      have := hinj hab
      omega)
    (by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
      rw [hyb j (mem_Ico.1 hj).2]
      exact hbt j (mem_Ico.1 hj).2)
    (by
      intro j hj
      rw [hyb j (by omega), hbn, hw1 j hj]; ring)
    (by
      intro i hi
      by_cases h1 : ∃ j < 2 * n, k j = i
      · obtain ⟨j, hj, rfl⟩ := h1
        have hjn : j < n := by
          by_contra h'
          exact hi (mem_image_of_mem k (mem_Ico.2 ⟨by omega, hj⟩))
        rw [hyb j hj, hbn, hw1 j hjn]
        linarith
      · push Not at h1
        rw [hy, map_add, map_sub, hVx', hFl, hsum2 _ i h1, hsum2 _ i h1, sub_zero, add_zero]
        exact greedy_anti hk (fun a ha => h1 a (by omega)))
  rw [sum_image (fun a _ b _ hab => hinj hab)] at hH
  -- the flat remainder of the second block of places
  have hF2 : ‖∑ j ∈ range n, ((((n : ℝ) - j) / n : ℝ) : 𝕜) • (f (k j) y • e (k j)) +
      ∑ j ∈ Ico n (2 * n), (((w (k j) * t : ℝ) : 𝕜) * σ j) • e (k j)‖ ≤ T * ‖x‖ := by
    have hn0 : (0 : ℝ) < n := by positivity
    have := hT (2 * n) x k hk t hge
      (fun j => if j < n then (((((n : ℝ) - j) / n : ℝ) : 𝕜) * f (k j) y)
        else (((w (k j) * t : ℝ) : 𝕜) * σ j)) (fun j hj => by
        split_ifs with hjn
        · have hj' : (j : ℝ) ≤ n := by exact_mod_cast hjn.le
          rw [norm_mul, hyb j hj, hbn, hw1 j hjn, RCLike.norm_ofReal,
            abs_of_nonneg (div_nonneg (by linarith) hn0.le)]
          have h1 : ((n : ℝ) - j) / n ≤ 1 := by
            rw [div_le_one hn0]
            have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
            linarith
          nlinarith
        · rw [norm_mul, (hσ j).1, mul_one, RCLike.norm_ofReal,
            abs_of_nonneg (mul_nonneg (hw01 _).1 ht0)]
          nlinarith [(hw01 (k j)).2])
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le n) (by omega : n ≤ 2 * n)] at this
    convert this using 3
    · rw [range_eq_Ico]
      refine sum_congr rfl fun j hj => ?_
      rw [ite_eq_left (mem_Ico.1 hj).2, smul_smul]
    · refine sum_congr rfl fun j hj => ?_
      rw [ite_eq_right (not_lt.2 (mem_Ico.1 hj).1)]
  have key : ∑ j ∈ range (2 * n), f (k j) x • e (k j) = Vx +
      ((∑ j ∈ Ico n (2 * n), f (k j) y • e (k j) +
        ∑ j ∈ range n, ((((n : ℝ) - j) / n : ℝ) : 𝕜) • (f (k j) y • e (k j))) -
      (∑ j ∈ range n, ((((n : ℝ) - j) / n : ℝ) : 𝕜) • (f (k j) y • e (k j)) +
      ∑ j ∈ Ico n (2 * n), (((w (k j) * t : ℝ) : 𝕜) * σ j) • e (k j))) := by
    have e1 : ∑ j ∈ range (2 * n), f (k j) x • e (k j) - Vx =
        ∑ j ∈ Ico n (2 * n), (((1 - w (k j) : ℝ) : 𝕜) * f (k j) x) • e (k j) := by
      rw [hVx', ← sum_sub_distrib, range_eq_Ico,
        ← sum_Ico_consecutive _ (Nat.zero_le n) (by omega : n ≤ 2 * n), sum_eq_zero, zero_add]
      · refine sum_congr rfl fun j _ => ?_
        rw [← sub_smul]
        congr 1
        push_cast; ring
      · intro j hj
        rw [hw1 j (mem_Ico.1 hj).2]; simp
    have e2 : ∑ j ∈ Ico n (2 * n), f (k j) y • e (k j) -
        ∑ j ∈ Ico n (2 * n), (((w (k j) * t : ℝ) : 𝕜) * σ j) • e (k j) =
        ∑ j ∈ Ico n (2 * n), (((1 - w (k j) : ℝ) : 𝕜) * f (k j) x) • e (k j) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [← sub_smul, hyb j (mem_Ico.1 hj).2, hb]
      congr 1
      simp only []
      generalize hr : ‖f (k j) x‖ = r
      have h1 := (hσ j).2
      rw [hr] at h1
      rw [h1]
      push_cast
      ring
    rw [← sub_eq_iff_eq_add', e1, ← e2]
    abel
  rw [key]
  have hKy : K * ‖y‖ ≤ K * ((1 + K + T) * ‖x‖) := by gcongr
  refine (norm_add_le _ _).trans ?_
  have := norm_sub_le (∑ j ∈ Ico n (2 * n), f (k j) y • e (k j) +
        ∑ j ∈ range n, ((((n : ℝ) - j) / n : ℝ) : 𝕜) • (f (k j) y • e (k j)))
      (∑ j ∈ range n, ((((n : ℝ) - j) / n : ℝ) : 𝕜) • (f (k j) y • e (k j)) +
      ∑ j ∈ Ico n (2 * n), (((w (k j) * t : ℝ) : 𝕜) * σ j) • e (k j))
  have hTx : 0 ≤ T * ‖x‖ := by positivity
  have e3 : (K + K * (1 + K + T) + 2 * T) * ‖x‖ =
    K * ‖x‖ + K * ((1 + K + T) * ‖x‖) + 2 * (T * ‖x‖) := by ring
  rw [e3]
  linarith

lemma Ctx.qg (h : Ctx e f α K) : ∃ C : ℝ, 1 ≤ C ∧ IsQG e f C := by
  obtain ⟨T, hT0, hT⟩ := h.tqg
  have hK := h.K0
  have hα := h.α0
  refine ⟨K + K * (1 + K + T) + 2 * T + α + 1, ?_, fun x A hA => ?_⟩
  · have : 0 ≤ K * (1 + K + T) := by positivity
    linarith
  have hx := norm_nonneg x
  obtain ⟨k0, hk0, him⟩ := pref_of_set f x A.card A rfl hA
  obtain ⟨k, hk, hag⟩ := pref_extend (h.fin x) hk0
  have him' : (range A.card).image k = A := by
    refine Eq.trans ?_ him
    exact image_congr (fun j hj => hag j (mem_range.1 (mem_coe.1 hj)))
  have hinj := isGreedyOrdering_inj hk
  have e1 : ∑ i ∈ A, f i x • e i = ∑ j ∈ range A.card, f (k j) x • e (k j) := by
    conv_lhs => rw [← him']
    rw [sum_image (fun a _ b _ hab => hinj hab)]
  rw [e1]
  have hαx : 0 ≤ α * ‖x‖ := by positivity
  have e2 : (K + K * (1 + K + T) + 2 * T + α + 1) * ‖x‖ =
    (K + K * (1 + K + T) + 2 * T) * ‖x‖ + α * ‖x‖ + ‖x‖ := by ring
  rw [e2]
  rcases Nat.even_or_odd' A.card with ⟨n, hn | hn⟩
  · rw [hn]
    have := h.qg_even T hT0 hT x k hk n
    linarith
  · rw [hn, sum_range_succ]
    have := h.qg_even T hT0 hT x k hk n
    have h2 := h.coord (k (2 * n)) x (f (k (2 * n)) x) le_rfl
    refine (norm_add_le _ _).trans ?_
    linarith

/-! ### From the definitions to the working hypotheses -/

lemma fin_of_basis (hb : IsBasis e f) (x : X) (δ : ℝ) (hδ : 0 < δ) :
    {i | δ ≤ ‖f i x‖}.Finite := by
  obtain ⟨hd, hbi, _, ⟨M, hM⟩⟩ := hb
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨y, hy, hxy⟩ := Metric.dense_iff.1 hd x (δ / (M + 1)) (by positivity)
  have hfs : {i | f i y ≠ 0}.Finite := by
    refine Submodule.span_induction (p := fun y _ => {i | f i y ≠ 0}.Finite) ?_ ?_ ?_ ?_ hxy
    · rintro _ ⟨j, rfl⟩
      refine (Set.finite_singleton j).subset fun i hi => ?_
      by_contra h'
      exact hi (by rw [hbi]; exact ite_eq_right h')
    · simp
    · intro a b _ _ ha hb
      refine (ha.union hb).subset fun i hi => ?_
      by_contra h'
      simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not] at h'
      exact hi (by rw [map_add, h'.1, h'.2, add_zero])
    · intro a b _ hb
      refine hb.subset fun i hi h' => hi ?_
      rw [map_smul, h', smul_zero]
  refine hfs.subset fun i hi h0 => ?_
  have h1 : ‖f i (x - y)‖ ≤ M * ‖x - y‖ := (f i).le_of_opNorm_le (hM i) _
  rw [map_sub, h0, sub_zero] at h1
  rw [Metric.mem_ball, dist_eq_norm, lt_div_iff₀ (by linarith), norm_sub_rev] at hy
  have hi : δ ≤ ‖f i x‖ := hi
  nlinarith [norm_nonneg (x - y)]

lemma vp_identity (x : X) (k : ℕ → ℕ) (n : ℕ) (hn : 1 ≤ n) :
    (2 : 𝕜) • cesaro e f x k (2 * n) - cesaro e f x k n =
      ∑ j ∈ range (2 * n), ((vw n j : ℝ) : 𝕜) • (f (k j) x • e (k j)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hc : ∀ m, cesaro e f x k m =
      ∑ j ∈ range m, ((((m : ℝ) - j) / m : ℝ) : 𝕜) • (f (k j) x • e (k j)) := by
    intro m
    unfold cesaro
    rw [← Finset.Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
    refine sum_congr (by simp) fun j _ => ?_
    rw [show 1 + j - 1 = j by omega]
    congr 3
    push_cast; ring
  rw [hc, hc, two_mul, sum_range_add, sum_range_add, smul_add, smul_sum, smul_sum,
    add_sub_right_comm, ← sum_sub_distrib]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    rw [smul_smul, ← sub_smul]
    congr 1
    have : vw n j = 2 * ((((n + n : ℕ) : ℝ) - j) / ((n + n : ℕ) : ℝ)) - ((n : ℝ) - j) / n := by
      simp only [vw, mem_range.1 hj, ite_true]
      push_cast; field_simp; ring
    rw [this]
    push_cast; ring
  · refine sum_congr rfl fun j hj => ?_
    rw [smul_smul]
    congr 1
    have : vw n (n + j) =
        2 * ((((n + n : ℕ) : ℝ) - ((n + j : ℕ) : ℝ)) / ((n + n : ℕ) : ℝ)) := by
      simp only [vw, not_lt.2 (Nat.le_add_right n j), ite_false]
      push_cast; field_simp; ring
    rw [this]
    push_cast; ring

lemma ctx_of_vpqg (hb : IsBasis e f) {C : ℝ} (hC : 0 < C) (hv : IsVPQG e f C) :
    ∃ α, Ctx e f α C := by
  obtain ⟨M1, hM1⟩ := hb.2.2.1
  obtain ⟨M2, hM2⟩ := hb.2.2.2
  have h1 : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0)
  have h2 : 0 ≤ M2 := (norm_nonneg _).trans (hM2 0)
  refine ⟨M1 * M2, hb.2.1, fun i x c hc => ?_, fin_of_basis hb, by positivity, hC.le,
    fun x k hk n hn => ?_⟩
  · rw [norm_smul]
    have h3 : ‖f i x‖ ≤ M2 * ‖x‖ := (f i).le_of_opNorm_le (hM2 i) x
    calc ‖c‖ * ‖e i‖ ≤ (M2 * ‖x‖) * M1 := by
          gcongr
          · exact hc.trans h3
          · exact hM1 i
      _ = _ := by ring
  · rw [← vp_identity x k n hn]; exact hv x k hk n hn

lemma vpqg_of_cqg {C : ℝ} (hc : IsCQG e f C) : IsVPQG e f (3 * C) := by
  intro x k hk n hn
  have a1 := hc x k hk n hn
  have a2 := hc x k hk (2 * n) (by omega)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, RCLike.norm_ofNat]
  linarith

theorem solution : Statement.{u} := by
  intro 𝕜 _ X _ _ _ e f hb
  have hV : ∀ C : ℝ, 0 < C → IsVPQG e f C → ∃ C : ℝ, 1 ≤ C ∧ IsQG e f C := by
    intro C hC hv
    obtain ⟨α, hα⟩ := ctx_of_vpqg hb hC hv
    exact hα.qg
  refine ⟨?_, fun h => hV (3 * 1) (by norm_num) (vpqg_of_cqg h)⟩
  rintro (⟨C, hC, h⟩ | ⟨C, hC, h⟩)
  · obtain ⟨C', h1, h2⟩ := hV (3 * C) (by linarith) (vpqg_of_cqg h)
    exact ⟨C', by linarith, h2⟩
  · obtain ⟨C', h1, h2⟩ := hV C hC h
    exact ⟨C', by linarith, h2⟩

end Swarm
