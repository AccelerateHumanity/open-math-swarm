import Mathlib

namespace Swarm

open Finset

/-- `P` is the transition matrix of a time-homogeneous Markov chain on the finite set `V`. -/
def IsTransitionMatrix {V : Type} [Fintype V] (P : Matrix V V ℝ) : Prop :=
  (∀ x y, 0 ≤ P x y) ∧ ∀ x, ∑ y, P x y = 1

/-- `π` is a stationary probability distribution of `P`. -/
def IsStationary {V : Type} [Fintype V] (P : Matrix V V ℝ) (π : V → ℝ) : Prop :=
  (∀ x, 0 ≤ π x) ∧ ∑ x, π x = 1 ∧ ∀ y, ∑ x, π x * P x y = π y

/-- Reversibility: the detailed balance equations hold. -/
def IsReversible {V : Type} (P : Matrix V V ℝ) (π : V → ℝ) : Prop :=
  ∀ x y, π x * P x y = π y * P y x

/-- Irreducibility: every state can be reached from every state. -/
def IsIrreducibleChain {V : Type} [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) : Prop :=
  ∀ x y, ∃ n : ℕ, 0 < (P ^ n) x y

/-- Aperiodicity: for every state `x`, the only common divisor of the possible return
times to `x` is `1`. -/
def IsAperiodicChain {V : Type} [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) : Prop :=
  ∀ x, ∀ d : ℕ, (∀ n : ℕ, 0 < n → 0 < (P ^ n) x x → d ∣ n) → d = 1

/-- The probability that the chain started from the distribution `π` follows the trajectory
`x 0, x 1, ..., x t` during its first `t` steps. -/
def pathProb {V : Type} (P : Matrix V V ℝ) (π : V → ℝ) {t : ℕ} (x : Fin (t + 1) → V) : ℝ :=
  π (x 0) * ∏ s : Fin t, P (x s.castSucc) (x s.succ)

/-- `P_π(|R(t)| ≥ y)`: the probability that the range `R(t) = {X(s) : 0 ≤ s ≤ t}` of one
chain started from `π` has at least `y` elements. -/
noncomputable def rangeProb {V : Type} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (π : V → ℝ) (t : ℕ) (y : ℝ) : ℝ :=
  ∑ x : Fin (t + 1) → V,
    if y ≤ ((univ.image x).card : ℝ) then pathProb P π x else 0

/-- `P_{π^k}(|R_1(t_1) ∪ ... ∪ R_k(t_k)| ≥ y)`: the probability that the union of the ranges
of `k` independent chains, each started from `π`, the `i`-th one run for `t i` steps, has at
least `y` elements. The sum is over all `k`-tuples `ω` of trajectories, and by independence
such a tuple has probability `∏ i, pathProb P π (ω i)`. -/
noncomputable def unionProb {V : Type} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (π : V → ℝ) (k : ℕ) (t : Fin k → ℕ) (y : ℝ) : ℝ :=
  ∑ ω : (i : Fin k) → (Fin (t i + 1) → V),
    if y ≤ ((univ.biUnion fun i => univ.image (ω i)).card : ℝ)
    then ∏ i, pathProb P π (ω i) else 0

/-- Question 3.6 of Dey, Kim and Terlov, "Collaboration of Random Walks on Graphs"
(arXiv:2302.14241), read as an assertion: for every reversible, irreducible, aperiodic Markov
chain on a finite set with stationary distribution `π`, every `k ≥ 1`, all lifespans
`t_1, ..., t_k ∈ ℕ` with sum `t`, and every `y > 0`,
`P_{π^k}(|R_1(t_1) ∪ ... ∪ R_k(t_k)| ≥ y) ≥ P_π(|R(t)| ≥ y)`. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) (π : V → ℝ),
    IsTransitionMatrix P → IsStationary P π → IsReversible P π →
    IsIrreducibleChain P → IsAperiodicChain P →
    ∀ (k : ℕ), 0 < k → ∀ (t : Fin k → ℕ) (y : ℝ), 0 < y →
      rangeProb P π (∑ i, t i) y ≤ unionProb P π k t y

/-- `4096` times the transition matrix of the counterexample. -/
def A : Fin 4 → Fin 4 → ℕ :=
  ![![2048, 256, 0, 1792], ![1024, 2048, 1024, 0], ![0, 256, 2048, 1792], ![7, 0, 7, 4082]]

/-- `2066` times the stationary distribution of the counterexample. -/
def B : Fin 4 → ℕ := ![8, 2, 8, 2048]

/-- The transition matrix of the counterexample: the `1/2`-lazy walk on the 4-cycle `0,1,2,3`
with conductances `1,1,7,7` on the edges `01, 12, 23, 30` and a loop of weight `2034` at `3`. -/
noncomputable def P₀ : Matrix (Fin 4) (Fin 4) ℝ := fun x y => (A x y : ℝ) / 4096

/-- The stationary distribution of the counterexample. -/
noncomputable def π₀ : Fin 4 → ℝ := fun x => (B x : ℝ) / 2066

lemma sum_fun_succ {V M : Type} [Fintype V] [DecidableEq V] [AddCommMonoid M] (n : ℕ)
    (F : (Fin (n + 1) → V) → M) :
    ∑ f, F f = ∑ a : V, ∑ g : Fin n → V, F (Fin.cons a g) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => V)) _ _ (fun _ => rfl)).symm

lemma sum_fun_zero {V M : Type} [Fintype V] [DecidableEq V] [AddCommMonoid M]
    (F : (Fin 0 → V) → M) : ∑ f, F f = F ![] := by
  rw [Fintype.sum_unique]
  congr 1

lemma transition : IsTransitionMatrix P₀ := by
  refine ⟨fun x y => by unfold P₀; positivity, fun x => ?_⟩
  fin_cases x <;> simp [P₀, A, Fin.sum_univ_four] <;> norm_num

lemma stationary : IsStationary P₀ π₀ := by
  refine ⟨fun x => by unfold π₀; positivity, ?_, fun y => ?_⟩
  · simp [π₀, B, Fin.sum_univ_four]; norm_num
  · fin_cases y <;> simp [P₀, π₀, A, B, Fin.sum_univ_four] <;> norm_num

lemma reversible : IsReversible P₀ π₀ := by
  intro x y
  fin_cases x <;> fin_cases y <;> simp [P₀, π₀, A, B] <;> norm_num

/-- The chain is `1/2`-lazy. -/
lemma lazy (x : Fin 4) : 1 / 2 ≤ P₀ x x := by
  fin_cases x <;> simp [P₀, A] <;> norm_num

lemma irreducible : IsIrreducibleChain P₀ := by
  intro x y
  refine ⟨2, ?_⟩
  rw [pow_two, Matrix.mul_apply]
  fin_cases x <;> fin_cases y <;> simp [P₀, A, Fin.sum_univ_four] <;> norm_num

lemma aperiodic : IsAperiodicChain P₀ := by
  intro x d h
  have h1 := h 1 one_pos (by rw [pow_one]; linarith [lazy x])
  exact Nat.dvd_one.mp h1

lemma all_iff (s : Finset (Fin 4)) : (4 : ℝ) ≤ (s.card : ℝ) ↔ ∀ v, v ∈ s := by
  have h : (4 : ℝ) ≤ (s.card : ℝ) ↔ 4 ≤ s.card := by exact_mod_cast Iff.rfl
  rw [h, ← Finset.eq_univ_iff_forall, ← Finset.card_eq_iff_eq_univ, Fintype.card_fin]
  have := s.card_le_univ
  rw [Fintype.card_fin] at this
  omega

/-- Integer numerator of `P_π(|R(4)| ≥ 4)`. -/
def N1 : ℕ := ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ e : Fin 4,
  if ∀ v : Fin 4, v = a ∨ v = b ∨ v = c ∨ v = d ∨ v = e
  then B a * (A a b * A b c * A c d * A d e) else 0

/-- Integer numerator of `P_{π^2}(|R_1(2) ∪ R_2(2)| ≥ 4)`. -/
def N2 : ℕ := ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, ∑ e : Fin 4, ∑ f : Fin 4,
  if ∀ v : Fin 4, (v = a ∨ v = b ∨ v = c) ∨ (v = d ∨ v = e ∨ v = f)
  then (B a * (A a b * A b c)) * (B d * (A d e * A e f)) else 0

set_option maxRecDepth 100000 in
lemma numerators : N2 < 2066 * N1 := by decide +kernel

lemma range_eq : rangeProb P₀ π₀ 4 4 = (N1 : ℝ) / (2066 * 4096 ^ 4) := by
  unfold rangeProb N1
  simp only [all_iff, sum_fun_succ, sum_fun_zero]
  push_cast
  simp only [Finset.sum_div]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  have hc : (∀ v : Fin 4, v ∈ univ.image
      (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.cons e ![])))) : Fin 5 → Fin 4)) ↔
      ∀ v : Fin 4, v = a ∨ v = b ∨ v = c ∨ v = d ∨ v = e := by
    refine forall_congr' fun v => ?_
    simp [Fin.exists_fin_succ, eq_comm]
  have hp : pathProb P₀ π₀ (t := 4)
      (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (Fin.cons e ![])))) : Fin 5 → Fin 4)
      = (B a * (A a b * A b c * A c d * A d e) : ℝ) / (2066 * 4096 ^ 4) := by
    unfold pathProb
    rw [Fin.prod_univ_four]
    change (B a : ℝ) / 2066 * ((A a b : ℝ) / 4096 * ((A b c : ℝ) / 4096) * ((A c d : ℝ) / 4096)
      * ((A d e : ℝ) / 4096)) = _
    ring
  by_cases h : ∀ v : Fin 4, v = a ∨ v = b ∨ v = c ∨ v = d ∨ v = e
  · rw [ite_eq_left (hc.2 h), ite_eq_left h, hp]
  · rw [ite_eq_right (fun h' => h (hc.1 h')), ite_eq_right h, zero_div]

lemma union_eq : unionProb P₀ π₀ 2 (fun _ => 2) 4 = (N2 : ℝ) / (2066 ^ 2 * 4096 ^ 4) := by
  unfold unionProb N2
  simp only [all_iff]
  rw [sum_fun_succ (V := Fin 3 → Fin 4)]
  simp only [sum_fun_succ, sum_fun_zero]
  push_cast
  simp only [Finset.sum_div]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun d _ => sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
  have hp : ∀ a b c : Fin 4, pathProb P₀ π₀ (t := 2)
      (Fin.cons a (Fin.cons b (Fin.cons c ![])) : Fin 3 → Fin 4)
      = (B a * (A a b * A b c) : ℝ) / (2066 * 4096 ^ 2) := by
    intro a b c
    unfold pathProb
    rw [Fin.prod_univ_two]
    change (B a : ℝ) / 2066 * ((A a b : ℝ) / 4096 * ((A b c : ℝ) / 4096)) = _
    ring
  have hm : ∀ a b c v : Fin 4, v ∈ univ.image
      (Fin.cons a (Fin.cons b (Fin.cons c ![])) : Fin 3 → Fin 4) ↔ v = a ∨ v = b ∨ v = c := by
    intro a b c v
    simp [Fin.exists_fin_succ, eq_comm]
  have key : ∀ ω : Fin 2 → Fin 3 → Fin 4,
      ω 0 = Fin.cons a (Fin.cons b (Fin.cons c ![])) →
      ω 1 = Fin.cons d (Fin.cons e (Fin.cons f ![])) →
      (if ∀ v, v ∈ univ.biUnion (fun i => univ.image (ω i))
        then ∏ i, pathProb P₀ π₀ (t := 2) (ω i) else 0) =
      (if ∀ v : Fin 4, (v = a ∨ v = b ∨ v = c) ∨ (v = d ∨ v = e ∨ v = f)
        then (B a * (A a b * A b c) : ℝ) * (B d * (A d e * A e f)) else 0)
        / (2066 ^ 2 * 4096 ^ 4) := by
    intro ω h0 h1
    have hc : (∀ v, v ∈ univ.biUnion (fun i => univ.image (ω i))) ↔
        ∀ v : Fin 4, (v = a ∨ v = b ∨ v = c) ∨ (v = d ∨ v = e ∨ v = f) := by
      refine forall_congr' fun v => ?_
      rw [← hm a b c v, ← hm d e f v, ← h0, ← h1, mem_biUnion]
      simp only [mem_univ, true_and, Fin.exists_fin_two]
    by_cases h : ∀ v : Fin 4, (v = a ∨ v = b ∨ v = c) ∨ (v = d ∨ v = e ∨ v = f)
    · rw [ite_eq_left (hc.2 h), ite_eq_left h, Fin.prod_univ_two, h0, h1, hp, hp]
      ring
    · rw [ite_eq_right (fun h' => h (hc.1 h')), ite_eq_right h, zero_div]
  exact key _ rfl rfl

lemma compare_aux (a b : ℕ) (h : a < 2066 * b) :
    (a : ℝ) / (2066 ^ 2 * 4096 ^ 4) < (b : ℝ) / (2066 * 4096 ^ 4) := by
  have h' : (a : ℝ) < 2066 * b := by exact_mod_cast h
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [h']

/-- For the `1/2`-lazy chain `P₀`, two walks with 2 steps each cover all four vertices with
strictly smaller probability than one walk with 4 steps. -/
theorem counterexample : unionProb P₀ π₀ 2 (fun _ => 2) 4 < rangeProb P₀ π₀ 4 4 := by
  rw [range_eq, union_eq]
  exact compare_aux N2 N1 numerators

/-- The answer to Question 3.6 is negative. -/
theorem solution : ¬ Statement := by
  intro h
  have h1 := h (Fin 4) P₀ π₀ transition stationary reversible irreducible aperiodic 2
    (by norm_num) (fun _ => 2) 4 (by norm_num)
  have hs : ∑ _i : Fin 2, 2 = 4 := by simp
  rw [hs] at h1
  revert h1
  rw [imp_false, not_le, range_eq, union_eq]
  exact compare_aux N2 N1 numerators

end Swarm
