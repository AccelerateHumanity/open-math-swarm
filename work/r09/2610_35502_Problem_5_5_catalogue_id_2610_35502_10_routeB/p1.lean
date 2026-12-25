import Mathlib

namespace Swarm

open MeasureTheory Filter Topology
open scoped ENNReal

/-- positive part -/
noncomputable def pp (x : ℝ) : ℝ := max x 0

/-- `c * s` times the density of the projection of the unit square. -/
noncomputable def P (c s x : ℝ) : ℝ := pp x - pp (x - c) - pp (x - s) + pp (x - c - s)

/-- integer digits set -/
def S (K : ℕ → ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | n + 1 => (S K n ×ˢ Finset.range (K n)).image (fun p => K n ^ 2 * p.1 + K n * p.2)

/-- projected (unnormalised) density at integer scale -/
noncomputable def G (c s : ℝ) (F : Finset ℕ) (y : ℝ) : ℝ :=
  ∑ p ∈ F ×ˢ F, P c s (y - (c * p.1 + s * p.2))

noncomputable def Ef (c s : ℝ) (F : Finset ℕ) (y : ℝ) : ℝ := 1 / (1 + G c s F y / (c * s))

lemma pp_lip (x y : ℝ) : |pp x - pp y| ≤ |x - y| := by
  unfold pp; exact abs_max_sub_max_le_abs x y 0

lemma pp_cont : Continuous pp := by unfold pp; fun_prop

lemma P_cont (c s : ℝ) : Continuous (P c s) := by
  unfold P; have := pp_cont; fun_prop

lemma G_cont (c s : ℝ) (F : Finset ℕ) : Continuous (G c s F) := by
  unfold G; have := P_cont c s; fun_prop

lemma P_lip (c s x y : ℝ) : |P c s x - P c s y| ≤ 4 * |x - y| := by
  have h1 := pp_lip x y
  have h2 := pp_lip (x - c) (y - c)
  have h3 := pp_lip (x - s) (y - s)
  have h4 := pp_lip (x - c - s) (y - c - s)
  rw [show x - c - (y - c) = x - y by ring] at h2
  rw [show x - s - (y - s) = x - y by ring] at h3
  rw [show x - c - s - (y - c - s) = x - y by ring] at h4
  unfold P
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

lemma P_bdd (c s x : ℝ) (hc : |c| ≤ 1) : |P c s x| ≤ 2 := by
  have h1 := pp_lip x (x - c)
  have h2 := pp_lip (x - s) (x - c - s)
  rw [show x - (x - c) = c by ring] at h1
  rw [show x - s - (x - c - s) = c by ring] at h2
  unfold P
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma P_zero (c s x : ℝ) (hc : |c| ≤ 1) (hs : |s| ≤ 1) (hx : 2 ≤ |x|) : P c s x = 0 := by
  rw [abs_le] at hc hs
  unfold P pp
  rcases le_abs.1 hx with h | h
  · rw [max_eq_left, max_eq_left, max_eq_left, max_eq_left] <;> linarith
  · rw [max_eq_right, max_eq_right, max_eq_right, max_eq_right] <;> linarith

lemma P_div_nonneg (c s x : ℝ) : 0 ≤ P c s x / (c * s) := by
  have key : 0 ≤ P c s x * (c * s) := by
    rcases le_total 0 c with hc | hc <;> rcases le_total 0 s with hs | hs
    · refine mul_nonneg ?_ (mul_nonneg hc hs)
      unfold P pp
      rcases max_cases x 0 with h1 | h1 <;> rcases max_cases (x - c) 0 with h2 | h2 <;>
      rcases max_cases (x - s) 0 with h3 | h3 <;> rcases max_cases (x - c - s) 0 with h4 | h4 <;>
      linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
    · refine mul_nonneg_of_nonpos_of_nonpos ?_ (mul_nonpos_of_nonneg_of_nonpos hc hs)
      unfold P pp
      rcases max_cases x 0 with h1 | h1 <;> rcases max_cases (x - c) 0 with h2 | h2 <;>
      rcases max_cases (x - s) 0 with h3 | h3 <;> rcases max_cases (x - c - s) 0 with h4 | h4 <;>
      linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
    · refine mul_nonneg_of_nonpos_of_nonpos ?_ (mul_nonpos_of_nonpos_of_nonneg hc hs)
      unfold P pp
      rcases max_cases x 0 with h1 | h1 <;> rcases max_cases (x - c) 0 with h2 | h2 <;>
      rcases max_cases (x - s) 0 with h3 | h3 <;> rcases max_cases (x - c - s) 0 with h4 | h4 <;>
      linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
    · refine mul_nonneg ?_ (mul_nonneg_of_nonpos_of_nonpos hc hs)
      unfold P pp
      rcases max_cases x 0 with h1 | h1 <;> rcases max_cases (x - c) 0 with h2 | h2 <;>
      rcases max_cases (x - s) 0 with h3 | h3 <;> rcases max_cases (x - c - s) 0 with h4 | h4 <;>
      linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  rcases eq_or_ne (c * s) 0 with h | h
  · simp [h]
  · rw [show P c s x / (c * s) = P c s x * (c * s) / (c * s) ^ 2 by field_simp]
    positivity

lemma G_div_nonneg (c s : ℝ) (F : Finset ℕ) (y : ℝ) : 0 ≤ G c s F y / (c * s) := by
  unfold G; rw [Finset.sum_div]; exact Finset.sum_nonneg fun p _ => P_div_nonneg _ _ _

lemma tel (f : ℝ → ℝ) (c : ℝ) (k : ℕ) (y : ℝ) :
    ∑ a ∈ Finset.range k, ∑ i ∈ Finset.range k,
      (f (y - c * (k * a + i)) - f (y - c * (k * a + i) - c)) = f y - f (y - k ^ 2 * c) := by
  have h1 : ∀ a ∈ Finset.range k, ∑ i ∈ Finset.range k,
      (f (y - c * (k * a + i)) - f (y - c * (k * a + i) - c))
      = f (y - c * (k * (a : ℕ))) - f (y - c * (k * ((a + 1 : ℕ) : ℝ))) := by
    intro a _
    have := Finset.sum_range_sub' (fun i : ℕ => f (y - c * (k * a + i))) k
    simp only [Nat.cast_zero, add_zero] at this
    rw [show y - c * (k * ((a + 1 : ℕ) : ℝ)) = y - c * (k * a + k) by push_cast; ring, ← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2; push_cast; ring
  rw [Finset.sum_congr rfl h1]
  have := Finset.sum_range_sub' (fun a : ℕ => f (y - c * (k * (a : ℝ)))) k
  rw [this]
  congr 2
  · simp
  · ring

lemma pp_scale (k : ℝ) (hk : 0 ≤ k) (x : ℝ) : pp (k * x) = k * pp x := by
  unfold pp; rw [mul_max_of_nonneg _ _ hk, mul_zero]

lemma P_split (c s : ℝ) (k : ℕ) (hk : 0 < k) (y : ℝ) :
    ∑ b ∈ Finset.range k, ∑ j ∈ Finset.range k, ∑ a ∈ Finset.range k, ∑ i ∈ Finset.range k,
      P c s (y - c * (k * a + i) - s * (k * b + j)) = k ^ 2 * P c s (y / k ^ 2) := by
  have h : ∀ b j : ℕ, ∑ a ∈ Finset.range k, ∑ i ∈ Finset.range k,
      P c s (y - c * (k * a + i) - s * (k * b + j)) =
      (fun z => pp z - pp (z - k ^ 2 * c)) (y - s * (k * b + j)) -
      (fun z => pp z - pp (z - k ^ 2 * c)) (y - s * (k * b + j) - s) := by
    intro b j
    have t := tel (fun z => pp z - pp (z - s)) c k (y - s * (k * b + j))
    have e : (fun z => pp z - pp (z - k ^ 2 * c)) (y - s * (k * b + j)) -
      (fun z => pp z - pp (z - k ^ 2 * c)) (y - s * (k * b + j) - s) =
      (fun z => pp z - pp (z - s)) (y - s * (k * b + j)) -
      (fun z => pp z - pp (z - s)) (y - s * (k * b + j) - k ^ 2 * c) := by
      simp only
      rw [show y - s * (k * b + j) - s - k ^ 2 * c = y - s * (k * b + j) - k ^ 2 * c - s by ring]
      ring
    rw [e, ← t]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [P]
    rw [show y - s * (k * b + j) - c * (k * a + i) = y - c * (k * a + i) - s * (k * b + j) by ring]
    ring
  simp_rw [h]
  rw [tel (fun z => pp z - pp (z - k ^ 2 * c)) s k y]
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hk2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
  simp only [P]
  rw [mul_add, mul_sub, mul_sub, ← pp_scale _ hk2, ← pp_scale _ hk2, ← pp_scale _ hk2,
    ← pp_scale _ hk2]
  rw [show (k : ℝ) ^ 2 * (y / k ^ 2) = y by field_simp,
    show (k : ℝ) ^ 2 * (y / k ^ 2 - c) = y - k ^ 2 * c by field_simp,
    show (k : ℝ) ^ 2 * (y / k ^ 2 - s) = y - k ^ 2 * s by field_simp,
    show (k : ℝ) ^ 2 * (y / k ^ 2 - c - s) = y - k ^ 2 * s - k ^ 2 * c by field_simp; ring]
  ring

lemma S_inj (k : ℕ) (hk : 0 < k) (F : Finset ℕ) :
    Set.InjOn (fun p : ℕ × ℕ => k ^ 2 * p.1 + k * p.2) (F ×ˢ Finset.range k : Finset (ℕ × ℕ)) := by
  rintro ⟨A, a⟩ h1 ⟨B, b⟩ h2 h
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at h1 h2 h
  have h' : k * A + a = k * B + b := by
    apply Nat.eq_of_mul_eq_mul_left hk; nlinarith
  have e1 : A = B := by
    have := congrArg (· / k) h'
    simpa [Nat.mul_add_div hk, Nat.div_eq_of_lt h1.2, Nat.div_eq_of_lt h2.2] using this
  subst e1
  simp at h'; simp [h']

/-- the averaging identity -/
lemma G_split (K : ℕ → ℕ) (hK : ∀ j, 2 ≤ K j) (n : ℕ) (c s y : ℝ) :
    ∑ q ∈ Finset.range (K n) ×ˢ Finset.range (K n),
      G c s (S K (n + 1)) (y - (c * q.1 + s * q.2)) = K n ^ 2 * G c s (S K n) (y / K n ^ 2) := by
  have hk : 0 < K n := by linarith [hK n]
  set k := K n with hkd
  have h1 : ∀ z, G c s (S K (n + 1)) z = ∑ A ∈ S K n, ∑ a ∈ Finset.range k, ∑ B ∈ S K n,
      ∑ b ∈ Finset.range k, P c s (z - (c * (k ^ 2 * A + k * a) + s * (k ^ 2 * B + k * b))) := by
    intro z
    unfold G
    rw [Finset.sum_product]
    simp only [S]
    rw [Finset.sum_image (S_inj k hk _), Finset.sum_product]
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_image (S_inj k hk _), Finset.sum_product]
    refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun b _ => ?_
    push_cast; rfl
  simp_rw [h1]
  unfold G
  rw [Finset.mul_sum, Finset.sum_product (s := S K n)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  have h2 : ∀ B ∈ S K n, (k : ℝ) ^ 2 * P c s (y / k ^ 2 - (c * A + s * B)) =
     ∑ b ∈ Finset.range k, ∑ j ∈ Finset.range k, ∑ a ∈ Finset.range k, ∑ i ∈ Finset.range k,
      P c s ((y - k ^ 2 * (c * A + s * B)) - c * (k * a + i) - s * (k * b + j)) := by
    intro B _
    rw [P_split c s k hk]
    congr 2
    have : (k : ℝ) ≠ 0 := by positivity
    field_simp
  rw [Finset.sum_congr rfl h2]
  rw [Finset.sum_product]
  -- LHS : ∑ i, ∑ j, ∑ a, ∑ B, ∑ b ; RHS : ∑ B ∑ b ∑ j ∑ a ∑ i
  have e : ∀ (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (R U : Finset ℕ),
      ∑ i ∈ R, ∑ j ∈ R, ∑ a ∈ R, ∑ B ∈ U, ∑ b ∈ R, f i j a B b =
      ∑ B ∈ U, ∑ b ∈ R, ∑ j ∈ R, ∑ a ∈ R, ∑ i ∈ R, f i j a B b := by
    intro f R U
    simp_rw [← Finset.sum_product']
    refine Finset.sum_bij' (fun x _ => (x.2.2.2.1, x.2.2.2.2, x.2.1, x.2.2.1, x.1))
      (fun x _ => (x.2.2.2.2, x.2.2.1, x.2.2.2.1, x.1, x.2.1)) ?_ ?_ ?_ ?_ ?_ <;>
      simp +contextual
  rw [e]
  refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun i _ => ?_
  congr 1; push_cast; ring

end Swarm
