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

lemma Ef_pos (c s : ℝ) (F : Finset ℕ) (y : ℝ) : 0 < Ef c s F y := by
  have := G_div_nonneg c s F y; unfold Ef; positivity

lemma Ef_le (c s : ℝ) (F : Finset ℕ) (y : ℝ) : Ef c s F y ≤ 1 := by
  have := G_div_nonneg c s F y
  unfold Ef; rw [div_le_one (by positivity)]; linarith

lemma Ef_cont (c s : ℝ) (F : Finset ℕ) : Continuous (Ef c s F) := by
  unfold Ef
  refine Continuous.div continuous_const ?_ fun y => ?_
  · exact continuous_const.add ((G_cont c s F).div_const _)
  · have := G_div_nonneg c s F y; show 1 + G c s F y / (c * s) ≠ 0; positivity

lemma Ef_supp (c s : ℝ) (hc : |c| ≤ 1) (hs : |s| ≤ 1) (F : Finset ℕ) :
    ∃ T : ℝ, ∀ y, T < |y| → Ef c s F y = 1 := by
  refine ⟨2 + ∑ p ∈ F ×ˢ F, |c * p.1 + s * p.2|, fun y hy => ?_⟩
  have : G c s F y = 0 := by
    unfold G
    refine Finset.sum_eq_zero fun p hp => P_zero c s _ hc hs ?_
    have h1 := Finset.single_le_sum (f := fun p : ℕ × ℕ => |c * p.1 + s * p.2|)
      (fun _ _ => abs_nonneg _) hp
    have h2 := abs_sub_abs_le_abs_sub y (c * p.1 + s * p.2)
    linarith [h1]
  simp [Ef, this]

lemma cpt_int (f : ℝ → ℝ) (hf : Continuous f) (T : ℝ) (h : ∀ y, T < |y| → f y = 0) :
    Integrable f := by
  refine hf.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := -T) (b := T)) fun y hy => h y ?_
  by_contra hh
  exact hy (Set.mem_Icc.2 (abs_le.1 (not_lt.1 hh)))

lemma Ef_int (c s : ℝ) (hc : |c| ≤ 1) (hs : |s| ≤ 1) (F : Finset ℕ) :
    Integrable (fun y => 1 - Ef c s F y ^ 2) := by
  obtain ⟨T, hT⟩ := Ef_supp c s hc hs F
  have := Ef_cont c s F
  exact cpt_int _ (by fun_prop) T fun y hy => by simp [hT y hy]

lemma D_int (c s : ℝ) (hc : |c| ≤ 1) (hs : |s| ≤ 1) (F : Finset ℕ) (v : ℝ) :
    Integrable (fun y => (Ef c s F y - Ef c s F (y + v)) ^ 2) := by
  obtain ⟨T, hT⟩ := Ef_supp c s hc hs F
  have := Ef_cont c s F
  refine cpt_int _ (by fun_prop) (T + |v|) fun y hy => ?_
  have h2 := abs_sub_abs_le_abs_sub y (-v)
  rw [abs_neg, sub_neg_eq_add] at h2
  rw [hT y (by linarith [abs_nonneg v]), hT (y + v) (by linarith)]; simp

lemma conv (ι : Type*) (I : Finset ι) (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (w : ℝ) (hw : 0 ≤ w)
    (h : ∑ i ∈ I, u i = I.card * w) : I.card * (1 / (1 + w)) ≤ ∑ i ∈ I, 1 / (1 + u i) := by
  have h1 : ∀ i ∈ I, 1 / (1 + w) - (u i - w) / (1 + w) ^ 2 ≤ 1 / (1 + u i) := by
    intro i _
    have := hu i
    rw [← sub_nonneg, show 1 / (1 + u i) - (1 / (1 + w) - (u i - w) / (1 + w) ^ 2)
      = (u i - w) ^ 2 / ((1 + u i) * (1 + w) ^ 2) by field_simp; ring]
    positivity
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_sub_distrib, ← Finset.sum_div (f := fun i => u i - w), Finset.sum_sub_distrib, h] at h2
  simpa using h2

lemma var_low (k : ℕ) (e : ℕ → ℝ) (m : ℝ) :
    ∑ a ∈ Finset.range (k - 1), (e (a + 1) - e a) ^ 2 ≤ 4 * ∑ a ∈ Finset.range k, (e a - m) ^ 2 := by
  rcases k with _ | k
  · simp
  simp only [Nat.add_sub_cancel]
  have h1 : ∑ a ∈ Finset.range k, (e (a + 1) - e a) ^ 2 ≤
      ∑ a ∈ Finset.range k, (2 * (e (a + 1) - m) ^ 2 + 2 * (e a - m) ^ 2) :=
    Finset.sum_le_sum fun a _ => by nlinarith [sq_nonneg (e (a + 1) - m + (e a - m))]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
  have h2 := Finset.sum_range_succ (fun a => (e a - m) ^ 2) k
  have h3 := Finset.sum_range_succ' (fun a => (e a - m) ^ 2) k
  nlinarith [sq_nonneg (e k - m), sq_nonneg (e 0 - m)]

lemma point (K : ℕ → ℕ) (hK : ∀ j, 2 ≤ K j) (n : ℕ) (c s y : ℝ) :
    ∑ b ∈ Finset.range (K n), ∑ a ∈ Finset.range (K n - 1),
      (Ef c s (S K (n + 1)) (y - (c * (a + 1 : ℕ) + s * b))
        - Ef c s (S K (n + 1)) (y - (c * a + s * b))) ^ 2 ≤
    4 * (∑ q ∈ Finset.range (K n) ×ˢ Finset.range (K n),
      Ef c s (S K (n + 1)) (y - (c * q.1 + s * q.2)) ^ 2
      - K n ^ 2 * Ef c s (S K n) (y / K n ^ 2) ^ 2) := by
  have hk : (0 : ℝ) < K n := by exact_mod_cast (by linarith [hK n] : 0 < K n)
  set I := Finset.range (K n) ×ˢ Finset.range (K n) with hI
  have hc : (I.card : ℝ) = (K n : ℝ) ^ 2 := by simp [hI, sq]
  set e : ℕ × ℕ → ℝ := fun q => Ef c s (S K (n + 1)) (y - (c * q.1 + s * q.2)) with he
  have h1 : (K n : ℝ) ^ 2 * Ef c s (S K n) (y / K n ^ 2) ≤ ∑ q ∈ I, e q := by
    have := conv _ I (fun q => G c s (S K (n + 1)) (y - (c * q.1 + s * q.2)) / (c * s))
      (fun q => G_div_nonneg _ _ _ _) (G c s (S K n) (y / K n ^ 2) / (c * s)) (G_div_nonneg _ _ _ _)
      (by rw [← Finset.sum_div, G_split K hK, hc, mul_div_assoc])
    rw [hc] at this
    exact this
  set m := (∑ q ∈ I, e q) / (K n : ℝ) ^ 2 with hm
  have hm' : ∑ q ∈ I, e q = (K n : ℝ) ^ 2 * m := by rw [hm]; field_simp
  have h0 := Ef_pos c s (S K n) (y / K n ^ 2)
  have h2 : Ef c s (S K n) (y / K n ^ 2) ≤ m := by
    rw [hm']at h1; exact le_of_mul_le_mul_left h1 (by positivity)
  have h3 : ∑ q ∈ I, (e q - m) ^ 2 = ∑ q ∈ I, e q ^ 2 - (K n : ℝ) ^ 2 * m ^ 2 := by
    have : ∀ q ∈ I, (e q - m) ^ 2 = e q ^ 2 - 2 * m * e q + m ^ 2 := fun q _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hm', Finset.sum_const, nsmul_eq_mul, hc]; ring
  have h4 : ∑ q ∈ I, (e q - m) ^ 2 = ∑ b ∈ Finset.range (K n), ∑ a ∈ Finset.range (K n),
      (e (a, b) - m) ^ 2 := by
    rw [hI, Finset.sum_product, Finset.sum_comm]
  have h5 : ∑ b ∈ Finset.range (K n), ∑ a ∈ Finset.range (K n - 1),
      (e (a + 1, b) - e (a, b)) ^ 2 ≤ 4 * ∑ q ∈ I, (e q - m) ^ 2 := by
    rw [h4, Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => var_low (K n) (fun a => e (a, b)) m
  have h6 : Ef c s (S K n) (y / K n ^ 2) ^ 2 ≤ m ^ 2 := by gcongr
  refine h5.trans ?_
  rw [h3]
  have : (K n : ℝ) ^ 2 * Ef c s (S K n) (y / K n ^ 2) ^ 2 ≤ (K n : ℝ) ^ 2 * m ^ 2 := by gcongr
  linarith

/-- one step of the energy decrement -/
lemma energy (K : ℕ → ℕ) (hK : ∀ j, 2 ≤ K j) (n : ℕ) (c s : ℝ) (hc : |c| ≤ 1) (hs : |s| ≤ 1) :
    ∫ y, (Ef c s (S K (n + 1)) y - Ef c s (S K (n + 1)) (y + c)) ^ 2 ≤
    8 * (K n ^ 2 * (∫ y, (1 - Ef c s (S K n) y ^ 2)) - ∫ y, (1 - Ef c s (S K (n + 1)) y ^ 2)) := by
  have hk2 : (2 : ℝ) ≤ K n := by exact_mod_cast hK n
  have hk1 : 1 ≤ K n := by linarith [hK n]
  set k := K n with hkd
  set E := Ef c s (S K (n + 1)) with hE
  set D := ∫ y, (E y - E (y + c)) ^ 2 with hD
  have hD0 : 0 ≤ D := integral_nonneg fun y => sq_nonneg _
  have iE : ∀ v, Integrable (fun y => 1 - E (y - v) ^ 2) := fun v =>
    (Ef_int c s hc hs (S K (n + 1))).comp_sub_right v
  have iD : ∀ v, Integrable (fun y => (E (y - v) - E (y - v + c)) ^ 2) := fun v =>
    (D_int c s hc hs (S K (n + 1)) c).comp_sub_right v
  have i0 : Integrable (fun y => 1 - Ef c s (S K n) (y / k ^ 2) ^ 2) :=
    (Ef_int c s hc hs (S K n)).comp_div (by positivity)
  have key : ∫ y, ∑ b ∈ Finset.range k, ∑ a ∈ Finset.range (k - 1),
      (E (y - (c * (a + 1 : ℕ) + s * b)) - E (y - (c * (a + 1 : ℕ) + s * b) + c)) ^ 2 ≤
      ∫ y, 4 * ((k : ℝ) ^ 2 * (1 - Ef c s (S K n) (y / k ^ 2) ^ 2)
        - ∑ q ∈ Finset.range k ×ˢ Finset.range k, (1 - E (y - (c * q.1 + s * q.2)) ^ 2)) := by
    refine integral_mono (integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun a _ =>
      iD _) (((i0.const_mul _).sub (integrable_finsetSum _ fun q _ => iE _)).const_mul _) ?_
    intro y
    have := point K hK n c s y
    simp only
    rw [Finset.sum_sub_distrib]
    have e2 : ∀ (a b : ℕ), y - (c * (a + 1 : ℕ) + s * b) + c = y - (c * a + s * b) := by
      intro a b; push_cast; ring
    simp_rw [e2]
    refine this.trans (le_of_eq ?_)
    simp; ring
  rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun a _ => iD _] at key
  have e1 : ∀ b ∈ Finset.range k, ∫ y, ∑ a ∈ Finset.range (k - 1),
      (E (y - (c * (a + 1 : ℕ) + s * b)) - E (y - (c * (a + 1 : ℕ) + s * b) + c)) ^ 2
      = (k - 1 : ℕ) * D := by
    intro b _
    rw [integral_finsetSum _ fun a _ => iD _]
    rw [Finset.sum_congr rfl fun a _ =>
      integral_sub_right_eq_self (fun y => (E y - E (y + c)) ^ 2) (c * (a + 1 : ℕ) + s * b)]
    simp [hD]
  rw [Finset.sum_congr rfl e1, integral_const_mul, integral_sub (i0.const_mul _)
    (integrable_finsetSum _ fun q _ => iE _), integral_finsetSum _ fun q _ => iE _,
    integral_const_mul] at key
  have e3 : ∀ q ∈ Finset.range k ×ˢ Finset.range k,
      ∫ y, (1 - E (y - (c * (q.1 : ℕ) + s * (q.2 : ℕ))) ^ 2) = ∫ y, (1 - E y ^ 2) := fun q _ =>
    integral_sub_right_eq_self (fun y => 1 - E y ^ 2) (c * (q.1 : ℕ) + s * (q.2 : ℕ))
  rw [Finset.sum_congr rfl e3] at key
  rw [Measure.integral_comp_div (fun y => 1 - Ef c s (S K n) y ^ 2) ((k : ℝ) ^ 2)] at key
  simp only [Finset.sum_const, Finset.card_range, Finset.card_product, nsmul_eq_mul,
    smul_eq_mul] at key
  rw [abs_of_nonneg (by positivity), Nat.cast_sub hk1] at key
  push_cast at key
  set X := ∫ y, (1 - Ef c s (S K n) y ^ 2)
  set Y := ∫ y, (1 - E y ^ 2)
  have h7 : (k : ℝ) * (k / 2 * D) ≤ k * ((k - 1) * D) := by gcongr; linarith
  have h8 : (k : ℝ) ^ 2 * D ≤ (k : ℝ) ^ 2 * (8 * (k ^ 2 * X - Y)) := by nlinarith
  have h9 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have h10 : D ≤ 8 * (k ^ 2 * X - Y) := le_of_mul_le_mul_left h8 h9
  exact h10

/-- one block of digits around the scale `ν ^ 2` -/
structure Blk (F T0 L : Finset ℕ) (k l ν : ℕ) : Prop where
  hk : 2 ≤ k
  hl : 0 < l
  h1 : ∀ A ∈ F, A % (k * l ^ 2) ∈ L
  h2 : ∀ A ∈ F, A / (k ^ 2 * l ^ 2) ∈ T0
  h3 : L.card ≤ l
  h4 : ∀ a ∈ L, a < l ^ 2
  h5 : l ≤ ν
  h6 : ν ≤ k * l

/-- genericity of a direction -/
def Gen (k l ν : ℕ) (η c s : ℝ) : Prop :=
  ∀ a b α β : ℤ, |a| < k → |b| < k → |α| ≤ 2 * ν ^ 2 → |β| ≤ 2 * ν ^ 2 →
    ¬ (k * l ^ 2 * a + α = 0 ∧ k * l ^ 2 * b + β = 0) →
    η < |((k * l ^ 2 * a + α : ℤ) : ℝ) * c + ((k * l ^ 2 * b + β : ℤ) : ℝ) * s|

lemma dig {F T0 L : Finset ℕ} {k l ν : ℕ} (h : Blk F T0 L k l ν) {A B : ℕ} (hA : A ∈ F) (hB : B ∈ F)
    (hAB : A / (k ^ 2 * l ^ 2) = B / (k ^ 2 * l ^ 2)) :
    ∃ a α : ℤ, |a| < k ∧ |α| ≤ ν ^ 2 ∧ (A : ℤ) - B = k * l ^ 2 * a + α := by
  have hk := h.hk
  have hl := h.hl
  have hl2 : 0 < l ^ 2 := by positivity
  have hw : 0 < k * l ^ 2 := by positivity
  have e : k ^ 2 * l ^ 2 = (k * l ^ 2) * k := by ring
  rw [e, ← Nat.div_div_eq_div_mul A, ← Nat.div_div_eq_div_mul B] at hAB
  have a1 := Nat.div_add_mod A (k * l ^ 2)
  have b1 := Nat.div_add_mod B (k * l ^ 2)
  have a2 := h.h4 _ (h.h1 A hA)
  have b2 := h.h4 _ (h.h1 B hB)
  have a3 := Nat.div_add_mod (A / (k * l ^ 2)) k
  have b3 := Nat.div_add_mod (B / (k * l ^ 2)) k
  have a4 := Nat.mod_lt (A / (k * l ^ 2)) (by omega : 0 < k)
  have b4 := Nat.mod_lt (B / (k * l ^ 2)) (by omega : 0 < k)
  rw [hAB] at a3
  have hν : l ^ 2 ≤ ν ^ 2 := Nat.pow_le_pow_left h.h5 2
  refine ⟨(A / (k * l ^ 2) : ℕ) - (B / (k * l ^ 2) : ℕ), (A % (k * l ^ 2) : ℕ) - (B % (k * l ^ 2) : ℕ), ?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> omega
  · rw [abs_le]
    have : ((l ^ 2 : ℕ) : ℤ) ≤ ((ν ^ 2 : ℕ) : ℤ) := by exact_mod_cast hν
    push_cast at this
    have a5 : (0 : ℤ) ≤ ((A % (k * l ^ 2) : ℕ) : ℤ) := Int.natCast_nonneg _
    have b5 : (0 : ℤ) ≤ ((B % (k * l ^ 2) : ℕ) : ℤ) := Int.natCast_nonneg _
    zify at a2 b2
    push_cast at a5 b5
    constructor <;> push_cast <;> omega
  · zify at a1 b1
    push_cast
    linear_combination -a1 + b1

/-- the value of a point -/
noncomputable def vl (c s : ℝ) (p : ℕ × ℕ) : ℝ := c * p.1 + s * p.2

/-- the ancestor of a point -/
def cls (k l : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1 / (k ^ 2 * l ^ 2), p.2 / (k ^ 2 * l ^ 2))

lemma same {F T0 L : Finset ℕ} {k l ν : ℕ} (h : Blk F T0 L k l ν) {η c s : ℝ} (hg : Gen k l ν η c s)
    {p q : ℕ × ℕ} (hp : p ∈ F ×ˢ F) (hq : q ∈ F ×ˢ F) (hpq : cls k l p = cls k l q)
    (m n : ℤ) (hm : |m| ≤ ν ^ 2) (hn : |n| ≤ ν ^ 2)
    (hv : |vl c s p - vl c s q - (m * c + n * s)| ≤ η) :
    (p.1 : ℤ) - q.1 = m ∧ (p.2 : ℤ) - q.2 = n := by
  simp only [cls, Prod.mk.injEq] at hpq
  rw [Finset.mem_product] at hp hq
  obtain ⟨a, α, ha, hα, e1⟩ := dig h hp.1 hq.1 hpq.1
  obtain ⟨b, β, hb, hβ, e2⟩ := dig h hp.2 hq.2 hpq.2
  by_contra hh
  have := hg a b (α - m) (β - n) ha hb ((abs_sub _ _).trans (by linarith))
    ((abs_sub _ _).trans (by linarith)) (by
      rintro ⟨h1, h2⟩; exact hh ⟨by linarith, by linarith⟩)
  refine absurd hv (not_le.2 (lt_of_lt_of_eq this ?_))
  congr 1
  have e1' : ((k * l ^ 2 * a + (α - m) : ℤ) : ℝ) = (p.1 : ℝ) - q.1 - m := by
    rw [show (k * l ^ 2 * a + (α - m) : ℤ) = (p.1 : ℤ) - q.1 - m by rw [e1]; ring]; push_cast; ring
  have e2' : ((k * l ^ 2 * b + (β - n) : ℤ) : ℝ) = (p.2 : ℝ) - q.2 - n := by
    rw [show (k * l ^ 2 * b + (β - n) : ℤ) = (p.2 : ℤ) - q.2 - n by rw [e2]; ring]; push_cast; ring
  rw [e1', e2']; unfold vl; ring

/-- sparseness of the digit sets -/
lemma sparse {F T0 L : Finset ℕ} {k l ν : ℕ} (h : Blk F T0 L k l ν) (U : Finset ℕ) (hU : U ⊆ F)
    (hd : ∀ A ∈ U, ∀ B ∈ U, A ≤ B + ν ^ 2) : U.card ≤ 3 * ν := by
  have hk := h.hk
  have hl := h.hl
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simp
  have hw : 0 < k * l ^ 2 := by positivity
  set w := k * l ^ 2 with hwd
  set m := U.min' hne / w with hm
  have hmem := U.min'_mem hne
  have hsub : U.image (fun A => (A / w, A % w)) ⊆ Finset.Icc m (m + 2 * ν ^ 2 / w) ×ˢ L := by
    intro x hx
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨Nat.div_le_div_right (U.min'_le A hA), ?_⟩,
      h.h1 A (hU hA)⟩
    have a1 := Nat.div_add_mod A w
    have b1 := Nat.div_add_mod (U.min' hne) w
    have b2 := h.h4 _ (h.h1 _ (hU hmem))
    rw [← hwd] at b2
    rw [← hm] at b1
    have hν : l ^ 2 ≤ ν ^ 2 := Nat.pow_le_pow_left h.h5 2
    have hh := hd A hA _ hmem
    have : A / w - m ≤ 2 * ν ^ 2 / w := by
      rw [Nat.le_div_iff_mul_le hw, Nat.sub_mul]
      rw [Nat.mul_comm (A / w), Nat.mul_comm m]
      omega
    simp only
    omega
  have hinj : (U.image (fun A => (A / w, A % w))).card = U.card := by
    refine Finset.card_image_of_injective _ fun A B hAB => ?_
    simp only [Prod.mk.injEq] at hAB
    rw [← Nat.div_add_mod A w, ← Nat.div_add_mod B w, hAB.1, hAB.2]
  have h1 := Finset.card_le_card hsub
  rw [hinj, Finset.card_product, Nat.card_Icc] at h1
  have h2 : (2 * ν ^ 2 / w) * l ≤ 2 * ν := by
    have h3 := Nat.div_mul_le_self (2 * ν ^ 2) w
    have h6 := h.h6
    set t := 2 * ν ^ 2 / w
    have hν : 0 < ν := lt_of_lt_of_le hl h.h5
    have : ν * (t * l) ≤ ν * (2 * ν) := by
      calc ν * (t * l) ≤ (k * l) * (t * l) := by gcongr
        _ = t * w := by rw [hwd]; ring
        _ ≤ _ := h3
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left this hν
  have h5 := h.h5
  calc U.card ≤ _ := h1
    _ ≤ (2 * ν ^ 2 / w + 1) * l := by
      have hh : ∀ t, m + t + 1 - m ≤ t + 1 := fun t => by omega
      exact Nat.mul_le_mul (hh _) h.h3
    _ ≤ 3 * ν := by rw [add_mul]; omega

/-- monotone chains: the number of elements is at most the sum of the number of coordinates -/
lemma chain_card (n n' : ℕ → ℕ) (hn : Monotone n) (hn' : Monotone n') (D : Finset ℕ)
    (hD : ∀ i ∈ D, n i + n' i = i) : D.card ≤ (D.image n).card + (D.image n').card := by
  induction D using Finset.induction_on_max with
  | empty => simp
  | insert a s hs ih =>
    have ih := ih fun i hi => hD i (Finset.mem_insert_of_mem hi)
    have ha : a ∉ s := fun h => lt_irrefl _ (hs a h)
    rw [Finset.card_insert_of_notMem ha, Finset.image_insert, Finset.image_insert]
    have m1 := Finset.card_le_card (Finset.subset_insert (n a) (s.image n))
    have m2 := Finset.card_le_card (Finset.subset_insert (n' a) (s.image n'))
    by_cases h1 : n a ∈ s.image n
    · by_cases h2 : n' a ∈ s.image n'
      · exfalso
        obtain ⟨i, hi, e1⟩ := Finset.mem_image.1 h1
        obtain ⟨j, hj, e2⟩ := Finset.mem_image.1 h2
        have q1 := hD a (Finset.mem_insert_self _ _)
        have q2 := hD i (Finset.mem_insert_of_mem hi)
        have q3 := hD j (Finset.mem_insert_of_mem hj)
        have q4 := hs i hi
        have q5 := hs j hj
        rcases le_total i j with hij | hij
        · have := hn hij; have := hn q5.le; omega
        · have := hn' hij; have := hn' q4.le; omega
      · rw [Finset.card_insert_of_notMem h2]; omega
    · rw [Finset.card_insert_of_notMem h1]; omega

/-- tent function -/
noncomputable def tent (δ x : ℝ) : ℝ := pp (x + δ) - 2 * pp x + pp (x - δ)

lemma tent_nonneg (δ x : ℝ) (hδ : 0 ≤ δ) : 0 ≤ tent δ x := by
  unfold tent pp
  rcases max_cases (x + δ) 0 with h1 | h1 <;> rcases max_cases x 0 with h2 | h2 <;>
  rcases max_cases (x - δ) 0 with h3 | h3 <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

lemma tent_zero (δ : ℝ) (hδ : 0 ≤ δ) : tent δ 0 = δ := by
  simp [tent, pp, hδ]

lemma tent_far (δ x : ℝ) (hδ : 0 ≤ δ) (hx : 0 < tent δ x) : |x| ≤ δ := by
  by_contra h
  rw [not_le] at h
  revert hx
  unfold tent pp
  rcases lt_abs.1 h with h | h
  · rw [max_eq_left, max_eq_left, max_eq_left] <;> intros <;> linarith
  · rw [max_eq_right, max_eq_right, max_eq_right] <;> intros <;> linarith

/-- second difference -/
noncomputable def T2 (c s δ : ℝ) (F : Finset ℕ) (y : ℝ) : ℝ :=
  G c s F (y + δ) - 2 * G c s F y + G c s F (y - δ)

lemma T2_eq (c s δ : ℝ) (F : Finset ℕ) (y : ℝ) : T2 c s δ F y = ∑ p ∈ F ×ˢ F,
    (tent δ (y - vl c s p) - tent δ (y - vl c s p - c) - tent δ (y - vl c s p - s)
      + tent δ (y - vl c s p - c - s)) := by
  unfold T2 G
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold P tent vl
  have : ∀ a b : ℝ, a = b → pp a = pp b := fun _ _ h => by rw [h]
  ring_nf

lemma T2_pos {c s δ : ℝ} (hδ : 0 ≤ δ) {F : Finset ℕ} {y : ℝ} (h : 0 < T2 c s δ F y) :
    ∃ p ∈ F ×ˢ F, ∃ e : Bool, |y - vl c s p - (if e then c + s else 0)| ≤ δ := by
  by_contra hh
  push Not at hh
  refine absurd h (not_lt.2 ?_)
  rw [T2_eq]
  refine Finset.sum_nonpos fun p hp => ?_
  have h1 : tent δ (y - vl c s p) ≤ 0 := by
    by_contra h2
    have := tent_far δ _ hδ (not_le.1 h2)
    have h3 := hh p hp false
    simp at h3; linarith
  have h2 : tent δ (y - vl c s p - c - s) ≤ 0 := by
    by_contra h2
    have := tent_far δ _ hδ (not_le.1 h2)
    have h3 := hh p hp true
    simp only [ite_true] at h3
    rw [show y - vl c s p - (c + s) = y - vl c s p - c - s by ring] at h3; linarith
  linarith [tent_nonneg δ (y - vl c s p - c) hδ, tent_nonneg δ (y - vl c s p - s) hδ]

lemma T2_low {c s δ : ℝ} (hδ : 0 ≤ δ) {F : Finset ℕ} {p : ℕ × ℕ} (hp : p ∈ F ×ˢ F)
    (h : T2 c s δ F (vl c s p) < δ) :
    ∃ q ∈ F ×ˢ F, ∃ e : Bool, |vl c s p - vl c s q - (if e then c else s)| ≤ δ := by
  by_contra hh
  push Not at hh
  refine absurd h (not_lt.2 ?_)
  rw [T2_eq]
  have h0 : ∀ q ∈ F ×ˢ F, tent δ (vl c s p - vl c s q) ≤ (tent δ (vl c s p - vl c s q)
      - tent δ (vl c s p - vl c s q - c) - tent δ (vl c s p - vl c s q - s)
      + tent δ (vl c s p - vl c s q - c - s)) := by
    intro q hq
    have h1 : tent δ (vl c s p - vl c s q - c) ≤ 0 := by
      by_contra h2
      have := tent_far δ _ hδ (not_le.1 h2)
      have h3 := hh q hq true
      simp at h3; linarith
    have h2 : tent δ (vl c s p - vl c s q - s) ≤ 0 := by
      by_contra h2
      have := tent_far δ _ hδ (not_le.1 h2)
      have h3 := hh q hq false
      simp at h3; linarith
    linarith [tent_nonneg δ (vl c s p - vl c s q - c - s) hδ]
  refine le_trans ?_ (Finset.sum_le_sum h0)
  have := Finset.single_le_sum (f := fun q => tent δ (vl c s p - vl c s q))
    (fun q _ => tent_nonneg δ _ hδ) hp
  simp only [sub_self] at this
  rwa [tent_zero δ hδ] at this

/-- the points whose value is within `H` of `x` -/
noncomputable def near (c s : ℝ) (F : Finset ℕ) (H x : ℝ) : Finset (ℕ × ℕ) :=
  (F ×ˢ F).filter (fun p => |vl c s p - x| ≤ H)

lemma half {F T0 L : Finset ℕ} {k l ν : ℕ} (h : Blk F T0 L k l ν) (D : Finset ℕ) (A n : ℕ → ℕ)
    (h1 : ∀ i ∈ D, ∀ j ∈ D, (A i : ℤ) - A j = n j - n i) (hF : ∀ i ∈ D, A i ∈ F)
    (hn : ∀ i ∈ D, n i ≤ ν ^ 2) : (D.image n).card ≤ 3 * ν := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨i0, hi0⟩
  · simp
  have hs : D.image n ⊆ (D.image A).image (fun a => A i0 + n i0 - a) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_image.2 ⟨A i, Finset.mem_image_of_mem _ hi, ?_⟩
    have := h1 i hi i0 hi0
    omega
  refine (Finset.card_le_card hs).trans (Finset.card_image_le.trans (sparse h _ ?_ ?_))
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    exact hF i hi
  · intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    have := h1 i hi j hj
    have := hn j hj
    omega

lemma chainL {F T0 L : Finset ℕ} {k l ν M0 : ℕ} (h : Blk F T0 L k l ν) (hM : 1 ≤ M0)
    (hν : ν = 7 * M0) {η c s δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hg : Gen k l ν η c s)
    (hc : |c| ≤ 1) (hs : |s| ≤ 1) (hδ : δ = η / (2 * ν ^ 2)) (x : ℝ)
    (hx : ((near c s F (4 * ν ^ 2 + 10) x).image (cls k l)).card ≤ M0)
    (p0 : ℕ × ℕ) (hp0 : p0 ∈ F ×ˢ F) (hp0x : |vl c s p0 - x| ≤ 2) :
    ∃ p ∈ F ×ˢ F, |vl c s p - x| ≤ 2 * ν ^ 2 + 3 ∧ δ ≤ T2 c s δ F (vl c s p) := by
  by_contra hh
  push Not at hh
  have hνr : (7 : ℝ) ≤ ν := by rw [hν]; push_cast; have : (1 : ℝ) ≤ M0 := by exact_mod_cast hM
                               linarith
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδN : (ν : ℝ) ^ 2 * δ = η / 2 := by rw [hδ]; field_simp
  have ex : ∀ p : ℕ × ℕ, ∃ r : (ℕ × ℕ) × Bool, p ∈ F ×ˢ F → |vl c s p - x| ≤ 2 * ν ^ 2 + 3 →
      r.1 ∈ F ×ˢ F ∧ |vl c s p - vl c s r.1 - (if r.2 then c else s)| ≤ δ := by
    intro p
    by_cases hp : p ∈ F ×ˢ F ∧ |vl c s p - x| ≤ 2 * ν ^ 2 + 3
    · obtain ⟨q, hq, e, he⟩ := T2_low hδ0.le hp.1 (hh p hp.1 hp.2)
      exact ⟨(q, e), fun _ _ => ⟨hq, he⟩⟩
    · exact ⟨(p, true), fun h1 h2 => absurd ⟨h1, h2⟩ hp⟩
  choose nx hnx using ex
  let st : ℕ → (ℕ × ℕ) × ℕ × ℕ := fun l => Nat.rec (p0, 0, 0) (fun _ q => ((nx q.1).1,
    if (nx q.1).2 then (q.2.1 + 1, q.2.2) else (q.2.1, q.2.2 + 1))) l
  have st0 : st 0 = (p0, 0, 0) := rfl
  have stS : ∀ i, st (i + 1) = ((nx (st i).1).1,
    if (nx (st i).1).2 then ((st i).2.1 + 1, (st i).2.2) else ((st i).2.1, (st i).2.2 + 1)) :=
    fun i => rfl
  have hsum : ∀ i, (st i).2.1 + (st i).2.2 = i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [stS]; dsimp only; split_ifs <;> dsimp only <;> omega
  have mn : Monotone fun i => (st i).2.1 := monotone_nat_of_le_succ fun i => by
    rw [stS]; dsimp only; split_ifs <;> simp
  have mn' : Monotone fun i => (st i).2.2 := monotone_nat_of_le_succ fun i => by
    rw [stS]; dsimp only; split_ifs <;> simp
  have pos : ∀ i ≤ ν ^ 2, |vl c s (st i).1 - (vl c s p0 - (st i).2.1 * c - (st i).2.2 * s)| ≤ i * δ →
      |vl c s (st i).1 - x| ≤ ν ^ 2 + 3 := by
    intro i hi hv
    have h1 : (i : ℝ) ≤ ν ^ 2 := by exact_mod_cast hi
    have h2 : (i : ℝ) * δ ≤ 1 := by nlinarith
    have h3 : ((st i).2.1 : ℝ) + (st i).2.2 = i := by exact_mod_cast hsum i
    have h4 : |((st i).2.1 : ℝ) * c| ≤ (st i).2.1 := by
      rw [abs_mul, Nat.abs_cast]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) hc
    have h5 : |((st i).2.2 : ℝ) * s| ≤ (st i).2.2 := by
      rw [abs_mul, Nat.abs_cast]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) hs
    rw [abs_le] at *
    constructor <;> linarith [hv.1, hv.2, h4.1, h4.2, h5.1, h5.2, hp0x.1, hp0x.2]
  have inv : ∀ i ≤ ν ^ 2, (st i).1 ∈ F ×ˢ F ∧
      |vl c s (st i).1 - (vl c s p0 - (st i).2.1 * c - (st i).2.2 * s)| ≤ i * δ := by
    intro i
    induction i with
    | zero => intro _; rw [st0]; simpa using hp0
    | succ i ih =>
      intro hi
      obtain ⟨i1, i2⟩ := ih (by omega)
      have i3 := pos i (by omega) i2
      obtain ⟨j1, j2⟩ := hnx (st i).1 i1 (by nlinarith [sq_nonneg (ν : ℝ)])
      rw [stS]
      refine ⟨j1, ?_⟩
      dsimp only
      split_ifs with hb
      · rw [ite_eq_left hb] at j2
        push_cast
        rw [abs_le] at *
        constructor <;> linarith [i2.1, i2.2, j2.1, j2.2]
      · rw [ite_eq_right hb] at j2
        push_cast
        rw [abs_le] at *
        constructor <;> linarith [i2.1, i2.2, j2.1, j2.2]
  set I := Finset.range (ν ^ 2 + 1) with hI
  have hIm : ∀ i ∈ I, i ≤ ν ^ 2 := fun i hi => by rw [hI, Finset.mem_range] at hi; omega
  have himg : I.image (fun i => cls k l (st i).1) ⊆ (near c s F (4 * ν ^ 2 + 10) x).image (cls k l) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨i1, i2⟩ := inv i (hIm i hi)
    have i3 := pos i (hIm i hi) i2
    refine Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨i1, by nlinarith [sq_nonneg (ν : ℝ)]⟩)
  have hfib : ∀ a ∈ I.image (fun i => cls k l (st i).1),
      (I.filter fun i => cls k l (st i).1 = a).card ≤ 6 * ν := by
    intro a _
    set D := I.filter fun i => cls k l (st i).1 = a with hD
    have hDI : ∀ i ∈ D, i ≤ ν ^ 2 := fun i hi => hIm i (Finset.mem_filter.1 hi).1
    have hdiff : ∀ i ∈ D, ∀ j ∈ D, (((st i).1.1 : ℤ) - (st j).1.1 = (st j).2.1 - (st i).2.1) ∧
        (((st i).1.2 : ℤ) - (st j).1.2 = (st j).2.2 - (st i).2.2) := by
      intro i hi j hj
      obtain ⟨i1, i2⟩ := inv i (hDI i hi)
      obtain ⟨j1, j2⟩ := inv j (hDI j hj)
      have q1 := hsum i
      have q2 := hsum j
      have q3 := hDI i hi
      have q4 := hDI j hj
      refine same h hg i1 j1 ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
        _ _ ?_ ?_ ?_
      · rw [abs_le]; zify at q1 q2 q3 q4; constructor <;> linarith [Int.natCast_nonneg (st i).2.1, Int.natCast_nonneg (st i).2.2, Int.natCast_nonneg (st j).2.1, Int.natCast_nonneg (st j).2.2]
      · rw [abs_le]; zify at q1 q2 q3 q4; constructor <;> linarith [Int.natCast_nonneg (st i).2.1, Int.natCast_nonneg (st i).2.2, Int.natCast_nonneg (st j).2.1, Int.natCast_nonneg (st j).2.2]
      · have h1 : (i : ℝ) ≤ ν ^ 2 := by exact_mod_cast q3
        have h2 : (j : ℝ) ≤ ν ^ 2 := by exact_mod_cast q4
        have h3 : (i : ℝ) * δ ≤ η / 2 := by nlinarith
        have h4 : (j : ℝ) * δ ≤ η / 2 := by nlinarith
        push_cast
        rw [abs_le] at *
        constructor <;> linarith [i2.1, i2.2, j2.1, j2.2]
    have c1 := chain_card _ _ mn mn' D (fun i _ => hsum i)
    have c2 := half h D (fun i => (st i).1.1) (fun i => (st i).2.1)
      (fun i hi j hj => (hdiff i hi j hj).1)
      (fun i hi => (Finset.mem_product.1 (inv i (hDI i hi)).1).1)
      (fun i hi => by have := hsum i; have := hDI i hi; omega)
    have c3 := half h D (fun i => (st i).1.2) (fun i => (st i).2.2)
      (fun i hi j hj => (hdiff i hi j hj).2)
      (fun i hi => (Finset.mem_product.1 (inv i (hDI i hi)).1).2)
      (fun i hi => by have := hsum i; have := hDI i hi; omega)
    omega
  have hcard := Finset.card_le_mul_card_image I (6 * ν) hfib
  have h1 := (Finset.card_le_card himg).trans hx
  have h2 : ν ^ 2 + 1 ≤ 6 * ν * M0 := by
    calc ν ^ 2 + 1 = I.card := by simp [hI]
      _ ≤ _ := hcard
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  rw [hν] at h2
  nlinarith

lemma stepC {F T0 L : Finset ℕ} {k l ν M0 : ℕ} (h : Blk F T0 L k l ν) (hM : 1 ≤ M0)
    (hν : ν = 7 * M0) {η c s δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hg : Gen k l ν η c s)
    (hc : |c| ≤ 1) (hs : |s| ≤ 1) (hδ : δ = η / (2 * ν ^ 2)) (x : ℝ)
    (hx : ((near c s F (4 * ν ^ 2 + 10) x).image (cls k l)).card ≤ M0)
    (w : ℝ) (hw : |w - x| ≤ 2 * ν ^ 2 + 3) :
    ∃ a < ν ^ 2, T2 c s δ F (w + ((a + 1 : ℕ) : ℝ) * c) ≤ 0 := by
  by_contra hh
  push Not at hh
  have hνr : (7 : ℝ) ≤ ν := by rw [hν]; push_cast; have : (1 : ℝ) ≤ M0 := by exact_mod_cast hM
                               linarith
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : 2 * δ ≤ η := by
    have : (ν : ℝ) ^ 2 * δ = η / 2 := by rw [hδ]; field_simp
    have h4 : (4 : ℝ) ≤ (ν : ℝ) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h4 hδ0.le
    linarith
  have ex : ∀ a : ℕ, ∃ r : (ℕ × ℕ) × Bool, a < ν ^ 2 → r.1 ∈ F ×ˢ F ∧
      |w + ((a + 1 : ℕ) : ℝ) * c - vl c s r.1 - (if r.2 then c + s else 0)| ≤ δ := by
    intro a
    by_cases ha : a < ν ^ 2
    · obtain ⟨q, hq, e, he⟩ := T2_pos hδ0.le (hh a ha)
      exact ⟨(q, e), fun _ => ⟨hq, he⟩⟩
    · exact ⟨((0, 0), true), fun h1 => absurd h1 ha⟩
  choose q hq using ex
  set I := Finset.range (ν ^ 2) with hI
  have himg : I.image (fun i => (cls k l (q i).1, (q i).2)) ⊆
      (near c s F (4 * ν ^ 2 + 10) x).image (cls k l) ×ˢ (Finset.univ : Finset Bool) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
    rw [hI, Finset.mem_range] at hi
    obtain ⟨i1, i2⟩ := hq i hi
    refine Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨i1, ?_⟩),
      Finset.mem_univ _⟩
    have h1 : ((i + 1 : ℕ) : ℝ) ≤ ν ^ 2 := by exact_mod_cast hi
    have h4 : |((i + 1 : ℕ) : ℝ) * c| ≤ (i + 1 : ℕ) := by
      rw [abs_mul, Nat.abs_cast]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) hc
    have h5 : |(if (q i).2 then c + s else 0 : ℝ)| ≤ 2 := by
      split_ifs
      · exact (abs_add_le _ _).trans (by linarith)
      · simp
    have h6 := sq_nonneg (ν : ℝ)
    rw [abs_le] at *
    constructor <;> linarith [i2.1, i2.2, h4.1, h4.2, h5.1, h5.2, hw.1, hw.2]
  have hfib : ∀ a ∈ I.image (fun i => (cls k l (q i).1, (q i).2)),
      (I.filter fun i => (cls k l (q i).1, (q i).2) = a).card ≤ 3 * ν := by
    intro a _
    set D := I.filter fun i => (cls k l (q i).1, (q i).2) = a with hD
    have hDI : ∀ i ∈ D, i < ν ^ 2 := fun i hi => Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    have hdiff : ∀ i ∈ D, ∀ j ∈ D, (((q i).1.1 : ℤ) - (q j).1.1 = (i : ℤ) - j) := by
      intro i hi j hj
      obtain ⟨i1, i2⟩ := hq i (hDI i hi)
      obtain ⟨j1, j2⟩ := hq j (hDI j hj)
      have q3 := hDI i hi
      have q4 := hDI j hj
      have e := (Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm
      simp only [Prod.mk.injEq] at e
      rw [e.2] at i2
      refine (same h hg i1 j1 e.1 ((i : ℤ) - j) 0 ?_ ?_ ?_).1
      · rw [abs_le]; zify at q3 q4; constructor <;> linarith [Int.natCast_nonneg i, Int.natCast_nonneg j]
      · simp
      · push_cast at *
        rw [abs_le] at *
        constructor <;> linarith [i2.1, i2.2, j2.1, j2.2]
    have hinj : (D.image fun i => (q i).1.1).card = D.card := by
      refine Finset.card_image_of_injOn fun i hi j hj hij => ?_
      have := hdiff i hi j hj
      rw [hij] at this; omega
    rw [← hinj]
    refine sparse h _ ?_ ?_
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      exact (Finset.mem_product.1 (hq i (hDI i hi)).1).1
    · intro y hy z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
      have := hdiff i hi j hj
      have := hDI i hi
      omega
  have hcard := Finset.card_le_mul_card_image I (3 * ν) hfib
  have h1 := Finset.card_le_card himg
  rw [Finset.card_product] at h1
  have h2 : ν ^ 2 ≤ 3 * ν * (M0 * 2) := by
    calc ν ^ 2 = I.card := by simp [hI]
      _ ≤ _ := hcard
      _ ≤ _ := Nat.mul_le_mul_left _ (h1.trans (by simpa using hx))
  rw [hν] at h2
  nlinarith

lemma mult {F T0 L : Finset ℕ} {k l ν M0 : ℕ} (h : Blk F T0 L k l ν)
    {η c s H : ℝ} (hη : 0 < η) (hg : Gen k l ν η c s) (x : ℝ)
    (hx : ((near c s F H x).image (cls k l)).card ≤ M0) :
    (near c s F H x).card ≤ (⌊2 * H / η⌋₊ + 1) * M0 := by
  refine (Finset.card_le_mul_card_image _ (⌊2 * H / η⌋₊ + 1) ?_).trans (Nat.mul_le_mul_left _ hx)
  intro a _
  have : ((near c s F H x).filter fun p => cls k l p = a).card ≤
      (Finset.range (⌊2 * H / η⌋₊ + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun p => ⌊(vl c s p - x + H) / η⌋₊) ?_ ?_
    · intro p hp
      have h1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
      rw [abs_le] at h1
      simp only [Finset.coe_range, Set.mem_Iio]
      refine Nat.lt_succ_of_le (Nat.floor_le_floor ?_)
      gcongr; linarith
    · intro p hp q hq hpq
      have p1 := Finset.mem_filter.1 hp
      have q1 := Finset.mem_filter.1 hq
      have p2 := Finset.mem_filter.1 p1.1
      have q2 := Finset.mem_filter.1 q1.1
      have p3 := abs_le.1 p2.2
      have q3 := abs_le.1 q2.2
      simp only at hpq
      have p4 : 0 ≤ (vl c s p - x + H) / η := div_nonneg (by linarith) hη.le
      have q4 : 0 ≤ (vl c s q - x + H) / η := div_nonneg (by linarith) hη.le
      have a1 := Nat.floor_le p4
      have a2 := Nat.lt_floor_add_one ((vl c s p - x + H) / η)
      have b1 := Nat.floor_le q4
      have b2 := Nat.lt_floor_add_one ((vl c s q - x + H) / η)
      rw [hpq] at a1 a2
      have e : (vl c s p - x + H) / η - (vl c s q - x + H) / η = (vl c s p - vl c s q) / η := by
        ring
      have g1 : (vl c s p - vl c s q) / η < 1 := by linarith
      have g2 : -1 < (vl c s p - vl c s q) / η := by linarith
      rw [div_lt_iff₀ hη] at g1
      rw [lt_div_iff₀ hη] at g2
      have := same h hg p2.1 q2.1 (p1.2.trans q1.2.symm) 0 0 (by simp) (by simp)
        (by rw [abs_le]; constructor <;> push_cast <;> linarith)
      ext <;> omega
  simpa using this

lemma G_near (c s : ℝ) (hc : |c| ≤ 1) (hs : |s| ≤ 1) (F : Finset ℕ) (H x y : ℝ)
    (hy : |y - x| ≤ H - 2) : G c s F y = ∑ p ∈ near c s F H x, P c s (y - vl c s p) := by
  unfold G near
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hn => P_zero c s _ hc hs ?_
  have : H < |vl c s p - x| := by
    by_contra h; exact hn (Finset.mem_filter.2 ⟨hp, not_lt.1 h⟩)
  have h2 := abs_sub_le (vl c s p) y x
  rw [abs_sub_comm (vl c s p) y] at h2
  linarith

set_option maxHeartbeats 1000000 in
lemma loc (M0 : ℕ) (hM : 1 ≤ M0) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (ν : ℕ), ν = 7 * M0 → ∀ (F T0 L : Finset ℕ) (k l : ℕ) (_ : Blk F T0 L k l ν)
      (c s : ℝ) (_ : |c| ≤ 1) (_ : |s| ≤ 1) (_ : Gen k l ν η c s) (x : ℝ)
      (_ : ((near c s F (4 * ν ^ 2 + 10) x).image (cls k l)).card ≤ M0)
      (p0 : ℕ × ℕ) (_ : p0 ∈ F ×ˢ F) (_ : |vl c s p0 - x| ≤ 2),
      ENNReal.ofReal κ ≤ ∫⁻ y in Set.Icc (x - (4 * ν ^ 2 + 10)) (x + (4 * ν ^ 2 + 10)),
        ENNReal.ofReal (∑ a ∈ Finset.range (ν ^ 2),
          (Ef c s F y - Ef c s F (y + ((a + 1 : ℕ) : ℝ) * c)) ^ 2) := by
  set N : ℕ := 7 * M0 with hN
  have hνr : (7 : ℝ) ≤ N := by
    rw [hN]; push_cast; have : (1 : ℝ) ≤ M0 := by exact_mod_cast hM
    linarith
  set M1 : ℕ := (⌊2 * (4 * (N : ℝ) ^ 2 + 10) / η⌋₊ + 1) * M0 with hM1
  have hM1p : (1 : ℝ) ≤ M1 := by
    have : 1 ≤ M1 := Nat.mul_pos (Nat.succ_pos _) hM
    exact_mod_cast this
  set δ : ℝ := η / (2 * N ^ 2) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]; nlinarith
  set B : ℝ := 1 + 2 * M1 / η ^ 2 with hB
  have hBp : 0 < B := by positivity
  set δ2 : ℝ := δ / (64 * M1) with hδ2
  have hδ2p : 0 < δ2 := by positivity
  have hδ21 : δ2 ≤ 1 := by
    rw [hδ2, div_le_one (by positivity)]; linarith
  refine ⟨((δ / 8) / B ^ 2) ^ 2 * (2 * δ2), by positivity, ?_⟩
  rintro ν rfl F T0 L k l h c s hc hs hg x hx p0 hp0 hp0x
  obtain ⟨p, hp, hpx, hpT⟩ := chainL h hM rfl hη hη1 hg hc hs hδ x hx p0 hp0 hp0x
  obtain ⟨a, ha, haT⟩ := stepC h hM rfl hη hη1 hg hc hs hδ x hx _ hpx
  have hm := mult h hη hg x hx
  rw [← hM1] at hm
  have hmr : ((near c s F (4 * (N : ℝ) ^ 2 + 10) x).card : ℝ) ≤ M1 := by exact_mod_cast hm
  have hcη : η < |c| := by
    have := hg 0 0 1 0 (by simp; have := h.hk; omega) (by simp; have := h.hk; omega)
      (by rw [abs_one]; have : (1 : ℤ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
          nlinarith) (by simp) (by simp)
    simpa using this
  have hsη : η < |s| := by
    have := hg 0 0 0 1 (by simp; have := h.hk; omega) (by simp; have := h.hk; omega) (by simp)
      (by rw [abs_one]; have : (1 : ℤ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
          nlinarith) (by simp)
    simpa using this
  have hcs1 : |c * s| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg c, abs_nonneg s]
  have hcs2 : η ^ 2 ≤ |c * s| := by rw [abs_mul, sq]; gcongr
  have hcs0 : 0 < |c * s| := lt_of_lt_of_le (by positivity) hcs2
  set v : ℝ := ((a + 1 : ℕ) : ℝ) * c with hv
  have hva : |v| ≤ N ^ 2 := by
    have h1 : ((a + 1 : ℕ) : ℝ) ≤ N ^ 2 := by exact_mod_cast ha
    rw [hv, abs_mul, Nat.abs_cast]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hc).trans h1
  have Glip : ∀ y1 y2, |y1 - x| ≤ 3 * N ^ 2 + 6 → |y2 - x| ≤ 3 * N ^ 2 + 6 →
      |G c s F y1 - G c s F y2| ≤ 4 * M1 * |y1 - y2| := by
    intro y1 y2 h1 h2
    have hh := sq_nonneg (N : ℝ)
    rw [G_near c s hc hs F (4 * (N : ℝ) ^ 2 + 10) x y1 (by linarith),
      G_near c s hc hs F (4 * (N : ℝ) ^ 2 + 10) x y2 (by linarith), ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (4 * |y1 - y2|) ?_).trans ?_)
    · intro q _
      refine (P_lip c s _ _).trans (le_of_eq ?_)
      congr 2; ring
    · rw [nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_right hmr (by positivity : 0 ≤ 4 * |y1 - y2|)]
  have Gb : ∀ y1, |y1 - x| ≤ 3 * N ^ 2 + 6 → G c s F y1 / (c * s) ≤ 2 * M1 / η ^ 2 := by
    intro y1 h1
    have hh := sq_nonneg (N : ℝ)
    have h2 : |G c s F y1| ≤ 2 * M1 := by
      rw [G_near c s hc hs F (4 * (N : ℝ) ^ 2 + 10) x y1 (by linarith)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ 2 ?_).trans ?_)
      · intro q _; exact P_bdd c s _ hc
      · rw [nsmul_eq_mul]; linarith
    refine (le_abs_self _).trans ?_
    rw [abs_div]
    gcongr
  set Δ : ℝ → ℝ := fun y => G c s F y - G c s F (y + v) with hΔ
  set w := vl c s p with hw
  have hy0 : ∃ y0, |y0 - w| ≤ δ ∧ δ / 4 ≤ |Δ y0| := by
    by_contra hh
    push Not at hh
    have h1 := hh (w + δ) (by simp [abs_of_pos hδ0])
    have h2 := hh w (by simp [hδ0.le])
    have h3 := hh (w - δ) (by simp [abs_of_pos hδ0])
    unfold T2 at hpT haT
    simp only [hΔ] at h1 h2 h3
    rw [show w + v + δ = w + δ + v by ring, show w + v - δ = w - δ + v by ring] at haT
    rw [abs_lt] at h1 h2 h3
    linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  obtain ⟨y0, hy0, hyΔ⟩ := hy0
  have hy0x : |y0 - x| ≤ 2 * N ^ 2 + 4 := by
    have := abs_sub_le y0 w x; linarith
  have hsub : Set.Icc (y0 - δ2) (y0 + δ2) ⊆
      Set.Icc (x - (4 * (N : ℝ) ^ 2 + 10)) (x + (4 * (N : ℝ) ^ 2 + 10)) := by
    have hh := sq_nonneg (N : ℝ)
    rw [abs_le] at hy0x
    refine Set.Icc_subset_Icc ?_ ?_ <;> linarith [hy0x.1, hy0x.2]
  have hlow : ∀ y ∈ Set.Icc (y0 - δ2) (y0 + δ2), ENNReal.ofReal (((δ / 8) / B ^ 2) ^ 2) ≤
      ENNReal.ofReal (∑ a ∈ Finset.range (N ^ 2),
          (Ef c s F y - Ef c s F (y + ((a + 1 : ℕ) : ℝ) * c)) ^ 2) := by
    intro y hy
    refine ENNReal.ofReal_le_ofReal ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun a : ℕ =>
      (Ef c s F y - Ef c s F (y + ((a + 1 : ℕ) : ℝ) * c)) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.2 ha))
    rw [← hv]
    have hyy : |y - y0| ≤ δ2 := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    have hh := sq_nonneg (N : ℝ)
    have b1 : |y - x| ≤ 2 * N ^ 2 + 5 := by have := abs_sub_le y y0 x; linarith
    have b2 : |y + v - x| ≤ 3 * N ^ 2 + 6 := by
      rw [show y + v - x = (y - x) + v by ring]; exact (abs_add_le _ _).trans (by linarith)
    have b3 : |y0 + v - x| ≤ 3 * N ^ 2 + 6 := by
      rw [show y0 + v - x = (y0 - x) + v by ring]; exact (abs_add_le _ _).trans (by linarith)
    have l1 := Glip y y0 (by linarith) (by linarith)
    have l2 := Glip (y + v) (y0 + v) b2 b3
    rw [show y + v - (y0 + v) = y - y0 by ring] at l2
    have l3 : 4 * (M1 : ℝ) * |y - y0| ≤ δ / 16 := by
      calc 4 * (M1 : ℝ) * |y - y0| ≤ 4 * M1 * δ2 := by gcongr
        _ = _ := by rw [hδ2]; field_simp; norm_num
    have l4 : δ / 8 ≤ |G c s F y - G c s F (y + v)| := by
      simp only [hΔ] at hyΔ
      have t1 := abs_sub_abs_le_abs_sub (G c s F y0 - G c s F (y0 + v)) (G c s F y - G c s F (y + v))
      have t2 : |(G c s F y0 - G c s F (y0 + v)) - (G c s F y - G c s F (y + v))| ≤ δ / 16 + δ / 16 := by
        rw [show (G c s F y0 - G c s F (y0 + v)) - (G c s F y - G c s F (y + v)) =
          (G c s F (y + v) - G c s F (y0 + v)) - (G c s F y - G c s F y0) by ring]
        exact (abs_sub _ _).trans (by linarith)
      linarith
    have g1 := G_div_nonneg c s F y
    have g2 := G_div_nonneg c s F (y + v)
    have g3 := Gb y (by linarith)
    have g4 := Gb (y + v) b2
    have g5 : δ / 8 ≤ |G c s F (y + v) / (c * s) - G c s F y / (c * s)| := by
      rw [← sub_div, abs_div, abs_sub_comm, le_div_iff₀ hcs0]
      nlinarith
    have g6 : (δ / 8) / B ^ 2 ≤ |Ef c s F y - Ef c s F (y + v)| := by
      unfold Ef
      rw [show 1 / (1 + G c s F y / (c * s)) - 1 / (1 + G c s F (y + v) / (c * s)) =
        (G c s F (y + v) / (c * s) - G c s F y / (c * s)) /
        ((1 + G c s F y / (c * s)) * (1 + G c s F (y + v) / (c * s))) by
          rw [div_sub_div _ _ (by linarith) (by linarith)]; congr 1; ring]
      rw [abs_div, abs_of_pos (a := (1 + _) * _) (by positivity), sq B]
      have u1 : 1 + G c s F y / (c * s) ≤ B := by linarith
      have u2 : 1 + G c s F (y + v) / (c * s) ≤ B := by linarith
      gcongr
    rw [← sq_abs (Ef c s F y - _)]
    gcongr
  calc ENNReal.ofReal (((δ / 8) / B ^ 2) ^ 2 * (2 * δ2))
      = ∫⁻ _ in Set.Icc (y0 - δ2) (y0 + δ2), ENNReal.ofReal (((δ / 8) / B ^ 2) ^ 2) := by
        rw [setLIntegral_const, Real.volume_Icc, ENNReal.ofReal_mul (by positivity)]
        congr 2; ring
    _ ≤ ∫⁻ y in Set.Icc (y0 - δ2) (y0 + δ2), ENNReal.ofReal (∑ a ∈ Finset.range (N ^ 2),
          (Ef c s F y - Ef c s F (y + ((a + 1 : ℕ) : ℝ) * c)) ^ 2) :=
        setLIntegral_mono' measurableSet_Icc hlow
    _ ≤ _ := lintegral_mono_set hsub

lemma shift_int (c s : ℝ) (hc : |c| ≤ 1) (hs : |s| ≤ 1) (F : Finset ℕ) (m : ℕ) :
    ∫ y, (Ef c s F y - Ef c s F (y + (m : ℝ) * c)) ^ 2 ≤
      m ^ 2 * ∫ y, (Ef c s F y - Ef c s F (y + c)) ^ 2 := by
  have ii : ∀ i : ℕ, Integrable fun y =>
      (Ef c s F (y + (i : ℝ) * c) - Ef c s F (y + (i : ℝ) * c + c)) ^ 2 := fun i =>
    (D_int c s hc hs F c).comp_add_right ((i : ℝ) * c)
  have h : ∫ y, (Ef c s F y - Ef c s F (y + (m : ℝ) * c)) ^ 2 ≤ ∫ y, (m : ℝ) *
      ∑ i ∈ Finset.range m, (Ef c s F (y + (i : ℝ) * c) - Ef c s F (y + (i : ℝ) * c + c)) ^ 2 := by
    refine integral_mono (D_int c s hc hs F _)
      ((integrable_finsetSum _ fun i _ => ii i).const_mul _) fun y => ?_
    have h1 := Finset.sum_range_sub' (fun i : ℕ => Ef c s F (y + (i : ℝ) * c)) m
    have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.range m)
      (f := fun i : ℕ => Ef c s F (y + (i : ℝ) * c) - Ef c s F (y + ((i + 1 : ℕ) : ℝ) * c))
    rw [h1, Finset.card_range] at h2
    simp only [Nat.cast_zero, zero_mul, add_zero] at h2
    refine h2.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show y + ((i + 1 : ℕ) : ℝ) * c = y + (i : ℝ) * c + c by push_cast; ring]
  refine h.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_finsetSum _ fun i _ => ii i]
  have e : ∀ i ∈ Finset.range m, ∫ y,
      (Ef c s F (y + (i : ℝ) * c) - Ef c s F (y + (i : ℝ) * c + c)) ^ 2 =
      ∫ y, (Ef c s F y - Ef c s F (y + c)) ^ 2 := fun i _ =>
    integral_add_right_eq_self (fun y => (Ef c s F y - Ef c s F (y + c)) ^ 2) ((i : ℝ) * c)
  rw [Finset.sum_congr rfl e]
  simp; ring

lemma tonelli (q : ℝ → ℝ≥0∞) (hq : Measurable q) (H : ℝ) :
    Measurable (fun x => ∫⁻ y in Set.Icc (x - H) (x + H), q y) ∧
    ∫⁻ x, ∫⁻ y in Set.Icc (x - H) (x + H), q y = ENNReal.ofReal (2 * H) * ∫⁻ y, q y := by
  have hS : MeasurableSet {z : ℝ × ℝ | z.1 - H ≤ z.2 ∧ z.2 ≤ z.1 + H} :=
    (measurableSet_le (measurable_fst.sub_const H) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.add_const H))
  have hm : Measurable ({z : ℝ × ℝ | z.1 - H ≤ z.2 ∧ z.2 ≤ z.1 + H}.indicator fun z => q z.2) :=
    (hq.comp measurable_snd).indicator hS
  have e : ∀ x, ∫⁻ y in Set.Icc (x - H) (x + H), q y =
      ∫⁻ y, ({z : ℝ × ℝ | z.1 - H ≤ z.2 ∧ z.2 ≤ z.1 + H}.indicator fun z => q z.2) (x, y) := by
    intro x
    rw [← lintegral_indicator measurableSet_Icc]
    rfl
  simp_rw [e]
  refine ⟨hm.lintegral_prod_right', ?_⟩
  rw [lintegral_lintegral_swap (f := fun x y =>
    ({z : ℝ × ℝ | z.1 - H ≤ z.2 ∧ z.2 ≤ z.1 + H}.indicator fun z => q z.2) (x, y)) hm.aemeasurable, ← lintegral_const_mul _ hq]
  refine lintegral_congr fun y => ?_
  have e2 : ∀ x, ({z : ℝ × ℝ | z.1 - H ≤ z.2 ∧ z.2 ≤ z.1 + H}.indicator fun z => q z.2) (x, y) =
      (Set.Icc (y - H) (y + H)).indicator (fun _ => q y) x := by
    intro x
    by_cases h : x ∈ Set.Icc (y - H) (y + H)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem]
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem]
      rintro ⟨h1, h2⟩
      exact h ⟨by simp only at h2; linarith, by simp only at h1; linarith⟩
  simp_rw [e2]
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, mul_comm]
  congr 2; ring

lemma crowd {F T0 L : Finset ℕ} {k l ν M0 : ℕ} (h : Blk F T0 L k l ν) (hM : 1 ≤ M0)
    {c s : ℝ} (hc : |c| ≤ 1) (hs : |s| ≤ 1) :
    volume {x : ℝ | M0 < ((near c s F (4 * ν ^ 2 + 10) x).image (cls k l)).card} ≤
      ENNReal.ofReal (32 * (k ^ 2 * l ^ 2 * T0.card ^ 2) / M0) := by
  set ρ : ℕ := k ^ 2 * l ^ 2 with hρ
  have hk := h.hk
  have hl := h.hl
  have hρ1 : 1 ≤ ρ := Nat.mul_pos (by positivity) (by positivity)
  have hρν : ν ^ 2 ≤ ρ := by rw [hρ, ← mul_pow]; exact Nat.pow_le_pow_left h.h6 2
  have hρ1r : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ1
  have hρνr : (ν : ℝ) ^ 2 ≤ ρ := by exact_mod_cast hρν
  set H : ℝ := 4 * ν ^ 2 + 10 with hH
  have hHρ : H ≤ 14 * ρ := by linarith
  let J : ℕ × ℕ → Set ℝ := fun q => Set.Icc (ρ * vl c s q - 16 * ρ) (ρ * vl c s q + 16 * ρ)
  let g : ℝ → ℝ≥0∞ := fun x => ∑ q ∈ T0 ×ˢ T0, (J q).indicator (fun _ => 1) x
  have hg : Measurable g := Finset.measurable_fun_sum _ fun q _ =>
    measurable_const.indicator measurableSet_Icc
  have hgi : ∫⁻ x, g x = (T0.card ^ 2 : ℕ) * ENNReal.ofReal (32 * ρ) := by
    simp only [g]
    rw [lintegral_finsetSum _ fun q _ => measurable_const.indicator measurableSet_Icc]
    have : ∀ q ∈ T0 ×ˢ T0, ∫⁻ x, (J q).indicator (fun _ => (1 : ℝ≥0∞)) x = ENNReal.ofReal (32 * ρ) := by
      intro q _
      rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, one_mul]
      congr 1; ring
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_product, nsmul_eq_mul, sq]
  have hsub : {x : ℝ | M0 < ((near c s F H x).image (cls k l)).card} ⊆ {x | (M0 : ℝ≥0∞) ≤ g x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have h1 : (near c s F H x).image (cls k l) ⊆ (T0 ×ˢ T0).filter fun q => x ∈ J q := by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨p1, p2⟩ := Finset.mem_filter.1 hp
      rw [Finset.mem_product] at p1
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h.h2 _ p1.1, h.h2 _ p1.2⟩, ?_⟩
      have a1 : ((ρ * (p.1 / ρ) + p.1 % ρ : ℕ) : ℝ) = p.1 := by rw [Nat.div_add_mod]
      have a2 : ((ρ * (p.2 / ρ) + p.2 % ρ : ℕ) : ℝ) = p.2 := by rw [Nat.div_add_mod]
      have a3 : ((p.1 % ρ : ℕ) : ℝ) ≤ ρ := by exact_mod_cast (Nat.mod_lt p.1 hρ1).le
      have a4 : ((p.2 % ρ : ℕ) : ℝ) ≤ ρ := by exact_mod_cast (Nat.mod_lt p.2 hρ1).le
      have a5 : |c * ((p.1 % ρ : ℕ) : ℝ)| ≤ ρ := by
        rw [abs_mul, Nat.abs_cast]; exact (mul_le_of_le_one_left (Nat.cast_nonneg _) hc).trans a3
      have a6 : |s * ((p.2 % ρ : ℕ) : ℝ)| ≤ ρ := by
        rw [abs_mul, Nat.abs_cast]; exact (mul_le_of_le_one_left (Nat.cast_nonneg _) hs).trans a4
      have e : vl c s p = ρ * vl c s (cls k l p) + c * ((p.1 % ρ : ℕ) : ℝ) + s * ((p.2 % ρ : ℕ) : ℝ) := by
        unfold vl cls
        simp only [← hρ]
        push_cast at a1 a2 ⊢
        linear_combination (-c) * a1 - s * a2
      rw [e] at p2
      rw [abs_le] at p2 a5 a6
      exact ⟨by linarith [p2.1, p2.2, a5.1, a5.2, a6.1, a6.2], by linarith [p2.1, p2.2, a5.1, a5.2, a6.1, a6.2]⟩
    have h2 := hx.le.trans (Finset.card_le_card h1)
    have h3 : g x = (((T0 ×ˢ T0).filter fun q => x ∈ J q).card : ℝ≥0∞) := by
      simp only [g, Set.indicator_apply]
      rw [Finset.sum_ite]; simp
    rw [h3]; exact_mod_cast h2
  have hmk := mul_meas_ge_le_lintegral (μ := volume) hg (M0 : ℝ≥0∞)
  have hM0 : (M0 : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : M0 ≠ 0)
  refine (measure_mono hsub).trans ?_
  have hM0r : (0 : ℝ) < M0 := by exact_mod_cast hM
  rw [ENNReal.ofReal_div_of_pos hM0r, ENNReal.ofReal_natCast,
    ENNReal.le_div_iff_mul_le (Or.inl hM0) (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]
  refine hmk.trans (le_of_eq ?_)
  rw [hgi, show (32 : ℝ) * ((k : ℝ) ^ 2 * l ^ 2 * T0.card ^ 2) = ((T0.card ^ 2 : ℕ) : ℝ) * (32 * ρ) by
    rw [hρ]; push_cast; ring, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

lemma glob (M0 : ℕ) (hM : 1 ≤ M0) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F T0 L : Finset ℕ) (k l : ℕ) (_ : Blk F T0 L k l (7 * M0))
      (c s : ℝ) (_ : |c| ≤ 1) (_ : |s| ≤ 1) (_ : Gen k l (7 * M0) η c s),
      volume {x : ℝ | ∃ p ∈ F ×ˢ F, |vl c s p - x| ≤ 2} ≤
      ENNReal.ofReal (32 * (k ^ 2 * l ^ 2 * T0.card ^ 2) / M0 +
        C * ∫ y, (Ef c s F y - Ef c s F (y + c)) ^ 2) := by
  obtain ⟨κ, hκ, hloc⟩ := loc M0 hM η hη hη1
  set ν := 7 * M0 with hν
  set H : ℝ := 4 * (ν : ℝ) ^ 2 + 10 with hH
  have hH0 : 0 < H := by positivity
  have hν0 : (0 : ℝ) < ν := by exact_mod_cast (by omega : 0 < ν)
  refine ⟨2 * H * (ν ^ 2 * (ν ^ 2) ^ 2) / κ, by positivity, ?_⟩
  intro F T0 L k l h c s hc hs hg
  set Dc := ∫ y, (Ef c s F y - Ef c s F (y + c)) ^ 2 with hDc
  have hD0 : 0 ≤ Dc := integral_nonneg fun y => sq_nonneg _
  let q : ℝ → ℝ := fun y => ∑ a ∈ Finset.range (ν ^ 2),
          (Ef c s F y - Ef c s F (y + ((a + 1 : ℕ) : ℝ) * c)) ^ 2
  have hq : Continuous q := by
    have := Ef_cont c s F
    fun_prop
  have hqi : ∫⁻ y, ENNReal.ofReal (q y) ≤ ENNReal.ofReal ((ν ^ 2 * (ν ^ 2) ^ 2) * Dc) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun a _ => D_int c s hc hs F _)
      (Eventually.of_forall fun y => Finset.sum_nonneg fun a _ => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_finsetSum _ fun a _ => D_int c s hc hs F _]
    refine (Finset.sum_le_card_nsmul _ _ (((ν : ℝ) ^ 2) ^ 2 * Dc) fun a ha => ?_).trans (le_of_eq ?_)
    · refine (shift_int c s hc hs F (a + 1)).trans ?_
      have : ((a + 1 : ℕ) : ℝ) ≤ ν ^ 2 := by exact_mod_cast Finset.mem_range.1 ha
      gcongr
    · simp; ring
  obtain ⟨t1, t2⟩ := tonelli (fun y => ENNReal.ofReal (q y)) (hq.measurable.ennreal_ofReal) H
  have hmk := mul_meas_ge_le_lintegral (μ := volume) t1 (ENNReal.ofReal κ)
  rw [t2] at hmk
  have hsub : {x : ℝ | ∃ p ∈ F ×ˢ F, |vl c s p - x| ≤ 2} ⊆
      {x : ℝ | M0 < ((near c s F (4 * ν ^ 2 + 10) x).image (cls k l)).card} ∪
      {x | ENNReal.ofReal κ ≤ ∫⁻ y in Set.Icc (x - H) (x + H), ENNReal.ofReal (q y)} := by
    rintro x ⟨p, hp, hpx⟩
    by_cases hx : M0 < ((near c s F (4 * ν ^ 2 + 10) x).image (cls k l)).card
    · exact Or.inl hx
    · exact Or.inr (hloc ν rfl F T0 L k l h c s hc hs hg x (not_lt.1 hx) p hp hpx)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add (crowd h hM hc hs) ?_
  have hκ0 : ENNReal.ofReal κ ≠ 0 := by simpa using hκ
  rw [show 2 * H * ((ν : ℝ) ^ 2 * (ν ^ 2) ^ 2) / κ * Dc = (2 * H * (((ν : ℝ) ^ 2 * (ν ^ 2) ^ 2) * Dc)) / κ by ring,
    ENNReal.ofReal_div_of_pos hκ, ENNReal.le_div_iff_mul_le (Or.inl hκ0) (Or.inl ENNReal.ofReal_ne_top),
    mul_comm, ENNReal.ofReal_mul (by positivity)]
  exact hmk.trans (by gcongr)

lemma sublevel (u v m η : ℝ) (hm : 0 < m) (h : m ^ 2 ≤ u ^ 2 + v ^ 2) :
    volume {θ ∈ Set.Icc 0 Real.pi | |u * Real.cos θ + v * Real.sin θ| ≤ η} ≤
      ENNReal.ofReal (4 * Real.pi * η / m) := by
  have hπ := Real.pi_pos
  set z : ℂ := ⟨v, u⟩ with hz
  set φ := Complex.arg z with hφ
  set r := ‖z‖ with hr
  have hrr : r ^ 2 = v ^ 2 + u ^ 2 := by
    rw [hr, Complex.sq_norm, Complex.normSq_apply]; simp [hz, sq]
  have hmr : m ≤ r := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hrr]; linarith
  have hv : r * Real.cos φ = v := Complex.norm_mul_cos_arg z
  have hu : r * Real.sin φ = u := Complex.norm_mul_sin_arg z
  have hsub : {θ ∈ Set.Icc 0 Real.pi | |u * Real.cos θ + v * Real.sin θ| ≤ η} ⊆
      ⋃ j ∈ Finset.Icc (-1 : ℤ) 2, Set.Icc (j * Real.pi - φ - Real.pi / 2 * (η / m))
        (j * Real.pi - φ + Real.pi / 2 * (η / m)) := by
    rintro θ ⟨⟨h0, h1⟩, h2⟩
    have e : u * Real.cos θ + v * Real.sin θ = r * Real.sin (θ + φ) := by
      rw [Real.sin_add, ← hu, ← hv]; ring
    rw [e, abs_mul, abs_of_nonneg (norm_nonneg _)] at h2
    have h3 : |Real.sin (θ + φ)| ≤ η / m := by
      rw [le_div_iff₀ hm]
      nlinarith [abs_nonneg (Real.sin (θ + φ))]
    set j := round ((θ + φ) / Real.pi) with hj
    have a1 := abs_sub_round ((θ + φ) / Real.pi)
    rw [← hj] at a1
    have a2 : |θ + φ - j * Real.pi| ≤ Real.pi / 2 := by
      rw [show θ + φ - j * Real.pi = ((θ + φ) / Real.pi - j) * Real.pi by field_simp, abs_mul,
        abs_of_pos hπ]
      nlinarith
    have a3 := Real.mul_abs_le_abs_sin a2
    rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul] at a3
    have a4 : |θ + φ - j * Real.pi| ≤ Real.pi / 2 * (η / m) := by
      have : |θ + φ - j * Real.pi| = Real.pi / 2 * (2 / Real.pi * |θ + φ - j * Real.pi|) := by
        field_simp
      rw [this]
      gcongr
      exact a3.trans h3
    have p1 := Complex.neg_pi_lt_arg z
    have p2 := Complex.arg_le_pi z
    rw [← hφ] at p1 p2
    rw [abs_le] at a2 a4
    have j1 : (-2 : ℝ) < j := by
      by_contra hh
      have := mul_le_mul_of_nonneg_right (not_lt.1 hh) hπ.le
      linarith [a2.1, a2.2]
    have j2 : (j : ℝ) < 3 := by
      by_contra hh
      have := mul_le_mul_of_nonneg_right (not_lt.1 hh) hπ.le
      linarith [a2.1, a2.2]
    have j3 : -2 < j := by exact_mod_cast j1
    have j4 : j < 3 := by exact_mod_cast j2
    refine Set.mem_biUnion (x := j) (by simp; omega) ⟨by linarith [a4.1], by linarith [a4.2]⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have : ∀ j ∈ Finset.Icc (-1 : ℤ) 2, volume (Set.Icc (j * Real.pi - φ - Real.pi / 2 * (η / m))
        (j * Real.pi - φ + Real.pi / 2 * (η / m))) = ENNReal.ofReal (Real.pi * (η / m)) := by
    intro j _
    rw [Real.volume_Icc]; congr 1; ring
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.Icc (-1 : ℤ) 2).card = 4 := by decide
  rw [hc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine le_of_eq ?_
  congr 1; push_cast; ring

/-- constant in the measure bound for non-generic directions -/
noncomputable def Cb (ν : ℕ) : ℝ :=
  (4 * ν ^ 2 + 1) ^ 2 * (4 * Real.pi + 128 * Real.pi * ν ^ 2)

lemma low_abs (w t a N : ℤ) (hN : 1 ≤ N) (hw : 1 ≤ w) (ha : |a| ≤ 2 * N) (h : w * t + a ≠ 0) :
    w * |t| ≤ 4 * N * |w * t + a| := by
  have h1 : 1 ≤ |w * t + a| := Int.one_le_abs h
  have h2 : w * |t| ≤ |w * t + a| + 2 * N := by
    calc w * |t| = |w * t| := by rw [abs_mul, abs_of_pos (by linarith : 0 < w)]
      _ = |(w * t + a) - a| := by rw [add_sub_cancel_right]
      _ ≤ _ := (abs_sub _ _).trans (by linarith)
  nlinarith

lemma bad (k l ν : ℕ) (hk : 2 ≤ k) (hl : 0 < l) (hν : 1 ≤ ν) (η : ℝ) (hη : 0 < η) :
    volume {θ ∈ Set.Icc 0 Real.pi | ¬ Gen k l ν η (Real.cos θ) (Real.sin θ)} ≤
      ENNReal.ofReal (Cb ν * η) := by
  have hπ := Real.pi_pos
  set N : ℤ := (ν : ℤ) ^ 2 with hN
  have hN1 : 1 ≤ N := by rw [hN]; have : (1 : ℤ) ≤ ν := by exact_mod_cast hν
                         nlinarith
  have hNr : (1 : ℝ) ≤ (ν : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hν)
  set w : ℤ := (k : ℤ) * l ^ 2 with hw
  have hwk : (k : ℤ) ≤ w := by
    rw [hw]
    have : (1 : ℤ) ≤ (l : ℤ) ^ 2 := one_le_pow₀ (by exact_mod_cast hl)
    nlinarith
  have hw1 : 1 ≤ w := by linarith [(by exact_mod_cast hk : (2 : ℤ) ≤ k)]
  have hw1r : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have hwkr : (k : ℝ) ≤ w := by exact_mod_cast hwk
  let Z : (ℤ × ℤ) → (ℤ × ℤ) → Set ℝ := fun q p => {θ ∈ Set.Icc 0 Real.pi |
    ¬ (w * p.1 + q.1 = 0 ∧ w * p.2 + q.2 = 0) ∧
    |((w * p.1 + q.1 : ℤ) : ℝ) * Real.cos θ + ((w * p.2 + q.2 : ℤ) : ℝ) * Real.sin θ| ≤ η}
  set Q := Finset.Icc (-(2 * N)) (2 * N) ×ˢ Finset.Icc (-(2 * N)) (2 * N) with hQ
  have hsub : {θ ∈ Set.Icc 0 Real.pi | ¬ Gen k l ν η (Real.cos θ) (Real.sin θ)} ⊆
      ⋃ q ∈ Q, ⋃ j ∈ Finset.range k, ⋃ p ∈ (Finset.box j : Finset (ℤ × ℤ)), Z q p := by
    rintro θ ⟨h0, h1⟩
    unfold Gen at h1
    push Not at h1
    obtain ⟨a, b, α, β, ha, hb, hα, hβ, h2, h3⟩ := h1
    simp only [Set.mem_iUnion]
    refine ⟨(α, β), Finset.mem_product.2 ⟨Finset.mem_Icc.2 (abs_le.1 hα),
      Finset.mem_Icc.2 (abs_le.1 hβ)⟩, max a.natAbs b.natAbs, ?_, (a, b), Int.mem_box.2 rfl, h0, ?_, h3⟩
    · have a1 := Int.abs_eq_natAbs a
      have b1 := Int.abs_eq_natAbs b
      rw [Finset.mem_range, max_lt_iff]; constructor <;> omega
    · rintro ⟨h4, h5⟩; exact h2 h4 h5
  have hZ0 : ∀ q p, volume (Z q p) ≤ ENNReal.ofReal (4 * Real.pi * η) := by
    intro q p
    by_cases h : w * p.1 + q.1 = 0 ∧ w * p.2 + q.2 = 0
    · have : Z q p = ∅ := by ext θ; simp [Z, h]
      rw [this]; simp
    · refine (measure_mono (t := {θ ∈ Set.Icc 0 Real.pi | |((w * p.1 + q.1 : ℤ) : ℝ) * Real.cos θ
        + ((w * p.2 + q.2 : ℤ) : ℝ) * Real.sin θ| ≤ η}) (fun θ (hθ : θ ∈ Z q p) => ⟨hθ.1, hθ.2.2⟩)).trans ?_
      refine (sublevel _ _ 1 η one_pos ?_).trans (by simp)
      have : 1 ≤ (w * p.1 + q.1) ^ 2 + (w * p.2 + q.2) ^ 2 := by
        rcases not_and_or.1 h with h | h
        · nlinarith [Int.one_le_abs h, sq_abs (w * p.1 + q.1), sq_nonneg (w * p.2 + q.2)]
        · nlinarith [Int.one_le_abs h, sq_abs (w * p.2 + q.2), sq_nonneg (w * p.1 + q.1)]
      have h2 : ((1 : ℤ) : ℝ) ≤ (((w * p.1 + q.1) ^ 2 + (w * p.2 + q.2) ^ 2 : ℤ) : ℝ) := by
        exact_mod_cast this
      push_cast at h2 ⊢; linarith
  have hZj : ∀ q ∈ Q, ∀ j : ℕ, j ≠ 0 → ∀ p ∈ (Finset.box j : Finset (ℤ × ℤ)),
      volume (Z q p) ≤ ENNReal.ofReal (16 * Real.pi * η * ν ^ 2 / (w * j)) := by
    intro q hq j hj p hp
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.pos_of_ne_zero hj
    by_cases h : w * p.1 + q.1 = 0 ∧ w * p.2 + q.2 = 0
    · have : Z q p = ∅ := by ext θ; simp [Z, h]
      rw [this]; simp
    · refine (measure_mono (t := {θ ∈ Set.Icc 0 Real.pi | |((w * p.1 + q.1 : ℤ) : ℝ) * Real.cos θ
        + ((w * p.2 + q.2 : ℤ) : ℝ) * Real.sin θ| ≤ η}) (fun θ (hθ : θ ∈ Z q p) => ⟨hθ.1, hθ.2.2⟩)).trans ?_
      refine (sublevel _ _ (w * j / (4 * ν ^ 2)) η (by positivity) ?_).trans
        (ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp; ring)))
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hq
      have q1 := abs_le.2 hq.1
      have q2 := abs_le.2 hq.2
      -- the coordinate with the largest absolute value
      have key : ∃ x : ℤ, w * j ≤ 4 * N * |x| ∧
          x ^ 2 ≤ (w * p.1 + q.1) ^ 2 + (w * p.2 + q.2) ^ 2 := by
        rw [Int.mem_box] at hp
        have one : ∀ (t a : ℤ), |a| ≤ 2 * N → t.natAbs = j → w * t + a = 0 → w * j ≤ 2 * N := by
          intro t a ha ht h0
          have : w * |t| = |a| := by
            rw [show a = -(w * t) by linarith, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < w)]
          rw [Int.abs_eq_natAbs t, ht] at this
          linarith
        have two : ∀ (t a : ℤ), |a| ≤ 2 * N → t.natAbs = j → w * t + a ≠ 0 →
            w * j ≤ 4 * N * |w * t + a| := by
          intro t a ha ht h0
          have := low_abs w t a N hN1 hw1 ha h0
          rwa [Int.abs_eq_natAbs t, ht] at this
        have three : ∀ x : ℤ, x ≠ 0 → w * j ≤ 2 * N → w * j ≤ 4 * N * |x| := by
          intro x hx h1
          have := Int.one_le_abs hx
          nlinarith
        rcases max_choice p.1.natAbs p.2.natAbs with hm | hm
        · rw [hm] at hp
          by_cases h1 : w * p.1 + q.1 = 0
          · have h2 : w * p.2 + q.2 ≠ 0 := fun h2 => h ⟨h1, h2⟩
            exact ⟨_, three _ h2 (one _ _ q1 hp h1), by nlinarith [sq_nonneg (w * p.1 + q.1)]⟩
          · exact ⟨_, two _ _ q1 hp h1, by nlinarith [sq_nonneg (w * p.2 + q.2)]⟩
        · rw [hm] at hp
          by_cases h1 : w * p.2 + q.2 = 0
          · have h2 : w * p.1 + q.1 ≠ 0 := fun h2 => h ⟨h2, h1⟩
            exact ⟨_, three _ h2 (one _ _ q2 hp h1), by nlinarith [sq_nonneg (w * p.2 + q.2)]⟩
          · exact ⟨_, two _ _ q2 hp h1, by nlinarith [sq_nonneg (w * p.1 + q.1)]⟩
      obtain ⟨x, hx1, hx2⟩ := key
      have hx1r : (w : ℝ) * j ≤ 4 * ν ^ 2 * |(x : ℝ)| := by
        have : ((w * j : ℤ) : ℝ) ≤ ((4 * N * |x| : ℤ) : ℝ) := by exact_mod_cast hx1
        rw [hN] at this; push_cast at this; exact this
      have hx2r : (x : ℝ) ^ 2 ≤ ((w * p.1 + q.1 : ℤ) : ℝ) ^ 2 + ((w * p.2 + q.2 : ℤ) : ℝ) ^ 2 := by
        exact_mod_cast hx2
      refine le_trans ?_ hx2r
      rw [← sq_abs (x : ℝ)]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [div_le_iff₀ (by positivity)]; linarith
  have hbox : ∀ q ∈ Q, ∀ j ∈ Finset.range k,
      volume (⋃ p ∈ (Finset.box j : Finset (ℤ × ℤ)), Z q p) ≤
      ENNReal.ofReal ((if j = 0 then 4 * Real.pi * η else 0) + 128 * Real.pi * η * ν ^ 2 / w) := by
    intro q hq j _
    refine (measure_biUnion_finset_le _ _).trans ?_
    have hpos : 0 ≤ 128 * Real.pi * η * ν ^ 2 / w := by positivity
    by_cases hj : j = 0
    · subst hj
      rw [Finset.box_zero, Finset.sum_singleton, ite_eq_left rfl]
      exact (hZ0 _ _).trans (ENNReal.ofReal_le_ofReal (by linarith))
    · refine (Finset.sum_le_card_nsmul _ _ _ (hZj q hq j hj)).trans ?_
      rw [Int.card_box hj, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ite_eq_right hj, zero_add]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have : (j : ℝ) ≠ 0 := by exact_mod_cast hj
      push_cast; field_simp; ring
  have hq : ∀ q ∈ Q, volume (⋃ j ∈ Finset.range k, ⋃ p ∈ (Finset.box j : Finset (ℤ × ℤ)), Z q p) ≤
      ENNReal.ofReal ((4 * Real.pi + 128 * Real.pi * ν ^ 2) * η) := by
    intro q hq
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (hbox q hq)).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by split_ifs <;> positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' , Finset.sum_const, Finset.card_range,
      ite_eq_left (Finset.mem_range.2 (by omega)), nsmul_eq_mul]
    have : (k : ℝ) * (128 * Real.pi * η * ν ^ 2 / w) ≤ 128 * Real.pi * η * ν ^ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
      gcongr
    linarith
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ hq).trans ?_))
  have hQc : Q.card = (4 * ν ^ 2 + 1) ^ 2 := by
    rw [hQ, Finset.card_product, Int.card_Icc, ← sq]
    congr 1
    rw [hN]; zify; rw [Int.toNat_of_nonneg (by nlinarith)]; ring
  rw [hQc, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  unfold Cb; push_cast; ring

/-! ### Digit sets -/

/-- product of the first `n` terms -/
def pr (K : ℕ → ℕ) (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, K i

lemma S_card (K : ℕ → ℕ) (n : ℕ) : (S K n).card ≤ pr K n := by
  induction n with
  | zero => simp [S, pr]
  | succ n ih =>
    rw [pr, Finset.prod_range_succ, S]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range]
    exact Nat.mul_le_mul_right _ ih

lemma S_tail (K : ℕ → ℕ) (hK : ∀ j, 2 ≤ K j) (i q : ℕ) : ∀ A ∈ S K (i + q),
    A / (pr (fun j => K (i + j)) q) ^ 2 ∈ S K i ∧
    A % (pr (fun j => K (i + j)) q) ^ 2 ∈ S (fun j => K (i + j)) q := by
  induction q with
  | zero => intro A hA; simpa [pr, S, Nat.mod_one] using hA
  | succ q ih =>
    intro A hA
    rw [← add_assoc, S] at hA
    obtain ⟨⟨A', a⟩, h1, rfl⟩ := Finset.mem_image.1 hA
    rw [Finset.mem_product, Finset.mem_range] at h1
    obtain ⟨h2, h3⟩ := h1
    simp only at h2 h3 ⊢
    obtain ⟨i1, i2⟩ := ih A' h2
    set k := K (i + q) with hk
    have hk0 : 0 < k := by have := hK (i + q); omega
    have e : pr (fun j => K (i + j)) (q + 1) ^ 2 = k ^ 2 * (pr (fun j => K (i + j)) q) ^ 2 := by
      rw [pr, Finset.prod_range_succ, pr]; ring
    have hlt : k * a < k ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left h3 hk0
    have d1 : (k ^ 2 * A' + k * a) / k ^ 2 = A' := by
      rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlt, add_zero]
    have d2 : (k ^ 2 * A' + k * a) % k ^ 2 = k * a := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [e]
    constructor
    · rw [← Nat.div_div_eq_div_mul, d1]; exact i1
    · rw [Nat.mod_mul, d1, d2, S]
      refine Finset.mem_image.2 ⟨(A' % (pr (fun j => K (i + j)) q) ^ 2, a),
        Finset.mem_product.2 ⟨i2, Finset.mem_range.2 h3⟩, ?_⟩
      simp only [← hk]; ring

lemma S_lt (K : ℕ → ℕ) (hK : ∀ j, 2 ≤ K j) (n : ℕ) : ∀ A ∈ S K n, A < pr K n ^ 2 := by
  intro A hA
  have := (S_tail K hK 0 n A (by simpa using hA)).1
  simp only [zero_add, S, Finset.mem_singleton] at this
  have hp : 0 < pr K n ^ 2 := by
    have : 0 < pr K n := Finset.prod_pos fun i _ => by have := hK i; omega
    positivity
  rcases Nat.div_eq_zero_iff.1 this with h | h
  · exact absurd h hp.ne'
  · exact h

lemma pr_add (K : ℕ → ℕ) (i q : ℕ) : pr K (i + q) = pr K i * pr (fun j => K (i + j)) q := by
  unfold pr; exact Finset.prod_range_add _ _ _

lemma blk (K : ℕ → ℕ) (hK : ∀ j, 2 ≤ K j) (ν : ℕ) (hν : 2 ≤ ν) (n : ℕ) (hn : ν ≤ pr K n) :
    ∃ (T0 L : Finset ℕ) (k l : ℕ), Blk (S K n) T0 L k l ν ∧ k ^ 2 * l ^ 2 * T0.card ^ 2 ≤ pr K n ^ 2 := by
  have hpos : ∀ (K : ℕ → ℕ), (∀ j, 2 ≤ K j) → ∀ m, 0 < pr K m := fun K hK m =>
    Finset.prod_pos fun i _ => by have := hK i; omega
  -- the least `q` such that the last `q` factors have product at least `ν`
  have hex : ∃ q, q ≤ n ∧ ν ≤ pr (fun j => K (n - q + j)) q := ⟨n, le_refl _, by simpa using hn⟩
  classical
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  have hmin := fun m (hm : m < Nat.find hex) => Nat.find_min hex hm
  set q := Nat.find hex with hq
  have hq0 : q ≠ 0 := by
    intro h; rw [h] at h2; simp [pr] at h2; omega
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hq0
  have h3 := hmin r (by omega)
  obtain ⟨i, hi⟩ : ∃ i, n = i + 1 + r := ⟨n - q, by omega⟩
  have e1 : n - q = i := by omega
  have e2 : n - r = i + 1 := by omega
  rw [e2] at h3
  rw [e1, hr] at h2
  set K' : ℕ → ℕ := fun j => K (i + 1 + j) with hK'
  have hK2 : ∀ j, 2 ≤ K' j := fun j => hK _
  set l := pr K' r with hl
  have hl0 : 0 < l := hpos K' hK2 r
  have hlν : l ≤ ν := by
    by_contra h; exact h3 ⟨by omega, by omega⟩
  have hkl : pr (fun j => K (i + j)) (r + 1) = K i * l := by
    rw [hl, pr, Finset.prod_range_succ', pr, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [hK']; congr 1; ring
  have hki := hK i
  have hdig : ∀ A ∈ S K n, A % (K i * l ^ 2) ∈ S K' r ∧ A / (K i ^ 2 * l ^ 2) ∈ S K i := by
    intro A hA
    rw [hi] at hA
    obtain ⟨t1, t2⟩ := S_tail K hK (i + 1) r A hA
    rw [← hK', ← hl] at t1 t2
    have t3 := S_tail K hK i 1 _ t1
    have e3 : pr (fun j => K (i + j)) 1 = K i := by simp [pr]
    rw [e3] at t3
    constructor
    · -- the middle digit is a multiple of `K i`
      rw [S] at t1
      obtain ⟨⟨A', a⟩, -, ha⟩ := Finset.mem_image.1 t1
      simp only at ha
      have : A / l ^ 2 % K i = 0 := by
        rw [← ha, show K i ^ 2 * A' + K i * a = K i * (K i * A' + a) by ring]; exact Nat.mul_mod_right _ _
      rw [mul_comm (K i), Nat.mod_mul, this, mul_zero, add_zero]; exact t2
    · rw [mul_comm, ← Nat.div_div_eq_div_mul]; exact t3.1
  refine ⟨S K i, S K' r, K i, l, ⟨hki, hl0, fun A hA => (hdig A hA).1, fun A hA => (hdig A hA).2,
    S_card K' r, S_lt K' hK2 r, hlν, by rw [← hkl]; exact h2⟩, ?_⟩
  have e4 : pr K n = K i * l * pr K i := by
    rw [show n = i + (r + 1) by omega, pr_add, hkl]; ring
  rw [e4, mul_pow, mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (S_card K i) 2)

/-! ### The iterated grid -/

/-- The side length `(k_1 ⋯ k_n)^{-2}` of the squares of generation `n`
(`K j` is the paper's `k_{j+1}`). -/
noncomputable def side (K : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, ((K j : ℝ) ^ 2)⁻¹

/-- The lower left corners of the squares of generation `n`: in generation `n + 1` each corner `p`
is replaced by the points `p + side K n • (a / k, b / k)`, `0 ≤ a, b ≤ k - 1`, `k = K n`. -/
noncomputable def corners (K : ℕ → ℕ) : ℕ → Set (ℝ × ℝ)
  | 0 => {(0, 0)}
  | n + 1 => {q | ∃ p ∈ corners K n, ∃ a < K n, ∃ b < K n,
      q = (p.1 + side K n * ((a : ℝ) / K n), p.2 + side K n * ((b : ℝ) / K n))}

/-- The iterated grid `G_n(K)`: the union of the closed squares of side `side K n` whose lower left
corners are the points of `corners K n`. So `G_0(K) = [0,1]^2`, and `G_{n+1}(K)` arises by putting
into each square of `G_n(K)` the copy, scaled by `side K n`, of
`G(k) = ⋃_{0 ≤ a, b ≤ k - 1} ([0, k⁻²]^2 + (a / k, b / k))`, where `k = K n`. -/
noncomputable def grid (K : ℕ → ℕ) (n : ℕ) : Set (ℝ × ℝ) :=
  ⋃ p ∈ corners K n, Set.Icc p.1 (p.1 + side K n) ×ˢ Set.Icc p.2 (p.2 + side K n)

/-- Favard length: the average over the directions `θ ∈ [0, π]` of the length of the orthogonal
projection to the line spanned by `(cos θ, sin θ)`. -/
noncomputable def favard (E : Set (ℝ × ℝ)) : ℝ≥0∞ :=
  (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ θ in Set.Icc 0 Real.pi,
    volume ((fun p : ℝ × ℝ => p.1 * Real.cos θ + p.2 * Real.sin θ) '' E)

/-- Problem 5.5 of the survey "Favard length and rectifiability" (arXiv:2610.35502): "Is it possible
to estimate from above `Fav(G_n(K))` in terms of `n`?", simultaneously for all choices of `K`.
The affirmative answer: there is a function `f` with `f n → 0` such that
`Fav (G_n(K)) ≤ f n` for every sequence `K` of integers `≥ 2` and every `n`. -/
def Statement : Prop :=
  ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧
    ∀ K : ℕ → ℕ, (∀ j, 2 ≤ K j) → ∀ n, favard (grid K n) ≤ ENNReal.ofReal (f n)

lemma side_eq (K : ℕ → ℕ) (n : ℕ) : side K n = ((pr K n : ℝ) ^ 2)⁻¹ := by
  unfold side pr; push_cast; rw [Finset.prod_inv_distrib, Finset.prod_pow]

lemma pr_pos {K : ℕ → ℕ} (hK : ∀ j, 2 ≤ K j) (n : ℕ) : 0 < pr K n :=
  Finset.prod_pos fun i _ => by have := hK i; omega

lemma side_pos {K : ℕ → ℕ} (hK : ∀ j, 2 ≤ K j) (n : ℕ) : 0 < side K n := by
  rw [side_eq]; have : (0 : ℝ) < pr K n := by exact_mod_cast pr_pos hK n
  positivity

lemma corner_mem {K : ℕ → ℕ} (hK : ∀ j, 2 ≤ K j) (n : ℕ) : ∀ p ∈ corners K n,
    ∃ A ∈ S K n, ∃ B ∈ S K n, p = (side K n * A, side K n * B) := by
  induction n with
  | zero => intro p hp; exact ⟨0, by simp [S], 0, by simp [S], by simpa [corners] using hp⟩
  | succ n ih =>
    rintro q ⟨p, hp, a, ha, b, hb, rfl⟩
    obtain ⟨A, hA, B, hB, rfl⟩ := ih p hp
    refine ⟨K n ^ 2 * A + K n * a, Finset.mem_image.2 ⟨(A, a), Finset.mem_product.2
      ⟨hA, Finset.mem_range.2 ha⟩, rfl⟩, K n ^ 2 * B + K n * b, Finset.mem_image.2 ⟨(B, b),
      Finset.mem_product.2 ⟨hB, Finset.mem_range.2 hb⟩, rfl⟩, ?_⟩
    have e : side K (n + 1) = side K n * ((K n : ℝ) ^ 2)⁻¹ := by
      unfold side; rw [Finset.prod_range_succ]
    have hk : (K n : ℝ) ≠ 0 := by have := hK n; exact_mod_cast (by omega : K n ≠ 0)
    rw [e]
    ext <;> push_cast <;> field_simp

lemma grid_anti {K : ℕ → ℕ} (hK : ∀ j, 2 ≤ K j) : Antitone (grid K) := by
  refine antitone_nat_of_succ_le fun n => ?_
  intro z hz
  simp only [grid, Set.mem_iUnion] at hz ⊢
  obtain ⟨q, ⟨p, hp, a, ha, b, hb, rfl⟩, h1, h2⟩ := hz
  refine ⟨p, hp, ?_⟩
  have e : side K (n + 1) = side K n * ((K n : ℝ) ^ 2)⁻¹ := by
    unfold side; rw [Finset.prod_range_succ]
  have hs := side_pos hK n
  have hk : (2 : ℝ) ≤ K n := by exact_mod_cast hK n
  have aux : ∀ a : ℕ, a < K n → 0 ≤ side K n * ((a : ℝ) / K n) ∧
      side K n * ((a : ℝ) / K n) + side K (n + 1) ≤ side K n := by
    intro a ha
    have ha' : (a : ℝ) + 1 ≤ K n := by exact_mod_cast ha
    refine ⟨by positivity, ?_⟩
    rw [e, ← mul_add]
    refine mul_le_of_le_one_right hs.le ?_
    have h3 : ((K n : ℝ) ^ 2)⁻¹ ≤ 1 / K n := by
      rw [one_div]; refine inv_anti₀ (by positivity) ?_; nlinarith
    calc (a : ℝ) / K n + ((K n : ℝ) ^ 2)⁻¹ ≤ a / K n + 1 / K n := by gcongr
      _ = (a + 1) / K n := by ring
      _ ≤ 1 := by rw [div_le_one (by positivity)]; exact ha'
  obtain ⟨a1, a2⟩ := aux a ha
  obtain ⟨b1, b2⟩ := aux b hb
  simp only [Set.mem_Icc] at h1 h2
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩

/-- the length of the projection -/
noncomputable def ph (K : ℕ → ℕ) (n : ℕ) (θ : ℝ) : ℝ≥0∞ :=
  volume ((fun p : ℝ × ℝ => p.1 * Real.cos θ + p.2 * Real.sin θ) '' grid K n)

lemma ph_le {K : ℕ → ℕ} (hK : ∀ j, 2 ≤ K j) (n : ℕ) (θ : ℝ) : ph K n θ ≤ ENNReal.ofReal (side K n) *
    volume {x : ℝ | ∃ p ∈ S K n ×ˢ S K n, |vl (Real.cos θ) (Real.sin θ) p - x| ≤ 2} := by
  have hs := side_pos hK n
  have hc := Real.abs_cos_le_one θ
  have hs' := Real.abs_sin_le_one θ
  have hsub : (fun p : ℝ × ℝ => p.1 * Real.cos θ + p.2 * Real.sin θ) '' grid K n ⊆
      (fun x => x * (side K n)⁻¹) ⁻¹'
        {x : ℝ | ∃ p ∈ S K n ×ˢ S K n, |vl (Real.cos θ) (Real.sin θ) p - x| ≤ 2} := by
    rintro _ ⟨z, hz, rfl⟩
    simp only [grid, Set.mem_iUnion] at hz
    obtain ⟨q, hq, h1, h2⟩ := hz
    obtain ⟨A, hA, B, hB, rfl⟩ := corner_mem hK n q hq
    refine ⟨(A, B), Finset.mem_product.2 ⟨hA, hB⟩, ?_⟩
    simp only [Set.mem_Icc] at h1 h2
    have u1 : |z.1 * (side K n)⁻¹ - A| ≤ 1 := by
      rw [show z.1 * (side K n)⁻¹ - A = (z.1 - side K n * A) / side K n by field_simp, abs_div,
        abs_of_pos hs, div_le_one hs, abs_le]
      constructor <;> linarith
    have u2 : |z.2 * (side K n)⁻¹ - B| ≤ 1 := by
      rw [show z.2 * (side K n)⁻¹ - B = (z.2 - side K n * B) / side K n by field_simp, abs_div,
        abs_of_pos hs, div_le_one hs, abs_le]
      constructor <;> linarith
    unfold vl
    simp only
    rw [show Real.cos θ * A + Real.sin θ * B - (z.1 * Real.cos θ + z.2 * Real.sin θ) * (side K n)⁻¹
      = -(Real.cos θ * (z.1 * (side K n)⁻¹ - A) + Real.sin θ * (z.2 * (side K n)⁻¹ - B)) by ring,
      abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg (Real.cos θ), abs_nonneg (Real.sin θ),
      abs_nonneg (z.1 * (side K n)⁻¹ - A), abs_nonneg (z.2 * (side K n)⁻¹ - B)]
  refine (measure_mono hsub).trans (le_of_eq ?_)
  rw [Real.volume_preimage_mul_right (by positivity), inv_inv, abs_of_pos hs]

/-- normalised energy -/
noncomputable def En (K : ℕ → ℕ) (θ : ℝ) (n : ℕ) : ℝ :=
  side K n * ∫ y, (1 - Ef (Real.cos θ) (Real.sin θ) (S K n) y ^ 2)

lemma En_nonneg {K : ℕ → ℕ} (hK : ∀ j, 2 ≤ K j) (θ : ℝ) (n : ℕ) : 0 ≤ En K θ n := by
  refine mul_nonneg (side_pos hK n).le (integral_nonneg fun y => ?_)
  have h1 := Ef_pos (Real.cos θ) (Real.sin θ) (S K n) y
  have h2 := Ef_le (Real.cos θ) (Real.sin θ) (S K n) y
  simp only [Pi.zero_apply]; nlinarith

lemma En_step {K : ℕ → ℕ} (hK : ∀ j, 2 ≤ K j) (θ : ℝ) (n : ℕ) :
    side K (n + 1) * ∫ y, (Ef (Real.cos θ) (Real.sin θ) (S K (n + 1)) y
      - Ef (Real.cos θ) (Real.sin θ) (S K (n + 1)) (y + Real.cos θ)) ^ 2 ≤
    8 * (En K θ n - En K θ (n + 1)) := by
  have h := energy K hK n (Real.cos θ) (Real.sin θ) (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ)
  have hs := side_pos hK (n + 1)
  have e : side K n = side K (n + 1) * (K n : ℝ) ^ 2 := by
    have hk : (K n : ℝ) ≠ 0 := by have := hK n; exact_mod_cast (by omega : K n ≠ 0)
    unfold side; rw [Finset.prod_range_succ]; field_simp
  refine (mul_le_mul_of_nonneg_left h hs.le).trans (le_of_eq ?_)
  unfold En; rw [e]; ring

lemma En_zero (K : ℕ → ℕ) (θ : ℝ) : En K θ 0 ≤ 4 := by
  have hc := Real.abs_cos_le_one θ
  have hs := Real.abs_sin_le_one θ
  have h0 : side K 0 = 1 := by simp [side]
  rw [En, h0, one_mul]
  have : ∫ y, (1 - Ef (Real.cos θ) (Real.sin θ) (S K 0) y ^ 2) ≤
      ∫ y, (Set.Icc (-2 : ℝ) 2).indicator (fun _ => (1 : ℝ)) y := by
    refine integral_mono (Ef_int _ _ hc hs _)
      ((integrable_indicator_iff measurableSet_Icc).2 (by simp)) fun y => ?_
    by_cases hy : y ∈ Set.Icc (-2 : ℝ) 2
    · rw [Set.indicator_of_mem hy]
      have := sq_nonneg (Ef (Real.cos θ) (Real.sin θ) (S K 0) y); simp only; linarith
    · rw [Set.indicator_of_notMem hy]
      have h2 : 2 ≤ |y| := by
        by_contra h; exact hy (Set.mem_Icc.2 (abs_le.1 (not_le.1 h).le))
      have : G (Real.cos θ) (Real.sin θ) (S K 0) y = 0 := by
        simp [G, S, P_zero _ _ _ hc hs h2]
      simp [Ef, this]
  refine this.trans ?_
  rw [integral_indicator measurableSet_Icc]
  simp; norm_num

lemma En_anti {K : ℕ → ℕ} (hK : ∀ j, 2 ≤ K j) (θ : ℝ) : Antitone (En K θ) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have := En_step hK θ n
  have h2 : 0 ≤ side K (n + 1) * ∫ y, (Ef (Real.cos θ) (Real.sin θ) (S K (n + 1)) y
      - Ef (Real.cos θ) (Real.sin θ) (S K (n + 1)) (y + Real.cos θ)) ^ 2 :=
    mul_nonneg (side_pos hK _).le (integral_nonneg fun y => sq_nonneg _)
  linarith

lemma ph_anti {K : ℕ → ℕ} (hK : ∀ j, 2 ≤ K j) (θ : ℝ) : Antitone fun n => ph K n θ :=
  fun _ _ h => measure_mono (Set.image_mono (grid_anti hK h))

lemma ph_four {K : ℕ → ℕ} (hK : ∀ j, 2 ≤ K j) (n : ℕ) (θ : ℝ) : ph K n θ ≤ ENNReal.ofReal 4 := by
  refine (ph_anti hK θ (Nat.zero_le n)).trans ((ph_le hK 0 θ).trans ?_)
  have h0 : side K 0 = 1 := by simp [side]
  rw [h0, ENNReal.ofReal_one, one_mul]
  have : {x : ℝ | ∃ p ∈ S K 0 ×ˢ S K 0, |vl (Real.cos θ) (Real.sin θ) p - x| ≤ 2} ⊆ Set.Icc (-2) 2 := by
    rintro x ⟨p, hp, hx⟩
    simp only [S, Finset.mem_product, Finset.mem_singleton] at hp
    simp only [vl, hp.1, hp.2] at hx
    simp only [Nat.cast_zero, mul_zero, add_zero, zero_sub, abs_neg] at hx
    exact Set.mem_Icc.2 (abs_le.1 hx)
  refine (measure_mono this).trans ?_
  rw [Real.volume_Icc]; norm_num

lemma uniform (M0 : ℕ) (hM : 1 ≤ M0) : ∃ m : ℕ, ∀ K : ℕ → ℕ, (∀ j, 2 ≤ K j) →
    favard (grid K m) ≤ ENNReal.ofReal (36 / M0) := by
  have hπ := Real.pi_pos
  set ν := 7 * M0 with hν
  have hM0r : (1 : ℝ) ≤ M0 := by exact_mod_cast hM
  have hCb : 0 < Cb ν := by unfold Cb; positivity
  set η : ℝ := min 1 (1 / (Cb ν * M0)) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηC : Cb ν * η ≤ 1 / M0 := by
    calc Cb ν * η ≤ Cb ν * (1 / (Cb ν * M0)) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  obtain ⟨C, hC, hglob⟩ := glob M0 hM η hη0 hη1
  set q : ℕ := ⌈64 * C * M0⌉₊ + 1 with hq
  have hqr : 64 * C * M0 ≤ q := (Nat.le_ceil _).trans (by rw [hq]; push_cast; linarith)
  have hq0 : (0 : ℝ) < q := by rw [hq]; positivity
  refine ⟨ν + q, fun K hK => ?_⟩
  -- the block at every level
  have hlev : ∀ j, ν ≤ pr K (ν + j + 1) := by
    intro j
    have h1 : 2 ^ (ν + j + 1) ≤ pr K (ν + j + 1) := by
      have := Finset.prod_le_prod (s := Finset.range (ν + j + 1)) (f := fun _ => 2) (g := K)
        fun i _ => hK i
      simpa [pr] using this
    have h2 : ν + j + 1 < 2 ^ (ν + j + 1) := Nat.lt_two_pow_self
    omega
  choose T0 L k l hB hR using fun j => blk K hK ν (by omega) (ν + j + 1) (hlev j)
  let B : ℕ → Set ℝ := fun j => toMeasurable volume
    {θ ∈ Set.Icc 0 Real.pi | ¬ Gen (k j) (l j) ν η (Real.cos θ) (Real.sin θ)}
  have hBm : ∀ j, MeasurableSet (B j) := fun j => measurableSet_toMeasurable _ _
  have hBv : ∀ j, volume (B j) ≤ ENNReal.ofReal (1 / M0) := fun j => by
    rw [measure_toMeasurable]
    exact (bad _ _ ν (hB j).hk (hB j).hl (by omega) η hη0).trans (ENNReal.ofReal_le_ofReal hηC)
  let h : ℝ → ℝ≥0∞ := fun θ => ∑ j ∈ Finset.range q, (B j).indicator (fun _ => 1) θ
  have hhm : Measurable h := Finset.measurable_fun_sum _ fun j _ =>
    measurable_const.indicator (hBm j)
  set Z : Set ℝ := {θ | ENNReal.ofReal (q / 2) ≤ h θ} with hZ
  have hZm : MeasurableSet Z := measurableSet_le measurable_const hhm
  have hZv : volume Z ≤ ENNReal.ofReal (2 / M0) := by
    have h1 := mul_meas_ge_le_lintegral (μ := volume) hhm (ENNReal.ofReal (q / 2))
    have h2 : ∫⁻ θ, h θ ≤ ENNReal.ofReal (q * (1 / M0)) := by
      simp only [h]
      rw [lintegral_finsetSum _ fun j _ => measurable_const.indicator (hBm j)]
      refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (1 / M0)) fun j _ => ?_).trans ?_
      · rw [lintegral_indicator (hBm j), setLIntegral_const, one_mul]; exact hBv j
      · rw [Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    have h3 := h1.trans h2
    have h4 : ENNReal.ofReal (q / 2 : ℝ) ≠ 0 := by simpa using hq0
    rw [show (2 : ℝ) / M0 = (q * (1 / M0)) / (q / 2) by field_simp,
      ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.le_div_iff_mul_le (Or.inl h4) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h3
  have key : ∀ θ ∈ Set.Icc 0 Real.pi, ph K (ν + q) θ ≤
      ENNReal.ofReal (33 / M0) + Z.indicator (fun _ => ENNReal.ofReal 4) θ := by
    intro θ hθ
    by_cases hz : θ ∈ Z
    · rw [Set.indicator_of_mem hz]; exact (ph_four hK _ θ).trans le_add_self
    rw [Set.indicator_of_notMem hz, add_zero]
    by_contra hph
    rw [not_le] at hph
    apply hz
    -- generic levels have a definite energy drop
    have drop : ∀ j ∈ Finset.range q, θ ∉ B j →
        1 / (8 * C * M0) ≤ En K θ (ν + j) - En K θ (ν + (j + 1)) := by
      intro j hj hjB
      have hg : Gen (k j) (l j) ν η (Real.cos θ) (Real.sin θ) := by
        by_contra hg; exact hjB (subset_toMeasurable _ _ ⟨hθ, hg⟩)
      have g1 := hglob (S K (ν + j + 1)) (T0 j) (L j) (k j) (l j) (hB j) (Real.cos θ) (Real.sin θ)
        (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ) hg
      have g2 := ph_anti hK θ (show ν + j + 1 ≤ ν + q by have := Finset.mem_range.1 hj; omega)
      have g3 := ph_le hK (ν + j + 1) θ
      have hsp := side_pos hK (ν + j + 1)
      have g4 := (hph.trans_le g2).trans_le (g3.trans (mul_le_mul_right g1 _))
      rw [← ENNReal.ofReal_mul hsp.le] at g4
      have g5 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 g4
      have g6 := En_step hK θ (ν + j)
      set Dc := ∫ y, (Ef (Real.cos θ) (Real.sin θ) (S K (ν + j + 1)) y
        - Ef (Real.cos θ) (Real.sin θ) (S K (ν + j + 1)) (y + Real.cos θ)) ^ 2
      have g7 : side K (ν + j + 1) * (32 * ((k j : ℝ) ^ 2 * (l j) ^ 2 * (T0 j).card ^ 2) / M0) ≤ 32 / M0 := by
        have : ((k j : ℝ) ^ 2 * (l j) ^ 2 * (T0 j).card ^ 2) ≤ (pr K (ν + j + 1) : ℝ) ^ 2 := by
          exact_mod_cast hR j
        have hp : (0 : ℝ) < pr K (ν + j + 1) := by exact_mod_cast pr_pos hK _
        rw [side_eq]
        calc ((pr K (ν + j + 1) : ℝ) ^ 2)⁻¹ * (32 * ((k j : ℝ) ^ 2 * (l j) ^ 2 * (T0 j).card ^ 2) / M0)
            ≤ ((pr K (ν + j + 1) : ℝ) ^ 2)⁻¹ * (32 * (pr K (ν + j + 1) : ℝ) ^ 2 / M0) := by gcongr
          _ = _ := by field_simp
      have g8 : (33 : ℝ) / M0 = 32 / M0 + 1 / M0 := by ring
      have g9 : 1 / M0 ≤ C * (8 * (En K θ (ν + j) - En K θ (ν + (j + 1)))) := by
        have : C * (side K (ν + j + 1) * Dc) ≤ C * (8 * (En K θ (ν + j) - En K θ (ν + (j + 1)))) :=
          mul_le_mul_of_nonneg_left g6 hC.le
        nlinarith
      rw [div_le_iff₀ (by positivity)] at g9 ⊢
      linarith
    have tele := Finset.sum_range_sub' (fun j => En K θ (ν + j)) q
    have hE4 : En K θ (ν + 0) ≤ 4 := (En_anti hK θ (Nat.zero_le _)).trans (En_zero K θ)
    have hEq := En_nonneg hK θ (ν + q)
    classical
    have hcnt : (((Finset.range q).filter fun j => θ ∉ B j).card : ℝ) * (1 / (8 * C * M0)) ≤ 4 := by
      calc _ = ∑ j ∈ (Finset.range q).filter (fun j => θ ∉ B j), 1 / (8 * C * M0) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ (Finset.range q).filter (fun j => θ ∉ B j),
            (En K θ (ν + j) - En K θ (ν + (j + 1))) := Finset.sum_le_sum fun j hj =>
              drop j (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hj).2
        _ ≤ ∑ j ∈ Finset.range q, (En K θ (ν + j) - En K θ (ν + (j + 1))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
              sub_nonneg.2 (En_anti hK θ (by omega))
        _ ≤ 4 := by rw [tele]; linarith
    have hcnt2 : (((Finset.range q).filter fun j => θ ∉ B j).card : ℝ) ≤ q / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)] at hcnt
      linarith
    have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range q) (fun j => θ ∈ B j)
    rw [Finset.card_range] at hsplit
    have hsplitr : (((Finset.range q).filter fun j => θ ∈ B j).card : ℝ) +
      ((Finset.range q).filter fun j => θ ∉ B j).card = q := by exact_mod_cast hsplit
    have hval : h θ = (((Finset.range q).filter fun j => θ ∈ B j).card : ℝ≥0∞) := by
      simp only [h, Set.indicator_apply]
      rw [Finset.sum_ite]; simp
    show ENNReal.ofReal (q / 2) ≤ h θ
    rw [hval, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hint : ∫⁻ θ in Set.Icc 0 Real.pi, ph K (ν + q) θ ≤ ENNReal.ofReal (33 / M0 * Real.pi + 4 * (2 / M0)) := by
    refine (setLIntegral_mono' measurableSet_Icc key).trans ?_
    rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    refine add_le_add le_rfl ((setLIntegral_le_lintegral _ _).trans ?_)
    rw [lintegral_indicator hZm, setLIntegral_const]
    gcongr
  unfold favard
  refine (mul_le_mul_right hint _).trans ?_
  rw [← ENNReal.ofReal_inv_of_pos hπ, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_mul_le_iff₀ hπ]
  have : (0 : ℝ) < M0 := by linarith
  have h3 := Real.pi_gt_three
  rw [show Real.pi * (36 / M0) = 33 / M0 * Real.pi + 3 * Real.pi / M0 by ring,
    show (4 : ℝ) * (2 / M0) = 8 / M0 by ring]
  gcongr
  linarith

theorem solution : Statement := by
  let g : ℕ → ℝ≥0∞ := fun n => ⨆ (K : ℕ → ℕ) (_ : ∀ j, 2 ≤ K j), favard (grid K n)
  have mono : ∀ (K : ℕ → ℕ), (∀ j, 2 ≤ K j) → Antitone fun n => favard (grid K n) := by
    intro K hK m n hmn
    unfold favard
    exact mul_le_mul_right (lintegral_mono fun θ => ph_anti hK θ hmn) _
  have g4 : ∀ n, g n ≤ ENNReal.ofReal 4 := by
    intro n
    refine iSup₂_le fun K hK => ?_
    unfold favard
    refine (mul_le_mul_right (lintegral_mono fun θ => ph_four hK n θ) _).trans ?_
    rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm, mul_assoc,
      ENNReal.mul_inv_cancel (by simpa using Real.pi_pos) ENNReal.ofReal_ne_top, mul_one]
  have gfin : ∀ n, g n ≠ ∞ := fun n => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (g4 n)
  refine ⟨fun n => (g n).toReal, ?_, fun K hK n => ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M0, hM0⟩ := exists_nat_gt (36 / ε)
    have hpos : (0 : ℝ) < M0 := lt_trans (by positivity) hM0
    obtain ⟨m, hm⟩ := uniform M0 (by exact_mod_cast hpos)
    refine ⟨m, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    have h1 : g n ≤ ENNReal.ofReal (36 / M0) :=
      iSup₂_le fun K hK => (mono K hK hn).trans (hm K hK)
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h1).trans_lt ?_
    rw [div_lt_iff₀ hpos]; rw [div_lt_iff₀ hε] at hM0; linarith
  · rw [ENNReal.ofReal_toReal (gfin n)]
    exact le_iSup₂ (f := fun (K : ℕ → ℕ) (_ : ∀ j, 2 ≤ K j) => favard (grid K n)) K hK

end Swarm
