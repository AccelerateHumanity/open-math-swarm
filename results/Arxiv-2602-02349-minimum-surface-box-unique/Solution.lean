import FormalConjectures.Arxiv.«2602.02349».IntegralBoxUniqueness

/-!
# A minimum-surface integral box need not be unique

Volume `136541609120 = 2^5 * 5 * 7 * 17 * 19 * 37 * 101^2`, dimension `3`.  The boxes
`3838 x 5656 x 6290` and `4040 x 4921 x 6868` both have half surface `81424988`, and no box with
positive integer edges and this volume has a smaller one.  The lower bound is a finite check over
the shortest edge `a <= 5149`: most `a` are removed by divisibility or by the inequality
`(b + c)^2 >= 4 b c`, and for the few remaining `a` all middle edges `b` are tried.
-/

namespace Swarm

open Arxiv.«2602.02349»

/-- `allBelow f k` checks `f 0, ..., f (k - 1)`. -/
def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => f k && allBelow f k

theorem allBelow_spec (f : ℕ → Bool) :
    ∀ k : ℕ, allBelow f k = true → ∀ i : ℕ, i < k → f i = true := by
  intro k
  induction k with
  | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ k ih =>
    intro h i hi
    have h' : (f k && allBelow f k) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_or_ge i k with h1 | h1
    · exact ih h'.2 i h1
    · have h2 : i = k := by omega
      rw [h2]; exact h'.1

/-- The test applied to a candidate shortest edge `a`. -/
def chk (a : ℕ) : Bool :=
  !(Nat.beq (136541609120 % a) 0) ||
  (Nat.ble 81424988 (136541609120 / a) ||
  (Nat.ble ((81424988 - 136541609120 / a) * (81424988 - 136541609120 / a))
      (4 * a * 136541609120) ||
  (Nat.ble (136541609120 / a) 35999999 &&
    allBelow (fun b => Nat.ble b (a - 1) || (!(Nat.beq (136541609120 / a % b) 0) ||
      Nat.ble 81424988 (a * b + a * (136541609120 / a / b) + 136541609120 / a))) 6000)))

theorem chk_all : allBelow chk 5150 = true := by decide +kernel

/-- Every box of volume `136541609120` has half surface at least `81424988`. -/
theorem lower_bound (a b c : ℕ) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hn : a * b * c = 136541609120) : 81424988 ≤ b * c + a * c + a * b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have ha' : a < 5150 := by
    by_contra hcon
    have hcon' : 5150 ≤ a := Nat.le_of_not_lt hcon
    have h1 : 5150 * 5150 ≤ a * b := Nat.mul_le_mul hcon' (hcon'.trans hab)
    have h2 : 5150 * 5150 * 5150 ≤ a * b * c :=
      Nat.mul_le_mul h1 ((hcon'.trans hab).trans hbc)
    rw [hn] at h2
    exact absurd h2 (by norm_num)
  have hm : 136541609120 / a = b * c := by
    rw [← hn, Nat.mul_assoc]
    exact Nat.mul_div_cancel_left _ ha
  have hmod : 136541609120 % a = 0 := by
    rw [← hn, Nat.mul_assoc]
    exact Nat.mul_mod_right a (b * c)
  have hk : chk a = true := allBelow_spec chk 5150 chk_all a ha'
  unfold chk at hk
  rw [hmod, hm] at hk
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true] at hk
  rcases hk with h | h | h | ⟨h1, h2⟩
  · exact absurd h (by decide)
  · have h' : 81424988 ≤ b * c := Nat.le_of_ble_eq_true h
    omega
  · have h' : (81424988 - b * c) * (81424988 - b * c) ≤ 4 * a * 136541609120 :=
      Nat.le_of_ble_eq_true h
    by_contra hlt
    have hD : a * c + a * b < 81424988 - b * c := by omega
    have h3 : (a * c + a * b) * (a * c + a * b) <
        (81424988 - b * c) * (81424988 - b * c) := Nat.mul_lt_mul'' hD hD
    have h4 : (a * c + a * b) * (a * c + a * b) < 4 * a * (a * b * c) := by
      rw [hn]; exact lt_of_lt_of_le h3 h'
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hbc
    have h5 : (a * (b + t) + a * b) * (a * (b + t) + a * b) =
        4 * a * (a * b * (b + t)) + a * a * (t * t) := by ring
    rw [h5] at h4
    exact absurd h4 (Nat.not_lt.mpr (Nat.le_add_right _ _))
  · have h1' : b * c ≤ 35999999 := Nat.le_of_ble_eq_true h1
    have hb6 : b < 6000 := by
      by_contra hcon
      have hcon' : 6000 ≤ b := Nat.le_of_not_lt hcon
      have h3 : 6000 * 6000 ≤ b * c := Nat.mul_le_mul hcon' (hcon'.trans hbc)
      omega
    have h3 := allBelow_spec _ 6000 h2 b hb6
    have h4 : (Nat.ble b (a - 1) || (!(Nat.beq (b * c % b) 0) ||
      Nat.ble 81424988 (a * b + a * (b * c / b) + b * c))) = true := h3
    rw [Nat.mul_mod_right, Nat.mul_div_cancel_left c hb] at h4
    rw [Bool.or_eq_true, Bool.or_eq_true] at h4
    rcases h4 with h | h | h
    · have h' : b ≤ a - 1 := Nat.le_of_ble_eq_true h
      omega
    · exact absurd h (by decide)
    · have h' : 81424988 ≤ a * b + a * c + b * c := Nat.le_of_ble_eq_true h
      omega

theorem half_three {n : ℕ} (e : SideTuple n 3) :
    halfSurfaceArea e =
      (e 1 : ℕ) * (e 2 : ℕ) + (e 0 : ℕ) * (e 2 : ℕ) + (e 0 : ℕ) * (e 1 : ℕ) := by
  have h0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have h1 : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have h2 : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
  unfold halfSurfaceArea
  rw [Fin.sum_univ_three, h0, h1, h2, Finset.prod_pair (by decide), Finset.prod_pair (by decide),
    Finset.prod_pair (by decide)]

theorem half_lower (e : SideTuple 136541609120 3) (he : IsAdmissible e) :
    81424988 ≤ halfSurfaceArea e := by
  obtain ⟨hpos, hmono, hprod⟩ := he
  rw [half_three]
  rw [Fin.prod_univ_three] at hprod
  have h01 : (e 0 : ℕ) ≤ (e 1 : ℕ) := Fin.le_def.mp (hmono (by decide))
  have h12 : (e 1 : ℕ) ≤ (e 2 : ℕ) := Fin.le_def.mp (hmono (by decide))
  exact lower_bound _ _ _ (hpos 0) h01 h12 hprod

/-- The box `3838 x 5656 x 6290`. -/
def boxA : SideTuple 136541609120 3 :=
  ![⟨3838, by norm_num⟩, ⟨5656, by norm_num⟩, ⟨6290, by norm_num⟩]

/-- The box `4040 x 4921 x 6868`. -/
def boxB : SideTuple 136541609120 3 :=
  ![⟨4040, by norm_num⟩, ⟨4921, by norm_num⟩, ⟨6868, by norm_num⟩]

theorem admA : IsAdmissible boxA := by decide +kernel

theorem admB : IsAdmissible boxB := by decide +kernel

theorem halfA : halfSurfaceArea boxA = 81424988 := by decide +kernel

theorem halfB : halfSurfaceArea boxB = 81424988 := by decide +kernel

theorem minA : IsMinimizer boxA := ⟨admA, fun e he => by rw [halfA]; exact half_lower e he⟩

theorem minB : IsMinimizer boxB := ⟨admB, fun e he => by rw [halfB]; exact half_lower e he⟩

theorem boxA_ne_boxB : boxA ≠ boxB := by
  intro h
  have h0 : ((boxA 0 : Fin (136541609120 + 1)) : ℕ) = ((boxB 0 : Fin (136541609120 + 1)) : ℕ) := by
    rw [h]
  exact absurd h0 (by decide +kernel)

/-- The minimum-surface box is not unique for volume `136541609120` in dimension three. -/
theorem solution : ¬ (type_of% @Arxiv.«2602.02349».minimum_surface_box_unique) := by
  intro h
  exact boxA_ne_boxB ((h 136541609120 (by norm_num) 3 (by norm_num)).unique minA minB)

end Swarm
