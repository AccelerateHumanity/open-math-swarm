import Mathlib

/-!
# A counterexample to Conjecture 7.3 of arXiv:2610.17267

Source: G. N. Jaffe, "Denominators in the Farey Sequence, the Stern Sequence, and the
Frobenius Problem with Relatively Prime Multipliers", arXiv:2610.17267, Conjecture 7.3.

For coprime positive integers `a, b`, `g(a,b)` is the largest integer that cannot be written
as `a*x + b*y` with `x, y` non-negative integers and `gcd(x,y) = 1` (with `gcd(x,0) = x`);
the paper sets `g(a,b) = ∞` if no largest such integer exists.

Conjecture 7.3: for all relatively prime `a, b ≥ 3`, if `c(a,b)` is the least integer with
`c(a,b) > b` and `gcd(c(a,b), a) = 1`, then `g(a, c(a,b)) / g(a,b) ≤ 5`.

We disprove it with `a = 770 = 2*5*7*11`, `b = 3`: then `c = 9`, `g(770,3) ≤ 13090`
(in fact `= 13090`), while `82110` is not representable with `(770, 9)`, so
`g(770,9) ≥ 82110 > 5 * 13090`.
-/

namespace Swarm

/-- `n` is representable as `a*x + b*y` with non-negative integers `x, y` and `gcd(x,y) = 1`
(Mathlib's `Nat.gcd x 0 = x`, matching the paper's convention). -/
def Rep (a b n : ℕ) : Prop := ∃ x y : ℕ, Nat.Coprime x y ∧ a * x + b * y = n

/-- `g(a,b)`: the supremum, in `ℕ∞`, of the non-negative integers that are not representable.
When the set of non-representable integers is bounded this is its largest element (and the
largest non-representable integer overall, since `1` is not representable for `a, b ≥ 2`);
when it is unbounded it is `⊤ = ∞`, as in the paper's convention. -/
noncomputable def g (a b : ℕ) : ℕ∞ :=
  sSup ((fun n : ℕ => (n : ℕ∞)) '' {n : ℕ | ¬ Rep a b n})

/-- Conjecture 7.3 of arXiv:2610.17267: for all relatively prime `a, b ≥ 3`, and `c` the least
integer with `c > b` and `gcd(c, a) = 1`, we have `g(a,c) / g(a,b) ≤ 5`, written here as
`g(a,c) ≤ 5 * g(a,b)` (note `g(a,b) ≥ 1 > 0`, since `1` is never representable). -/
def Statement : Prop :=
  ∀ a b : ℕ, 3 ≤ a → 3 ≤ b → Nat.Coprime a b →
    ∀ c : ℕ, IsLeast {c : ℕ | b < c ∧ Nat.Coprime c a} c → g a c ≤ 5 * g a b

/-- `c(770,3) = 9`. -/
lemma c_770_3 : IsLeast {c : ℕ | 3 < c ∧ Nat.Coprime c 770} 9 := by
  refine ⟨⟨by norm_num, by decide⟩, ?_⟩
  rintro c ⟨h1, h2⟩
  by_contra h
  interval_cases c <;> revert h2 <;> decide

/-- `82110` is not of the form `770 x + 9 y` with `gcd(x,y) = 1`. -/
lemma not_rep_82110 : ¬ Rep 770 9 82110 := by
  rintro ⟨x, y, hc, he⟩
  have hx : x < 107 := by omega
  have key : ∀ x < 107, (82110 - 770 * x) % 9 = 0 →
      Nat.gcd x ((82110 - 770 * x) / 9) ≠ 1 := by decide
  have hy : y = (82110 - 770 * x) / 9 := by omega
  exact key x hx (by omega) (hy ▸ hc)

/-- If `x` is coprime to `n = 770 x + 3 y`, then `n` is representable. -/
lemma rep_of_coprime (x n : ℕ) (h : 770 * x ≤ n) (h3 : (n - 770 * x) % 3 = 0)
    (hc : Nat.Coprime x n) : Rep 770 3 n := by
  refine ⟨x, (n - 770 * x) / 3, ?_, by omega⟩
  have hn : n = 770 * x + 3 * ((n - 770 * x) / 3) := by omega
  set y := (n - 770 * x) / 3
  have h1 : Nat.gcd x y ∣ x := Nat.gcd_dvd_left x y
  have h2 : Nat.gcd x y ∣ y := Nat.gcd_dvd_right x y
  have h3' : Nat.gcd x y ∣ n := by
    rw [hn]; exact Nat.dvd_add (Dvd.dvd.mul_left h1 _) (Dvd.dvd.mul_left h2 _)
  have : Nat.gcd x y ∣ Nat.gcd x n := Nat.dvd_gcd h1 h3'
  rw [hc] at this
  exact Nat.dvd_one.mp this

lemma rep_prime (p n : ℕ) (hp : p.Prime) (h : 770 * p ≤ n) (h3 : (n - 770 * p) % 3 = 0)
    (hd : ¬ p ∣ n) : Rep 770 3 n :=
  rep_of_coprime p n h h3 ((Nat.Prime.coprime_iff_not_dvd hp).2 hd)

/-- The set of `u ∈ [1,7]` with `6 r u ≡ 1 (mod p)`. -/
def badSet (r p : ℕ) : Finset ℕ := (Finset.Icc 1 7).filter (fun u => 6 * r * u % p = 1)

lemma badSet_mod (r p : ℕ) : badSet r p = badSet (r % p) p := by
  unfold badSet
  congr 1
  ext u
  rw [Nat.mul_mod, Nat.mul_mod 6 r, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_mod,
    Nat.mul_mod (6 * (r % p)) u]

lemma card_bad (R : ℕ) :
    (badSet R 5).card ≤ 2 ∧ (badSet R 11).card ≤ 1 ∧ (badSet R 17).card ≤ 1 ∧
    (badSet R 23).card ≤ 1 ∧ (badSet R 29).card ≤ 1 := by
  have h5 : ∀ r < 5, (badSet r 5).card ≤ 2 := by decide
  have h11 : ∀ r < 11, (badSet r 11).card ≤ 1 := by decide
  have h17 : ∀ r < 17, (badSet r 17).card ≤ 1 := by decide
  have h23 : ∀ r < 23, (badSet r 23).card ≤ 1 := by decide
  have h29 : ∀ r < 29, (badSet r 29).card ≤ 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [badSet_mod]; exact h5 _ (Nat.mod_lt _ (by norm_num))
  · rw [badSet_mod]; exact h11 _ (Nat.mod_lt _ (by norm_num))
  · rw [badSet_mod]; exact h17 _ (Nat.mod_lt _ (by norm_num))
  · rw [badSet_mod]; exact h23 _ (Nat.mod_lt _ (by norm_num))
  · rw [badSet_mod]; exact h29 _ (Nat.mod_lt _ (by norm_num))

/-- Pigeonhole: some `u ∈ [1,7]` has `6 R u ≢ 1` modulo each of `5, 11, 17, 23, 29`. -/
lemma exists_good_u (R : ℕ) : ∃ u, 1 ≤ u ∧ u ≤ 7 ∧
    6 * R * u % 5 ≠ 1 ∧ 6 * R * u % 11 ≠ 1 ∧ 6 * R * u % 17 ≠ 1 ∧
    6 * R * u % 23 ≠ 1 ∧ 6 * R * u % 29 ≠ 1 := by
  obtain ⟨c5, c11, c17, c23, c29⟩ := card_bad R
  set B := badSet R 5 ∪ badSet R 11 ∪ badSet R 17 ∪ badSet R 23 ∪ badSet R 29
  have hB : B.card < (Finset.Icc 1 7).card := by
    have := Finset.card_union_le (badSet R 5 ∪ badSet R 11 ∪ badSet R 17 ∪ badSet R 23)
      (badSet R 29)
    have := Finset.card_union_le (badSet R 5 ∪ badSet R 11 ∪ badSet R 17) (badSet R 23)
    have := Finset.card_union_le (badSet R 5 ∪ badSet R 11) (badSet R 17)
    have := Finset.card_union_le (badSet R 5) (badSet R 11)
    simp only [Nat.card_Icc]
    omega
  obtain ⟨u, hu, huB⟩ := Finset.exists_mem_notMem_of_card_lt_card hB
  rw [Finset.mem_Icc] at hu
  simp only [B, badSet, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, not_or,
    not_and] at huB
  obtain ⟨⟨⟨⟨a5, a11⟩, a17⟩, a23⟩, a29⟩ := huB
  exact ⟨u, hu.1, hu.2, a5 hu, a11 hu, a17 hu, a23 hu, a29 hu⟩

lemma not_dvd_of_mod (p m : ℕ) (hp : 1 < p) (hm : 1 ≤ m) (h : m % p ≠ 1) : ¬ p ∣ m - 1 := by
  intro hd
  apply h
  have : (m - 1) % p = 0 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub_mod _) (Nat.mod_lt _ (by omega))
    |>.symm ▸ (Nat.mod_eq_zero_of_dvd hd)
  have e : m = (m - 1) + 1 := by omega
  rw [e, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add, Nat.mod_mod,
    Nat.mod_eq_of_lt hp]

/-- The hard case: `n` even, `n ≡ 1 (mod 3)`, divisible by `5 * 11 * 17 * 23 * 29`. -/
lemma rep_big (R : ℕ) (hR : 1 ≤ R) (h3 : 623645 * R % 3 = 1) : Rep 770 3 (623645 * R) := by
  obtain ⟨u, hu1, hu7, a5, a11, a17, a23, a29⟩ := exists_good_u R
  set m := 6 * R * u with hm
  have hm1 : 6 ≤ m := by
    have : 1 ≤ R * u := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [hm, mul_assoc]; omega
  have hm42 : m ≤ 42 * R := by
    rw [hm, mul_assoc, mul_comm R u, ← mul_assoc]
    calc 6 * u * R ≤ 42 * R := Nat.mul_le_mul_right R (by omega)
  have hm3 : m % 3 = 0 := by rw [hm, mul_assoc]; omega
  have cR : Nat.Coprime (m - 1) R := by
    unfold Nat.Coprime
    have d1 : Nat.gcd (m - 1) R ∣ m - 1 := Nat.gcd_dvd_left _ _
    have d2 : Nat.gcd (m - 1) R ∣ m := by
      rw [hm, mul_comm 6 R, mul_assoc]; exact Dvd.dvd.mul_right (Nat.gcd_dvd_right _ _) _
    have : Nat.gcd (m - 1) R ∣ m - (m - 1) := Nat.dvd_sub d2 d1
    rw [show m - (m - 1) = 1 by omega] at this
    exact Nat.dvd_one.mp this
  have cp : ∀ p, p.Prime → m % p ≠ 1 → Nat.Coprime (m - 1) p := fun p hp h =>
    ((Nat.Prime.coprime_iff_not_dvd hp).2 (not_dvd_of_mod p m hp.one_lt (by omega) h)).symm
  have cP : Nat.Coprime (m - 1) 623645 := by
    rw [show (623645 : ℕ) = 5 * 11 * 17 * 23 * 29 by norm_num]
    exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (Nat.Coprime.mul_right (cp 5 (by norm_num) a5) (cp 11 (by norm_num) a11))
      (cp 17 (by norm_num) a17)) (cp 23 (by norm_num) a23)) (cp 29 (by norm_num) a29)
  exact rep_of_coprime (m - 1) (623645 * R) (by omega) (by omega)
    (Nat.Coprime.mul_right cP cR)

/-- Every `n > 13090` is representable as `770 x + 3 y` with `gcd(x,y) = 1`. -/
lemma rep_tail (n : ℕ) (hn : 13090 < n) : Rep 770 3 n := by
  have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h3 with h3 | h3 | h3
  · -- n ≡ 0 (mod 3): x = 3 or x = 9
    by_cases hy : ((n - 2310) / 3) % 3 = 0
    · refine ⟨9, (n - 6930) / 3, ?_, by omega⟩
      have : Nat.Coprime 3 ((n - 6930) / 3) :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega)
      simpa using Nat.Coprime.pow_left 2 this
    · refine ⟨3, (n - 2310) / 3, ?_, by omega⟩
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega)
  · -- n ≡ 1 (mod 3)
    by_cases h2 : n % 2 = 1
    · exact rep_prime 2 n Nat.prime_two (by omega) (by omega) (by omega)
    by_cases d5 : 5 ∣ n
    swap; · exact rep_prime 5 n (by norm_num) (by omega) (by omega) d5
    by_cases d11 : 11 ∣ n
    swap; · exact rep_prime 11 n (by norm_num) (by omega) (by omega) d11
    by_cases d17 : 17 ∣ n
    swap; · exact rep_prime 17 n (by norm_num) (by omega) (by omega) d17
    by_cases d23 : 23 ∣ n
    swap; · exact rep_prime 23 n (by norm_num) (by omega) (by omega) d23
    by_cases d29 : 29 ∣ n
    swap; · exact rep_prime 29 n (by norm_num) (by omega) (by omega) d29
    have hd : 623645 ∣ n := by omega
    obtain ⟨R, rfl⟩ := hd
    exact rep_big R (by omega) h3
  · -- n ≡ 2 (mod 3): x = 1
    exact ⟨1, (n - 770) / 3, Nat.coprime_one_left _, by omega⟩

lemma g_770_3 : g 770 3 ≤ 13090 := by
  apply sSup_le
  rintro _ ⟨m, hm, rfl⟩
  by_contra h
  have : 13090 < m := by
    by_contra h'
    exact h (by exact_mod_cast (Nat.le_of_not_lt h'))
  exact hm (rep_tail m this)

lemma g_770_9 : (82110 : ℕ∞) ≤ g 770 9 :=
  le_sSup ⟨82110, not_rep_82110, rfl⟩

theorem solution : ¬ Statement := by
  intro h
  have := h 770 3 (by norm_num) le_rfl (by norm_num) 9 c_770_3
  have h1 : g 770 9 ≤ 5 * 13090 := this.trans (mul_le_mul_left' g_770_3 5)
  have h2 := g_770_9.trans h1
  norm_num at h2
  exact absurd h2 (by norm_cast)

end Swarm
