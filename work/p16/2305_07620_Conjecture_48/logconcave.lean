import Mathlib

namespace Swarm

open Polynomial

/-- A basic cyclotomic generating function: a polynomial over `ℤ` with nonnegative coefficients
that is a (finite, possibly empty) product of cyclotomic polynomials `Φ_n` with `n ≥ 2`
(repetitions allowed). These polynomials form the monoid `Φ⁺` of the paper. -/
def IsBasicCGF (f : ℤ[X]) : Prop :=
  (∃ s : Multiset ℕ, (∀ n ∈ s, 2 ≤ n) ∧ f = (s.map fun n => cyclotomic n ℤ).prod) ∧
    ∀ i, 0 ≤ f.coeff i

/-- The coefficient sequence of `f` is unimodal: it weakly increases up to some index `m`
and weakly decreases from `m` on. -/
def IsUnimodal (f : ℤ[X]) : Prop :=
  ∃ m : ℕ, MonotoneOn f.coeff (Set.Iic m) ∧ AntitoneOn f.coeff (Set.Ici m)

/-- S. C. Billey and J. P. Swanson, *Cyclotomic generating functions*, arXiv:2305.07620,
Conjecture 48: any element `f ≠ 1` of `Φ^uni`, the monoid of unimodal basic cyclotomic
generating functions, has a cyclotomic factor of the form `Φ_p(q)` for some prime `p`. -/
def Statement : Prop :=
  ∀ f : ℤ[X], IsBasicCGF f → IsUnimodal f → f ≠ 1 →
    ∃ p : ℕ, p.Prime ∧ cyclotomic p ℤ ∣ f

/-- The polynomial with a given list of coefficients, constant term first. -/
noncomputable def ofL : List ℤ → ℤ[X]
  | [] => 0
  | a :: l => C a + X * ofL l

/-- Addition of coefficient lists. -/
def addL : List ℤ → List ℤ → List ℤ
  | [], l => l
  | a :: k, [] => a :: k
  | a :: k, b :: l => (a + b) :: addL k l

/-- Multiplication of coefficient lists. -/
def mulL : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: k, l => addL (l.map (a * ·)) (0 :: mulL k l)

/-- Powers of coefficient lists. -/
def powL (l : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => mulL l (powL l n)

theorem ofL_add : ∀ k l, ofL (addL k l) = ofL k + ofL l
  | [], l => by simp [addL, ofL]
  | a :: k, [] => by simp [addL, ofL]
  | a :: k, b :: l => by simp only [addL, ofL, ofL_add k l, C_add]; ring

theorem ofL_smul (a : ℤ) : ∀ l, ofL (l.map (a * ·)) = C a * ofL l
  | [] => by simp [ofL]
  | b :: l => by simp only [List.map_cons, ofL, ofL_smul a l, C_mul]; ring

theorem ofL_mul : ∀ k l, ofL (mulL k l) = ofL k * ofL l
  | [], l => by simp [mulL, ofL]
  | a :: k, l => by
    simp only [mulL, ofL, ofL_add, ofL_smul, ofL_mul k l, C_0]; ring

theorem ofL_pow (l) : ∀ n, ofL (powL l n) = ofL l ^ n
  | 0 => by simp [powL, ofL]
  | n + 1 => by rw [powL, ofL_mul, ofL_pow l n, pow_succ']

theorem coeff_ofL : ∀ (l : List ℤ) (i : ℕ), (ofL l).coeff i = l.getD i 0
  | [], i => by simp [ofL]
  | a :: l, 0 => by simp [ofL]
  | a :: l, i + 1 => by
    rw [ofL, coeff_add, coeff_C_succ, coeff_X_mul, coeff_ofL l i, zero_add]; rfl

theorem cyc4 : cyclotomic 4 ℤ = ofL [1, 0, 1] := by
  have h := cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 1) Nat.prime_two
  norm_num [Finset.sum_range_succ] at h
  rw [h]; simp only [ofL, C_0, C_1]; ring

theorem cyc9 : cyclotomic 9 ℤ = ofL [1, 0, 0, 1, 0, 0, 1] := by
  have h := cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 1) Nat.prime_three
  norm_num [Finset.sum_range_succ] at h
  rw [h]; simp only [ofL, C_0, C_1]; ring

theorem cyc10 : cyclotomic 10 ℤ = X ^ 4 - X ^ 3 + X ^ 2 - X + 1 := by
  have h : expand ℤ 5 (cyclotomic 2 ℤ) = cyclotomic 10 ℤ * cyclotomic 2 ℤ :=
    cyclotomic_expand_eq_cyclotomic_mul (by norm_num) (by norm_num) ℤ
  rw [cyclotomic_two, map_add, expand_X, map_one] at h
  have h0 : (X + 1 : ℤ[X]) ≠ 0 := X_add_C_ne_zero 1
  apply mul_right_cancel₀ h0
  rw [← h]; ring

theorem cyc30 : cyclotomic 30 ℤ = ofL [1, 1, 0, -1, -1, -1, 0, 1, 1] := by
  have h : expand ℤ 3 (cyclotomic 10 ℤ) = cyclotomic 30 ℤ * cyclotomic 10 ℤ :=
    cyclotomic_expand_eq_cyclotomic_mul (by norm_num) (by norm_num) ℤ
  apply mul_right_cancel₀ (cyclotomic_ne_zero 10 ℤ)
  rw [← h, cyc10]
  simp only [ofL, C_0, C_neg, map_add, map_sub, map_pow, expand_X, map_one]; ring

/-- The coefficients of `Φ₄⁸ Φ₉⁷ Φ₃₀²`. -/
def L : List ℤ :=
  mulL (powL [1, 0, 1] 8) (mulL (powL [1, 0, 0, 1, 0, 0, 1] 7)
    (powL [1, 1, 0, -1, -1, -1, 0, 1, 1] 2))

/-- The multiset of indices of the counterexample. -/
def S : Multiset ℕ := Multiset.replicate 8 4 + (Multiset.replicate 7 9 + Multiset.replicate 2 30)

theorem prod_S : (S.map fun n => cyclotomic n ℤ).prod = ofL L := by
  simp only [S, L, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.prod_replicate, ofL_mul, ofL_pow, cyc4, cyc9, cyc30]

theorem mem_S {n : ℕ} (h : n ∈ S) : n = 4 ∨ n = 9 ∨ n = 30 := by
  simp only [S, Multiset.mem_add, Multiset.mem_replicate] at h
  tauto

theorem getD_big {i : ℕ} (h : 75 ≤ i) : L.getD i 0 = 0 := by
  apply List.getD_eq_default
  have : L.length ≤ 75 := by decide +kernel
  omega

theorem L_nonneg (i : ℕ) : 0 ≤ L.getD i 0 := by
  by_cases h : i < 75
  · have : ∀ i < 75, 0 ≤ L.getD i 0 := by decide +kernel
    exact this i h
  · rw [getD_big (by omega)]

theorem L_up : ∀ i < 37, L.getD i 0 ≤ L.getD (i + 1) 0 := by decide +kernel

theorem L_down (i : ℕ) (hi : 37 ≤ i) : L.getD (i + 1) 0 ≤ L.getD i 0 := by
  by_cases h : i < 75
  · have : ∀ i < 75, 37 ≤ i → L.getD (i + 1) 0 ≤ L.getD i 0 := by decide +kernel
    exact this i h hi
  · rw [getD_big (by omega), getD_big (by omega)]

theorem unimodal : IsUnimodal (ofL L) := by
  refine ⟨37, ?_, ?_⟩
  · intro a _ b hb hab
    simp only [Set.mem_Iic] at hb
    rw [coeff_ofL, coeff_ofL]
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih => exact (ih (by omega)).trans (L_up n (by omega))
  · intro a ha b _ hab
    simp only [Set.mem_Ici] at ha
    rw [coeff_ofL, coeff_ofL]
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (L_down n (by omega)).trans (ih (by simp only [Set.mem_Ici]; omega))

theorem eq_of_dvd {p n : ℕ} (hp : 0 < p) (hn : 0 < n)
    (h : cyclotomic p ℤ ∣ cyclotomic n ℤ) : p = n := by
  have ha := (cyclotomic.irreducible hp).associated_of_dvd (cyclotomic.irreducible hn) h
  exact cyclotomic_injective
    (eq_of_monic_of_associated (cyclotomic.monic p ℤ) (cyclotomic.monic n ℤ) ha)

/-- The coefficients of `(Φ₄⁸ Φ₉⁷ Φ₃₀²)⁴`. -/
def L4 : List ℤ := powL L 4

theorem L4_eq : ofL L4 = ((4 • S).map fun n => cyclotomic n ℤ).prod := by
  rw [L4, ofL_pow, ← prod_S, Multiset.map_nsmul, Multiset.prod_nsmul]

theorem L4_len : L4.length ≤ 300 := by decide +kernel

theorem L4_big {i : ℕ} (h : 300 ≤ i) : L4.getD i 0 = 0 :=
  List.getD_eq_default _ _ (L4_len.trans h)

/-- The log-concave analogue of Conjecture 48 (raised in the sentence before it) is false too:
the degree 296 product `(Φ₄⁸ Φ₉⁷ Φ₃₀²)⁴` has positive coefficients in degrees `0..296`, is
log-concave, and has no factor `Φ_p` with `p` prime. -/
theorem logConcave_counterexample :
    ∃ f : ℤ[X], (∃ s : Multiset ℕ, (∀ n ∈ s, 2 ≤ n) ∧ f = (s.map fun n => cyclotomic n ℤ).prod) ∧
      (∀ i ≤ 296, 0 < f.coeff i) ∧ (∀ i > 296, f.coeff i = 0) ∧
      (∀ i, f.coeff i * f.coeff (i + 2) ≤ f.coeff (i + 1) ^ 2) ∧
      ∀ p : ℕ, p.Prime → ¬ cyclotomic p ℤ ∣ f := by
  have mem4 : ∀ {n}, n ∈ 4 • S → n = 4 ∨ n = 9 ∨ n = 30 := fun h =>
    mem_S (Multiset.mem_of_mem_nsmul h)
  refine ⟨ofL L4, ⟨4 • S, fun n hn => by rcases mem4 hn with h | h | h <;> omega, L4_eq⟩,
    ?_, ?_, ?_, ?_⟩
  · intro i hi
    have : ∀ i < 297, 0 < L4.getD i 0 := by decide +kernel
    rw [coeff_ofL]; exact this i (by omega)
  · intro i hi
    rw [coeff_ofL]
    by_cases h : i < 300
    · have : ∀ i < 300, 296 < i → L4.getD i 0 = 0 := by decide +kernel
      exact this i h hi
    · exact L4_big (by omega)
  · intro i
    simp only [coeff_ofL]
    by_cases h : i < 300
    · have : ∀ i < 300, L4.getD i 0 * L4.getD (i + 2) 0 ≤ L4.getD (i + 1) 0 ^ 2 := by
        decide +kernel
      exact this i h
    · rw [L4_big (by omega), zero_mul]; positivity
  · intro p hp hd
    rw [L4_eq] at hd
    obtain ⟨g, hg, hdg⟩ :=
      (cyclotomic.irreducible hp.pos).prime.exists_mem_multiset_dvd hd
    obtain ⟨n, hn, rfl⟩ := Multiset.mem_map.1 hg
    have h4 := mem4 hn
    have := eq_of_dvd hp.pos (by omega) hdg
    subst this
    rcases h4 with rfl | rfl | rfl <;> revert hp <;> norm_num

end Swarm
