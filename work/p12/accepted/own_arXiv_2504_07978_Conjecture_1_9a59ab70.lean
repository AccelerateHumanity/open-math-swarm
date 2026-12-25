import Mathlib

open Complex

namespace Swarm

/-- The exponent `m(k)` of Kalinin's Conjecture 1: `4, 3, 2, 1` for `k ≡ 1, 2, 3, 0 (mod 4)`. -/
def mExp (k : ℕ) : ℕ :=
  if k % 4 = 1 then 4 else if k % 4 = 2 then 3 else if k % 4 = 3 then 2 else 1

/-- The index set `{(n, m) : 1 ≤ n, m ≤ p - 1, p ∤ n² + m²}`. -/
def idx (p : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 (p - 1)) ×ˢ (Finset.Icc 1 (p - 1))).filter (fun x => ¬ p ∣ x.1 ^ 2 + x.2 ^ 2)

/-- Kalinin's sum `S_p^{(k)} = ∑ 1/(m i + n)^k` over `1 ≤ n, m ≤ p-1` with `(p, n² + m²) = 1`,
an element of `ℚ(i) ⊆ ℂ`. Here `x = (n, m)`. -/
noncomputable def S (p k : ℕ) : ℂ :=
  ∑ x ∈ idx p, 1 / ((x.2 : ℂ) * I + x.1) ^ k

/-- `z ≡ 0 (mod p^e)` for an element `z` of `ℚ(i)`: `z = p^e (a + b i) / d` with `a, b, d ∈ ℤ`
and `p ∤ d`, i.e. `z / p^e` lies in the localisation of `ℤ[i]` at `p`. -/
def DivByPrimePow (z : ℂ) (p e : ℕ) : Prop :=
  ∃ d a b : ℤ, ¬ (p : ℤ) ∣ d ∧ (d : ℂ) * z = (p : ℂ) ^ e * (a + b * I)

/-- Kalinin, "Wolstenholme's theorem over Gaussian integers", arXiv:2504.07978, Conjecture 1:
for every integer `k ≥ 1` and every prime `p > 17`, `S_p^{(k)} ≡ 0 (mod p^{m(k)})`. -/
def Statement : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ p : ℕ, p.Prime → 17 < p → DivByPrimePow (S p k) p (mExp k)

/-- Integer coordinates of `(n - m i)^k`. -/
def gpow (n m : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => ((gpow n m k).1 * n + (gpow n m k).2 * m, (gpow n m k).2 * n - (gpow n m k).1 * m)

lemma gpow_spec (n m : ℤ) (k : ℕ) :
    ((gpow n m k).1 : ℂ) + (gpow n m k).2 * I = ((n : ℂ) - m * I) ^ k := by
  induction k with
  | zero => simp [gpow]
  | succ k ih =>
    rw [pow_succ, ← ih]
    simp only [gpow]
    push_cast
    ring_nf
    rw [I_sq]
    ring

/-- weight: an inverse of `N^k` modulo `p`. -/
def wt (p k : ℕ) (x : ℕ × ℕ) : ℤ := (((x.1 ^ 2 + x.2 ^ 2) ^ (k * (p - 2)) : ℕ) : ℤ)

/-- real part of the reduced sum -/
def Tre (p k : ℕ) (s : Finset (ℕ × ℕ)) : ℤ :=
  ∑ x ∈ s, (gpow x.1 x.2 k).1 * wt p k x

/-- imaginary part of the reduced sum -/
def Tim (p k : ℕ) (s : Finset (ℕ × ℕ)) : ℤ :=
  ∑ x ∈ s, (gpow x.1 x.2 k).2 * wt p k x

lemma key (p k : ℕ) (hp : p.Prime) (s : Finset (ℕ × ℕ))
    (hs : ∀ x ∈ s, ¬ p ∣ x.1 ^ 2 + x.2 ^ 2) :
    ∃ e A B : ℤ, ¬ (p : ℤ) ∣ e ∧
      (e : ℂ) * (∑ x ∈ s, 1 / ((x.2 : ℂ) * I + x.1) ^ k) = A + B * I ∧
      (p : ℤ) ∣ A - e * Tre p k s ∧ (p : ℤ) ∣ B - e * Tim p k s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, 0, 0, ?_, by simp, by simp [Tre], by simp [Tim]⟩
    rw [Int.natCast_dvd]; simp [hp.one_lt.ne']
  | insert x s hx ih =>
    obtain ⟨e, A, B, he, hS, hA, hB⟩ := ih (fun y hy => hs y (Finset.mem_insert_of_mem hy))
    have hN := hs x (Finset.mem_insert_self x s)
    obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = x.1 ^ 2 + x.2 ^ 2 := ⟨_, rfl⟩
    rw [← hNdef] at hN
    set u := (gpow x.1 x.2 k).1
    set v := (gpow x.1 x.2 k).2
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hNk : ¬ (p : ℤ) ∣ ((N : ℤ)) ^ k := by
      intro h
      exact hN (Int.natCast_dvd_natCast.mp (hpz.dvd_of_dvd_pow h))
    -- the complex identity
    have hz : ((x.2 : ℂ) * I + x.1) ^ k * ((u : ℂ) + v * I) = (N : ℂ) ^ k := by
      have := gpow_spec (x.1 : ℤ) (x.2 : ℤ) k
      simp only [u, v]
      push_cast at this ⊢
      rw [this, ← mul_pow, hNdef]
      congr 1
      push_cast
      ring_nf
      rw [I_sq]
      ring
    have hNne : (N : ℂ) ^ k ≠ 0 := by
      apply pow_ne_zero
      intro h0
      apply hN
      have : N = 0 := by exact_mod_cast h0
      rw [this]; exact dvd_zero p
    have hzne : ((x.2 : ℂ) * I + x.1) ^ k ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hz; exact hNne hz.symm
    -- Fermat
    have hferm : (p : ℤ) ∣ (N : ℤ) ^ k * wt p k x - 1 := by
      have hcop : IsCoprime ((N : ℤ)) (p : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        have : Nat.Coprime N p := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hN))
        simpa [Int.gcd_natCast_natCast] using this
      have h1 := Int.ModEq.pow_card_sub_one_eq_one hp hcop
      have h2 : (N : ℤ) ^ k * wt p k x = ((N : ℤ) ^ (p - 1)) ^ k := by
        have hw : wt p k x = (N : ℤ) ^ (k * (p - 2)) := by
          simp [wt, hNdef]
        rw [hw, ← pow_mul, ← pow_add]
        congr 1
        obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
        rw [hq]
        simp only [Nat.add_sub_cancel]
        rw [show q + 2 - 1 = q + 1 by omega]
        ring
      rw [h2]
      have h3 := (h1.pow k)
      rw [one_pow] at h3
      exact (Int.ModEq.dvd h3.symm)
    refine ⟨e * (N : ℤ) ^ k, (N : ℤ) ^ k * A + e * u, (N : ℤ) ^ k * B + e * v, ?_, ?_, ?_, ?_⟩
    · intro h
      rcases hpz.dvd_or_dvd h with h | h
      · exact he h
      · exact hNk h
    · rw [Finset.sum_insert hx]
      push_cast
      have : (1 : ℂ) / ((x.2 : ℂ) * I + x.1) ^ k = ((u : ℂ) + v * I) / (N : ℂ) ^ k := by
        rw [eq_div_iff hNne, ← hz]
        field_simp
      rw [this]
      have hdiv : (N : ℂ) ^ k * (((u : ℂ) + v * I) / (N : ℂ) ^ k) = u + v * I :=
        mul_div_cancel₀ _ hNne
      linear_combination (N : ℂ) ^ k * hS + (e : ℂ) * hdiv
    · have : (N : ℤ) ^ k * A + e * u - e * (N : ℤ) ^ k * Tre p k (insert x s)
          = (N : ℤ) ^ k * (A - e * Tre p k s) - e * u * ((N : ℤ) ^ k * wt p k x - 1) := by
        simp only [Tre, Finset.sum_insert hx, u]; ring
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right hA _) (dvd_mul_of_dvd_right hferm _)
    · have : (N : ℤ) ^ k * B + e * v - e * (N : ℤ) ^ k * Tim p k (insert x s)
          = (N : ℤ) ^ k * (B - e * Tim p k s) - e * v * ((N : ℤ) ^ k * wt p k x - 1) := by
        simp only [Tim, Finset.sum_insert hx, v]; ring
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right hB _) (dvd_mul_of_dvd_right hferm _)

/-- `(n - m i)^k` reduced mod `p`, with natural-number coordinates (for `m ≤ p`). -/
def gpowN (p n m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 => match gpowN p n m k with
    | (a, b) => ((a * n + b * m) % p, (b * n + a * (p - m)) % p)

/-- the weight `N^{k(p-2)}` reduced mod `p` -/
def wN (p k : ℕ) (x : ℕ × ℕ) : ℕ := ((x.1 ^ 2 + x.2 ^ 2) % p) ^ (k * (p - 2)) % p

/-- real part of the reduced sum, computed in `ℕ` -/
def TreN (p k : ℕ) (s : Finset (ℕ × ℕ)) : ℕ := (∑ x ∈ s, (gpowN p x.1 x.2 k).1 * wN p k x) % p

/-- imaginary part of the reduced sum, computed in `ℕ` -/
def TimN (p k : ℕ) (s : Finset (ℕ × ℕ)) : ℕ := (∑ x ∈ s, (gpowN p x.1 x.2 k).2 * wN p k x) % p

lemma gpowN_spec (p n m k : ℕ) (hm : m ≤ p) :
    ((gpow n m k).1 : ZMod p) = ((gpowN p n m k).1 : ZMod p) ∧
    ((gpow n m k).2 : ZMod p) = ((gpowN p n m k).2 : ZMod p) := by
  induction k with
  | zero => simp [gpow, gpowN]
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rcases h : gpowN p n m k with ⟨a, b⟩
    rw [h] at ih1 ih2
    simp only [gpow, gpowN, h]
    push_cast
    rw [ih1, ih2, ZMod.natCast_mod, ZMod.natCast_mod]
    push_cast [Nat.cast_sub hm]
    constructor
    · ring
    · simp only [ZMod.natCast_self]; ring

lemma reduce_re (p k : ℕ) (s : Finset (ℕ × ℕ)) (hs : ∀ x ∈ s, x.2 ≤ p) :
    ((Tre p k s : ℤ) : ZMod p) = ((∑ x ∈ s, (gpowN p x.1 x.2 k).1 * wN p k x : ℕ) : ZMod p) := by
  simp only [Tre]
  push_cast
  apply Finset.sum_congr rfl
  intro x hx
  rw [(gpowN_spec p x.1 x.2 k (hs x hx)).1]
  simp [wt, wN, ZMod.natCast_mod]

lemma reduce_im (p k : ℕ) (s : Finset (ℕ × ℕ)) (hs : ∀ x ∈ s, x.2 ≤ p) :
    ((Tim p k s : ℤ) : ZMod p) = ((∑ x ∈ s, (gpowN p x.1 x.2 k).2 * wN p k x : ℕ) : ZMod p) := by
  simp only [Tim]
  push_cast
  apply Finset.sum_congr rfl
  intro x hx
  rw [(gpowN_spec p x.1 x.2 k (hs x hx)).2]
  simp [wt, wN, ZMod.natCast_mod]

lemma computeN : TreN 19 36 (idx 19) ≠ 0 ∨ TimN 19 36 (idx 19) ≠ 0 := by
  decide +kernel

lemma compute : ¬ ((19 : ℤ) ∣ Tre 19 36 (idx 19) ∧ (19 : ℤ) ∣ Tim 19 36 (idx 19)) := by
  rintro ⟨h1, h2⟩
  have hs : ∀ x ∈ idx 19, x.2 ≤ 19 := by
    intro x hx
    simp only [idx, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    omega
  have e1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 19).mpr (by exact_mod_cast h1)
  have e2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 19).mpr (by exact_mod_cast h2)
  rw [reduce_re 19 36 _ hs] at e1
  rw [reduce_im 19 36 _ hs] at e2
  rcases computeN with h | h
  · apply h
    rw [TreN, ← ZMod.val_natCast, e1, ZMod.val_zero]
  · apply h
    rw [TimN, ← ZMod.val_natCast, e2, ZMod.val_zero]

theorem solution : ¬ Statement := by
  intro h
  obtain ⟨d, a, b, hd, hS⟩ := h 36 (by norm_num) 19 (by norm_num) (by norm_num)
  have hp : Nat.Prime 19 := by norm_num
  obtain ⟨e, A, B, he, hE, hA, hB⟩ :=
    key 19 36 hp (idx 19) (fun x hx => (Finset.mem_filter.mp hx).2)
  have hm : mExp 36 = 1 := by decide
  rw [hm, pow_one] at hS
  have hpz : Prime ((19 : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hp
  -- d (A + B i) = e * 19 * (a + b i)
  have hc : (d : ℂ) * (A + B * I) = (e : ℂ) * ((19 : ℕ) : ℂ) * (a + b * I) := by
    rw [← hE, mul_assoc, ← hS, S]; ring
  have hre := congrArg Complex.re hc
  have him := congrArg Complex.im hc
  simp at hre him
  have hre' : d * A = e * 19 * a := Int.cast_injective (α := ℝ) (by push_cast; linarith)
  have him' : d * B = e * 19 * b := Int.cast_injective (α := ℝ) (by push_cast; linarith)
  have hdA : ((19 : ℕ) : ℤ) ∣ A := by
    have : ((19 : ℕ) : ℤ) ∣ d * A := ⟨e * a, by rw [hre']; push_cast; ring⟩
    rcases hpz.dvd_or_dvd this with h | h
    · exact absurd h hd
    · exact h
  have hdB : ((19 : ℕ) : ℤ) ∣ B := by
    have : ((19 : ℕ) : ℤ) ∣ d * B := ⟨e * b, by rw [him']; push_cast; ring⟩
    rcases hpz.dvd_or_dvd this with h | h
    · exact absurd h hd
    · exact h
  have h1 : ((19 : ℕ) : ℤ) ∣ e * Tre 19 36 (idx 19) := by
    have := dvd_sub hdA hA; simpa using this
  have h2 : ((19 : ℕ) : ℤ) ∣ e * Tim 19 36 (idx 19) := by
    have := dvd_sub hdB hB; simpa using this
  apply compute
  constructor
  · rcases hpz.dvd_or_dvd h1 with h | h
    · exact absurd h he
    · exact_mod_cast h
  · rcases hpz.dvd_or_dvd h2 with h | h
    · exact absurd h he
    · exact_mod_cast h

end Swarm
