import Mathlib

namespace Swarm

/-- The Bose–Chowla Sidon set `BoseCh₂(q, 1)` of O'Bryant, arXiv:2308.12406, Definition 1
with `h = 2`, `b = 1`: for a field `K` with `q ^ 2` elements and a generator `θ` of `Kˣ`,
it is the set of `a ∈ ℤ/(q²-1)ℤ` such that `θ ^ a - θ ∈ 𝔽_q`.  The subfield `𝔽_q` of `K`
is described as the set of roots of `X ^ q - X`, i.e. `x ∈ 𝔽_q ↔ x ^ q = x`.
The exponent `a` is represented by `a.val ∈ [0, q² - 1)`, which is harmless because
`θ ^ (q² - 1) = 1`. -/
def boseCh2 (K : Type) [Field K] (q : ℕ) (θ : K) : Set (ZMod (q ^ 2 - 1)) :=
  {a | (θ ^ a.val - θ) ^ q = θ ^ a.val - θ}

/-- Open Question 4 (first part) of K. O'Bryant, "Constructing Thick B_h-sets"
(arXiv:2308.12406): for every prime power `q`, every field `K = 𝔽_{q²}` and every generator
`θ` of its multiplicative group (an element of order `q² - 1`), the set `BoseCh₂(q, 1)` contains
two elements whose difference is relatively prime to `q² - 1`. -/
def Statement : Prop :=
  ∀ (q : ℕ), IsPrimePow q → ∀ (K : Type) [Field K] [Fintype K], Fintype.card K = q ^ 2 →
    ∀ θ : K, orderOf θ = q ^ 2 - 1 →
      ∃ a ∈ boseCh2 K q θ, ∃ b ∈ boseCh2 K q θ, Nat.Coprime (a - b).val (q ^ 2 - 1)

/-- In a field of order `q²` with `q` a prime power, `x ↦ x ^ q` is additive. -/
lemma sub_pow_q {q : ℕ} (hq : IsPrimePow q) {K : Type} [Field K] [Fintype K]
    (hK : Fintype.card K = q ^ 2) (x y : K) : (x - y) ^ q = x ^ q - y ^ q := by
  obtain ⟨p, k, hp, hk, rfl⟩ := hq
  have hp' : p.Prime := hp.nat_prime
  obtain ⟨r, hr⟩ := CharP.exists K
  obtain ⟨n, hrp, hn⟩ := FiniteField.card K r
  have hrdvd : r ∣ p := by
    have : r ∣ (p ^ k) ^ 2 := by
      rw [← hK, hn]; exact dvd_pow_self r (PNat.ne_zero n)
    rw [← pow_mul] at this
    exact hrp.dvd_of_dvd_pow this
  have hrpe : r = p := (Nat.prime_dvd_prime_iff_eq hrp hp').mp hrdvd
  subst hrpe
  have : Fact r.Prime := ⟨hrp⟩
  have := hr
  exact sub_pow_char_pow x y k

theorem solution : Statement := by
  intro q hq K _ _ hK θ hθ
  have hq2 : 2 ≤ q := hq.two_le
  set N := q ^ 2 - 1 with hN
  have hNgt : q < N := by
    have : q * 2 ≤ q * q := Nat.mul_le_mul_left q hq2
    rw [hN, sq]; omega
  have hN1 : 1 < N := by omega
  have : NeZero N := ⟨by omega⟩
  have hθ0 : θ ≠ 0 := by
    intro h
    rw [h] at hθ
    simp at hθ
    omega
  -- `θ ^ (q²) = θ`
  have hpowcard : θ ^ (q ^ 2) = θ := by
    rw [← hK]; exact FiniteField.pow_card θ
  have hθq : θ ^ q ≠ 1 := by
    intro h
    have := orderOf_dvd_of_pow_eq_one h
    rw [hθ] at this
    have := Nat.le_of_dvd (by omega) this
    omega
  -- the element `x = 1 - θ ^ q` is a power of `θ`
  have hx0 : (1 : K) - θ ^ q ≠ 0 := by
    intro h; apply hθq; exact (sub_eq_zero.mp h).symm
  obtain ⟨m, hm⟩ : ∃ m : ℕ, θ ^ m = 1 - θ ^ q := by
    let u : Kˣ := Units.mk0 θ hθ0
    let v : Kˣ := Units.mk0 (1 - θ ^ q) hx0
    have hu : orderOf u = N := by
      rw [← orderOf_units]; exact hθ
    have htop : Subgroup.zpowers u = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, hu, Nat.card_units, Nat.card_eq_fintype_card, hK]
    have hv : v ∈ Subgroup.zpowers u := by rw [htop]; exact Subgroup.mem_top v
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hv
    refine ⟨(k % (N : ℤ)).toNat, ?_⟩
    have h1 : u ^ (((k % (N : ℤ)).toNat : ℕ) : ℤ) = v := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), ← hu, zpow_mod_orderOf, hk]
    have h2 := congrArg Units.val h1
    rw [zpow_natCast, Units.val_pow_eq_pow_val] at h2
    exact h2
  have hmod : ∀ n : ℕ, θ ^ (n % N) = θ ^ n := by
    intro n; rw [← hθ]; exact pow_mod_orderOf θ n
  refine ⟨(m : ZMod N) + 1, ?_, (m : ZMod N), ?_, ?_⟩
  · -- `θ ^ (m+1) - θ = -θ ^ (q+1) ∈ 𝔽_q`
    show (θ ^ ((m : ZMod N) + 1).val - θ) ^ q = θ ^ ((m : ZMod N) + 1).val - θ
    have hval : θ ^ ((m : ZMod N) + 1).val = θ ^ (m + 1) := by
      rw [ZMod.val_add, ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hN1, hmod,
        ← hmod (m % N + 1), ← hmod (m + 1), Nat.mod_add_mod]
    rw [hval, pow_succ, hm]
    have e : (1 - θ ^ q) * θ - θ = 0 - θ ^ q * θ := by ring
    rw [e, sub_pow_q hq hK, zero_pow (by omega), mul_pow, ← pow_mul, ← sq, hpowcard, mul_comm]
  · show (θ ^ (m : ZMod N).val - θ) ^ q = θ ^ (m : ZMod N).val - θ
    rw [ZMod.val_natCast, hmod, hm]
    have e : (1 : K) - θ ^ q - θ = (1 - θ ^ q) - θ := rfl
    rw [sub_pow_q hq hK, sub_pow_q hq hK, one_pow, ← pow_mul, ← sq, hpowcard]
    ring
  · rw [add_sub_cancel_left, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hN1]
    exact Nat.coprime_one_left N

end Swarm
