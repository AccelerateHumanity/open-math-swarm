import Mathlib

namespace Swarm

open Polynomial Matrix

/-- The `q`-integer `[c]_q = 1 + q + ... + q^(c-1)`, as a polynomial in `q = X`. -/
noncomputable def qInt (c : ℕ) : ℤ[X] := ∑ i ∈ Finset.range c, X ^ i

/-- The matrix `M_q^-(c) = ([c]_q, -q^(c-1); 1, 0)` of the paper (formula (2.4)). -/
noncomputable def Mq (c : ℕ) : Matrix (Fin 2) (Fin 2) ℤ[X] :=
  !![qInt c, -X ^ (c - 1); 1, 0]

/-- The partial quotients `c_1, ..., c_l` of the negative (Hirzebruch-Jung) continued fraction
`r/s = c_1 - 1/(c_2 - 1/(... - 1/c_l))`: take `c_1 = ⌈r/s⌉ = (r+s-1)/s` and continue with
`s/(c_1 s - r)`. See `hj_spec` for the proof that, for `r/s > 1`, this list is the unique
expansion with all `c_i ≥ 2`. -/
def hj (r s : ℕ) : List ℕ :=
  if h : s = 0 then [] else
    ((r + s - 1) / s) :: hj s ((r + s - 1) / s * s - r)
termination_by s
decreasing_by
  have := Nat.div_mul_le_self (r + s - 1) s
  omega

/-- The value `c_1 - 1/(c_2 - 1/(... - 1/c_l))` of a negative continued fraction
(the empty list has value `0`, and `1/0 = 0`, so that `[c]` has value `c`). -/
def hjValue : List ℕ → ℚ
  | [] => 0
  | c :: l => (c : ℚ) - 1 / hjValue l

/-- The product `M_q^-(c_1) ⋯ M_q^-(c_l)`. -/
noncomputable def hjMat (l : List ℕ) : Matrix (Fin 2) (Fin 2) ℤ[X] := (l.map Mq).prod

/-- The denominator polynomial `S_α(q)` of the `q`-deformation of a positive rational `α`.
For `α > 1` it is the lower entry of the first column of `M_q^-(c_1, ..., c_l)`, where
`α = [[c_1, ..., c_l]]` is the negative continued fraction with all `c_i ≥ 2`
(Proposition 2.2 of the paper). For `0 < α ≤ 1` it is defined by `S_α = S_{α+1}`
(formulas (2.7), (2.8) of the paper); note `α + 1 = (num + den)/den`. -/
noncomputable def qDen (α : ℚ) : ℤ[X] :=
  if 1 < α then hjMat (hj α.num.toNat α.den) 1 0
  else hjMat (hj (α.num.toNat + α.den) α.den) 1 0

/-- **Arithmetic conjecture** on `q`-deformed rational numbers (Kogiso, Miyamoto, Ren, Wakui,
Yanagawa, "Arithmetic on q-deformed rational numbers", arXiv:2403.08446, Conjecture 1.2).
Let `p` be an odd prime. For positive integers `a, b` coprime to `p`,
`S_{a/p}(q) = S_{b/p}(q)` if and only if `ab ≡ -1 (mod p)` or `a ≡ b (mod p)`. -/
def Statement : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime p → b.Coprime p →
    (qDen ((a : ℚ) / p) = qDen ((b : ℚ) / p) ↔
      ((a : ℤ) * b ≡ -1 [ZMOD p] ∨ (a : ℤ) ≡ b [ZMOD p]))

/-! ### The definition agrees with the paper: existence and uniqueness of the expansion -/

lemma hj_zero (r : ℕ) : hj r 0 = [] := by rw [hj]; simp

lemma hj_pos (r s c : ℕ) (hs : 0 < s) (h1 : r ≤ c * s) (h2 : c * s < r + s) :
    hj r s = c :: hj s (c * s - r) := by
  have hc : (r + s - 1) / s = c := by
    rw [Nat.div_eq_iff hs]
    constructor <;> omega
  rw [hj, dif_neg hs.ne', hc]

lemma hjValue_gt (l : List ℕ) (hl : l ≠ []) (h : ∀ c ∈ l, 2 ≤ c) : 1 < hjValue l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons c l ih =>
    have hc : (2 : ℚ) ≤ c := by exact_mod_cast h c (by simp)
    by_cases h0 : l = []
    · subst h0; simp [hjValue]; linarith
    · have := ih h0 (fun x hx => h x (by simp [hx]))
      have h3 : 1 / hjValue l < 1 := by rw [div_lt_one (by linarith)]; exact this
      simp only [hjValue]; linarith

/-- For `r/s > 1` the list `hj r s` has all entries `≥ 2` and value `r/s`, and it is the only
such list. -/
theorem hj_spec (r s : ℕ) (hs : 0 < s) (h : s < r) :
    ((∀ c ∈ hj r s, 2 ≤ c) ∧ hjValue (hj r s) = (r : ℚ) / s) ∧
    ∀ l : List ℕ, (∀ c ∈ l, 2 ≤ c) → hjValue l = (r : ℚ) / s → l = hj r s := by
  induction s using Nat.strong_induction_on generalizing r with
  | _ s ih =>
  obtain ⟨c, h1, h2⟩ : ∃ c, r ≤ c * s ∧ c * s < r + s := by
    refine ⟨(r + s - 1) / s, ?_, ?_⟩
    · have := Nat.lt_div_mul_add (a := r + s - 1) hs
      omega
    · have := Nat.div_mul_le_self (r + s - 1) s
      omega
  have hc2 : 2 ≤ c := by
    by_contra hh
    have : c * s ≤ 1 * s := Nat.mul_le_mul_right _ (by omega)
    omega
  have hsQ : (0 : ℚ) < s := by exact_mod_cast hs
  have hcast : ((c * s - r : ℕ) : ℚ) = c * s - r := by push_cast [Nat.cast_sub h1]; ring
  rw [hj_pos r s c hs h1 h2]
  have h1Q : (r : ℚ) ≤ c * s := by exact_mod_cast h1
  have h2Q : (c : ℚ) * s < r + s := by exact_mod_cast h2
  have huniq : ∀ (d : ℕ) (l : List ℕ), (∀ x ∈ d :: l, 2 ≤ x) →
      hjValue (d :: l) = (r : ℚ) / s → d = c := by
    intro d l hl hv
    have hb : 0 ≤ 1 / hjValue l ∧ 1 / hjValue l < 1 := by
      by_cases h0 : l = []
      · subst h0; simp [hjValue]
      · have := hjValue_gt l h0 (fun x hx => hl x (by simp [hx]))
        exact ⟨by positivity, by rw [div_lt_one (by linarith)]; exact this⟩
    simp only [hjValue] at hv
    have e : (d : ℚ) * s - (1 / hjValue l) * s = r := by
      have : ((d : ℚ) - 1 / hjValue l) * s = r := by rw [hv]; field_simp
      linarith
    have b1 : (d : ℚ) * s < (c + 1) * s := by nlinarith [mul_lt_mul_of_pos_right hb.2 hsQ]
    have b2 : (c : ℚ) * s < (d + 1) * s := by nlinarith [mul_nonneg hb.1 hsQ.le]
    have b1' := lt_of_mul_lt_mul_right b1 hsQ.le
    have b2' := lt_of_mul_lt_mul_right b2 hsQ.le
    have b3 : d < c + 1 := by exact_mod_cast b1'
    have b4 : c < d + 1 := by exact_mod_cast b2'
    omega
  have hrpos : (0 : ℚ) < (r : ℚ) / s := by
    have : (0 : ℚ) < r := by exact_mod_cast (by omega : 0 < r)
    positivity
  rcases Nat.eq_zero_or_pos (c * s - r) with h0 | h0
  · rw [h0, hj_zero]
    have hr : (r : ℚ) = c * s := by rw [h0] at hcast; push_cast at hcast; linarith
    refine ⟨⟨by simpa using hc2, ?_⟩, ?_⟩
    · simp only [hjValue]; rw [hr]; field_simp; simp
    · intro l hl hv
      rcases l with _ | ⟨d, l⟩
      · simp only [hjValue] at hv; linarith
      · have hd := huniq d l hl hv
        subst hd
        by_cases hl0 : l = []
        · rw [hl0]
        · exfalso
          have := hjValue_gt l hl0 (fun x hx => hl x (by simp [hx]))
          have h3 : 0 < 1 / hjValue l := by positivity
          simp only [hjValue] at hv
          rw [hr, mul_div_assoc, div_self hsQ.ne'] at hv
          linarith
  · obtain ⟨⟨i1, i2⟩, i3⟩ := ih (c * s - r) (by omega) s h0 (by omega)
    have h0Q : (0 : ℚ) < c * s - r := by rw [← hcast]; exact_mod_cast h0
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hc2
      · exact i1 x hx
    · simp only [hjValue]; rw [i2, hcast]; field_simp; ring
    · intro l hl hv
      rcases l with _ | ⟨d, l⟩
      · simp only [hjValue] at hv; linarith
      · have hd := huniq d l hl hv
        subst hd
        congr 1
        refine i3 l (fun x hx => hl x (by simp [hx])) ?_
        simp only [hjValue] at hv
        rw [hcast]
        have e : 1 / hjValue l = ((d : ℚ) * s - r) / s := by
          rw [sub_div, mul_div_assoc, div_self hsQ.ne']; linarith
        rw [← one_div_one_div (hjValue l), e, one_div_div]

/-! ### Recursions for numerator and denominator polynomials -/

/-- numerator polynomial of `r/s` -/
noncomputable def RR (r s : ℕ) : ℤ[X] := hjMat (hj r s) 0 0
/-- denominator polynomial of `r/s` -/
noncomputable def SS (r s : ℕ) : ℤ[X] := hjMat (hj r s) 1 0

lemma step (r s c : ℕ) (hs : 0 < s) (h1 : r ≤ c * s) (h2 : c * s < r + s) :
    RR r s = qInt c * RR s (c * s - r) - X ^ (c - 1) * SS s (c * s - r) ∧
    SS r s = RR s (c * s - r) := by
  unfold RR SS
  rw [hj_pos r s c hs h1 h2]
  simp [hjMat, Mq, Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma exists_c (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    ∃ c, r ≤ (c + 1) * s ∧ (c + 1) * s < r + s := by
  refine ⟨(r - 1) / s, ?_, ?_⟩
  · have := Nat.lt_div_mul_add (a := r - 1) hs
    rw [add_mul]; omega
  · have := Nat.div_mul_le_self (r - 1) s
    rw [add_mul]; omega

lemma qInt_succ (c : ℕ) : qInt (c + 1) = X * qInt c + 1 := by
  unfold qInt
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ']

lemma stepR (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    RR (r + s) s = X * RR r s + SS r s ∧ SS (r + s) s = SS r s := by
  obtain ⟨c, h1, h2⟩ := exists_c r s hr hs
  obtain ⟨a1, a2⟩ := step r s (c + 1) hs h1 h2
  obtain ⟨b1, b2⟩ := step (r + s) s (c + 2) hs (by nlinarith) (by nlinarith)
  have e : (c + 2) * s - (r + s) = (c + 1) * s - r := by
    have : (c + 2) * s = (c + 1) * s + s := by ring
    omega
  rw [e] at b1 b2
  refine ⟨?_, by rw [b2, a2]⟩
  rw [b1, a1, a2, qInt_succ (c + 1)]
  simp only [show c + 2 - 1 = c + 1 by omega, show c + 1 - 1 = c by omega]
  ring

lemma stepL (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    RR r (r + s) = X * RR r s ∧ SS r (r + s) = X * RR r s + SS r s := by
  obtain ⟨a1, a2⟩ := step r (r + s) 1 (by omega) (by omega) (by omega)
  have e : 1 * (r + s) - r = s := by omega
  rw [e] at a1 a2
  obtain ⟨b1, b2⟩ := stepR r s hr hs
  rw [a1, a2, b1, b2]
  simp [qInt]

lemma base : RR 1 1 = 1 ∧ SS 1 1 = 1 := by
  obtain ⟨a1, a2⟩ := step 1 1 1 (by omega) (by omega) (by omega)
  simp only [show 1 * 1 - 1 = 0 by omega] at a1 a2
  rw [a1, a2]
  simp [RR, SS, hj_zero, hjMat, qInt]

lemma pair_induction (P : ℕ → ℕ → Prop) (h1 : P 1 1)
    (hR : ∀ r s, 0 < r → 0 < s → P r s → P (r + s) s)
    (hL : ∀ r s, 0 < r → 0 < s → P r s → P r (r + s)) :
    ∀ r s, 0 < r → 0 < s → r.Coprime s → P r s := by
  suffices H : ∀ n r s, r + s = n → 0 < r → 0 < s → r.Coprime s → P r s from
    fun r s => H _ r s rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro r s hn hr hs hc
  rcases lt_trichotomy r s with h | h | h
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
    have := hL r (t + 1) hr (by omega)
      (ih (r + (t + 1)) (by omega) r (t + 1) rfl hr (by omega)
        (by simpa [add_assoc] using hc))
    simpa [add_assoc] using this
  · subst h
    have : r = 1 := by simpa using hc
    subst this; exact h1
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
    have hc' : (t + 1).Coprime s := by
      have : s + t + 1 = (t + 1) + s := by ring
      rw [this] at hc
      simpa using hc
    have := hR (t + 1) s (by omega) hs (ih (t + 1 + s) (by omega) (t + 1) s rfl (by omega) hs hc')
    rwa [show t + 1 + s = s + t + 1 by ring] at this

/-! ### Necessity: the derivative at `q = 1` -/

lemma deriv_formula : ∀ r s : ℕ, 0 < r → 0 < s → r.Coprime s →
    (RR r s).eval 1 = r ∧ (SS r s).eval 1 = s ∧ ∃ E u v : ℤ, u * s - r * v = 1 ∧
      2 * (derivative (RR r s)).eval 1 = E * r + s - u ∧
      2 * (derivative (SS r s)).eval 1 = (E + 1) * s - r - v := by
  apply pair_induction
  · obtain ⟨h1, h2⟩ := base
    refine ⟨by simp [h1], by simp [h2], 0, 1, 0, by simp, by simp [h1], by simp [h2]⟩
  · rintro r s hr hs ⟨e1, e2, E, u, v, hd, d1, d2⟩
    obtain ⟨h1, h2⟩ := stepR r s hr hs
    rw [h1, h2]
    refine ⟨by simp [e1, e2], e2, E + 1, u + v, v, by push_cast; linarith, ?_, ?_⟩
    · simp [e1]; linarith
    · push_cast; linarith
  · rintro r s hr hs ⟨e1, e2, E, u, v, hd, d1, d2⟩
    obtain ⟨h1, h2⟩ := stepL r s hr hs
    rw [h1, h2]
    refine ⟨by simp [e1], by simp [e1, e2], E + 1, u, u + v, by push_cast; linarith, ?_, ?_⟩
    · simp [e1]; linarith
    · simp [e1]; linarith

/-- Key congruence: `r * 2 S'_{r/s}(1) ≡ 1 - r^2 (mod s)`. -/
lemma key (r s : ℕ) (hr : 0 < r) (hs : 0 < s) (hc : r.Coprime s) :
    (s : ℤ) ∣ r * (2 * (derivative (SS r s)).eval 1) - (1 - r ^ 2) := by
  obtain ⟨-, -, E, u, v, hd, -, d2⟩ := deriv_formula r s hr hs hc
  refine ⟨r * (E + 1) - u, ?_⟩
  rw [d2]; linear_combination hd

/-- For every modulus `s`, equality of denominators forces `s ∣ (a - b)(ab + 1)`. -/
theorem necessity (a b s : ℕ) (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (hca : a.Coprime s)
    (hcb : b.Coprime s) (h : SS a s = SS b s) :
    (s : ℤ) ∣ ((a : ℤ) - b) * (a * b + 1) := by
  obtain ⟨x, hx⟩ := key a s ha hs hca
  obtain ⟨y, hy⟩ := key b s hb hs hcb
  rw [h] at hx
  refine ⟨a * y - b * x, ?_⟩
  linear_combination (a : ℤ) * hy - (b : ℤ) * hx

/-! ### Sufficiency: words in two matrices and transposition -/

/-- `q`-deformed elementary matrices -/
noncomputable def G : Bool → Matrix (Fin 2) (Fin 2) ℤ[X]
  | true => !![X, 1; 0, 1]
  | false => !![X, 0; X, 1]

/-- product of a word -/
noncomputable def W (w : List Bool) : Matrix (Fin 2) (Fin 2) ℤ[X] := (w.map G).prod

lemma W_cons (g : Bool) (w : List Bool) : W (g :: w) = G g * W w := by simp [W]

lemma exists_word : ∀ r s : ℕ, 0 < r → 0 < s → r.Coprime s →
    ∃ w, W w 0 1 = RR r s ∧ W w 1 1 = SS r s := by
  apply pair_induction
  · obtain ⟨h1, h2⟩ := base
    exact ⟨[true], by simp [W, G, h1], by simp [W, G, h2]⟩
  · rintro r s hr hs ⟨w, e1, e2⟩
    obtain ⟨h1, h2⟩ := stepR r s hr hs
    refine ⟨true :: w, ?_, ?_⟩ <;>
      simp [W_cons, G, Matrix.mul_apply, Fin.sum_univ_two, e1, e2, h1, h2]
  · rintro r s hr hs ⟨w, e1, e2⟩
    obtain ⟨h1, h2⟩ := stepL r s hr hs
    refine ⟨false :: w, ?_, ?_⟩ <;>
      simp [W_cons, G, Matrix.mul_apply, Fin.sum_univ_two, e1, e2, h1, h2]

lemma word_col (w : List Bool) : ∃ r s : ℕ, 0 < s ∧
    (W w 0 1).eval 1 = r ∧ (W w 1 1).eval 1 = s ∧
    ((r = 0 ∧ W w 0 1 = 0 ∧ W w 1 1 = 1 ∧ s = 1) ∨
      (0 < r ∧ W w 0 1 = RR r s ∧ W w 1 1 = SS r s)) := by
  induction w with
  | nil => exact ⟨0, 1, by simp [W]⟩
  | cons g w ih =>
    obtain ⟨r, s, hs, e1, e2, h⟩ := ih
    rcases h with ⟨rfl, h1, h2, rfl⟩ | ⟨hr, h1, h2⟩
    · obtain ⟨b1, b2⟩ := base
      cases g
      · exact ⟨0, 1, by simp [W_cons, G, Matrix.mul_apply, Fin.sum_univ_two, h1, h2]⟩
      · exact ⟨1, 1, by simp [W_cons, G, Matrix.mul_apply, Fin.sum_univ_two, h1, h2, b1, b2]⟩
    · cases g
      · obtain ⟨c1, c2⟩ := stepL r s hr hs
        refine ⟨r, r + s, by omega, ?_, ?_, Or.inr ⟨hr, ?_, ?_⟩⟩
        · simp [W_cons, G, Matrix.mul_apply, Fin.sum_univ_two, e1]
        · simp [W_cons, G, Matrix.mul_apply, Fin.sum_univ_two, e1, e2]
        · simp [W_cons, G, Matrix.mul_apply, Fin.sum_univ_two, h1, c1]
        · simp [W_cons, G, Matrix.mul_apply, Fin.sum_univ_two, h1, h2, c2]
      · obtain ⟨c1, c2⟩ := stepR r s hr hs
        refine ⟨r + s, s, hs, ?_, ?_, Or.inr ⟨by omega, ?_, ?_⟩⟩
        · simp [W_cons, G, Matrix.mul_apply, Fin.sum_univ_two, e1, e2]
        · simp [W_cons, G, Matrix.mul_apply, Fin.sum_univ_two, e2]
        · simp [W_cons, G, Matrix.mul_apply, Fin.sum_univ_two, h1, h2, c1]
        · simp [W_cons, G, Matrix.mul_apply, Fin.sum_univ_two, h2, c2]

lemma word_det (w : List Bool) :
    (W w 0 0).eval 1 * (W w 1 1).eval 1 - (W w 0 1).eval 1 * (W w 1 0).eval 1 = 1 := by
  induction w with
  | nil => simp [W]
  | cons g w ih =>
    cases g <;> simp [W_cons, G, Matrix.mul_apply, Fin.sum_univ_two] <;> linear_combination ih

/-- reverse a word and exchange the letters -/
def dual (w : List Bool) : List Bool := (w.map (!·)).reverse

/-- the diagonal matrix `diag(1, q)` -/
noncomputable def DD : Matrix (Fin 2) (Fin 2) ℤ[X] := !![1, 0; 0, X]

lemma G_dual (g : Bool) : G (!g) * DD = DD * (G g)ᵀ := by
  cases g <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [G, DD, Matrix.mul_apply, Fin.sum_univ_two]

lemma W_dual (w : List Bool) : W (dual w) * DD = DD * (W w)ᵀ := by
  induction w with
  | nil => simp [W, dual]
  | cons g w ih =>
    have e : W (dual (g :: w)) = W (dual w) * G (!g) := by simp [W, dual]
    rw [e, Matrix.mul_assoc, G_dual, ← Matrix.mul_assoc, ih, W_cons, Matrix.transpose_mul,
      Matrix.mul_assoc]

lemma SS_add_mul (r s k : ℕ) (hr : 0 < r) (hs : 0 < s) : SS (r + k * s) s = SS r s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show r + (k + 1) * s = (r + k * s) + s by ring, (stepR _ s (by omega) hs).2, ih]

lemma SS_congr (a b s : ℕ) (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (h : (a : ℤ) ≡ b [ZMOD s]) : SS a s = SS b s := by
  wlog hab : a ≤ b generalizing a b
  · exact (this b a hb ha h.symm (by omega)).symm
  have h' : a ≡ b [MOD s] := (Int.natCast_modEq_iff).1 h
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hab).1 h'
  have : b = a + k * s := by rw [mul_comm k s, ← hk]; omega
  rw [this, SS_add_mul a s k ha hs]

theorem sufficiency (a b s : ℕ) (ha : 0 < a) (hb : 0 < b) (hs : 1 < s) (hca : a.Coprime s)
    (h : (a : ℤ) * b ≡ -1 [ZMOD s]) : SS a s = SS b s := by
  obtain ⟨w, e1, e2⟩ := exists_word a s ha (by omega) hca
  obtain ⟨E1, E2, -⟩ := deriv_formula a s ha (by omega) hca
  have hD := W_dual w
  have h11 : W (dual w) 1 1 = W w 1 1 := by
    have := congrFun (congrFun hD 1) 1
    simp [DD, Matrix.mul_apply, Fin.sum_univ_two] at this
    have h2 : X * W (dual w) 1 1 = X * W w 1 1 := by rw [← this]; ring
    exact mul_left_cancel₀ X_ne_zero h2
  have h01 : W (dual w) 0 1 * X = W w 1 0 := by
    have := congrFun (congrFun hD 0) 1
    simpa [DD, Matrix.mul_apply, Fin.sum_univ_two] using this
  obtain ⟨r, t, ht, f1, f2, hh⟩ := word_col (dual w)
  have hts : t = s := by
    rw [h11, e2, E2] at f2; exact_mod_cast f2.symm
  subst hts
  rcases hh with ⟨-, -, -, h1⟩ | ⟨hr, -, h2⟩
  · omega
  · have hdet := word_det w
    rw [e1, e2, E1, E2, ← h01] at hdet
    simp only [eval_mul, eval_X, mul_one, f1] at hdet
    rw [← e2, ← h11, h2]
    apply SS_congr r b t hr hb (by omega)
    obtain ⟨m, hm⟩ := (Int.modEq_iff_dvd).1 h
    rw [Int.modEq_iff_dvd]
    -- `a r ≡ -1`, `a b ≡ -1`, so `r ≡ b`
    refine ⟨r * m * (-1) * (-1) - b * (W w 0 0).eval 1 * (-1) * (-1) + 0, ?_⟩
    linear_combination (-(r : ℤ)) * (-hm) + (b : ℤ) * (-hdet)

/-! ### The conjecture -/

lemma qDen_eq (a p : ℕ) (ha : 0 < a) (hp : 0 < p) (hc : a.Coprime p) :
    qDen ((a : ℚ) / p) = SS a p := by
  have hn : ((a : ℚ) / p).num = a := by
    have := Rat.num_div_eq_of_coprime (a := (a : ℤ)) (b := (p : ℤ)) (by exact_mod_cast hp)
      (by simpa using hc)
    simpa using this
  have hd : ((a : ℚ) / p).den = p := by
    have := Rat.den_div_eq_of_coprime (a := (a : ℤ)) (b := (p : ℤ)) (by exact_mod_cast hp)
      (by simpa using hc)
    exact_mod_cast this
  unfold qDen
  rw [hn, hd, Int.toNat_natCast]
  split_ifs
  · rfl
  · exact (stepR a p ha hp).2

/-- The arithmetic conjecture holds. -/
theorem solution : Statement := by
  intro p hp _ a b ha hb hca hcb
  rw [qDen_eq a p ha hp.pos hca, qDen_eq b p hb hp.pos hcb]
  constructor
  · intro h
    have h1 := necessity a b p ha hb hp.pos hca hcb h
    rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd h1 with h2 | h2
    · right; exact ((Int.modEq_iff_dvd).2 h2).symm
    · left
      refine ((Int.modEq_iff_dvd).2 ?_).symm
      simpa using h2
  · rintro (h | h)
    · exact sufficiency a b p ha hb hp.one_lt hca h
    · exact SS_congr a b p ha hb hp.pos h

end Swarm
