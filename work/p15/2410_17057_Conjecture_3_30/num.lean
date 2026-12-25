import Mathlib
namespace Swarm
open PowerSeries

/-- sum over the pushes -/
def H {R : Type*} [AddCommMonoid R] (φ : List ℕ → R) : List ℕ → R
  | [] => 0
  | g :: rest => (∑ j ∈ Finset.range g, φ ((g - j) :: (j + 1) :: rest)) + H φ rest

def f : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | k + 1, l => f k [1 + l.headD 0] + H (f k) l

noncomputable def cy (i : ℕ) (G : ℤ⟦X⟧⟦X⟧) : ℤ⟦X⟧ := PowerSeries.mk fun k => coeff i (coeff k G)

lemma cy_add (i) (G K) : cy i (G + K) = cy i G + cy i K := by ext k; simp [cy]
lemma cy_sub (i) (G K) : cy i (G - K) = cy i G - cy i K := by ext k; simp [cy]
lemma cy_mul (i) (G K) : cy i (G * K) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, cy p.1 G * cy p.2 K := by
  ext k
  simp only [cy, coeff_mk, coeff_mul, map_sum]
  rw [Finset.sum_comm]
lemma cy_X (i) (G) : cy i (X * G) = X * cy i G := by
  ext k
  rcases k with _ | k <;> simp [cy, coeff_succ_X_mul]
lemma cy_y_zero (G) : cy 0 (C X * G) = 0 := by
  ext k; simp [cy]
lemma cy_y_succ (i) (G) : cy (i+1) (C X * G) = cy i G := by
  ext k; simp [cy, coeff_succ_X_mul]
lemma cy_C (i) (s : ℤ⟦X⟧) : cy i (C s) = C (coeff i s) := by
  ext k; simp only [cy, coeff_mk, coeff_C]; split <;> simp
lemma cy_map_zero (s : ℤ⟦X⟧) : cy 0 (PowerSeries.map C s) = s := by
  ext k; simp [cy]
lemma cy_map_succ (i) (s : ℤ⟦X⟧) : cy (i+1) (PowerSeries.map C s) = 0 := by
  ext k; simp only [cy, coeff_mk, coeff_map, coeff_C]; simp

lemma exists_E {S : Type*} [CommRing S] (c : S) : ∃ E : S⟦X⟧, E = C c + X * E ^ 2 := by
  let K : S⟦X⟧ := PowerSeries.map (Nat.castRingHom S) catalanSeries
  have hK : K = 1 + X * K ^ 2 := by
    have := congrArg (PowerSeries.map (Nat.castRingHom S)) catalanSeries_sq_mul_X_add_one
    simp only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X] at this
    change K ^ 2 * X + 1 = K at this
    linear_combination -this
  have h2 := congrArg (PowerSeries.rescale c) hK
  simp only [map_add, map_mul, map_pow, map_one, PowerSeries.rescale_X] at h2
  refine ⟨C c * PowerSeries.rescale c K, ?_⟩
  linear_combination (C c) * h2

lemma exists_G : ∃ (E G : ℤ⟦X⟧⟦X⟧) (S : ℤ⟦X⟧),
    S = PowerSeries.map (Nat.castRingHom ℤ) largeSchroderSeries ∧
    E = C (PowerSeries.mk 1) + X * E ^ 2 ∧
    C X * G - X * G - X * (C X * (E * G)) = C X * C (PowerSeries.mk 1) - X * PowerSeries.map C S := by
  obtain ⟨E, hE⟩ := exists_E (PowerSeries.mk 1 : ℤ⟦X⟧)
  set S : ℤ⟦X⟧ := PowerSeries.map (Nat.castRingHom ℤ) largeSchroderSeries with hS
  have hS1 : S = 1 + X * S + X * S ^ 2 := by
    have := congrArg (PowerSeries.map (Nat.castRingHom ℤ))
      largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq
    simpa only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X, ← hS] using this
  have hT := congrArg (PowerSeries.map (C : ℤ →+* ℤ⟦X⟧)) hS1
  simp only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X] at hT
  set T : ℤ⟦X⟧⟦X⟧ := PowerSeries.map C S
  have hc : (C X : ℤ⟦X⟧⟦X⟧) * C (PowerSeries.mk 1) = C (PowerSeries.mk 1) - 1 := by
    have : (X : ℤ⟦X⟧) * PowerSeries.mk 1 = PowerSeries.mk 1 - 1 := by
      have := PowerSeries.mk_one_mul_one_sub_eq_one ℤ
      linear_combination -this
    rw [← map_mul, this, map_sub, map_one]
  set c : ℤ⟦X⟧⟦X⟧ := C (PowerSeries.mk 1)
  set y : ℤ⟦X⟧⟦X⟧ := C X
  have hD : IsUnit (1 - X - X * T - X * E : ℤ⟦X⟧⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  obtain ⟨Q, hQ⟩ := hD.exists_right_inv
  refine ⟨E, E * (1 + X * Q), S, rfl, hE, ?_⟩
  apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℤ⟦X⟧))
  apply hD.mul_left_cancel
  -- G * D = E * (1 - F - θ)
  have h1 : (1 - X - X * T - X * E) * (E * (1 + X * Q)) = E * (1 - X * T - X * E) := by
    linear_combination E * X * hQ
  have h2 : (y - X - X * y * E) * E = c - 1 - X * E := by
    linear_combination y * hE + hc
  have h3 : X * c = X * E - (X * E) ^ 2 := by linear_combination -X * hE
  calc _ = X * ((y - X - X * y * E) * ((1 - X - X * T - X * E) * (E * (1 + X * Q)))) := by ring
    _ = X * (c - 1 - X * E) * (1 - X * T - X * E) := by rw [h1]; linear_combination X * (1 - X * T - X * E) * h2
    _ = _ := by
      rw [hc]
      linear_combination (X:ℤ⟦X⟧⟦X⟧) * h3 + (X:ℤ⟦X⟧⟦X⟧) * X * hT 

lemma exists_U : ∃ (e U : ℕ → ℤ⟦X⟧), e 0 = 1 ∧
    U 1 = PowerSeries.map (Nat.castRingHom ℤ) largeSchroderSeries ∧
    U 0 = 1 + X * U 1 ∧
    (∀ i, e (i+1) = 1 + X * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, e (p.1+1) * e (p.2+1)) ∧
    (∀ i, U (i+1) - 1 - X * U (i+2) = X * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, U (p.1+1)
      + X * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, e (p.1+1) * (U (p.2+1) - 1 - X * U (p.2+2))) := by
  obtain ⟨E, G, S, hS, hE, hG⟩ := exists_G
  have h0 : cy 0 G = S := by
    have := congrArg (cy 0) hG
    simp only [cy_sub, cy_X, cy_y_zero, cy_map_zero] at this
    apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℤ))
    linear_combination -this
  have hs : ∀ i, cy i G - 1 - X * cy (i+1) G = X * cy i (E * G) := by
    intro i
    have := congrArg (cy (i+1)) hG
    simp only [cy_sub, cy_X, cy_y_succ, cy_map_succ, cy_C] at this
    simp at this
    linear_combination this
  have he : ∀ i, cy i E = 1 + X * cy i (E * E) := by
    intro i
    have := congrArg (cy i) hE
    rw [cy_add, cy_X, cy_C, pow_two] at this
    simpa using this
  have h4 : E * G = G * C (PowerSeries.mk 1) + E * (X * (E * G)) := by
    linear_combination G * hE
  refine ⟨fun n => if n = 0 then 1 else cy (n-1) E,
    fun n => if n = 0 then 1 + X * S else cy (n-1) G, rfl, ?_, ?_, ?_, ?_⟩
  · simp [h0, hS]
  · simp [h0]
  · intro i
    simpa [cy_mul] using he i
  · intro i
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, OfNat.ofNat_ne_zero, ite_false,
      Nat.add_sub_cancel, show ∀ n, n + 2 - 1 = n + 1 from fun n => rfl]
    rw [hs, h4, cy_add, cy_mul, cy_mul, mul_add]
    congr 2
    · apply Finset.sum_congr rfl; intro p _; rw [cy_C]; simp
    · apply Finset.sum_congr rfl; intro p _; rw [cy_X, hs]

lemma f_eq : ∀ k, f k [1] = Nat.largeSchroder k := by
  obtain ⟨e, U, he0, hU1, hU0, he, hU⟩ := exists_U
  let A : ℕ → ℤ⟦X⟧ := fun t => U t - 1 - X * U (t+1)
  let W : List ℕ → ℤ⟦X⟧ := fun l => l.foldr (fun t w => A t + e t * w) 0
  let V : List ℕ → ℤ⟦X⟧ := fun l => 1 + X * U (1 + l.headD 0) + W l
  have hA0 : A 0 = 0 := by simp only [A, hU0]; ring
  have hWc : ∀ t l, W (t :: l) = A t + e t * W l := fun _ _ => rfl
  have hVc : ∀ t l, V (t :: l) = U t + e t * W l := by
    intro t l
    simp only [V, hWc, A, List.headD_cons, add_comm 1 t]; ring
  have key : ∀ l, W l = X * H V l := by
    intro l
    induction l with
    | nil => simp [W, H]
    | cons t rest ih =>
      rcases t with _ | i
      · simp [H, hWc, hA0, he0, ih]
      · have hs : ∑ j ∈ Finset.range (i+1), V ((i + 1 - j) :: (j + 1) :: rest)
            = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
              (U (p.1+1) + e (p.1+1) * (A (p.2+1) + e (p.2+1) * W rest)) := by
          rw [← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          apply Finset.sum_congr rfl
          intro j hj
          have : j ≤ i := by simpa [Nat.lt_succ_iff] using hj
          simp only [Prod.swap, hVc, hWc]
          rw [show i + 1 - j = i - j + 1 by omega]
        rw [H, hs, hWc, mul_add, ← ih]
        have h1 := hU i
        have h2 := he i
        change A (i+1) = X * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, U (p.1+1)
          + X * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, e (p.1+1) * A (p.2+1) at h1
        simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc]
        rw [← Finset.sum_mul, h1]
        linear_combination (W rest) * h2
  have hV : ∀ l, V l = 1 + X * V [1 + l.headD 0] + X * H V l := by
    intro l
    rw [← key, hVc]; simp [V, W]
  have hH : ∀ k l, coeff k (H V l) = H (fun l => coeff k (V l)) l := by
    intro k l
    induction l with
    | nil => simp [H]
    | cons t rest ih => simp [H, ih]
  have hH2 : ∀ k l, ((H (f k) l : ℕ) : ℤ) = H (fun l => (f k l : ℤ)) l := by
    intro k l
    induction l with
    | nil => simp [H]
    | cons t rest ih => simp [H, ih]
  have main : ∀ k l, (f k l : ℤ) = coeff k (V l) := by
    intro k
    induction k with
    | zero => intro l; rw [hV]; simp [f]
    | succ k ih =>
      intro l
      rw [hV, map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, hH, f]
      push_cast
      rw [hH2, ih]
      simp [coeff_one, ih]
  intro k
  have := main k [1]
  rw [hVc] at this
  simp only [W, List.foldr_nil, mul_zero, add_zero, hU1, coeff_map, coeff_largeSchroderSeries] at this
  simp only [Nat.coe_castRingHom, Nat.cast_inj] at this
  exact this
end Swarm
