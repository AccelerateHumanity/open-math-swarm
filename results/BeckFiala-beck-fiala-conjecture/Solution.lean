import FormalConjectures.Wikipedia.BeckFialaConjecture

set_option linter.style.copyright.formalConjectures false
set_option linter.style.moduleDocstring false

/-!
# The Beck–Fiala conjecture holds with constant `66`

This file proves `BeckFiala.beck_fiala_conjecture`: every set system of degree at most `t` has a
colouring in which every set has imbalance at most `66 * √t`.

The mathematics is due to S. Guo, E. X. Fang and J. Lu ("Vector balancing via directional total
variation", arXiv:2609.11189), who proved the Komlós conjecture in September 2026, and to
S. R. Karingula and S. Lovett ("An elementary proof of the Komlós conjecture", arXiv:2609.20979),
whose splitting argument is used here. The version below is specialised to set systems, which makes
everything discrete: all distributions are finitely supported on `ℤ^m`, and the one-dimensional
weights are `sin (π k / L)`, whose autocorrelation at distance `1` is exactly `cos (π / L)`.

* Part 1 is the convex-geometric step: a convex combination of split states pulls back to a convex
  combination of the original states, displaced by `± e / 3`.
* Part 2 defines the splitting operator and computes its mass and mean.
* Part 3 is the induction on the number of vectors.
* Part 4 constructs a distribution on the cube `{0, …, L}^m` which is nearly invariant under
  translation by vectors in `{0, 1}^m` with at most `t` ones, where `L ≤ 11 √t`.
* Part 5 puts everything together.
-/

namespace Swarm

open Function

/- ## Part 1. Convexity -/

/-- Pairs `(y, b)` such that the segment `y + [a - b, a + b] • e` has both ends in `K` for some
`a` with `|a| ≤ 1 - b`. -/
def Good {E : Type} [AddCommGroup E] [Module ℝ E] (K : Set E) (e : E) : Set (E × ℝ) :=
  {q | ∃ a : ℝ, |a| ≤ 1 - q.2 ∧ q.1 + (a + q.2) • e ∈ K ∧ q.1 + (a - q.2) • e ∈ K}

lemma good_convex {E : Type} [AddCommGroup E] [Module ℝ E] {K : Set E} (hK : Convex ℝ K) (e : E) :
    Convex ℝ (Good K e) := by
  rintro ⟨x₁, b₁⟩ ⟨a₁, ha₁, hu₁, hl₁⟩ ⟨x₂, b₂⟩ ⟨a₂, ha₂, hu₂, hl₂⟩ s t hs ht hst
  replace ha₁ : |a₁| ≤ 1 - b₁ := ha₁
  replace ha₂ : |a₂| ≤ 1 - b₂ := ha₂
  show (s • x₁ + t • x₂, s * b₁ + t * b₂) ∈ Good K e
  refine ⟨s * a₁ + t * a₂, ?_, ?_, ?_⟩
  · show |s * a₁ + t * a₂| ≤ 1 - (s * b₁ + t * b₂)
    have h1 : |s * a₁ + t * a₂| ≤ s * |a₁| + t * |a₂| := by
      calc |s * a₁ + t * a₂| ≤ |s * a₁| + |t * a₂| := abs_add_le _ _
        _ = s * |a₁| + t * |a₂| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
    have h2 : s * |a₁| ≤ s * (1 - b₁) := mul_le_mul_of_nonneg_left ha₁ hs
    have h3 : t * |a₂| ≤ t * (1 - b₂) := mul_le_mul_of_nonneg_left ha₂ ht
    nlinarith [h1, h2, h3, hst]
  · show s • x₁ + t • x₂ + (s * a₁ + t * a₂ + (s * b₁ + t * b₂)) • e ∈ K
    have h := hK hu₁ hu₂ hs ht hst
    have e1 : s • x₁ + t • x₂ + (s * a₁ + t * a₂ + (s * b₁ + t * b₂)) • e =
        s • (x₁ + (a₁ + b₁) • e) + t • (x₂ + (a₂ + b₂) • e) := by module
    rw [e1]
    exact h
  · show s • x₁ + t • x₂ + (s * a₁ + t * a₂ - (s * b₁ + t * b₂)) • e ∈ K
    have h := hK hl₁ hl₂ hs ht hst
    have e1 : s • x₁ + t • x₂ + (s * a₁ + t * a₂ - (s * b₁ + t * b₂)) • e =
        s • (x₁ + (a₁ - b₁) • e) + t • (x₂ + (a₂ - b₂) • e) := by module
    rw [e1]
    exact h

lemma mem_of_eq {E : Type} {K : Set E} {x y : E} (h : y ∈ K) (hxy : x = y) : x ∈ K := by
  rw [hxy]; exact h

/-- If `(p, β)` is a convex combination of points `(y, 0)` with `y - e ∈ K` or `y + e ∈ K`, and of
points `(y, 1)` with both `y - e ∈ K` and `y + e ∈ K`, and if `β ≥ 1 / 3`, then `p + e / 3 ∈ K` or
`p - e / 3 ∈ K`. -/
lemma exists_sign {E : Type} [AddCommGroup E] [Module ℝ E] {K : Set E} (hK : Convex ℝ K)
    {S : Set (E × ℝ)} {e : E}
    (hS : ∀ q ∈ S, (q.2 = 0 ∧ (q.1 - e ∈ K ∨ q.1 + e ∈ K)) ∨
      (q.2 = 1 ∧ q.1 - e ∈ K ∧ q.1 + e ∈ K))
    {p : E} {β : ℝ} (hp : (p, β) ∈ convexHull ℝ S) (hβ : 1 / 3 ≤ β) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ p + (ε / 3) • e ∈ K := by
  have hsub : S ⊆ Good K e := by
    intro q hq
    rcases hS q hq with ⟨h0, h | h⟩ | ⟨h1, h, h'⟩
    · refine ⟨-1, ?_, ?_, ?_⟩
      · rw [h0]; norm_num
      · exact mem_of_eq h (by rw [h0]; module)
      · exact mem_of_eq h (by rw [h0]; module)
    · refine ⟨1, ?_, ?_, ?_⟩
      · rw [h0]; norm_num
      · exact mem_of_eq h (by rw [h0]; module)
      · exact mem_of_eq h (by rw [h0]; module)
    · refine ⟨0, ?_, ?_, ?_⟩
      · rw [h1]; norm_num
      · exact mem_of_eq h' (by rw [h1]; module)
      · exact mem_of_eq h (by rw [h1]; module)
  obtain ⟨a, ha, hu, hl⟩ := convexHull_min hsub (good_convex hK e) hp
  replace ha : |a| ≤ 1 - β := ha
  replace hu : p + (a + β) • e ∈ K := hu
  replace hl : p + (a - β) • e ∈ K := hl
  have hI : Convex ℝ {r : ℝ | p + r • e ∈ K} := by
    intro x hx y hy s t hs ht hst
    have h := hK hx hy hs ht hst
    show p + (s * x + t * y) • e ∈ K
    refine mem_of_eq h ?_
    have h1 : p = s • p + t • p := by rw [← add_smul, hst, one_smul]
    calc p + (s * x + t * y) • e = (s • p + t • p) + (s * x + t * y) • e := by rw [← h1]
      _ = s • (p + x • e) + t • (p + y • e) := by module
  have hmem : ∀ r : ℝ, a - β ≤ r → r ≤ a + β → p + r • e ∈ K := fun r h1 h2 =>
    hI.ordConnected.out hl hu ⟨h1, h2⟩
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  rcases le_total 0 a with h | h
  · exact ⟨1, Or.inl rfl, hmem _ (by linarith) (by linarith)⟩
  · exact ⟨-1, Or.inr rfl, hmem _ (by linarith) (by linarith)⟩

/- ## Part 2. The splitting operator -/

/-- Splitting along `τ`: the state `(x, false)` gets half of the larger, and the state `(x, true)`
half of the smaller of the two masses `P x` and `P (τ x)`. -/
noncomputable def splitP {X : Type} (τ : X → X) (P : X → ℝ) : X × Bool → ℝ
  | (x, true) => min (P x) (P (τ x)) / 2
  | (x, false) => max (P x) (P (τ x)) / 2

lemma splitP_add {X : Type} (τ : X → X) (P : X → ℝ) (x : X) :
    splitP τ P (x, false) + splitP τ P (x, true) = (P x + P (τ x)) / 2 := by
  show max (P x) (P (τ x)) / 2 + min (P x) (P (τ x)) / 2 = (P x + P (τ x)) / 2
  rw [← add_div, max_add_min]

lemma splitP_nonneg {X : Type} (τ : X → X) {P : X → ℝ} (h : ∀ x, 0 ≤ P x) (z : X × Bool) :
    0 ≤ splitP τ P z := by
  obtain ⟨x, b⟩ := z
  cases b
  · show 0 ≤ max (P x) (P (τ x)) / 2
    have h1 : 0 ≤ max (P x) (P (τ x)) := le_max_of_le_left (h x)
    linarith
  · show 0 ≤ min (P x) (P (τ x)) / 2
    have h1 : 0 ≤ min (P x) (P (τ x)) := le_min (h x) (h (τ x))
    linarith

/-- Splitting is monotone and commutes with every map `s` which commutes with `τ`. -/
lemma splitP_le {X : Type} (τ s : X → X) {H P : X → ℝ} (hs : ∀ x, s (τ x) = τ (s x))
    (h : ∀ x, H x ≤ P (s x)) (x : X) (b : Bool) : splitP τ H (x, b) ≤ splitP τ P (s x, b) := by
  have h1 := h x
  have h2 := h (τ x)
  rw [hs] at h2
  cases b
  · show max (H x) (H (τ x)) / 2 ≤ max (P (s x)) (P (τ (s x))) / 2
    have h3 := max_le_max h1 h2
    linarith
  · show min (H x) (H (τ x)) / 2 ≤ min (P (s x)) (P (τ (s x))) / 2
    have h3 := min_le_min h1 h2
    linarith

lemma splitP_finite {X : Type} (τ : Equiv.Perm X) {P : X → ℝ} (h : HasFiniteSupport P) :
    HasFiniteSupport (splitP τ P) := by
  have h' : HasFiniteSupport fun x => P (τ x) := h.fun_comp_of_injective τ.injective
  have hfin : ((support P ∪ support fun x => P (τ x)) ×ˢ (Set.univ : Set Bool)).Finite :=
    (h.union h').prod Set.finite_univ
  refine hfin.subset ?_
  rintro ⟨x, b⟩ hz
  refine ⟨?_, Set.mem_univ _⟩
  by_contra hcon
  have h1 : P x = 0 := by
    by_contra h
    exact hcon (Or.inl h)
  have h2 : P (τ x) = 0 := by
    by_contra h
    exact hcon (Or.inr h)
  apply hz
  cases b
  · show max (P x) (P (τ x)) / 2 = 0
    rw [h1, h2]; simp
  · show min (P x) (P (τ x)) / 2 = 0
    rw [h1, h2]; simp

lemma finite_of_le {X : Type} {H P : X → ℝ} (hP : HasFiniteSupport P) (h0 : ∀ x, 0 ≤ H x)
    (h : ∀ x, H x ≤ P x) : HasFiniteSupport H := by
  refine Set.Finite.subset hP fun x hx => ?_
  rw [mem_support] at hx ⊢
  intro hPx
  have h1 := h x
  rw [hPx] at h1
  exact hx (le_antisymm h1 (h0 x))

lemma finsum_prod_bool {X M : Type} [AddCommMonoid M] (f : X × Bool → M)
    (hf : HasFiniteSupport f) :
    ∑ᶠ z, f z = ∑ᶠ x, (f (x, false) + f (x, true)) := by
  rw [finsum_curry f hf]
  refine finsum_congr fun x => ?_
  rw [finsum_eq_sum_of_fintype, Fintype.sum_bool, add_comm]

/-- Splitting preserves the total mass. -/
lemma splitP_mass {X : Type} (τ : Equiv.Perm X) {P : X → ℝ} (h : HasFiniteSupport P) :
    ∑ᶠ z, splitP τ P z = ∑ᶠ x, P x := by
  have h' : HasFiniteSupport fun x => P (τ x) := h.fun_comp_of_injective τ.injective
  calc ∑ᶠ z, splitP τ P z = ∑ᶠ x, (splitP τ P (x, false) + splitP τ P (x, true)) :=
        finsum_prod_bool _ (splitP_finite τ h)
    _ = ∑ᶠ x, ((1 / 2 : ℝ) * P x + (1 / 2 : ℝ) * P (τ x)) :=
        finsum_congr fun x => by rw [splitP_add]; ring
    _ = ∑ᶠ x, (1 / 2 : ℝ) * P x + ∑ᶠ x, (1 / 2 : ℝ) * P (τ x) :=
        finsum_add_distrib (h.fun_mul_right _) (h'.fun_mul_right _)
    _ = (1 / 2 : ℝ) * ∑ᶠ x, P x + (1 / 2 : ℝ) * ∑ᶠ x, P (τ x) := by
        rw [mul_finsum, mul_finsum]
    _ = ∑ᶠ x, P x := by rw [finsum_comp_equiv τ (f := P)]; ring

/-- The mean of the split distribution, when `(x, b)` is placed at the midpoint of the positions of
`x` and `τ x`, with the bit `b` as an additional coordinate. -/
lemma splitP_mean {X E : Type} [AddCommGroup E] [Module ℝ E] (τ : Equiv.Perm X) {P : X → ℝ}
    (h : HasFiniteSupport P) (pos : X → E) (e : E)
    (hpos : ∀ x, pos (τ x) = pos x + (2 : ℝ) • e) :
    ∑ᶠ z, splitP τ P z • ((pos z.1 + e, if z.2 then 1 else 0) : E × ℝ) =
      (∑ᶠ x, P x • pos x, ∑ᶠ x, min (P x) (P (τ x)) / 2) := by
  have h' : HasFiniteSupport fun x => P (τ x) := h.fun_comp_of_injective τ.injective
  have hs := splitP_finite τ h
  have hS : HasFiniteSupport fun z : X × Bool =>
      splitP τ P z • ((pos z.1 + e, if z.2 then 1 else 0) : E × ℝ) := hs.fun_smul_left _
  refine Prod.ext ?_ ?_
  · have h1 : (∑ᶠ z, splitP τ P z • ((pos z.1 + e, if z.2 then 1 else 0) : E × ℝ)).1 =
        ∑ᶠ z : X × Bool, splitP τ P z • (pos z.1 + e) :=
      (AddMonoidHom.fst E ℝ).map_finsum hS
    have h2 : ∀ x, splitP τ P (x, false) • (pos x + e) + splitP τ P (x, true) • (pos x + e) =
        (1 / 2 : ℝ) • (P x • (pos x + e)) + (1 / 2 : ℝ) • (P (τ x) • (pos (τ x) - e)) := by
      intro x
      rw [← add_smul, splitP_add, hpos]
      module
    calc (∑ᶠ z, splitP τ P z • ((pos z.1 + e, if z.2 then 1 else 0) : E × ℝ)).1
        = ∑ᶠ z : X × Bool, splitP τ P z • (pos z.1 + e) := h1
      _ = ∑ᶠ x, (splitP τ P (x, false) • (pos x + e) + splitP τ P (x, true) • (pos x + e)) :=
          finsum_prod_bool (fun z : X × Bool => splitP τ P z • (pos z.1 + e)) (hs.fun_smul_left _)
      _ = ∑ᶠ x, ((1 / 2 : ℝ) • (P x • (pos x + e)) +
            (1 / 2 : ℝ) • (P (τ x) • (pos (τ x) - e))) := finsum_congr h2
      _ = ∑ᶠ x, (1 / 2 : ℝ) • (P x • (pos x + e)) +
            ∑ᶠ x, (1 / 2 : ℝ) • (P (τ x) • (pos (τ x) - e)) :=
          finsum_add_distrib ((h.fun_smul_left _).fun_smul_right _)
            ((h'.fun_smul_left _).fun_smul_right _)
      _ = ∑ᶠ x, (1 / 2 : ℝ) • (P x • (pos x + e)) +
            ∑ᶠ x, (1 / 2 : ℝ) • (P x • (pos x - e)) := by
          rw [finsum_comp_equiv τ (f := fun x => (1 / 2 : ℝ) • (P x • (pos x - e)))]
      _ = ∑ᶠ x, ((1 / 2 : ℝ) • (P x • (pos x + e)) + (1 / 2 : ℝ) • (P x • (pos x - e))) :=
          (finsum_add_distrib ((h.fun_smul_left _).fun_smul_right _)
            ((h.fun_smul_left _).fun_smul_right _)).symm
      _ = ∑ᶠ x, P x • pos x := finsum_congr fun x => by module
  · have h1 : (∑ᶠ z, splitP τ P z • ((pos z.1 + e, if z.2 then 1 else 0) : E × ℝ)).2 =
        ∑ᶠ z : X × Bool, splitP τ P z * (if z.2 then 1 else 0) :=
      (AddMonoidHom.snd E ℝ).map_finsum hS
    calc (∑ᶠ z, splitP τ P z • ((pos z.1 + e, if z.2 then 1 else 0) : E × ℝ)).2
        = ∑ᶠ z : X × Bool, splitP τ P z * (if z.2 then 1 else 0) := h1
      _ = ∑ᶠ x, (splitP τ P (x, false) * (if (false : Bool) then 1 else 0) +
            splitP τ P (x, true) * (if (true : Bool) then 1 else 0)) :=
          finsum_prod_bool (fun z : X × Bool => splitP τ P z * (if z.2 then 1 else 0))
            (hs.fun_mul_left _)
      _ = ∑ᶠ x, min (P x) (P (τ x)) / 2 := finsum_congr fun x => by simp [splitP]

/- ## Part 3. Induction on the number of vectors -/

/-- Let `P` be a finitely supported probability distribution on `X`, let `σ 0, …, σ (n - 1)` be
commuting permutations of `X` which move the position by `2 • d i`, and suppose that `P` and its
translate by each `σ i` have at least `2 / 3` of their mass in common. Then for a suitable choice of
signs, the mean of `P` plus `∑ i, (± 1 / 3) • d i` is in the convex hull of the support of `P`. -/
theorem signed_sum (n : ℕ) : ∀ (X E : Type) [AddCommGroup E] [Module ℝ E]
    (P : X → ℝ) (pos : X → E) (σ : Fin n → Equiv.Perm X) (d : Fin n → E),
    (∀ x, 0 ≤ P x) → HasFiniteSupport P → ∑ᶠ x, P x = 1 →
    (∀ i j x, σ i (σ j x) = σ j (σ i x)) →
    (∀ i x, pos (σ i x) = pos x + (2 : ℝ) • d i) →
    (∀ i, ∃ H : X → ℝ, (∀ x, 0 ≤ H x) ∧ (∀ x, H x ≤ P x) ∧ (∀ x, H x ≤ P (σ i x)) ∧
      2 / 3 ≤ ∑ᶠ x, H x) →
    ∃ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      (∑ᶠ x, P x • pos x) + ∑ i, (ε i / 3) • d i ∈ convexHull ℝ (pos '' support P) := by
  induction n with
  | zero =>
    intro X E _ _ P pos σ d h0 hf h1 _ _ _
    refine ⟨fun _ => 1, fun i => i.elim0, ?_⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact (convex_convexHull ℝ _).finsum_mem h0 h1
      fun x hx => subset_convexHull ℝ _ ⟨x, hx, rfl⟩
  | succ n ih =>
    intro X E _ _ P pos σ d h0 hf h1 hcomm hpos hH
    obtain ⟨H, hH0, hHP, hHτ, hHm⟩ := hH 0
    have hHf : HasFiniteSupport H := finite_of_le hf hH0 hHP
    have hf' : HasFiniteSupport fun x => P (σ 0 x) := hf.fun_comp_of_injective (σ 0).injective
    -- apply the induction hypothesis to the split distribution
    have c1 : ∀ (i j : Fin n) (z : X × Bool),
        ((σ i.succ).prodCongr (Equiv.refl Bool)) (((σ j.succ).prodCongr (Equiv.refl Bool)) z) =
        ((σ j.succ).prodCongr (Equiv.refl Bool)) (((σ i.succ).prodCongr (Equiv.refl Bool)) z) := by
      rintro i j ⟨x, b⟩
      exact Prod.ext (hcomm i.succ j.succ x) rfl
    have c2 : ∀ (i : Fin n) (z : X × Bool),
        ((pos (((σ i.succ).prodCongr (Equiv.refl Bool)) z).1 + d 0,
          if (((σ i.succ).prodCongr (Equiv.refl Bool)) z).2 then 1 else 0) : E × ℝ) =
        ((pos z.1 + d 0, if z.2 then 1 else 0) : E × ℝ) + (2 : ℝ) • ((d i.succ, 0) : E × ℝ) := by
      rintro i ⟨x, b⟩
      refine Prod.ext ?_ ?_
      · show pos (σ i.succ x) + d 0 = pos x + d 0 + (2 : ℝ) • d i.succ
        rw [hpos]; abel
      · show (if b then (1 : ℝ) else 0) = (if b then (1 : ℝ) else 0) + (2 : ℝ) • (0 : ℝ)
        simp
    have c3 : ∀ i : Fin n, ∃ G : X × Bool → ℝ, (∀ z, 0 ≤ G z) ∧ (∀ z, G z ≤ splitP (σ 0) P z) ∧
        (∀ z, G z ≤ splitP (σ 0) P (((σ i.succ).prodCongr (Equiv.refl Bool)) z)) ∧
        2 / 3 ≤ ∑ᶠ z, G z := by
      intro i
      obtain ⟨G, hG0, hGP, hGs, hGm⟩ := hH i.succ
      have hGf : HasFiniteSupport G := finite_of_le hf hG0 hGP
      refine ⟨splitP (σ 0) G, splitP_nonneg _ hG0, ?_, ?_, ?_⟩
      · rintro ⟨x, b⟩
        exact splitP_le (σ 0) id (fun _ => rfl) hGP x b
      · rintro ⟨x, b⟩
        exact splitP_le (σ 0) (σ i.succ) (fun x => hcomm _ _ x) hGs x b
      · rw [splitP_mass _ hGf]
        exact hGm
    obtain ⟨ε', hε', hmem⟩ := ih (X × Bool) (E × ℝ) (splitP (σ 0) P)
      (fun z => (pos z.1 + d 0, if z.2 then 1 else 0))
      (fun i => (σ i.succ).prodCongr (Equiv.refl Bool)) (fun i => (d i.succ, 0))
      (splitP_nonneg _ h0) (splitP_finite _ hf) ((splitP_mass _ hf).trans h1) c1 c2 c3
    -- the mean of the split distribution
    have key : (∑ᶠ z, splitP (σ 0) P z • ((pos z.1 + d 0, if z.2 then 1 else 0) : E × ℝ)) +
        ∑ i : Fin n, (ε' i / 3) • ((d i.succ, 0) : E × ℝ) =
        ((∑ᶠ x, P x • pos x) + ∑ i : Fin n, (ε' i / 3) • d i.succ,
          ∑ᶠ x, min (P x) (P (σ 0 x)) / 2) := by
      rw [splitP_mean (σ 0) hf pos (d 0) (hpos 0)]
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum]
    have hmem' : ((∑ᶠ x, P x • pos x) + ∑ i : Fin n, (ε' i / 3) • d i.succ,
          ∑ᶠ x, min (P x) (P (σ 0 x)) / 2) ∈
        convexHull ℝ ((fun z : X × Bool => ((pos z.1 + d 0, if z.2 then 1 else 0) : E × ℝ)) ''
          support (splitP (σ 0) P)) := by
      rw [← key]
      exact hmem
    -- the mass on states with two available parents
    have hβ : 1 / 3 ≤ ∑ᶠ x, min (P x) (P (σ 0 x)) / 2 := by
      have h2 : ∑ᶠ x, (1 / 2 : ℝ) * H x ≤ ∑ᶠ x, min (P x) (P (σ 0 x)) / 2 := by
        refine finsum_le_finsum (hHf.fun_mul_right _) ?_ ?_
        · have h3 : HasFiniteSupport fun x => min (P x) (P (σ 0 x)) := hf.min hf'
          exact h3.fun_comp (g := fun r : ℝ => r / 2) (by norm_num)
        · intro x
          have h3 := le_min (hHP x) (hHτ x)
          show (1 / 2 : ℝ) * H x ≤ min (P x) (P (σ 0 x)) / 2
          linarith
      rw [← mul_finsum] at h2
      linarith
    have hS : ∀ q ∈ (fun z : X × Bool => ((pos z.1 + d 0, if z.2 then 1 else 0) : E × ℝ)) ''
          support (splitP (σ 0) P),
        (q.2 = 0 ∧ (q.1 - d 0 ∈ convexHull ℝ (pos '' support P) ∨
          q.1 + d 0 ∈ convexHull ℝ (pos '' support P))) ∨
        (q.2 = 1 ∧ q.1 - d 0 ∈ convexHull ℝ (pos '' support P) ∧
          q.1 + d 0 ∈ convexHull ℝ (pos '' support P)) := by
      rintro _ ⟨⟨x, b⟩, hz, rfl⟩
      have hx1 : P x ≠ 0 → pos x + d 0 - d 0 ∈ convexHull ℝ (pos '' support P) := fun hx =>
        mem_of_eq (subset_convexHull ℝ _ ⟨x, hx, rfl⟩) (by abel)
      have hx2 : P (σ 0 x) ≠ 0 → pos x + d 0 + d 0 ∈ convexHull ℝ (pos '' support P) := fun hx =>
        mem_of_eq (subset_convexHull ℝ _ ⟨σ 0 x, hx, rfl⟩) (by rw [hpos]; module)
      cases b
      · left
        refine ⟨by simp, ?_⟩
        by_cases hx : P x = 0
        · right
          refine hx2 fun h => hz ?_
          show max (P x) (P (σ 0 x)) / 2 = 0
          rw [hx, h]; simp
        · left
          exact hx1 hx
      · right
        refine ⟨by simp, hx1 fun h => hz ?_, hx2 fun h => hz ?_⟩
        · show min (P x) (P (σ 0 x)) / 2 = 0
          rw [h, min_eq_left (h0 _)]; simp
        · show min (P x) (P (σ 0 x)) / 2 = 0
          rw [h, min_eq_right (h0 _)]; simp
    obtain ⟨ε₀, hε₀, hK⟩ := exists_sign (convex_convexHull ℝ (pos '' support P)) hS hmem' hβ
    refine ⟨Fin.cons ε₀ ε', ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hε₀
      · simpa using hε' j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      refine mem_of_eq hK ?_
      abel

/- ## Part 4. A nearly invariant distribution on the cube -/

/-- The sine weight on `{0, …, L}`. -/
noncomputable def sw (L : ℕ) (k : ℤ) : ℝ :=
  if 0 ≤ k ∧ k ≤ (L : ℤ) then Real.sin (Real.pi / L * k) else 0

lemma sw_of_mem (L : ℕ) (k : ℤ) (h : 0 ≤ k ∧ k ≤ (L : ℤ)) :
    sw L k = Real.sin (Real.pi / L * k) := by
  unfold sw
  split_ifs
  rfl

lemma sw_of_not_mem (L : ℕ) (k : ℤ) (h : ¬(0 ≤ k ∧ k ≤ (L : ℤ))) : sw L k = 0 := by
  unfold sw
  split_ifs
  rfl

lemma sw_finite (L : ℕ) : HasFiniteSupport (sw L) := by
  refine (Set.finite_Icc (0 : ℤ) L).subset fun k hk => ?_
  by_contra h
  exact hk (sw_of_not_mem L k fun h' => h (Set.mem_Icc.mpr h'))

/-- The sine weight is an eigenvector of the adjacency operator of the path `{0, …, L}`. -/
lemma sw_rec (L : ℕ) (hL : 0 < L) (k : ℤ) :
    sw L k * sw L (k - 1) + sw L k * sw L (k + 1) =
      2 * Real.cos (Real.pi / L) * (sw L k * sw L k) := by
  have hLr : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  by_cases hk : 0 < k ∧ k < (L : ℤ)
  · rw [sw_of_mem L k ⟨by omega, by omega⟩, sw_of_mem L (k - 1) ⟨by omega, by omega⟩,
      sw_of_mem L (k + 1) ⟨by omega, by omega⟩]
    have e1 : Real.pi / L * ((k - 1 : ℤ) : ℝ) = Real.pi / L * k - Real.pi / L := by
      push_cast; ring
    have e2 : Real.pi / L * ((k + 1 : ℤ) : ℝ) = Real.pi / L * k + Real.pi / L := by
      push_cast; ring
    rw [e1, e2, Real.sin_sub, Real.sin_add]
    ring
  · have h0 : sw L k = 0 := by
      by_cases h : 0 ≤ k ∧ k ≤ (L : ℤ)
      · rw [sw_of_mem L k h]
        have h2 : k = 0 ∨ k = (L : ℤ) := by omega
        rcases h2 with h2 | h2
        · rw [h2]; simp
        · rw [h2, Int.cast_natCast, div_mul_cancel₀ _ hLr, Real.sin_pi]
      · exact sw_of_not_mem L k h
    rw [h0]; ring

lemma sw_corr (L : ℕ) (hL : 0 < L) :
    ∑ᶠ k, sw L k * sw L (k + 1) = Real.cos (Real.pi / L) * ∑ᶠ k, sw L k * sw L k := by
  have hf := sw_finite L
  have h1 : ∑ᶠ k, sw L k * sw L (k - 1) = ∑ᶠ k, sw L k * sw L (k + 1) := by
    rw [← finsum_comp_equiv (Equiv.addRight (1 : ℤ)) (f := fun k => sw L k * sw L (k - 1))]
    refine finsum_congr fun k => ?_
    show sw L (k + 1) * sw L (k + 1 - 1) = sw L k * sw L (k + 1)
    rw [add_sub_cancel_right, mul_comm]
  have h2 : ∑ᶠ k, sw L k * sw L (k - 1) + ∑ᶠ k, sw L k * sw L (k + 1) =
      2 * Real.cos (Real.pi / L) * ∑ᶠ k, sw L k * sw L k := by
    calc ∑ᶠ k, sw L k * sw L (k - 1) + ∑ᶠ k, sw L k * sw L (k + 1)
        = ∑ᶠ k, (sw L k * sw L (k - 1) + sw L k * sw L (k + 1)) :=
          (finsum_add_distrib (hf.fun_mul_left _) (hf.fun_mul_left _)).symm
      _ = ∑ᶠ k, 2 * Real.cos (Real.pi / L) * (sw L k * sw L k) := finsum_congr (sw_rec L hL)
      _ = 2 * Real.cos (Real.pi / L) * ∑ᶠ k, sw L k * sw L k := by rw [mul_finsum]
  linarith

/-- A normalised weight on `{0, …, L}` whose autocorrelation at distance `1` is `cos (π / L)`. -/
lemma exists_weight (L : ℕ) (hL : 2 ≤ L) :
    ∃ g : ℤ → ℝ, (∀ k, g k ≠ 0 → 0 ≤ k ∧ k ≤ (L : ℤ)) ∧
      ∑ᶠ k, g k * g k = 1 ∧ ∑ᶠ k, g k * g (k + 1) = Real.cos (Real.pi / L) := by
  have hf := sw_finite L
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hZ : 0 < ∑ᶠ k, sw L k * sw L k := by
    refine finsum_pos (fun k => mul_self_nonneg _) ⟨1, ?_⟩ (hf.fun_mul_left _)
    have h1 : 0 < sw L 1 := by
      rw [sw_of_mem L 1 ⟨by norm_num, by omega⟩, Int.cast_one, mul_one]
      exact Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by linarith))
        (div_lt_self Real.pi_pos hL1)
    exact mul_pos h1 h1
  have hcorr := sw_corr L (by omega)
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = ∑ᶠ k, sw L k * sw L k := ⟨_, rfl⟩
  rw [← hZdef] at hZ hcorr
  have hs : Real.sqrt Z * Real.sqrt Z = Z := Real.mul_self_sqrt hZ.le
  have hdiv : ∀ a b : ℝ, a / Real.sqrt Z * (b / Real.sqrt Z) = (1 / Z) * (a * b) := by
    intro a b
    rw [div_mul_div_comm, hs]; ring
  refine ⟨fun k => sw L k / Real.sqrt Z, ?_, ?_, ?_⟩
  · intro k hk
    by_contra h
    apply hk
    show sw L k / Real.sqrt Z = 0
    rw [sw_of_not_mem L k h, zero_div]
  · calc ∑ᶠ k, sw L k / Real.sqrt Z * (sw L k / Real.sqrt Z)
        = ∑ᶠ k, (1 / Z) * (sw L k * sw L k) := finsum_congr fun k => hdiv _ _
      _ = (1 / Z) * Z := by rw [← mul_finsum, ← hZdef]
      _ = 1 := by rw [one_div, inv_mul_cancel₀ hZ.ne']
  · calc ∑ᶠ k, sw L k / Real.sqrt Z * (sw L (k + 1) / Real.sqrt Z)
        = ∑ᶠ k, (1 / Z) * (sw L k * sw L (k + 1)) := finsum_congr fun k => hdiv _ _
      _ = (1 / Z) * (Real.cos (Real.pi / L) * Z) := by rw [← mul_finsum, hcorr]
      _ = Real.cos (Real.pi / L) := by field_simp

/-- Sums over `ι → ℤ` of products factor. -/
lemma finsum_pi {ι : Type} [Fintype ι] [DecidableEq ι] (h : ι → ℤ → ℝ) (s : Finset ℤ)
    (hs : ∀ i k, h i k ≠ 0 → k ∈ s) :
    ∑ᶠ x : ι → ℤ, ∏ i, h i (x i) = ∏ i, ∑ᶠ k, h i k := by
  have h1 : support (fun x : ι → ℤ => ∏ i, h i (x i)) ⊆
      ((Fintype.piFinset fun _ : ι => s : Finset (ι → ℤ)) : Set (ι → ℤ)) := by
    intro x hx
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    refine hs i _ fun h0 => hx ?_
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0
  have h2 : ∀ i, support (h i) ⊆ (s : Set ℤ) := fun i k hk => Finset.mem_coe.mpr (hs i k hk)
  rw [finsum_eq_sum_of_support_subset _ h1, Finset.sum_prod_piFinset]
  exact Finset.prod_congr rfl fun i _ => (finsum_eq_sum_of_support_subset _ (h2 i)).symm

/-- If the weight `f` has correlation at least `33 / 35` with its translate, then the distributions
`f ^ 2` and its translate have at least `2 / 3` of their mass in common. -/
lemma overlap {X : Type} (τ : Equiv.Perm X) {f : X → ℝ} (hf : HasFiniteSupport f)
    (h1 : ∑ᶠ x, f x * f x = 1) (hρ : 33 / 35 ≤ ∑ᶠ x, f x * f (τ x)) :
    2 / 3 ≤ ∑ᶠ x, min (f x * f x) (f (τ x) * f (τ x)) := by
  have hf' : HasFiniteSupport fun x => f (τ x) := hf.fun_comp_of_injective τ.injective
  have hP : HasFiniteSupport fun x => f x * f x := hf.fun_mul_left _
  have hP' : HasFiniteSupport fun x => f (τ x) * f (τ x) := hf'.fun_mul_left _
  have hC : HasFiniteSupport fun x => f x * f (τ x) := hf.fun_mul_left _
  have h2 : ∑ᶠ x, f (τ x) * f (τ x) = 1 := by
    rw [finsum_comp_equiv τ (f := fun x => f x * f x)]
    exact h1
  have k1 : HasFiniteSupport fun x => (35 / 12 : ℝ) * (f x * f (τ x)) := hC.fun_mul_right _
  have k2 : HasFiniteSupport fun x => (25 / 24 : ℝ) * (f x * f x) := hP.fun_mul_right _
  have k3 : HasFiniteSupport fun x => (25 / 24 : ℝ) * (f (τ x) * f (τ x)) := hP'.fun_mul_right _
  have k4 : HasFiniteSupport fun x =>
      (25 / 24 : ℝ) * (f x * f x) + (25 / 24 : ℝ) * (f (τ x) * f (τ x)) := k2.fun_add k3
  have h3 : ∑ᶠ x, ((35 / 12 : ℝ) * (f x * f (τ x)) -
      ((25 / 24 : ℝ) * (f x * f x) + (25 / 24 : ℝ) * (f (τ x) * f (τ x)))) ≤
      ∑ᶠ x, min (f x * f x) (f (τ x) * f (τ x)) := by
    refine finsum_le_finsum (k1.fun_sub k4) (hP.min hP') fun x => ?_
    show (35 / 12 : ℝ) * (f x * f (τ x)) -
      ((25 / 24 : ℝ) * (f x * f x) + (25 / 24 : ℝ) * (f (τ x) * f (τ x))) ≤
      min (f x * f x) (f (τ x) * f (τ x))
    refine le_min ?_ ?_
    · nlinarith [sq_nonneg (7 * f x - 5 * f (τ x))]
    · nlinarith [sq_nonneg (5 * f x - 7 * f (τ x))]
  have h4 : ∑ᶠ x, ((35 / 12 : ℝ) * (f x * f (τ x)) -
      ((25 / 24 : ℝ) * (f x * f x) + (25 / 24 : ℝ) * (f (τ x) * f (τ x)))) =
      (35 / 12 : ℝ) * (∑ᶠ x, f x * f (τ x)) - (25 / 24 * 1 + 25 / 24 * 1) := by
    rw [finsum_sub_distrib k1 k4, finsum_add_distrib k2 k3, ← mul_finsum, ← mul_finsum,
      ← mul_finsum, h1, h2]
  rw [h4] at h3
  linarith

/- ## Part 5. The Beck–Fiala conjecture -/

/-- The incidence vector of the element `j`. -/
def inc {n m : ℕ} (S : Fin m → Finset (Fin n)) (j : Fin n) (i : Fin m) : ℤ :=
  if j ∈ S i then 1 else 0

/-- The product weight on `ℤ^m` built from a weight `g` on `ℤ`. -/
noncomputable def wt {m : ℕ} (g : ℤ → ℝ) (x : Fin m → ℤ) : ℝ := ∏ i, g (x i)

lemma wt_finite {m : ℕ} {g : ℤ → ℝ} {s : Finset ℤ} (hg : ∀ k, g k ≠ 0 → k ∈ s) :
    HasFiniteSupport (wt (m := m) g) := by
  refine (Fintype.piFinset fun _ : Fin m => s).finite_toSet.subset fun x hx => ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  exact fun i => hg _ fun h0 => hx (Finset.prod_eq_zero (Finset.mem_univ i) h0)

lemma wt_norm {m : ℕ} {g : ℤ → ℝ} {s : Finset ℤ} (hg : ∀ k, g k ≠ 0 → k ∈ s)
    (hg1 : ∑ᶠ k, g k * g k = 1) : ∑ᶠ x : Fin m → ℤ, wt g x * wt g x = 1 := by
  have h1 : ∀ x : Fin m → ℤ, wt g x * wt g x = ∏ i, (g (x i) * g (x i)) := by
    intro x
    show (∏ i, g (x i)) * (∏ i, g (x i)) = _
    rw [← Finset.prod_mul_distrib]
  rw [finsum_congr h1, finsum_pi (fun (_ : Fin m) k => g k * g k) s
    fun i k hk => hg k (left_ne_zero_of_mul hk)]
  simp [hg1]

lemma wt_corr {n m : ℕ} (S : Fin m → Finset (Fin n)) (j : Fin n) {g : ℤ → ℝ} {s : Finset ℤ}
    {c : ℝ} (hg : ∀ k, g k ≠ 0 → k ∈ s) (hg1 : ∑ᶠ k, g k * g k = 1)
    (hgc : ∑ᶠ k, g k * g (k + 1) = c) :
    ∑ᶠ x : Fin m → ℤ, wt g x * wt g (x + inc S j) =
      c ^ (Finset.univ.filter fun i => j ∈ S i).card := by
  have h1 : ∀ x : Fin m → ℤ, wt g x * wt g (x + inc S j) =
      ∏ i, (g (x i) * g (x i + inc S j i)) := by
    intro x
    show (∏ i, g (x i)) * (∏ i, g (x i + inc S j i)) = _
    rw [← Finset.prod_mul_distrib]
  have h2 : ∀ i : Fin m, ∑ᶠ k, g k * g (k + inc S j i) = if j ∈ S i then c else 1 := by
    intro i
    by_cases h : j ∈ S i
    · have e : inc S j i = 1 := by simp [inc, h]
      rw [e, hgc]; simp [h]
    · have e : inc S j i = 0 := by simp [inc, h]
      rw [e]; simp [h, hg1]
  rw [finsum_congr h1, finsum_pi (fun (i : Fin m) k => g k * g (k + inc S j i)) s
    fun i k hk => hg k (left_ne_zero_of_mul hk)]
  rw [Finset.prod_congr rfl fun i _ => h2 i, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const]

theorem solution : type_of% @BeckFiala.beck_fiala_conjecture := by
  refine ⟨66, by norm_num, ?_⟩
  intro n m t S hdeg
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · -- degree zero: all sets are empty
    refine ⟨fun _ => 1, fun _ => Or.inl rfl, fun i => ?_⟩
    have hS : S i = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
      have h1 := hdeg j
      have h2 : i ∈ Finset.univ.filter fun i => j ∈ S i := by simp [hj]
      have h3 := Finset.card_pos.mpr ⟨i, h2⟩
      omega
    rw [hS]; simp
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hs1 : (1 : ℝ) ≤ Real.sqrt t := Real.one_le_sqrt.mpr ht1
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (by linarith)
  -- the side length of the cube
  obtain ⟨L, hL1, hL2⟩ : ∃ L : ℕ, 10 * Real.sqrt t ≤ L ∧ (L : ℝ) ≤ 11 * Real.sqrt t := by
    refine ⟨⌈10 * Real.sqrt t⌉₊, Nat.le_ceil _, ?_⟩
    have h1 := Nat.ceil_lt_add_one (a := 10 * Real.sqrt t) (by linarith)
    linarith
  have hL0 : (0 : ℝ) < L := by linarith
  have hL : 2 ≤ L := by
    have h1 : (2 : ℝ) ≤ L := by linarith
    exact_mod_cast h1
  obtain ⟨g, hgs, hg1, hgc⟩ := exists_weight L hL
  -- the correlation of the weight is close to one
  have hLsq : 100 * (t : ℝ) ≤ (L : ℝ) ^ 2 := by
    have h1 := mul_self_le_mul_self (by linarith) hL1
    nlinarith [h1, hsq]
  have hpi : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hc : (t : ℝ) * (1 - Real.cos (Real.pi / L)) ≤ 1 / 20 := by
    have h0 := Real.one_sub_sq_div_two_le_cos (x := Real.pi / L)
    have h1 : (Real.pi / L) ^ 2 * (10 * t) ≤ 1 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hpi (by linarith : (0 : ℝ) ≤ 10 * t)]
    have h2 : (t : ℝ) * (1 - Real.cos (Real.pi / L)) ≤ t * ((Real.pi / L) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith [h1, h2]
  have hc1 : Real.cos (Real.pi / L) ≤ 1 := Real.cos_le_one _
  have hc0 : 0 ≤ Real.cos (Real.pi / L) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hc1)]
  have hpow : ∀ a : ℕ, a ≤ t → 33 / 35 ≤ Real.cos (Real.pi / L) ^ a := by
    intro a ha
    have h1 : Real.cos (Real.pi / L) ^ t ≤ Real.cos (Real.pi / L) ^ a :=
      pow_le_pow_of_le_one hc0 hc1 ha
    have h2 : 1 + (t : ℝ) * (Real.cos (Real.pi / L) - 1) ≤
        (1 + (Real.cos (Real.pi / L) - 1)) ^ t := one_add_mul_le_pow (by linarith) t
    have h3 : 1 + (Real.cos (Real.pi / L) - 1) = Real.cos (Real.pi / L) := by ring
    rw [h3] at h2
    nlinarith [h1, h2, hc]
  -- the product weight on the cube
  have hgs' : ∀ k, g k ≠ 0 → k ∈ Finset.Icc (0 : ℤ) L := fun k hk => Finset.mem_Icc.mpr (hgs k hk)
  have hfin : HasFiniteSupport (wt (m := m) g) := wt_finite hgs'
  have hnorm : ∑ᶠ x : Fin m → ℤ, wt g x * wt g x = 1 := wt_norm hgs' hg1
  have hcorr : ∀ j : Fin n, 33 / 35 ≤ ∑ᶠ x : Fin m → ℤ, wt g x * wt g (x + inc S j) := by
    intro j
    rw [wt_corr S j hgs' hg1 hgc]
    exact hpow _ (hdeg j)
  -- apply the signed-sum theorem
  have hP0 : ∀ x : Fin m → ℤ, 0 ≤ wt g x * wt g x := fun x => mul_self_nonneg _
  have hPf : HasFiniteSupport fun x : Fin m → ℤ => wt g x * wt g x := hfin.fun_mul_left _
  have c2 : ∀ (j : Fin n) (x : Fin m → ℤ),
      (fun i => (((Equiv.addRight (inc S j)) x i : ℤ) : ℝ)) =
        (fun i => (x i : ℝ)) + (2 : ℝ) • fun i => (inc S j i : ℝ) / 2 := by
    intro j x
    funext i
    show ((x i + inc S j i : ℤ) : ℝ) = (x i : ℝ) + (2 : ℝ) * ((inc S j i : ℝ) / 2)
    push_cast
    ring
  have c3 : ∀ j : Fin n, ∃ H : (Fin m → ℤ) → ℝ, (∀ x, 0 ≤ H x) ∧
      (∀ x, H x ≤ wt g x * wt g x) ∧
      (∀ x, H x ≤ wt g ((Equiv.addRight (inc S j)) x) * wt g ((Equiv.addRight (inc S j)) x)) ∧
      2 / 3 ≤ ∑ᶠ x, H x := fun j =>
    ⟨fun x => min (wt g x * wt g x)
        (wt g ((Equiv.addRight (inc S j)) x) * wt g ((Equiv.addRight (inc S j)) x)),
      fun x => le_min (mul_self_nonneg _) (mul_self_nonneg _), fun x => min_le_left _ _,
      fun x => min_le_right _ _, overlap (Equiv.addRight (inc S j)) hfin hnorm (hcorr j)⟩
  obtain ⟨ε, hε, hmem⟩ := signed_sum n (Fin m → ℤ) (Fin m → ℝ)
    (fun x => wt g x * wt g x) (fun x i => (x i : ℝ))
    (fun j => Equiv.addRight (inc S j)) (fun j i => (inc S j i : ℝ) / 2) hP0 hPf hnorm
    (fun i j x => add_right_comm _ _ _) c2 c3
  have hμ : (∑ᶠ x : Fin m → ℤ, (wt g x * wt g x) • fun i => (x i : ℝ)) ∈
      convexHull ℝ ((fun (x : Fin m → ℤ) (i : Fin m) => (x i : ℝ)) ''
        support fun x : Fin m → ℤ => wt g x * wt g x) :=
    (convex_convexHull ℝ _).finsum_mem hP0 hnorm fun x hx => subset_convexHull ℝ _ ⟨x, hx, rfl⟩
  -- the convex hull of the support lies in the cube
  have hbox : convexHull ℝ ((fun (x : Fin m → ℤ) (i : Fin m) => (x i : ℝ)) ''
      support fun x : Fin m → ℤ => wt g x * wt g x) ⊆
      Set.Icc (0 : Fin m → ℝ) (fun _ => (L : ℝ)) := by
    refine convexHull_min ?_ (convex_Icc _ _)
    rintro _ ⟨x, hx, rfl⟩
    have hx' : ∀ i, 0 ≤ x i ∧ x i ≤ (L : ℤ) := by
      intro i
      refine hgs (x i) fun h0 => hx ?_
      have h1 : wt g x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
      show wt g x * wt g x = 0
      rw [h1, mul_zero]
    refine Set.mem_Icc.mpr ⟨fun i => ?_, fun i => ?_⟩
    · show (0 : ℝ) ≤ (x i : ℝ)
      exact_mod_cast (hx' i).1
    · show (x i : ℝ) ≤ (L : ℝ)
      exact_mod_cast (hx' i).2
  refine ⟨ε, hε, fun i => ?_⟩
  obtain ⟨p1, p2⟩ := Set.mem_Icc.mp (hbox hμ)
  obtain ⟨q1, q2⟩ := Set.mem_Icc.mp (hbox hmem)
  have h3 : (∑ j, (ε j / 3) • fun i => (inc S j i : ℝ) / 2) i = (1 / 6) * ∑ j ∈ S i, ε j := by
    rw [Finset.sum_apply, Finset.mul_sum]
    calc ∑ j, ((ε j / 3) • fun i => (inc S j i : ℝ) / 2) i
        = ∑ j, if j ∈ S i then (1 / 6) * ε j else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          show (ε j / 3) * ((inc S j i : ℝ) / 2) = _
          unfold inc
          split_ifs <;> push_cast <;> ring
      _ = ∑ j ∈ S i, (1 / 6) * ε j := by rw [Finset.sum_ite_mem, Finset.univ_inter]
  have r1 := p1 i
  have r2 := p2 i
  have r3 := q1 i
  have r4 := q2 i
  rw [Pi.add_apply, h3] at r3 r4
  simp only [Pi.zero_apply] at r1 r3
  rw [abs_le]
  constructor <;> linarith

end Swarm
