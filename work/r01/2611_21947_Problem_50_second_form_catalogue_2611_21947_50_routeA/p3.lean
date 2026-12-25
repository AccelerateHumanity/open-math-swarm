import Mathlib
open scoped RealInnerProductSpace
open Filter Topology
namespace Swarm
abbrev E := EuclideanSpace ℝ (Fin 3)
def sg (b : Bool) : ℝ := if b then 1 else -1
lemma inner3 (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
structure Cert (r : ℝ) (lam : Fin 10 → ℝ) (u : Fin 10 → E) (mu : Fin 10 → ℝ) (x : Fin 10 → E) :
    Prop where
  lam0 : ∀ i, 0 ≤ lam i
  mu0 : ∀ i, 0 ≤ mu i
  lam1 : ∑ i, lam i = 1
  mu1 : ∑ i, mu i = 1
  hu : ∀ i, ‖u i‖ = 1
  hx : ∀ i, ‖x i‖ = r
  hux : ∀ i j, |⟪x j, u i⟫| ≤ 1
  dec : ∀ a b, ∑ j, mu j * (x j a * x j b) = r^2 * ∑ i, lam i * (u i a * u i b)

lemma quad (mu : Fin 10 → ℝ) (x : Fin 10 → E) (v w : E) :
    ∑ j, mu j * (⟪x j, v⟫ * ⟪x j, w⟫) =
      ∑ a : Fin 3, ∑ b : Fin 3, v a * w b * ∑ j, mu j * (x j a * x j b) := by
  simp only [Fin.sum_univ_three (M := ℝ), inner3, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

section cert
variable {r : ℝ} {lam : Fin 10 → ℝ} {u : Fin 10 → E} {mu : Fin 10 → ℝ} {x : Fin 10 → E}

/-- the common matrix -/
def NN (lam : Fin 10 → ℝ) (u : Fin 10 → E) (a b : Fin 3) : ℝ := ∑ i, lam i * (u i a * u i b)

lemma NN_tr (h : Cert r lam u mu x) : NN lam u 0 0 + NN lam u 1 1 + NN lam u 2 2 = 1 := by
  rw [← h.lam1]
  simp only [NN, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ⟪u i, u i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.hu]; norm_num
  rw [inner3] at this
  linear_combination lam i * this

lemma energy (h : Cert r lam u mu x) :
    ∑ i, lam i * ∑ j, mu j * ⟪x j, u i⟫^2 = r^2 * ∑ a : Fin 3, ∑ b : Fin 3, NN lam u a b ^2 := by
  have e : ∀ i, ∑ j, mu j * ⟪x j, u i⟫^2 =
      ∑ a : Fin 3, ∑ b : Fin 3, u i a * u i b * (r^2 * NN lam u a b) := by
    intro i
    have := quad mu x (u i) (u i)
    simp only [h.dec] at this
    simpa only [sq, NN] using this
  simp only [e]
  have e2 : ∀ a b, NN lam u a b ^ 2 = NN lam u a b * ∑ i, lam i * (u i a * u i b) := by
    intro a b; rw [sq]; rfl
  simp only [e2]
  generalize NN lam u = N
  simp only [Fin.sum_univ_three (M := ℝ), Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma energy_le (h : Cert r lam u mu x) : r^2 / 3 ≤ ∑ i, lam i * ∑ j, mu j * ⟪x j, u i⟫^2 := by
  rw [energy h]
  have := NN_tr h
  simp only [Fin.sum_univ_three]
  have : 1/3 ≤ NN lam u 0 0 ^2 + NN lam u 1 1^2 + NN lam u 2 2^2 := by
    nlinarith [sq_nonneg (NN lam u 0 0 - NN lam u 1 1), sq_nonneg (NN lam u 0 0 - NN lam u 2 2),
      sq_nonneg (NN lam u 1 1 - NN lam u 2 2)]
  have h2 : 1/3 ≤ NN lam u 0 0 ^ 2 + NN lam u 0 1 ^ 2 + NN lam u 0 2 ^ 2 +
      (NN lam u 1 0 ^ 2 + NN lam u 1 1 ^ 2 + NN lam u 1 2 ^ 2) +
      (NN lam u 2 0 ^ 2 + NN lam u 2 1 ^ 2 + NN lam u 2 2 ^ 2) := by
    linarith [sq_nonneg (NN lam u 0 1), sq_nonneg (NN lam u 0 2),
      sq_nonneg (NN lam u 1 0), sq_nonneg (NN lam u 1 2), sq_nonneg (NN lam u 2 0),
      sq_nonneg (NN lam u 2 1)]
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg r)
  linarith

lemma sq_le (h : Cert r lam u mu x) (i j) : ⟪x j, u i⟫^2 ≤ 1 := by
  rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (h.hux i j)

lemma pair_le (h : Cert r lam u mu x) (i j) :
    lam i * (mu j * (1 - ⟪x j, u i⟫^2)) ≤ 1 - r^2/3 := by
  have h1 := energy_le h
  have h2 : ∑ i, lam i * ∑ j, mu j * (1 - ⟪x j, u i⟫^2) =
      1 - ∑ i, lam i * ∑ j, mu j * ⟪x j, u i⟫^2 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, h.mu1, h.lam1]
  have nn : ∀ i j, 0 ≤ mu j * (1 - ⟪x j, u i⟫^2) := fun i j =>
    mul_nonneg (h.mu0 j) (by linarith [sq_le h i j])
  have h3 : mu j * (1 - ⟪x j, u i⟫^2) ≤ ∑ j, mu j * (1 - ⟪x j, u i⟫^2) :=
    Finset.single_le_sum (f := fun j => mu j * (1 - ⟪x j, u i⟫^2)) (fun j _ => nn i j)
      (Finset.mem_univ j)
  have h4 : lam i * ∑ j, mu j * (1 - ⟪x j, u i⟫^2) ≤
      ∑ i, lam i * ∑ j, mu j * (1 - ⟪x j, u i⟫^2) :=
    Finset.single_le_sum (f := fun i => lam i * ∑ j, mu j * (1 - ⟪x j, u i⟫^2))
      (fun i _ => mul_nonneg (h.lam0 i) (Finset.sum_nonneg fun j _ => nn i j)) (Finset.mem_univ i)
  have h5 := mul_le_mul_of_nonneg_left h3 (h.lam0 i)
  linarith

lemma rad_nonneg (h : Cert r lam u mu x) : 0 ≤ r := by rw [← h.hx 0]; exact norm_nonneg _

lemma rad_sq_le (h : Cert r lam u mu x) : r^2 ≤ 3 := by
  have h2 : ∑ i, lam i * ∑ j, mu j * ⟪x j, u i⟫^2 ≤ 1 := by
    calc _ ≤ ∑ i, lam i * ∑ j, mu j * 1 := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (sq_le h i j) (h.mu0 j)) (h.lam0 i)
      _ = 1 := by simp [h.mu1, h.lam1]
  linarith [energy_le h]

lemma exact_id (h : Cert r lam u mu x) (hr : r^2 = 3) (a b : Fin 3) :
    NN lam u a b = if a = b then 1/3 else 0 := by
  have h2 : ∑ i, lam i * ∑ j, mu j * ⟪x j, u i⟫^2 ≤ 1 := by
    calc _ ≤ ∑ i, lam i * ∑ j, mu j * 1 := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (sq_le h i j) (h.mu0 j)) (h.lam0 i)
      _ = 1 := by simp [h.mu1, h.lam1]
  rw [energy h, hr] at h2
  have ht := NN_tr h
  have h3 : ∑ a : Fin 3, ∑ b : Fin 3, (NN lam u a b - if a = b then 1/3 else 0)^2 ≤ 0 := by
    simp only [Fin.sum_univ_three] at h2 ⊢
    simp
    nlinarith
  have h4 := Finset.single_le_sum
    (f := fun a => ∑ b : Fin 3, (NN lam u a b - if a = b then 1/3 else 0)^2)
    (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _) (Finset.mem_univ a)
  have h5 := Finset.single_le_sum
    (f := fun b => (NN lam u a b - if a = b then 1/3 else 0)^2)
    (fun b _ => sq_nonneg _) (Finset.mem_univ b)
  have h6 : (NN lam u a b - if a = b then 1/3 else 0)^2 ≤ 0 := by
    simp only at h4 h5; linarith
  have := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h6 (sq_nonneg _))
  linarith

lemma exact_lam (h : Cert r lam u mu x) (hr : r^2 = 3) (v w : E) :
    ∑ i, lam i * (⟪u i, v⟫ * ⟪u i, w⟫) = 1/3 * ⟪v, w⟫ := by
  have e := exact_id h hr
  unfold NN at e
  rw [quad]; simp only [e]
  rw [inner3]; simp [Fin.sum_univ_three]; ring

lemma exact_mu (h : Cert r lam u mu x) (hr : r^2 = 3) (v w : E) :
    ∑ j, mu j * (⟪x j, v⟫ * ⟪x j, w⟫) = 1 * ⟪v, w⟫ := by
  have e := exact_id h hr
  unfold NN at e
  rw [quad]; simp only [h.dec, e, hr]
  rw [inner3]; simp [Fin.sum_univ_three]
end cert

/-- All eight sign patterns (up to a global sign) occur among heavy `x`,
with respect to three heavy `u`. -/
def Pat (c : ℝ) (lam : Fin 10 → ℝ) (u : Fin 10 → E) (mu : Fin 10 → ℝ) (x : Fin 10 → E) : Prop :=
  ∃ i : Fin 3 → Fin 10, (∀ k, c < lam (i k)) ∧ ∀ p : Fin 3 → Bool, ∃ j, c < mu j ∧
    ((∀ k, 0 < sg (p k) * ⟪x j, u (i k)⟫) ∨ (∀ k, 0 < -(sg (p k) * ⟪x j, u (i k)⟫)))

lemma sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

lemma pm {a : ℝ} (h : a^2 = 1) : a = 1 ∨ a = -1 := by
  have : (a - 1) * (a + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith

lemma li_ne (w : Fin 3 → E) (h : LinearIndependent ℝ w) (a b : Fin 3) (hab : a ≠ b) (s t : ℝ)
    (hs : s ≠ 0) : s • w a + t • w b ≠ 0 := by
  intro h0
  have := Fintype.linearIndependent_iff.1 h (Pi.single a s + Pi.single b t)
    (by simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, h0]) a
  simp [hab] at this
  exact hs this

/-- Either all patterns occur, or three heavy `x` are pairwise orthogonal. -/
lemma dichotomy {lam : Fin 10 → ℝ} {u : Fin 10 → E} {mu : Fin 10 → ℝ} {x : Fin 10 → E} {κ : ℝ}
    (hκ : 0 < κ) (hspan : ∀ a : E, (∀ i, 0 < lam i → ⟪u i, a⟫ = 0) → a = 0)
    (hmu0 : ∀ j, 0 ≤ mu j)
    (hmu : ∀ v w : E, ∑ j, mu j * (⟪x j, v⟫ * ⟪x j, w⟫) = κ * ⟪v, w⟫)
    (hs : ∀ i j, 0 < lam i → 0 < mu j → ⟪x j, u i⟫^2 = 1) :
    Pat 0 lam u mu x ∨ ∃ j : Fin 3 → Fin 10, (∀ k, 0 < mu (j k)) ∧
      ∀ k l, k ≠ l → ⟪x (j k), x (j l)⟫ = 0 := by
  -- three independent heavy `u`
  obtain ⟨i, hi, hli⟩ : ∃ i : Fin 3 → Fin 10, (∀ k, 0 < lam (i k)) ∧
      LinearIndependent ℝ (fun k => u (i k)) := by
    have htop : Submodule.span ℝ (u '' {i | 0 < lam i}) = ⊤ := by
      rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
      intro a ha
      apply hspan
      intro i hi
      exact (Submodule.mem_orthogonal _ _).1 ha _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    obtain ⟨f, hf, -, hl⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (u '' {i | 0 < lam i})
    have h3 : Module.finrank ℝ (Submodule.span ℝ (u '' {i | 0 < lam i})) = 3 := by
      rw [htop]; simp
    choose g hg hgu using hf
    refine ⟨fun k => g (Fin.cast h3.symm k), fun k => hg _, ?_⟩
    have := hl.comp (Fin.cast h3.symm) (Fin.cast_injective _)
    convert this using 1
    ext1 k; exact hgu _
  by_cases hP : ∀ p : Fin 3 → Bool, ∃ j, 0 < mu j ∧
    ((∀ k, 0 < sg (p k) * ⟪x j, u (i k)⟫) ∨ (∀ k, 0 < -(sg (p k) * ⟪x j, u (i k)⟫)))
  · exact Or.inl ⟨i, hi, hP⟩
  right
  push Not at hP
  obtain ⟨p, hp⟩ := hP
  let v : Fin 3 → E := fun k => sg (p k) • u (i k)
  have hvs : ∀ k j, 0 < mu j → ⟪x j, v k⟫ = 1 ∨ ⟪x j, v k⟫ = -1 := by
    intro k j hj
    apply pm
    simp only [v, inner_smul_right]
    rw [mul_pow, hs _ _ (hi k) hj, sq, sg_sq]; norm_num
  have hvspan : ∀ a : E, (∀ k, ⟪v k, a⟫ = 0) → a = 0 := by
    intro a ha
    have hb : Submodule.span ℝ (Set.range fun k => u (i k)) = ⊤ :=
      hli.span_eq_top_of_card_eq_finrank (by simp)
    have : a ∈ (Submodule.span ℝ (Set.range fun k => u (i k)))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨k, rfl⟩ := hw
        have h1 := ha k
        simp only [v, inner_smul_left, conj_trivial] at h1
        have h2 := sg_sq (p k)
        calc ⟪u (i k), a⟫ = sg (p k) * (sg (p k) * ⟪u (i k), a⟫) := by rw [← mul_assoc, h2, one_mul]
          _ = 0 := by rw [h1, mul_zero]
      | zero => simp
      | add a b _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
      | smul c a _ h1 => rw [inner_smul_left, h1, mul_zero]
    rw [hb] at this
    simpa using this
  -- the pattern of a heavy x has exactly one deviating sign
  have hpat : ∀ j, 0 < mu j →
      (⟪x j, v 1⟫ + ⟪x j, v 2⟫ ≠ 0 ∧ ⟪x j, v 0⟫ + ⟪x j, v 2⟫ = 0 ∧ ⟪x j, v 0⟫ + ⟪x j, v 1⟫ = 0) ∨
      (⟪x j, v 1⟫ + ⟪x j, v 2⟫ = 0 ∧ ⟪x j, v 0⟫ + ⟪x j, v 2⟫ ≠ 0 ∧ ⟪x j, v 0⟫ + ⟪x j, v 1⟫ = 0) ∨
      (⟪x j, v 1⟫ + ⟪x j, v 2⟫ = 0 ∧ ⟪x j, v 0⟫ + ⟪x j, v 2⟫ = 0 ∧ ⟪x j, v 0⟫ + ⟪x j, v 1⟫ ≠ 0) := by
    intro j hj
    obtain ⟨⟨k1, h1⟩, ⟨k2, h2⟩⟩ := hp j hj
    have e : ∀ k, sg (p k) * ⟪x j, u (i k)⟫ = ⟪x j, v k⟫ := fun k => by
      simp only [v, inner_smul_right]
    rw [e] at h1 h2
    have a0 := hvs 0 j hj
    have a1 := hvs 1 j hj
    have a2 := hvs 2 j hj
    rcases a0 with a0 | a0 <;> rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;>
      simp only [a0, a1, a2] <;> norm_num <;>
      fin_cases k1 <;> fin_cases k2 <;> simp at h1 h2 <;> linarith
  let z : Fin 3 → E := ![v 1 + v 2, v 0 + v 2, v 0 + v 1]
  have z0 : z 0 = v 1 + v 2 := rfl
  have z1 : z 1 = v 0 + v 2 := rfl
  have z2 : z 2 = v 0 + v 1 := rfl
  have hz : ∀ j, 0 < mu j → ∀ k l, k ≠ l → ⟪x j, z k⟫ * ⟪x j, z l⟫ = 0 := by
    intro j hj k l hkl
    have := hpat j hj
    fin_cases k <;> fin_cases l <;> simp at hkl <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, z0, z1, z2, inner_add_right] <;>
      rcases this with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> simp [a, b, c]
  have hzo : ∀ k l, k ≠ l → ⟪z k, z l⟫ = 0 := by
    intro k l hkl
    have h1 := hmu (z k) (z l)
    rw [Finset.sum_eq_zero] at h1
    · have := h1.symm
      simpa [hκ.ne'] using this
    · intro j _
      rcases (hmu0 j).lt_or_eq with h | h
      · rw [hz j h k l hkl, mul_zero]
      · rw [← h, zero_mul]
  have hzspan : ∀ a : E, (∀ k, ⟪z k, a⟫ = 0) → a = 0 := by
    intro a ha
    have h0 := ha 0
    have h1 := ha 1
    have h2 := ha 2
    rw [z0, inner_add_left] at h0
    rw [z1, inner_add_left] at h1
    rw [z2, inner_add_left] at h2
    apply hvspan
    intro k
    fin_cases k <;> simp <;> linarith
  have hzne : ∀ k, z k ≠ 0 := by
    intro k hk
    -- then the two other `z` cannot span
    have hv0 : ∀ a b : Fin 3, a ≠ b → v a + v b ≠ 0 := by
      intro a b hab h
      refine li_ne _ hli a b hab (sg (p a)) (sg (p b)) ?_ h
      intro h1
      have := sg_sq (p a)
      rw [h1] at this; norm_num at this
    fin_cases k
    · exact hv0 1 2 (by decide) hk
    · exact hv0 0 2 (by decide) hk
    · exact hv0 0 1 (by decide) hk
  -- a heavy x not orthogonal to z k
  have hex : ∀ k, ∃ j, 0 < mu j ∧ ⟪x j, z k⟫ ≠ 0 := by
    intro k
    by_contra hcon
    push Not at hcon
    have h1 := hmu (z k) (z k)
    rw [Finset.sum_eq_zero] at h1
    · have h2 : ⟪z k, z k⟫ = 0 := by
        have := h1.symm
        simpa [hκ.ne'] using this
      exact hzne k (inner_self_eq_zero.1 h2)
    · intro j _
      rcases (hmu0 j).lt_or_eq with h | h
      · rw [hcon j h]; simp
      · rw [← h, zero_mul]
  choose j hj hjz using hex
  have hoth : ∀ k l, l ≠ k → ⟪x (j k), z l⟫ = 0 := by
    intro k l hkl
    rcases mul_eq_zero.1 (hz (j k) (hj k) l k hkl) with h | h
    · exact h
    · exact absurd h (hjz k)
  have hcol : ∀ k, x (j k) = (⟪x (j k), z k⟫ / ⟪z k, z k⟫) • z k := by
    intro k
    rw [← sub_eq_zero]
    apply hzspan
    intro l
    rw [inner_sub_right, inner_smul_right, real_inner_comm]
    by_cases h : l = k
    · subst h
      have : ⟪z l, z l⟫ ≠ 0 := fun h => hzne l (inner_self_eq_zero.1 h)
      field_simp; ring
    · rw [hoth k l h, hzo l k h]; simp
  refine ⟨j, hj, fun k l hkl => ?_⟩
  rw [hcol k, hcol l, inner_smul_left, inner_smul_right, hzo k l hkl]; simp

/-- Equality case at the level of certificates. -/
lemma exact_pat {r : ℝ} {lam : Fin 10 → ℝ} {u : Fin 10 → E} {mu : Fin 10 → ℝ} {x : Fin 10 → E}
    (h : Cert r lam u mu x) (hr : r^2 = 3) : Pat 0 lam u mu x ∨ Pat 0 mu x lam u := by
  have hs : ∀ i j, 0 < lam i → 0 < mu j → ⟪x j, u i⟫^2 = 1 := by
    intro i j hi hj
    have h1 := pair_le h i j
    rw [hr] at h1
    have h2 := sq_le h i j
    by_contra hne
    have : 0 < 1 - ⟪x j, u i⟫^2 := by
      rcases h2.lt_or_eq with h3 | h3
      · linarith
      · exact absurd h3 hne
    have := mul_pos hi (mul_pos hj this)
    linarith
  have span_of : ∀ {κ : ℝ} (w : Fin 10 → ℝ) (y : Fin 10 → E), 0 < κ → (∀ j, 0 ≤ w j) →
      (∀ v v' : E, ∑ j, w j * (⟪y j, v⟫ * ⟪y j, v'⟫) = κ * ⟪v, v'⟫) →
      ∀ a : E, (∀ i, 0 < w i → ⟪y i, a⟫ = 0) → a = 0 := by
    intro κ w y hκ hw hd a ha
    have h1 := hd a a
    rw [Finset.sum_eq_zero] at h1
    · have : ⟪a, a⟫ = 0 := by
        have := h1.symm
        simpa [hκ.ne'] using this
      exact inner_self_eq_zero.1 this
    · intro j _
      rcases (hw j).lt_or_eq with h | h
      · rw [ha j h]; simp
      · rw [← h, zero_mul]
  have su := span_of lam u (by norm_num) h.lam0 (exact_lam h hr)
  have sx := span_of mu x (by norm_num) h.mu0 (exact_mu h hr)
  rcases dichotomy (by norm_num) su h.mu0 (exact_mu h hr) hs with h1 | ⟨j, hj, hjo⟩
  · exact Or.inl h1
  rcases dichotomy (lam := mu) (u := x) (mu := lam) (x := u) (by norm_num) sx h.lam0
    (exact_lam h hr) (fun i j hi hj => by rw [real_inner_comm]; exact hs j i hj hi) with
    h1 | ⟨i, hi, hio⟩
  · exact Or.inr h1
  exfalso
  have hon : Orthonormal ℝ (fun k => u (i k)) := ⟨fun k => h.hu _, fun k l hkl => hio k l hkl⟩
  let b : OrthonormalBasis (Fin 3) ℝ E := OrthonormalBasis.mk hon (by
    rw [hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)])
  have hb : ∀ k, b k = u (i k) := fun k => by simp [b]
  have h1 := b.sum_inner_mul_inner (x (j 0)) (x (j 1))
  rw [hjo 0 1 (by decide)] at h1
  simp only [Fin.sum_univ_three, hb] at h1
  have key : ∀ k, ⟪x (j 0), u (i k)⟫ * ⟪u (i k), x (j 1)⟫ = 1 ∨
      ⟪x (j 0), u (i k)⟫ * ⟪u (i k), x (j 1)⟫ = -1 := by
    intro k
    apply pm
    rw [mul_pow, hs _ _ (hi k) (hj 0), real_inner_comm, hs _ _ (hi k) (hj 1)]; norm_num
  rcases key 0 with h0 | h0 <;> rcases key 1 with h2 | h2 <;> rcases key 2 with h3 | h3 <;>
    rw [h0, h2, h3] at h1 <;> norm_num at h1

lemma pat_ev {lam : ℕ → Fin 10 → ℝ} {u : ℕ → Fin 10 → E} {mu : ℕ → Fin 10 → ℝ}
    {x : ℕ → Fin 10 → E} {lam0 : Fin 10 → ℝ} {u0 : Fin 10 → E} {mu0 : Fin 10 → ℝ}
    {x0 : Fin 10 → E} {δ : ℕ → ℝ} (h1 : Tendsto lam atTop (𝓝 lam0)) (h2 : Tendsto u atTop (𝓝 u0))
    (h3 : Tendsto mu atTop (𝓝 mu0)) (h4 : Tendsto x atTop (𝓝 x0)) (hδ : Tendsto δ atTop (𝓝 0))
    (h : Pat 0 lam0 u0 mu0 x0) : ∀ᶠ n in atTop, Pat (δ n) (lam n) (u n) (mu n) (x n) := by
  rw [tendsto_pi_nhds] at h1 h2 h3 h4
  obtain ⟨i, hi, hp⟩ := h
  have e1 : ∀ᶠ n in atTop, ∀ k, δ n < lam n (i k) :=
    eventually_all.2 fun k => hδ.eventually_lt (h1 _) (hi k)
  have e2 : ∀ᶠ n in atTop, ∀ p : Fin 3 → Bool, ∃ j, δ n < mu n j ∧
    ((∀ k, 0 < sg (p k) * ⟪x n j, u n (i k)⟫) ∨ (∀ k, 0 < -(sg (p k) * ⟪x n j, u n (i k)⟫))) := by
    refine eventually_all.2 fun p => ?_
    obtain ⟨j, hj, hpj⟩ := hp p
    have e3 := hδ.eventually_lt (h3 j) hj
    have t : ∀ k, Tendsto (fun n => sg (p k) * ⟪x n j, u n (i k)⟫) atTop
        (𝓝 (sg (p k) * ⟪x0 j, u0 (i k)⟫)) := fun k => ((h4 j).inner (h2 _)).const_mul _
    rcases hpj with hpj | hpj
    · have e4 : ∀ᶠ n in atTop, ∀ k, 0 < sg (p k) * ⟪x n j, u n (i k)⟫ :=
        eventually_all.2 fun k => (t k).eventually_const_lt (hpj k)
      filter_upwards [e3, e4] with n a b using ⟨j, a, Or.inl b⟩
    · have e4 : ∀ᶠ n in atTop, ∀ k, 0 < -(sg (p k) * ⟪x n j, u n (i k)⟫) :=
        eventually_all.2 fun k => (t k).neg.eventually_const_lt (hpj k)
      filter_upwards [e3, e4] with n a b using ⟨j, a, Or.inr b⟩
  filter_upwards [e1, e2] with n a b using ⟨i, a, b⟩

/-- The space of tuples. -/
abbrev PP := ℝ × (Fin 10 → ℝ) × (Fin 10 → E) × (Fin 10 → ℝ) × (Fin 10 → E)

/-- Compactness: near-extremal certificates carry a full sign pattern on heavy points. -/
lemma near_pat : ∃ c > 0, ∀ (r : ℝ) (lam : Fin 10 → ℝ) (u : Fin 10 → E) (mu : Fin 10 → ℝ)
    (x : Fin 10 → E), Cert r lam u mu x → √3 - c ≤ r → Pat c lam u mu x ∨ Pat c mu x lam u := by
  by_contra hcon
  push Not at hcon
  let δ : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose r lam u mu x hC hr h1 h2 using fun n : ℕ => hcon (δ n) (by positivity)
  let y : ℕ → PP := fun n => (r n, lam n, u n, mu n, x n)
  have w1 : ∀ (w : Fin 10 → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → ∀ i, w i ≤ 1 := by
    intro w hw hs i
    rw [← hs]; exact Finset.single_le_sum (fun i _ => hw i) (Finset.mem_univ i)
  have hr2 : ∀ n, r n ≤ √3 := fun n => Real.le_sqrt_of_sq_le (rad_sq_le (hC n))
  have hy : ∀ n, y n ∈ (Set.Icc 0 √3 ×ˢ (Set.univ.pi fun _ => Set.Icc 0 1) ×ˢ
      (Set.univ.pi fun _ => Metric.closedBall 0 1) ×ˢ (Set.univ.pi fun _ => Set.Icc 0 1) ×ˢ
      (Set.univ.pi fun _ => Metric.closedBall 0 √3) : Set PP) := by
    intro n
    have h := hC n
    refine ⟨⟨rad_nonneg h, hr2 n⟩, fun i _ => ⟨h.lam0 i, w1 _ h.lam0 h.lam1 i⟩, fun i _ => ?_,
      fun i _ => ⟨h.mu0 i, w1 _ h.mu0 h.mu1 i⟩, fun i _ => ?_⟩
    · simp [y, h.hu]
    · simpa [y, h.hx] using hr2 n
  have hcomp : IsCompact (Set.Icc 0 √3 ×ˢ (Set.univ.pi fun _ => Set.Icc 0 1) ×ˢ
      (Set.univ.pi fun _ => Metric.closedBall 0 1) ×ˢ (Set.univ.pi fun _ => Set.Icc 0 1) ×ˢ
      (Set.univ.pi fun _ => Metric.closedBall 0 √3) : Set PP) :=
    isCompact_Icc.prod ((isCompact_univ_pi fun _ => isCompact_Icc).prod
      ((isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod
      ((isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_closedBall _ _))))
  obtain ⟨⟨r0, lam0, u0, mu0, x0⟩, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hy
  have hcl : IsClosed {p : PP | Cert p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2} := by
    have : {p : PP | Cert p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2} =
        {p : PP | ∀ i, 0 ≤ p.2.1 i} ∩ {p | ∀ i, 0 ≤ p.2.2.2.1 i} ∩ {p | ∑ i, p.2.1 i = 1} ∩
        {p | ∑ i, p.2.2.2.1 i = 1} ∩ {p | ∀ i, ‖p.2.2.1 i‖ = 1} ∩ {p | ∀ i, ‖p.2.2.2.2 i‖ = p.1} ∩
        {p | ∀ i j, |⟪p.2.2.2.2 j, p.2.2.1 i⟫| ≤ 1} ∩
        {p | ∀ a b, ∑ j, p.2.2.2.1 j * (p.2.2.2.2 j a * p.2.2.2.2 j b) =
          p.1^2 * ∑ i, p.2.1 i * (p.2.2.1 i a * p.2.2.1 i b)} := by
      ext p
      constructor
      · rintro ⟨a, b, c, d, e, f, g, h⟩; exact ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩
      · rintro ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩; exact ⟨a, b, c, d, e, f, g, h⟩
    rw [this]
    simp only [Set.ofPred_forall]
    refine ((((((IsClosed.inter ?_ ?_).inter ?_).inter ?_).inter ?_).inter ?_).inter ?_).inter ?_
    · exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (by fun_prop) (by fun_prop)
  have hC0 : Cert r0 lam0 u0 mu0 x0 := hcl.mem_of_tendsto hlim (Eventually.of_forall fun n => hC (φ n))
  have t1 := (continuous_fst.tendsto _).comp hlim
  have t2 := ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have t3 := ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hlim
  have t4 := ((continuous_fst.comp (continuous_snd.comp
    (continuous_snd.comp continuous_snd))).tendsto _).comp hlim
  have t5 := ((continuous_snd.comp (continuous_snd.comp
    (continuous_snd.comp continuous_snd))).tendsto _).comp hlim
  have hδ' := hδ.comp hφ.tendsto_atTop
  have hr0 : r0 = √3 := by
    apply le_antisymm (Real.le_sqrt_of_sq_le (rad_sq_le hC0))
    have : Tendsto (fun n => √3 - δ (φ n)) atTop (𝓝 (√3 - 0)) := tendsto_const_nhds.sub hδ'
    rw [sub_zero] at this
    exact le_of_tendsto_of_tendsto' this t1 fun n => hr (φ n)
  rcases exact_pat hC0 (by rw [hr0]; norm_num) with h | h
  · obtain ⟨n, hn⟩ := (pat_ev t2 t3 t4 t5 hδ' h).exists
    exact h1 _ hn
  · obtain ⟨n, hn⟩ := (pat_ev t4 t5 t2 t3 hδ' h).exists
    exact h2 _ hn

end Swarm
