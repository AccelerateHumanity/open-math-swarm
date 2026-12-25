import Mathlib
namespace Swarm

/-- Pairs of elements of a finite set `S` of `t` naturals whose shifted sum lies in `S`:
at most `(3t²+1)/4`. -/
lemma pairs_bound (S : Finset ℕ) (A B : ℕ) :
    4 * ((S ×ˢ S).filter (fun p => ∃ c ∈ S, p.1 + p.2 + A = c + B)).card ≤ 3 * S.card ^ 2 + 1 := by
  classical
  obtain ⟨t, ht⟩ : ∃ t, S.card = t := ⟨_, rfl⟩
  let s : Fin t ↪o ℕ := S.orderEmbOfFin ht
  have hsm : ∀ i j : Fin t, i.1 < j.1 → s i < s j := fun i j h => s.strictMono h
  let W : Finset (Fin t × Fin t) :=
    Finset.univ.filter (fun p => ∃ c ∈ S, s p.1 + s p.2 + A = c + B)
  have h1 : ((S ×ˢ S).filter (fun p => ∃ c ∈ S, p.1 + p.2 + A = c + B)).card ≤ W.card := by
    apply Finset.card_le_card_of_surjOn (fun p : Fin t × Fin t => (s p.1, s p.2))
    rintro ⟨a, b⟩ hab
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hab
    obtain ⟨⟨ha, hb⟩, hc⟩ := hab
    have hr : Set.range s = S := S.range_orderEmbOfFin ht
    have ha' : a ∈ Set.range s := by rw [hr]; exact ha
    have hb' : b ∈ Set.range s := by rw [hr]; exact hb
    obtain ⟨i, rfl⟩ := ha'
    obtain ⟨j, rfl⟩ := hb'
    exact ⟨(i, j), by simpa [W] using hc, rfl⟩
  let h := t / 2
  let F : ℕ → Finset (Fin t × Fin t) :=
    fun l => W.filter (fun p => min p.1.1 (t - 1 - p.2.1) = l)
  let R : Finset (Fin t × Fin t) := Finset.univ.filter (fun p => h ≤ p.1.1 ∧ p.2.1 < t - h)
  have hsub : W ⊆ (Finset.range h).biUnion F ∪ R := by
    intro p hp
    by_cases hl : min p.1.1 (t - 1 - p.2.1) < h
    · refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨_, Finset.mem_range.2 hl, ?_⟩)
      simp [F, hp]
    · refine Finset.mem_union_right _ ?_
      have := p.1.2
      have := p.2.2
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  have hF : ∀ l ∈ Finset.range h, (F l).card ≤ t := by
    intro l _
    rw [← ht]
    apply Finset.card_le_card_of_injOn (fun p => s p.1 + s p.2 + A - B)
    · intro p hp
      simp only [F, W, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_setOf_eq] at hp
      obtain ⟨⟨c, hc, e⟩, _⟩ := hp
      have : s p.1 + s p.2 + A - B = c := by omega
      simpa [this] using hc
    · rintro ⟨i, j⟩ hp ⟨i', j'⟩ hq e
      simp only [F, W, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_setOf_eq] at hp hq
      obtain ⟨⟨c, hc, e1⟩, m1⟩ := hp
      obtain ⟨⟨c', hc', e2⟩, m2⟩ := hq
      simp only at e
      have e3 : s i + s j = s i' + s j' := by omega
      have := i.2; have := j.2; have := i'.2; have := j'.2
      rcases lt_trichotomy i.1 i'.1 with a | a | a <;>
      rcases lt_trichotomy j.1 j'.1 with b | b | b
      · have := hsm _ _ a; have := hsm _ _ b; omega
      · have := hsm _ _ a; have hj : j = j' := Fin.ext b
        subst hj; omega
      · omega
      · have := hsm _ _ b; have hj : i = i' := Fin.ext a
        subst hj; omega
      · exact Prod.ext (Fin.ext a) (Fin.ext b)
      · have := hsm _ _ b; have hj : i = i' := Fin.ext a
        subst hj; omega
      · omega
      · have := hsm _ _ a; have hj : j = j' := Fin.ext b
        subst hj; omega
      · have := hsm _ _ a; have := hsm _ _ b; omega
  have hR : R.card ≤ (t - h) * (t - h) := by
    have : R.card ≤ ((Finset.range (t - h)) ×ˢ (Finset.range (t - h))).card := by
      apply Finset.card_le_card_of_injOn (fun p => (p.1.1 - h, p.2.1))
      · intro p hp
        simp only [R, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp
        have := p.1.2
        simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]
        omega
      · rintro ⟨i, j⟩ hp ⟨i', j'⟩ hq e
        simp only [R, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp hq
        simp only [Prod.mk.injEq] at e
        exact Prod.ext (Fin.ext (by simp only; omega)) (Fin.ext e.2)
    simpa using this
  have hU : ((Finset.range h).biUnion F).card ≤ h * t := by
    simpa using Finset.card_biUnion_le_card_mul (Finset.range h) F t hF
  have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h3 : W.card ≤ h * t + (t - h) * (t - h) := by omega
  rw [ht]
  have hh : t = 2 * h ∨ t = 2 * h + 1 := by omega
  have h4 : 4 * W.card ≤ 3 * t ^ 2 + 1 := by
    generalize h = k at *
    rcases hh with rfl | rfl
    · have : 2 * k - k = k := by omega
      rw [this] at h3; nlinarith
    · have : 2 * k + 1 - k = k + 1 := by omega
      rw [this] at h3; nlinarith
  omega

section perm
variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The permutations that fix every element of `K`. -/
def Fix (K : Finset P) : Finset (Equiv.Perm P) := Finset.univ.filter (fun σ => ∀ p ∈ K, σ p = p)

omit [Fintype P] [DecidableEq P] in
lemma dummy : True := trivial

/-- Averaging over a family of permutations. -/
lemma averaging {ι : Type*} [Fintype ι] (K : Finset P) (τ : ι → Equiv.Perm P)
    (hτ : ∀ i, τ i ∈ Fix K) (Bad : Equiv.Perm P → Prop) [DecidablePred Bad] (b : ℕ)
    (hb : ∀ σ ∈ Fix K, (Finset.univ.filter (fun i => Bad (σ * τ i))).card ≤ b) :
    ((Fix K).filter Bad).card * Fintype.card ι ≤ (Fix K).card * b := by
  have key : ∀ i, ((Fix K).filter (fun σ => Bad (σ * τ i))).card = ((Fix K).filter Bad).card := by
    intro i
    apply Finset.card_bij (fun σ _ => σ * τ i)
    · intro σ hσ
      have := hτ i
      simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and] at hσ this ⊢
      refine ⟨fun p hp => ?_, hσ.2⟩
      rw [Equiv.Perm.mul_apply, this p hp, hσ.1 p hp]
    · intro a _ b _ h; exact mul_right_cancel h
    · intro σ hσ
      have := hτ i
      simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and] at hσ this
      refine ⟨σ * (τ i)⁻¹, ?_, by simp⟩
      simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun p hp => ?_, by simpa using hσ.2⟩
      have h1 : (τ i)⁻¹ p = p := by rw [Equiv.Perm.inv_eq_iff_eq, this p hp]
      rw [Equiv.Perm.mul_apply, h1, hσ.1 p hp]
  calc ((Fix K).filter Bad).card * Fintype.card ι
      = ∑ i : ι, ((Fix K).filter (fun σ => Bad (σ * τ i))).card := by
        simp [key, mul_comm]
    _ = ∑ σ ∈ Fix K, (Finset.univ.filter (fun i => Bad (σ * τ i))).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
    _ ≤ ∑ σ ∈ Fix K, b := Finset.sum_le_sum hb
    _ = _ := by simp

/-- One free position. -/
lemma crude (L : P → ℕ) (hL : Function.Injective L) (K0 K X Y : Finset P) (h0 : K0 ⊆ K)
    (e : P) (he : e ∉ K) (heX : e ∈ X) (hX : X.erase e ⊆ K) (hY : Y ⊆ K) :
    ((Fix K0).filter (fun σ => ∑ p ∈ X, L (σ p) = ∑ p ∈ Y, L (σ p))).card * (Kᶜ).card
      ≤ (Fix K0).card := by
  have := averaging (ι := {x // x ∈ Kᶜ}) K0 (fun i => Equiv.swap e i.1) (by
    intro i
    simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and]
    intro p hp
    apply Equiv.swap_apply_of_ne_of_ne
    · rintro rfl; exact he (h0 hp)
    · rintro rfl; exact (Finset.mem_compl.1 i.2) (h0 hp))
    (fun σ => ∑ p ∈ X, L (σ p) = ∑ p ∈ Y, L (σ p)) 1 (by
    intro σ _
    rw [Finset.card_le_one]
    have hk : ∀ i : {x // x ∈ Kᶜ}, ∀ p ∈ K, Equiv.swap e i.1 p = p := by
      intro i p hp
      apply Equiv.swap_apply_of_ne_of_ne
      · rintro rfl; exact he hp
      · rintro rfl; exact (Finset.mem_compl.1 i.2) hp
    have main : ∀ i : {x // x ∈ Kᶜ},
        ∑ p ∈ X, L ((σ * Equiv.swap e i.1) p) = ∑ p ∈ Y, L ((σ * Equiv.swap e i.1) p) →
        L (σ i.1) + ∑ p ∈ X.erase e, L (σ p) = ∑ p ∈ Y, L (σ p) := by
      intro i hi
      rw [← Finset.add_sum_erase _ _ heX] at hi
      rw [Finset.sum_congr rfl (fun p hp => by
        rw [Equiv.Perm.mul_apply, hk i p (hX hp)] : ∀ p ∈ X.erase e, _ = L (σ p)),
        Finset.sum_congr rfl (fun p hp => by
        rw [Equiv.Perm.mul_apply, hk i p (hY hp)] : ∀ p ∈ Y, _ = L (σ p))] at hi
      simpa using hi
    intro i hi j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have a := main i hi
    have b := main j hj
    exact Subtype.ext (σ.injective (hL (by omega))))
  simpa using this

/-- Three free positions, two of them on the same side. -/
lemma triple (L : P → ℕ) (hL : Function.Injective L) (K0 K X Y : Finset P) (h0 : K0 ⊆ K)
    (e1 e2 e3 : P) (h1 : e1 ∉ K) (h2 : e2 ∉ K) (h3 : e3 ∉ K)
    (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h23 : e2 ≠ e3)
    (hX1 : e1 ∈ X) (hX2 : e2 ∈ X) (hY3 : e3 ∈ Y)
    (hX : (X.erase e1).erase e2 ⊆ K) (hY : Y.erase e3 ⊆ K) :
    4 * (((Fix K0).filter (fun σ => ∑ p ∈ X, L (σ p) = ∑ p ∈ Y, L (σ p))).card *
      ((Kᶜ).card.descFactorial 3))
      ≤ (Fix K0).card * (3 * (Kᶜ).card ^ 2 + 1) := by
  classical
  let U := {x // x ∈ Kᶜ}
  let v : Fin 3 ↪ U := ⟨![⟨e1, by simpa⟩, ⟨e2, by simpa⟩, ⟨e3, by simpa⟩], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Subtype.ext_iff]⟩
  have hex : ∀ w : Fin 3 ↪ U, ∃ τ : Equiv.Perm P,
      (∀ p ∈ K, τ p = p) ∧ ∀ i, τ (v i).1 = (w i).1 := by
    intro w
    obtain ⟨g, hg⟩ := (Equiv.Perm.isMultiplyPretransitive U 3).exists_smul_eq v w
    refine ⟨Equiv.Perm.ofSubtype g, fun p hp => ?_, fun i => ?_⟩
    · exact Equiv.Perm.ofSubtype_apply_of_not_mem g (by simpa using hp)
    · rw [Equiv.Perm.ofSubtype_apply_coe, ← hg]; rfl
  choose τ hτ1 hτ2 using hex
  have := averaging K0 τ (by
    intro i
    simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun p hp => hτ1 i p (h0 hp))
    (fun σ => ∑ p ∈ X, L (σ p) = ∑ p ∈ Y, L (σ p)) ((3 * (Kᶜ).card ^ 2 + 1) / 4) (by
    intro σ _
    let S : Finset ℕ := (Kᶜ).image (fun p => L (σ p))
    have hS : S.card = (Kᶜ).card :=
      Finset.card_image_of_injective _ (hL.comp σ.injective)
    have hp := pairs_bound S (∑ p ∈ (X.erase e1).erase e2, L (σ p)) (∑ p ∈ Y.erase e3, L (σ p))
    rw [hS] at hp
    refine le_trans ?_ ((Nat.le_div_iff_mul_le (by norm_num)).2 (by rw [mul_comm]; exact hp))
    have main : ∀ w : Fin 3 ↪ U,
        ∑ p ∈ X, L ((σ * τ w) p) = ∑ p ∈ Y, L ((σ * τ w) p) →
        L (σ (w 0).1) + L (σ (w 1).1) + ∑ p ∈ (X.erase e1).erase e2, L (σ p)
          = L (σ (w 2).1) + ∑ p ∈ Y.erase e3, L (σ p) := by
      intro w hi
      have t1 : τ w e1 = (w 0).1 := hτ2 w 0
      have t2 : τ w e2 = (w 1).1 := hτ2 w 1
      have t3 : τ w e3 = (w 2).1 := hτ2 w 2
      rw [← Finset.add_sum_erase _ _ hX1, ← Finset.add_sum_erase (X.erase e1) _
        (Finset.mem_erase.2 ⟨h12.symm, hX2⟩), ← Finset.add_sum_erase _ _ hY3] at hi
      rw [Finset.sum_congr rfl (fun p hp => by
        rw [Equiv.Perm.mul_apply, hτ1 w p (hX hp)] :
          ∀ p ∈ (X.erase e1).erase e2, _ = L (σ p)),
        Finset.sum_congr rfl (fun p hp => by
        rw [Equiv.Perm.mul_apply, hτ1 w p (hY hp)] : ∀ p ∈ Y.erase e3, _ = L (σ p))] at hi
      simp only [Equiv.Perm.mul_apply, t1, t2, t3] at hi
      omega
    apply Finset.card_le_card_of_injOn (fun w => (L (σ (w 0).1), L (σ (w 1).1)))
    · intro w hw
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq]
      have mem : ∀ i, L (σ (w i).1) ∈ S := fun i =>
        Finset.mem_image.2 ⟨(w i).1, (w i).2, rfl⟩
      exact ⟨⟨mem 0, mem 1⟩, _, mem 2, main w hw⟩
    · intro w hw w' hw' e
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw hw'
      simp only [Prod.mk.injEq] at e
      have a := main w hw
      have b := main w' hw'
      have e2 : L (σ (w 2).1) = L (σ (w' 2).1) := by omega
      ext i
      apply hL.comp σ.injective
      fin_cases i
      · exact e.1
      · exact e.2
      · exact e2)
  have hc : Fintype.card (Fin 3 ↪ U) = (Kᶜ).card.descFactorial 3 := by
    rw [Fintype.card_embedding_eq]; simp [U]
  rw [hc] at this
  have hd := Nat.div_mul_le_self (3 * (Kᶜ).card ^ 2 + 1) 4
  calc _ ≤ 4 * ((Fix K0).card * ((3 * (Kᶜ).card ^ 2 + 1) / 4)) := by gcongr
    _ = (Fix K0).card * ((3 * (Kᶜ).card ^ 2 + 1) / 4 * 4) := by ring
    _ ≤ _ := by gcongr
end perm

/-- final arithmetic -/
lemma arith (q : ℕ) (hq : 3 ≤ q) :
    5 * (98 * q * (3 * (97 * q + 3) ^ 2 + 1)) ≤ 16 * ((97 * q + 3).descFactorial 3) := by
  have : (97 * q + 3).descFactorial 3 = (97 * q + 3) * (97 * q + 2) * (97 * q + 1) := by
    simp [Nat.descFactorial_succ]; ring
  rw [this]
  nlinarith [mul_le_mul hq hq (by norm_num) (by omega), Nat.mul_le_mul_left (q^2) hq, Nat.mul_le_mul_left q hq]
end Swarm
