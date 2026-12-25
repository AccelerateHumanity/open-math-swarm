/-! ### Young symmetrizers and the scalar by which a central element acts -/

section core
variable {n : ℕ} (ζ : n.Partition)

/-- Row-preserving permutations. -/
def IsP (p : Perm (Fin n)) : Prop := ∀ a, row ζ (p a) = row ζ a
/-- Column-preserving permutations. -/
def IsQ (q : Perm (Fin n)) : Prop := ∀ a, col ζ (q a) = col ζ a

/-- complex sign -/
noncomputable def sg (q : Perm (Fin n)) : ℂ := ((Perm.sign q : ℤ) : ℂ)

theorem sg_mul (p q : Perm (Fin n)) : sg (p * q) = sg p * sg q := by simp [sg]
theorem sg_inv (p : Perm (Fin n)) : sg p⁻¹ = sg p := by simp [sg]
theorem sg_one : sg (1 : Perm (Fin n)) = 1 := by simp [sg]
theorem sg_sq (p : Perm (Fin n)) : sg p * sg p = 1 := by
  rcases Int.units_eq_one_or (Perm.sign p) with h | h <;> simp [sg, h]
theorem sg_swap {a b : Fin n} (h : a ≠ b) : sg (swap a b) = -1 := by simp [sg, Perm.sign_swap h]

variable {ζ}
theorem IsP.mul {p q} (hp : IsP ζ p) (hq : IsP ζ q) : IsP ζ (p * q) := fun a => by
  rw [Perm.mul_apply, hp, hq]
theorem IsQ.mul {p q} (hp : IsQ ζ p) (hq : IsQ ζ q) : IsQ ζ (p * q) := fun a => by
  rw [Perm.mul_apply, hp, hq]
theorem IsP.inv {p} (hp : IsP ζ p) : IsP ζ p⁻¹ := fun a => by
  have := hp (p⁻¹ a); rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at this; exact this.symm
theorem IsQ.inv {p} (hp : IsQ ζ p) : IsQ ζ p⁻¹ := fun a => by
  have := hp (p⁻¹ a); rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at this; exact this.symm

theorem rc_inj {a b : Fin n} (h1 : row ζ a = row ζ b) (h2 : col ζ a = col ζ b) : a = b := by
  apply (tableau ζ).injective
  unfold row at h1; unfold col at h2
  rcases ha : tableau ζ a with ⟨i, j⟩
  rcases hb : tableau ζ b with ⟨i', j'⟩
  rw [ha, hb] at h1 h2
  obtain rfl : i = i' := Fin.ext h1
  obtain rfl : j = j' := Fin.ext h2
  rfl

theorem PQ_one {g} (hp : IsP ζ g) (hq : IsQ ζ g) : g = 1 := by
  ext a; rw [rc_inj (hp a) (hq a)]; rfl

variable (ζ)

/-- `x` transforms like the Young symmetrizer. -/
def Semi (x : MonoidAlgebra ℂ (Perm (Fin n))) : Prop :=
  ∀ p q g, IsP ζ p → IsQ ζ q → x.coeff (p * g * q) = sg q * x.coeff g

/-- Combinatorial property of the shape -/
def Cover : Prop := ∀ g : Perm (Fin n), (∃ p q, IsP ζ p ∧ IsQ ζ q ∧ g = p * q) ∨
  (∃ a b, a ≠ b ∧ row ζ (g a) = row ζ (g b) ∧ col ζ a = col ζ b)

variable {ζ}

theorem IsP_swap {a b : Fin n} (h : row ζ a = row ζ b) : IsP ζ (swap a b) := by
  intro c; by_cases h1 : c = a
  · subst h1; simp [h]
  by_cases h2 : c = b
  · subst h2; simp [h]
  rw [swap_apply_of_ne_of_ne h1 h2]
theorem IsQ_swap {a b : Fin n} (h : col ζ a = col ζ b) : IsQ ζ (swap a b) := by
  intro c; by_cases h1 : c = a
  · subst h1; simp [h]
  by_cases h2 : c = b
  · subst h2; simp [h]
  rw [swap_apply_of_ne_of_ne h1 h2]

theorem Semi.zero {x} (hx : Semi ζ x) {g : Perm (Fin n)}
    (h : ∃ a b, a ≠ b ∧ row ζ (g a) = row ζ (g b) ∧ col ζ a = col ζ b) : x.coeff g = 0 := by
  obtain ⟨a, b, hab, hr, hc⟩ := h
  have := hx (swap (g a) (g b)) (swap a b) g (IsP_swap hr) (IsQ_swap hc)
  rw [sg_swap hab, Equiv.swap_apply_apply] at this
  have e : g * swap a b * g⁻¹ * g * swap a b = g := by
    rw [inv_mul_cancel_right, mul_assoc, swap_mul_self, mul_one]
  rw [e] at this
  linear_combination this / 2

theorem Semi.pq {x} (hx : Semi ζ x) {p q : Perm (Fin n)} (hp : IsP ζ p) (hq : IsQ ζ q) :
    x.coeff (p * q) = sg q * x.coeff 1 := by
  have := hx p q 1 hp hq; rwa [mul_one] at this

theorem Semi.eq_smul (hC : Cover ζ) {x y} (hx : Semi ζ x) (hy : Semi ζ y) (h1 : y.coeff 1 = 1) :
    x = x.coeff 1 • y := by
  apply MonoidAlgebra.ext
  ext g
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  rcases hC g with ⟨p, q, hp, hq, rfl⟩ | h
  · rw [hx.pq hp hq, hy.pq hp hq, h1]; ring
  · rw [hx.zero h, hy.zero h, mul_zero]

theorem coeff_y (g : Perm (Fin n)) : (youngSymmetrizer ζ).coeff g =
    open Classical in ∑ p : Perm (Fin n) with IsP ζ p, if IsQ ζ (p⁻¹ * g) then sg (p⁻¹ * g) else 0 := by
  classical
  unfold youngSymmetrizer
  rw [Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr (by first | rfl | (ext a; exact Finset.mem_filter.trans Finset.mem_filter.symm)) fun p _ => ?_
  rw [MonoidAlgebra.coeff_single_mul_apply, one_mul, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  simp [IsQ, sg]

theorem semi_y : Semi ζ (youngSymmetrizer ζ) := by
  classical
  intro p q g hp hq
  rw [coeff_y, coeff_y, Finset.mul_sum]
  refine Finset.sum_bij' (fun a _ => p⁻¹ * a) (fun a _ => p * a) ?_ ?_ ?_ ?_ ?_
  · intro a ha; simp only [mem_filter, mem_univ, true_and] at ha ⊢; exact hp.inv.mul ha
  · intro a ha; simp only [mem_filter, mem_univ, true_and] at ha ⊢; exact hp.mul ha
  · intro a _; simp
  · intro a _; simp
  · intro a _
    have e : a⁻¹ * (p * g * q) = ((p⁻¹ * a)⁻¹ * g) * q := by group
    rw [e]
    have : IsQ ζ (((p⁻¹ * a)⁻¹ * g) * q) ↔ IsQ ζ ((p⁻¹ * a)⁻¹ * g) :=
      ⟨fun h => by have := h.mul hq.inv; rwa [mul_inv_cancel_right] at this, fun h => h.mul hq⟩
    simp only [this]
    split_ifs
    · rw [sg_mul, mul_comm]
    · simp

theorem y_one : (youngSymmetrizer ζ).coeff 1 = 1 := by
  classical
  rw [coeff_y, Finset.sum_eq_single 1]
  · rw [ite_eq_left (show IsQ ζ _ from fun a => by simp)]; simp [sg_one]
  · intro p hp h1
    simp only [mem_filter, mem_univ, true_and] at hp
    rw [ite_eq_right]
    intro h
    rw [mul_one] at h
    exact h1 (inv_eq_one.1 (PQ_one hp.inv h))
  · intro h; exact absurd (by simp; intro a; rfl) h

/-- the class sum -/
noncomputable def zsum (C : Finset (Perm (Fin n))) : MonoidAlgebra ℂ (Perm (Fin n)) :=
  ∑ s ∈ C, MonoidAlgebra.single s 1

/-- conjugation invariant -/
def ConjInv (C : Finset (Perm (Fin n))) : Prop := ∀ g s, s ∈ C → g * s * g⁻¹ ∈ C

theorem coeff_z (C : Finset (Perm (Fin n))) (x : MonoidAlgebra ℂ (Perm (Fin n))) (g) :
    (zsum C * x).coeff g = ∑ s ∈ C, x.coeff (s⁻¹ * g) := by
  unfold zsum
  rw [Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp

theorem sum_conj {C : Finset (Perm (Fin n))} (hC : ConjInv C) (p : Perm (Fin n))
    (f : Perm (Fin n) → ℂ) : ∑ s ∈ C, f (p * s * p⁻¹) = ∑ s ∈ C, f s := by
  refine Finset.sum_bij' (fun a _ => p * a * p⁻¹) (fun a _ => p⁻¹ * a * p) ?_ ?_ ?_ ?_ ?_
  · intro a ha; exact hC p a ha
  · intro a ha; have := hC p⁻¹ a ha; rwa [inv_inv] at this
  · intro a _; group
  · intro a _; group
  · intro a _; rfl

theorem semi_z {C : Finset (Perm (Fin n))} (hC : ConjInv C) {x} (hx : Semi ζ x) :
    Semi ζ (zsum C * x) := by
  intro p q g hp hq
  rw [coeff_z, coeff_z, Finset.mul_sum, ← sum_conj hC p]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← hx p q _ hp hq]
  congr 1; group

theorem z_comm {C : Finset (Perm (Fin n))} (hC : ConjInv C) (x) : zsum C * x = x * zsum C := by
  apply MonoidAlgebra.ext
  ext g
  rw [coeff_z]
  unfold zsum
  rw [Finset.mul_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_mul_single_apply, mul_one]
  rw [← sum_conj hC g⁻¹ (fun s => x.coeff (g * s⁻¹))]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1; group

theorem cycles_conj (I : Finset ℕ) : ConjInv (cycles n I) := by
  classical
  intro g s hs
  simp only [cycles, mem_filter, mem_univ, true_and] at hs ⊢
  refine ⟨hs.1.conj, ?_⟩
  rw [Perm.card_support_conj]; exact hs.2

theorem eigenvalue_eq (hC : Cover ζ) (I : Finset ℕ) :
    eigenvalue ζ I = (∑ s ∈ cycles n I, (youngSymmetrizer ζ).coeff s⁻¹).re := by
  set y := youngSymmetrizer ζ with hy
  set C := cycles n I with hCC
  set μ : ℂ := ∑ s ∈ C, y.coeff s⁻¹ with hμ
  have hz : zsum C * y = μ • y := by
    have h := Semi.eq_smul hC (semi_z (cycles_conj I) (semi_y (ζ := ζ))) semi_y y_one
    rw [coeff_z] at h
    simpa only [mul_one] using h
  have hsum : ∑ s ∈ C, spechtRep ζ s = μ • (1 : specht ζ →ₗ[ℂ] specht ζ) := by
    ext ⟨x, hx⟩ : 2
    obtain ⟨w, rfl⟩ := hx
    have e1 : ((∑ s ∈ C, spechtRep ζ s) ⟨LinearMap.mulRight ℂ (youngSymmetrizer ζ) w, ⟨w, rfl⟩⟩ :
        MonoidAlgebra ℂ (Perm (Fin n))) = zsum C * (w * y) := by
      rw [LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum, zsum, Finset.sum_mul]
      rfl
    rw [e1, ← mul_assoc, z_comm (cycles_conj I), mul_assoc, hz, mul_smul_comm]
    rfl
  have hne : (Module.finrank ℂ (specht ζ) : ℂ) ≠ 0 := by
    have : Nontrivial (specht ζ) := by
      refine ⟨⟨⟨y, 1, by simp [hy]⟩, 0, ?_⟩⟩
      intro h
      have h' : y = 0 := congrArg Subtype.val h
      have h1 := y_one (ζ := ζ)
      rw [← hy, h'] at h1
      simp at h1
    exact_mod_cast (Module.finrank_pos (R := ℂ) (M := specht ζ)).ne'
  have h1 : chi ζ 1 = Module.finrank ℂ (specht ζ) := by
    unfold chi Representation.character
    rw [map_one]; exact LinearMap.trace_one _ _
  have h2 : ∑ s ∈ C, chi ζ s = μ * Module.finrank ℂ (specht ζ) := by
    unfold chi Representation.character
    rw [← map_sum, hsum, map_smul, LinearMap.trace_one, smul_eq_mul]
  unfold eigenvalue
  rw [← hCC, h1, h2, mul_div_cancel_right₀ _ hne]

end core

