
theorem hInt_eval {M : ℕ} {R : Type*} [CommRing R] : True := trivial

-- computation tests
abbrev S5 := Equiv.Perm (Fin 5)
def cfun (r l : Fin 5 → ℕ) (w : S5) : ℤ :=
  ∑ q : S5, if (∀ k, l (q k) = l k) ∧ (∀ k, r ((w * q⁻¹) k) = r k) then (Equiv.Perm.sign q : ℤ) else 0
set_option maxRecDepth 100000 in
theorem k311 : ∑ u : S5, cfun ![0,0,0,1,2] ![0,1,2,0,0] u * cfun ![0,0,0,1,2] ![0,1,2,0,0] u⁻¹ = 20 := by
  decide +kernel
def hess (π : S5) : Prop := ∀ i, (i:ℕ) ≤ (π i : ℕ) + 1
instance : DecidablePred hess := fun _ => by unfold hess; infer_instance
set_option maxRecDepth 100000 in
theorem i311 : ∑ π : S5, (if hess π then ∑ h : S5, cfun ![0,0,0,1,2] ![0,1,2,0,0] (h⁻¹ * π⁻¹ * h) else 0) = 20 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem vn311 : ∀ g : S5, (∃ q : S5, (∀ k, ![0,1,2,0,0] (q k) = (![0,1,2,0,0] k:ℕ)) ∧ (∀ k, ![0,0,0,1,2] ((g * q⁻¹) k) = (![0,0,0,1,2] k:ℕ))) ∨
  ∃ i j : Fin 5, i ≠ j ∧ (![0,0,0,1,2] i:ℕ) = ![0,0,0,1,2] j ∧ (![0,1,2,0,0] (g⁻¹ i):ℕ) = ![0,1,2,0,0] (g⁻¹ j) := by
  decide +kernel
end Swarm
