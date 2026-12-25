import sys
s=open('defs.txt').read()
s=s.replace("""      MvPolynomial.mkDerivation ℂ (fun i => algebraMap ℂ (RatFun n) (v i)) p := by
  sorry""","""      MvPolynomial.mkDerivation ℂ (fun i => algebraMap ℂ (RatFun n) (v i)) p := by
  show ((MvPolynomial.mkDerivation ℂ (fun i => algebraMap ℂ (RatFun n) (v i))).liftKaehlerDifferential.liftBaseChange
      (RatFun n)) ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ (Poly n) (RatFun n)).symm
        (KaehlerDifferential.D ℂ (RatFun n) (algebraMap _ _ p))) = _
  have h : (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ (Poly n) (RatFun n)).symm
        (KaehlerDifferential.D ℂ (RatFun n) (algebraMap _ _ p)) =
      1 ⊗ₜ KaehlerDifferential.D ℂ (Poly n) p := by
    rw [LinearEquiv.symm_apply_eq]
    simp
  rw [h]
  simp""")
s=s.replace("""rfl)⟩ (by sorry)""","""rfl)⟩ (by sorry)""")
s=s.replace("""  Polynomial.eval₂RingHom' ((fnH W α B).comp (algebraMap ℂ B))
    ⟨cc W, Subring.subset_closure (Or.inr (Or.inr rfl))⟩ (by sorry)""","""  Polynomial.eval₂RingHom' ((fnH W α B).comp (algebraMap ℂ B))
    ⟨cc W, Subring.subset_closure (Or.inr (Or.inr rfl))⟩
    (fun a => Subtype.ext (cc_comm W _).symm)""")
s=s.replace("""(kWH W α B))
    (by sorry)""","""(kWH W α B))
    (fun r f a => kWH_smul W α B r f a)""")
s=s.replace("/-- The map `i : O_X ⊗ 𝐤W → H°_c(X, W)` over","""lemma kWH_smul (r : ℂ) (f : B) (a : MonoidAlgebra (Polynomial ℂ) W) :
    fnH W α B (r • f) * kWH W α B a = fnH W α B f * kWH W α B (r • a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [smul_zero, (kWH W α B).map_zero, mul_zero, mul_zero]
  | add a b ha hb => rw [smul_add, (kWH W α B).map_add, (kWH W α B).map_add, mul_add, mul_add, ha, hb]
  | single w p =>
    rw [MonoidAlgebra.smul_single]
    show fnH W α B (r • f) * MonoidAlgebra.liftNC _ _ _ = fnH W α B f * MonoidAlgebra.liftNC _ _ _
    rw [MonoidAlgebra.liftNC_single, MonoidAlgebra.liftNC_single]
    show fnH W α B (r • f) * (parH W α B p * grpH W α B w) =
      fnH W α B f * (parH W α B (r • p) * grpH W α B w)
    rw [Polynomial.smul_eq_C_mul, map_mul, Algebra.smul_def, mul_comm, map_mul]
    have : parH W α B (Polynomial.C r) = fnH W α B (algebraMap ℂ B r) :=\n      Polynomial.eval₂_C _ _
    rw [this]
    simp only [mul_assoc]

/-- The map `i : O_X ⊗ 𝐤W → H°_c(X, W)` over""",1)
# PRESHEAF
s=s.replace("`ρ_U` is `O_X(U)`-linear and bijective. -/","`ρ_U` is `O_X(U)`-linear and bijective. (As `O_X ⊗ 𝐤W` is a sheaf on this basis, the quotients\n`M_{0,c}(U)` below then form a sheaf on it, namely `M_{0,c}`.) -/")
# move cc_comm lemma before Dunkl section
a1=open('a1.txt').read()
i=a1.index("lemma cc_comm"); j=a1.index("lemma grp_mul_grp")
cc=a1[i:j]; a1=a1[:i]+a1[j:]
s=s.replace("/-- The constant vector field `∂_v` on `V`,","lemma cc_comm {n : ℕ} (W : Subgroup (Gl n)) "+cc[len("lemma cc_comm "):]+"/-- The constant vector field `∂_v` on `V`,",1)
out=s+a1
for f in sys.argv[1:]: out+=open(f).read()
open('P1.lean','w').write(out+"\nend\nend Swarm\n")
