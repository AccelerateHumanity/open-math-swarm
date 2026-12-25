s=open('A.lean').read()
s=s.replace("""rw [hq', h3, Perm.inv_apply_self, mul_assoc]
        change q = q * (swap (q.symm x) x * swap (q.symm x) x)
        rw [swap_mul_self, mul_one]""","""have h4 : q⁻¹ (q x) = x := q.symm_apply_apply x
        rw [hq', h3, h4, mul_assoc]
        change q = q * (swap (q.symm x) x * swap (q.symm x) x)
        rw [swap_mul_self, mul_one]""")
s=s.replace("    conv_rhs => rw [← e, mul_assoc, mul_assoc, coeff_single_mul']\n    simp [mul_assoc]","    change (rs r * x * cs c).coeff (p * g) = (rs r * x * cs c).coeff g\n    conv_rhs => rw [← e, mul_assoc, mul_assoc, coeff_single_mul']\n    simp [mul_assoc]")
s=s.replace("have hR : F.restrict (fun x _ => hF x) = (Algebra","have hR : (F.restrict (p := S.restrictScalars ℂ) (q := S.restrictScalars ℂ) (fun x _ => hF x) :\n      S →ₗ[ℂ] S) = (Algebra")
s=s.replace("(MonoidAlgebra.single 1 (1 : ℂ))) =","(MonoidAlgebra.single (1 : Perm (Fin n)) (1 : ℂ))) =")
open('A.lean','w').write(s)
