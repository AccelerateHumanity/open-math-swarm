a=open('partA.lean').read(); b=open('partB.lean').read()
def r(x,y,n=1):
    global b
    assert x in b,x
    b=b.replace(x,y)
r("      unfold ContinuousAt\n      rw [hc, mul_zero]\n","      unfold ContinuousAt\n      simp only [hc, mul_zero]\n")
r("ContinuousLinearMap.mul_apply","mul_apply_eq_comp")
r("simpa using ContinuousLinearMap.norm_id_le","simpa using (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℂ H‖ ≤ 1)")
r("  simp only at this\n  linarith\n\n/-- Scalar spectral","  change |Real.log ‖z‖| ≤ b at this\n  linarith\n\n/-- Scalar spectral")
r("""  calc ∫ z : spectrum ℂ A, p z ∂μ = ∫ z, (toC R z + Complex.I * toC J z) ∂μ := by
        congr 1; ext z; exact""","""  calc ∫ z : spectrum ℂ A, p z ∂μ = ∫ z, (toC R z + Complex.I * toC J z) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        exact""")
r("""    rw [← inner_conj_symm, ← inner_conj_symm (Q f) f]
    exact congrArg _ this""","""    have h2 := congrArg (starRingEnd ℂ) this
    rw [inner_conj_symm, inner_conj_symm] at h2
    exact h2""")
r("have hc := hc1.sub hc2","have hc : ContinuousOn (fun z => logN q.1 z - logN q.2 z) (spectrum ℂ A) := hc1.sub hc2")
r("cfc_mul _ _ A hc.star hc, cfc_star,","cfc_mul (fun z => star (logN q.1 z - logN q.2 z)) (fun z => logN q.1 z - logN q.2 z) A hc.star hc, cfc_star (fun z => logN q.1 z - logN q.2 z),")
r("have hc := (logN_contOn hu q.1).sub (logN_contOn hu q.2)","have hc : ContinuousOn (fun z => logN q.1 z - logN q.2 z) (spectrum ℂ A) :=\n          (logN_contOn hu q.1).sub (logN_contOn hu q.2)")
r("continuousOn_iff_continuous_restrict","continuousOn_iff_continuous_domRestrict")
r("dif_pos h","dite_eq_left h"); r("if_false","ite_false")
b=b.replace("  simpa using (ContinuousLinearMap.norm_id_le","  simpa using! (ContinuousLinearMap.norm_id_le")
# split B at end of Defs to insert the statement
i=b.index("section Defs"); j=b.index("section Scalar")
hdr=b[:i]; defs=b[i:j]; restB=b[j:b.rindex("end Swarm")]
abody=a[a.index("section A"):a.rindex("end Swarm")]
st=open('stmt.txt').read(); c=open('partC.txt').read()
open('solution.lean','w').write(hdr+defs+st+"\n"+restB+"\n"+abody+"\n"+c+"\nend Swarm\n")
