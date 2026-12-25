s=open('a3.lean').read()
def r(a,b,n=1):
    global s
    assert s.count(a)>=1,a
    s=s.replace(a,b,n)
r("""  refine Finset.sum_congr rfl fun j _ => ?_
  simp [glev]
""","""  exact Finset.sum_congr rfl fun j _ => by simp [glev]
""")
i=s.index("lemma num_eq"); print(s[i:i+500])
r("""    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_univ, Set.iUnion_true,
      Set.mem_iUnion, Set.mem_inter_iff, exists_eq_left', C, B, Set.mem_ofPred_eq, funext_iff,
      glev_succ, ext_fin]""","""    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_univ, Set.iUnion_true,
      Set.mem_iUnion, Set.mem_inter_iff, exists_eq_left', C, B, Set.mem_ofPred_eq, ext_fin]
    simp only [funext_iff (f := glev (n + 1) w), glev_succ]""")
r("exact (measurable_of_countable _).comp (measurable_lev hX n)","exact (measurable_of_countable (cnt (n := n + 1))).comp (measurable_lev hX n)")
r("Measure.add_apply","add_apply",9); r("Measure.smul_apply","smul_apply",9)
r("simp [rul, statusProb, burnProb] <;> ring","simp [rul, statusProb, burnProb]")
# refactor lev_step
a=s.index("lemma lev_step"); b=s.index("  have hm : MeasurableSet (lev X (n + 1) ⁻¹' {e}) :=",a)
head=s[a:b]
stm='''    P.real (lev X (n + 1) ⁻¹' {e}) = ∑ v, P.real (lev X n ⁻¹' {v}) * ker α β γ v e := by
'''
assert stm in head
cond=head.replace("lemma lev_step","lemma cond_ker").replace(stm,'''    P[Set.indicator (lev X (n + 1) ⁻¹' {e}) (fun _ => (1 : ℝ)) | pastSigma X n]
      =ᵐ[P] fun ω => ker α β γ (lev X n ω) e := by
''')
p1='''        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        simp only [ker, ext_lev hX]'''
j=s.index(p1,b); k=s.index("    _ = ∑ v, P.real",j)
body=s[j:k]
bl=body.split("\n",1)[1]
bl="\n".join(l[4:] for l in bl.split("\n"))
cond+="  refine h.trans (Eventually.of_forall fun ω => ?_)\n"+bl.replace("    simp only [ker","  simp only [ker").replace("\n    ","\n  ").replace("\n    (X","\n      (X")
new=cond.rstrip()+"\n\n"+head.split(stm)[0]+stm+"  have h := cond_ker hX n e\n"+s[b:j].rstrip()+"\n"+s[k:]
s=s[:a]+new
r("""  have hj : ∀ k ∈ Finset.range (n + 2), ∀ᵐ ω ∂P, lev X n ω = (fun _ => false) →
      X k (n + 1 - k) ω = false := by
    intro k hk
    sorry
  have hj' := (Finset.eventually_all (Finset.range (n + 2))).2 hj
  filter_upwards [hj'] with ω hω h0
  rw [hz] at h0 ⊢
  funext j
  have := hω j (Finset.mem_range.2 j.2) h0
  simp only [lev]; push_cast; exact this
""","""  have hj : ∀ e : Fin (n + 2) → Bool, ∀ᵐ ω ∂P, e ≠ (fun _ => false) →
      lev X n ω = (fun _ => false) → lev X (n + 1) ω ≠ e := by
    intro e
    by_cases he : e = fun _ => false
    · exact Eventually.of_forall fun ω h => absurd he h
    have hk : ker α β γ (fun _ : Fin (n + 1) => false) e = 0 := by
      have : ∃ j, e j = true := by
        by_contra hc
        push Not at hc
        exact he (funext fun j => by simpa using hc j)
      obtain ⟨j, hj⟩ := this
      have hx : ∀ x, ext (fun _ : Fin (n + 1) => false) x = false := by
        intro x; unfold ext; split_ifs <;> rfl
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [hx, hx, hj]; simp [statusProb, burnProb]
    have hS : MeasurableSet (lev X (n + 1) ⁻¹' {e}) :=
      measurable_lev hX (n + 1) (MeasurableSet.singleton e)
    have h1 := setIntegral_condExp (μ := P) (pastSigma_le hX n)
      (f := Set.indicator (lev X (n + 1) ⁻¹' {e}) (fun _ => (1 : ℝ)))
      ((integrable_const 1).indicator hS) hA
    have hA' := pastSigma_le hX n _ hA
    have h2 : ∫ ω in lev X n ⁻¹' {fun _ => false},
        (P[Set.indicator (lev X (n + 1) ⁻¹' {e}) (fun _ => (1 : ℝ)) | pastSigma X n]) ω ∂P = 0 := by
      rw [setIntegral_congr_ae (g := fun _ => (0 : ℝ)) hA']
      · simp
      · filter_upwards [cond_ker hX n e] with ω hω hmem
        have hmem' : lev X n ω = fun _ => false := hmem
        rw [hω, hmem', hk]
    rw [h2, integral_indicator_const _ hS, smul_eq_mul, mul_one, measureReal_restrict_apply hS]
      at h1
    have h3 := (measureReal_eq_zero_iff).1 h1.symm
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with ω hω _ h0 h4
    exact hω ⟨h4, h0⟩
  filter_upwards [ae_all_iff.2 hj] with ω hω h0
  rw [hz] at h0 ⊢
  by_contra hc
  exact hω _ hc h0 rfl
""")
open('a4.lean','w').write(s)
