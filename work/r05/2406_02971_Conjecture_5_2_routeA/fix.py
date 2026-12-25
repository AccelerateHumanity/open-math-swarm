s=open('part2.lean').read()
i=s.index("lemma β_var"); j=s.index("lemma collision")
s=s[:i]+"""lemma β_var (x m : ℕ) (hm : x < m) :
    ∑ i ∈ range m, β x i * ((i : ℝ) - x / 3) ^ 2 = 2 * x / 9 := by
  have h : ∀ i : ℕ, (β x i * ((i : ℝ) - (x : ℝ) / 3) ^ 2 : ℝ)
      = β x i * (i : ℝ) ^ 2 + (-(2 * (x : ℝ) / 3)) * (β x i * (i : ℝ))
        + ((x : ℝ) ^ 2 / 9) * β x i := by
    intro i; ring
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, β_second _ _ hm, β_mean _ _ hm, β_sum _ _ hm]
  ring

"""+s[j:]
open('part2.lean','w').write(s)
