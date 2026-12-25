s=open('p3.lean').read()
s=s.replace("push_neg","push Not")
s=s.replace("/-- the vertex `j` is on the sw","""lemma clock_cases (up : Fin (M + 1) → Bool) (j : Fin (M + 1)) :
    ((j.val = 0 ∨ j.val = M ∨ up j = true) ∧ clock up j = j.val ∧ j.val ≤ M) ∨
    (up j = false ∧ 0 < j.val ∧ j.val < M ∧ clock up j = 2 * M - j.val) := by
  have := j.isLt
  unfold clock
  by_cases h : j.val = 0 ∨ j.val = M ∨ up j = true
  · left; rw [if_pos h]; exact ⟨h, rfl, by omega⟩
  · right; rw [if_neg h]; push Not at h
    exact ⟨by simpa using h.2.2, by omega, by omega, rfl⟩

/-- the vertex `j` is on the sw""")
i=s.index("  unfold OnPath at *\n  unfold clock at hc"); j=s.index("lemma E0_nc (up")
s=s[:i]+"""  have cp := clock_cases up p; have cq := clock_cases up q
  have cr := clock_cases up r; have cs := clock_cases up s
  unfold OnPath at *
  cases hp : up p <;> cases hq : up q <;> cases hr : up r <;> cases hs : up s <;>
    simp only [hp, hq, hr, hs, or_true, or_false, true_and, false_and, false_or,
      Bool.false_eq_true, reduceCtorEq] at * <;> omega

"""+s[j:]
i=s.index("  have H' : ∀ r s"); j=s.index("  by_cases hq : up q = true ∧ q.val < M")
s=s[:i]+s[j:]
s=s.replace("""      have := H' U L hUL
      have := L.isLt
      unfold clock at this
      rcases hp : up p with _ | _ <;> rcases hl : up L with _ | _ <;> rcases hu : up U with _ | _ <;>
        simp only [hq.1, hp, hl, hu, or_true, or_false, if_true, true_implies, Bool.false_eq_true] at * <;>
        split_ifs at this <;> omega
""","""      have cp := clock_cases up p; have cq := clock_cases up q
      have cr := clock_cases up U; have cs := clock_cases up L
      have hq1 := hq.1
      refine H U L hUL (cross_of ?_)
      clear H hUL u3 l3
      cases hp : up p <;> cases hl : up L <;> cases hu : up U <;>
        simp only [hq1, hp, hl, hu, or_true, or_false, true_and, false_and, true_implies,
          Bool.false_eq_true, reduceCtorEq] at a1 cp cq cr cs u1 l1 <;> omega
""")
s=s.replace("""        have := H' U z hUz
        unfold clock at this
        have h11 := h1.1
        rcases hp : up p with _ | _ <;> rcases hl : up q with _ | _ <;> rcases hu : up U with _ | _ <;>
          simp only [h11, hp, hl, hu, or_true, or_false, if_true, true_implies, Bool.false_eq_true] at * <;>
          split_ifs at this <;> omega
""","""        have cp := clock_cases up p; have cq := clock_cases up q
        have cr := clock_cases up U; have cs := clock_cases up z
        obtain ⟨h11, h12, h13⟩ := h1
        refine H U z hUz (cross_of ?_)
        clear H hUz u3 h2 onq hz hq
        cases hp : up p <;> cases hl : up q <;> cases hu : up U <;>
          simp only [h11, hp, hl, hu, or_true, or_false, true_and, false_and, true_implies,
            Bool.false_eq_true, reduceCtorEq] at a1 cp cq cr cs u1 hq' <;> omega
""")
s=s.replace("""  sorry
""","""  have cU := clock_cases up U; have cL := clock_cases up L
  have cp := clock_cases up p; have cq := clock_cases up q
  have cr := clock_cases up r; have cs := clock_cases up s
  have ub : up b = true → U = b := fun h => by
    have := u3 b (Or.inr h) (by omega); exact Fin.ext (by omega)
  have mp := hmin p (by tauto); have mq := hmin q (by tauto)
  have mr := hmin r (by tauto); have ms := hmin s (by tauto)
  have lp := l3 p; have lq := l3 q; have lr := l3 r; have ls := l3 s
  have ua := u3 a
  have cb : up b = false → 0 < b.val := fun _ => by omega
  sorry
""")
open('p3.lean','w').write(s)
