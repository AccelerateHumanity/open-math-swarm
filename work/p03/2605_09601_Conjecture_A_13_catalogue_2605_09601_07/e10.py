s=open('p3.lean').read()
s=s.replace("""  apply cross_of
  rcases h with h | h <;> rcases ca with ca | ca <;> rcases cd with cd | cd <;> omega""","""  apply cross_of
  rcases h with h | h <;> rcases ca with ca | ca
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))""")
s=s.replace("""  sorry

end labels
""","""  have upb := up_iff up b (by omega) hbM
  have cL := clock_or up L
  have cp := clock_or up p; have cq := clock_or up q
  have cr := clock_or up r; have cs := clock_or up s
  have ub : clock up b = b.val → U.val = b.val := fun h => by
    have := u3 b h (by omega); omega
  have lp := l3 p; have lq := l3 q; have lr := l3 r; have ls := l3 s
  have ua := u3 a
  have fp : b.val = p.val → clock up b = clock up p := fin_clock up
  have fr : b.val = r.val → clock up b = clock up r := fin_clock up
  clear u3 l3 hUL
  by_cases hub : up b = true
  · have hb1 := upb.1 hub
    have := ub hb1
    rw [ite_eq_left hub] at hif
    sorry
  · have hb1 := mt upb.2 hub
    rw [ite_eq_right hub] at hif
    sorry

end labels
""")
open('p3.lean','w').write(s)
