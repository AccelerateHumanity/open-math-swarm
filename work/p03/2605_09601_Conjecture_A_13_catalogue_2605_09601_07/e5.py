s=open('p2.lean').read()
s=s.replace("""    first
    | (exfalso; tauto)
    | simp [ind, c1, c2, c3, c4]""","""    first
    | (simp [ind, c1, c2, c3, c4]; done)
    | (exfalso; simp [c1, c2, c3, c4] at k1; done)
    | (exfalso; simp [c1, c2, c3, c4] at k2; done)
    | (exfalso; simp [c1, c2, c3, c4] at k3; done)
    | (exfalso; simp [c1, c2, c3, c4] at k4; done)""")
s=s.replace("""  have n1 := nc ht h2 h3
  have n2 := nc ht h1 h4
  have := hm a; have := hm b; have := hm p
  apply hx'
  unfold Cyc at ha hb
  omega""","""  have ha' : x' r < x' a ∧ x' a < x' p := by
    have := hm a; have := hm p; unfold Cyc at ha; omega
  have hb' : x' r < x' b ∧ x' b < x' p := by
    have := hm b; have := hm p; unfold Cyc at hb; omega
  obtain ⟨-, -, -, -, -, n1, -⟩ := nc ht h2 h3
  obtain ⟨n2, -, -, -, -, n3, -⟩ := nc ht h1 h4
  obtain ⟨-, -, -, -, n4, n5, n6, n7⟩ := nc ht h2 h3
  apply hx'
  clear ha hb hm hc
  omega""")
i=s.index("      · rw [← h, ← h', hν.inv, hν.cyc, h"); j=s.index("    exact Or.inr ⟨e, by rw")
s=s[:i]+"""      · have := (hν.cyc p q r).2 hQ.1
        rwa [h, h'] at this
"""+s[j:]
s=s.replace("lemma BFlip.reverse (hν : IsSym x ν) (ht","lemma BFlip.reverse (hν : IsSym x ν) (ht")
open('p2.lean','w').write(s)
