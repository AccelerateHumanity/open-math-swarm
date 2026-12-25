s=open('p1.lean').read()
s=s.replace("  haveI : Fact (Nat.Prime 5)","  have : Fact (Nat.Prime 5)").replace("  have := code_inj h.2\n  rw [← this]; group","  have := code_inj h.2\n  rw [← this]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]")
s=s.replace("  simpa using S.toFinset_card_le","  rw [Nat.card_eq_fintype_card, Fintype.card_coe]\n  exact S.toFinset_card_le")
open('p1.lean','w').write(s)
