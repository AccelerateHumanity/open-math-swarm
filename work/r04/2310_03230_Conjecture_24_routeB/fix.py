s=open('dev.lean').read()
s=s.replace("""/-- The vertices of the hexagonal lattice are""","""instance : DecidablePred IsCell := fun c => inferInstanceAs (Decidable ((3 : ℤ) ∣ c.1 - c.2))

/-- The vertices of the hexagonal lattice are""",1)
s=s.replace("""def IsVertex (v : Pt) : Prop := ¬ (3 : ℤ) ∣ v.1 - v.2
""","""def IsVertex (v : Pt) : Prop := ¬ (3 : ℤ) ∣ v.1 - v.2

instance : DecidablePred IsVertex := fun v => inferInstanceAs (Decidable (¬ (3 : ℤ) ∣ v.1 - v.2))
""",1)
s=s.replace("""    simp only [Multiset.map_map, Function.comp_def, Units.val_neg, neg_mul, Multiset.sum_map_neg', h2,
      Pi.neg_apply]""","""    rw [Pi.neg_apply, ← h2 c, Multiset.map_map, ← Multiset.sum_map_neg']
    simp only [Multiset.map_map, Function.comp_def, Units.val_neg, neg_mul]""")
s=s.replace("""add_right_inj]
    revert a; decide
  rwa""","""add_right_inj]
    clear h; revert a; decide
  rwa""").replace("""add_right_inj, add_assoc]
    revert a; decide""","""add_right_inj, add_assoc]
    clear h; revert a; decide""")
s=s.replace("have ha' : -a ∈ cellSteps := by revert a; decide","have ha' : -a ∈ cellSteps := by clear hc'; revert a; decide")
s=s.replace("""    ext <;> simp [rot]; ring
  rw [e1, e2] at h
  convert""","""    ext
    · simp only [Prod.fst_add, rot, Prod.fst_neg, Prod.snd_neg]; ring
    · simp only [Prod.snd_add, rot, Prod.fst_neg, Prod.snd_neg]; ring
  rw [e1, e2] at h
  convert""")
s=s.replace("  | zero => simpa [← Prod.zero_eq_mk] using Comb.zero\n","  | zero =>\n    have e : c + ((3 * 0, 0) : Pt) = c := by ext <;> simp\n    rw [e, sub_self]; exact Comb.zero\n",1)
s=s.replace("  | zero => simpa [← Prod.zero_eq_mk] using Comb.zero\n","  | zero =>\n    have e : c + ((0, 3 * 0) : Pt) = c := by ext <;> simp\n    rw [e, sub_self]; exact Comb.zero\n",1)
s=s.replace("    rcases h3 c with h | h | h <;> rw [h] <;> revert a <;> decide\n","    clear h1\n    rcases h3 c with h | h | h <;> rw [h] <;> revert a <;> decide\n")
s=s.replace("\nend Swarm\n","")
s+=open('part2.lean').read()+"\nend Swarm\n"
open('full.lean','w').write(s)
