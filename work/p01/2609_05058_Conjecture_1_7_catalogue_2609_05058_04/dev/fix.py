b=open('dev/B.lean').read()
b=b.replace("omit [DecidableEq V] [DecidableEq K] in","omit [DecidableEq K] in")
b=b.replace("""    exact ⟨c, hc.symm⟩
""","""    refine ⟨fun j => if h : j ∈ J then c ⟨j, h⟩ else 0, ?_⟩
    rw [← hc, ← Finset.sum_coe_sort J]
    exact Finset.sum_congr rfl fun j _ => by simp
""")
b=b.replace("""        rw [Finset.biUnion_eq_empty]
        intro C hC
        exact Bset_empty C J (by rw [(Finset.mem_filter.mp hC).2]; omega)
""","""        refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
        obtain ⟨C, hC, hx⟩ := Finset.mem_biUnion.mp hx
        rw [Bset_empty C J (by rw [(Finset.mem_filter.mp hC).2]; omega)] at hx
        exact absurd hx (Finset.notMem_empty x)
""")
b=b.replace("""    exact fun h => hne (Matrix.rank_eq_zero.mp h)
""","""    intro h
    have h' : LinearMap.range C.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h
    have h'' : C.mulVecLin = 0 := LinearMap.range_eq_bot.mp h'
    refine hne ?_
    ext u v
    have := congrFun (LinearMap.congr_fun h'' (Pi.single v 1)) u
    simpa using this
""").replace("rw [if_pos ⟨","rw [ite_eq_left ⟨").replace("    positivity\n","    exact Nat.succ_le_of_lt (by positivity)\n")
open('dev/B.lean','w').write(b)
