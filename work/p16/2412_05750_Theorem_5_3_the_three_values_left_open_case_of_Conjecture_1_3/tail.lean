
theorem check47 : checkTable 47 1 table47 = true := by decide +kernel

theorem check49 : checkTable 49 1 table49 = true := by decide +kernel

theorem check59 : checkTable 59 1 table59 = true := by decide +kernel

/-- The Coprime BHR Conjecture holds for the support `{1, 6, 18}` at `v = 47, 49, 59`. -/
theorem solution : Statement := by
  intro v hv L hc hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact realizable_of_table (by norm_num) table47 check47 L hc hs
  · exact realizable_of_table (by norm_num) table49 check49 L hc hs
  · exact realizable_of_table (by norm_num) table59 check59 L hc hs

end Swarm
