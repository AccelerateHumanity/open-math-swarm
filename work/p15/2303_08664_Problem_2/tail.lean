
/-- Problem 2 as posed is refuted by its first half (see `not_firstHalf`); its second half is
true (see `secondHalf`). -/
theorem solution : ¬ Statement.{u} := fun h => not_firstHalf h.1

end Swarm
