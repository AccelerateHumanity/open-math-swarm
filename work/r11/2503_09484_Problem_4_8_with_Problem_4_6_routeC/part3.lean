
lemma cert46_ok : chk good46 cert46 46 46 [] = true := by decide +kernel

lemma spider_cpet : IsCPET spider := by
  intro p
  have hpos : ∀ x ∈ p.parts, 0 < x := fun x hx => p.parts_pos hx
  have hsum : p.parts.sum = 46 := by rw [p.parts_sum]; simp
  obtain ⟨pre, c, m, hg, he, hm⟩ := chk_sound good46 cert46 46 46 [] cert46_ok p.parts
    (fun x hx => ⟨hpos x hx, hsum ▸ Multiset.le_sum_of_mem hx⟩) hsum
  have he' : p.parts = (pre : Multiset ℕ) + m := by simpa using he
  have hpre : (pre : Multiset ℕ) = (bk pre c 0 : Multiset ℕ) + ((bk pre c 1 : Multiset ℕ) +
      ((bk pre c 2 : Multiset ℕ) + ((bk pre c 3 : Multiset ℕ) + (bkge pre c 4 : Multiset ℕ)))) := by
    rw [← bkge_succ, ← bkge_succ, ← bkge_succ, ← bkge_succ, bkge_zero]
  unfold good46 at hg
  split at hg
  · rename_i s hs
    simp only [Bool.and_eq_true, Nat.ble_eq] at hg
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hg
    rw [hs] at hpre
    have hall : p.parts = s ::ₘ (0 + (bk pre c 1 : Multiset ℕ) + (bk pre c 2 : Multiset ℕ) +
        (bk pre c 3 : Multiset ℕ) + ((bkge pre c 4 ++ m.toList : List ℕ) : Multiset ℕ)) := by
      rw [he', hpre, ← Multiset.coe_add, Multiset.coe_toList, ← Multiset.singleton_add,
        Multiset.coe_singleton]
      abel
    have hs2 := hsum
    rw [hall] at hs2
    simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_zero, Multiset.sum_coe] at hs2
    have hp' : ∀ x, x ∈ p.parts → 0 < x := hpos
    rw [hall] at hp'
    simp only [Multiset.mem_cons, Multiset.mem_add, Multiset.mem_coe] at hp'
    have := spider_fill (bk pre c 1) (bk pre c 2) (bk pre c 3) (bkge pre c 4 ++ m.toList) s
      (hp' s (by simp)) (fun x hx => hp' x (by tauto)) (fun x hx => hp' x (by tauto))
      (fun x hx => hp' x (by tauto)) (fun x hx => hp' x (by tauto)) h1 h2 h3 (by omega) (by omega)
    rw [← hall] at this
    exact this
  · simp at hg

/-- The spider `S(30,12,2,1)` answers the first question of Problem 4.6 in the negative. -/
theorem problem46_first_false : ¬ Problem46First := by
  intro h
  obtain ⟨v, h1, h2⟩ := h (Fin 46) spider spider_tree spider_cpet spider_maxDegree
  exact absurd h2 (not_le.2 (spider_degrees.2.2 v h1))

/-- The spider `S(30,12,2,1)` with 46 vertices answers Problem 4.8 in the negative. -/
theorem solution : ¬ Statement := by
  intro h
  have := h (Fin 46) spider spider_tree spider_cpet spider_maxDegree
  rw [Fintype.card_fin] at this
  exact absurd this (by decide)

end Swarm
