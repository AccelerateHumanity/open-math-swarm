lemma good_lt (a b : ℕ) (ha : 2 ≤ a) (hab : a < b) (hc : Nat.Coprime a b) : Good a b := by
  rcases Nat.lt_or_ge a 15 with h | h
  · have hb3 : 3 ≤ b := by omega
    interval_cases a
    · exact case_two b hb3 hc
    · exact caseA3 b hab hc
    · exact caseA4 b hab hc
    · exact caseA5 b hab hc
    · exact caseA6 b hab hc
    · exact caseA7 b hab hc
    · exact caseA8 b hab hc
    · exact caseA9 b hab hc
    · exact caseA10 b hab hc
    · exact caseA11 b hab hc
    · exact caseA12 b hab hc
    · exact caseA13 b hab hc
    · exact caseA14 b hab hc
  · rcases Nat.lt_or_ge b 25 with hb | hb
    · exact caseMid a b h hab hb hc
    · exact case_big a b h hb hc

theorem solution : Statement := by
  intro a b ha hb hc
  have hgood : Good a b := by
    rcases Nat.lt_trichotomy a b with h | h | h
    · exact good_lt a b ha h hc
    · subst h
      have : Nat.gcd a a = a := Nat.gcd_self a
      unfold Nat.Coprime at hc
      omega
    · exact good_symm (good_lt b a hb h hc.symm)
  obtain ⟨n, hn, hf⟩ := hgood
  refine ⟨⟨n, hn, hf⟩, ?_⟩
  intro g hg
  exact le_trans hf (hg.2 hn)

end Swarm
