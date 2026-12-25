
lemma bwd_iter (f : ℕ → ℚ) (k : ℕ) : ∀ j, bwdDiff^[k] f (j + k) = (fwdDiff 1)^[k] f j := by
  induction k with
  | zero => intro j; rfl
  | succ k ih =>
    intro j
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fwdDiff, bwdDiff, ← ih, ← ih,
      show j + (k + 1) - 1 = j + k by omega, show j + (k + 1) = j + 1 + k by omega]

lemma laguerre_bwd (f : ℕ → ℚ) (m k n : ℕ) :
    laguerre m (bwdDiff^[k] f) (n + k) = laguerre m ((fwdDiff 1)^[k] f) n := by
  unfold laguerre
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j ≤ 2 * m := by simpa [Nat.lt_succ_iff] using hj
  rw [← bwd_iter, ← bwd_iter, show n + k + j = n + j + k by omega,
    show n + k + 2 * m - j = n + 2 * m - j + k by omega]

/-- The half of the conjecture about `p` fails, and so does the half about `p̄`: six entries of the
two tables are too small. -/
theorem table_entries_fail :
    (∃ n ≥ Lp 3 4, laguerre 4 ((fwdDiff 1)^[3] p) n < 0) ∧
    (∃ n ≥ Lp 4 5, laguerre 5 ((fwdDiff 1)^[4] p) n < 0) ∧
    (∃ n ≥ Lpbar 1 9, laguerre 9 ((fwdDiff 1)^[1] pbar) n < 0) ∧
    (∃ n ≥ Lpbar 2 8, laguerre 8 ((fwdDiff 1)^[2] pbar) n < 0) ∧
    (∃ n ≥ Lpbar 2 11, laguerre 11 ((fwdDiff 1)^[2] pbar) n < 0) ∧
    (∃ n ≥ Lpbar 3 6, laguerre 6 ((fwdDiff 1)^[3] pbar) n < 0) :=
  ⟨⟨2162, by decide, fail_p_3_4⟩, ⟨3898, by decide, fail_p_4_5⟩, ⟨2151, by decide, fail_pbar_1_9⟩,
    ⟨1860, by decide, fail_pbar_2_8⟩, ⟨3873, by decide, fail_pbar_2_11⟩,
    ⟨1129, by decide, fail_pbar_3_6⟩⟩

/-- Conjecture H of arXiv:2609.14295 (backward differences) is false as well. -/
theorem not_statementBackward : ¬ StatementBackward := by
  intro h
  have h1 := (h 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (2151 + 1) (by decide)
  rw [laguerre_bwd] at h1
  exact absurd h1 (not_le.2 fail_pbar_1_9)

/-- The conjecture is false with the printed thresholds: `L_9(Δ p̄)(2151) < 0`, although
`L_p̄(1,9) = 2146`. -/
theorem solution : ¬ Statement := by
  intro h
  exact absurd ((h 9 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 2151 (by decide))
    (not_le.2 fail_pbar_1_9)

end Swarm
