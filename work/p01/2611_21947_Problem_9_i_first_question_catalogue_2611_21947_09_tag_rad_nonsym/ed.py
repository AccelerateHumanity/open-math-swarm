import sys
p=sys.argv[1]; s=open(p).read()
s=s.replace("have := abs_le.mp ((abs_real_inner_le_norm x (u i)).trans (by rw [hx, (hu i).2]; norm_num))",
"have := abs_le.mp (show |⟪x, u i⟫| ≤ 1 from\n        (abs_real_inner_le_norm x (u i)).trans (by rw [hx, (hu i).2]; norm_num))")
s=s.replace("/-- The key perturbation lemma.","set_option maxHeartbeats 1000000 in\n/-- The key perturbation lemma.")
s=s.replace("if_pos","ite_eq_left").replace("if_neg","ite_eq_right").replace("if_true","ite_true")
s=s.replace("  exact (sq_eq_one_iff_of_ne_neg_one (by linarith [norm_nonneg (v i)])).mp this","  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this")
s=s.replace("refine (h.basis hn).ext_inner_left ℝ fun j => ?_","refine InnerProductSpace.ext_inner_left_basis (𝕜 := ℝ) (h.basis hn) fun j => ?_")
s=s.replace("""h.sum hn]
    simp
    field_simp
""","""h.sum hn]
    simp
    positivity
""")
s=s.replace("rw [abs_of_pos (by positivity), mul_assoc, inv","rw [abs_of_pos (by positivity), abs_of_pos hwpos, mul_assoc, inv")
s=s.replace("""      interior_maximal (fun x hx i => (hx i).le) hO ?_⟩""","""      interior_maximal (s := {x : E n | ∀ i, 0 < g i x}) (fun x hx i => (hx i).le) hO ?_⟩""")
open(p,"w").write(s)
