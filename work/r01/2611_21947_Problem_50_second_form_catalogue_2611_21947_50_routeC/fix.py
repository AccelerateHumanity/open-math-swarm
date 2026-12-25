import re
a=open('A0.lean').read(); a=a[a.index("lemma poly"):].replace("\nend Swarm","")
hdr="import Mathlib\n\nnamespace Swarm\n\nopen scoped RealInnerProductSpace\n\n/-- Euclidean three-space. -/\nabbrev E := EuclideanSpace ℝ (Fin 3)\n\n"
b=open('B0.body').read(); c=open('C.body').read()
b=b.replace("    try rfl\n","")
b=b.replace("simp only [Function.extend_apply' e _ _ (by simpa using hk : ¬ ∃ a, e a = k)]; exact hc0","have e0 := Function.extend_apply' (f := e) q (fun _ => c0) k (by simpa using hk)\n          show Function.extend e q (fun _ => c0) k ∈ C\n          rw [e0]; exact hc0")
b=b.replace("    exact le_of_tendsto_of_tendsto' ((c1.tendsto _).comp hall) ((c2.tendsto _).comp hall)\n      fun n => hpt (φ n)",
"""    have l1 := (c1.tendsto ((0 : ℝ), q)).comp hall
    have l2 := (c2.tendsto ((0 : ℝ), q)).comp hall
    refine le_of_tendsto_of_tendsto l1 l2 (Filter.Eventually.of_forall fun n => ?_)
    have := hpt (φ n)
    simpa only [Function.comp_apply] using this""")
b=b.replace("""  have F := le_of_tendsto_of_tendsto'
    (((cc (fun w => w.2.2) continuous_snd.snd).tendsto _).comp hall)
    (((cc (fun w => w.2.1) continuous_snd.fst).tendsto _).comp hall) fin
""","""  have l3 := ((cc (fun w => w.2.2) continuous_snd.snd).tendsto ((0 : ℝ), q)).comp hall
  have l4 := ((cc (fun w => w.2.1) continuous_snd.fst).tendsto ((0 : ℝ), q)).comp hall
  have F := le_of_tendsto_of_tendsto l3 l4 (Filter.Eventually.of_forall fun n => by
    have := fin n
    simpa only [Function.comp_apply] using this)
""")
c=c.replace("  refine bmDist_le (LinearEquiv.ofBijective (η⁻¹ • L) ⟨hinj, hsurj⟩) c (by positivity) ?_ ?_",
"""  let S := LinearEquiv.ofBijective (η⁻¹ • L) ⟨hinj, hsurj⟩
  have hS : ∀ x, S x = η⁻¹ • L x := fun x => rfl
  refine bmDist_le S c (by positivity) ?_ ?_""")
c=c.replace("rw [LinearEquiv.ofBijective_apply, LinearMap.smul_apply, hp2,","rw [hS, hp2,").replace("rw [LinearEquiv.ofBijective_apply, LinearMap.smul_apply, one_div]","rw [hS, one_div]")
c=c.replace("""    convert this using 1
    have : c = a • c + b • c := by rw [← add_smul, hab, one_smul]
    nth_rw 1 [this]
    simp only [smul_add]; abel
""","""    have e : a • (x + c) + b • (y + c) = a • x + b • y + c := by
      have : a • c + b • c = c := by rw [← add_smul, hab, one_smul]
      rw [smul_add, smul_add, add_add_add_comm, this]
    rw [← e]; exact this
""")
c=c.replace("""    convert this using 1
    rw [two_smul]; abel
""","""    have e : (2 : ℝ) • c - (x + c) = -x + c := by rw [two_smul]; abel
    rw [← e]; exact this
""")
i=b.index("set_option maxHeartbeats 1000000 in\n/-- Ader") if "set_option maxHeartbeats 1000000 in\n/-- Ader" in b else b.index("/-- Ader's")
b=b.replace("set_option maxHeartbeats 1000000 in\n","")
open('full.lean','w').write(hdr+a+b+c+"\nend Swarm\n")
def sorried(t):  # sorry all but ader
    parts=re.split(r"(?m)^(?=lemma |/-- |def |structure |set_option |/-! )",t)
    return parts
pre=b[:b.index("lemma exists_opt")]
ad=b[b.index("/-- Ader's"):b.index("lemma contact")]
open('t1.lean','w').write(hdr+pre+ad+"\nend Swarm\n")
def st(n):
    s=b[b.index("lemma "+n):]; return s[:s.index(":= by")]+":= by\n  sorry\n\n"
i3=b[b.index("lemma inner3"):b.index("lemma lf_quad")]
open('t2.lean','w').write(hdr+pre+st("exists_opt")+i3+st("main_norm")+c+"\nend Swarm\n")
