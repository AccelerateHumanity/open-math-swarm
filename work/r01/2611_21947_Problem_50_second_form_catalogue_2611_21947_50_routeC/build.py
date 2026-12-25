import re
a=open('A0.lean').read(); b=open('B0.body').read(); c=open('C.body').read()
b=b.replace("lemma exists_opt","set_option maxHeartbeats 1000000 in\nlemma exists_opt").replace("/-- Ader's condition. -/","set_option maxHeartbeats 1000000 in\n/-- Ader's condition. -/")
b=b.replace("    try rfl\n","")
b=b.replace("simp only [Function.extend_apply' e _ _ (by simpa using hk : ¬ ∃ a, e a = k)]; exact hc0","have e0 := Function.extend_apply' (f := e) q (fun _ => c0) k (by simpa using hk)\n          show Function.extend e q (fun _ => c0) k ∈ C\n          rw [e0]; exact hc0")
open('full.lean','w').write(a.replace("\nend Swarm","")+b+c+"\nend Swarm\n")
