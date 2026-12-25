import re,subprocess,sys
s=open('D_excl.lean').read()
i=s.index("/-- the deviations of the two sides"); j=s.index("theorem bla_false")
body=s[i:j]
cuts=["  have key : ∀ (i : Fin 7)","  have P : ∀ x","  obtain ⟨u4, v4⟩","  -- the products of","  obtain ⟨x0, y0⟩","  have da :=","  have r1 :","  -- the lattice","  have E :"]
for c in sys.argv[1:]:
    k=body.index(cuts[int(c)])
    t=body[:k].replace("1000000","400000")+"  sorry\n"
    open('probeI.lean','w').write("import Mathlib\nnamespace Swarm\n"+t+"end Swarm\n")
    o=subprocess.run(["python3","/home/user/open-math-swarm/cloud/leancheck.py","--probe","probeI.lean"],capture_output=True,text=True).stdout
    print(c,[l[-150:] for l in o.splitlines() if 'error' in l],flush=True)
