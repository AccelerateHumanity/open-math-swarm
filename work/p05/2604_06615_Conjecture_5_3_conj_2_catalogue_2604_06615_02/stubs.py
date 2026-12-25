a=open('A.lean').read(); c=open('C.lean').read(); d=open('D.lean').read(); defs=open('defs.lean').read()
i=a.index("/-- Partitions given by"); j=a.index("set_option maxRec")
import re
hs='''abbrev S5 := Equiv.Perm (Fin 5)
def Hess (π : S5) : Prop := ∀ i : Fin 5, (i : ℕ) ≤ (π i : ℕ) + 1
instance : DecidablePred Hess := fun _ => by unfold Hess; infer_instance
'''
st=""
for n,L,v in [("I5","[5]",16),("I41","[4,1]",12),("I32","[3,2]",9),("I311","[3,1,1]",1)]:
    st+=f"theorem {n} (ν : Nat.Partition 5) (h : ν.parts = ({L} : List ℕ)) :\n    (∑ π : S5, character ν π * if Hess π then 1 else 0) = {v} := by sorry\n"
extra=open('F.lean').read() if __import__('os').path.exists('F.lean') else ""
b=open('B.lean').read()
open('TD.lean','w').write(defs+hs+a[i:j]+"set_option maxRecDepth 100000\n"+st+b+c+d+extra+"end Swarm\n")
