# Literal transcription of Swarm.Statement and of the paper's definitions; independent of the proof.
import itertools
from fractions import Fraction as Q
def fam(R,n): return [F for F in range(1<<n) if all(A&~F or F>>r&1 for A,r in R)]
def lean_avg(C,n):   # Lean convention x/0=0
    s=sum((Q(sum(F>>u&1 for F in C),len(C)) if C else Q(0)) for u in range(n))
    return s/n if n else Q(0)
def nds(C,n): return 2*sum(bin(F).count('1') for F in C)-len(C)*n
for n in range(0,5):
    opts=[[None]+[A for A in range(1<<n) if not A>>r&1] for r in range(n)]
    tot=hyp=eq=bad=mism=noempty_viol=0; fams=set()
    for st in itertools.product(*opts):
        R=[(A,r) for r,A in enumerate(st) if A is not None]
        C=fam(R,n); S=set(C); tot+=1
        assert (1<<n)-1 in S and all(a&b in S for a in C for b in C)
        rare=lean_avg(C,n)<=Q(1,2); mism+= rare!=(nds(C,n)<=0)
        if 0 in S:
            hyp+=1; bad+=not rare; eq+=nds(C,n)==0; fams.add(tuple(C))
        else: noempty_viol+=not rare
    print(f"n={n} representations={tot} with_empty_set={hyp} distinct_C={len(fams)} violations={bad} equality={eq} avg_vs_NDS_mismatch={mism} violations_if_empty_set_dropped={noempty_viol}")
C=fam([(2,0),(4,0)],3); print("Example 2.7 (two sets with one root): NDS",nds(C,3))
