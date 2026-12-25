# brute-force count of closed S in Z/e containing 0 (cross-check of ml.cpp) and direct check of Conj 5.8
import sys
for e in range(2,15):
    cl=[]
    for m in range(1<<e):
        if not m&1: continue
        S=[i for i in range(e) if m>>i&1]
        if all((m>>((x+y)%e)&1) or (m>>((x-y)%e)&1) for x in S for y in S): cl.append(m)
    # direct check of Conj 5.8 over ALL pairs of subsets of equal size containing 0
    bad=0
    for C in range(1,1<<e,2):
        Cs=[i for i in range(e) if C>>i&1]; n=len(Cs)
        if n<2: continue
        for R in range(1,1<<e,2):
            if bin(R).count('1')!=n: continue
            Rs=[i for i in range(e) if R>>i&1]
            ok=all(((C>>((c+r)%e)&1) and (R>>((c+r)%e)&1)) or ((C>>((c-r)%e)&1) and (R>>((r-c)%e)&1)) for c in Cs for r in Rs)
            if not ok: continue
            negC=sum(1<<((-c)%e) for c in Cs)
            a=(C==R); b=(R==negC)
            if (n%2==1 and not(a and b)) or (n%2==0 and not(a or b)): bad+=1
    print(e,len(cl),"conj5.8 violations:",bad,flush=True)
