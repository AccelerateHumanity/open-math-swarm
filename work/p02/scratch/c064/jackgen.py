import sys
exec(open('/home/user/open-math-swarm/work/p02/scratch/c064/jack.py').read().split("N=int(sys.argv[1])")[0])
from sympy import Rational
def hooks(s):
    sc=conj(s); H={}
    for i,row in enumerate(s):
        for j in range(row):
            H[(i,j)]=(row-j-1, sc[j]-i-1)
    return H
def moves(s):
    s=list(s); out=set()
    for r in range(len(s)):
        if r==len(s)-1 or s[r]>s[r+1]:
            t=s[:]; t[r]-=1
            for q in range(len(t)+1):
                u=t+[0]; u[q]+=1
                u=[x for x in u if x>0]
                if all(u[k]>=u[k+1] for k in range(len(u)-1)) and u!=s: out.add(tuple(u))
    return out
for n in range(2,8):
    J,_=jacks(n); cnt=0; jfail=[]
    for s1 in parts(n):
        H1=hooks(s1)
        for s2 in moves(s1):
            H2=hooks(s2)
            for b1,(a1,l1) in H1.items():
                for b2,(a2,l2) in H2.items():
                    # hU_s1(b1)= l1+alpha(a1+1) ; hL_s2(b2)= l2+1+alpha a2
                    if l1==l2+1 and a1+1==a2 and l1>0:
                        cnt+=1
                        v=Rational(-l1,a1+1)
                        ok=all((J[s1].get(r,K(0))-J[s2].get(r,K(0))).numer.as_expr().subs('a',v)==0 for r in set(J[s1])|set(J[s2]))
                        if not ok: jfail.append((s1,s2,b1,b2))
    print(n,cnt,"Jfail",len(jfail),jfail[:5],flush=True)
