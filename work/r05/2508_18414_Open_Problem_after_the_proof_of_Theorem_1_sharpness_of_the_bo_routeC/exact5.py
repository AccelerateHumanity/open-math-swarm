"""Exact (rational arithmetic, z3) re-enumeration of the patterns on 4 and 5 points; compares with the floating LP."""
from enum_lp import *
import z3
def exact_patterns(n,c):
    T=list(itertools.combinations(range(n),3)); ix={t:a for a,t in enumerate(T)}
    A={(v,t):z3.Real(f"a{v}_{''.join(map(str,t))}") for t in T for v in t}; s=z3.SolverFor('QF_LRA')
    for x in A.values(): s.add(x>0,x<2)
    for t in T: s.add(z3.Sum([A[v,t] for v in t])==2)
    for i in range(n):
        for tr in itertools.combinations([x for x in range(n) if x!=i],3):
            f=lambda x,y:A[i,tuple(sorted((i,x,y)))]; mid=None
            for m in tr:
                j,l=[x for x in tr if x!=m]
                if sgn(c,ix,i,j,m)==sgn(c,ix,i,m,l)==sgn(c,ix,i,j,l): mid=(j,m,l)
            if mid: j,m,l=mid; s.add(f(j,m)+f(m,l)==f(j,l))
            else: j,m,l=tr; s.add(f(j,m)+f(m,l)+f(j,l)==4)
    out=[];cur=[]
    def rec(a):
        if a==len(T): out.append(tuple(cur)); return
        for v in (-1,)+T[a]:
            s.push()
            for w in T[a]:
                x=A[w,T[a]]; s.add(x>1 if v==w else x<1)
            r=s.check(); assert r!=z3.unknown
            if r==z3.sat: cur.append(v); rec(a+1); cur.pop()
            s.pop()
    rec(0); return out
if __name__=="__main__":
    for n,k in ((4,2),(5,3)):
        for c in order_types(n,k):
            e=set(exact_patterns(n,c)); print(n,len(e),e==set(patterns(n,c)),flush=True)
