"""Compare the Lean definitions with the paper's wording, independently of check.py."""
from itertools import product
from fractions import Fraction as F
from math import comb
from functools import lru_cache

def fub_lean(w):
    n=len(w)
    return all(1<=a<=n for a in w) and all(a==1+sum(b<a for b in w) for a in w)
def fub_paper(w):
    # sorted ranks: first is 1; k competitors tied at rank i -> next used rank is i+k
    nxt=1
    for r in sorted(set(w)):
        if r!=nxt: return False
        nxt+=w.count(r)
    return True
def leaders_paper(w):
    # maximal contiguous strictly ascending subwords
    runs=[]
    for a in w:
        if runs and runs[-1][-1]<a: runs[-1].append(a)
        else: runs.append([a])
    return [r[0] for r in runs]
def flat_paper(w):
    l=leaders_paper(w); return all(a<b for a,b in zip(l,l[1:]))
def flat_lean(w):
    n=len(w)
    st=[all(not(j+1==i and w[j]<w[i]) for j in range(n)) for i in range(n)]
    return all(w[i]<w[j] for i in range(n) for j in range(i+1,n) if st[i] and st[j])
S=[];FR=[]
rows={}
for n in range(0,8):
    s=f=0
    for w in product(range(1,n+1),repeat=n):
        a=fub_paper(w)
        assert a==fub_lean(w)
        if n<=6: assert flat_paper(w)==flat_lean(w)
        if a:
            f+=1
            assert flat_paper(w)==flat_lean(w)
            if flat_paper(w):
                s+=1; k=len(leaders_paper(w)); rows[n,k]=rows.get((n,k),0)+1
    S.append(s);FR.append(f)
print("fr_n",FR); print("s_n",S)
for n in range(1,8): print(n,[rows.get((n,k),0) for k in range(1,n+1)])
# coefficient of x^m, summed numerically with exact rationals
M=9; p=[1]+[0]*M; tot=[F(0)]*(M+1)
for n in range(0,400):
    if n>=1:
        q=[0]*(M+1)
        for j in range(M): q[j+1]=comb(n,j)
        q[0]=1
        p=[sum(p[a]*q[m-a] for a in range(m+1)) for m in range(M+1)]
    for m in range(M+1): tot[m]+=F(p[m],2**(n+1))
print("rhs",[round(float(t),6) for t in tot])
