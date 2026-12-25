from itertools import permutations
from collections import Counter
import sys
def avoids(s):
    n=len(s)
    for k in range(3,n):
        c=s[k];H=10**9;Hp=-1;L=-1;Lp=-1
        for i in range(k-1,-1,-1):
            x=s[i]
            if x<c:
                if L<x:
                    if L>=0 and Hp>=0 and Lp<Hp: return False
                    L=x;Lp=i
            elif x<H: H=x;Hp=i
    return True
def J(p,r):
    o=[]
    for i in range(len(p)):
        o.append(2*p[i]-1)
        if i<len(r): o.append(2*r[i])
    return o
def inv(s): return sum(s[i]>s[j] for i in range(len(s)) for j in range(i+1,len(s)))
def box12(s):
    t=0
    for i in range(len(s)):
        m=10**9
        for j in range(i+1,len(s)):
            if s[i]<s[j]<m: t+=1;m=s[j]
    return t
def box21(s): return box12([-x for x in s])
def maj(s): return sum(i for i in range(1,len(s)) if s[i-1]>s[i])
def des(s): return sum(s[i-1]>s[i] for i in range(1,len(s)))
def tv(s): return sum(abs(s[i-1]-s[i]) for i in range(1,len(s)))
def tvi(s):
    q=[0]*(len(s)+1)
    for i,x in enumerate(s): q[x]=i
    return tv(q[1:])
def l1(s): return sum(abs(i+1-x) for i,x in enumerate(s))
F=dict(inv=inv,box12=box12,box21=box21,maj=maj,des=des,tv=tv,tvsum=lambda s:tv(s)+tvi(s),l1=l1,
 invr=lambda s:inv(s[1::2]),box12e=lambda s:box12(s[1::2]))
for m in range(2,7):
    C=Counter(); ok=Counter(); some=Counter(); N=0; minc=None
    for p in permutations(range(1,m+1)):
        N+=1; A=[]
        for r in permutations(range(1,m)):
            s=J(p,r); A.append((s,avoids(s)))
        c=sum(a for _,a in A); C[c]+=1
        if minc is None or c<minc[0]: minc=(c,p)
        if m<=6:
            for nme,f in F.items():
                if m==6 and nme in('box21',): pass
                v=[(f(s),a) for s,a in A]
                for sg in(1,-1):
                    b=max(sg*x for x,_ in v)
                    w=[a for x,a in v if sg*x==b]
                    ok[nme,sg]+=all(w); some[nme,sg]+=any(w)
    print(m,N,'min',minc,'counts',sorted(C.items())[:12],flush=True)
    print({k:(ok[k],some[k]) for k in some})
