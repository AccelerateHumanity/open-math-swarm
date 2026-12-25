# Independent check: Moebius function of [a,b] in D_S(lambda) straight from the definition.
# Elements are enumerated position by position using only the prefix criterion (a<=z<=b) and S-dominance.
import sys
from bisect import insort
def interval(a,b,S):   # S: list of pairs (s,t) 0-based positions with s above t: d[s]>=d[t]
    m=len(a); out=[]
    from collections import Counter
    pa=[sorted(a[:k]) for k in range(m+1)]; pb=[sorted(b[:k]) for k in range(m+1)]
    def rec(z,pre,left):
        k=len(z)
        if k==m: out.append(tuple(z)); return
        for v in list(left):
            if left[v]==0: continue
            if any(t==k and z[s]<v for s,t in S if s<k): continue
            p=pre[:]; insort(p,v)
            if all(x>=y>=w for x,y,w in zip(pa[k+1],p,pb[k+1])):
                left[v]-=1; rec(z+[v],p,left); left[v]+=1
    rec([],[],Counter(a)); return out
def leq(x,y):
    p=[];q=[]
    for u,v in zip(x,y):
        insort(p,u);insort(q,v)
        if any(s<t for s,t in zip(p,q)): return False
    return True
def mobius(a,b,S):
    I=interval(a,b,S); a=tuple(a); b=tuple(b)
    # linear extension: total of rank function
    m=len(a); key=lambda z: sum((m-i)*0 + sum(sorted(z[:i+1])) for i in range(m))
    I.sort(key=key,reverse=True); assert I[0]==a and I[-1]==b
    mu={}
    for y in I: mu[y]=1 if y==a else -sum(mu[x] for x in mu if mu[x] and leq(x,y))
    return len(I),mu[b],mu
if __name__=='__main__':
    S=[(2,3),(5,6),(8,9)]
    for a,b in [([6,4,7,2,3,5,1,4,8,0,6,3],[0,4,6,1,3,5,2,4,7,3,6,8]),([6,4,8,0,3,5,1,4,7,2,6,3],[0,4,6,1,3,5,2,4,7,3,6,8])]:
        I=interval(a,b,S);print(len(I),flush=True)
        if len(I)<30000: print(mobius(a,b,S)[:2],flush=True)
