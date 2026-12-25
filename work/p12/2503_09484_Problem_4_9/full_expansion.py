# Full e-expansion of X_T for the 23-vertex tree, from X_T = sum_nu (-1)^(n-l(nu)) b_nu p_nu and
# p_k = sum_{lam |- k} (-1)^(k-l(lam)) k (l(lam)-1)!/prod m_i! e_lam.
from collections import Counter, defaultdict
from math import factorial
from sympy.utilities.iterables import partitions
adj=defaultdict(list)
for a,b in [(i,i+1) for i in range(1,20)]+[(11,21),(12,22),(12,23)]: adj[a].append(b); adj[b].append(a)
def go(v,p):
    S=Counter({(1,()):1})
    for w in adj[v]:
        if w==p: continue
        C=go(w,v); N=Counter()
        for (a,x),m in S.items():
            for (c,y),k in C.items():
                N[a+c,tuple(sorted(x+y))]+=m*k; N[a,tuple(sorted(x+y+(c,)))]+=m*k
        S=N
    return S
b=Counter()
for (a,x),m in go(1,0).items(): b[tuple(sorted(x+(a,),reverse=True))]+=m
assert len(b)==1255 and sum(b.values())==2**22
def p(k):
    r={}
    for q in partitions(k):
        l=sum(q.values()); d=1
        for m in q.values(): d*=factorial(m)
        assert k*factorial(l-1)%d==0
        r[tuple(sorted(Counter(q).elements(),reverse=True))]=(-1)**(k-l)*(k*factorial(l-1)//d)
    return r
P={k:p(k) for k in range(1,24)}
def build(d): # d: {type (descending): coeff}; Horner on the first part
    if set(d)<={()}: return Counter(d)
    G=defaultdict(dict); out=Counter()
    for t,c in d.items():
        if t: G[t[0]][t[1:]]=c
        else: out[()]+=c
    for k,sub in G.items():
        for x,c in build(sub).items():
            for y,e in P[k].items(): out[tuple(sorted(x+y,reverse=True))]+=c*e
    return out
X=build({t:(-1)**(23-len(t))*c for t,c in b.items()})
print("e_(3,2^10):",X[(3,)+(2,)*10])
neg={t:c for t,c in X.items() if c<0}
print(len(neg),"negative coefficients:",sorted(neg.items()))
