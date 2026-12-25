# Independent recheck: hooks counted from beta-sets, and (for n=13) directly from cells.
# Hooks of length K of w <-> pairs x in X, x-K>=0 not in X, X={w_i+m-i} (first-column hook lengths).
from collections import Counter
def odd(n,m):
    if n==0: yield (); return
    a=min(n,m); a-= (a%2==0)
    while a>0:
        for r in odd(n-a,a): yield (a,)+r
        a-=2
def beta(w):
    m=len(w); X=[w[i]+m-1-i for i in range(m)]; S=set(X)
    return Counter(x-y for x in X for y in range(x) if y not in S)
def direct(w):
    return {(i+1,j+1):w[i]-j-1+sum(1 for t in w if t>j)-i-1+1 for i in range(len(w)) for j in range(w[i])}
P=list(odd(13,13)); print("odd partitions of 13:",len(P))
for w in P:
    d=direct(w); assert Counter(d.values())==beta(w)
    print(w,"hook10",[c for c in d if d[c]==10],"hook11",[c for c in d if d[c]==11])
exc={k:[] for k in range(4,31,2)}
for n in range(61):
    T=Counter()
    for w in odd(n,n): T.update(beta(w))
    if n==13: print("b10(13),b11(13) =",T[10],T[11])
    for k in exc:
        if T[k]<T[k+1]: exc[k].append(n)
        if n==k+3: assert T[k]==5 and T[k+1]==k//2+1,(k,n)
print("Theorem 1 ok for even k=4..30; exceptions n<=60:",exc)
T=Counter(); c=0
for w in odd(82,82):
    c+=1; X=[w[i]+len(w)-1-i for i in range(len(w))]; S=set(X)
    for K in (3,4): T[K]+=sum(1 for x in X if x>=K and x-K not in S)
print("n=82:",c,T[3],T[4])
