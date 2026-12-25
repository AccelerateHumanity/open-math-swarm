# For b in D_S(lam), a in D_S(lam): U_a = {y in S_m, pi(y)=a, [y,b+]_W inside D_S}. structure?
import itertools,sys
from collections import defaultdict,Counter
m=int(sys.argv[1])
W=list(itertools.permutations(range(m))) # word: value rank 0=largest
idx={w:i for i,w in enumerate(W)}
def inv(w): return sum(w[i]>w[j] for i in range(m) for j in range(i+1,m))
L=[inv(w) for w in W]
def key(w):
    return [sum(1 for q in w[:k] if q<=c) for k in range(1,m) for c in range(m-1)]
Ky=[key(w) for w in W]
N=len(W)
le=[0]*N # le[i]= bitmask of j with i<=j
ge=[0]*N
for i in range(N):
    for j in range(N):
        if L[i]<=L[j] and all(p>=q for p,q in zip(Ky[i],Ky[j])):
            le[i]|=1<<j; ge[j]|=1<<i
def forests(m):
    def rec(A):
        p=len(A)
        if p==m: yield tuple(A);return
        a=p
        while True:
            yield from rec(A+[a])
            if a==0:break
            a=A[a-1]
    return rec([])
def bits(x):
    while x:
        l=x&-x; yield l.bit_length()-1; x^=l
stat=Counter(); ex={}
onlychains=len(sys.argv)>2
for A in forests(m):
    Q=[i for i,w in enumerate(W) if all(w[q]<w[p] for p in range(m) for q in range(A[p],p))]
    if onlychains and any(A[p] not in (p,A[p-1] if p else 0) for p in range(m)): continue
    for s in range(1<<(m-1)):
        cl=[0]
        for i in range(m-1): cl.append(cl[-1]+(s>>i&1))
        P=[]
        for b in Q:
            w=W[b]; pos=[w.index(c) for c in range(m)]
            if any(cl[c]==cl[c+1] and pos[c]>pos[c+1] for c in range(m-1)): continue
            P.append(b)
        P.sort(key=lambda i:L[i]); rem=(1<<N)-1; fib={}
        # phi(w)=max p in P with p<=w
        for p in reversed(P):
            fib[p]=le[p]&rem; rem&=~le[p]
        assert rem==0
        for b in P:
            for a in P:
                if not le[a]>>b&1: continue
                T=fib[a]&ge[b]
                U=list(bits(T)); mxx=sum(1 for u in U if le[u]&T==1<<u)
                sm=sum((-1)**L[u] for u in U); k=(mxx,len(U)==1,sm*(-1)**L[a]); stat[k]+=1
                if k not in ex or len(ex[k][-1])>len(U): ex[k]=(A,cl,W[a],W[b],[W[u] for u in U])
for k in sorted(stat): print(k,stat[k],ex[k])
