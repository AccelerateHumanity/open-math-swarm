# (1) Destop classes of S_4 for n<=7; (2) literal check of Burstein's shape versions (Conj 16, 17) on small Ferrers boards
from itertools import permutations, combinations, product
from collections import Counter
from small import av, dt
cl={}
P=list(permutations(range(1,5)))
sig={p:tuple(frozenset(Counter(dt(q) for q in av(n,p)).items()) for n in range(4,8)) for p in P}
for p in P: cl.setdefault(sig[p],[]).append(''.join(map(str,p)))
print('classes for n<=7:',[c for c in cl.values() if len(c)>1])
def occurs(t,lam,s):
    k=len(s)
    for c in combinations(range(len(t)),k):
        w=[t[i] for i in c]
        if max(w)<=lam[c[-1]] and all((w[i]<w[j])==(s[i]<s[j]) for i in range(k) for j in range(i)): return True
    return False
def stat(t,lam,kind):
    n=len(t); top=frozenset(t[i] for i in range(n-1) if lam[i]==lam[i+1] and t[i]>t[i+1])
    return top if kind=='Destop' else frozenset(t)-top   # Ascbot_F is the complement of Destop_F
def oplus(a,b): return tuple(a)+tuple(x+3 for x in b)
for sg in [(),(1,),(1,2),(2,1)]:
    for n in range(3,7):
        bad=[];tot=0
        for lam in product(range(n,0,-1),repeat=n):
            if lam[0]!=n or any(lam[i]<lam[i+1] for i in range(n-1)) or any(lam[i]<n-i for i in range(n)): continue
            tot+=1
            T=[t for t in permutations(range(1,n+1)) if all(t[i]<=lam[i] for i in range(n))]
            A=Counter(stat(t,lam,'Destop') for t in T if not occurs(t,lam,oplus((2,3,1),sg)))
            B=Counter(stat(t,lam,'Destop') for t in T if not occurs(t,lam,oplus((3,1,2),sg)))
            if A!=B: bad.append((lam,[(sorted(x),A[x],B[x]) for x in set(A)|set(B) if A[x]!=B[x]][:2]))
        print('sigma',sg,'n',n,'boards',tot,'bad',len(bad),bad[:2],flush=True)
