# For prime powers q=p^k (k>=1), n | q-1: test the Lean predicate IsComerRamseyRep literally,
# and check whether X0 is sum-free. Reports reps for q<=LIM and any with k>1.
import sys
from sympy import factorint
import itertools
LIM=int(sys.argv[1])
def field(p,k):
    q=p**k
    dig=lambda a:[a//p**i%p for i in range(k)]
    und=lambda v:sum(c*p**i for i,c in enumerate(v))
    # find monic poly with x primitive
    for low in itertools.product(range(p),repeat=k):
        if low[0]==0: continue
        v=[1]+[0]*(k-1); seq=[]
        while True:
            seq.append(und(v))
            if k==1: v=[v[0]*low[0]%p]
            else:
                c=v[-1]; v=[0]+v[:-1]; v=[(a-c*b)%p for a,b in zip(v,low)]
            if v==[1]+[0]*(k-1) or len(seq)>=q: break
        if len(seq)==q-1 and len(set(seq))==q-1: 
            D=[dig(a) for a in range(q)]
            return seq,(lambda a,b:und([(x+y)%p for x,y in zip(D[a],D[b])]))
reps=[];sf=[]
for q in range(2,LIM+1):
    f=factorint(q)
    if len(f)>1: continue
    (p,k),=f.items()
    pw,add=field(p,k)
    for n in range(1,q):
        if (q-1)%n: continue
        X=[set(pw[i::n]) for i in range(n)]
        one=X[0]
        S={add(1,b) for b in one}   # 1+X0; X0+X0 = X0*(1+X0)
        sumfree=not(S&one)
        if sumfree and q>n**4+5: sf.append((q,n))
        if not sumfree: continue
        full=set(range(q))
        def plus(A,B): return {add(a,b) for a in A for b in B}
        if any({pw[(pw.index(x)+(0 if p==2 else (q-1)//2))%(q-1)] for x in X[i]}!=X[i] for i in range(n)): continue
        if plus(one,one)!=full-one: continue
        if all(plus(one,X[j])==full-{0} for j in range(1,n)): reps.append((q,p,k,n))
print("reps (q,p,k,n):",reps)
print("sum-free X0 with q>n^4+5:",sf)
