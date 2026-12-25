# Checks (1) log-concavity of the lacking polynomial for random graphs,
# (2) the signature claim (exactly <=1 positive eigenvalue) for the forms Q_{B,S} of the proof.
import itertools, random, math, numpy as np
from collections import Counter
random.seed(1)
def lackset(N,E):  # sink 0
    P=set()
    for o in itertools.product((0,1),repeat=len(E)):
        ind=[0]*N
        for (a,b),t in zip(E,o): ind[(a,b)[t]]+=1
        if all(ind[v]>=1 for v in range(1,N)): P.add(tuple(ind[v]-1 for v in range(1,N)))
    R=set(P); st=list(P)
    while st:
        l=st.pop()
        for i in range(N-1):
            if l[i]:
                k=l[:i]+(l[i]-1,)+l[i+1:]
                if k not in R: R.add(k); st.append(k)
    return R
def con(B,i): return {m[:i]+(m[i]-1,)+m[i+1:] for m in B if m[i]}
def e(t): return 0 if t<0 else 1/math.factorial(t)
def V(r,B,S,x):
    s=0
    for m in B:
        for l in itertools.product(*[range(a+1) if i in S else (0,) for i,a in enumerate(m)]):
            w=e(sum(l)+len(S)-1-r)
            if w:
                for a,b,c in zip(m,l,x): w*=c**(a-b)/math.factorial(a-b)
                s+=w
    return s
def Q(B,S,x):
    n=len(x); M=np.zeros((n+1,n+1))
    for i in range(n):
        for j in range(n): M[i,j]=V(0,con(con(B,i),j),S,x)
        M[i,n]=M[n,i]=V(1,con(B,i),S,x)
    M[n,n]=V(2,B,S,x); return M
def lc(a): return all(a[i]**2>=a[i-1]*a[i+1] for i in range(1,len(a)-1))
def K(m,n): return m+n,[(i,m+j) for i in range(m) for j in range(n)]
for t in range(150):
    if t<4: N,Ed=K(*[(2,2),(2,4),(3,3),(3,4)][t])
    else:
        N=random.randint(2,6); Ed=[(random.randrange(v),v) for v in range(1,N)]
        for _ in range(random.randint(0,11-N)):
            a,b=random.sample(range(N),2); Ed.append((a,b))
    P=lackset(N,Ed); c=Counter(map(sum,P)); a=[c[i] for i in range(max(c)+1)]
    assert lc(a),(Ed,a)
    if t<4: print(N,a)
    d=max(c); n=N
    if d>=2 and len(P)<60 and n<=5:
        B={(d-sum(l),)+l for l in P}
        for S in [set(range(1,n)),{1},{0},set(range(n))]:
            x=[random.random()**3 for _ in range(n)]
            ev=np.linalg.eigvalsh(Q(B,S,x)); assert ev[-2]<1e-9*ev[-1],(Ed,S,ev)
print("ok")
