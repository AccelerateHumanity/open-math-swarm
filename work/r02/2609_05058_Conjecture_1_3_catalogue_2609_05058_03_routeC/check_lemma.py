"""Numerical tests of the lemmas: symmetric C supported on random graphs, several rank-deficient constructions."""
import random, itertools
from fractions import Fraction as Fr
P=1000003
def rk(M):
    M=[r[:] for r in M]; r=0
    if not M or not M[0]: return 0
    for c in range(len(M[0])):
        k=next((i for i in range(r,len(M)) if M[i][c]%P),None)
        if k is None: continue
        M[r],M[k]=M[k],M[r]; inv=pow(M[r][c],-1,P)
        for i in range(r+1,len(M)):
            f=M[i][c]*inv%P
            if f: M[i]=[(x-f*y)%P for x,y in zip(M[i],M[r])]
        r+=1
    return r
def R(): return random.randrange(1,P)
def sample():
    n=random.randint(3,6); C=[[0]*n for _ in range(n)]
    t=random.choice("abcd")
    if t=='a': # sparse
        for i in range(n):
            for j in range(i):
                if random.random()<.5: C[i][j]=C[j][i]=R()
    elif t in 'bd': # bipartite block of small rank, plus something inside one side
        s=random.randint(1,n-1); k=random.randint(1,2)
        U=[[R() for _ in range(k)] for _ in range(n)]
        for i in range(s):
            for j in range(s,n): C[i][j]=C[j][i]=sum(x*y for x,y in zip(U[i],U[j]))%P
        if t=='d':
            for i in range(s,n):
                for j in range(s,i):
                    if random.random()<.4: C[i][j]=C[j][i]=R()
    else: # 0/1 matrices: many coincidences
        for i in range(n):
            for j in range(i):
                C[i][j]=C[j][i]=random.randint(0,1)
    E=[(i,j) for i in range(n) for j in range(i) if C[i][j] or random.random()<.2]
    return n,C,E
worst=None
for it in range(400):
    n,C,E=sample(); p=rk(C)
    if p==0: continue
    deg=[sum(v in e for e in E) for v in range(n)]; D=max(deg)
    adj=[[0]*n for _ in range(n)]
    for i,j in E: adj[i][j]=adj[j][i]=1
    tot0=tota=0; N=0
    cache={}
    def rank(A,B):
        k=(A,B)
        if k not in cache:
            cache[k]=cache[(B,A)]=rk([[C[i][j] for j in sorted(B)] for i in sorted(A)])
        return cache[k]
    for o in itertools.permutations(range(n)):
        N+=1; pre=[frozenset(o[:i]) for i in range(n+1)]
        r=[[rank(pre[i],pre[j]) if i and j else 0 for j in range(n+1)] for i in range(n+1)]
        for i in range(1,n+1):
            for j in range(1,n+1):
                if i!=j and adj[o[i-1]][o[j-1]]:
                    if i<j and r[i][j]>r[i-1][j-1]: tot0+=1
                    tota+=r[i][j-1]-r[i-1][j-1]
    m=Fr(tot0,N); a=Fr(tota,N); g=p-Fr(p*(p-1),2*n)
    assert a<=(D+1)*g, ("Lemma arcs",n,C,E)
    assert m<=a+Fr(p,2), ("Lemma edges",n,C,E)
    sharp=D*(p-Fr(p*p,2*n))+Fr(p*(n-p),4*n)
    if len(set(deg))==1 or True:
        d=m-sharp
        if worst is None or d>worst[0]: worst=(d,n,p,D,C,E)
print("lemmas ok; largest excess of E[#kappa=0] over the sharp target:",worst)
