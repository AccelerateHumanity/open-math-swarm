# numeric tests of (A) direct lemma: sum_v |A\L(v)| <= p-1  =>  P(H,L) >= P(H,m), H=K_p v G, m=p+k
# and (B) recursion gain: P(H,L) >= min_{size m-1 lists tested via exact P_l is too costly} -> test the averaging identity
import random, itertools
def count(n,adj,L):
    col=[None]*n
    def rec(i):
        if i==n: return 1
        t=0
        for c in L[i]:
            if all(col[j]!=c for j in adj[i] if j<i):
                col[i]=c; t+=rec(i+1)
        col[i]=None
        return t
    return rec(0)
def H(p,n,E):
    N=p+n; adj=[set() for _ in range(N)]
    for i in range(p):
        for j in range(N):
            if i!=j: adj[i].add(j); adj[j].add(i)
    for a,b in E: adj[p+a].add(p+b); adj[p+b].add(p+a)
    return N,adj
random.seed(1)
Gs=[(2,[]),(3,[]),(3,[(0,1)]),(4,[(0,2),(0,3),(1,2),(1,3)]),(5,[(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)])]
chi=[1,1,2,2,2]
tests=0; tight=0
for (n,E),x in zip(Gs,chi):
  for p in range(1,4):
    for k in range(x,x+2):
      if p+n>7: continue
      m=p+k; N,adj=H(p,n,E); A=list(range(m)); Z=count(N,adj,[A]*N)
      for _ in range(60):
        L=[set(A) for _ in range(N)]; D=random.randint(0,p-1)
        for _ in range(D):
          v=random.randrange(N); ins=[c for c in L[v] if c<m]
          if not ins: continue
          L[v].remove(random.choice(ins)); L[v].add(random.choice([c for c in range(m,m+m) if c not in L[v]]))
        r=count(N,adj,[sorted(s) for s in L]); tests+=1
        assert r>=Z,(p,k,n,E,L); tight+= r==Z
        # averaging identity
        v=random.randrange(N); s=sum(count(N,adj,[sorted(L[u]-({c} if u==v else set())) for u in range(N)]) for c in L[v])
        assert s==(m-1)*r
        # fibre bound P(H)<= (k+1)P(H-v)
        L2=[A]*N; L2=list(L2); L2[v]=[99]; assert Z<=(k+1)*count(N,adj,L2)
print("ok",tests,"equal",tight)
