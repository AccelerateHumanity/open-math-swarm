# Independent check using the literal Lean definitions: enumerate all step sequences by
# dynamic programming, word length by BFS on the group (no max-formula assumed for BFS).
from fractions import Fraction as Q
from collections import Counter
A=(1,-1,2,-2)
def mul(u,a): return u[:-1] if u and u[-1]==-a else u+(a,)
S=[(a,b) for a in A for b in A]
assert len(set(S))==16 and all((-a,-b) in S for a,b in S)
def bfs(R,step,e):
    d={e:0}; fr=[e]
    for r in range(1,R+1):
        nx=[]
        for g in fr:
            for s in S:
                h=step(g,s)
                if h not in d: d[h]=r; nx.append(h)
        fr=nx
    return d
R=4
full=lambda g,s:(mul(g[0],s[0]),mul(g[1],s[1]))
quo=lambda g,s:mul(g,s[1])
dG=bfs(R,full,((),())); dQ=bfs(R,quo,())
assert all(d==max(len(g[0]),len(g[1])) for g,d in dG.items())
assert all(d==len(g) for g,d in dQ.items())
def E(step,e,d):
    c=Counter({e:1}); out=[]
    for n in range(1,R+1):
        c2=Counter()
        for g,m in c.items():
            for s in S: c2[step(g,s)]+=m
        c=c2; out.append(Q(sum(m*d[g] for g,m in c.items()),16**n))
    return out
eG,eQ=E(full,((),()),dG),E(quo,(),dQ)
# radial chain for one coordinate; coordinates are independent
p=[1.0]; tab={}
for n in range(1,4001):
    q=[0.0]*(len(p)+1)
    for i,x in enumerate(p):
        if i==0:q[1]+=x
        else:q[i+1]+=.75*x;q[i-1]+=.25*x
    p=q
    if n<=R or n in(100,1000,4000):
        cum=0;m=0
        for i,x in enumerate(p): m+=i*((cum+x)**2-cum**2);cum+=x
        tab[n]=(m,sum(i*x for i,x in enumerate(p)))
for n in range(1,R+1):
    assert abs(tab[n][0]-eG[n-1])<1e-12 and abs(tab[n][1]-eQ[n-1])<1e-12
print("ball",len(dG),"E G",eG,"E G/N",eQ)
for n in(100,1000,4000):print(n,"G",tab[n][0]/n,"G/N",tab[n][1]/n)
