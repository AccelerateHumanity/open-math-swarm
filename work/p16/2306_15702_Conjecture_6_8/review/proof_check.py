# Independent recheck: builds the graph from the group, compares with the data in solution.lean, recounts.
import re, sys, os, itertools
from collections import Counter, deque
here=os.path.dirname(os.path.abspath(__file__))
src=open(here+'/../solution.lean').read()
lst=lambda n:list(map(int,re.search(r'def '+n+r' : List ℕ := \[([^\]]*)\]',src).group(1).split(',')))
nbr,row=lst('nbr'),lst('distRow')
P=sorted(itertools.permutations(range(3)))
V=[(p,z) for p in P for z in range(4)]; ix={v:i for i,v in enumerate(V)}
def bfs(A,s):
    d={s:0};q=deque([s])
    while q:
        x=q.popleft()
        for y in A[x]:
            if y not in d: d[y]=d[x]+1;q.append(y)
    return [d.get(i,10**6) for i in range(len(A))]
r=(1,2,0);r2=(2,0,1);s=(0,2,1);t=(1,0,2)
S=[(r,0),(r2,0),(s,1),(s,3),(t,2)]
for name,m in (('g*c = g after c',lambda g,c:tuple(g[c[i]] for i in range(3))),('g*c = c after g',lambda g,c:tuple(c[g[i]] for i in range(3)))):
    A=[sorted(ix[(m(p,c),(z+e)%4)] for c,e in S) for p,z in V]
    print(name,'equals Lean adjacency:',all(sum(1<<j for j in A[i])==nbr[i] for i in range(24)))
A=[[j for j in range(24) if nbr[i]>>j&1] for i in range(24)]
assert all(n<2**24 for n in nbr) and all(i in A[j] for i in range(24) for j in A[i]) and all(i not in A[i] for i in range(24))
D=[bfs(A,i) for i in range(24)]
T=[[row[i]//8**j%8 for j in range(24)] for i in range(24)]
print('degrees',set(map(len,A)),'BFS == table:',D==T,'diameter',max(map(max,D)),'distance sums',set(map(sum,D)))
def analyse(D):
    n=len(D);nt=ultra=True;e=Counter()
    for u in range(n):
        for v in range(n):
            h=Counter(D[x][u]-D[x][v] for x in range(n))
            if sum(h[k] for k in h if k<0)!=sum(h[k] for k in h if k>0): nt=False
            if any(h[k]!=h[-k] for k in list(h)): ultra=False;e[tuple(h[k]-h[-k] for k in range(1,5))]+=1
    return nt,ultra,dict(e)
print('NT, ultra, asymmetries (e1..e4): ordered pairs',analyse(D))
u,v=0,14
print('u,v',V[u],V[v]);
for x in range(24): print(x,V[x],D[x][u],D[x][v],D[x][u]-D[x][v])
h=Counter(D[x][u]-D[x][v] for x in range(24));print(sorted(h.items()))
n=lambda a,u,v:sum(D[x][u]<a+D[x][v] for x in range(24))
for a in range(-4,5): print('a',a,n(a,u,v),n(a,v,u))
for m in (2,3):
    B=[[j*m+l for j in A[i] for l in range(m)]+[i*m+l for l in range(m) if l!=k] for i in range(24) for k in range(m)]
    print('blow-up',m,analyse([bfs(B,i) for i in range(24*m)])[:2])
