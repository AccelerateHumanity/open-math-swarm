# E8: does some 2-closed A, theta not in A, admit an increasing path e -> s_theta with labels in A ?
# Relaxation: project the path x -> x^{-1} lambda onto W-orbits of dominant weights.
import sys, itertools, random, time
from collections import deque
from pysat.solvers import Solver
# E8 Bourbaki: chain 1-3-4-5-6-7-8, 2-4  (0-indexed)
n=8; E=[(0,2),(2,3),(3,4),(4,5),(5,6),(6,7),(1,3)]
C=[[2 if i==j else 0 for j in range(n)] for i in range(n)]
for a,b in E: C[a][b]=C[b][a]=-1
def refl_w(v,i): # v in fundamental weight coordinates
    c=v[i]; return tuple(v[j]-c*C[i][j] for j in range(n))
simple=[tuple(int(i==j) for j in range(n)) for i in range(n)]
def ip(a,b): return sum(a[i]*C[i][j]*b[j] for i in range(n) for j in range(n))
R=set(simple); st=list(simple)
while st:
    r=st.pop()
    for i in range(n):
        c=ip(r,simple[i])
        if c<0:
            q=tuple(r[j]-c*(j==i) for j in range(n))
            if q not in R: R.add(q); st.append(q)
R=sorted(R,key=lambda r:(sum(r),r)); N=len(R); assert N==120
ix={r:k for k,r in enumerate(R)}; th=N-1; T=R[th]; print("theta",T)
Rw=[tuple(sum(r[i]*C[i][j] for i in range(n)) for j in range(n)) for r in R]
triples=[(ix[a],ix[b],ix[tuple(x+y for x,y in zip(a,b))]) for a,b in itertools.combinations(R,2) if tuple(x+y for x,y in zip(a,b)) in ix]
print("A2 triples",len(triples))
def build(lam):
    lam=tuple(lam); m=sum(l*t for l,t in zip(lam,T))
    end=tuple(l-m*t for l,t in zip(lam,Rw[th]))
    idx={lam:0}; V=[lam]; out=[]; k=0
    # nodes going down; keep those >= end : v-end in root cone, tested through v = lam - sum coeffs
    co=[(0,)*n]; lim=tuple(m*t for t in T)
    while k<len(V):
        v=V[k]; o=[]
        for a in range(N):
            if a==th: continue
            c=sum(x*y for x,y in zip(v,R[a]))
            if c>0:
                cc=tuple(x+c*y for x,y in zip(co[k],R[a]))
                if any(x>y for x,y in zip(cc,lim)): continue
                w=tuple(x-c*y for x,y in zip(v,Rw[a]))
                if w not in idx: idx[w]=len(V); V.append(w); co.append(cc)
                o.append((a,idx[w]))
        out.append(o); k+=1
    e=idx[end]; rev=[[] for _ in V]
    for i,o in enumerate(out):
        for a,j in o: rev[j].append(i)
    good={e}; q=[e]
    while q:
        for i in rev[q.pop()]:
            if i not in good: good.add(i); q.append(i)
    out=[[(a,j) for a,j in o if j in good] if i in good else [] for i,o in enumerate(out)]
    print("lambda",lam,"nodes",len(good),"edges",sum(map(len,out)),flush=True)
    return out,e
def reach(G,A):
    out,e=G; seen=bytearray(len(out)); seen[0]=1; q=[0]
    while q:
        for a,j in out[q.pop()]:
            if A[a] and not seen[j]:
                if j==e: return True
                seen[j]=1; q.append(j)
    return False
def maximal(G,A):   # greedy maximal non-reaching label set containing A : incremental
    out,e=G; A=A[:]; seen=bytearray(len(out)); seen[0]=1; q=[0]; blocked=[[] for _ in range(N)]
    def run(q,seen,log):
        while q:
            i=q.pop()
            for a,j in out[i]:
                if not seen[j]:
                    if A[a]:
                        seen[j]=1; log.append(j)
                        if j==e: return True
                        q.append(j)
        return False
    assert not run(q,seen,[])
    order=[a for a in range(N) if not A[a] and a!=th]; random.shuffle(order)
    for a in order:
        A[a]=1; log=[]
        q=[]
        for i in range(len(out)):
            if seen[i]:
                for b,j in out[i]:
                    if b==a and not seen[j]:
                        seen[j]=1; log.append(j); q.append(j)
        bad = bool(seen[e]) or run(q,seen,log)
        if bad:
            A[a]=0
            for j in log: seen[j]=0
    return A
if __name__=="__main__":
    lams=[tuple(int(x) for x in s) for s in sys.argv[2:]]; limit=float(sys.argv[1])
    Gs=[build(l) for l in lams]
    S=Solver('cadical153'); S.add_clause([-(th+1)])
    for a,b,c in triples: S.add_clause([-(a+1),-(b+1),c+1])
    cuts=[0]*len(Gs); t0=time.time(); sizes=[]; it=0
    while time.time()-t0<limit:
        if not S.solve(): print("UNSAT cuts",cuts,"time",time.time()-t0); break
        mod=S.get_model(); A=[1 if mod[k]>0 else 0 for k in range(N)]
        for g,G in enumerate(Gs):
            if not reach(G,A):
                for _ in range(3):
                    M=maximal(G,A); L=[a+1 for a in range(N) if not M[a] and a!=th]
                    S.add_clause(L); sizes.append(len(L))
                cuts[g]+=1; break
        else:
            print("PASSES","".join(map(str,A)),"cuts",cuts); break
        it+=1
        if it%50==0: print(it,cuts,"avg cut",sum(sizes[-150:])/len(sizes[-150:]),round(time.time()-t0),flush=True)
