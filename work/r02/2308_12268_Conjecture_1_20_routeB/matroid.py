# Tests: is every P^(m)-free family independent in the matroid of Lambda^r(V)/Lambda^r(W), codim W = r(m-1)?
import random,sys
from itertools import combinations
from math import comb
p=2**31-1
def det(M):
    M=[r[:] for r in M];n=len(M);d=1
    for c in range(n):
        q=next((i for i in range(c,n) if M[i][c]%p),None)
        if q is None:return 0
        if q!=c:M[c],M[q]=M[q],M[c];d=-d
        d=d*M[c][c]%p;iv=pow(M[c][c],p-2,p)
        for i in range(c+1,n):
            f=M[i][c]*iv%p
            if f:M[i]=[(x-f*y)%p for x,y in zip(M[i],M[c])]
    return d%p
def rank(M):
    M=[r[:] for r in M];rk=0
    if not M:return 0
    for c in range(len(M[0])):
        q=next((i for i in range(rk,len(M)) if M[i][c]),None)
        if q is None:continue
        M[rk],M[q]=M[q],M[rk];iv=pow(M[rk][c],p-2,p)
        for i in range(rk+1,len(M)):
            f=M[i][c]*iv%p
            if f:M[i]=[(x-f*y)%p for x,y in zip(M[i],M[rk])]
        rk+=1
        if rk==len(M):break
    return rk
def cliques(n,sg,m):
    r=len(sg);out=[]
    for Q in combinations(range(n),r*m):
        out.append([tuple(Q[i*m+(k if sg[i]>0 else m-1-k)] for i in range(r)) for k in range(m)])
    return out
def run(n,sg,m,trials,mode):
    r=len(sg);N=n-r*(m-1);E=list(combinations(range(n),r));C=cliques(n,sg,m)
    by={e:[] for e in E}
    for i,c in enumerate(C):
        for e in c:by[e].append(i)
    if mode=='gen':W=[[random.randrange(p) for _ in range(n)] for _ in range(N)]
    else:
        pts=[random.randrange(p) for _ in range(n)] if mode=='mom' else list(range(1,n+1))
        W=[[pow(x,j,p) for x in pts] for j in range(N)]
    if mode=='deg': # total degree <= N-r polynomials
        from itertools import product
        ex=[a for a in product(range(N-r+1),repeat=r) if sum(a)<=N-r]
        def vec(e):
            o=[]
            for a in ex:
                v=1
                for i in range(r):v=v*pow(e[i]+1,a[i],p)%p
                o.append(v)
            return o
        col={e:vec(e) for e in E}
    else:
        R=list(combinations(range(N),r))
        col={e:[det([[W[i][j] for j in e] for i in I]) for I in R] for e in E}
    target=comb(N,r);bad=0;sizes={}
    for t in range(trials):
        cnt=[m]*len(C);H=[];F=set(E);L=E[:];random.shuffle(L)
        # structured shuffles: bias
        if t%3==1:
            w=[random.random() for _ in range(n)];L.sort(key=lambda e:sum(w[i] for i in e)+.3*random.random())
        if t%3==2:
            w=[random.random()*2-1 for _ in range(r)];L.sort(key=lambda e:sum(w[i]*e[i] for i in range(r))+random.random())
        # remove from hitting set (all edges) as possible: L order: try to keep e in F
        cnt=[0]*len(C)
        for e in L:
            if all(cnt[c]<m-1 for c in by[e]):
                for c in by[e]:cnt[c]+=1
            else:H.append(e)
        sizes[len(H)]=sizes.get(len(H),0)+1
        if len(H)<target:print("COUNTEREXAMPLE",n,sg,m,H);return
        if rank([col[e] for e in H])<target:
            bad+=1
            if bad==1:print("  dependent free set; |H|",len(H),"target",target)
    print(mode,"n",n,"P",sg,"m",m,"target",target,"bad",bad,"/",trials,"sizes",sorted(sizes.items())[:4],flush=True)
if __name__=="__main__":
    for mode in ['gen','int','deg']:
        for sg in [(1,1),(1,-1)]:
            run(8,sg,2,60,mode);run(9,sg,3,60,mode)
        for sg in [(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1)]:
            run(7,sg,2,100,mode);run(8,sg,2,60,mode);run(11,sg,3,60,mode);run(12,sg,3,40,mode)
