# Traetta conj 2.5: for each pair of margins search row/col orders + entries by SAT
import sys, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
def parts(n,k,mx):
    if k==0:
        if n==0: yield ()
        return
    for a in range(min(mx,n-k+1),0,-1):
        for r in parts(n-a,k-1,a): yield (a,)+r
def GR(h,k): return all(sum(h[:t])<=sum(min(x,t) for x in k) for t in range(1,len(h)+1))
def solve(h,k):
    m,n=len(h),len(k); cnt=[0]
    def V(): cnt[0]+=1; return cnt[0]
    p=[[V() for _ in range(n)] for _ in range(m)]; q=[[V() for _ in range(n)] for _ in range(m)]
    cl=[]
    for i in range(m):
        for j in range(n): cl.append([-p[i][j],-q[i][j]])
    lines=[([(p[i][j],q[i][j]) for j in range(n)]) for i in range(m)]
    cols=[([(p[i][j],q[i][j]) for i in range(m)]) for j in range(n)]
    for fam,w in ((lines,h),(cols,k)):
        vals=sorted(set(w)); sel=[{v:V() for v in vals} for _ in fam]
        for s in sel:
            cl.append(list(s.values())); cl+=[[-a,-b] for a,b in itertools.combinations(s.values(),2)]
        for v in vals:
            e=CardEnc.equals([s[v] for s in sel],w.count(v),top_id=cnt[0],encoding=EncType.seqcounter); cl+=e.clauses; cnt[0]=max(cnt[0],e.nv)
        for L,s in zip(fam,sel):
            # alternation: state last sign; sequential counter
            N=len(L); mxw=max(vals)
            lastp=None
            prevc=None
            for idx,(a,b) in enumerate(L):
                lp=V() # last nonzero is + (arbitrary if none)
                cl+=[[-a,lp],[-b,-lp]]
                if lastp is not None:
                    # nonzero => sign opposite of last, zero => copy ; initial lp free
                    cl+=[[-a,-lastp],[-b,lastp],[a,b,-lp,lastp],[a,b,lp,-lastp]]
                lastp=lp
                c=[V() for _ in range(mxw+2)] # c[t]: count>=t
                cl.append([c[0]])
                for t in range(1,mxw+2):
                    if prevc is None:
                        if t==1: cl+=[[-c[1],a,b],[c[1],-a],[c[1],-b]]
                        else: cl.append([-c[t]])
                    else:
                        cl+=[[-prevc[t],c[t]],[-c[t],prevc[t],a,b],[-c[t],prevc[t-1]],[-prevc[t-1],-a,c[t]],[-prevc[t-1],-b,c[t]]]
                prevc=c
            for v in vals: cl+=[[-s[v],prevc[v]],[-s[v],-prevc[v+1]]]
    with Cadical153(bootstrap_with=cl) as S: return S.solve()
tot=0
for m,n in [(2,2),(2,3),(3,3),(3,4),(4,4),(3,5),(3,6),(3,7),(4,5),(5,5),(4,6),(5,6),(4,7),(6,6)]:
    c=0
    for T in range(max(m,n),m*n+1):
        for h in parts(T,m,n):
            for k in parts(T,n,m):
                if m==n and h<k: continue
                if GR(h,k):
                    c+=1
                    if not solve(h,k): print("COUNTEREXAMPLE",m,n,h,k,flush=True)
    print(m,n,c,flush=True)
