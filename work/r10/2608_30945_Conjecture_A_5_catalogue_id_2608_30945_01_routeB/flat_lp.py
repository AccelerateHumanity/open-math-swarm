"""Strong claim test, 'flat' asymptotic version. k distinct pre-terminals p_t (label sets A_t containing t), v's whose
out-neighbourhood is Q subset of the p's plus extra label vertices. Is there a measure on the types of v and capacities c with
|Z(S)|<=c(T-S) for all S but |Z_{p_t}(S_t)| >= c(T-S_t)+eps for every t, some S_t not containing t ?"""
import itertools,sys,random,time
import numpy as np
from scipy.optimize import linprog
k=int(sys.argv[1]); secs=float(sys.argv[2]); pure=len(sys.argv)>3
F=(1<<k)-1; Ss=range(1,F); pc=lambda x:bin(x).count('1')
def types(A):
    out={}
    labs=[1<<i for i in range(k)] if pure else range(1,F+1)
    ex={j:list(itertools.combinations_with_replacement(labs,j)) for j in range(k+1)}
    for Q in range(1<<k):
        q=[t for t in range(k) if Q>>t&1]
        for e in ex[k-len(q)]:
            Z=0;row=[]
            for S in Ss:
                h=sum(1 for t in q if A[t]&S)+sum(1 for x in e if x&S)
                row.append(h<pc(S))
                for t in q: pass
            zp=[]
            for t in range(k):
                for S in Ss:
                    if S>>t&1: continue
                    h=sum(1 for s in q if A[s]&S and s!=t)+sum(1 for x in e if x&S)
                    zp.append(h<pc(S))
            out[tuple(row+zp)]=(Q,e)
    return out
idx=[(t,S) for t in range(k) for S in Ss if not S>>t&1]
def solve(A):
    import highspy
    from scipy.optimize import milp,LinearConstraint,Bounds
    ty=types(A); K=list(ty); n=len(K); M=np.array(K,float).T
    r0=len(list(Ss)); nb=len(idx); N=n+k+1+nb  # mu,c,eps,b
    rows=[];lo=[];hi=[]
    for i,S in enumerate(Ss):
        r=np.zeros(N); r[:n]=M[i]
        for t in range(k):
            if not S>>t&1: r[n+t]=-1
        rows.append(r);lo.append(-np.inf);hi.append(0)
    for j,(t,S) in enumerate(idx):
        r=np.zeros(N); r[:n]=M[r0+j]
        for s in range(k):
            if not S>>s&1: r[n+s]=-1
        r[n+k]=-1; r[n+k+1+j]=-2
        rows.append(r);lo.append(-2);hi.append(np.inf)
    r=np.zeros(N);r[:n]=1;rows.append(r);lo.append(1);hi.append(1)
    r=np.zeros(N);r[n:n+k]=1;rows.append(r);lo.append(1);hi.append(1)
    for t in range(k):
        r=np.zeros(N)
        for j,(s,S) in enumerate(idx):
            if s==t:r[n+k+1+j]=1
        rows.append(r);lo.append(1);hi.append(k*99)
    c=np.zeros(N);c[n+k]=-1
    lb=np.zeros(N);ub=np.ones(N);lb[n+k]=-1
    I=np.zeros(N);I[n+k+1:]=1
    res=milp(c,constraints=LinearConstraint(np.array(rows),lo,hi),integrality=I,bounds=Bounds(lb,ub),options=dict(time_limit=120))
    if res.x is None: return None
    x=res.x
    return -res.fun,x[n:n+k],[(ty[K[i]],round(x[i],3)) for i in range(n) if x[i]>1e-6],[idx[j] for j in range(nb) if x[n+k+1+j]>.5]
if __name__=='__main__':
    opts=[[S for S in range(1,F+1) if S>>t&1] for t in range(k)]
    seen=set(); t0=time.time(); best={}
    al=list(itertools.product(*opts)); random.Random(1).shuffle(al)
    for A in al:
        if time.time()-t0>secs: break
        can=min(tuple(sorted((sum(1<<pi[i] for i in range(k) if A[t]>>i&1)*100+pi[t]) for t in range(k))) for pi in itertools.permutations(range(k)))
        if can in seen: continue
        seen.add(can); r=solve(A)
        e=None if r is None else round(r[0],4); best[e]=best.get(e,0)+1
        if e is not None and e>1e-6: print(A,r,flush=True)
    print(k,len(seen),best)
