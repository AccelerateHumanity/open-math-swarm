# enumerate (up to S7) covering support families S with no "concave" direction.
# work with MISSING sets A (size b). v in R^S with sum v=0 is good if Q_J(v)<=0 for every J in closure(S) (and J=[7] for k=2)
import itertools, sys, numpy as np
b=int(sys.argv[1]); s=7-b
Sets=[sum(1<<i for i in c) for c in itertools.combinations(range(7),b)]
idx={m:i for i,m in enumerate(Sets)}
perms=[]
for p in itertools.permutations(range(7)):
    perms.append([idx[sum(1<<p[i] for i in range(7) if m>>i&1)] for m in Sets])
P=np.array(perms)               # 5040 x 35
Pw=(1<<P.astype(np.int64))
def canon(S): return int(Pw[:,list(S)].sum(1).min())
def members(mask): return [i for i in range(35) if mask>>i&1]
def closure(S):
    cl=set(); fr={127}
    base=[Sets[i] for i in S]
    while fr:
        n={j&a for j in fr for a in base}-cl
        cl|=n; fr=n
    cl.discard(0); return cl
def QJ(S,J):
    B=[Sets[i] for i in S]
    return np.array([[1 if (x&y&J) else 0 for y in B] for x in B],float)
rng=np.random.default_rng(0)
def good_dir(S):
    """search v; returns v or None (numeric search, 1-dim exact)"""
    n=len(S); Js=list(closure(S))
    if b==3: Js.append(127)
    sing=[J for J in closure(S) if bin(J).count('1')==1]
    rows=[[1]*n]+[[1 if Sets[i]&J else 0 for i in S] for J in sing]
    M=np.array(rows,float)
    u,sv,vt=np.linalg.svd(M); r=int((sv>1e-9).sum()); K=vt[r:]
    if len(K)==0: return None
    Qs=[K@QJ(S,J)@K.T for J in Js]
    if len(K)==1:
        return K[0] if all(q[0,0]<=1e-9 for q in Qs) else None
    # minimise max_J by random + local search
    best=None
    for t in range(12):
        z=rng.normal(size=len(K)); z/=np.linalg.norm(z)
        for it in range(300):
            vals=[z@q@z for q in Qs]; m=max(vals)
            if m<=1e-9: return z@K
            q=Qs[int(np.argmax(vals))]; g=2*q@z; gn=g@g
            if gn<1e-14: break
            z=z-(m+1e-3)/gn*g*0.7; nz=np.linalg.norm(z)
            if nz<1e-6: break
            z/=nz
    return None
if __name__=="__main__":
    level={0:None}; cur={0}; tot=[]
    # rigidity isn't hereditary, but goodness w.r.t. ALL J is upward closed: prune only by that
    allJ=list(range(1,128))
    def good_all(S):
        global closure
        n=len(S); M=np.array([[1 if Sets[i]>>e&1 else 0 for i in S] for e in range(7)]+[[1]*n],float)
        u,sv,vt=np.linalg.svd(M); r=int((sv>1e-9).sum()); K=vt[r:]
        if len(K)!=1: return False
        k=K[0]
        return all(k@QJ(S,J)@k<=1e-9 for J in allJ)
    cur={0}
    for n in range(1,20):
        nxt=set(); 
        for m in cur:
            for i in range(35):
                if not m>>i&1: nxt.add(canon(members(m|1<<i)))
        keep=set()
        for m in nxt:
            S=members(m)
            # good circuit containing: test all sub-circuits through new kernel: brute subsets when small kernel
            K=n-np.linalg.matrix_rank(np.array([[1 if Sets[i]>>e&1 else 0 for i in S] for e in range(7)]+[[1]*n]))
            bad=False
            if K>0:
                for r in range(4,min(n,8)+1):
                    for sub in itertools.combinations(S,r):
                        if good_all(sub): bad=True;break
                    if bad:break
            if not bad: keep.add(m)
        cur=keep
        fin=[]
        for m in cur:
            S=members(m); inter=127
            for i in S: inter&=Sets[i]
            if inter: continue
            if good_dir(S) is None: fin.append(m)
        print(n,"orbits",len(nxt),"keep",len(cur),"covering&rigid",len(fin),flush=True)
        tot+=fin
        if not cur: break
    open(f"{sys.path[0]}/rigid_b{b}.txt","w").write("\n".join(map(str,tot)))
