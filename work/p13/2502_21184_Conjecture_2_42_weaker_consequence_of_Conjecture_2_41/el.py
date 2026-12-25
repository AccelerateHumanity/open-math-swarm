# test natural transposition edge labellings of D_S(lambda) for (dual) EL property
import itertools,sys
from collections import defaultdict,Counter
M=int(sys.argv[1])
def forests(m):
    def rec(A):
        p=len(A)
        if p==m: yield tuple(A);return
        a=p
        while True:
            yield from rec(A+[a])
            if a==0:break
            a=A[a-1]
    return rec([])
def poset(A,mult):
    m=len(A);g=len(mult);out=[]
    def rec(x,rem):
        p=len(x)
        if p==m: out.append(tuple(x));return
        lo=max([0]+[x[q] for q in range(A[p],p)])
        for c in range(lo,g):
            if rem[c]:
                rem[c]-=1;rec(x+[c],rem);rem[c]+=1
    rec([],list(mult))
    inv=lambda y:sum(y[i]>y[j] for i in range(m) for j in range(i+1,m))
    out.sort(key=lambda y:(inv(y),y))
    K=[[sum(1 for q in y[:k] if q<=c) for k in range(1,m) for c in range(g-1)] for y in out]
    n=len(out)
    lt=[[j for j in range(i+1,n) if all(p>=q for p,q in zip(K[i],K[j]))] for i in range(n)]
    cov=[]
    for i in range(n):
        s=set(lt[i])
        for j in lt[i]: s-=set(lt[j])
        cov.append(sorted(s))
    return out,lt,cov
def mults(m):
    for s in range(1<<(m-1)):
        r=[1]
        for i in range(m-1):
            if s>>i&1: r.append(1)
            else: r[-1]+=1
        yield r
Ps=[]
for m in range(3,M+1):
    for A in forests(m):
        for mu in mults(m):
            P=poset(A,mu)
            if len(P[0])>2: Ps.append((A,mu,P))
print(len(Ps),"posets")
raw=[]
for A,mu,(E,lt,cov) in Ps:
    n=len(E);lab={}
    for x in range(n):
        for y in cov[x]:
            d=[i for i in range(len(A)) if E[x][i]!=E[y][i]]
            assert len(d)==2
            i,j=d
            lab[x,y]=(i,j,E[x][i],E[x][j])   # a_i class < a_j class
    raw.append(lab)
def test(f,dual,weak):
    for (A,mu,(E,lt,cov)),lab in zip(Ps,raw):
        n=len(E)
        if dual:
            up=[[] for _ in range(n)]
            for (x,y),l in lab.items(): up[y].append((f(l),x))
        else:
            up=[[] for _ in range(n)]
            for (x,y),l in lab.items(): up[x].append((f(l),y))
        for x in range(n):
            # rising chains from x: dfs ; count per endpoint, plus lexicographically-first condition
            cnt=Counter({x:1}); first={}
            st=[(x,None,())]
            while st:
                y,last,w=st.pop()
                for l,z in up[y]:
                    if last is None or l>last or (weak and l==last):
                        cnt[z]+=1
                        if cnt[z]>1: return (A,mu,E[x],E[z],'two rising')
                        first[z]=w+(l,); st.append((z,l,w+(l,)))
            # each z>x has rising chain?
            reach=[[z] for z in ()]
            S={x};stack=[x]
            while stack:
                y=stack.pop()
                for l,z in up[y]:
                    if z not in S: S.add(z);stack.append(z)
            for z in S:
                if cnt[z]!=1: return (A,mu,E[x],E[z],'no rising')
    return None
def nm(k): return ' '.join(k)
opts={'i':0,'j':1,'u':2,'v':3}
seen=0;res=Counter()
for r in range(1,5):
    for ks in itertools.permutations('ijuv',r):
        for sg in itertools.product((1,-1),repeat=r):
            f=lambda l:tuple(s*l[opts[k]] for k,s in zip(ks,sg))
            for dual in (0,1):
                for weak in (0,1):
                    t=test(f,dual,weak)
                    if t is None: print("RISING-UNIQUE",ks,sg,"dual" if dual else "","weak" if weak else "strict",flush=True)
                    else: res[t[0:2].__repr__()]+=1
print(res.most_common(5))
