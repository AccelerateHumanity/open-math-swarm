"""m = 2 mod 3. Minimal arc 0..D (t_0=t_D), inner positions J with partners p_j in (D,m).
Finds a decision tree (tests: p_j mod 3, p_i<p_j); every leaf is one explicit two-reversal colouring
(edges a<b, witnesses x,y) of the tour itself or of the tour with one arc [s,t] reversed. Emits Lean."""
import itertools,sys
from cover import CA,CB
sys.setrecursionlimit(10000)
def concretes(res,J,f,perm,Dmin):
    out=[]
    for D in (Dmin,Dmin+3,Dmin+9):
        for g in (1,4,10):
            q={};cur=D
            for i in perm:
                cur+=g
                while cur%3!=f[i]: cur+=1
                q[J[i]]=cur
            for e in (1,7):
                m=cur+e
                while m%3!=2: m+=1
                out.append(dict(D=D,m=m,**{'p%d'%j:q[j] for j in J}))
    return out
def ev(s,env): return eval(s,{},env)
def candidates(J):
    base=['0','D']+[str(j) for j in J]+['p%d'%j for j in J]
    cls={'0':'w','D':'w'}; 
    for j in J: cls[str(j)]=cls['p%d'%j]=str(j)
    c=[]
    for rr in [None,('0','D')]+[(str(j),'p%d'%j) for j in J]:
        # names of each edge: (tag, base) meaning edge before/after new place of base visit
        c.append((rr,base,cls))
    return c
def options(env,J):
    """set of (rr, edgeA, edgeB, X, Y): edge=(side,base visit whose vertex is used); X,Y base visits"""
    out=set(); m=env['m']
    for rr,base,cls in candidates(J):
        if rr: s,t=ev(rr[0],env),ev(rr[1],env); mp=lambda x:s+t-x if s<=x<=t else x
        else: mp=lambda x:x
        pos={n:mp(ev(n,env)) for n in base}
        E=[(side,n,(pos[n]-(side=='-'))%m) for n in base for side in '-+']
        for A in E:
            for B in E:
                a,b=A[2],B[2]
                if not a<b or (b-a-2*m)%3: continue
                for x in base:
                    if cls[x]==cls[A[1]] and CA(pos[x],a,b,m):
                        for y in base:
                            if cls[y]==cls[B[1]] and CB(pos[y],a,b,m): out.add((rr,A[:2],B[:2],x,y))
    return out
def build(res,J,Dmin):
    S={}
    for f in itertools.product(range(3),repeat=len(J)):
        for p in itertools.permutations(range(len(J))):
            o=None
            for env in concretes(res,J,f,p,Dmin):
                z=options(env,J); o=z if o is None else o&z
            assert o,(res,J,f,p)
            S[(f,p)]=o
    k=len(J); tests=[('r',i) for i in range(k)]+[('o',i,j) for i in range(k) for j in range(i+1,k)]
    memo={}
    def split(K,t):
        if t[0]=='r': return [[s for s in K if s[0][t[1]]==v] for v in range(3)]
        return [[s for s in K if s[1].index(t[1])<s[1].index(t[2])],[s for s in K if s[1].index(t[1])>s[1].index(t[2])]]
    def rec(K):
        key=frozenset(K)
        if key in memo: return memo[key]
        com=set.intersection(*[S[s] for s in K])
        if com:
            r=(1,('leaf',min(com,key=lambda o:(o[0] is not None,o[0]!=('0','D'),str(o))))); memo[key]=r; return r
        best=None
        for t in tests:
            P=split(K,t)
            if any(len(x)==len(K) for x in P): continue
            P2=[rec(x) if x else (0,None) for x in P]; n=sum(x[0] for x in P2)
            if best is None or n<best[0]: best=(n,(t,[x[1] for x in P2]))
        memo[key]=best; return best
    return rec(list(S))
if __name__=="__main__":
    def show(t,J,ind=''):
        if t[0]=='leaf': print(ind,t[1]); return
        for v,c in enumerate(t[1]):
            if c is None: continue
            tt=t[0]; print(ind, 'p%d=%d mod 3'%(J[tt[1]],v) if tt[0]=='r' else 'p%d%sp%d'%(J[tt[1]],'<>'[v],J[tt[2]])); show(c,J,ind+'   ')
    for res,J,Dmin in ((0,(1,2),3),(1,(1,3),4),(2,(1,2,3),5)):
        n,t=build(res,J,Dmin); print('=== D = %d mod 3, positions'%res,J,'leaves',n); show(t,J)
