# writes generator files: name / degree / perms  (projective actions, so the groups are the simple quotients)
import itertools,sys
class F:
    def __init__(s,p,k):
        s.p,s.k,s.q=p,k,p**k
        q=s.q
        def dig(a): return [(a//p**i)%p for i in range(k)]
        def und(d): return sum(c*p**i for i,c in enumerate(d))
        s.add=[[und([(x+y)%p for x,y in zip(dig(a),dig(b))]) for b in range(q)] for a in range(q)]
        s.neg=[und([(-x)%p for x in dig(a)]) for a in range(q)]
        if k==1:
            s.mul=[[a*b%p for b in range(q)] for a in range(q)]
        else:
            for c in itertools.product(range(p),repeat=k): # x^k = c ; look for x primitive
                a=[1]+[0]*(k-1);seen=[];
                while tuple(a) not in seen and any(a) and len(seen)<q:
                    seen.append(tuple(a)); t=a[-1]; a=[(u+t*v)%p for u,v in zip([0]+a[:-1],c)]
                if len(seen)==q-1 and tuple(a)==seen[0]: break
            else: raise Exception
            ex=[und(a) for a in seen]; lg={a:i for i,a in enumerate(ex)}
            s.mul=[[0 if a*b==0 else ex[(lg[a]+lg[b])%(q-1)] for b in range(q)] for a in range(q)]
        s.inv=[0]+[s.mul[a].index(1) for a in range(1,q)]
    def pw(s,a,n):
        r=1
        for _ in range(n): r=s.mul[r][a]
        return r
    def dot(s,u,v):
        r=0
        for a,b in zip(u,v): r=s.add[r][s.mul[a][b]]
        return r
    def norm(s,v):
        for a in v:
            if a: i=s.inv[a]; return tuple(s.mul[i][b] for b in v)
    def pts(s,n): return [v for v in itertools.product(range(s.q),repeat=n) if any(v) and s.norm(v)==v]
def out(name,perms):
    open('g/'+name,'w').write(f"{len(perms[0])} {len(perms)}\n"+"\n".join(' '.join(map(str,p)) for p in perms)+"\n")
def act(f,P,fn):
    ix={v:i for i,v in enumerate(P)}; return [ix[f.norm(fn(v))] for v in P]
def L(n,p,k):
    f=F(p,k);P=f.pts(n);g=[]
    for i in range(n):
        j=(i+1)%n
        for a in [p**e for e in range(k)]:
            def fn(v,i=i,j=j,a=a):
                v=list(v);v[j]=f.add[v[j]][f.mul[a][v[i]]];return tuple(v)
            g.append(act(f,P,fn))
    out(f"L{n}_{f.q}",g)
def forms(name,n,f,B,iso,tv,step):
    P=[v for v in f.pts(n) if iso(v)]
    T=[v for v in f.pts(n) if tv(v)]
    g=[]
    for t in T[::max(1,len(T)//step)]:
        for c in B[1](t): 
            def fn(v):
                m=f.mul[c][B[0](v,t)]; return tuple(f.add[a][f.mul[m][b]] for a,b in zip(v,t))
            g.append(act(f,P,fn))
    out(name,g)
def U(n,p,k):
    f=F(p,2*k);q=p**k; bar=lambda a:f.pw(a,q)
    h=lambda u,v:f.dot(u,[bar(x) for x in v[::-1]])
    cs=[c for c in range(1,f.q) if f.add[c][bar(c)]==0]
    forms(f"U{n}_{q}",n,f,(h,lambda t:cs[:2]),lambda v:h(v,v)==0,lambda v:h(v,v)==0,12)
def S(n,p,k):
    f=F(p,k);m=n//2
    h=lambda u,v:f.add[f.dot(u[:m],v[m:])][f.neg[f.dot(u[m:],v[:m])]]
    forms(f"S{n}_{f.q}",n,f,(h,lambda t:[p**e for e in range(k)]),lambda v:True,lambda v:True,14)
def O(n,minus):
    f=F(2,1);m=n//2
    def Q(v):
        r=sum(v[i]*v[m+i] for i in range(m))
        if minus:r+=v[0]+v[m]
        return r%2
    h=lambda u,v:(Q(u)+Q(v)+Q([a^b for a,b in zip(u,v)]))%2
    P=[v for v in f.pts(n) if Q(v)==0]; T=[v for v in f.pts(n) if Q(v)==1]
    r=[act(f,P,lambda v:tuple(a^(h(v,t)&b) for a,b in zip(v,t))) for t in T[::max(1,len(T)//13)]]
    out(f"O{n}{'-' if minus else '+'}_2",[[r[i+1][x] for x in r[i]] for i in range(len(r)-1)])
def Sz(k):
    f=F(2,k);th=2**((k+1)//2);t=lambda a:f.pw(a,th);M=f.mul;A=lambda *z:__import__('functools').reduce(lambda x,y:f.add[x][y],z)
    # ovoid: inf and (x,y,z) z=xy+x^(th+2)+y^th
    q=f.q;P=[None]+[(x,y) for x in range(q) for y in range(q)];ix={v:i for i,v in enumerate(P)}
    Z=lambda x,y:A(M[x][y],M[M[x][x]][t(x)],t(y))
    def tr(a,b): return [0]+[ix[(A(x,a),A(y,b,M[t(a)][x]))] for x,y in P[1:]]
    def w(v):
        if v is None:return ix[(0,0)]
        if v==(0,0):return 0
        z=f.inv[Z(*v)];return ix[(M[v[1]][z],M[v[0]][z])]
    out(f"Sz{q}",[tr(1,0),tr(2,0),tr(5,3),[w(v) for v in P]])
def cyc(n,cs):
    p=list(range(n))
    for c in cs:
        for a,b in zip(c,c[1:]+c[:1]):p[a-1]=b-1
    return p
def spor():
    a=cyc(11,[list(range(1,12))]);b=cyc(11,[[3,7,11,8],[4,10,5,6]]);out('M11',[a,b])
    e=lambda p,n:p+list(range(len(p),n))
    out('M12',[e(a,12),e(b,12),cyc(12,[[1,12],[2,11],[3,6],[4,8],[5,9],[7,10]])])
    a=cyc(23,[list(range(1,24))]);b=cyc(23,[[3,17,10,7,9],[4,13,14,19,5],[8,18,11,12,23],[15,20,22,21,16]])
    out('M23',[a,b])
    out('M24',[e(a,24),e(b,24),cyc(24,[[1,24],[2,23],[3,12],[4,16],[5,18],[6,10],[7,20],[8,14],[9,21],[11,17],[13,22],[15,19]])])
    a=cyc(22,[list(range(1,12)),list(range(12,23))]);b=cyc(22,[[1,4,5,9,3],[2,8,10,7,6],[12,15,16,20,14],[13,19,21,18,17]])
    c=cyc(22,[[1,21],[2,10,8,6],[3,13,4,17],[5,19,9,18],[11,22],[12,14,16,20]]);out('M22',[a,b,c])
def J1():
    # Janko's 7x7 matrices over GF(11)
    f=F(11,1)
    Y=[[0]*7 for _ in range(7)]
    for i in range(7):Y[i][(i+1)%7]=1
    Zm=[[-3,2,-1,-1,-3,-1,-3],[-2,1,1,3,1,3,3],[-1,-1,-3,-1,-3,-3,2],[-1,-3,-1,-3,-3,2,-1],[-3,-1,-3,-3,2,-1,-1],[1,3,3,-2,1,1,3],[3,3,-2,1,1,3,1]]
    ap=lambda v,M:tuple(sum(v[i]*M[i][j] for i in range(7))%11 for j in range(7))
    best=None
    import random
    random.seed(1)
    # orbit of a vector fixed by a random-word (projectively) found by small orbit search
    def orb(v,lim):
        v=f.norm(v);o={v:0};l=[v]
        for u in l:
            for M in(Y,Zm):
                w=f.norm(ap(u,M))
                if w not in o:
                    o[w]=len(l);l.append(w)
                    if len(l)>lim:return None
        return o,l
    for v in itertools.product((0,1,10,2,3,4,5,6,7,8,9),repeat=7):
        if not any(v) or f.norm(v)!=v: continue
        # only vectors with symmetry under Y (eigenvector) or random
        r=orb(v,3000)
        if r:break
    o,l=r;out('J1',[[o[f.norm(ap(u,M))] for u in l] for M in(Y,Zm)])
import os;os.makedirs('g',exist_ok=True)
def P1(p,k):L(2,p,k)
for p,k in [(5,1),(7,1),(2,3),(3,2),(11,1),(13,1),(2,4),(17,1),(19,1),(23,1),(5,2),(3,3),(29,1),(31,1),(2,5),(7,2),(2,6),(3,4),(5,3),(2,7)]:P1(p,k)
for a in [(3,3,1),(3,2,2),(3,5,1),(3,7,1),(3,2,3),(3,3,2),(3,11,1),(3,13,1),(3,2,4),(4,3,1),(4,2,2),(4,5,1),(5,2,1),(5,3,1),(6,2,1),(7,2,1)]:L(*a)
for a in [(3,3,1),(3,2,2),(3,5,1),(3,7,1),(3,2,3),(3,3,2),(4,2,1),(4,3,1),(4,2,2),(5,2,1),(6,2,1)]:U(*a)
for a in [(4,2,2),(4,5,1),(4,7,1),(4,2,3),(4,3,2),(6,2,1),(6,3,1),(8,2,1)]:S(*a)
O(8,False);O(8,True);O(10,False);O(10,True);Sz(3);Sz(5)
for n in range(5,17):out(f"A{n}",[cyc(n,[[i,i+1,i+2]]) for i in range(1,n-1)])
spor()
