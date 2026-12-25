import random,sys,itertools,time
from math import gcd
random.seed(int(sys.argv[1])); TL=time.time()+float(sys.argv[2])
def run(G):
    n=len(G)
    def dot(a,b): return sum(a[i]*G[i][j]*b[j] for i in range(n) for j in range(n) if a[i] and b[j])
    def refl(b,x): 
        c=dot(b,x); return tuple(x[i]-c*b[i] for i in range(n))
    # pos roots up to height H
    H=60
    simple=[tuple(int(i==j) for i in range(n)) for j in range(n)]
    roots=set(simple);st=list(simple)
    while st:
        r=st.pop()
        for s in simple:
            q=refl(s,r)
            if min(q)>=0 and sum(q)<=H and q not in roots: roots.add(q);st.append(q)
    small=[r for r in roots if sum(r)<=7]
    def closure(A,h):
        cl=set(A);todo=list(A)
        pool=[r for r in roots if sum(r)<=h]
        while todo:
            a=todo.pop()
            for b in list(cl):
                if a==b: continue
                # roots in cone(a,b), within pool: brute: iterate dihedral: use reflections generated
                c=dot(a,b)
                if c>=2: 
                    D=[a,b];
                # orbit of a,b under <s_a,s_b> positive inside cone
                S={a,b};q=[a,b]
                while q:
                    x=q.pop()
                    for t in (a,b):
                        y=refl(t,x)
                        if min(y)<0: y=tuple(-z for z in y)
                        if sum(y)<=h and y not in S: S.add(y);q.append(y)
                # roots of plane beyond generated subgroup: also check pool
                for y in pool:
                    if y in cl: continue
                    # coplanar & in cone: solve
                    aa,bb,ab=2,2,c; ya=dot(y,a);yb=dot(y,b);
                    # solve via minors
                    ok=False
                    for i in range(n):
                        for j in range(i):
                            d=a[i]*b[j]-a[j]*b[i]
                            if d: ok=True;break
                        if ok: break
                    u=y[i]*b[j]-y[j]*b[i]; v=a[i]*y[j]-a[j]*y[i]
                    if d<0: d,u,v=-d,-u,-v
                    if u>=0 and v>=0 and all(d*y[k]==u*a[k]+v*b[k] for k in range(n)):
                        cl.add(y);todo.append(y)
        return cl
    k=random.randint(3,5)
    A=random.sample(small,min(k,len(small)))
    # BFS
    I=tuple(simple) # images of simple roots
    app=lambda w,x: tuple(sum(x[i]*w[i][k] for i in range(n)) for k in range(n))
    seen={I};lev=[I];found={}
    for d in range(7):
        nx=[]
        for w in lev:
            for a in A:
                b=app(w,a)
                if min(b)<0: continue
                z=tuple(refl(b,w[i]) for i in range(n))  # t_{w a} w
                if z in seen: continue
                if max(abs(e) for v in z for e in v)>400: continue
                seen.add(z);nx.append(z)
                if d%2==0:
                    # reflection?
                    v=None
                    for i in range(n):
                        v=tuple(z[i][k]-(k==i) for k in range(n))
                        if any(v): break
                    g=0
                    for e in v: g=gcd(g,e)
                    v=tuple(e//g for e in v)
                    if min(v)<0: v=tuple(-e for e in v)
                    if min(v)>=0 and dot(v,v)==2 and all(refl(v,simple[i])==z[i] for i in range(n)): found[v]=d+1
        lev=nx
        if len(seen)>4000: break
    res=[v for v in found if v not in A and sum(v)<=25]
    if not res: return 0,0
    cl=closure(A,max(sum(v) for v in res)+3)
    bad=[(v,found[v]) for v in res if v not in cl]
    if bad:
        cl=closure(A,H); bad=[(v,m) for v,m in bad if v not in cl]
    if bad: print("CEX",G,A,bad[:3],flush=True)
    return len(res),len(bad)
tot=bd=c=0
while time.time()<TL:
    n=random.choice([3,3,3,4])
    G=[[2]*n for _ in range(n)]
    for i in range(n):
        for j in range(i):
            G[i][j]=G[j][i]=random.choice([0,-1,-1,-2,-3])
    a,b=run(G);tot+=a;bd+=b;c+=1
print("runs",c,"reflections",tot,"bad",bd)
