"""Independent linear-algebra check of the counterexample, over F_p.
K=F_p[u]/(g), L=<1,u,u^3>, d=1+u^4, E=L^4/d,
R = F_p + L t + E t^2 + t^3 K[[t]].   Everything is computed modulo t^T K[[t]].
phi = t[[1,-u],[u^3,1]].  Tests:  m^3 R^2 <= phi R^2 ,  m^3 not<= xR for many x in m, m^4 <= tR."""
import random, itertools, sys
T=6
def run(p,g,trials):
    N=len(g)-1
    def mulK(a,b):
        c=[0]*(2*N-1)
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b): c[i+j]=(c[i+j]+x*y)%p
        for i in range(2*N-2,N-1,-1):
            q=c[i]
            if q:
                for j in range(N+1): c[i-N+j]=(c[i-N+j]-q*g[j])%p
        return c[:N]
    def e(i): return [int(j==i) for j in range(N)]
    def rref(rows):
        piv={}
        for r in rows:
            r=[x%p for x in r]
            r=reduce_(r,piv)
            i=next((i for i,x in enumerate(r) if x),None)
            if i is None: continue
            inv=pow(r[i],-1,p); piv[i]=[x*inv%p for x in r]
        return piv
    def reduce_(r,piv):
        r=r[:]
        for i in range(len(r)):
            if r[i] and i in piv:
                q=r[i]; b=piv[i]
                for j in range(i,len(r)): r[j]=(r[j]-q*b[j])%p
        return r
    # inverse of d in K by linear algebra
    d=[1,0,0,0,1]+[0]*(N-5)
    M=[mulK(d,e(i))+e(i) for i in range(N)]
    P=rref(M); assert all(i in P for i in range(N))
    v=reduce_(e(0)+[0]*N,P); dinv=[(-x)%p for x in v[N:]]
    assert mulK(d,dinv)==e(0)
    # series = flat list of length T*N
    def ser(j,a): return [0]*(j*N)+a+[0]*((T-1-j)*N)
    def mul(f,h):
        out=[0]*(T*N)
        for i in range(T):
            a=f[i*N:i*N+N]
            if not any(a): continue
            for j in range(T-i):
                b=h[j*N:j*N+N]
                if any(b):
                    c=mulK(a,b)
                    for l in range(N): out[(i+j)*N+l]=(out[(i+j)*N+l]+c[l])%p
        return out
    L=[e(0),e(1),e(3)]
    E=[mulK(e(i),dinv) for i in (0,1,2,3,4,5,6,7,8,9,10,12)]
    m=[ser(1,a) for a in L]+[ser(2,a) for a in E]+[ser(j,e(i)) for j in range(3,T) for i in range(N)]
    R=[ser(0,e(0))]+m
    SR=rref(R)
    inR=lambda f: not any(reduce_(f,SR))
    assert all(inR(mul(a,b)) for a in m[:15] for b in m[:15])   # R is a ring
    def prod(A,B): return list(rref([mul(a,b) for a in A for b in B if a is not None]).values())
    m2=prod(m,m); m3=prod(m2,m); m4=prod(m3,m)
    neg=lambda a:[(-x)%p for x in a]
    ph=[[ser(1,e(0)),ser(1,neg(e(1)))],[ser(1,e(3)),ser(1,e(0))]]
    im=rref([mul(ph[0][c],r)+mul(ph[1][c],r) for c in (0,1) for r in R])
    z=[0]*(T*N)
    ok=all(not any(reduce_(f+z,im)) and not any(reduce_(z+f,im)) for f in m3)
    def inside(I,x):
        P=rref([mul(x,r) for r in R]); return all(not any(reduce_(f,P)) for f in I)
    t=ser(1,e(0))
    print("p",p,"dim R/t^T:",len(SR),"m^3M=0:",ok,"m^4<=tR:",inside(m4,t),"m^3<=tR:",inside(m3,t))
    bad=0;cnt=0
    # all x_1 up to scalar, with random tails; x_1=0 included
    for a in itertools.product(range(p),repeat=3):
        nz=next((c for c in a if c),1)
        if nz!=1: continue
        for _ in range(trials):
            x=z[:]
            for c,b in zip(a,m[:3]): x=[(u+c*v)%p for u,v in zip(x,b)]
            for b in m[3:]:
                c=random.randrange(p) if random.random()<.5 else 0
                x=[(u+c*v)%p for u,v in zip(x,b)]
            cnt+=1; bad+=inside(m3,x)
    print("  x tested:",cnt," with m^3<=xR:",bad)
random.seed(1)
run(3,[1]+[0]*15+[1],3)      # u^16+1 = u^16-2
run(5,[3]+[0]*15+[1],1)      # u^16-2
run(3,[0]*16+[1],2)          # u^16
run(2,[0]*16+[1],6)
