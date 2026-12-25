"""Weight-2 (Griess) algebra of W^k(g,f), f even, through the Miura map into V(g_0).
usage: griess.py TYPE RANK weighted-diagram(0/2...)   e.g. griess.py G 2 02"""
import sys, itertools, random
from fractions import Fraction as F
import sympy as sp

def cartan(t,n):
    A=[[2 if i==j else 0 for j in range(n)] for i in range(n)]
    def e(i,j,a=-1,b=-1): A[i][j]=a;A[j][i]=b
    if t in 'ABCFG':
        for i in range(n-1): e(i,i+1)
    if t=='B': A[n-2][n-1]=-2          # a_{ij}=<alpha_i,alpha_j^vee>  last short
    if t=='C': A[n-1][n-2]=-2          # last long
    if t=='F': A[1][2]=-2              # 1,2 long 3,4 short
    if t=='G': A[1][0]=-3              # 1 short 2 long
    if t=='D':
        for i in range(n-2): e(i,i+1)
        e(n-3,n-1)
    if t=='E':
        e(0,2);e(2,3);e(1,3)
        for i in range(3,n-1): e(i,i+1)
    return A

class Lie:
    """Chevalley basis; index: roots (tuples) and ('h',i)"""
    def __init__(s,t,n):
        s.n=n; A=s.A=cartan(t,n)
        # symmetrizer: (a_i,a_j)=A[i][j]*d[j], d=(a_j,a_j)/2, long roots norm 2
        d=[None]*n; d[0]=F(1); 
        ch=True
        while None in d:
            for i in range(n):
                for j in range(n):
                    if d[i] is not None and d[j] is None and A[i][j]!=0:
                        d[j]=F(A[j][i],1)*d[i]/A[i][j]
        m=max(d); d=[x/m for x in d]
        s.G=[[A[i][j]*d[j] for j in range(n)] for i in range(n)]
        s.ip=lambda a,b: sum(a[i]*b[j]*s.G[i][j] for i in range(n) for j in range(n) if a[i] and b[j])
        simple=[tuple(int(i==j) for j in range(n)) for i in range(n)]
        s.simple=simple
        pos=set(simple); lev=list(simple); 
        cp=lambda b,a: 2*s.ip(b,a)/s.ip(a,a)
        while lev:
            new=[]
            for b in lev:
                for a in simple:
                    if a==b: continue
                    p=0;x=tuple(u-v for u,v in zip(b,a))
                    while x in pos: p+=1; x=tuple(u-v for u,v in zip(x,a))
                    q=p-cp(b,a)
                    if q>0:
                        y=tuple(u+v for u,v in zip(b,a))
                        if y not in pos: pos.add(y);new.append(y)
            lev=new
        s.pos=sorted(pos,key=lambda r:(sum(r),r)); s.roots=set(pos)|{tuple(-x for x in r) for r in pos}
        s.N={}; s._signs()
        s.basis=[('h',i) for i in range(n)]+s.pos+[tuple(-x for x in r) for r in s.pos]
        s.idx={b:i for i,b in enumerate(s.basis)}; s.dim=len(s.basis)
        s.hv=F(0)
        th=s.pos[-1]; s.hv=1+sum(th[i]*s.G[i][i]/2 for i in range(n))  # 1+(rho,theta), theta^2=2
        s._table()
    def _p(s,a,b):
        p=0;x=tuple(u-v for u,v in zip(b,a))
        while x in s.roots: p+=1; x=tuple(u-v for u,v in zip(x,a))
        return p
    def _signs(s):
        # Carter: extraspecial pairs positive; compute N for all pairs
        add=lambda a,b:tuple(u+v for u,v in zip(a,b)); neg=lambda a:tuple(-u for u in a)
        order={r:i for i,r in enumerate(s.pos)}
        ex={}
        for r in s.pos:
            for a in s.pos:
                b=tuple(u-v for u,v in zip(r,a))
                if b in order and order[a]<order[b]: ex[r]=(a,b);break
        memo={}
        nn=s.ip
        def N(a,b):
            c=add(a,b)
            if c not in s.roots: return F(0)
            if (a,b) in memo: return memo[(a,b)]
            pa,pb=a in order,b in order
            if pa and pb:
                if order[a]>order[b]: v=-N(b,a)
                else:
                    e=ex[c]
                    if e==(a,b): v=F(s._p(a,b)+1)
                    else:
                        a1,b1=e
                        # Carter 4-root identity: a+b+(-a1)+(-b1)=0
                        t1=F(0)
                        x=tuple(u-v for u,v in zip(b,a1))
                        if x in s.roots: t1=N(b,neg(a1))*N(a,neg(b1))/nn(x,x)
                        t2=F(0)
                        y=tuple(u-v for u,v in zip(a,a1))
                        if y in s.roots: t2=N(neg(a1),a)*N(b,neg(b1))/nn(y,y)
                        # sum N_{r1r2}N_{r3r4}/|r1+r2|^2 cyclic(1,2,3)=0 ; r=(a,b,-a1,-b1)
                        # N(-a1,-b1)=-N(a1,b1)
                        v=(t1+t2)*nn(c,c)/N(a1,b1)
            elif not pa and not pb: v=-N(neg(a),neg(b))
            else:
                # a+b+(-c)=0: N_ab/|c|^2=N_{b,-c}/|a|^2=N_{-c,a}/|b|^2
                mc=neg(c)
                if pa:  # b negative
                    if c in order: # a = c + (-b): use N_{b,-c} both negative
                        v=N(b,mc)*nn(c,c)/nn(a,a)
                    else: v=N(mc,a)*nn(c,c)/nn(b,b)
                else: v=-N(b,a)
            memo[(a,b)]=v; return v
        s.Nf=N
    def _table(s):
        n=s.n; s.br={}
        for i,x in enumerate(s.basis):
            for j,y in enumerate(s.basis):
                r={}
                if x[0]=='h' and y[0]=='h': continue
                if x[0]=='h':
                    v=2*s.ip(y,s.simple[x[1]])/s.G[x[1]][x[1]]
                    if v: r[j]=v
                elif y[0]=='h':
                    v=-2*s.ip(x,s.simple[y[1]])/s.G[y[1]][y[1]]
                    if v: r[i]=v
                else:
                    c=tuple(u+v for u,v in zip(x,y))
                    if not any(c):
                        # [e_a,e_-a]=h_a = sum a_i d_i/d_a h_i
                        for l in range(n):
                            if x[l]: r[l]=F(x[l])*s.G[l][l]/s.ip(x,x)
                    elif c in s.roots: r[s.idx[c]]=s.Nf(x,y)
                if r: s.br[i,j]=r
    def form(s,i,j):
        x,y=s.basis[i],s.basis[j]
        if x[0]=='h' and y[0]=='h': return 4*s.G[x[1]][y[1]]/(s.G[x[1]][x[1]]*s.G[y[1]][y[1]])
        if x[0]=='h' or y[0]=='h': return F(0)
        return 2/s.ip(x,x) if all(u==-v for u,v in zip(x,y)) else F(0)
    def bracket(s,u,v):
        r={}
        for i,a in u.items():
            for j,b in v.items():
                for l,c in s.br.get((i,j),{}).items(): r[l]=r.get(l,0)+a*b*c
        return {k:x for k,x in r.items() if x}
    def fm(s,u,v): return sum((a*b*s.form(i,j) for i,a in u.items() for j,b in v.items()),F(0))
    def jacobi(s,tries=300):
        for _ in range(tries):
            i,j,k=[random.randrange(s.dim) for _ in range(3)]
            x,y,z={i:F(1)},{j:F(1)},{k:F(1)}
            a=s.bracket(x,s.bracket(y,z));b=s.bracket(y,s.bracket(z,x));c=s.bracket(z,s.bracket(x,y))
            t={}
            for q in (a,b,c):
                for l,v in q.items(): t[l]=t.get(l,0)+v
            assert not any(t.values()),'jacobi'
            assert s.fm(s.bracket(x,y),z)==s.fm(x,s.bracket(y,z))

def nullspace(M,nc):
    import flint
    if not M: M=[[F(0)]*nc]
    A=flint.fmpq_mat(len(M),nc,[flint.fmpq(x.numerator,x.denominator) for r in M for x in r])
    R,rk=A.rref(); piv=[]
    c=0
    for r in range(rk):
        while R[r,c]==0:c+=1
        piv.append(c);c+=1
    out=[]
    for fr in range(nc):
        if fr in piv: continue
        v=[F(0)]*nc; v[fr]=F(1)
        for r,p in enumerate(piv): v[p]=-F(int(R[r,fr].p),int(R[r,fr].q))
        out.append(v)
    return out
def solve(M,b):
    N=nullspace([r+[-x] for r,x in zip(M,b)],len(M[0])+1)
    for v in N:
        if v[-1]!=0: return [x/v[-1] for x in v[:-1]], len(N)
    return None,len(N)

class Griess:
    def __init__(s,t,n,diag,fvec=None,seed=1):
        g=s.g=Lie(t,n); g.jacobi()
        w=[int(c) for c in diag]
        s.deg=[0 if b[0]=='h' else sum(x*y for x,y in zip(b,w))//2 for b in g.basis]
        s.g0=[i for i in range(g.dim) if s.deg[i]==0]; s.g1=[i for i in range(g.dim) if s.deg[i]==1]
        s.gm=[i for i in range(g.dim) if s.deg[i]==-1]
        assert len(s.g0)==len(s.g1),('not distinguished',len(s.g0),len(s.g1))
        random.seed(seed)
        s.f=fvec or {i:F(random.choice([1,1,1,-1,2,0])) for i in s.gm}
        s.f={i:v for i,v in s.f.items() if v}
        # adf: g1->g0 matrix invert
        m=len(s.g0)
        def vec(u,I): return [u.get(i,F(0)) for i in I]
        s.vec=vec
        cols=[vec(g.bracket(s.f,{i:F(1)}),s.g0) for i in s.g1]
        import flint
        A=flint.fmpq_mat(m,m,[flint.fmpq(cols[j][i].numerator,cols[j][i].denominator) for i in range(m) for j in range(m)])
        assert A.det()!=0,'f not generic'
        Ai=A.inv(); s.inv=[[F(int(Ai[i,j].p),int(Ai[i,j].q)) for j in range(m)] for i in range(m)] # g0->g1
        # M1: v in g_-1,[f,v]=0
        g2=[i for i in range(g.dim) if s.deg[i]==-2]
        c=[vec(g.bracket(s.f,{i:F(1)}),g2) for i in s.gm]
        rows=[[c[j][i] for j in range(m)] for i in range(len(g2))]
        s.M1=[{s.gm[j]:x for j,x in enumerate(v) if x} for v in nullspace(rows,m)]
        # Killing form of g0
        pos={i:a for a,i in enumerate(s.g0)}; s.pos=pos
        s.c0=[[ [F(0)]*m for _ in range(m)] for _ in range(m)]
        for a,i in enumerate(s.g0):
            for b,j in enumerate(s.g0):
                for l,x in g.br.get((i,j),{}).items(): s.c0[a][b][pos[l]]=x
        s.G0=[[g.form(i,j) for j in s.g0] for i in s.g0]
        s.kil=[[sum(s.c0[a][x][y]*s.c0[b][y][x] for x in range(m) for y in range(m)) for b in range(m)] for a in range(m)]
        G=flint.fmpq_mat(m,m,[flint.fmpq(x.numerator,x.denominator) for r in s.G0 for x in r]).inv()
        s.G0i=[[F(int(G[i,j].p),int(G[i,j].q)) for j in range(m)] for i in range(m)]
        # trace t'(u,v)=tr_{g+}(p+ ad v ad u)
        s.tr={}
        plus=[i for i in range(g.dim) if s.deg[i]>0]
        for i in s.g1:
            for j in s.gm:
                t=F(0)
                for l in plus:
                    for p,x in g.br.get((i,l),{}).items():
                        t+=x*g.br.get((j,p),{}).get(l,F(0))
                s.tr[i,j]=t
        s.m=m
    def element(s,v,kap,sg=1):
        """state (T,u): sum T_ab J^a_-1J^b_-1 + J^u_-2 , for v in M1"""
        g,m=s.g,s.m; k=kap-g.hv
        # operator S=-1/2 ad v adf^{-1} on g0, tensor T = S G0^{-1}
        adv=[s.vec(g.bracket(v,{i:F(1)}),s.g0) for i in s.g1]
        S=[[ -F(1,2)*sum(s.inv[l][a]*adv[l][b] for l in range(m)) for a in range(m)] for b in range(m)]
        T=[[sum(S[b][x]*s.G0i[x][a] for x in range(m)) for b in range(m)] for a in range(m)]
        assert all(T[a][b]==T[b][a] for a in range(m) for b in range(m))
        # sum T_ab ([a,[f,b]]|u)+([f,U]|u)+t(u,v)=0
        fb=[g.bracket(s.f,{i:F(1)}) for i in s.g0]
        tot={}
        for a in range(m):
            for b in range(m):
                if T[a][b]:
                    for l,x in g.bracket({s.g0[a]:F(1)},fb[b]).items(): tot[l]=tot.get(l,0)+T[a][b]*x
        rhs=[-g.fm(tot,{u:F(1)})-k*g.fm(v,{u:F(1)})-sg*sum((x*s.tr[u,j] for j,x in v.items()),F(0)) for u in s.g1]
        M=[[g.fm(fb[a],{u:F(1)}) for a in range(m)] for u in s.g1]
        U,d=solve(M,rhs); assert U is not None and d==1,(U,d)
        return (T,U)
    def prods(s,kap,X,Y):
        """X_(1)Y (as normal-ordered (T,u)) and X_(3)Y"""
        m=s.m;c=s.c0;R=range(m)
        tau=[[kap*s.G0[a][b]-s.kil[a][b]/2 for b in R] for a in R]
        T,U=Y
        def j0(x,st):
            T,U=st
            T2=[[sum(T[q][b]*c[x][q][a] for q in R if c[x][q][a])+sum(T[a][q]*c[x][q][b] for q in R if c[x][q][b]) for b in R] for a in R]
            return T2,[sum(U[q]*c[x][q][a] for q in R) for a in R]
        cc=s.__dict__.get('_cc')
        def j1(x,st):
            T,U=st; r=[F(0)]*m
            for a in R:
                for b in R:
                    t=T[a][b]
                    if t:
                        r[b]+=t*tau[x][a]; r[a]+=t*tau[x][b]
                        for q in R:
                            if c[x][a][q]:
                                for l in R: r[l]+=t*c[x][a][q]*c[q][b][l]
                if U[a]:
                    for l in R: r[l]+=U[a]*c[x][a][l]
            return r
        def j2(x,st):
            T,U=st
            return sum(T[a][b]*c[x][a][q]*tau[q][b] for a in R for b in R for q in R if T[a][b] and c[x][a][q])+2*sum(U[a]*tau[x][a] for a in R)
        A,V=X
        Y0=[j0(x,Y) for x in R]; Y1=[j1(x,Y) for x in R]; Y2=[j2(x,Y) for x in R]
        RT=[[F(0)]*m for _ in R]; RU=[F(0)]*m
        def add(st,co):
            for a in R:
                RU[a]+=co*st[1][a]
                for b in R: RT[a][b]+=co*st[0][a][b]
        for a in R:
            for b in R:
                co=A[a][b]
                if not co: continue
                # (J^aJ^b)_(1)= sum_j a_(-1-j) b_(1+j) + b_(-j) a_(j)
                for l in R: RT[a][l]+=co*Y1[b][l]          # a_-1 b_1
                RU[a]+=co*Y2[b]                            # a_-2 b_2
                add(j0(b,Y0[a]),co)                        # b_0 a_0
                for l in R: RT[b][l]+=co*Y1[a][l]          # b_-1 a_1
                RU[b]+=co*Y2[a]
            if V[a]: add(Y0[a],-V[a])                      # (dJ)_(1)=-J_(0)
        # (J^aJ^b)_(3)= sum_j a_(-1-j)b_(3+j)+b_(2-j)a_(j): b_2a_0+b_1a_1+b_0a_2
        f=F(0)
        for a in R:
            for b in R:
                co=A[a][b]
                if co: f+=co*(j2(b,Y0[a])+sum(tau[b][l]*Y1[a][l] for l in R))
            f+=-3*V[a]*Y2[a]
        # symmetrize
        U2=RU[:]
        TS=[[ (RT[a][b]+RT[b][a])/2 for b in R] for a in R]
        for a in R:
            for b in R:
                if RT[a][b]:
                    for l in R: U2[l]+=RT[a][b]*c[a][b][l]/2
        return (TS,U2),f
    def algebra(s,kap,sg=1):
        E=[s.element(v,kap,sg) for v in s.M1]; d=len(E); m=s.m
        flat=lambda e:[x for r in e[0] for x in r]+e[1]
        Fm=[flat(e) for e in E]
        C=[[None]*d for _ in range(d)];B=[[None]*d for _ in range(d)]
        for i in range(d):
            for j in range(i,d):
                p,f=s.prods(kap,E[i],E[j]); 
                sol,_=solve([[Fm[a][r] for a in range(d)] for r in range(len(Fm[0]))],flat(p))
                assert sol is not None,'not closed'
                C[i][j]=C[j][i]=sol; B[i][j]=B[j][i]=f
        return C,B
    def central(s,kap):
        # c = dim g0 -12|rho/sqrt k - sqrt k x|^2
        g=s.g
        rho2=g.hv*g.dim/12; x2=sum(F(d*d) for d in s.deg)/(2*g.hv); rx=sum(F(d) for d in s.deg if d>0)/2
        return s.m-12*(rho2/kap-2*rx+kap*x2)
if __name__=='__main__':
    t,n,dg=sys.argv[1],int(sys.argv[2]),sys.argv[3]
    G=Griess(t,n,dg)
    print('dim g',G.g.dim,'hv',G.g.hv,'dim g0',G.m,'M1',len(G.M1))
    for sg in (1,-1):
      for kap in (F(-3),F(5,7)):
        try:
            C,B=G.algebra(kap,sg)
        except AssertionError as e: print(sg,kap,'fail',e); continue
        # identity: omega/2 : find e with e*x=2x
        d=len(B)
        rows=[];rhs=[]
        for j in range(d):
            for l in range(d):
                rows.append([C[i][j][l] for i in range(d)]);rhs.append(F(2*(j==l)))
        w,_=solve(rows,rhs)
        cc=2*sum(w[i]*w[j]*B[i][j] for i in range(d) for j in range(d))
        print(sg,kap,'c=',cc,'expected',G.central(kap))
