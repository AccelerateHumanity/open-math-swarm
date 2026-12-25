"""Exact recheck of the computational facts used in the proof (independent of the Lean file)."""
import sympy as sp, random
from sympy import Rational as Q, Matrix as M, eye, zeros, diag, symbols, simplify
random.seed(1)
x,y,s,z,a,c,t=symbols('x y s z a c t')
def ok(name,A): 
    A=sp.Matrix(A) if hasattr(A,'shape') else M([A]); assert all(simplify(e)==0 for e in A),name; print('ok',name)
N=lambda x:eye(2)+x/2*M([[1,-1],[1,-1]])
B=lambda s:M([[(s+1/s)/2,(s-1/s)/2],[(s-1/s)/2,(s+1/s)/2]])
J2=diag(1,-1)
R1=M([[4,-3],[3,4]])/5; Bo=M([[25,7],[7,25]])/24; R2=M([[3,4],[-4,3]])/5
ok('N(-7/12)=R1 Bo R2',N(Q(-7,12))-R1*Bo*R2)
ok('R1,R2 orthogonal',(R1.T*R1-eye(2)).row_join(R2.T*R2-eye(2)))
ok('Bo Lorentz',Bo.T*J2*Bo-J2)
ok('B(s) Lorentz',B(s).T*J2*B(s)-J2)
ok('N additive',N(x)*N(y)-N(x+y))
ok('B N B^-1',B(s)*N(x)*B(1/s)-N(x*s**2))
u=-Q(12,7)*x
ok('difference of squares',N(Q(-7,12)*((u+1)/2)**2)*N(Q(7,12)*((u-1)/2)**2)-N(x))
D=diag(1,-1)
ok('transvection',N(sp.Integer(1))*(D*N(z/2)*D)*N(sp.Integer(-1))-M([[1,z],[0,1]]))
U=lambda z:M([[1,z],[0,1]]); L=lambda z:M([[1,0],[z,1]])
ok('diag(a,1/a)',U(a)*L(-1/a)*U(a)*U(-1)*L(1)*U(-1)-diag(a,1/a))
A=M([[c+1,c-1],[c-1,c+1]])/2
ok('d=2 similarity factor c',A.T*J2*A-c*J2)
# reconstruct form from null vectors: unknown Gram matrix G of images; e0+-ei, e0+3/5ei+4/5ej null => G = g00*J
for d in range(2,7):
    G=sp.Matrix(d,d,lambda i,j:symbols('g%d_%d'%(min(i,j),max(i,j))))
    J=diag(1,*[-1]*(d-1)); eqs=[]
    def nul(v): v=M(v); assert (v.T*J*v)[0]==0; eqs.append((v.T*G*v)[0])
    for i in range(1,d):
        for e in (1,-1):
            v=[0]*d; v[0]=1; v[i]=e; nul(v)
        for j in range(i+1,d):
            v=[0]*d; v[0]=1; v[i]=Q(3,5); v[j]=Q(4,5); nul(v)
    vs=[g for g in sorted(G.free_symbols,key=str) if str(g)!='g0_0']
    sol=sp.solve(eqs,vs,dict=True)[0]
    ok('null vectors determine form d=%d'%d,G.subs(sol)-symbols('g0_0')*J)
# geometric coding, exact rational evaluation in dim 3
def rk(*v): return M([list(w) for w in v]).rank()
def K(p,q,r): return r==p if p==q else rk(q-p,r-p)<=1
def Par(p,q,r,s): # via its geometric definition; p,q,r noncollinear
    if s==r: return True
    if rk(q-p,r-p,s-p)>2: return False          # s in the plane
    # does line rs meet line pq? solve a(q-p)-b(s-r)=r-p
    C=(q-p).T.row_join(-(s-r).T); return C.rank()<C.row_join((r-p).T).rank()
def Sc(o,a,b,x,y): return (x==a and y==b) or (x!=a and K(o,a,x) and K(o,b,y) and Par(a,b,x,y))
rv=lambda:M([[Q(random.randint(-4,4),random.randint(1,3)) for _ in range(3)]])
n=0
while n<60:
    e=[rv() for _ in range(4)]; o=e[0]
    if M([list(w-o) for w in e[1:]]).det()==0: continue
    n+=1; pt=lambda t,i=1:o+t*(e[i]-o)
    S=[0,1,-1,2,Q(1,2)]
    for t in S:
        for u in S: assert Sc(o,e[1],e[2],pt(t),pt(u,2))==(t==u)
    for s0 in S:
        for t in S:
            for r in set(S+[s0*t]):
                Y=pt(t,2)
                g=(r==0) if s0==0 else Sc(o,pt(s0),e[2],pt(r),Y)
                assert g==(r==s0*t)
print('ok scalar transport and multiplication coding (60 random frames)')
# determinants of products of similarities over Q, d=3: always +- a cube of a rational; 2 is not
def iscube(q):
    q=abs(Q(q)); return all(e%3==0 for v in (q.p,q.q) for e in sp.factorint(v).values())
def rot(i,j):
    p,q=random.randint(1,5),random.randint(1,5); h=p*p+q*q; R=eye(3); R[i,i]=R[j,j]=Q(p*p-q*q,h); R[i,j]=-Q(2*p*q,h); R[j,i]=Q(2*p*q,h); return R
def boost(j):
    m=B(Q(random.randint(1,5),random.randint(1,5))); R=eye(3); R[0,0]=R[j,j]=m[0,0]; R[0,j]=R[j,0]=m[0,1]; return R
for _ in range(200):
    P=eye(3)
    for _ in range(5): P=P*random.choice([rot(0,1),rot(0,2),rot(1,2),boost(1),boost(2),Q(random.randint(1,6),random.randint(1,6))*eye(3),diag(1,-1,1)])
    assert iscube(P.det())
assert not iscube(2); print('ok d=3 determinants are cubes, 2 is not')
