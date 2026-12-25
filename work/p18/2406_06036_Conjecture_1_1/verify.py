"""Exact verification (Z[zeta_5, i] arithmetic, no floating point) of the order-1500 counterexample
   G = 5^{1+2}_+ : Dic3.   Also writes the tables used in the Lean file (--tables)."""
import itertools, sys
p=5
# --- ring Z[zeta5,i]: 8-tuples (re coeffs of 1,z,z^2,z^3 ; im coeffs)
def cm(a,b):
    c=[0]*5
    for i in range(4):
        if a[i]:
            for j in range(4): c[(i+j)%5]+=a[i]*b[j]
    return tuple(c[k]-c[4] for k in range(4))
def mul(a,b):
    A,B,C,E=a[:4],a[4:],b[:4],b[4:]
    r=[x-y for x,y in zip(cm(A,C),cm(B,E))]; s=[x+y for x,y in zip(cm(A,E),cm(B,C))]
    return tuple(r+s)
def add(*l): return tuple(sum(c) for c in zip(*l))
def sc(n,a): return tuple(n*x for x in a)
ZERO=(0,)*8
def z(k):
    k%=5
    return (-1,-1,-1,-1,0,0,0,0) if k==4 else tuple(int(i==k) for i in range(8))
I=(0,0,0,0,1,0,0,0); ONE=z(0)
def msum(l):
    r=ZERO
    for x in l:r=add(r,x)
    return r
def mm(A,B):
    n=len(A); return [[msum(mul(A[i][k],B[k][j]) for k in range(n)) for j in range(n)] for i in range(n)]
# --- H = Dic3 = <a,b>, code i+6j for a^i b^j
def hm(g,h):
    i,j=g%6,g//6;k,l=h%6,h//6
    return (i+(6-k if j else k)+3*(j&l))%6+6*((j+l)%2)
def m2(A,B): return tuple((A[2*r]*B[c]+A[2*r+1]*B[2+c])%p for r in range(2) for c in range(2))
a=(0,4,1,1)
inv=lambda A:(A[3],-A[1]%p,-A[2]%p,A[0])
b=next(B for B in itertools.product(range(p),repeat=4) if (B[0]*B[3]-B[1]*B[2])%p==1 and (B[0]+B[3])%p==0 and m2(m2(B,a),inv(B))==inv(a))
def pw(A,n):
    r=(1,0,0,1)
    for _ in range(n): r=m2(r,A)
    return r
M=[m2(pw(a,h%6),pw(b,h//6)) for h in range(12)]
assert len(set(M))==12 and all(M[hm(g,h)]==m2(M[g],M[h]) for g in range(12) for h in range(12))
assert all((A[0]+A[3])%p!=2 for A in M[1:])      # no eigenvalue 1: free action on F_5^2\0
act=lambda h,v:((M[h][0]*v[0]+M[h][1]*v[1])%p,(M[h][2]*v[0]+M[h][3]*v[1])%p)
# --- G
def gm(g,k):
    x,y,s,h=g; X,Y=act(h,k[:2])
    return ((x+X)%p,(y+Y)%p,(s+k[2]+3*(y*X-x*Y))%p,hm(h,k[3]))
G=list(itertools.product(range(5),range(5),range(5),range(12))); one=(0,0,0,0)
hinv=[next(k for k in range(12) if hm(h,k)==0) for h in range(12)]
def gi(g):
    k=hinv[g[3]]; X,Y=act(k,g[:2]); r=(-X%p,-Y%p,-g[2]%p,k)
    assert gm(g,r)==one; return r
Ginv={g:gi(g) for g in G}
cls={};wit={};reps=[]
for g in sorted(G,key=lambda g:(g[3],g)):
    if g in cls: continue
    for k in G:
        c=gm(gm(k,g),Ginv[k])
        if c not in cls: cls[c]=len(reps); wit[c]=Ginv[k]   # wit*c*wit^-1 = rep
    reps.append(g)
n=len(reps); size=[sum(1 for g in G if cls[g]==j) for j in range(n)]
# --- representations of H
A=((0,-1),(1,1)); B=((0,1),(1,0))
def im2(A,B): return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)) for i in range(2))
def lam(l,h):
    i,j=h%6,h//6
    if l<4: # a -> (-1)^l, b -> i^l
        t=[ONE,I,sc(-1,ONE),sc(-1,I)][(2*l*i+l*j)%4]; return [[t]]
    s=1 if l==4 else (-1)**i
    P=((1,0),(0,1))
    for _ in range(i): P=im2(P,A)
    if j: P=im2(P,B)
    u=I if (l==4 and j) else ONE
    return [[sc(s*P[r][c],u) for c in range(2)] for r in range(2)]
tr=lambda X:msum(X[i][i] for i in range(len(X)))
for l in range(6):
    for g in range(12):
        for h in range(12): assert mm(lam(l,g),lam(l,h))==lam(l,hm(g,h))
# --- Weil: T_c(x,y)e_j = z^{c(yj+3xy)}e_{j+x};  5 S_c(h) = eps(h) sum_u T(hu)T(-u)
def T(c,x,y): return [[z(c*(y*j+3*x*y)) if (j+x)%5==i else ZERO for j in range(5)] for i in range(5)]
def madd(X,Y): return [[add(p_,q) for p_,q in zip(r,s)] for r,s in zip(X,Y)]
def X5(c,h):
    if h==0: return [[sc(5,ONE) if i==j else ZERO for j in range(5)] for i in range(5)]
    R=[[ZERO]*5 for _ in range(5)]
    for x in range(5):
        for y in range(5): R=madd(R,mm(T(c,*act(h,(x,y))),T(c,-x%5,-y%5)))
    return R
S={}
for c in range(1,5):
    X=[X5(c,h) for h in range(12)]
    ok=[]
    for ea in(1,-1):
        for eb in (ONE,sc(-1,ONE),I,sc(-1,I)):
            # eps determined on a^i b^j through products
            Sa=[[sc(ea,t) for t in r] for r in X[1]]; Sb=[[mul(eb,t) for t in r] for r in X[6]]
            five=lambda Y:[[tuple(q//5 for q in t) for t in r] for r in Y]
            L=[X[0]]
            for i in range(5): L.append(five(mm(L[-1],Sa)))
            L+= [five(mm(L[i],Sb)) for i in range(6)]
            if all(mm(L[g],L[h])==[[sc(5,t) for t in r] for r in L[hm(g,h)]] for g in range(12) for h in range(12)): ok.append((ea,eb,L))
    print("c",c,"valid lifts",[(e,f) for e,f,_ in ok]); S[c]=ok[0][2]
    for h in range(12):
        for x in range(5):
            for y in range(5): assert mm(S[c][h],T(c,x,y))==mm(T(c,*act(h,(x,y))),S[c][h])
orb=[]; seen={(0,0)}
for v in itertools.product(range(5),repeat=2):
    if v not in seen: orb.append(v); seen|={act(h,v) for h in range(12)}
print("orbit reps",orb,"M",M)
def chi(i,g):
    x,y,s,h=g
    if i<6: return tr(lam(i,h))
    if i<8:
        if h: return ZERO
        w=orb[i-6]; return msum(z(x*act(k,w)[1]-y*act(k,w)[0]) for k in range(12))
    c,l=1+(i-8)//6,(i-8)%6
    t=mul(z(c*s),tr(mm(T(c,x,y),S[c][h]))); assert all(q%5==0 for q in t)
    return mul(tuple(q//5 for q in t),tr(lam(l,h)))
Tb=[[chi(i,r) for r in reps] for i in range(32)]
if __name__=="__main__":
    import random
    print("classes",n,"sizes",size,"reps",reps); assert n==32
    for i in range(32):
        for g in random.sample(G,60): assert chi(i,g)==Tb[i][cls[g]]
    ic=[cls[Ginv[r]] for r in reps]
    for i in range(32):
        for k in range(32):
            t=msum(sc(size[j],mul(Tb[i][j],Tb[k][ic[j]])) for j in range(32))
            assert t==sc(1500*(i==k),ONE)
    print("row orthogonality exact: OK;  degrees",[Tb[i][0][0] for i in range(32)])
    assert sum(Tb[i][0][0]**2 for i in range(32))==1500
    print("s(G) =",msum(t for r in Tb for t in r)," Gamma_e =",msum(r[0] for r in Tb))
    print("row sums",[msum(r)[0] for r in Tb]); print("column sums",[msum(Tb[i][j] for i in range(32))[0] for j in range(32)])
