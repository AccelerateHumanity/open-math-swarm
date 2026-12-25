"""Independent checks: (A) [H_xi,H_eta]=0 numerically for several complex reflection groups;
(B) exact S_3 / S_4 chart checks of regularity and of the J-commutator step."""
import numpy as np, itertools, sympy as sp
rng=np.random.default_rng(1)
def close(gens):
    key=lambda m: tuple(np.round(m,6).ravel()+0.0)
    G={key(np.eye(len(gens[0]),dtype=complex)):np.eye(len(gens[0]),dtype=complex)}; fr=list(G.values())
    while fr:
        new=[]
        for a in fr:
            for g in gens:
                b=a@g; k=key(b)
                if k not in G: G[k]=b; new.append(b)
        fr=new
    return list(G.values()),key
def test(name,gens):
    G,key=close(gens); n=len(gens[0]); I=np.eye(n)
    idx={key(g):i for i,g in enumerate(G)}
    S=[]
    for i,g in enumerate(G):
        if np.linalg.matrix_rank(g-I,tol=1e-6)==1:
            r=(g-I); row=r[np.argmax(np.abs(r).sum(1))]   # form with kernel ker(s-1)
            S.append((i,g,row,np.linalg.det(g)))
    z=rng.normal(size=n)+1j*rng.normal(size=n); x=rng.normal(size=n)+0j; e=rng.normal(size=n)+0j
    def H(v): return {i:d*(a@v)/(a@z) for i,_,a,d in S}
    A,B=H(x),H(e); C=np.zeros(len(G),complex)
    M=0
    for i in A:
        for j in B:
            C[idx[key(G[i]@G[j])]]+=A[i]*B[j]; C[idx[key(G[j]@G[i])]]-=A[i]*B[j]; M=max(M,abs(A[i]*B[j]))
    span=np.linalg.matrix_rank(np.array([a for _,_,a,_ in S]),tol=1e-6)
    print(name,"|G|=",len(G),"|S|=",len(S),"max[H,H]/scale=",abs(C).max()/M,"rank alpha=",span,"dim V=",n)
def perm(p):
    m=np.zeros((len(p),)*2,complex)
    for i,j in enumerate(p): m[j,i]=1
    return m
def d(*a): return np.diag(np.array(a,complex))
w=np.exp(2j*np.pi/3)
test("S3 on C^3",[perm((1,0,2)),perm((0,2,1))])
test("S4 on C^4",[perm((1,0,2,3)),perm((0,2,1,3)),perm((0,1,3,2))])
test("G(3,1,2)",[perm((1,0)),d(w,1)])
test("G(4,2,2)",[perm((1,0)),d(1j,-1j),d(-1,1)])
test("G(3,1,3)",[perm((1,0,2)),perm((0,2,1)),d(w,1,1)])
test("B3",[perm((1,0,2)),perm((0,2,1)),d(-1,1,1)])
r=w/ (1j*np.sqrt(3))
s1=d(w,1)
# G4: two order-3 reflections with braid relation
a=np.array([[w,0],[1,1]],complex)
b=np.array([[1,-w],[0,w]],complex)
if np.allclose(a@b@a,b@a@b): test("G4",[a,b])
# (B) rank 3 A3 chart, maximal nested set H12 < H123 < 0:  y1=z12=t1 t2 t3, z23=t1 t2, z34=t1
t=sp.symbols('t1:4'); base=[t[0]*t[1]*t[2],t[0]*t[1],t[0]]
al={(i,j):sum(base[i:j]) for i in range(4) for j in range(i+1,4)}
ok=True
for k in range(3):              # log fields t_k d/dt_k
    for ij,A in al.items():
        q=sp.cancel(t[k]*sp.diff(A,t[k])/A); den=sp.denom(q)
        ok&= den.subs({x:0 for x in t})!=0
print("A3: <t_k d_k, dlog alpha> regular at the deepest point:",ok)
# d/dt3 (H'_12 is t3=0): pole only along H'_12, simple, => good Dunkl op, so hbar lies in H°
for ij,A in al.items(): print(" d/dt3 dlog",ij,sp.factor(sp.diff(A,t[2])/A))
# s12 in the chart: s(z12)=-z12, s(z23)=z12+z23, s(z34)=z34; check f_s (s f - f) regular for f=t_i
z1,z2,z3=-base[0],base[0]+base[1],base[2]
im=[z3,sp.cancel(z2/z3),sp.cancel(z1/z2)]
print(" f_s(s f-f):",[sp.factor((im[i]-t[i])/t[2]) for i in range(3)])
