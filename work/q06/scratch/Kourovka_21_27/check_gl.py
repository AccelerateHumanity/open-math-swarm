"""Finite checks: every similarity class rep D of GL_n(q) (all dets, or det 1) equals B*C with
B, C having no eigenvalue in F_q and det B prescribed. Witnesses are found by random search and
verified exactly (det B, D = B*C, no eigenvalues by direct evaluation of det(x-B) at all x in F_q)."""
import random, itertools, sys
random.seed(1)
def field(q):
    P={2:(2,1,None),3:(3,1,None),5:(5,1,None),7:(7,1,None),4:(2,2,[1,1]),8:(2,3,[1,1,0]),9:(3,2,[2,1])} # x^k = -(c0+c1x..)
    p,k,c=P[q]
    if k==1:
        add=[[(a+b)%p for b in range(q)] for a in range(q)]; mul=[[a*b%p for b in range(q)] for a in range(q)]
    else:
        dg=lambda a:[(a//p**i)%p for i in range(k)]; en=lambda v:sum(x*p**i for i,x in enumerate(v))
        add=[[en([(x+y)%p for x,y in zip(dg(a),dg(b))]) for b in range(q)] for a in range(q)]
        def m(a,b):
            r=[0]*(2*k-1)
            for i,x in enumerate(dg(a)):
                for j,y in enumerate(dg(b)): r[i+j]=(r[i+j]+x*y)%p
            for i in range(2*k-2,k-1,-1):
                for j in range(k): r[i-k+j]=(r[i-k+j]-r[i]*c[j])%p
                r[i]=0
            return en(r[:k])
        mul=[[m(a,b) for b in range(q)] for a in range(q)]
    neg=[next(b for b in range(q) if add[a][b]==0) for a in range(q)]
    inv=[None]+[next(b for b in range(q) if mul[a][b]==1) for a in range(1,q)]  # fails if not a field
    return add,mul,neg,inv
class F:
    def __init__(s,q): s.q=q; s.a,s.m,s.n,s.i=field(q)
    def mm(s,A,B):
        n=len(A);R=[]
        for i in range(n):
            r=[]
            for j in range(n):
                t=0
                for k in range(n): t=s.a[t][s.m[A[i][k]][B[k][j]]]
                r.append(t)
            R.append(r)
        return R
    def elim(s,A,B=None):
        n=len(A);A=[r[:] for r in A];d=1
        B=[[int(i==j) for j in range(n)] for i in range(n)]
        for c in range(n):
            p=next((r for r in range(c,n) if A[r][c]),None)
            if p is None: return 0,None
            if p!=c: A[p],A[c]=A[c],A[p];B[p],B[c]=B[c],B[p];d=s.n[d]
            d=s.m[d][A[c][c]];iv=s.i[A[c][c]]
            A[c]=[s.m[iv][x] for x in A[c]];B[c]=[s.m[iv][x] for x in B[c]]
            for r in range(n):
                if r!=c and A[r][c]:
                    f=s.n[A[r][c]]
                    A[r]=[s.a[x][s.m[f][y]] for x,y in zip(A[r],A[c])];B[r]=[s.a[x][s.m[f][y]] for x,y in zip(B[r],B[c])]
        return d,B
    def det(s,A): return s.elim(A)[0]
    def eigfree(s,A):
        n=len(A)
        return all(s.det([[s.a[A[i][j]][s.n[x]] if i==j else A[i][j] for j in range(n)] for i in range(n)]) for x in range(s.q))
    def pmul(s,f,g):
        r=[0]*(len(f)+len(g)-1)
        for i,x in enumerate(f):
            for j,y in enumerate(g): r[i+j]=s.a[r[i+j]][s.m[x][y]]
        return tuple(r)
    def comp(s,f): # monic low->high
        n=len(f)-1
        return [[s.n[f[i]] if j==n-1 else int(i==j+1) for j in range(n)] for i in range(n)]
    def classes(s,n):
        """invariant factor chains f1|f2|...|fk, f(0)!=0"""
        monic=lambda d:[t+(1,) for t in itertools.product(range(s.q),repeat=d)]
        def rec(prev,rem):
            if rem==0: yield []; return
            dp=len(prev)-1
            for d in range(max(1,dp),rem+1):
                for h in monic(d-dp):
                    f=s.pmul(prev,h)
                    if f[0]==0: continue
                    for t in rec(f,rem-d): yield [f]+t
        for ch in rec((1,),n):
            M=[[0]*n for _ in range(n)];o=0
            for f in ch:
                C=s.comp(f)
                for i in range(len(C)):
                    for j in range(len(C)): M[o+i][o+j]=C[i][j]
                o+=len(C)
            yield ch,M
def run(q,n,dets_D=None,dets_B=(1,),tries=200000):
    K=F(q);cnt=0;bad=[]
    pool={b:[] for b in dets_B}
    def rnd(b):
        while 1:
            B=[[random.randrange(q) for _ in range(n)] for _ in range(n)]
            d,Bi=K.elim(B)
            if d==b and K.eigfree(B): return B,Bi
    for ch,D in K.classes(n):
        d=K.det(D)
        if dets_D and d not in dets_D: continue
        cnt+=1
        for b in dets_B:
            ok=False
            for t in range(tries):
                if t<len(pool[b]): B,Bi=pool[b][t]
                elif len(pool[b])<3000:
                    B,Bi=rnd(b);pool[b].append((B,Bi))
                else: break
                C=K.mm(Bi,D)
                if K.eigfree(C):
                    assert K.mm(B,C)==D and K.det(B)==b and K.eigfree(B); ok=True;break
            if not ok: bad.append((ch,b))
    print(f"q={q} n={n} dets(D)={dets_D or 'all'} det(B) in {dets_B}: {cnt} classes, not found: {bad}",flush=True)
if __name__=="__main__":
    for q in (2,3,4,5,7,8,9): run(q,2,None,(1,) if q!=3 else (1,2))
    run(2,3);run(2,4);run(2,5)
    run(3,3,None,(1,2));run(3,4,(1,))
    # extra tests of the theorem
    run(4,3);run(5,3);run(2,6);run(3,5,(1,));run(4,4,(1,));run(5,4,(1,));run(4,5,(1,))
