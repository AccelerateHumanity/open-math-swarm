"""Checks for Conjecture 7.8 of arXiv:2609.01440, on the paper's labelled half diagrams.
A half diagram of rank N is a tuple of (partner, label), nodes 1..N; partner 0 = propagating.
Coefficients are monomials, evaluated at random parameters modulo the prime 2^61-1.
usage: verify.py MAXRANK_DET MAXRANK_WORDS"""
import random, sys
from functools import lru_cache
p=(1<<61)-1; random.seed(11)
X=[0]+[random.randrange(2,p) for _ in range(30)]; Y=[0]+[random.randrange(2,p) for _ in range(30)]
inv=lambda a:pow(a,p-2,p)
rk=lambda w:sum(map(int,w))
def words(n): return [''] if n==0 else ['1'+w for w in words(n-1)]+(['2'+w for w in words(n-2)] if n>1 else [])
def down(w):
    if w=='': return []
    if w[0]=='1': return [w[1:]]
    return ['1'+w[1:]]+['2'+u for u in down(w[1:])]
def Set(w): return tuple(sorted(rk(w[i:]) for i in range(len(w)) if w[i]=='1'))
@lru_cache(None)
def s(w):                       # Definition 7.1 literally, by the tridiagonal recurrences
    k=0
    while k<len(w) and w[k]=='1':k+=1
    if k==len(w):
        a,b=1,0
        for i in range(1,k+1): a,b=(X[i]*a-(Y[i-1]*b if i>1 else 0))%p,a
        return a
    v=w[k+1:];r=rk(v)
    a,b=Y[r+1],X[r+1]
    for i in range(1,k+1): a,b=(X[r+i+2]*a-Y[r+i+1]*b)%p,a
    return a*s(v)%p
def suf(a,b):
    k=0
    while k<min(len(a),len(b)) and a[-1-k]==b[-1-k]:k+=1
    return a[len(a)-k:]
def gam(a,b): return s(a)*inv(s(suf(a,b)))%p
@lru_cache(None)
def halves(w):                  # all half diagrams with propagating label set Set(w), by Def. 4.12
    if w=='': return ((),)
    N=rk(w);T=Set(w);out=[]
    for u in reversed(down(w)): # increasing dominance; checked below
        S=Set(u)
        for h in halves(u):
            if len(T)>len(S): out.append(h+((0,T[-1]),))
            else:
                j=max(i for i in range(N-1) if h[i][0]==0); l=h[j][1]
                out.append(h[:j]+((N,l),)+h[j+1:]+((j+1,l),))
    return tuple(out)
def plab(h): return tuple(sorted(l for q,l in h if q==0))
def valid(h):                   # Definition 3.39 for the half diagram
    N=len(h)
    arcs=[(i+1,h[i][0],h[i][1]) for i in range(N) if h[i][0]==0 or h[i][0]>i+1]
    for a,b,l in arcs:
        if not(1<=l<=a and (l-a)%2==0): return False
        if b and h[b-1]!=(a,l): return False
        for c,d,m in arcs:
            if c<a and (d==0 or (b and d>b)) and not l>m: return False
            if c<a and d and a<d and (b==0 or b>d): return False
    return True
def rest(h): 
    N=len(h); return tuple((0,l) if q==N else (q,l) for q,l in h[:-1])
def dom(S,T): return len(S)<=len(T) and all(S[-1-i]<=T[-1-i] for i in range(len(S)))
# local formula for E_i . H
def act(i,h):
    (a,P),(b,Q)=h[i-1],h[i]; g=list(h); c=1
    if a==i+1:
        c=X[P]
        for t in range(P+1,i,2): c=c*Y[t]%p
    else:
        for t in range(max(P,Q),i+1):
            if (t-i)%2: c=c*Y[t]%p
        m=min(P,Q)
        if a: g[a-1]=(b,m)
        if b: g[b-1]=(a,m)
    g[i-1]=(i+1,i); g[i]=(i,i)
    return c,tuple(g)
# phi(H,K) by Theorem 6.13: loops and paths of (H|H) o K
def walkweight(w,a):
    st=[];c=1;h=a
    for n,z in enumerate(w):
        if z=='U': st.append((n,h));h+=1
        else:
            h-=1
            if st:
                m,g=st.pop()
                if ((n+1-m)//2)%2==0: c=c*Y[g]%p
    return c
def leg(a,l,b): return 'D'*(a-l)+'U'*(b-l)
def phi(H,K,S):
    N=len(H); seen=set(); c=1; prop=0
    def trace(start,side):      # start at a node on one side, follow; returns (walk, closed, endside,endlabel)
        w='';n=start;cur=side;lab=99
        while True:
            seen.add(n); q,l=cur[n-1]; lab=min(lab,l)
            if q==0: return w+'D'*(n-l),False,(cur is H0),lab
            w+=leg(n,l,q); n=q; seen.add(n); cur=K0 if cur is H0 else H0
            if n==start and cur is side: return w,True,None,lab
    H0=list(H);K0=list(K)
    for side,other in((H0,K0),(K0,H0)):
        for n in range(1,N+1):
            q,l=side[n-1]
            if q==0 and n not in seen:
                seen.add(n)
                w,cl,_,lab=trace(n,other)
                lab=min(lab,l)
                side_end=_
                # crossing path iff it ends on the other side
                if (side_end and side is H0) or (not side_end and side is K0): return 0
                c=c*walkweight('U'*(n-l)+w,l)%p   # both unpaired outer ends are irrelevant
                prop+=1
                if lab not in S: return 0
    if prop!=len(S): return 0
    for n in range(1,N+1):
        if n not in seen:
            w,cl,_,lab=trace(n,H0); assert cl
            # rotate the loop walk to start at its lowest point
            h=0;hs=[0]
            for z in w: h+=1 if z=='U' else -1; hs.append(h)
            m=min(hs);r=hs.index(m); w=w[r:]+w[:r]
            c=c*X[lab]%p*walkweight(w,lab)%p
    return c
def gram(w):
    B=halves(w);S=Set(w); return [[phi(H,K,S) for K in B] for H in B]
def det(M):
    M=[r[:] for r in M];d=1;n=len(M)
    for i in range(n):
        j=next((j for j in range(i,n) if M[j][i]),None)
        if j is None:return 0
        if j!=i:M[i],M[j]=M[j],M[i];d=-d
        d=d*M[i][i]%p;q=inv(M[i][i])
        for j in range(i+1,n):
            f=M[j][i]*q%p
            if f:M[j]=[(a-f*b)%p for a,b in zip(M[j],M[i])]
    return d%p
@lru_cache(None)
def rhs(w):
    if w=='':return 1
    r=1
    for u in down(w): r=r*rhs(u)*pow(gam(u,w),len(halves(u)),p)%p
    return r
def main(R,RW):
    # Example 7.10
    x,y=X,Y
    o=[((2,1),(1,1),(0,3),(5,4),(4,4))]
    ex=sorted((x[1]*x[1]*y[1]*y[2]*y[3]%p,x[1]*y[1]*y[2]*y[3]%p,x[2]*y[2]*y[3]%p,0, x[1]*y[1]*y[2]*y[3]%p,x[1]*x[2]*y[2]*y[3]%p,x[1]*y[2]*y[3]%p,0,x[2]*y[2]*y[3]%p,x[1]*y[2]*y[3]%p,x[1]*x[3]*y[3]%p,x[1]*y[3]%p,0,0,x[1]*y[3]%p,x[1]*x[4]%p))
    G=gram('212')
    print('Example 7.10: diagonal/off-diagonal entries (see note):',sorted(sum(G,[]))==ex)
    d=pow(x[1],4,p)*y[2]**2*y[3]**3*(x[1]*x[2]-y[1])*(x[3]*x[4]*y[1]-x[1]*x[4]*y[2]-y[1]*y[3])%p
    print('Example 7.10 determinant (printed closed form):',det(G)==d)
    for N in range(1,R+1):
        ok=[1]*8
        for w in words(N):
            B=halves(w);S=Set(w);ix={h:i for i,h in enumerate(B)}
            ok[0]&=len(ix)==len(B) and all(valid(h) and plab(h)==S for h in B)
            U=down(w)[::-1]; ok[1]&=all(dom(Set(a),Set(b)) for a,b in zip(U,U[1:]))
            G=gram(w); n=len(B)
            ok[2]&=all(G[i][j]==G[j][i] for i in range(n) for j in range(n))
            ok[3]&=det(G)==rhs(w)
            # module structure, invariance of the form, compatibility with restriction
            A={}
            for i in range(1,N):
                A[i]=[]
                for h in B:
                    c,g=act(i,h); A[i].append((c,ix[g]) if plab(g)==S else (0,0))
                    if i<N-1:
                        c2,g2=act(i,rest(h)); ok[5]&=(c2==c and rest(g)==g2 and (plab(g2)!=plab(rest(h)) or plab(g)==S))
            def do(ws,j):
                c=1
                for i in reversed(ws): a,j=A[i][j]; c=c*a%p
                return (c,j) if c else (0,0)
            for j in range(n):
                for i in range(1,N):
                    a,b=do((i,i),j),do((i,),j); ok[4]&= a==((b[0]*X[i]%p,b[1]) if b[0] else (0,0))
                    for k in range(i+2,N): ok[4]&= do((i,k),j)==do((k,i),j)
                    if i+1<N:
                        a,b=do((i+1,i,i+1),j),do((i+1,),j); ok[4]&= a==((b[0]*Y[i]%p,b[1]) if b[0] else (0,0))
                    ci,ji=A[i][j]
                    for k in range(n):
                        ck,jk=A[i][k]; ok[4]&= ci*G[ji][k]%p==ck*G[j][jk]%p
            # block LDL^T by truncation: the diagonal blocks must be gamma(u,w) * G^u
            M=[r[:] for r in G]; pos=0
            for u in U:
                m=len(halves(u)); Gu=gram(u); g=gam(u,w)
                ok[6]&=all(M[pos+a][pos+b]==g*Gu[a][b]%p for a in range(m) for b in range(m))
                for i in range(pos,pos+m):
                    q=next((j for j in range(i,pos+m) if M[j][i]),None)
                    if q is None: ok[6]=0;break
                    if q!=i: M[i],M[q]=M[q],M[i]
                    z=inv(M[i][i])
                    for j in range(i+1,n):
                        f=M[j][i]*z%p
                        if f: M[j]=[(a-f*b)%p for a,b in zip(M[j],M[i])]
                pos+=m
            # Pieri rule
            ok[7]&=(s('1'+w)+sum(s('2'+u) for u in down(w)))%p==X[N+1]*s(w)%p
        print(N,'maxdim',max(len(halves(w)) for w in words(N)),dict(zip(['halves','order','symm','DET','relations+invariance','restriction','BLOCKS=gamma*G','Pieri'],map(bool,ok))),flush=True)
    # phi against its definition, with E_D := product along a shortest word of D (BFS on diagrams)
    for N in range(2,RW+1):
        def mul(i,D):  # A_i.D ; D is stored as the rank-2N matching: nodes 1..N left, -1..-N right
            D=dict(D); (a,P),(b,Q)=D[i],D[i+1]
            if a!=i+1:
                m=min(P,Q); D[a]=(b,m); D[b]=(a,m)
            D[i]=(i+1,i); D[i+1]=(i,i); return tuple(sorted(D.items()))
        idd=tuple(sorted([(a,(-a,a)) for a in range(1,N+1)]+[(-a,(a,a)) for a in range(1,N+1)]))
        W={idd:()};fr=[idd]
        while fr:
            nf=[]
            for D in fr:
                for i in range(1,N):
                    E=mul(i,D)
                    if E not in W: W[E]=(i,)+W[D]; nf.append(E)
            fr=nf
        good=True
        for w in words(N):
            B=halves(w);S=Set(w)
            for H in B:
                D={}
                for n,(q,l) in enumerate(H,1):
                    D[n]=(q if q else -n,l); D[-n]=(-q if q else n,l)
                wd=W[tuple(sorted(D.items()))]
                for K in B:
                    c=1;k=K
                    for i in reversed(wd): a,k=act(i,k); c=c*a%p
                    if plab(k)!=S: c=0
                    else: good&=(k==H)
                    good&= c==phi(H,K,S)
        print('words',N,'diagrams',len(W),'phi matches definition:',good,flush=True)
main(int(sys.argv[1]),int(sys.argv[2]))
