# Independent recheck. Alexander polynomial from a Seifert matrix of the closed braid (no Burau matrix, no Fox calculus),
# compared with (a) the Burau minor and (b) the product formula, then the individual lemmas in exact arithmetic.
import numpy as np, random
from fractions import Fraction as F
from math import gcd
from mpmath import mp, mpf, cos, pi, nint
mp.dps=80
PR=[2147483647,2147483629,2147483587,2147483579,2147483563,2147483549,2147483543,2147483497]
def det(M,P):
    M=M.copy()%P; n=len(M); d=1
    for i in range(n):
        nz=np.nonzero(M[i:,i])[0]
        if len(nz)==0: return 0
        r=i+int(nz[0])
        if r!=i: M[[i,r]]=M[[r,i]]; d=-d
        d=d*int(M[i,i])%P; inv=pow(int(M[i,i]),-1,P)
        row=M[i,i:]*inv%P
        M[i+1:,i:]=(M[i+1:,i:]-M[i+1:,i:i+1]*row%P)%P
    return d%P
def interp(xs,ys,P):      # Newton interpolation mod P
    c=list(ys); n=len(xs)
    for j in range(1,n):
        for i in range(n-1,j-1,-1): c[i]=(c[i]-c[i-1])*pow(xs[i]-xs[i-j],-1,P)%P
    r=[0]*n; r[0]=c[-1]; 
    for i in range(n-2,-1,-1):
        for k in range(n-1,0,-1): r[k]=(r[k-1]-xs[i]*r[k])%P
        r[0]=(c[i]-xs[i]*r[0])%P
    return r
def crt(vals):
    m=1; x=[0]*len(vals[0])
    for P,v in zip(PR,vals):
        iv=pow(m,-1,P); x=[a+m*((b-a)*iv%P) for a,b in zip(x,v)]; m*=P
    return [a if 2*a<m else a-m for a in x]
def seifert(p,q):
    # loops (i,j): column i, between crossings j and j+1; crossing j of column i at height j*p+i, sign (-1)^i
    idx={(i,j):i*(q-1)+j for i in range(p-1) for j in range(q-1)}
    V=np.zeros((len(idx),)*2,dtype=np.int64)
    for (i,j),a in idx.items():
        e=1 if i%2==0 else -1
        V[a,a]=-e
        if j+1<q-1:
            b=idx[i,j+1]
            if e==1: V[a,b]=1
            else: V[b,a]=-1
        if i+1<p-1:
            for l in range(q-1):
                a1,a2=j*p+i,(j+1)*p+i; b1,b2=l*p+i+1,(l+1)*p+i+1; b=idx[i+1,l]
                if a1<b1<a2<b2: V[b,a]=1
                elif b1<a1<b2<a2: V[b,a]=-1
    return V
def alex_seifert(p,q):
    V=seifert(p,q); n=len(V); J=V-V.T; res=[]
    if gcd(p,q)==1: assert det(J,PR[0]) in (1,PR[0]-1)   # intersection form unimodular: a knot
    for P in PR:
        xs=list(range(2,n+3)); res.append(interp(xs,[det(V-x*V.T,P) for x in xs],P))
    return crt(res)
def burau_minor(p,q):     # (last,last) minor of 1-B^q, times t^{floor((p-1)/2) q}
    s=((p-1)//2)*q; n=(p-1)*q+s+1; res=[]
    for P in PR:
        xs=list(range(2,n+2)); ys=[]
        for t in xs:
            ti=pow(t,-1,P); B=np.eye(p,dtype=object)
            for i in range(p-1):
                G=np.eye(p,dtype=object)
                G[i:i+2,i:i+2]=[[1-t,t],[1,0]] if i%2==0 else [[0,1],[ti,1-ti]]
                B=B.dot(G)%P
            M=np.eye(p,dtype=object)
            for _ in range(q): M=M.dot(B)%P
            ys.append(det(((np.eye(p,dtype=object)-M)[:-1,:-1]%P).astype(np.int64),P)*pow(t,s,P)%P)
        res.append(interp(xs,ys,P))
    return crt(res)
def A(q,c,one=1):
    a,b=[0*one],[one]
    for n in range(q-1):
        r=[0*one]*(2*n+3)
        for k,v in enumerate(b): r[k]+=v; r[k+1]+=c*v; r[k+2]+=v
        for k,v in enumerate(a):
            if k+2<len(r): r[k+2]-=v
        r[n+1]+=2; a,b=b,r
    return b
def mul(a,b):
    r=[0*a[0]]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,z in enumerate(b): r[i+j]+=x*z
    return r
def D(p,q):
    r=[mpf(1)]
    for j in range(1,(p-1)//2+1): r=mul(r,A(q,4*cos(pi*j/p)**2,mpf(1)))
    if p%2==0: r=mul(r,[mpf(1)]*q)
    out=[int(nint(x)) for x in r]; assert all(abs(x-y)<mpf(10)**-20 for x,y in zip(r,out)); return out
def norm(c):              # strip zeros, substitute t=-y, make constant term positive
    while c and c[-1]==0: c=c[:-1]
    while c and c[0]==0: c=c[1:]
    c=[x*(-1)**k for k,x in enumerate(c)]
    return c if c[0]>0 else [-x for x in c]
def fox(c):
    N=len(c)-1; return c==c[::-1] and min(c)>0 and all(c[k]>c[k-1] for k in range(1,N//2+1))
cnt=0
for p in range(3,12):
    for q in range(2,12):
        if (p-1)*(q-1)>60: continue
        d=D(p,q); s=norm(alex_seifert(p,q)); assert s==d,(p,q,s,d); assert fox(d) and d[0]==1 and len(d)==(p-1)*(q-1)+1
        b=''
        if (p-1)*q<=24: assert norm(burau_minor(p,q))==d,(p,q); b='+Burau'
        cnt+=1
        if q<=4 and p<=5: print(p,q,d[:len(d)//2+1],'Seifert'+b)
print('Seifert determinant = product formula:',cnt,'pairs (links included)')
# lemmas in exact arithmetic
g=lambda a,k:a[k] if 0<=k<len(a) else 0
for num in list(range(0,21))+[37,80,400]:
    c=F(num,5); u=[[F(1)],[F(1),c,F(1)]]
    for m in range(14):
        n=mul([F(1),c,F(1)],u[-1])
        for k,v in enumerate(u[-2]): n[k+2]-=v
        u.append(n)
    for m in range(13):
        assert A(2*m+2,c,F(1))==mul([F(1),c+2,F(1)],mul(u[m],u[m]))
        w=[g(u[m+1],k)+g(u[m],k-1) for k in range(2*m+3)]; assert A(2*m+3,c,F(1))==mul(w,w)
    prev=None
    for n in range(1,28):
        a=A(n,c,F(1)); d=lambda a,k:g(a,k)-g(a,k-1); assert fox(a)
        if prev: assert all(d(a,k)>=d(prev,k) for k in range(n-1))
        prev=a
print('A_n: squares, peakedness, monotone differences ok')
random.seed(1)
def pal(N,strict):
    h=[random.randint(1,3)]
    for _ in range(N//2): h.append(h[-1]+random.randint(1 if strict else 0,3))
    return h+(h[::-1] if N%2 else h[-2::-1])
for _ in range(20000):
    N=random.randint(0,12); M=random.randint(0,N); assert fox(mul(pal(N,1),pal(M,0)))
print('product lemma ok (20000 random)')
fail=0
for _ in range(3000):
    N=random.randint(0,4); M=random.randint(N+1,12); fail+=not fox(mul(pal(N,1),pal(M,0)))
print('without M<=N the product lemma fails in',fail,'of 3000 samples')
bad=[(c,q) for c in (F(-1),F(-1,2),F(-1,10)) for q in range(2,20) if not fox(A(q,c,F(1)))]
print('negative c failures (hypothesis c>=0 is used):',bad[:6])
mp.dps=400
for p in range(3,41):
    for q in range(2,26):
        assert fox(D(p,q)) if p*q<=400 else True
print('final claim ok for p<=40, q<=25, pq<=400')
