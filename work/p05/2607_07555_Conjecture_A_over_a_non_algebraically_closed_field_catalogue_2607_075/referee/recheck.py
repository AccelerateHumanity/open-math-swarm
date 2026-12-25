"""Independent check on L = k(x -a-> y -b-> z, loop r at y)/(r^2, b a - b r a), over F_p.
Uses the ORIGINAL (non special biserial) presentation.  Indecomposables are built as string modules
for the presentation (r^2, b a') and pulled back along a = a' + r a' (since a'=(1-r)a, (1-r)^-1=1+r)."""
import sys
from fractions import Fraction
S={'a':'x','b':'y','r':'y'};T={'a':'y','b':'z','r':'y'}
def strings():
    # letters (arrow,+1): traversed source->target ; (arrow,-1): target->source
    st=lambda l:S[l[0]] if l[1]>0 else T[l[0]]
    en=lambda l:T[l[0]] if l[1]>0 else S[l[0]]
    L=[(c,e) for c in 'abr' for e in(1,-1)]
    bad={(('a',1),('b',1)),(('r',1),('r',1)),(('b',-1),('a',-1)),(('r',-1),('r',-1))}
    ok=lambda u,v: en(u)==st(v) and not(u[0]==v[0] and u[1]!=v[1]) and (u,v) not in bad
    fr=[(l,) for l in L]; al=list(fr)
    while fr:
        fr=[w+(l,) for w in fr for l in L if ok(w[-1],l)]; al+=fr
        assert not fr or len(fr[0])<20
    inv=lambda w:tuple((c,-e) for c,e in reversed(w))
    out=[(v,()) for v in 'xyz']+[(st(w[0]),w) for w in al if w<=inv(w)]
    assert all(w!=inv(w) for w in al)
    return out
def mod(s,p):
    v,w=s; V=[v]
    M={c:{} for c in 'abr'}          # M[c][(row,col)]
    for i,(c,e) in enumerate(w):
        V.append(T[c] if e>0 else S[c])
        M[c][(i+1,i) if e>0 else (i,i+1)]=1
    n=len(V); m={c:[[M[c].get((i,j),0) for j in range(n)] for i in range(n)] for c in M}
    mul=lambda A,B:[[sum(A[i][k]*B[k][j] for k in range(n))%p for j in range(n)] for i in range(n)]
    ra=mul(m['r'],m['a']); m['a']=[[(m['a'][i][j]+ra[i][j])%p for j in range(n)] for i in range(n)]
    ba=mul(m['b'],m['a']); assert ba==mul(m['b'],mul(m['r'],m['a'])); assert not any(map(any,mul(m['r'],m['r'])))
    return V,m,any(map(any,ba))
def rank(R,p):
    R=[r[:] for r in R]; k=0
    for c in range(len(R[0]) if R else 0):
        q=next((i for i in range(k,len(R)) if R[i][c]%p),None)
        if q is None: continue
        R[k],R[q]=R[q],R[k]; d=pow(R[k][c],-1,p); R[k]=[x*d%p for x in R[k]]
        for i in range(len(R)):
            if i!=k and R[i][c]%p: f=R[i][c]; R[i]=[(x-f*y)%p for x,y in zip(R[i],R[k])]
        k+=1
    return k
def hom(X,Y,p):
    V,m,_=X;W,n,_=Y
    var={(i,j):t for t,(i,j) in enumerate((i,j) for i in range(len(W)) for j in range(len(V)) if W[i]==V[j])}
    if not var: return 0
    E=[]
    for c in 'abr':
        for i in range(len(W)):
            for j in range(len(V)):
                r=[0]*len(var)
                for k in range(len(V)):
                    if (i,k) in var: r[var[i,k]]+=m[c][k][j]
                for k in range(len(W)):
                    if (k,j) in var: r[var[k,j]]-=n[c][i][k]
                if any(r): E.append([x%p for x in r])
    return len(var)-rank(E,p)
for p in (2,3,5):
    I=[mod(s,p) for s in strings()]; N=len(I)
    A=[[Fraction(hom(X,Y,p)) for Y in I]+[Fraction(1)] for X in I]
    for c in range(N):
        q=next(i for i in range(c,N) if A[i][c]); A[c],A[q]=A[q],A[c]
        d=A[c][c];A[c]=[x/d for x in A[c]]
        for i in range(N):
            if i!=c and A[i][c]: f=A[i][c];A[i]=[x-f*y for x,y in zip(A[i],A[c])]
    print('p',p,'indecomposables',N,'some b*a!=0:',any(X[2] for X in I),'magnitude',sum(r[N] for r in A))
