"""Checks (1) the explicit element of the 'if' part on random g, (2) the 'only if' identity on random b,
(3) the whole criterion by brute-force counting of supporting double cosets for tiny cases, over Z/p^l."""
import itertools, random, cmath
random.seed(1)
def mul(A,B,q):
    n=len(A); return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(n))%q for j in range(n)) for i in range(n))
def I(n): return tuple(tuple(int(i==j) for j in range(n)) for i in range(n))
def inv(A,p,q):
    n=len(A); M=[list(A[i])+list(I(n)[i]) for i in range(n)]
    for c in range(n):
        r=next((r for r in range(c,n) if M[r][c]%p),None)
        if r is None: return None
        M[c],M[r]=M[r],M[c]; u=pow(M[c][c],-1,q); M[c]=[x*u%q for x in M[c]]
        for r in range(n):
            if r!=c: f=M[r][c]; M[r]=[(x-f*y)%q for x,y in zip(M[r],M[c])]
    return tuple(tuple(r[n:]) for r in M)
def val(x,p,l):
    if x==0: return l
    v=0
    while x%p==0: x//=p; v+=1
    return v
ut=lambda A: all(A[i][j]==0 for i in range(len(A)) for j in range(i))
cnt=0
for (n,p,l) in [(2,2,2),(3,2,2),(3,2,4),(3,3,3),(4,2,3),(4,3,2),(5,2,3),(6,2,3),(6,3,2)]:
    q=p**l; done=0
    while done<400:
        s=random.choice([0,0,1,1,2]) # bias towards g close to B
        g=tuple(tuple(random.randrange(q) if i<=j else random.randrange(q)*p**s%q for j in range(n)) for i in range(n))
        gi=inv(g,p,q)
        if gi is None or ut(g): continue
        done+=1
        m,_,i,j=min((val(g[i][j],p,l),-(i-j),i,j) for i in range(n) for j in range(i))
        for c in range(1,p):
            t=p**(l-1-m)*c
            b=tuple(tuple((int(a==k)+(t*g[a][j] if k==i else 0))%q for k in range(n)) for a in range(n))
            bb=mul(mul(gi,b,q),g,q); d=t*g[i][j]%q
            assert ut(b) and ut(bb) and d and d%p**(l-1)==0
            assert [b[a][a] for a in range(n)]==[(1+d*(a==i))%q for a in range(n)]
            assert [bb[a][a] for a in range(n)]==[(1+d*(a==j))%q for a in range(n)]
            cnt+=1
print("if-part checks",cnt)
cnt=0
for (n,p,l) in [(2,2,2),(2,3,2),(3,2,2),(3,2,3)]:
    q=p**l; P=p**(l-1); un=[x for x in range(q) if x%p]
    for i in range(n):
        for j in range(i+1,n):
            g=[list(r) for r in I(n)]; g[j][i]=P; gi=inv(g,p,q); up=[(a,c) for a in range(n) for c in range(a+1,n)]
            for dg in itertools.product(un,repeat=n):
                for o in itertools.product(range(q),repeat=len(up)):
                    b=[[0]*n for _ in range(n)]
                    for a in range(n): b[a][a]=dg[a]
                    for (a,c),x in zip(up,o): b[a][c]=x
                    bb=mul(mul(gi,b,q),g,q)
                    if not ut(bb): continue
                    r=[bb[a][a]*pow(b[a][a],-1,q)%q for a in range(n)]
                    assert r[i]*r[j]%q==1 and r[i]%P==1%P and all(r[a]==1 for a in range(n) if a not in(i,j)); cnt+=1
print("only-if checks",cnt)
# brute force dim End for small cases
def brute(n,p,l,gen):
    q=p**l; un=[x for x in range(q) if x%p]; N=len(un); log={}; x=1
    for k in range(N): log[x]=k; x=x*gen%q
    assert len(log)==N
    G=[g for v in itertools.product(range(q),repeat=n*n) for g in [tuple(v[i*n:i*n+n] for i in range(n))] if inv(g,p,q)]
    B=[g for g in G if ut(g)]; seen=set(); cos=[]
    for g in G:
        if g in seen: continue
        for b in B:
            h=mul(b,g,q)
            if h not in seen: seen.update(mul(h,c,q) for c in B)
        gi=inv(g,p,q)
        cos.append({tuple((log[bb[a][a]]-log[b[a][a]])%N for a in range(n)) for b in B for bb in [mul(mul(gi,b,q),g,q)] if ut(bb)})
    for e in itertools.product(range(N),repeat=n):
        dim=sum(all(sum(x*y for x,y in zip(e,v))%N==0 for v in s) for s in cos)
        last=[tuple(a*log[u]%N for u in un if u%p**(l-1)==1) for a in e]
        assert (dim==1)==(len(set(last))==n),(e,dim)
    print("brute",n,p,l,"cosets",len(cos),"chars",N**n)
brute(2,2,2,3); brute(2,3,2,2); brute(2,5,2,2); brute(3,2,2,3)
