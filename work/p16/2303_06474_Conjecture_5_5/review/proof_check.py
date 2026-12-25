# Independent step-by-step test of the proof (own code; list-form definition of universal freeness).
import itertools, math, random
from functools import lru_cache
lcm=math.lcm; gcd=math.gcd
@lru_cache(None)
def mem(x,G):                      # x in <G>, by unbounded coin DP over a bitset
    G=[g for g in G if g<=x]; r=1; full=(1<<(x+1))-1
    for g in G:
        s=g
        while s<=x: r|=(r<<s)&full; s*=2
    return bool(r>>x&1)
def good(A):                       # set form
    return all(mem(lcm(a,gcd(*T)),T) for a in A for k in range(1,len(A))
               for T in itertools.combinations([b for b in A if b!=a],k))
def uf(A):                         # arrangements, as in Def. 3.2 / 3.6
    return all(mem(lcm(p[i],gcd(*p[i+1:])),tuple(sorted(p[i+1:])))
               for p in itertools.permutations(A) for i in range(len(p)-1))
def mingen(A): return gcd(*A)==1 and not any(mem(a,tuple(b for b in A if b!=a)) for a in A)
def norm(B): g=gcd(*B); return tuple(b//g for b in B)
def rhs(A,minimal=True):
    n=len(A); L=lcm(*A)
    for m in range(1,2**n-1):
        B=tuple(A[i] for i in range(n) if m>>i&1); C=tuple(A[i] for i in range(n) if not m>>i&1)
        if lcm(gcd(*B),gcd(*C))!=L: continue
        B,C=norm(B),norm(C)
        if uf(B) and uf(C) and (not minimal or mingen(B) and mingen(C)): return True
    return False
st=dict(sets=0,uf=0,ultra=0,cross=0)
def test(A):
    A=tuple(sorted(A)); u=uf(A); assert u==good(A)
    assert u==rhs(A,minimal=False)
    if mingen(A): assert u==rhs(A)
    st['sets']+=1
    if not u: return
    st['uf']+=1
    for x,y,z in itertools.permutations(A,3):
        assert lcm(y,z)<=max(lcm(x,y),lcm(x,z)); st['ultra']+=1
    D=max(lcm(a,b) for a,b in itertools.combinations(A,2))
    for x0,y0 in itertools.permutations(A,2):
        if lcm(x0,y0)!=D: continue
        C=[t for t in A if t!=x0 and lcm(x0,t)==D]; B=[t for t in A if t not in C]
        assert all(lcm(b,c)==D for b in B for c in C)
        assert lcm(*A)==D==lcm(gcd(*B),gcd(*C)); assert uf(norm(B)) and uf(norm(C))
        if mingen(A): assert mingen(norm(B)) and mingen(norm(C))
        st['cross']+=1
for n,N in ((2,40),(3,40),(4,24)):
    for A in itertools.combinations(range(1,N+1),n):
        if gcd(*A)==1: test(A)
print('exhaustive, gcd 1, minimal or not:',st)
random.seed(5); st.update(sets=0,uf=0,ultra=0,cross=0)
def tree(k):                       # recursive gluings d1*B + d2*C, to get many universally free sets
    if k==1: return (1,)
    i=random.randint(1,k-1); B,C=tree(i),tree(k-i)
    d,e=random.choice([(p,q) for p in range(1,8) for q in range(1,8) if gcd(p,q)==1])
    if random.random()<.8: d*=lcm(*C); e*=lcm(*B); g=gcd(d,e); d//=g; e//=g
    return tuple([d*b for b in B]+[e*c for c in C])
nm=0
while st['sets']<4000:
    A=tuple(set(tree(random.choice((4,5)))))
    if len(A)<4 or gcd(*A)!=1 or max(A)>400 or lcm(*A)>60000: continue
    nm+=mingen(A); test(A)
print('structured n=4,5:',st,'minimal:',nm)
A=(1,2,4); print('A=(1,2,4), not minimal: uf',uf(A),' partition with minimal blocks',rhs(A),' without minimality',rhs(A,False))
