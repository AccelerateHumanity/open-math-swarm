"""Independent check of the counterexample and of the general construction in the write-up."""
from itertools import combinations, permutations
from math import comb, ceil
from fractions import Fraction
F=[frozenset(s) for s in "xyap xybp xybq xyqc xabc yabc xuvw".split()]
n=3; V=frozenset().union(*F); p=len(V)
lean=[{0,1,2,5},{0,1,3,5},{0,1,3,6},{0,1,6,4},{0,2,3,4},{1,2,3,4},{0,7,8,9}]
assert [set("xyabcpquvw".index(c) for c in f) for f in F]==lean
def skel(F,k): return {frozenset(c) for f in F for c in combinations(sorted(f),k+1)}
al=[len(skel(F,k)) for k in range(4)]
print("p",p,"alpha",al,"needed alpha_1",(p-n)*comb(n,1)+comb(n,2),"needed alpha_3",p-n)
assert len(set(F))==7 and al[1]==24 and al[3]==7
def circuit(F,m):
    """direct search from the definition: DFS over sequences s1,e1,s2,...,sr,er,s1"""
    S=[skel([f],m) for f in F]
    def dfs(start,cur,us,ue):
        for i,f in enumerate(F):
            if i in ue or cur not in S[i]: continue
            for s in S[i]:
                if s==cur: continue
                if s==start: return True
                if s not in us and dfs(start,s,us|{s},ue|{i}): return True
        return False
    return any(dfs(s,s,{s},frozenset()) for s in skel(F,m))
print("has (m,3)-circuit, m=0,1,2:",[circuit(F,m) for m in range(3)])
print("shared triangles:",[("".join(F[i]),"".join(F[j]),"".join(sorted(F[i]&F[j]))) for i,j in combinations(range(7),2) if len(F[i]&F[j])>=3])
def ok(o):
    for i in range(1,len(o)):
        A={frozenset(c) for j in range(i) for r in range(1,5) for c in combinations(sorted(o[i]&o[j]),r)}
        u=frozenset().union(*A) if A else frozenset()
        if len(u)!=3 or len(A)!=7: return False
    return True
print("tree orderings among 5040:",sum(ok(o) for o in permutations(F)))
# Lean lemma inter_eq (including b=c) and last_isolated
for a in range(7):
    for b in range(a):
        for c in range(a):
            if len(F[a]&F[b])>=3 and len(F[a]&F[c])>=3: assert F[a]&F[b]==F[a]&F[c] and len(F[a]&F[b])==3
assert all(len(F[6]&F[i])<3 for i in range(6))
# general construction, k<m<=n-1
def build(n,k,q):
    C,B,Q=comb(n,k),comb(n,k+1),q**(k+1)
    for j in range(0,q**(k+2)):
        t0=Q+j*B; M=j*C+1-Q; T=t0-(n+1)*q+n
        if t0>q**(k+2): return None
        if M>=0 and (n-k)*M<=T<=n*M: break
    fac=[]
    for N in range(t0):
        co=[];x=N
        for _ in range(k+2): co.append(x%q); x//=q   # leading coefficient changes slowest
        fac.append(frozenset(i*q+sum(c*pow(i,e,q) for e,c in enumerate(co))%q for i in range(n+1)))
    nv=(n+1)*q; base=sorted(fac[0]); rest=T-(n-k)*M
    for _ in range(M):
        e=min(k,rest); rest-=e; s=k-e
        fac.append(frozenset(base[:s])|frozenset(range(nv,nv+n+1-s))); nv+=n+1-s
    assert rest==0
    return fac,nv,t0,M
for n,k,q in [(3,1,5),(3,1,7),(4,1,5),(4,2,5),(5,1,7),(5,2,7),(5,3,7)]:
    r=build(n,k,q)
    if r is None: print(n,k,q,"no parameters"); continue
    fac,nv,t0,M=r
    vs=frozenset().union(*fac); assert len(vs)==nv
    assert len(set(fac))==len(fac)==nv-n
    a=len(skel(fac,k)); assert a==(nv-n)*comb(n,k)+comb(n,k+1)
    seen=len(skel(fac,k+1)); assert seen==len(fac)*comb(n+1,k+2)  # no two facets share k+2 vertices
    print("n,k,q",n,k,q,"p",nv,"facets",len(fac),"t0,M",t0,M,"alpha_k",a,"OK")
