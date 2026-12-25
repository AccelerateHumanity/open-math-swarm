"""Independent recheck, standard library only: k=3,n=6 (all graphs), k=1,2 small n, and the general construction."""
from itertools import combinations
def matchings(vs):
    if not vs: yield (); return
    a=vs[0]
    for b in vs[1:]:
        for r in matchings([v for v in vs if v not in (a,b)]): yield ((a,b),)+r
def kind(e,f):
    (a,b),(c,d)=sorted((e,f))
    return 'S' if b<c else ('N' if d<b else 'C')
def fam(k,n):
    N,C,X=[],[],[]
    for S in combinations(range(1,n+1),2*k):
        for M in matchings(list(S)):
            t={kind(e,f) for e,f in combinations(M,2)}
            if t<={'N'}: N.append(M)
            if t<={'C'}: C.append(M)
            if 'S' not in t: X.append(M)
    return N,C,X
def ex(n,F):
    """max edges avoiding F = C(n,2) - minimum hitting set, by iterative deepening"""
    F=[frozenset(M) for M in F]
    def hit(rem,b):
        if not rem: return True
        if b==0: return False
        return any(hit([M for M in rem if e not in M],b-1) for e in rem[0])
    b=0
    while not hit(F,b): b+=1
    return n*(n-1)//2-b
N,C,X=fam(3,6)
print('nested',N,'crossing',C,'all 3-matchings',len(list(matchings([1,2,3,4,5,6]))),'non-separated',X)
print('L(6,3)',ex(6,N+C),'R(6,3)',ex(6,X))
E6=list(combinations(range(1,7),2)); ix={e:1<<i for i,e in enumerate(E6)}
def brute(F):
    ms=[sum(ix[e] for e in M) for M in F]
    return max(bin(g).count('1') for g in range(1<<15) if all(g&m!=m for m in ms))
print('brute over 2^15 graphs: L',brute(N+C),'R',brute(X))
for k,n in [(1,2),(1,3),(2,4),(2,5),(2,6)]:
    N,C,X=fam(k,n); print('k,n',k,n,'families equal',set(N+C)==set(X),ex(n,N+C),ex(n,X))
# general construction, own longest-nested / longest-crossing routines
def longest(E,typ):
    # every pairwise nested (crossing) set is a chain in the order below, which is transitive for nested
    if typ=='N':
        best={}
        for (a,b) in sorted(E,key=lambda e:e[1]-e[0]):
            best[(a,b)]=1+max((v for (c,d),v in best.items() if a<c and d<b),default=0)
        return max(best.values())
    m=0
    for (a,b) in E: # leftmost edge (a,b): others (c,d), a<c<b<d, ends increasing (LIS on (c,d))
        L=[e for e in E if a<e[0]<b<e[1]]; L.sort(); bt={}
        for c,d in L: bt[(c,d)]=1+max((v for (p,q),v in bt.items() if p<c and q<d),default=0)
        m=max(m,1+max(bt.values(),default=0))
    return m
bad=0;cnt=0
for k in range(3,8):
    for n in range(2*k,2*k+7):
        m=(k-1)//2
        E=[(x,y) for x,y in combinations(range(1,n+1),2) if x<=m or y>n-m or y-x<=k-1 or (k%2==0 and y-x==k and (x-m)%2)]
        L=2*(k-1)*n-(k-1)*(2*k-1) if k%2 else (2*k-3)*n+(n+1)//2-2*(k-1)**2
        cnt+=1
        if len(E)!=L or longest(E,'N')>=k or longest(E,'C')>=k: bad+=1; print('BAD',k,n,len(E),L,longest(E,'N'),longest(E,'C'))
print('construction cases',cnt,'bad',bad)
# small cases straight from the definitions (enumerated matchings), beyond n=6
def table1(n,k):
    r=(n+1)%k; return (3*(k-1)*n-(2*k-1-r)*(k-1+r))//2
for k,n in [(3,7),(3,8),(4,8)]:
    N,C,X=fam(k,n); m=(k-1)//2
    E={(x,y) for x,y in combinations(range(1,n+1),2) if x<=m or y>n-m or y-x<=k-1 or (k%2==0 and y-x==k and (x-m)%2)}
    print('k,n',k,n,'L',ex(n,N+C),'construction',len(E),'avoids',not any(set(M)<=E for M in N+C),'R',ex(n,X),'Table 1',table1(n,k))
# at n=2k: k edge-disjoint non-separated matchings, each edge from [k] to its complement
print('n=2k packing ok',all(len({(i,k+1+(i+j)%k) for j in range(k) for i in range(1,k+1)})==k*k for k in range(3,30)))
# Lean detail: the finite check covers every fixed-point-free involution of 6 points; the two permutations used in `upper`
for p in ([3,4,5,0,1,2],[4,5,3,2,0,1]):
    print(p,all(p[p[i]]==i!=p[i] for i in range(6)),sorted({(min(i,p[i])+1,max(i,p[i])+1) for i in range(6)}))
