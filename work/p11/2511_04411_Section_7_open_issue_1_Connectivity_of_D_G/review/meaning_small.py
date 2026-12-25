"""D*(G) straight from Definition 1.2 (all subgroups, literal products), small permutation groups."""
from itertools import product
def compose(a,b): return tuple(a[i] for i in b)
def gen(gs,n):
    e=tuple(range(n)); S={e}; F=[e]
    while F:
        N=[]
        for x in F:
            for g in gs:
                y=compose(x,g)
                if y not in S: S.add(y); N.append(y)
        F=N
    return frozenset(S)
def dstar(gs,n):
    G=gen(gs,n); e=tuple(range(n))
    cyc={gen([g],n) for g in G}; subs=set(cyc); F=list(cyc); J={}
    def join(H,K):
        k=(H,K)
        if k not in J: J[k]=gen(list(H|K),n)
        return J[k]
    while F:
        H=F.pop()
        for C in cyc:
            if not C<=H:
                L=join(H,C)
                if L not in subs: subs.add(L); F.append(L)
    V=[H for H in subs if 1<len(H)<len(G)]
    maxl=[H for H in V if not any(H<K for K in V)]
    adj={H:[] for H in V}; E=0
    for i,H in enumerate(V):
        for K in V[:i]:
            if any(H<=M and K<=M for M in maxl): continue   # <H,K> != G
            if len({compose(h,k) for h in H for k in K})!=len(G):
                adj[H].append(K); adj[K].append(H); E+=1
    seen=set(); comps=0
    for H in V:
        if adj[H] and H not in seen:
            comps+=1; st=[H]; seen.add(H)
            while st:
                for y in adj[st.pop()]:
                    if y not in seen: seen.add(y); st.append(y)
    return len(G),len(V),sum(1 for H in V if adj[H]),E,comps
def cy(n,*cs):
    p=list(range(n))
    for c in cs:
        for a,b in zip(c,c[1:]+c[:1]): p[a]=b
    return tuple(p)
def direct(A,n,B,m): return [a+tuple(range(n,n+m)) for a in A]+[tuple(range(n))+tuple(n+i for i in b) for b in B],n+m
S3=([cy(3,(0,1)),cy(3,(0,1,2))],3); D4=([cy(4,(0,1,2,3)),cy(4,(0,2))],4)
C=lambda n:([cy(n,tuple(range(n)))],n)
T={'S3':S3,'A4':([cy(4,(0,1,2)),cy(4,(0,1),(2,3))],4),'S4':([cy(4,(0,1)),cy(4,(0,1,2,3))],4),
'A5':([cy(5,(0,1,2)),cy(5,(0,1,2,3,4))],5),'D5':([cy(5,(0,1,2,3,4)),cy(5,(1,4),(2,3))],5),
'S3xC5':direct(*S3,*C(5)),'S3xS3':direct(*S3,*S3),'S3xC2':direct(*S3,*C(2)),
'D4 (nilpotent)':D4,'C6 (nilpotent)':C(6)}
# all extraspecial 32: signed perm/Pauli matrices as permutations by regular rep
def pauli(minus):
    # elements (s,a,b,c,d): s sign, quadratic form decides squares
    q=lambda v:(v[0]*v[1]+v[2]*v[3]+(v[2]+v[3] if minus else 0))%2
    # cocycle f with f(v,v)=q(v)
    f=lambda v,w:(v[0]*w[1]+v[2]*w[3]+((v[2]*w[2]+v[3]*w[3]) if minus else 0))%2
    E=[x for x in product((0,1),repeat=5)]; ix={x:i for i,x in enumerate(E)}
    mul=lambda x,y:((x[0]+y[0]+f(x[1:],y[1:]))%2,)+tuple((a+b)%2 for a,b in zip(x[1:],y[1:]))
    return [tuple(ix[mul(g,x)] for x in E) for g in E],32
T['2^{1+4}_+ (nilpotent, order 32)']=pauli(False); T['2^{1+4}_- (nilpotent, order 32)']=pauli(True)
print('group: |G|, vertices of D, vertices of D*, edges, components of D*')
for k,(g,n) in T.items(): print(k,dstar(g,n),flush=True)
