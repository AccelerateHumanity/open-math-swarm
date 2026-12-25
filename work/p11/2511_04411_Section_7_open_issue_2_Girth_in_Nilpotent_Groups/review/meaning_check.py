# D(G) exactly as in Definition 1.2 of arXiv:2511.04411, by brute force on small p-groups.
from itertools import product
def gen(gens,mul,e):
    S={e};fr=[e]
    while fr:
        n=[]
        for a in fr:
            for g in gens:
                b=mul[a][g]
                if b not in S:S.add(b);n.append(b)
        fr=n
    return frozenset(S)
def analyse(name,els,op):
    ix={a:i for i,a in enumerate(els)};n=len(els)
    mul=[[ix[op(a,b)] for b in els] for a in els]
    e=next(i for i in range(n) if all(mul[i][j]==j for j in range(n)))
    subs={gen([g],mul,e) for g in range(n)};cyc=list(subs);fr=list(subs)
    while fr:
        new=[]
        for H in fr:
            for C in cyc:
                if not C<=H:
                    K=gen(H|C,mul,e)
                    if K not in subs:subs.add(K);new.append(K)
        fr=new
    V=[H for H in subs if 1<len(H)<n]
    adj=[set() for _ in V];m=0
    for i in range(len(V)):
        for j in range(i):
            H,K=V[i],V[j]
            if len(H)*len(K)//len(H&K)<n and len(gen(H|K,mul,e))==n:
                adj[i].add(j);adj[j].add(i);m+=1
    tri=any(adj[i]&adj[j] for i in range(len(V)) for j in adj[i])
    c4=any(len(adj[i]&adj[j])>1 for i in range(len(V)) for j in range(i))
    print(f"{name}: order {n}, vertices {len(V)}, edges {m}, girth",3 if tri else 4 if c4 else ">4" if m else "acyclic",flush=True)
def semi(a,b,k): # Z_a x| Z_b, generator acts by multiplication by k
    return list(product(range(a),range(b))),lambda x,y:((x[0]+pow(k,x[1],a)*y[0])%a,(x[1]+y[1])%b)
def heis(p):
    return list(product(range(p),repeat=3)),lambda x,y:((x[0]+y[0])%p,(x[1]+y[1])%p,(x[2]+y[2]+x[0]*y[1])%p)
def times(G,c):
    E,f=G;return [(a,i) for a in E for i in range(c)],lambda x,y:(f(x[0],y[0]),(x[1]+y[1])%c)
def wreath(p):
    return [(v,s) for v in product(range(p),repeat=p) for s in range(p)],lambda x,y:(tuple((x[0][i]+y[0][(i+x[1])%p])%p for i in range(p)),(x[1]+y[1])%p)
analyse("D8 (p=2 control)",*semi(4,2,3))
analyse("C9:C3 (powerful)",*semi(9,3,4))
analyse("C9:C9 (powerful)",*semi(9,9,4))
analyse("C3 x C9",*semi(9,3,1))
analyse("Heis(3)",*heis(3))
analyse("Heis(5)",*heis(5))
analyse("Heis(3) x C3",*times(heis(3),3))
analyse("Heis(3) x C9",*times(heis(3),9))
analyse("(C9:C3) x C3 (powerful)",*times(semi(9,3,4),3))
analyse("C3 wr C3",*wreath(3))
