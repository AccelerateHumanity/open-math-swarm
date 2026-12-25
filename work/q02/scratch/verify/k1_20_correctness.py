# Independent check: groups on (Z/p^2) x| (Z/p); (a,b)(c,d)=(a+c*(1+t p b), b+d); t=0 abelian, t=1 nonabelian
import itertools, functools, networkx as nx
def group(p,t):
    n=p*p
    els=[(a,b) for a in range(n) for b in range(p)]
    mul=lambda x,y:((x[0]+y[0]*(1+t*p*x[1]))%n,(x[1]+y[1])%p)
    return els,mul
def gen(S,mul):
    H={(0,0)}; fr=[(0,0)]
    while fr:
        nf=[]
        for h in fr:
            for s in S:
                z=mul(h,s)
                if z not in H: H.add(z); nf.append(z)
        fr=nf
    return frozenset(H)
def lat(p,t):
    els,mul=group(p,t)
    subs={gen([g],mul) for g in els}
    while True: # all joins, from generator sets
        new={gen(list(A|B),mul) for A,B in itertools.combinations(subs,2)}-subs
        if not new: break
        subs|=new
    inv={x:y for x in els for y in els if mul(x,y)==(0,0)} if p<=5 else {x:next(y for y in els if mul(x,y)==(0,0)) for x in els}
    gs=[(1,0),(0,1)]
    norm={H for H in subs if all(mul(mul(g,h),inv[g]) in H for g in gs for h in H)}
    return subs,norm
def abstract(p):
    E=['0','P','O','1']+[('a',i) for i in range(p)]+[('c',i) for i in range(p)]
    def le(x,y):
        if x==y or x=='0' or y=='1': return True
        if y=='O': return x=='P' or x[0]=='a'
        if x=='P': return y[0]=='c'
        return False
    return E,le
def dg(E,le):
    G=nx.DiGraph(); G.add_nodes_from(E); G.add_edges_from((x,y) for x in E for y in E if x!=y and le(x,y)); return G
for p in (3,5,7):
    for t in (0,1):
        S,N=lat(p,t); E,le=abstract(p)
        G1=dg(list(S),lambda x,y:x<=y); G2=dg(E,le)
        atoms=[H for H in S if len(H)==p]; co=[H for H in S if len(H)==p*p]
        phi=frozenset.intersection(*co)
        GM=nx.algorithms.isomorphism.DiGraphMatcher(G1,G2)
        nonn=S-N
        print(p,t,len(S),2*p+4,'iso',GM.is_isomorphic(),'nonnormal',len(nonn),'= atoms minus meet of coatoms:',nonn==set(atoms)-{phi})
# EF games: brute force
def ef(E1,l1,E2,l2,s1,s2,k):
    @functools.lru_cache(None)
    def win(a,b,k):
        x,y=a[-1],b[-1]
        for u,v in zip(a,b):
            if (u==x)!=(v==y) or l1(u,x)!=l2(v,y) or l1(x,u)!=l2(y,v): return False
        if k==0: return True
        return all(any(win(a+(x,),b+(y,),k-1) for y in E2) for x in E1) and all(any(win(a+(x,),b+(y,),k-1) for x in E1) for y in E2)
    return win(s1,s2,k)
A3,l=abstract(3)
for p,q in ((2,3),(3,5),(3,4)):
    E1,l1=abstract(p);E2,l2=abstract(q)
    print('EF single',p,q,[ (k,ef(E1,l1,E2,l2,(('a',0),),(('a',0),),k)) for k in range(1,p+(0 if p==3 else 1))])
def prod(p,q):
    E1,l1=abstract(p);E2,l2=abstract(q)
    return [(x,y) for x in E1 for y in E2],(lambda u,v:l1(u[0],v[0]) and l2(u[1],v[1]))
for p,q,k in ((3,5,2),(3,4,2)):
    E,le=prod(p,q); print('EF product',p,q,k,ef(E,le,E,le,((('a',0),'0'),),(('0',('a',0)),),k))
# automorphisms of product preserve each factor (p=2,3 abstract; via orbit of u under Aut): all automorphisms
E,le=prod(2,3); G=dg(E,le)
nonn={x for x in E if x[1][0]=='a'} # second factor nonabelian-type
cnt=0;ok=True;split=True
for m in nx.algorithms.isomorphism.DiGraphMatcher(G,G).isomorphisms_iter():
    cnt+=1; ok&=({m[x] for x in nonn}==nonn); split&= m[('1','0')]==('1','0')
print('Aut(L2xL3)',cnt,'expected',(2*2)*(6*6),ok,split)
