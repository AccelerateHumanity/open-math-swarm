# coefficient tables: which roots have no simple coefficient 1; H4/H3 folding pairs
import itertools
def simply_laced(edges,n):
    C=[[2 if i==j else 0 for j in range(n)] for i in range(n)]
    for a,b in edges: C[a][b]=C[b][a]=-1
    S={tuple(int(i==j) for j in range(n)) for i in range(n)}; todo=list(S)
    while todo:
        r=todo.pop()
        for i in range(n):
            p=sum(r[j]*C[j][i] for j in range(n)); q=list(r); q[i]-=p; q=tuple(q)
            if min(q)>=0 and q not in S: S.add(q); todo.append(q)
    return C,S
def E(n): return [(0,2),(2,3),(1,3)]+[(i,i+1) for i in range(3,n-1)]
def Dn(n): return [(i,i+1) for i in range(n-2)]+[(n-3,n-1)]
for name,e,n in [("A7",[(i,i+1) for i in range(6)],7),("D8",Dn(8),8),("E6",E(6),6),("E7",E(7),7),("E8",E(8),8)]:
    C,S=simply_laced(e,n); print(name,len(S),"roots without a coefficient 1:",[r for r in S if 1 not in r])
# foldings: simple reflection of H4 = product of two commuting simple reflections of E8 (pairs P)
def fold(C,S,P):
    n=len(C)
    def refl(r,x):
        p=sum(r[i]*C[i][j]*x[j] for i in range(n) for j in range(n)); return tuple(a-p*b for a,b in zip(x,r))
    unit=lambda i:tuple(int(i==j) for j in range(n))
    pairs={frozenset(unit(i) for i in o) for o in P}; todo=list(pairs)
    while todo:
        o=todo.pop()
        for g in P:
            q=[]
            for x in o:
                for i in g: x=refl(unit(i),x)
                q.append(x if max(x)>0 else tuple(-a for a in x))
            q=frozenset(q)
            if q not in pairs: pairs.add(q); todo.append(q)
    return pairs
def report(nm,C,S,P):
    pr=fold(C,S,P); cov=set().union(*pr); bad=[]
    for o in pr:
        vals=set(zip(*o)) if len(o)==2 else {(a,) for a in list(o)[0]}
        good=vals&{(1,1),(0,1),(1,0),(1,)}
        if not good: bad.append((sorted(o),sorted(vals)))
    print(nm,"reflections",len(pr),"roots covered",len(cov),"of",len(S),"bad:",len(bad))
    for b in bad: print("   ",b)
C,S=simply_laced(E(6),6); report("F4<E6",C,S,[(1,),(3,),(2,4),(0,5)])
# find H4 folding in E8: 4 commuting pairs, m=3,3,5
def order(C,P,a,b):
    n=len(C); 
    def ap(x):
        for i in list(P[a])+list(P[b]):
            p=sum(C[i][j]*x[j] for j in range(n)); x=list(x); x[i]-=p; x=tuple(x)
        return x
    I=[tuple(int(i==j) for j in range(n)) for i in range(n)]; X=I;k=0
    while True:
        X=[ap(x) for x in X];k+=1
        if X==I: return k
for nm,e,n,ms in [("H3<D6",Dn(6),6,[2,3,5]),("H4<E8",E(8),8,[2,2,2,3,3,5])]:
    C,S=simply_laced(e,n); done=False
    def match(l):
        if not l: yield []; return
        for b in l[1:]:
            if C[l[0]][b]==0:
                for m in match([x for x in l[1:] if x!=b]): yield [(l[0],b)]+m
    for P in match(list(range(n))):
        o=sorted(order(C,P,a,b) for a,b in itertools.combinations(range(n//2),2))
        if o==ms and len(fold(C,S,P))==len(S)//2: print(P); report(nm,C,S,P); break
