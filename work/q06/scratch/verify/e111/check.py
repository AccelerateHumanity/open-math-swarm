# independent check: (1) counting lemma via own recursive colouring, sweep of D; (2) graph-level bound on
# random finite graphs with properties (a),(b),(c)
import random, collections
random.seed(111)
def colour(U,mu,D):
    k=len(next(iter(U)))-1 if U else 0
    if k==0 or not U: return {u:random.randint(0,1) for u in U}
    a=collections.Counter(w[1:] for w in U); b=collections.defaultdict(float)
    for u in U: b[u[:-1]]+=mu[u]
    E={e for e in a if a[e]>D}
    phi=colour(E,{e:b[e] for e in E},D)
    return {w: phi[w[:-1]] if w[:-1] in E else (1-phi[w[1:]] if w[1:] in E else 0) for w in U}
def cost(U,mu,c):
    k=len(next(iter(U)))-1; by=collections.defaultdict(list)
    for w in U: by[w[1:]].append(w)
    return sum(mu[u] for u in U for w in by[u[:-1]] if c[u]==c[w])
worst=0;cnt=0
for _ in range(20000):
    k=random.randint(0,5); m=random.randint(2,9 if k<3 else 5)
    inc=random.random()<.5
    if inc: m=max(m,k+2)+random.randint(0,4)
    n=random.randint(1,300); U=set()
    hub=[random.randrange(m) for _ in range(k+1)]
    for _ in range(n):
        if inc: U.add(tuple(sorted(random.sample(range(m),k+1))))
        else: U.add(tuple(h if random.random()<.3 else random.randrange(m) for h in hub))
    mu={u:random.choice([0,1,random.random()*20]) for u in U}
    N=len(U);M=sum(mu.values())
    for D in (N**(1/(k+1)),random.uniform(.2,6)):
        b=k*D*M+N/D**k*M; x=cost(U,mu,colour(U,mu,D)); cnt+=1
        assert x<=b+1e-6,(k,N,M,D,x,b)
        if M: worst=max(worst,x/b)
print("lemma ok",cnt,"worst ratio",worst)
# (2) sequences truncated to length T with increasing entries; down-arcs of index i chosen greedily/random
worst=0;cnt=0
for _ in range(3000):
    m=random.randint(6,12);T=random.randint(4,6);n=random.randint(5,200)
    if T>m: continue
    V=[tuple(sorted(random.sample(range(m),T))) for _ in range(n)]
    arcs=[]
    for v,y in enumerate(V):
        used=set()
        for i in range(T-1):
            C=[x for x in range(n) if V[x][1:i+2]==y[:i+1] and V[x][0] not in used]
            if C: x=random.choice(C); used.add(V[x][0]); arcs.append((v,x,i))
    for k in range(1,T):
        t=[y[:k+1] for y in V]; mu=collections.Counter(t);U=set(t)
        c=colour(U,mu,n**(1/(k+1)))
        rem=sum(1 for v,x,i in arcs if i<=k-2 or c[t[v]]==c[t[x]])
        B=(k-1)*n+(k+1)*n**(1+1/(k+1)); cnt+=1
        assert rem<=B+1e-6; worst=max(worst,rem/B)
print("graph ok",cnt,"worst ratio",worst)
