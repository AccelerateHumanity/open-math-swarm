# checks Lemma 2: W finite set of (k+1)-tuples, mu>=0; the recursive colouring has
# cost(sum of mu(upper) over monochromatic arcs upper->lower) <= (k+1)|W|^{1/(k+1)} mu(W)
import random, itertools
from collections import defaultdict
def colour(W,mu,D):
    k=len(next(iter(W)))-1 if W else 0
    if k==0 or not W: return {w:0 for w in W}
    a=defaultdict(int); b=defaultdict(float)
    for w in W: a[w[1:]]+=1; b[w[:-1]]+=mu[w]
    E1={e for e in a if a[e]>D}
    phi=colour(E1,{e:b[e] for e in E1},D)
    return {w:(phi[w[:-1]] if w[:-1] in E1 else 1-phi[w[1:]] if w[1:] in E1 else 0) for w in W}
def cost(W,mu,c):
    pre=defaultdict(list)
    for w in W: pre[w[:-1]].append(w)
    return sum(mu[y] for x in W for y in pre[x[1:]] if c[x]==c[y])
random.seed(1); worst=defaultdict(float); T=0
for _ in range(6000):
    k=random.randint(1,4); L=random.randint(2,9)
    allw=list(itertools.product(range(L),repeat=k+1)) if random.random()<.5 else list(itertools.combinations(range(L+k),k+1))
    W=set(random.sample(allw,random.randint(1,min(len(allw),400))))
    mu={w:random.choice([0,1,1,random.random()*20,random.expovariate(.1)]) for w in W}
    M=sum(mu.values())
    if M==0: continue
    D=len(W)**(1/(k+1)); r=cost(W,mu,colour(W,mu,D))/((k+1)*D*M)
    assert r<=1+1e-9; worst[k]=max(worst[k],r); T+=1
print(T,"instances ok; worst ratio to bound",dict(worst))
