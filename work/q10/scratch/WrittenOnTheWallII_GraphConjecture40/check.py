# random connected bipartite graphs: checks the lemmas used in the write-up (sides A,B, B given as bitmasks over A)
import random,itertools,sys
from functools import lru_cache
random.seed(int(sys.argv[1])); N=int(sys.argv[2])
def acyclic(T,Y):
    par={}
    def f(x):
        while par.setdefault(x,x)!=x:x=par[x]
        return x
    for i,y in enumerate(Y):
        y&=T
        c=[f(j) for j in range(8) if y>>j&1]
        if len(set(c))<len(c):return False
        for u in c[1:]:par[f(u)]=f(c[0])
    return True
def forest(a,B):
    best=0
    for T in range(1<<a):
        # max |Y| with T+Y acyclic: graphic-like search over y in Lambda(T)
        t=bin(T).count('1'); L=[y&T for y in B if bin(y&T).count('1')>1]; free=len(B)-len(L)
        for r in range(len(L),-1,-1):
            if t+free+r<=best:break
            if any(acyclic(T,Y) for Y in itertools.combinations(L,r)):best=t+free+r;break
    return best
def ell(a,B):
    # max edges of a linear forest; DP over B, state = tuple(deg, component) on A
    st={(tuple([0]*a),tuple(range(a))):0}
    for y in B:
        ns=dict(st); nb=[i for i in range(a) if y>>i&1]
        for (d,c),v in st.items():
            for i in nb:
                if d[i]<2:
                    e=list(d);e[i]+=1;k=(tuple(e),c)
                    if ns.get(k,-1)<v+1:ns[k]=v+1
            for i,j in itertools.combinations(nb,2):
                if d[i]<2 and d[j]<2 and c[i]!=c[j]:
                    e=list(d);e[i]+=1;e[j]+=1
                    m,M=sorted((c[i],c[j]));k=(tuple(e),tuple(m if q==M else q for q in c))
                    if ns.get(k,-1)<v+2:ns[k]=v+2
        st=ns
    return max(st.values())
def conn(a,B):
    s=1;ch=True
    while ch:
        ch=False
        for y in B:
            if y&s and y|s!=s:s|=y;ch=True
    return s==(1<<a)-1
from collections import Counter
C=Counter();n=0
while n<N:
    a=random.randint(2,5);b=random.randint(a if random.random()<.8 else 1,7);q=random.choice([.3,.4,.5,.6,.7,.85])
    B=[sum((random.random()<q)<<i for i in range(a)) for _ in range(b)]
    if 0 in B or not conn(a,B):continue
    n+=1
    lam=lambda S:sum(bin(y&S).count('1')>1 for y in B)
    d={S:bin(S).count('1')-lam(S) for S in range(1<<a)}
    k=max(d.values());opt=[S for S in d if d[S]==k]
    f=forest(a,B);l=ell(a,B);tau=a+b-f
    assert f>=b+k
    if any(lam(S) for S in opt):assert f>=b+k+1
    assert l>=2*(a-k)
    if k==1 and not any(lam(S) for S in opt):assert l>=2*a-1
    assert l>=2*tau+1,(a,B)
    allbad=f==b+k and all(any(bin(y&S).count('1')==0 for S in opt) for y in B)
    C[(f-b-k, 'k1' if k==1 else 'k2+','undecided' if allbad and k>1 else 'covered', 'odd' if (l+a+b)%2 else 'even')]+=1
print(n,C)
