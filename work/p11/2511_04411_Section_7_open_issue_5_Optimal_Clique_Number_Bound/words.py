import itertools
from clique import mul,gen,cyc
n=7;I=tuple(range(7));c=cyc(7,I);s=cyc(7,(1,2),(3,6))
inv=lambda t:tuple(t.index(i) for i in range(len(t)))
mu=tuple(3*i%7 for i in range(7)); s2=mul(mu,mul(s,inv(mu)))
print('s2',s2)
def ev(w,g):
    r=I
    for a in w:r=mul(r,g[a])
    return r
def o5(x):
    y=x
    if x==I:return False
    for _ in range(4):y=mul(y,x)
    return y==I
mult=[tuple(k*i%7 for i in range(7)) for k in range(1,7)]
T=[(0,)+p for p in itertools.permutations(range(1,7))]
def cover(targets,gensof,goal,k,maxl):
    W=[w for l in range(1,maxl+1) for w in itertools.product(range(k),repeat=l)]
    hit=[]
    gs=[gensof(t) for t in targets]
    for w in W:
        hit.append({i for i,g in enumerate(gs) if goal(ev(w,g))})
    left=set(range(len(targets)));out=[]
    while left:
        b=max(range(len(W)),key=lambda j:(len(hit[j]&left),-len(W[j])))
        if not hit[b]&left: return out,len(left),[targets[i] for i in left][:10]
        out.append(W[b]);left-=hit[b]
    return out,0
if __name__=='__main__':
    r=cover([t for t in T if t not in mult],lambda t:(c,t),lambda x:o5(x) or x==s or x==s2,2,9)
    print('check1',len(r[0]),r)
    L=gen([c,s],7)
    # shortest words for 24 stabiliser elements
    d={I:()};fr=[I]
    while fr:
        nf=[]
        for x in fr:
            for a,g in enumerate((c,s)):
                y=mul(x,g)
                if y not in d:d[y]=d[x]+(a,);nf.append(y)
        fr=nf
    print('T24',[d[x] for x in d if x[0]==0])
    r=cover([t for t in T if t not in L],lambda t:(c,s,mul(t,mul(c,inv(t))),mul(t,mul(s,inv(t)))),o5,4,5)
    print('check2',len(r[0]),r)
