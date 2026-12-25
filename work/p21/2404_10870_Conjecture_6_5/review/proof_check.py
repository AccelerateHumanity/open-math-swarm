"""Independent recheck: BFS word lengths in G and G/N, moment bound, exact speeds, ping-pong."""
from fractions import Fraction as Fr
from itertools import product
inv=lambda a:a^1            # letters 0,1 = x^{+-1}; 2,3 = y^{+-1}
def mul(g,a): return g[:-1] if g and g[-1]==inv(a) else g+(a,)
def pmul(u,v):
    for a in v: u=mul(u,a)
    return u
S=list(product(range(4),repeat=2))
def bfs(R):
    d={((),()):0}; fr=[((),())]
    for r in range(1,R+1):
        nx=[]
        for u,v in fr:
            for a,b in S:
                h=(mul(u,a),mul(v,b))
                if h not in d: d[h]=r; nx.append(h)
        fr=nx
    return d
R=4; d=bfs(R)
assert all(r==max(len(u),len(v)) for (u,v),r in d.items())
# ball must be everything of the group with max<=R
words=[()]; fr=[()]
for _ in range(R):
    fr=[w+(a,) for w in fr for a in range(4) if not w or w[-1]!=inv(a)]; words+=fr
cnt=sum((len(u)-len(v))%2==0 for u in words for v in words)
assert cnt==len(d); print("length = max on ball",R,len(d))
# exact second moments by the integer recursion (sums over 4^n words)
N=600; c=[1]
bad=0
E1=[]
for n in range(N+1):
    T=4**n; assert sum(c)==T
    m2=sum(Fr(2*k-n,2)**2*x for k,x in enumerate(c))/T
    if m2>n: bad+=1
    if n in(1,10,100,600):
        # independent coordinates => law of max
        F=0; e=0
        cum=0
        for k,x in enumerate(c):
            e+=k*((cum+x)**2-cum**2); cum+=x
        print(n,"E(D-n/2)^2/n=%.4f"%float(m2/n),"E|u|/n=%.4f"%float(Fr(sum(k*x for k,x in enumerate(c)),T*n)),
              "E max/n=%.4f"%float(Fr(e,T*T*n)))
    new=[0]*(n+2)
    for k,x in enumerate(c):
        if k==0: new[1]+=4*x
        else: new[k+1]+=3*x; new[k-1]+=x
    c=new
print("moment bound violations",bad)
# single-step inequality: 4(m-c)^2+4 - sum >= 0 for half-integers c>=0
for m in range(60):
    for t in range(120):
        q=Fr(t,2)
        s=4*(1-q-Fr(1,2))**2 if m==0 else 3*(m+1-q-Fr(1,2))**2+(m-1-q-Fr(1,2))**2
        diff=4*(m-q)**2+4-s
        assert diff==(3+4*q if m==0 else 1)
print("step ok: slack 1 for m>0, 3+4c at root")
# ping-pong: a^2 maps complement of W(a^-1) into W(a), on even words
for u in words:
    if len(u)%2==0:
        for a in range(4):
            if not(u and u[0]==inv(a)): assert pmul((a,a),u)[0]==a
print("pingpong ok")
