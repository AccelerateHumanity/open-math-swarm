# Independent check: MIQP-free. Inner min via exact KKT-free method: SLSQP/LP multistart + exact finite-graph brute force.
import itertools, random, time
from fractions import Fraction as Fr
import numpy as np
print("const", Fr(425,6498)-Fr(1,18)==Fr(64,6498), 4*Fr(64,6498)==Fr(128,3249), 2*Fr(128,3249)==Fr(16,57)**2, Fr(25,57)*Fr(17,57)==Fr(425,3249))
# 1. exact finite check of the identity/inequality and the final bound, over all balanced A, random K4-free graphs
rng=random.Random(5); bad=0; tot=0; minratioB=0
for t in range(300):
    n=rng.randint(5,11); a=[0]*n; E=list(itertools.combinations(range(n),2)); rng.shuffle(E); m=rng.randint(3,len(E))
    for u,v in E[:m]:
        c=a[u]&a[v]
        if not any((c>>i&1) and (a[i]&c) for i in range(n)): a[u]|=1<<v; a[v]|=1<<u
    d=[bin(x).count('1') for x in a]; S=min(sum(abs(x-c) for x in d) for c in d); bs=10**9
    for k in {n//2,n-n//2}:
        for A in itertools.combinations(range(n),k):
            M=sum(1<<i for i in A); eA=sum(bin(a[i]&M).count('1') for i in A)//2
            eB=sum(bin(a[i]&~M).count('1') for i in range(n) if not M>>i&1)//2
            tot+=1; bad+= 2*abs(eA-eB)>S+n; bs=min(bs,eA+eB)
            bad+= 4*max(eA,eB)>2*(eA+eB)+S+n
    minratioB=max(minratioB,bs/n**2)
print("random graphs: checks",tot,"violations",bad,"max min-sum/n^2",minratioB)
# 2. weighted patterns: inner minimum by bisection-free local search (projected pair moves w/ both sides), own code
def inner(P,w,starts,rg):
    k=len(w); X=np.empty((starts,k)); r=rg.random((starts,k))
    for s in range(starts):
        left=.5
        for i in np.argsort(r[s]): X[s,i]=min(w[i],left); left-=X[s,i]
    best=9; bestsum=9
    for x in X:
        for mode in (0,1):
            y=x.copy()
            def val(z):
                a=z@P@z/2; b=(w-z)@P@(w-z)/2
                return max(a,b) if mode==0 else a+b
            cur=val(y)
            for _ in range(40):
                imp=False
                for i in range(k):
                    for j in range(k):
                        h=min(w[i]-y[i],y[j])
                        if i==j or h<1e-12: continue
                        gi=P[i]-P[j]; z=w-y
                        # a(t)=a0+A1 t - p t^2 ; b(t)=b0-B1 t - p t^2
                        a0=y@P@y/2;b0=z@P@z/2;A1=gi@y;B1=gi@z
                        ts=[h]
                        if mode==0 and abs(A1+B1)>1e-14:
                            t=(b0-a0)/(A1+B1)
                            if 0<t<h: ts.append(t)
                        for t in ts:
                            aa=a0+A1*t-P[i,j]*t*t; bb=b0-B1*t-P[i,j]*t*t
                            v=max(aa,bb) if mode==0 else aa+bb
                            if v<cur-1e-12: cur=v;bt=t;imp=True;y[i]+=t;y[j]-=t;break
                if not imp: break
            if mode==0: best=min(best,cur)
            else: bestsum=min(bestsum,cur)
    return best,bestsum
rg=np.random.default_rng(1)
P=np.zeros((6,6));
for i in range(5): P[i,(i+1)%5]=P[(i+1)%5,i]=P[i,5]=P[5,i]=1
w=np.array([5]*5+[32])/57
v,s=inner(P,w,300,rg); print("example max",v,"target",425/6498,"min sum",s,"1/9",1/9)
# fine grid exact check of the example: x_i in multiples of 1/(57*4)
g=4; best=9; W=57*g; H2=W  # work in units 1/(2W)
u=2 # units half-steps
cap=5*g*u; tot2=57*g*u; half=tot2//2
import numpy as np
R=np.arange(0,cap+1,2)
G=np.array(np.meshgrid(R,R,R,R,R,indexing='ij')).reshape(5,-1)
I=half-G.sum(0); ok=(I>=0)&(I<=32*g*u); G=G[:,ok]; I=I[ok]
f=lambda X,J: sum(X[i]*X[(i+1)%5] for i in range(5))+J*X.sum(0)
m=np.maximum(f(G,I),f(cap-G,32*g*u-I)).min()
print("grid min",m/tot2**2, "points",G.shape[1])
# 3. independent random search
def rand(k):
    a=np.zeros((k,k)); E=list(itertools.combinations(range(k),2)); rg.shuffle(E)
    for u,v in E:
        c=[i for i in range(k) if a[u,i] and a[v,i]]
        if not any(a[i,j] for i in c for j in c): a[u,v]=a[v,u]=1
    return a
t0=time.time(); top=[];runs=0; ms=0;viol=0
while time.time()-t0<780:
    k=int(rg.integers(5,10)); P=rand(k); w=rg.dirichlet(np.ones(k)*3); f,s=inner(P,w,6,rg); sg=.3
    for it in range(120):
        q=w*np.exp(sg*rg.normal(size=k)*(rg.random(k)<.5)); q/=q.sum(); h,s=inner(P,q,6,rg)
        if h>f:
            h,s=inner(P,q,30,rg)
        if h>f: f=h;w=q
        elif it%20==19: sg*=.6
    f,s=inner(P,w,200,rg); d=P@w; S=min((w*abs(d-c)).sum() for c in d)
    ms=max(ms,s); viol+= f> s/2+S/4+1e-9; runs+=1; top.append((f,k,S)); 
top.sort(reverse=True); print("runs",runs,"top",top[:5],"max of min-sum",ms,"viol of bound",viol)
