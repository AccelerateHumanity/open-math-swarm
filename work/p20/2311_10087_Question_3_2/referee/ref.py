# Independent referee checks (own code)
import random, math
from collections import Counter
from math import comb
random.seed(20261)
# Lemma 1, exact: best constant sup_g E g(b+B)*w/M_w(g) >= w*max pmf; also cell-sum product and indicator-type g
for K in [1,2,3,4,5,9,10,16,17,30,64,65]:
    G=math.isqrt(K-1)+1; w=G**3
    f=[comb(K,i)/2**K for i in range(K+1)]
    assert max(f)<=1/math.sqrt(K)+1e-12 and G<=2*math.sqrt(K)
    beta=sum(max(f[c:c+G]) for c in range(0,K+1,G))
    worst=max(sum(max([f[i] for i in range(max(0,c),min(K+1,c+G))],default=0) for c in range(-o,K+1,G)) for o in range(G))
    d=Counter()
    for i in range(K+1):
        for j in range(K+1):
            for k in range(K+1): d[i+G*j+G*G*k]+=f[i]*f[j]*f[k]
    mx=max(d.values())*w
    # g periodic mod w with one point per period: M_w=1
    per=Counter()
    for s,q in d.items(): per[s%w]+=q
    print("K",K,"G",G,"G*sum beta",round(worst*G,3),"w*maxpmf",round(mx,3),"w*periodic",round(max(per.values())*w,3))
    assert worst*G<=7 and max(per.values())*w<=343
def stats(n,p):
    A=[i for i in range(1,n+1) if random.random()<p]
    P=[0]
    for a in A:P.append(P[-1]+a)
    PP=dict(zip(A,P[1:]))
    A1=[a for a in A if n/8<a<=n/4]; A2=[a for a in A if n/2<a<=n]
    rho=Counter(PP[y]-PP[x] for i,x in enumerate(A1) for y in A1[i+1:])
    X=sum(rho.get(PP[y]-PP[x],0) for i,x in enumerate(A2) for y in A2[i+1:])
    F=Counter(PP[v]-PP[u] for u in A1 for v in A2)
    assert sum(c*c for c in F.values())==len(A1)*len(A2)+2*X
    for s,c in rho.items(): assert c<=4*s/n+1
    top=max(rho,default=0); pre=[0]*(top+2)
    for s in range(top+1): pre[s+1]=pre[s]+rho.get(s,0)
    r=0
    for w in (n,2*n,5*n):
        for t in range(w,top+1,max(1,n//7)):
            r=max(r,(pre[min(top+1,t+w)]-pre[t])/w)
    assert r<=16
    S=len({P[j]-P[i] for i in range(len(P)) for j in range(i+1,len(P))})
    return X/n**2, r, max(rho.values(),default=0), S/n**2, len(F)/n**2
for p in (.05,.2,.5,.8,.95):
    for n in (500,1000,2000,4000):
        R=[stats(n,p) for _ in range(5 if n<4000 else 3)]
        print("p",p,"n",n,"max X/n2 %.5f window %.3f maxrho %d  min S/n2 %.5f min F %.5f"%(max(r[0] for r in R),max(r[1] for r in R),max(r[2] for r in R),min(r[3] for r in R),min(r[4] for r in R)))
