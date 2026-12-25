# Random sanity check of the lower bound with exact sumset gaps, k = 2..5,
# and of the inequality  sum_T (d_j+g_j)/2 <= (1-2^-|T|)(D+G)  for every T.
import random, itertools
random.seed(1)
def gap(iv):
    iv=sorted(iv); hi=iv[0][1]; G=0.0
    for a,b in iv:
        G=max(G,a-hi); hi=max(hi,b)
    return G
worst=1e9; worstT=1e9; n=0
for k,N in ((2,60000),(3,40000),(4,15000),(5,5000)):
    for it in range(N):
        A=[];u=[];rs=[];D=0
        near=random.random()<.7
        c=[random.choice((random.random(),random.uniform(.6,1),0.,1.)) for _ in range(k)]
        c.sort(reverse=True)   # r ascending
        for j in range(k):
            r=(1-c[j])/(1+c[j])
            s=2**j*(random.uniform(.9,1.1) if near else random.uniform(.3,3))
            d=s*(1+r); g=c[j]*d; p=random.random() if random.random()<.5 else .5
            a=(d-g)*p
            A.append(((0,a),(a+g,d))); D+=d; u.append((d+g)/2); rs.append(r)
        G=gap([(sum(x[0] for x in t),sum(x[1] for x in t)) for t in itertools.product(*A)])
        S=sum(2**j*rs[j] for j in range(k))
        cand=max(0,(1-S)/(2**k-1+S))
        worst=min(worst,G/D-cand); n+=1
        for m in range(1,2**k):
            T=[j for j in range(k) if m>>j&1]
            worstT=min(worstT,((1-2.0**-len(T))*(D+G)-sum(u[j] for j in T))/(D+G))
print(n,"instances; min(c(sum)-candidate) =",worst,"; min slack of T-inequalities =",worstT)
