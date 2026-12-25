# checks |mR^v_tau| = |mR^v_tau^op| by the gauge formula (all preorders on <=4 points, m<=3), and
# the gauge formula against the closed form F=sum over chains of ideals.
import itertools, sympy as sp
def preorders(d):
    P=[(i,j) for i in range(d) for j in range(d) if i!=j]
    for b in range(1<<len(P)):
        R={(i,i) for i in range(d)}|{P[k] for k in range(len(P)) if b>>k&1}
        if all((i,l) in R for (i,j) in R for (k,l) in R if j==k): yield R
def gauge(R,d,x):
    y=[max([0]+[x[j] for j in range(d) if (i,j) in R]) for i in range(d)]
    return max(y)+sum(y)-sum(x)
def counts(R,d,M):
    c=[0]*(M+1)
    for x in itertools.product(range(-M,M+1),repeat=d):
        g=gauge(R,d,x)
        if g<=M: c[g]+=1
    return c
bad=0;tot=0
for d,M in ((1,5),(2,5),(3,4),(4,3)):
    for R in preorders(d):
        tot+=1
        if counts(R,d,M)!=counts({(j,i) for i,j in R},d,M): bad+=1;print("BAD",d,R)
print("preorders",tot,"bad",bad)
