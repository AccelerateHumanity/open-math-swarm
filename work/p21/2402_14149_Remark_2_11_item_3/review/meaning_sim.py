"""Independent check of the model: simulate the block-counting process (2.3) of arXiv:2402.14149
directly from its rates (state (n, multiset of dormant labels)), start (2,0), stop at (1,0),
and compare the mean with (1+K)^2, K = int 1/l dmu."""
import random, math
random.seed(5)
def T(atoms):
    c=sum(w for _,w in atoms); n=2; m=[]; t=0.0
    while not (n==1 and not m):
        ra=n*c; rd=sum(m); rc=n*(n-1)/2; r=ra+rd+rc
        t+=random.expovariate(r); x=random.random()*r
        if x<rc: n-=1
        elif x<rc+ra:
            n-=1; m.append(random.choices([l for l,_ in atoms],[w for _,w in atoms])[0])
        else:
            i=random.choices(range(len(m)),m)[0]; m.pop(i); n+=1
    return t
# atoms are (label, mass)
for a in ([], [(1,1)], [(1,2)], [(1,.5),(3,1)], [(2,.5),(3,1)], [(.5,.3),(1,.4),(4,2)]):
    N=200000; s=[T(a) for _ in range(N)]; mu=sum(s)/N
    se=math.sqrt(sum((x-mu)**2 for x in s)/N/N)
    print(a, "sim %.4f +- %.4f"%(mu,se), "formula %.4f"%((1+sum(w/l for l,w in a))**2))
