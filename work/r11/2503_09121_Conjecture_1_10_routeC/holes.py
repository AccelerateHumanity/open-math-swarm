# LP value Y*(A,B) for B=[0,n-1] and A = [0,L] minus holes, |A|>=n ; annealing over holes
import random, sys, time, math
from lp import Y
random.seed(int(sys.argv[1])); t0=time.time(); best=0
while time.time()-t0<float(sys.argv[2]):
    n=random.randint(10,int(sys.argv[3])); k=random.randint(1,6); extra=random.randint(0,3)
    L=n+k-1+extra  # |A| = n+extra
    H=set(random.sample(range(1,L),k)); cur=-1; T=0.05
    for it in range(150):
        H2=set(H)
        h=random.choice(list(H2)); H2.remove(h); H2.add(random.randrange(1,L))
        if len(H2)<k: continue
        A=[x for x in range(L+1) if x not in H2]
        v,_=Y(A,list(range(n)))
        if v>=cur or random.random()<math.exp((v-cur)/T):
            H,cur=H2,v
            if v>best+1e-9: best=v; print(round(v,5),n,L,sorted(H),flush=True)
        T*=0.97
