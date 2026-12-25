# brute force: min over balanced f on {0,1}^n (n<=4) of E[(T_rho f)^alpha] vs dictator value
import itertools, numpy as np
for n in [2,3,4]:
    N=1<<n
    H=np.array([[bin(x^y).count('1') for y in range(N)] for x in range(N)])
    fs=[]
    for S in itertools.combinations(range(N),N//2):
        if 0 not in S: continue  # complement symmetry not valid for alpha!=1; keep all? use all
    fs=np.array([[1 if x in S else 0 for x in range(N)] for S in itertools.combinations(range(N),N//2)],dtype=float)
    worst=0
    for rho in np.linspace(0.05,0.99,24):
        p=(1-rho)/2; K=p**H*(1-p)**(n-H)
        Tf=fs@K.T
        for a in [0.5,0.55,0.6,0.7,0.8]:
            val=np.mean(Tf**a,axis=1); dic=(p**a+(1-p)**a)/2
            gap=val.min()-dic
            if gap< worst-1e-12: worst=gap; print(n,rho,a,gap)
    print("n",n,"min gap",worst)
