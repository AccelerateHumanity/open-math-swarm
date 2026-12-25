exec(open('canon.py').read().split("def sfrac")[0].replace("N=int(sys.argv[1]); M=int(sys.argv[2])",""))
from mpmath import mp,mpf,pi,sqrt
mp.dps=60
ks=[160+4*i for i in range(12)]
a=[mpf(Q(k))/mpf(8)**k for k in ks]
b=[mpf(Q(2*k))/mpf(8)**(2*k) for k in (20,40,80)]; print([mp.log(b[i]/b[i+1],2) for i in range(2)])
