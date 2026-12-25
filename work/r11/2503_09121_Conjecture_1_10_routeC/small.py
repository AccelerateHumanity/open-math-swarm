import random, sys, time
from ilp import best
random.seed(int(sys.argv[1])); t0=time.time(); seen=set(); found={}
while time.time()-t0<float(sys.argv[2]):
    n=random.randint(6,int(sys.argv[3])); k=random.randint(1,6); extra=random.randint(0,2)
    L=n+k-1+extra
    H=tuple(sorted(random.sample(range(1,L),k)))
    if (n,L,H) in seen: continue
    seen.add((n,L,H))
    A=[x for x in range(L+1) if x not in H]; B=list(range(n))
    T,F=best(A,B,3)
    if T-len(F) < len(A)+n-1-7:
        if n not in found or L<found[n][0]: found[n]=(L,H); print(n,L,H,len(A),T-len(F),flush=True)
