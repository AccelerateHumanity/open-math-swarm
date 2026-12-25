import sys,time
from math import gcd
from sympy import factorint, isprime
def run(limit_n, verbose=True):
    k,a=3,20  # a(3)=20
    zeros=[]; phases=0; t=time.time()
    while k<limit_n:
        if a==0:
            zeros.append(k)
            p=7*k+6; ok=isprime(p)
            if verbose: print("zero n=",k,"7n+6=",p,"prime" if ok else "COMPOSITE", "phases",phases, round(time.time()-t,1),flush=True)
            if not ok: return zeros
            a=p; k+=1; continue
        C=7*a+7*k+6
        ps=factorint(C)
        x=max((a//q)*q for q in ps)
        k+= a-x; a=x
        if a==0: continue
        g=gcd(a,7*k+6); a=a-g; k+=1; phases+=1
    return zeros
if __name__=="__main__":
    run(int(float(sys.argv[1])))
