import math,sys
try:
    import gmpy2; P=lambda d,s: gmpy2.mpz(d)**s
except: P=lambda d,s: d**s
sys.set_int_max_str_digits(0)
hits=[];minratio=[]
for d in range(1,int(sys.argv[1])):
    if d==1: hits.append(1); continue
    lo=max(1,int((d-1)/math.log10(d))-2); hi=int(d/math.log10(d))+2
    for s in range(lo,hi+1):
        if s>9*d: break
        n=P(d,s); t=str(n)
        if len(t)!=d: continue
        ds=sum(map(int,t))
        if ds==s: hits.append(int(n)); print("HIT",d,s,flush=True)
        if d>50: minratio.append((ds/s,d))
print(hits); print(min(minratio) if minratio else None)
