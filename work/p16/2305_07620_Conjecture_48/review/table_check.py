# Count elements of the Lean predicates IsBasicCGF and IsUnimodal degree by degree, for comparison with the paper's data.
import sys
sys.path.insert(0,__file__.rsplit('/',1)[0])
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()): from meaning_check import phi,mul,tot
N=20
idx=sorted((tot(n),n) for n in range(2,2*N*N+1) if tot(n)<=N)
pm=[0]*(N+1);pl=[0]*(N+1);un=[0]*(N+1);lc=[0]*(N+1);bad=0
def unimodal(f):
    i=0
    while i+1<len(f) and f[i]<=f[i+1]: i+=1
    return all(f[j]>=f[j+1] for j in range(i,len(f)-1))
def rec(k,f,s):
    global bad
    d=len(f)-1; pm[d]+=1
    if min(f)>=0:
        pl[d]+=1
        if unimodal(f):
            un[d]+=1
            if min(f)>0 and all(f[i]**2>=f[i-1]*f[i+1] for i in range(1,d)): lc[d]+=1
            if d and not any(all(n%p for p in range(2,n)) for n in s): bad+=1
    for j in range(k,len(idx)):
        if d+idx[j][0]>N: break
        rec(j,mul(f,list(phi(idx[j][1]))),s+[idx[j][1]])
rec(0,[1],[])
print("products, n>=2:",pm);print("nonnegative   :",pl);print("unimodal      :",un);print("log-concave   :",lc)
print("unimodal, != 1, no prime index:",bad)
