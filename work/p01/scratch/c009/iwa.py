# arXiv 2609.25866 closing Conjecture (i),(ii): scan q satisfying (A1), |A(k1)|=2, compute A(k2) (GRH)
import cypari2, sys, time
pari=cypari2.Pari(); pari.default("nbthreads",1); pari.allocatemem(6*10**8)
lo,hi=int(sys.argv[1]),int(sys.argv[2])
def twopart(cyc):
    out=[]
    for c in cyc:
        c=int(c); e=1
        while c%2==0: c//=2; e*=2
        if e>1: out.append(e)
    return out
t0=time.time()
for q in pari.primes([lo,hi]):
    q=int(q)
    if q%16!=1 or pow(2,(q-1)//4,q)!=1: continue
    k1=pari(f"polcompositum(x^2-{q},x^2-2)[1]")
    b1=pari.bnfinit(pari.polredbest(k1),1)
    A1=twopart(b1.bnf_get_cyc())
    if A1!=[2]: continue
    k2=pari(f"polcompositum(x^2-{q},x^4-4*x^2+2)[1]")
    b2=pari.bnfinit(pari.polredbest(k2),1)
    A2=twopart(b2.bnf_get_cyc())
    o=1
    for e in A2:o*=e
    if len(A2)<2: continue
    flag = "" if (o in (8,16) and not(len(A2)==3 and o!=8)) else " <-- COUNTEREXAMPLE?"
    print(q,q%64,A2,o,flag,round(time.time()-t0),flush=True)
