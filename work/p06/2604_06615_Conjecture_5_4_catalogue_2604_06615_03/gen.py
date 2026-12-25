# Assembles solution.lean: the explicit lists of semistandard hook fillings are generated here, the rest is in head.lean and tail.lean
import itertools
def ok(w,a,b):
    m=a+1+b
    return all((not(j<=a) or w[i]<=w[j]) and (not((i==0 or a<i) and a<j) or w[i]<w[j]) for i in range(m) for j in range(i+1,m))
out=[]
for a in range(3):
    for b in (1,2,3):
        L=[w for w in itertools.product(range(4),repeat=a+1+b) if ok(w,a,b)]
        out.append(f"/-- Words of the semistandard fillings of the hook `({a}|{b})` with entries in `Fin 4`. -/\ndef L{a}{b} : List (List (Fin 4)) :=\n  ["+",\n   ".join(", ".join(str(list(w)) for w in L[i:i+5]) for i in range(0,len(L),5))+"]\n\nlemma L%d%d_eq : (seqs 4 %d).filter (okB %d %d) = L%d%d := by decide +kernel\n"%(a,b,a+1+b,a,b,a,b))
d=__file__.rsplit('/',1)[0]
open(d+'/solution.lean','w').write(open(d+'/head.lean').read()+"\n"+"\n".join(out)+"\n"+open(d+'/tail.lean').read())
