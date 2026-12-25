# exact recount of |A+A|, |AA| for the first n y-smooth numbers against n^phi, and the paper's own n=32 example
import math
phi=(1+5**.5)/2
def smooth(y,N):
    P=[p for p in (2,3,5,7,11,13) if p<=y]; out=[]; k=0
    while len(out)<N:
        k+=1; m=k
        for p in P:
            while m%p==0: m//=p
        if m==1: out.append(k)
    return out
def sp(A): return len({a+b for a in A for b in A}),len({a*b for a in A for b in A})
for y in (7,11,13):
    S=smooth(y,200); bad=[n for n in range(2,200) if sum(sp(S[:n]))<n**phi]
    print(y,len(bad),bad[:8],bad[-3:])
S7=smooth(7,60); print(S7[-1],sp(S7),60**phi,60**323>740**200,223**2<5*100**2)
B=smooth(7,29)+[50,54,60]; print(len(set(B)),sp(B),math.log(sum(sp(B)),32))
print(sum(sp([1,2])),2**phi)
