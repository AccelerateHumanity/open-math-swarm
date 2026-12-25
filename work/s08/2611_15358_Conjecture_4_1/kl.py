import itertools, sys
sys.path.insert(0,'.')
from sc import *
def KL(d):
    n=2**(d+1)-1
    F=set()
    for x in range(n):
        for perm in itertools.permutations([2**i for i in range(d)]):
            v=[x]; 
            for s in perm: v.append((v[-1]+s)%n)
            F.add(tuple(sorted(v)))
    return n,sorted(F)
if __name__=="__main__":
    n,F=KL(3)
    byd=closure(F)
    print({d:len(byd[d]) for d in byd})
    for p in (2,3,1000003): print(p,betti(byd,p))
    # contraction of edge (0,k)
    for k in range(1,8):
        G=maximal([tuple(sorted(set(0 if v==k else v for v in f))) for f in F])
        b=closure(G)
        print(k,{d:len(b[d]) for d in b},betti(b,1000003),betti(b,2))
