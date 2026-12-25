import itertools,sys
sys.path.insert(0,'.')
from compute import indep_poly
from math import gcd
def brute(n):
    V=[x for x in range(1,n) if gcd(x,n)>1]
    cnt={}
    import networkx as nx
    # simple DFS
    res=[0]*(len(V)+1)
    def rec(i,chosen):
        res[len(chosen)]+=1
        for j in range(i,len(V)):
            if all((V[j]*c)%n for c in chosen):
                chosen.append(V[j]); rec(j+1,chosen); chosen.pop()
    rec(0,[])
    while len(res)>1 and res[-1]==0: res.pop()
    return res
for n in range(2,41):
    assert brute(n)==indep_poly(n),n
print("brute ok")
