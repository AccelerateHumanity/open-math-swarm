# Independent check of the example, straight from the paper's definitions.
from itertools import combinations as C
from math import comb
def cx(fac): return {frozenset(s) for f in fac for r in range(1,len(f)+1) for s in C(sorted(f),r)}
def circuit(fac,m):
    """naive DFS for a sequence s1,e1,s2,...,sr,er,s1 with distinct s's and distinct e's"""
    faces={e:[frozenset(s) for s in C(sorted(e),m+1)] for e in fac}
    def go(start,cur,S,E):
        for e in fac:
            if e in E or cur not in faces[e]: continue
            for t in faces[e]:
                if t==cur: continue
                if t==start: return True
                if t not in S and go(start,t,S|{t},E|{e}): return True
        return False
    return any(go(s,s,{s},frozenset()) for e in fac for s in faces[e])
def istree(fac,m):
    """DFS over all orderings, attachment = full complex on m+1 vertices"""
    def att_ok(e,prev):
        A={x for x in cx([e]) if any(x<=p for p in prev)}
        if not A: return False
        U=frozenset().union(*A)
        return len(U)==m+1 and A==cx([U])
    seen=set()
    def go(used):
        if len(used)==len(fac): return True
        if used in seen: return False
        seen.add(used)
        return any(e not in used and (not used or att_ok(e,used)) and go(used|{e}) for e in fac)
    return go(frozenset())
def report(name,fac):
    fac=[frozenset(f) for f in fac]; n=len(fac[0])-1; K=cx(fac); p=len(frozenset().union(*fac))
    a=[sum(len(s)==k+1 for s in K) for k in range(n+1)]
    print(name,"n",n,"p",p,"alpha",a,"formula",[(p-n)*comb(n,k)+comb(n,k+1) for k in range(n+1)],
      "circuit m=0..n-1",[circuit(fac,m) for m in range(n)],"tree",istree(fac,n-1))
report("example",["xyap","xybp","xybq","xyqc","xabc","yabc","xuvw"])
report("path tree",["1234","2345","3456"])
report("star tree",["1234","1235","1236","2347"])
report("paper Fig 5",["124","123","235","456"])
report("paper Conj counterex",["123","256","345"])
report("boundary",["1234","1235","1245","1345","2345"])
