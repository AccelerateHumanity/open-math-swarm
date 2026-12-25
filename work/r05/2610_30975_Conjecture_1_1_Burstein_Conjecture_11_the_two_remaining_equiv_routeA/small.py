from itertools import permutations,combinations
from collections import Counter
def pat(w):
    s=sorted(w); return tuple(s.index(x)+1 for x in w)
def av(n,p):
    k=len(p)
    return [q for q in permutations(range(1,n+1)) if not any(pat(c)==p for c in combinations(q,k))]
def dt(p): return frozenset(p[i] for i in range(len(p)-1) if p[i]>p[i+1])
def rlmax(p):
    o=[];m=0
    for x in reversed(p):
        if x>m:o.append(x);m=x
    return tuple(o)
def rlmin(p):
    o=[];m=99
    for x in reversed(p):
        if x<m:o.append(x);m=x
    return tuple(o)
def last(p): return p[-1]
def first(p): return p[0]
def lrmax(p):
    o=[];m=0
    for x in p:
        if x>m:o.append(x);m=x
    return tuple(o)
def lrmin(p):
    o=[];m=99
    for x in p:
        if x<m:o.append(x);m=x
    return tuple(o)
S={'none':lambda p:0,'rlmax':rlmax,'rlmin':rlmin,'last':last,'first':first,'lrmax':lrmax,'lrmin':lrmin,'nrlmax':lambda p:len(rlmax(p)),'nrlmin':lambda p:len(rlmin(p)),'posn':lambda p:p.index(len(p)),'pos1':lambda p:p.index(1)}
if __name__=='__main__':
  for a,b in(((2,3,1,4),(3,1,2,4)),((2,4,3,1),(3,2,4,1)),((2,4,3,1),(3,1,4,2)),((2,4,3,1),(4,1,3,2))):
    for n in range(4,8):
        A,B=av(n,a),av(n,b)
        print(a,b,n,len(A),{k:Counter((dt(p),f(p)) for p in A)==Counter((dt(p),f(p)) for p in B) for k,f in S.items()})
