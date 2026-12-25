"""Exact check (no LP solver) that PP_{G,Q} = 23/3 for a 9-vertex graph."""
from fractions import Fraction as F
from itertools import combinations
E=["04","06","08","15","17","18","26","27","38","47","68"]
E=[(int(a),int(b)) for a,b in E]
assert len(set(E))==11 and all(a<b for a,b in E)
# graph6 decoding of H?`DBRQ
s="H?`DBRQ"; n=ord(s[0])-63
bits=[(ord(c)-63>>k)&1 for c in s[1:] for k in range(5,-1,-1)]
pairs=[(i,j) for j in range(1,n) for i in range(j)]
print("graph6 agrees:", sorted(p for p,b in zip(pairs,bits) if b)==sorted(E))
x=[F(v) for v in "1 2/3 1/3 1 2/3 1/3 1 1 1 1/3 1/3".split()]
assert all(v>=0 for v in x)
cnt=0
for k in range(2,10):
    for U in combinations(range(9),k):
        assert sum(v for (a,b),v in zip(E,x) if a in U and b in U)<=k-1, U
        cnt+=1
for v in range(9): assert sum(w for e,w in zip(E,x) if v in e)<=2
print("primal feasible,",cnt,"subset constraints; value",sum(x))
W={(0,4):F(1,3),(2,6):F(1,3),(3,8):F(1,3),(0,2,4,6,7):F(1,3),(1,5):F(2,3)}
w={0:F(1,3),1:F(1,3),6:F(1,3),7:F(2,3),8:F(2,3)}
for a,b in E:
    c=sum(t for U,t in W.items() if a in U and b in U)+w.get(a,0)+w.get(b,0)
    print((a,b),"dual coverage",c); assert c>=1
print("dual value",sum(t*(len(U)-1) for U,t in W.items())+2*sum(w.values()))
