# Direct check of the definitions on small arrays (triple / quad, both orientations).
from itertools import combinations
def quad(A):
    R=[set(x) for x in A]; C=[set(x) for x in zip(*A)]
    one=lambda s: len(s)<=1
    tri=(all(len(set(x))==len(x) for x in list(A)+list(zip(*A)))
      and one({sum(x in q for q in R) for x in set().union(*R)})
      and one({len(p&q) for p in R for q in C})
      and one({len(p&q) for p,q in combinations(R,2)}) and one({len(p&q) for p,q in combinations(C,2)}))
    return tri, tri and one({len(p&q&k) for p,q in combinations(R,2) for k in C})
T=lambda A:[list(x) for x in zip(*A)]
fig1=T([[5,3,4,6],[7,8,3,9],[6,7,10,1],[8,5,2,10],[11,2,7,4],[9,1,5,11],[4,12,1,8],[12,6,9,2],[10,11,12,3]])
youden=[[(d+i)%7 for i in range(7)] for d in (1,2,4)]
latin=[[(i+j)%5 for j in range(5)] for i in range(5)]
distinct=[[4*i+j for j in range(4)] for i in range(3)]
for n,A in dict(fig1_4x9_12=fig1,youden_3x7=youden,latin5=latin,distinct_3x4=distinct).items():
    print(n,"(triple,quad):",quad(A),"transpose:",quad(T(A)))
