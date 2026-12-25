"""Case (1,1): exact check of the identity for D = P(|R(2)|<=2) - P(|R1(1) u R2(1)|<=2) and of D>=0, random symmetric m."""
from fractions import Fraction as F
import random
from verify import compare
random.seed(5)
for it in range(1500):
    n=random.randint(2,5); B=random.choice([2,10,1000])
    c=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i,n): c[i][j]=c[j][i]=random.choice([0,1,random.randint(0,B)])
    if random.random()<.6: c[0][0]=random.randint(0,20*B)
    for i in range(1,n):
        if sum(c[i])==0: c[i][0]=c[0][i]=1
    if sum(c[0])==0: c[0][0]=1
    T=sum(map(sum,c)); m=[[F(v,T) for v in r] for r in c]; p=[sum(r) for r in m]
    l=[m[i][i] for i in range(n)]; o=[p[i]-l[i] for i in range(n)]; O=sum(o)
    D=sum(l[x]*o[x]*(1/p[x]-3)+l[x]*(O-o[x]) for x in range(n))+sum(m[x][y]**2*(1/p[x]-2) for x in range(n) for y in range(n) if x!=y)
    a,b=compare(c,(1,1),3); assert a-b==D and D>=0
    a,b=compare(c,(1,1),2); assert a>=b
    a,b=compare(c,(1,1,0),3); assert a>=b
print("identity and D>=0 hold in 1500 random exact cases")
