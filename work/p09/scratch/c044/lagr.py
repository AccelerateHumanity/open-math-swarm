# exact test of Conjecture 5.1 of arXiv 2609.32450 (all pairs with denominators <= Q)
import sys
from math import gcd
Q=int(sys.argv[1]); AM=int(sys.argv[2])
R=[(0,1),(1,1)]+[(p,q) for q in range(2,Q+1) for p in range(1,q) if gcd(p,q)==1]
def typ(x,y):
    (p,q),(r,s)=x,y
    if x==(0,1) and y==(1,1): return 2
    for n in range(1,min(q,s)):
        if n*p//q<n*r//s: return 1
    return 2 if q<s else 3
def lag(x,a,b):
    p,q=x; w=[]
    for n in range(1,q+1): w+=[[a,b][n*p//q-(n-1)*p//q]]*2
    A,B,C,D=1,0,0,1
    for c in w: A,B,C,D=A*c+B,A,C*c+D,C
    t=A+D; best=C
    for c in w: # conjugate by (c 1;1 0)^-1 = (0 1;1 -c)
        A1,B1,C1,D1=C,D,A-c*C,B-c*D
        A,B,C,D=A1*c+B1,A1,C1*c+D1,C1
        best=min(best,C)
    assert A+D==t
    return (t*t-4,best*best)
R.sort(key=lambda z:z[0]/z[1])
T=[(i,j,typ(R[i],R[j])) for i in range(len(R)) for j in range(i+1,len(R))]
for a in range(1,AM+1):
  for b in sorted(set(list(range(a+1,min(a*a+9,a+12)))+list(range(max(a+1,a*a-3),a*a+9))+[a*a+30,3*a*a+50])):
    L=[lag(x,a,b) for x in R]; bad=[0]*4; ex={}
    low=b<a*a+2
    for i,j,t in T:
        u=L[i][0]*L[j][1]-L[j][0]*L[i][1]   # >0 iff L(x)>L(y)
        if low and a==1 and t!=2: continue
        want = -1 if t==2 or (t==1 and low) else 1
        if u*want<=0:
            bad[t]+=1
            k=R[i][1]+R[j][1]
            if t not in ex or k<ex[t][0]: ex[t]=(k,R[i],R[j],u==0)
    print(a,b,'low' if low else 'high',bad[1:],ex,flush=True)
