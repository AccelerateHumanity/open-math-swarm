# exact root tables over Z[phi]; prints n N, then s_i as signed images of positive roots, then all reflections
import sys
from functools import lru_cache
T,n=sys.argv[1],int(sys.argv[2])
add=lambda x,y:(x[0]+y[0],x[1]+y[1])
mul=lambda x,y:(x[0]*y[0]+x[1]*y[1],x[0]*y[1]+x[1]*y[0]+x[1]*y[1])
def sign(x):
    a,b=2*x[0]+x[1],x[1]      # (a+b*sqrt5)/2
    if a==b==0:return 0
    if a>=0 and b>=0:return 1
    if a<=0 and b<=0:return -1
    return (1 if a>0 else -1) if a*a>5*b*b else (1 if b>0 else -1)
Z=(0,0);O=(1,0)
c=[[Z]*n for _ in range(n)]   # c[i][j]: s_i(a_j)=a_j+c[i][j]a_i
def e(i,j,x,y):c[i][j]=x;c[j][i]=y
for i in range(n-1):
    if not(T=='D' and i==n-2):e(i,i+1,O,O)
if T=='D':e(n-3,n-1,O,O)
if T=='B':e(0,1,(2,0),O)
if T=='F':e(1,2,(2,0),O)
if T=='H':e(0,1,(0,1),(0,1))
def refl(i,v):
    s=(-v[i][0],-v[i][1])
    for j in range(n):
        if j!=i:s=add(s,mul(c[i][j],v[j]))
    return v[:i]+(s,)+v[i+1:]
R=[tuple(O if j==i else Z for j in range(n)) for i in range(n)]
ix={r:i for i,r in enumerate(R)};par=[None]*n;q=0
def pos(v):
    s={sign(x) for x in v}-{0};assert len(s)==1;return s=={1}
neg=lambda v:tuple((-a,-b) for a,b in v)
while q<len(R):
    for i in range(n):
        w=refl(i,R[q])
        if pos(w) and w not in ix:ix[w]=len(R);R.append(w);par.append((i,q))
    q+=1
N=len(R)
def img(i,r):
    w=refl(i,R[r]);return ix[w]+1 if w in ix else -(ix[neg(w)]+1)
S=[[img(i,r) for r in range(N)] for i in range(n)]
comp=lambda p,q:[p[x-1] if x>0 else -p[-x-1] for x in q]
t=[]
for r in range(N):
    if r<n:t.append(S[r])
    else:
        i,q=par[r];t.append(comp(S[i],comp(t[q],S[i])))
    assert t[r][r]==-(r+1) and comp(t[r],t[r])==list(range(1,N+1))
print(n,N)
for x in t:print(*x)
