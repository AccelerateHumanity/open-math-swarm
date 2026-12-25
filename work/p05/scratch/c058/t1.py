from fractions import Fraction as F
from math import comb,log,sqrt,pi
import itertools,sys
# Glasby-Paseman
def seq(m,l,a):
    out=[]
    top=0
    for r in range(m+1):
        top+=(comb(m,r)*a**r)**l
        out.append(F(top)/sum((comb(r,i)*a**i)**l for i in range(r+1)))
    return out
bad={'a':[], 'c':[], 'b':{}}
for l in list(range(1,9))+[12,20,40]:
  for a in [F(1,50),F(1,7),F(1,3),F(1,2),F(2,3),F(1),F(3,2),F(2),F(3),F(5),F(10),F(50)]:
    aa=int(a) if a.denominator==1 else a
    for m in range(2,31):
        S=seq(m,l,aa)
        d=[S[i+1]-S[i] for i in range(m)]
        s=[1 if x>0 else -1 for x in d if x!=0]
        if any(s[i]<0<s[i+1] for i in range(len(s)-1)): bad['a'].append((m,l,str(a)))
        if a.denominator==1:
            M=max(S); R=(aa*m+aa+2)//(2*aa+1); w=[i for i in range(m+1) if S[i]==M]
            if len(w)>1 or w[0] not in(R-1,R,R+1): bad['c'].append((m,l,aa,w,R))
        if any(S[r]**2<S[r-1]*S[r+1] for r in range(1,m)): bad['b'][(l,str(a))]=m
print('unimod fails',bad['a'][:20],len(bad['a'])); print('c fails',bad['c'][:30],len(bad['c'])); print('b last failing m',bad['b'])
sys.stdout.flush()
# missing integers
N=1500
def pr(t):
    c=[0]*(N+1); c[0]=1
    for k in range(1,N+1):
        for n in range(N,k-1,-1): c[n]+=t*c[n-k]
    for k in range(1,N+1):
        for n in range(k,N+1): c[n]-=c[n-k]
    return c
q=[0]*(N+1);q[0]=1
for k in range(1,N+1):
    for n in range(N,k-1,-1): q[n]+=q[n-k]
for t in (2,3):
    c=pr(t); print(t,'nonpos',[n for n in range(N+1) if c[n]<=0]); 
    if t==2: print('ge q',[n for n in range(N+1) if c[n]>=q[n]])
    print([log(c[n])/sqrt(n) for n in (100,500,1000,1500)])
