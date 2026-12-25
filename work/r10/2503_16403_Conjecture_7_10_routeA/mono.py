import sys
n=int(sys.argv[1])
exec(open('c1.py').read().split('if __name')[0])
C={}
for m in S:
    for l,x in c1from(m).items(): C[l,m]=x
from collections import Counter
cl=Counter();cm=Counter();ex={}
def conn(l,m):
    m=m+(0,)*(len(l)-len(m))
    return all(a>b for a,b in zip(l,m)) and all(m[i]<l[i+1]+1 for i in range(len(l)-1))
for (l,m),x in C.items():
    if not conn(l,m): assert x==0 or l[:1]==m[:1] or 1; continue
    for i in range(1,len(l)):
        if l[i]+1<l[i-1]:
            l2=l[:i]+(l[i]+1,)+l[i+1:]
            d=x-C[l2,m]; cl[(d>0)-(d<0)]+=1
            if d<0: ex.setdefault('lam',(l,m,l2,d))
            if d>0 and n<6 and len(l)-len(m)<=3: print('L',l,m,i+1,d)
    for i in range(len(m)):
        nx=m[i+1] if i+1<len(m) else 0
        if m[i]-1>nx or (m[i]==1):
            m2=tuple(v for v in m[:i]+(m[i]-1,)+m[i+1:] if v)
            d=x-C[l,m2]; cm[(d>0)-(d<0)]+=1
            if d<0: ex.setdefault('mu',(l,m,m2,d))
print(cl,cm,ex)
