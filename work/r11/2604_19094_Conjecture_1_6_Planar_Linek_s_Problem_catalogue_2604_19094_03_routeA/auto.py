# greatest fixed point: classes (line (x,-y;c), m mod L) from which one can always continue by gadgets
import numpy as np,sys,pickle
from math import gcd
Hy,C,L,E,Nmax,base=[int(z) for z in sys.argv[1:7]]   # y<=Hy, |c|<=C, modulus L, lifts E, entries<=Nmax, 
LE=L*E
T=np.array([list(map(int,l.split()[:4])) for l in open('/root/lab/tmp/pl/g9.txt')],dtype=np.int64)
T=T[T[:,0]<=Nmax]; p,q,r,s=T.T; D=abs(p*s-q*r)
us=[(x,y) for y in range(2,Hy+1) for x in range(1,y) if gcd(x,y)==1]
def pt(x,y,c): # x a - y b = c, smallest b>=0
    for b in range(x):
        if (c+y*b)%x==0: return ((c+y*b)//x,b)
lines=[(x,y,c) for (x,y) in us for c in range(-C,C+1) if c]
idx={l:i for i,l in enumerate(lines)}
S0=[pt(*l) for l in lines]
maps=[{} for _ in lines]
for (x,y) in us:
    U=x*p-y*r; V=x*q-y*s
    k=np.gcd(U,V); ok=(U*V<0)&(D>0)
    for i in np.nonzero(ok)[0]:
        g=int(k[i])*(1 if U[i]>0 else -1); x1,y1=int(U[i])//g,-int(V[i])//g
        if y1>Hy or x1>=y1: continue
        j=int(D[i])//abs(g)
        if j==1 or E%j: continue
        for c in range(-C,C+1):
            if c==0 or c%g: continue
            l=idx[(x,y,c)]; l1=idx[(x1,y1,c//g)]
            a1,b1=S0[l1]; a,b=S0[l]
            P,Q,R,S=map(int,T[i])
            # M(s0'+m' d') = s0 + m d ; 
            e=(R*a1+S*b1-b)//x; f=(R*(a1+y1)+S*(b1+x1)-b)//x
            jj=f-e; assert abs(jj)==j and P*a1+Q*b1==a+e*y and P*(a1+y1)+Q*(b1+x1)==a+f*y
            key=(l1,jj,e%LE)
            if key not in maps[l] or P<maps[l][key][0]: maps[l][key]=(P,Q,R,S)
print('lines',len(lines),'maps',sum(map(len,maps)))
good=np.ones((len(lines),L),bool); M=np.arange(LE)
it=0
while True:
    ch=0;it+=1
    for l in range(len(lines)):
        if not good[l].any(): continue
        cov=np.zeros(LE,bool)
        for (l1,j,e) in maps[l]:
            # m=j m'+e
            mm=np.arange(e%abs(j),LE,abs(j)); m1=((mm-e)//j)%L
            cov[mm]|=good[l1][m1]
        g=cov.reshape(E,L).all(0)&good[l]
        if (g!=good[l]).any(): ch=1; good[l]=g
    if not ch: break
print('iterations',it)
for x,y in us:
    print((x,y),{c:int(good[idx[(x,y,c)]].sum()) for c in range(1,C+1)})
# totals
Z=1
for x,y in us: Z=np.lcm(Z,x+y)
Z=int(Z)*L
if Z<3*10**8:
    N=np.zeros(Z,bool)
    for i,(x,y,c) in enumerate(lines):
        n0=sum(S0[i]);
        for m in np.nonzero(good[i])[0]: N[(n0+(x+y)*int(m))%((x+y)*L)::(x+y)*L]=1
    print('n mod',Z,'covered',N.mean(), np.nonzero(~N)[0][:20])
pickle.dump((lines,S0,maps,good),open('/root/lab/tmp/pl/auto.pkl','wb'))
