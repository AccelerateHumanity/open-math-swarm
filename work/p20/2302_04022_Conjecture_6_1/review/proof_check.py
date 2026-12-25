# Independent recheck of the steps of solution.lean.
# Part A: n=7, all of S_7, explicit Young symmetrizers. Part B: n=23, exact.
import itertools, random
from fractions import Fraction as F
from math import factorial as f
import numpy as np
n=7; random.seed(1)
P=np.array(list(itertools.permutations(range(n)))); W=n**np.arange(n)
idx=np.full(n**n,-1); idx[P@W]=np.arange(len(P))
def ix(a): return idx[a@W]
def mul(a,b): return np.take_along_axis(np.broadcast_to(a,b.shape),b,-1)   # (ab)(i)=a(b(i))
inv=np.argsort(P,1); invix=ix(inv)
def ctype(p):
    seen=set();c=[]
    for i in range(n):
        if i in seen: continue
        k=0;j=i
        while j not in seen: seen.add(j); j=p[j]; k+=1
        c.append(k)
    return tuple(sorted(c,reverse=True))
ct=[ctype(p) for p in P]; sg=np.array([(-1)**(n-len(c)) for c in ct])
cyc={k:[i for i,c in enumerate(ct) if c==(k,)+(1,)*(n-k)] for k in range(2,n+1)}
def ratio(name,k,n):
    fx=n-k; s=(-1)**(k-1)
    r=F((fx-1)*(fx-2)-(2 if k==2 else 0),(n-1)*(n-2)); q=F(fx*(fx-3)+(2 if k==2 else 0),n*(n-3))
    return {'ones':F(s),'three':s*r,'hook':r,'two':s*q}[name]
shapes={'ones':(1,)*n,'three':(3,)+(1,)*(n-3),'hook':(n-2,1,1),'two':(2,2)+(1,)*(n-4)}
for name,lam in shapes.items():
    boxes=[(i,j) for i,l in enumerate(lam) for j in range(l)]; random.shuffle(boxes)
    row=np.array([b[0] for b in boxes]); col=np.array([b[1] for b in boxes]); at={b:i for i,b in enumerate(boxes)}
    R=[i for i in range(len(P)) if (row[P[i]]==row).all()]; C=[i for i in range(len(P)) if (col[P[i]]==col).all()]
    y=np.zeros(len(P),dtype=np.int64); hit=np.zeros(len(P),dtype=int)
    for p in R:
        t=ix(mul(P[p],P[C])); np.add.at(y,t,sg[C]); np.add.at(hit,t,1)
    assert hit.max()==1 and y[ix(np.arange(n)[None])[0]]==1
    # Cover: g is in RC, or two points of one column are sent by g into one row; exclusive
    bad=np.zeros(len(P),bool)
    for a,b in itertools.combinations(range(n),2):
        if col[a]==col[b]: bad|=row[P[:,a]]==row[P[:,b]]
    assert ((hit==1)^bad).all()
    # explicit coefficient formulas
    I=lambda G,*m: np.all([G[:,m[i]]==m[i+1] for i in range(0,len(m),2)],0).astype(int)
    br=lambda G,w,x,Y: I(G,x,x,Y,Y)-I(G,x,Y,Y,x)-I(G,x,w,Y,Y)-I(G,x,x,Y,w)+I(G,x,w,Y,x)+I(G,x,Y,Y,w)
    if name=='ones': assert (y==sg).all()
    if name=='three': assert (y==sg*br(P,at[0,0],at[0,1],at[0,2])).all()
    if name=='hook': assert (y[invix]==br(P,at[0,0],at[1,0],at[2,0])).all()
    if name=='two':
        w,u,x,v=at[0,0],at[0,1],at[1,0],at[1,1]
        bs=I(P,u,u,v,v)+I(P,u,v,v,u)-I(P,u,w,v,v)-I(P,u,v,v,w)-I(P,u,u,v,x)-I(P,u,x,v,u)+I(P,u,w,v,x)+I(P,u,x,v,w)
        assert (y==sg*bs).all()
    # class sum acts on y by mu = sum y(s^-1), and mu = N_k*ratio
    for k,S in cyc.items():
        z=np.zeros(len(P),dtype=np.int64)
        for s in S: z+=y[ix(mul(P[invix[s]],P))]
        mu=int(y[invix[S]].sum()); assert (z==mu*y).all() and mu==len(S)*ratio(name,k,n)
    print('n=7',name,'ok: cover, coefficients, scalars for all k')
# Part B, n=23. Characters from the Frobenius/exterior-algebra side, then the counting equations solved exactly.
n=23; tot={k:F(0) for k in shapes}
for k in (19,22,23):
    fx=n-k; c=F(f(n),k*f(fx)); assert c==f(k-1)*f(n)//f(k)//f(fx)
    a=c*fx/n; b=(c-a)/(n-1); A=a*(fx-1)/(n-1); B=(a-A)/(n-2); D=b/(n-2); E_=(b-B-D)/(n-3)
    brs=A-2*B+2*D; bss=A-2*B-2*D+2*E_; s=(-1)**(k-1)
    # dimension-ratio by lambda-ring: V=perm-1; k-cycle acts with p1=fx, p2(g)=tr g^2 = fx (k>=3)
    p1=fx-1; p2=fx-1; assert brs==c*F(p1*p1-p2,2)/F((n-1)*(n-2),2)
    sym2=F(fx*fx+fx,2); assert bss==c*(sym2-2*fx)/F(n*(n-3),2)
    for q,vv in (('ones',s*c),('three',s*brs),('hook',brs),('two',s*bss)):
        tot[q]+=vv; print(k,int(c),q,vv)
print({q:str(v) for q,v in tot.items()}); assert set(tot.values())=={F(5602076992512000000)}
