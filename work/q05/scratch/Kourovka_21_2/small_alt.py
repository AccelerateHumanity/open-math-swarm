# finite checks for n in 7..110 (T=A_m, m<n) used in the alternating theorem
from math import factorial as F,lcm
from sympy import primerange,factorint
def S(k): return sum(p**e for p,e in factorint(k).items())
def oddk(lo,hi,r):
    # odd k prime to r with lo<S(k)<=hi (search by prime powers)
    pp=[(p,p**e) for p in primerange(3,hi+1) if p!=r for e in range(1,6) if p**e<=hi]
    st={0:1}
    byp={}
    for p,v in pp: byp.setdefault(p,[]).append(v)
    for p,vs in byp.items():
        new=dict(st)
        for s,k in st.items():
            for v in vs:
                if s+v<=hi and s+v not in new:new[s+v]=k*v
        st=new
    for s in range(hi,lo,-1):
        if s in st:return st[s]
def vr(x,r):
    e=0
    while x%r==0:x//=r;e+=1
    return e
for n in range(7,111):
    ps=list(primerange(2,n+1)); P=ps[-1]
    for m in range(max(P,5),n):
        for c in {F(n)//F(m),F(n)//F(m)//2}:
            if c<=1: continue
            ok=True;why=[]
            for r in factorint(c):
                a=vr(c,r); g=1
                for i in range(a): g*=r**a-r**i
                if g%(F(m)//2)==0: ok=False;why.append(("GL",r,a))
            if c>=60**P: why.append("nonab")
            w=None
            for r in sorted(factorint(c),reverse=True):
                k=oddk(n-r,m,r)
                if k: 
                    assert S(k)<=m and S(k)+r>n and k%2 and k%r
                    w=(r,k);break
            if why or not w: print("OPEN",n,m,c,why,w)
print("done")
