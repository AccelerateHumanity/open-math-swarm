# 2605.26916: arbor Ehrhart roots in [-1,0] (Conj 1.2) and magic positivity (Conj 4.8) on weak orders
import random,sys,time
from math import comb
from fractions import Fraction as F
import sympy as sp
t=sp.symbols('t')
def conv(a,b,cap):
    o=[0]*(min(cap,len(a)+len(b)-2)+1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if i+j>cap:break
                o[i+j]+=x*y
    return o
def rand_arbor(n,mode):
    # returns (block size, children)
    if mode==0: b=random.randint(1,min(n,3))
    else: b=random.randint(1,n)
    rest=n-b;ch=[]
    while rest:
        k=random.randint(1,rest if random.random()<.5 else min(rest,3));ch.append(rand_arbor(k,mode));rest-=k
    return (b,tuple(ch))
def size(a): return a[0]+sum(map(size,a[1]))
def dist(a,m):
    cap=m*size(a);p=[comb(s+a[0]-1,a[0]-1) for s in range(cap+1)]
    for c in a[1]:p=conv(p,dist(c,m),cap)
    return p
def poly(vals): # vals at 0..n
    n=len(vals)-1;d=list(vals);co=[]
    while d: co.append(d[0]);d=[d[i+1]-d[i] for i in range(len(d)-1)]
    return sp.Poly(sp.expand(sum(c*sp.ff(t,k)/sp.factorial(k) for k,c in enumerate(co))),t)
def arbor_ok(a):
    n=size(a);P=poly([sum(dist(a,m)) for m in range(n+1)])
    Q=P.sqf_part() if P.degree()>0 else P
    return Q.count_roots(-1,0)==Q.degree()
def weak(levels,m):
    # levels bottom to top: (kind,size); kind 'a' antichain, 'c' class ; dp on slack
    dp={0:1}
    for kind,a in levels:
        nd={}
        for k,w in dp.items():
            if kind=='c' or a==1: cnt=[comb(s+a-1,a-1) for s in range(m*a+k+1)]
            else:
                # state (excess,total)
                st={(0,0):1}
                for _ in range(a):
                    s2={}
                    for (e,s),x in st.items():
                        for y in range(m+k-e+1):
                            q=(e+max(0,y-m),s+y);s2[q]=s2.get(q,0)+x
                    st=s2
                cnt=[0]*(m*a+k+1)
                for (e,s),x in st.items():cnt[s]+=x
            for s,x in enumerate(cnt):
                if x: q=k+m*a-s;nd[q]=nd.get(q,0)+w*x
        dp=nd
    return sum(dp.values())
def magic(levels):
    n=sum(a for _,a in levels);P=poly([weak(levels,m) for m in range(n+1)])
    # t^i(1+t)^(n-i): put t=u/(1-u): (1-u)^n P(u/(1-u)) = sum c_i u^i
    u=sp.symbols('u');c=P.all_coeffs()[::-1]
    R=sp.Poly(sp.expand(sum(ci*u**i*(1-u)**(n-i) for i,ci in enumerate(c))),u)
    return min(R.all_coeffs())
random.seed(5);t0=time.time();cnt=0;bad=0
while time.time()-t0<330:
    n=random.randint(8,14);a=rand_arbor(n,random.randint(0,1));cnt+=1
    if not arbor_ok(a):bad+=1;print('ROOTS FAIL',a,flush=True);
    if bad>5:break
print('arbors',cnt,bad,flush=True)
print('test V-poset',poly([weak([('a',1),('a',2)],m) for m in range(4)]))
t0=time.time();cnt=0;lo=9
while time.time()-t0<400:
    n=random.randint(5,10);L=[];r=n
    while r:
        k=random.randint(1,r);L.append((random.choice('aac'),k));r-=k
    x=magic(L);cnt+=1
    if x<0:print('MAGIC FAIL',L,x,flush=True);break
print('weak orders',cnt)
