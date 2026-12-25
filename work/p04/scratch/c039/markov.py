import sys
# homogeneous in x,y ; polys as list coefs in e-basis -> use (gamma) list in e2 with e1=1 : f=sum g_k e1^(d-2k) e2^k
def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): r[i+j]+=x*y
    return r
# triples as deg-0 Laurent: X = x/e2^i, x gamma-list, with degree 2i. c' = [3]/e2 *a*c - b , [3]=e1^2-e2
def vieta(a,c,b): # a=(poly,i)
    p=mul(mul([1,-1],a[0]),c[0]); i=a[1]+c[1]+1
    q=[0]*(i-b[1])+b[0]
    n=max(len(p),len(q)); p=p+[0]*(n-len(p));q=q+[0]*(n-len(q))
    return ([u-v for u,v in zip(p,q)],i)
from math import comb
def coeffs(g,i,sgn):
    d=2*i;c=[0]*(i+1)
    for k,x in enumerate(g):
        if x:
            if sgn and k%2:x=-x
            for t in range(k,i+1):
                if t-k<=d-2*k: c[t]+=x*comb(d-2*k,t-k)
    return c
one=([0,1],1)  # e2/e2
# normalise 1 as ([1],0)
one=([1],0)
two=vieta(one,one,one); print(two)
lim=int(sys.argv[1]);n=bad=0
def val(p): return sum(coeffs(p[0],p[1],0))*2-coeffs(p[0],p[1],0)[-1]
def chk(p):
    global n,bad
    c=coeffs(p[0],p[1],1); n+=1
    f=c+[c[-2]] if len(c)>1 else c
    if min(c)<0 or any(f[i]**2<f[i-1]*f[i+1] for i in range(1,len(f)-1)):
        bad+=1
        if bad<5: print("MARKOV CEX",val(p),c)
st=[(one,two,vieta(one,two,one))]; chk(two); print(val(st[0][2]))
chk(st[0][2])
while st:
    a,b,c=st.pop() # c max
    for t in ((a,c,b),(b,c,a)):
        z=vieta(*t)
        if z[1]>lim: continue
        chk(z); st.append((t[0],c,z))
print("markov halfdeg<=",lim,n,bad)
