# Independent exact check of the counterexample (integers only).
# Group: m01=3, m02=3, m12=infinity.  G = 2B.
from math import gcd
G=[[2,-1,-1],[-1,2,-2],[-1,-2,2]]
A=[(1,0,0),(1,0,1),(3,1,2),(24,9,20),(45,17,36)]; beta=(16,6,13)
E=[(1,0,0),(0,1,0),(0,0,1)]
dot=lambda a,b:sum(a[i]*G[i][j]*b[j] for i in range(3) for j in range(3))
r=lambda a,x:tuple(x[i]-dot(a,x)*a[i] for i in range(3))
def rootword(a): # a = s_{w1}..s_{wk} e_i
    w=[]
    while sum(a)>1:
        i=next(i for i in range(3) if dot(E[i],a)>0); a=r(E[i],a); assert min(a)>=0; w.append(i)
    return w,a.index(1)
mat=lambda w:tuple(app(w,e) for e in E)
def app(w,x):
    for i in reversed(w): x=r(E[i],x)
    return x
def refword(a): w,i=rootword(a); return w+[i]+w[::-1]
# reduced word of x: x^{-1}e_i<0 <=> left descent
def reduced(w):
    out=[]; w=list(w)
    while True:
        for i in range(3):
            if min(app(w[::-1],E[i]))<0: break
        else: assert mat(w)==tuple(E); return out
        out.append(i); w=[i]+w
print("beta",beta,rootword(beta),dot(beta,beta))
for a in A: print(a,rootword(a),dot(a,a),"length",len(reduced(refword(a))))
W=[]
prev=0
for a in A:
    img=app(W,a); assert min(img)>=0,"not increasing"
    W=W+refword(a); red=reduced(W); assert len(red)>prev; prev=len(red); print("prefix",''.join(map(str,red)),"x(alpha)=",img)
assert mat(W)==tuple(r(beta,e) for e in E); print("product = t_beta")
# A is 2-closed: z=a*x+b*y root => a^2+b^2+k*a*b=1, a,b>=0, z integral; p=g*a,q=g*b integers, g=gcd of minors
for i in range(5):
    for j in range(i):
        x,y=A[j],A[i]; k=dot(x,y); m=[x[1]*y[2]-x[2]*y[1],x[2]*y[0]-x[0]*y[2],x[0]*y[1]-x[1]*y[0]]
        g=gcd(*m); assert k>=1
        sol=[(p,q) for p in range(g+1) for q in range(g+1) if p*p+q*q+k*p*q==g*g and all((p*u+q*v)%g==0 for u,v in zip(x,y))]
        print(x,y,"k",k,"minors",m,"g",g,"solutions",sol); assert sorted(sol)==[(0,g),(g,0)]
print("beta in cone(A):", "yes (forced)")
# which letter of each reduced prefix word is deleted
def nb(w):
    for i in range(len(w)-1):
        if w[i]==w[i+1]: yield w[:i]+w[i+2:]
    for i in range(len(w)-2):
        a,b,c=w[i:i+3]
        if a==c and a!=b and 0 in (a,b): yield w[:i]+(b,a,b)+w[i+3:]
def chain(a,b): # moves: cancel ii, braid 010=101, 020=202
    P={a:None};Q=[a]
    for x in Q:
        if x==b: break
        for y in nb(x):
            if y not in P: P[y]=x;Q.append(y)
    else: return None
    r=[b]
    while P[r[-1]] is not None: r.append(P[r[-1]])
    return r[::-1]
om=[(),(0,),(2,0),(1,2,0),(0,2,1,2,1,2,0,1,2,0),(0,2,1,0,2,1,2,0,1,2,0)]
for r_ in range(1,6):
    w=om[r_]
    for j in range(len(w)):
        d=w[:j]+w[j+1:]
        if mat(d)==mat(om[r_-1]):
            suf=w[j+1:]; print("step",r_,"delete index",j,"root",app(suf[::-1],E[w[j]]),"suffix",suf,"letter",w[j],"moves",chain(d,om[r_-1]))
print(chain((0,2,1,0,2,1,2,0,1,2,0),(0,2,1,0,2,1,2,0,1,2,0)))
