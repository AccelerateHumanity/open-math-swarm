# checks (1) the bracket identity, (2) the e_n identity, (3) dims of quotients with shifts m_i
import sympy as sp, random, itertools
from math import factorial
n=3; z=sp.symbols('z1:4'); al=sp.Symbol('a')
th=lambda i,f: z[i]*sp.diff(f,z[i])
m=[0,2,1]
dl=lambda u: sum((1+al*m[i])*u[i]+al*th(i,u[i]) for i in range(n))
def rnd(): return sum(random.randint(-3,3)*z[0]**a*z[1]**b*z[2]**c for a,b,c in itertools.product(range(2),repeat=3))
def L(): 
    q=[rnd() for _ in range(3)]
    return [sum(q[k]*z[i]**(k+1) for k in range(3)) for i in range(n)]
for _ in range(2):
    u,v=L(),L()
    br=[sum(u[j]*th(j,v[i])-v[j]*th(j,u[i]) for j in range(n)) for i in range(n)]
    w=[dl(u)*v[i]-dl(v)*u[i]+al*br[i] for i in range(n)]
    print("bracket",sp.expand(dl(w))==0)
g=rnd()
g=z[0]*z[1]**2+3*z[2]**3; e=z[0]*z[1]*z[2]
print("e_n",sp.expand(dl([e*g]*n)-(n+al*sum(m)+al*(n+3))*e*g)==0)
# dims mod p
p=2**31-1
def rank(rows):
    piv={};r=0
    for row in rows:
        row={k:v%p for k,v in row.items() if v%p}
        while row:
            k=min(row)
            if k in piv:
                c=row[k]
                for kk,vv in piv[k].items():
                    x=(row.get(kk,0)-c*vv)%p
                    if x: row[kk]=x
                    else: row.pop(kk,None)
            else:
                inv=pow(row[k],-1,p); piv[k]={a:b*inv%p for a,b in row.items()}; r+=1;break
    return r
def mons(n,e):
    if n==1: yield (e,);return
    for a in range(e+1):
        for t in mons(n-1,e-a): yield (a,)+t
def dims(n,num,den,m,E):
    A=num*pow(den,-1,p)%p; out=[]
    for e in range(E+1):
        rows=[]
        for k in range(1,min(e,n)+1):
            for a in mons(n,e-k):
                r={}
                for i in range(n):
                    b=list(a);b[i]+=k;b=tuple(b); r[b]=(r.get(b,0)+1+A*(m[i]+b[i]))%p
                rows.append(r)
        out.append(sum(1 for _ in mons(n,e))-rank(rows))
    return out
for n,E in((2,6),(3,8),(4,10)):
  for r in range(1,n+1):
    for s in range(1,n+3):
      for m in ([0]*n,[random.randint(0,2) for _ in range(n)]):
        good=all(rr*s!=r*ss for rr in range(1,n+1) for ss in range(rr,60))
        d=dims(n,-r,s,m,E)
        if good: print(n,"alpha=-%d/%d"%(r,s),m,d,sum(d)==factorial(n))
