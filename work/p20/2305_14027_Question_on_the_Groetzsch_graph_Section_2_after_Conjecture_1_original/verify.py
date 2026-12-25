# exact check of the certificate (rational arithmetic only)
from fractions import Fraction as F
p=dict(u0=-3,u1=1,u2=-3,u3=5,u4=0,v0=-5,v1=3,v2=-5,v3=3,v4=0,w=-1)
a=dict(u0=0,u1=-1,u3=4,v0=3,v1=-1,v2=-3,v4=1)
E=[]
for i in range(5):
    j=(i+1)%5;k=(i-1)%5
    E+=[(f"v{i}",f"v{j}"),(f"u{i}",f"v{k}"),(f"u{i}",f"v{j}"),(f"u{i}","w")]
assert len({frozenset(e) for e in E})==20
W=list(a);nb={}
for x in W:
    c=[(set(e)-{x}).pop() for e in E if x in e]; c=[y for y in c if y not in a]; assert len(c)==1; nb[x]=c[0]
h={x:(p[x]-p[nb[x]])**2-(a[x]-p[nb[x]])**2 for x in W}
print("neighbour",nb);print("h",h)
WE=[e for e in E if e[0] in a and e[1] in a]
g={e:F(h[e[0]]+h[e[1]]-(p[e[0]]-p[e[1]])**2+(a[e[0]]-a[e[1]])**2,2) for e in WE}
print("g",g)
lam={e:F(1) if g[e] else F(1,10) for e in WE}
big=[e for e in WE if g[e]]
for e in big: 
    lam[e]=F(round((abs(g[e])*(h[e[0]]/h[e[1]])**.5)**.5*4),4)
r={x:h[x]-sum(lam[e]**2 for e in WE if e[0]==x)-sum((g[e]/lam[e])**2 for e in WE if e[1]==x) for x in W}
print("lam",lam);print("private squares",r); assert all(t>0 for t in r.values()) and all(t>0 for t in h.values())
# full Gram check of all 20 edges
def ip(x,y):
    if x not in a or y not in a: return F(0)
    if x==y: return F(h[x])
    return g.get((x,y),g.get((y,x),F(0)))
X=lambda x:a.get(x,p[x])
d=lambda x,y:(X(x)-X(y))**2+ip(x,x)+ip(y,y)-2*ip(x,y)
for e in E: assert d(*e)==(p[e[0]]-p[e[1]])**2
print("20 edges ok; u0v3:",d("u0","v3"),"vs",(p["u0"]-p["v3"])**2)
