"""Exhaustive existence test of the peeling inequalities (geo_peel) on small penny configurations at distance d(k)."""
import math, random, itertools
def dot(u,v): return u[0]*v[0]-u[1]*v[1]-u[2]*v[2]
def thirds(u,v,c):
    # points at distance d from both u and v (hyperboloid model), if any
    g=dot(u,v); a=c/(1+g); n2=2*a*a*(1+g)-1
    if n2<0: return []
    w=(u[1]*v[2]-u[2]*v[1], u[0]*v[2]-u[2]*v[0], u[1]*v[0]-u[0]*v[1])
    s=-dot(w,w)
    t=math.sqrt(n2/s)
    return [tuple(a*(u[i]+v[i])+e*t*w[i] for i in range(3)) for e in(1,-1)]
def onring(u,c,phi):
    # point at distance d from u, direction phi
    r=math.acosh(u[0]); th=math.atan2(u[2],u[1]); s=math.sqrt(c*c-1)
    x,y,z=c,s*math.cos(phi),s*math.sin(phi)
    x,y=x*math.cosh(r)+y*math.sinh(r), x*math.sinh(r)+y*math.cosh(r)
    return (x,y*math.cos(th)-z*math.sin(th),y*math.sin(th)+z*math.cos(th))
def edges(P,c): return [(i,j) for i in range(len(P)) for j in range(i) if abs(dot(P[i],P[j])-c)<1e-7]
def ok(P,c,k):
    n=len(P);E=edges(P,c);e=len(E)
    for m in range(n-1,-1,-1):
        if e+3>2*n+m: continue
        for S in itertools.combinations(range(n),m):
            T=set(S);e1=sum(a in T and b in T for a,b in E)
            if e+k*m+6<=e1+3*(n+m): return True
    return False
random.seed(1);tests=0;most={}
for k in (7,8,9,12):
    al=2*math.pi/k;c=math.cos(al)/(1-math.cos(al))
    for trial in range(1500):
        n=random.randint(3,12);pr=random.choice([0,.1,.3,.6]);P=[(1.,0.,0.)]
        while len(P)<n:
            u=random.choice(P)
            if len(P)>1 and random.random()>pr:
                v=random.choice([q for q in P if q is not u]);C=thirds(u,v,c)
                if not C: continue
                w=random.choice(C)
            else: w=onring(u,c,random.uniform(0,2*math.pi))
            if all(dot(w,q)>c-1e-9 for q in P): P.append(w)
        assert abs(dot(P[-1],P[-1])-1)<1e-5
        assert ok(P,c,k),(k,P)
        tests+=1;e=len(edges(P,c));most[k,n]=max(most.get((k,n),0),e)
print("configurations tested:",tests,"no failure");print("largest edge counts seen, k=7:",[most.get((7,n)) for n in range(3,13)])
