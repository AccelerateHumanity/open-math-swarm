# exact integer verification: sample cells, coordinates in the basis (1, omega), D*sqrt3 scaling
import itertools,math
V=list(itertools.product(range(3),repeat=3))
E=[(i,j) for i in range(27) for j in range(i+1,27) if sum(a!=b for a,b in zip(V[i],V[j]))==1]
IP=[(e,f) for x,e in enumerate(E) for f in E[x+1:] if len({*e,*f})==4]
def mul(p,q): # (a+bw)(c+dw), w^2=-1-w
    a,b=p;c,d=q; return (a*c-b*d, a*d+b*c-b*d)
W=[(1,0),(0,1),(-1,-1)]
def pts(ang,sg): return [tuple(sum(sg[i]*mul(ang[i],W[v[i]])[k] for i in range(3)) for k in (0,1)) for v in V]
def o(p,q,r): return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])
def crs(P):
    out=[]
    for (a,b),(c,d) in IP:
        a_,b_,c_,d_=P[a],P[b],P[c],P[d]
        if o(a_,b_,c_)*o(a_,b_,d_)<0 and o(c_,d_,a_)*o(c_,d_,b_)<0: out.append(((a,b),(c,d)))
    return out
def ang(z): return math.degrees(math.atan2(z[1]*math.sqrt(3)/2, z[0]-z[1]/2))
def good(P,D):
    # faithful + vertex off edges + no triple point ; scaled unit length^2 = 3 D^2
    es=set(E)
    n=lambda p,q:(lambda x,y:x*x-x*y+y*y)(p[0]-q[0],p[1]-q[1])
    for i in range(27):
        for j in range(i+1,27):
            if (n(P[i],P[j])==3*D*D)!=((i,j) in es) or P[i]==P[j]: return 'unfaithful'
    for a,b in E:
        for w in range(27):
            if w in(a,b): continue
            if o(P[a],P[b],P[w])==0 and (P[w][0]-P[a][0])*(P[w][0]-P[b][0])<=0 and (P[w][1]-P[a][1])*(P[w][1]-P[b][1])<=0: return 'incidence'
    c=crs(P);adj={}
    for e,f in c: adj.setdefault(e,set()).add(f);adj.setdefault(f,set()).add(e)
    ln=lambda e:(P[e[0]][1]-P[e[1]][1],P[e[1]][0]-P[e[0]][0],P[e[0]][0]*P[e[1]][1]-P[e[0]][1]*P[e[1]][0])
    for e,f in c:
        for g in adj[e]&adj[f]:
            A,B,C=ln(e),ln(f),ln(g)
            if A[0]*(B[1]*C[2]-B[2]*C[1])-A[1]*(B[0]*C[2]-B[2]*C[0])+A[2]*(B[0]*C[1]-B[1]*C[0])==0: return 'triple'
    return 'good'
if __name__=="__main__":
    found={}
    for D in range(1,500):
        zs=[(m,n) for n in range(1,2*D) for m in range(n,2*D) if m*m-m*n+n*n==D*D and 0<ang((m,n))<60]
        for z2 in zs:
            for z3 in zs:
                a,b=ang(z2),ang(z3)
                if a<b:
                    g=(a,b-a,60-b)
                    if min(g[1],g[2])<=g[0]+1e-9 or abs(g[1]-g[2])<1e-9: continue
                    s=math.sin(math.radians(g[1]))+math.sin(math.radians(g[2]))-math.sqrt(3)/2
                    k=('lens' if s>0 else 'central', g[1]<g[2])
                    if k not in found: found[k]=(D,z2,z3,g)
        if len(found)==4: break
    for k,(D,z2,z3,g) in found.items():
        print(k,D,z2,z3,g)
        for sg in itertools.product((1,-1),repeat=3):
            if sg[0]==1:
                P=pts([(D,0),z2,z3],sg); print('   ',sg,len(crs(P)),good(P,D))
