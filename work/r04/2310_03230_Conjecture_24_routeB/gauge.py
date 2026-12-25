"""Exact arithmetic in Z[t]/(t^4-t^2+1), t = i*omega.  Finds a gauge g on vertex classes mod 3 and a
(Z/2)^2-valued edge cochain c with  conn(v,w) g(v) = +- g(w) q(c(v,w)), and prints them."""
import itertools
def red(p):
    p=list(p)+[0]*(4-len(p))
    for k in range(len(p)-1,3,-1):
        a=p[k]; p[k]=0; p[k-2]+=a; p[k-4]-=a
    return tuple(p[:4])
def mul(a,b):
    r=[0]*7
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return red(r)
add=lambda a,b:tuple(x+y for x,y in zip(a,b)); neg=lambda a:tuple(-x for x in a)
Z=(0,)*4;O=(1,0,0,0);t=(0,1,0,0);ti=(0,1,0,-1);d=add(ti,neg(t))
def mm(A,B): return tuple(tuple(add(mul(A[i][0],B[0][j]),mul(A[i][1],B[1][j])) for j in(0,1)) for i in(0,1))
def inv(A): return ((A[1][1],neg(A[0][1])),(neg(A[1][0]),A[0][0]))
def mneg(A): return tuple(tuple(neg(x) for x in r) for r in A)
I=((O,Z),(Z,O))
al=((t,Z),(Z,ti)); be=((t,d),(Z,ti)); ga=((ti,Z),(d,t))
C={(1,0):al,(0,1):be,(-1,1):ga,(-1,0):inv(al),(0,-1):inv(be),(1,-1):inv(ga)}
rot=lambda x:(-x[1],x[0]+x[1])
def left(v,e): r=rot(e); return (v[0]+r[0],v[1]+r[1])
def isv(v): return (v[0]-v[1])%3!=0
def nb(v): return [(e,(v[0]+e[0],v[1]+e[1])) for e in C if isv((v[0]+e[0],v[1]+e[1]))]
def loop(P,v):   # ccw loop round cell with centre P from vertex v
    M=I;w=v
    e=next(e for e in C if left(v,e)==P and isv((v[0]+e[0],v[1]+e[1])))
    for _ in range(6): M=mm(C[e],M); w=(w[0]+e[0],w[1]+e[1]); e=rot(e)
    assert w==v; return M
if __name__=="__main__":
    v0=(1,0)
    q={}
    for P in [(0,0),(2,-1),(1,1)]:
        q[P[0]%3]=loop(P,v0); print("cell",P,"holonomy",q[P[0]%3])
    # V4 classes: e_0=(1,0), e_1=(0,1), e_2=(1,1)
    Q={(0,0):I,(1,0):q[0],(0,1):q[1],(1,1):q[2]}
    for a in Q:
        for b in Q:
            s=((a[0]+b[0])%2,(a[1]+b[1])%2); assert mm(Q[a],Q[b]) in (Q[s],mneg(Q[s]))
    cl=[(p,r) for p in range(3) for r in range(3) if p!=r]
    g={v0:I}; todo=[v0]
    while todo:
        v=todo.pop(0)
        for e,w in nb(v):
            w=(w[0]%3,w[1]%3)
            if w not in g: g[w]=mm(C[e],g[v]); todo.append(w)
    c={}
    for v in cl:
        for e,w in nb(v):
            w=(w[0]%3,w[1]%3); X=mm(inv(g[w]),mm(C[e],g[v]))
            c[v,e]=[(a,s) for a in Q for s in(1,-1) if X==(Q[a] if s==1 else mneg(Q[a]))]
            assert len(c[v,e])==1,(v,e,X)
            c[v,e]=c[v,e][0]
    print("g");[print(v,g[v]) for v in g]
    print("c");[print(k,c[k]) for k in c]
    for P in [(0,0),(1,1),(2,2)]:
        s=[0,0]
        for v in [(P[0]+x,P[1]+y) for x,y in C]:
            e=next(e for e in C if left(v,e)==P)
            a=c[(v[0]%3,v[1]%3),e][0]; s=[(s[0]+a[0])%2,(s[1]+a[1])%2]
        print("kappa",P,s)
