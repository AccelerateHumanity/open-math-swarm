# Local model: a cell of the clusters C(a,c), C(c,a) is ((axis,sign) of a, of c, of oo), axes distinct.
from itertools import product
from collections import deque
P=[(p,s) for p in range(3) for s in (True,False)]
Q=[(a,c,i) for a in P for c in P for i in P if len({a[0],c[0],i[0]})==3]
def mv(ax,t):
    p,s=t
    if p==ax: return t
    if p==(ax+1)%3: return ((ax+2)%3,s)
    return ((ax+1)%3,not s)
def tw(l,q):
    kind,ax,sg,k=l            # power k in 1..3
    if q[kind]!=(ax,sg): return q
    for _ in range(k): q=tuple(mv(ax,t) for t in q)
    return q
def run(w,q):
    for l in w: q=tw(l,q)
    return q
def inv(w): return [(k,a,s,4-p) for k,a,s,p in reversed(w)]
r=(2,0,True,2)
def base(xs,ys):
    x=(0,0,xs,2); y=(1,1,ys,1)
    c=inv([y])+[x,y]
    return c+[r]+inv(c)+[r]
def ori(q):
    perm=[t[0] for t in q]; e=(perm[1]-perm[0])%3==1
    return e ^ q[0][1]^q[1][1]^q[2][1]
if __name__=="__main__":
    letters=[(k,a,s,p) for k in (0,1) for a in range(3) for s in (True,False) for p in (1,2,3)]+[r]
    assert all(ori(tw(l,q))==ori(q) for l in letters+[(2,a,s,1) for a in range(3) for s in (True,False)] for q in Q)
    T=[[Q.index(tw(l,q)) for q in Q] for l in letters]
    for xs in (True,False):
      for ys in (True,False):
        w=base(xs,ys); m=[(q,run(w,q)) for q in Q if run(w,q)!=q]
        print(xs,ys,len(m),{ori(q) for q,_ in m})
        q0=m[0][0];q1=run(w,q0);q2=run(w,q1); assert run(w,q2)==q0
        s=(Q.index(q0),Q.index(q1),Q.index(q2)); d={s:()};dq=deque([s])
        while dq:
            u=dq.popleft()
            for i,t in enumerate(T):
                v=(t[u[0]],t[u[1]],t[u[2]])
                if v not in d: d[v]=d[u]+(i,); dq.append(v)
        print(" ordered triples reached",len(d),"of",24*23*22, "max len",max(map(len,d.values())),
              "max star len",max(len(d[k]) for k in d if k[:2]==s[:2]))
