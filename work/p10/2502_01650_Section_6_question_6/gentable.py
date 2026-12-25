from bfs import *
# letters ('n'|'c', axis, sign, p) act as quarter^(p+1);  ev(w) = l1 * l2 * ... as permutations
L=[(k,a,s,p) for k in 'nc' for a in range(3) for s in (True,False) for p in range(3)]+['r']
def one(l,q): return tw(r,q) if l=='r' else tw((0 if l[0]=='n' else 1,l[1],l[2],l[3]+1),q)
def ev(w,q):
    for l in reversed(w): q=one(l,q)
    return q
def li(l): return l if l=='r' else (l[0],l[1],l[2],2-l[3])
def show(l): return '.r' if l=='r' else f".{l[0]} {l[1]} {str(l[2]).lower()} {l[3]}"
def sq(q): return "⟨(("+"), (".join(f"{a}, {str(s).lower()}" for a,s in q)+")), by decide⟩"
out=[]
for ys in (True,False):
    x=('n',0,True,1); y=('c',1,ys,0)
    B=[y,x,li(y),'r',y,li(x),li(y),'r']
    m=[q for q in Q if ev(B,q)!=q]; assert len(m)==3
    u=(m[0],ev(B,m[0]),ev(B,ev(B,m[0]))); o=ori(u[0])
    d={u:()};dq=deque([u])
    while dq:
        a=dq.popleft()
        if len(d[a])>=4: continue
        for l in L:
            b=tuple(one(l,q) for q in a)
            if b not in d: d[b]=(l,)+d[a]; dq.append(b)
    ws=[]
    for v in Q:
        if ori(v)==o and v not in u[:2]:
            w=d[(u[0],u[1],v)]; assert tuple(ev(w,q) for q in u)==(u[0],u[1],v); ws.append(w)
    print("-- ys",ys,"ori",o); print([sq(q) for q in u])
    print("[" + ", ".join("["+", ".join(show(l) for l in w)+"]" for w in ws)+"]")
