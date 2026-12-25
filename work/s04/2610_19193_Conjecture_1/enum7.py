# mosaic floorplans by corner insertion. x-segments: 0=left,1=right; y-segments: 0=bottom,1=top; rect=(l,r,b,t)
def children(T,nx,ny):
    out=[]
    # rects touching top, ordered from the right
    # push down j rightmost rects touching top: need order
    top=chain([R for R in T if R[3]==1],1)
    for j in range(1,len(top)+1):
        S=set(top[:j]); y=ny
        out.append(([ (R[0],R[1],R[2],y) if R in S else R for R in T]+[(top[j-1][0],1,y,1)],nx,ny+1))
    right=chain([R for R in T if R[1]==1],0)
    for j in range(1,len(right)+1):
        S=set(right[:j]); x=nx
        out.append(([ (R[0],x,R[2],R[3]) if R in S else R for R in T]+[(x,1,right[j-1][2],1)],nx+1,ny))
    return out
def chain(L,istop):
    # order from the top-right corner; istop: along the top edge leftwards (r of next = l of prev)
    d={(R[1] if istop else R[3]):R for R in L}; assert len(d)==len(L)
    c=1;o=[]
    while c!=0:
        R=d[c];o.append(R);c=R[0] if istop else R[2]
    assert len(o)==len(L); return o
def types(k):
    L=[([(0,1,0,1)],2,2)]
    for _ in range(k-1): L=[c for t in L for c in children(*t)]
    return L
def ok(T): # no two rects with the same (l,r) or the same (b,t)
    return len({(R[0],R[1]) for R in T})==len(T)==len({(R[2],R[3]) for R in T})
def canon(T,nx,ny):
    best=None
    for sw in (0,1):
        for fx in (0,1):
            for fy in (0,1):
                U=[]
                for l,r,b,t in T:
                    X=(('x',l),('x',r));Y=(('y',b),('y',t))
                    if fx: X=X[::-1]
                    if fy: Y=Y[::-1]
                    if sw: X,Y=Y,X
                    U.append(X+Y)
                # label by BFS canonical order: start at each rect touching left-bottom corner
                st=[u for u in U if u[0] in(('x',0),('x',1),('y',0),('y',1)) and u[2] in(('x',0),('x',1),('y',0),('y',1))
                    and not any(v[1]==u[0] for v in U) and not any(v[3]==u[2] for v in U)]
                assert len(st)==1
                # full invariants via recursive deterministic labelling
                L={};M={}
                def g(D,s): return D.setdefault(s,len(D))
                q=[st[0]];seen={st[0]};res=[]
                while q:
                    u=q.pop(0);res.append((g(L,u[0]),g(L,u[1]),g(M,u[2]),g(M,u[3])))
                    nb=[v for v in U if v not in seen and (set(v[:2])&set(u[:2]) or set(v[2:])&set(u[2:]))]
                    # deterministic order: by known labels, incidence pattern, partial order
                    nb.sort(key=lambda v:tuple(L.get(s,99) for s in v[:2])+tuple(M.get(s,99) for s in v[2:]))
                    for v in nb: seen.add(v);q.append(v)
                c=tuple(sorted(res))
                if best is None or c<best: best=c
    return best
if __name__=="__main__":
    import sympy as sp
    for k in range(1,8):
        L=types(k); G=[t for t in L if ok(t[0])]
        print(k,len(L),len(G))
    reps={}
    for t in G: reps.setdefault(canon(*t),t)
    print("reps",len(reps))
    for T,nx,ny in reps.values():
        X=[sp.Integer(0),sp.Integer(1)]+list(sp.symbols('x2:%d'%nx)); Y=[sp.Integer(0),sp.Integer(1)]+list(sp.symbols('y2:%d'%ny))
        eq=[sp.expand(7*(X[r]-X[l])*(Y[t]-Y[b])-1) for l,r,b,t in T]
        v=X[2:]+Y[2:]
        sol=sp.solve(eq,v,dict=True)
        print(T)
        for s in sol:
            xs=[sp.simplify(sp.sympify(a).subs(s)) for a in X]; ys=[sp.simplify(sp.sympify(a).subs(s)) for a in Y]
            wh=[(float(xs[r]-xs[l]),float(ys[t]-ys[b])) for l,r,b,t in T]
            pos=all(isinstance(a,float) and a>0 and b>0 for a,b in wh)
            print("   POS" if pos else "   neg",xs[2:],ys[2:], [tuple(round(z,4) for z in p) for p in wh] if pos else "",flush=True)
