# Brute-force check of the flip lemma, the stitching lemma and the regularity criterion on small regions with holes.
import sys
def run(rows,limit=10**9):
    S={(x,y) for y,r in enumerate(rows) for x,c in enumerate(r) if c=='#'}
    P=sorted({(2*x+i,2*y+j) for x,y in S for i in(0,1) for j in(0,1)}); Ps=set(P)
    # a cell (x,y) has corners (x..x+1,y..y+1); a side is a sorted pair of lattice points
    def sides(c):
        x,y=c; return [((x,y),(x+1,y)),((x+1,y),(x+1,y+1)),((x,y+1),(x+1,y+1)),((x,y),(x,y+1))] # up right down left
    nb=lambda c:[(c[0],c[1]-1),(c[0]+1,c[1]),(c[0],c[1]+1),(c[0]-1,c[1])]
    boundary={s for c in P for s,n in zip(sides(c),nb(c)) if n not in Ps}
    allsides={s for c in P for s in sides(c)}
    sols=[]
    def rec(i,st):
        if i==len(P): sols.append(frozenset(s for s in st if st[s])); return
        c=P[i]; sd=sides(c); free=[s for s in sd if s not in st and s not in boundary]
        have=sum(st.get(s,0) for s in sd)
        for m in range(1<<len(free)):
            if have+bin(m).count('1')!=2: continue
            for j,s in enumerate(free): st[s]=m>>j&1
            rec(i+1,st)
            for s in free: del st[s]
    rec(0,{})
    def ncyc(E):
        seen=set();k=0
        for c in P:
            if c in seen: continue
            k+=1;q=[c];seen.add(c)
            while q:
                a=q.pop()
                for s,n in zip(sides(a),nb(a)):
                    if s in E and n not in seen: seen.add(n);q.append(n)
        return k
    def info(E):
        t=o=0
        for c in P:
            u=[s in E for s in sides(c)]
            if u[0]!=u[2]:
                t+=1
                w=set(sides(c)[0 if u[0] else 2])&set(sides(c)[1 if u[1] else 3]); w=w.pop(); o+=(w[0]+w[1])&1
        return t,o
    def classes(E):
        par={s:s for s in allsides}
        def f(a):
            while par[a]!=a: a=par[a]
            return a
        for c in P:
            sd=sides(c);u=[s in E for s in sd]
            if u[0]==u[2]: g=[(0,1),(1,2),(2,3)]
            else: # join each crossed side to the uncrossed side sharing a corner off the diagonal
                a=0 if u[0] else 2;b=1 if u[1] else 3; g=[(a,(b+2)%4),(b,(a+2)%4)]
            for i,j in g: par[f(sd[i])]=f(sd[j])
        d={}
        for s in allsides: d.setdefault(f(s),set()).add(s)
        return d.values()
    X=S and {}
    data={E:(ncyc(E),)+info(E) for E in sols}
    phi=lambda E:data[E][1]+2*data[E][0]
    flips=0;st=0
    for E in sols:
        for R in classes(E):
            if R&boundary: continue
            F=frozenset(E^R); assert F in data; assert phi(F)<=phi(E)-2; flips+=1
        s,t,o=data[E]
        if o==0 and s>1:
            ok=False
            for c in P: # merging flips at the point c=(x+1,y+1)
                x,y=c;p=(x+1,y+1); q={((x,y+1),p),(p,(x+2,y+1)),((x+1,y),p),(p,(x+1,y+2))}
                if q<=allsides and not q&boundary:
                    F=frozenset(E^q)
                    if F in data and data[F][0]==s-1 and data[F][2]==0 and data[F][1]<=t+2: ok=True;break
            assert ok; st+=1
    m=min(map(phi,sols)); tours=[E for E in sols if data[E][0]==1]
    tm=min(data[E][1] for E in tours)
    # number of spanning trees of S versus number of tours without odd turns that leave even boundary points outside
    print(rows,'pseudotours',len(sols),'tours',len(tours),'flips checked',flips,'stitchings',st,'min phi',m,'min turns',tm,'odd turns in optimal tours',max(data[E][2] for E in tours if data[E][1]==tm)); assert m==tm+2
for r in (['###','#.#','###'],['####','#.##','####'],['####','#..#','####'],['##.','#.#','###'],['####','#.##','##.#','.###'],['#####','#.#.#','#####']): run(r); sys.stdout.flush()
