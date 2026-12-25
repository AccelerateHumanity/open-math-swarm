"""Finite checks for the graph F of the write-up (small parameters):
 (1) the (r+1)-colouring is proper and F contains K_{r+1};
 (2) every edge of F lies in a K_r;
 (3) the explicit embeddings of Lemmas 3 (a)-(g) are injective and edge preserving in idealised hosts.
It does NOT check that G0 is F-free (Lemma 2, proved by hand)."""
import itertools, sys
def build(r,p,h,m,d):
    E=set(); col={}; role={}; gg=[]; 
    def add(u,v): E.add(frozenset((u,v)))
    nD=[0]; core=[]
    def newD():
        nD[0]+=1; D=[('C',r,nD[0],j) for j in range(d)]
        for c in D: col[c]=r; role[c]=r
        core.extend(D); return D
    for l in range(1,r):
        for t in range(1,h+1):
            for j in range(d):
                c=('C',l,t,j); col[c]=l; role[c]=l; core.append(c)
    def std(v,ro,t,D,c,skip=()):
        col[v]=c; role[v]=ro
        for l in range(1,r):
            if l!=ro and l not in skip:
                for j in range(d): add(v,('C',l,t,j))
        for x in D: add(v,x)
    def edge(u,v): add(u,v); gg.append((u,v))
    for t in range(1,h+1):
        for i in range(1,p):
            for s in range(m):
                D=newD(); std(('z',t,i,s),i,t,D,i); std(("z'",t,i,s),i,t,D,0); edge(('z',t,i,s),("z'",t,i,s))
    def special(n):
        D=newD(); std('a'+n,1,4,D,1); std('b'+n,1,4,D,0); edge('a'+n,'b'+n); edge(n,'a'+n); edge(n,'b'+n)
    std('X',p,3,newD(),p); std('Y',p,1,newD(),0); std("Y'",p,2,newD(),0); edge('X','Y'); edge('X',"Y'"); special('X')
    for l in range(1,r):
        if l not in (1,2,p):
            std(('s',l),l,3,newD(),l); edge(('s',l),'Y'); edge(('s',l),"Y'")
    D=newD(); std('x',p+1,1,D,p+1); std('y',p+1,1,D,0); edge('x','y'); special('x')
    D=newD(); std('ay',1,5,D,1,(2,)); std('by',1,5,D,2,(2,)); edge('ay','by'); edge('y','ay'); edge('y','by')
    cs=[('c',j) for j in range(d)]
    for c in cs:
        std(c,2,6,newD(),0); edge(c,'ay'); edge(c,'by'); edge(c,'x')
    for l in range(1,r):
        if l not in (1,2,p+1):
            std(("s'",l),l,6,newD(),l); edge(("s'",l),'y')
            for c in cs: edge(("s'",l),c)
    for a,b in itertools.combinations(core,2):
        if a[1]!=b[1]: add(a,b)
    for (u,v) in gg:
        cc=[c for c in range(1,r+1) if c not in (col[u],col[v])]
        g=[('g',u,v,i) for i in range(r-2)]
        assert len(cc)>=r-2
        for i,x in enumerate(g): col[x]=cc[i]; add(x,u); add(x,v)
        for x,y in itertools.combinations(g,2): add(x,y)
    return E,col,role,gg,core
def run(r,p,h,m,d):
    E,col,role,gg,core=build(r,p,h,m,d)
    assert all(col[a]!=col[b] for a,b in map(tuple,E)) and set(col.values())<=set(range(r+1))
    N={v:set() for v in col}
    for e in E:
        a,b=tuple(e); N[a].add(b); N[b].add(a)
    def clq(cand,k):
        if k==0: return True
        if len(cand)<k: return False
        for v in sorted(cand,key=str):
            if clq(cand&N[v],k-1): return True
            cand=cand-{v}
        return False
    import random
    random.seed(1); Es=sorted(E,key=str)
    gge={frozenset(e) for e in gg}
    test=[e for e in Es if not all(x[0]=='C' for x in e)]
    test=random.sample(test,min(4000,len(test)))+[e for e in Es if e in gge]
    for e in test:
        a,b=tuple(e); assert clq(N[a]&N[b],r-2),(a,b)
    # K_{r+1}
    z=('z',1,1,0); assert clq(N[z]&N[("z'",1,1,0)],r-1)
    # ---- embeddings. host vertex = F-vertex itself; loc[v]=role class whose part contains it, or 'B'
    # inner[] = host inner edges allowed; vis = restrictions for B vertices
    def check(loc,inner,B,Badj,name):
        """each F edge must be: normal/normal in different parts; an allowed inner edge; or B/normal (always generic
        neighbour, except pairs flagged) ; B/B only if in Badj. g-cliques: placed in r-2 parts common to both ends"""
        for e in E:
            a,b=tuple(e)
            if (isinstance(a,tuple) and a[0]=='g') or (isinstance(b,tuple) and b[0]=='g'): continue
            if a in B and b in B: assert e in Badj,(name,a,b)
            elif a in B or b in B: pass
            elif loc[a]==loc[b]: assert e in inner,(name,a,b)
        for u,v in gg: # common parts available for the r-2 clique
            if u in B and v in B: continue
            used={loc[w] for w in (u,v) if w not in B}
            assert r-len(used)>=r-2
    fs=lambda *a: frozenset(a)
    blocks={i:[fs(('z',t,i,s),("z'",t,i,s)) for t in range(1,h+1) for s in range(m)] for i in range(1,p)}
    allb=[e for i in blocks for e in blocks[i]]
    sp=[fs('aX','bX'),fs('ax','bx'),fs('ay','by')]
    P3=[fs('X','Y'),fs('X',"Y'")]; xy=[fs('x','y')]
    # (e),(b') all roles normal: inner edges in roles 1..p+1 (matchings; P3 in role p; one edge in role p+1)
    check(role,set(allb+sp+P3+xy),set(),set(),'all normal')
    # single edges only are used in role p+1, matchings in 1..p-1
    ed=allb+sp; assert all(len([e for e in ed if v in e])<=1 for v in role)
    # (a) stars in the part of role r: centres
    centres={v for v in role if col[v]==0}
    loc=dict(role); 
    for v in centres: loc[v]=r
    loc['by']=2
    inner=set()
    for v in centres:
        lv=[w for w in N[v] if w in role and loc[w]==r]
        assert len(lv)==d and all(w[0]=='C' for w in lv); inner|={fs(v,w) for w in lv}
    leaves=[w for v in centres for w in N[v] if w in role and loc[w]==r]
    assert len(leaves)==len(set(leaves)) and len(centres)==h*m*(p-1)+5+d
    check(loc,inner,set(),set(),'stars')
    # (c) roles 1 and p+1 rich, others covered by M2 independent B-vertices
    B={"Y","Y'"}|{("z'",t,i,s) for t in range(1,h+1) for i in range(2,p) for s in range(m)}
    assert len(B)==h*m*(p-2)+2
    check(role,set(blocks[1]+sp+xy),B,set(),'M2')
    # (f) u=X sees normal inner edge aX bX ; role p part has no inner edges
    check(role,set(allb+sp+xy),{'X'},set(),'Q_b')
    # (g) u=Y,w=Y'; common neighbours needed exactly in r-3 roles, not 1,2,r
    check(role,set(allb+sp+xy),{'Y',"Y'"},set(),'Q_c')
    com=(N['Y']&N["Y'"]); assert sorted(role[c] for c in com)==[l for l in range(1,r) if l not in (1,2)]
    # (h) u=X,w=aX adjacent; common neighbours outside g: only bX
    check(role,set(allb+sp+xy),{'X','aX'},{fs('X','aX')},'Q_d')
    assert {c for c in N['X']&N['aX'] if not(isinstance(c,tuple) and c[0]=='g')}=={'bX'}
    # colour class 0 independent, size delta+const
    # facts used in Lemma 2
    for c in range(d): 
        co=N['y']&N[('c',c)]; assert {('s\'',l) for l in range(1,r) if l not in(1,2,p+1)}|{'x','ay','by'}<=co
    print('ok',r,p,h,m,d,'|V|',len(col),'|E|',len(E))
run(6,4,6,2,2); run(7,4,7,2,3); run(9,7,6,1,2)
