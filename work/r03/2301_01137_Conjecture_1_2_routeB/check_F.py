"""Finite check of the 'transfer lemma' for the gadget graph F(k,T).
Classes (independent blow-up sets) receive a colour = index of a part; defect vertices are mapped to
vertices of a finite host (parts A_0..A_{k-1}, P={u,v,w}).  A class of colour c attached to a group g of
defect vertices needs a large common neighbourhood of g in A_c.
UNSAT  <=>  F does not embed (for T large) in the blown-up host."""
import sys, itertools
from pysat.solvers import Cadical153
def build(k):
    """returns classes, class edges, defect vertices, attachments (defect,class), defect edges"""
    C=[];CE=set();D=[];AT=set();DE=set()
    def cl(name,nb=()):
        C.append(name)
        for b in nb: CE.add((name,b))
        return name
    Z=[None]+[cl(('Z',j)) for j in range(1,k+1)]
    for i,j in itertools.combinations(range(1,k+1),2): CE.add((Z[i],Z[j]))
    m=6
    Q=[None]+[cl(('Q',i)) for i in range(1,m+1)]
    for i,j in itertools.combinations(range(1,m+1),2): CE.add((Q[i],Q[j]))
    for i in range(1,m+1):
        for l in range(m+1,k+1): CE.add((Q[i],Z[l]))
    cnt=[0]
    R2={}
    for i in range(1,m+1):
        R2[i]=cl(('R2',i),[Q[i]]+[Z[l] for l in range(3,k+1)])
    def new(site,kind,j,group):
        """class with on-colour j; kind 'Z': off-colour j, 'R': off-colour 1 (j>=2), 'S': on 1, off 2"""
        cnt[0]+=1; nm=(kind,site,j,cnt[0])
        if kind=='Z': cl(nm,[Z[l] for l in range(1,k+1) if l!=j])
        if kind=='R': cl(nm,[Q[site]]+[Z[l] for l in range(2,k+1) if l!=j])
        if kind=='S': cl(nm,[R2[site]]+[Z[l] for l in range(3,k+1)])
        for x in group: AT.add((x,nm))
    def dv(*a): D.append(a); return a
    def own(site,x,colours,off):
        """own classes of x with the on-colours given, none of off-colour `off`"""
        for j in colours:
            if j!=off: new(site,'Z',j,[x])
            else: new(site,'S' if j==1 else 'R',j,[x])
    allc=range(1,k+1)
    # site 1: 4 disjoint internal edges in each of 4 parts
    for j in range(1,5):
        for s in range(4):
            x=dv(1,'x',j,s);y=dv(1,'y',j,s);DE.add((x,y))
            own(1,x,[l for l in allc if l!=j],j)
            own(1,y,[l for l in allc if l!=j],2 if j==1 else 1)
    # site 2: 4 disjoint K_{1,3} in one part
    for s in range(4):
        c=dv(2,'c',s);own(2,c,range(2,k+1),1)
        for t in range(3):
            z=dv(2,'l',s,t);DE.add((c,z));own(2,z,range(2,k+1),2)
    # site 3: a, edge xy, common classes 2..k ; site 4: a, path x c y
    a,x,y=dv(3,'a'),dv(3,'x'),dv(3,'y');DE|={(a,x),(a,y),(x,y)}
    for j in range(2,k+1): new(3,'R' if j<=4 else 'Z',j,[a,x,y])
    new(3,'S',1,[a])
    a,x,c,y=dv(4,'a'),dv(4,'x'),dv(4,'c'),dv(4,'y');DE|={(a,x),(a,y),(x,c),(c,y)}
    for j in range(2,k+1): new(4,'R' if j<=4 else 'Z',j,[a,x,c,y])
    new(4,'S',1,[a])
    # site 5: a,b, edge xy in common nbhd, common classes 5..k
    a,b,x,y=dv(5,'a'),dv(5,'b'),dv(5,'x'),dv(5,'y');DE|={(a,x),(a,y),(b,x),(b,y),(x,y)}
    for j in range(5,k+1): new(5,'Z',j,[a,b,x,y])
    own(5,a,range(1,5),1);own(5,b,range(1,5),1)
    # site 6: triangle of positive vertices
    tr=[dv(6,t) for t in range(3)]
    for p,q in itertools.combinations(tr,2): DE.add((p,q))
    for t in range(3): own(6,tr[t],allc,t+1)
    return C,CE,D,AT,DE
def host(k,extra=(),mod=None):
    """parts 0,1,2 carry triangles, cell i of each triangle belongs to N(P_i). extra: edges inside P."""
    V=[]
    for j in range(k):
        for t in range(6):
            if j<3:
                for i in range(3): V.append((j,t,i))
            else: V.append((j,t))
    P=['u','v','w']
    see={p:{j:({i} if j<3 else {None}) for j in range(k)} for i,p in enumerate(P)}
    adj=set()
    if mod: mod(see,adj)
    def ad(a,b):
        if a in P and b in P: return frozenset((a,b)) in extra
        if a in P: a,b=b,a
        if b in P: return (a[2] if len(a)==3 else None) in see[b][a[0]]
        if a[0]!=b[0]: return True
        if frozenset((a,b)) in adj: return True
        return len(a)==3 and a!=b and a[1]==b[1]
    def common(g,c):
        S=None
        for p in set(g):
            if p in P: S=see[p][c] if S is None else S&see[p][c]
            elif p[0]==c: return False
        return S is None or len(S)>0
    return V+P,ad,common,P
def solve_site(k,site,pi,extra=(),mod=None):
    """Can site `site` be switched on, when Z_j has colour pi[j-1]?  site=0: only the classes, no defect vertices:
    then the solver is asked for a colouring in which NO or TWO selectors Q_i share the colour of Z_1."""
    C,CE,D,AT,DE=build(k); V,ad,common,P=host(k,extra,mod)
    D=[x for x in D if x[0]==site]; Ds=set(D)
    AT=[(x,q) for x,q in AT if x in Ds]; DE=[(x,y) for x,y in DE if x in Ds]
    s=Cadical153(); n=0; c={}; d={}
    for q in C:
        for j in range(k): n+=1;c[q,j]=n
        s.add_clause([c[q,j] for j in range(k)])
        for i,j in itertools.combinations(range(k),2): s.add_clause([-c[q,i],-c[q,j]])
    for a,b in CE:
        for j in range(k): s.add_clause([-c[a,j],-c[b,j]])
    for j in range(1,k+1): s.add_clause([c[('Z',j),pi[j-1]]])
    s.add_clause([c[('Q',site),pi[0]]])
    for x in D:
        for h in V: n+=1;d[x,h]=n
        s.add_clause([d[x,h] for h in V])
        for h,g in itertools.combinations(V,2): s.add_clause([-d[x,h],-d[x,g]])
    for h in V:
        for x,y in itertools.combinations(D,2): s.add_clause([-d[x,h],-d[y,h]])
    for x,y in DE:
        for h in V:
            s.add_clause([-d[x,h]]+[d[y,g] for g in V if g!=h and ad(h,g)])
            s.add_clause([-d[y,h]]+[d[x,g] for g in V if g!=h and ad(h,g)])
    grp={}
    for x,q in AT: grp.setdefault(q,[]).append(x)
    for q,g in grp.items():
        for x in g:
            for h in V:
                for j in range(k):
                    if not common([h],j): s.add_clause([-d[x,h],-c[q,j]])
        for x,y in itertools.permutations(g,2):
            for h,h2 in itertools.combinations(P,2):
                for j in range(k):
                    if not common([h,h2],j): s.add_clause([-d[x,h],-d[y,h2],-c[q,j]])
    return s.solve()
def selector_ok(k):
    """exactly one Q_i has the colour of Z_1 (Z_j -> j)"""
    C,CE,D,AT,DE=build(k); s=Cadical153(); q=[('Z',j) for j in range(1,k+1)]+[('Q',i) for i in range(1,7)]
    c={(a,j):1+k*t+j for t,a in enumerate(q) for j in range(k)}
    for a in q: s.add_clause([c[a,j] for j in range(k)])
    for a,b in CE:
        if a in q and b in q:
            for j in range(k): s.add_clause([-c[a,j],-c[b,j]])
    for j in range(1,k+1):
        s.add_clause([c[('Z',j),j-1]])
        for l in range(k):
            if l!=j-1: s.add_clause([-c[('Z',j),l]])
    s.add_clause([-c[('Q',i),0] for i in range(1,7)])
    return not s.solve()      # none on is impossible; two on impossible since the Q_i are pairwise joined
def off_ok(k):
    """every site has a proper colouring of its defect vertices when it is off (explicit colouring)"""
    C,CE,D,AT,DE=build(k)
    for on in range(1,7):
        col={}
        for q in C:
            t=q[0]
            if t=='Z' and len(q)==2: col[q]=q[1]
            elif t=='Z': col[q]=q[2]
        order=[i for i in range(1,7) if i!=on]
        col[('Q',on)]=1
        for i,cc in zip(order,range(2,7)): col[('Q',i)]=cc
        for q in C:
            t=q[0]
            if t=='R2': col[q]=2 if q[1]==on else 1
            if t=='R': col[q]=q[2] if q[1]==on else 1
            if t=='S': col[q]=1 if q[1]==on else 2
        assert all(col[a]!=col[b] for a,b in CE)
        phi={}
        for x in D:
            i=x[0]
            if i==1: phi[x]=x[2] if x[1]=='x' else (2 if x[2]==1 else 1)
            if i==2: phi[x]=1 if x[1]=='c' else 2
            if i==3: phi[x]={'x':2,'y':3,'a':4}[x[1]]
            if i==4: phi[x]={'x':2,'y':2,'a':3,'c':3}[x[1]]
            if i==5: phi[x]={'x':2,'y':3,'a':1,'b':1}[x[1]]
            if i==6: phi[x]=x[1]+1
        assert all(phi[x]!=phi[y] for x,y in DE if x[0]!=on)
        assert all(phi[x]!=col[q] for x,q in AT if x[0]!=on)
    return True
def patterns(k):
    for S in itertools.combinations(range(k),3):
        pi=[None]*k
        for a,b in zip(S,range(3)): pi[a]=b
        r=iter(range(3,k))
        yield [p if p is not None else next(r) for p in pi]
def embeds(k,extra=(),mod=None,allp=False):
    for i in (3,4,5,6,2,1):
        for pi in (itertools.permutations(range(k)) if allp else patterns(k)):
            if solve_site(k,i,list(pi),extra,mod): return True,i
    return False
if __name__=='__main__':
    k=int(sys.argv[1]) if len(sys.argv)>1 else 7
    uv=frozenset('uv');uw=frozenset('uw');vw=frozenset('vw')
    pr=lambda *a:print(*a,flush=True)
    pr('k',k,'selector',selector_ok(k),'off-colourings',off_ok(k))
    pr('G0 (expect False)',embeds(k))
    for e in (uv,uw,vw): pr('G0 +',''.join(sorted(e)),'(expect False)',embeds(k,{e}))
    pr('must embed: G0+triangle uvw   ',embeds(k,{uv,uw,vw}))
    def m1(see,adj): adj.add(frozenset(((3,0),(3,1))))
    pr('must embed: +1 internal edge in a 4th part',embeds(k,(),m1))
    def m2(see,adj): see['u'][0]={0,1}
    pr('must embed: u sees two cells of part 0',embeds(k,(),m2))
    def m3(see,adj): see['v'][0]={0}
    pr('must embed: u,v same cell in part 0',embeds(k,(),m3))
    def m4(see,adj): adj.add(frozenset(((0,0,0),(0,1,1))))
    pr('must embed: a typical vertex of own degree 3',embeds(k,(),m4))
