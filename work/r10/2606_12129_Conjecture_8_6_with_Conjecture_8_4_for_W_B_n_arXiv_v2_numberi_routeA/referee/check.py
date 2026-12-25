"""Independent referee check. Generic Coxeter code: elements = signed perms (window i->w(i)), length by BFS,
reflections = conjugates of generators, parabolic factorisation by left descents. No code shared with ../core.py."""
import sys, itertools
from pysat.solvers import Cadical153
class G:
    def __init__(s,n,typ):
        s.n=n; idt=tuple(range(1,n+1)); g=[]
        for i in range(n-1):
            t=list(idt); t[i],t[i+1]=t[i+1],t[i]; g.append(tuple(t))
        if typ=='B': g.append(idt[:-1]+(-n,))
        s.g=g; s.id=idt; s.l={idt:0}; lay=[idt]
        while lay:
            nx=[]
            for w in lay:
                for x in g:
                    u=s.m(w,x)
                    if u not in s.l: s.l[u]=s.l[w]+1; nx.append(u)
            lay=nx
        s.w0=max(s.l,key=s.l.get)
        R=set(g); st=list(g)
        while st:
            r=st.pop()
            for x in g:
                u=s.m(s.m(x,r),x)
                if u not in R: R.add(u); st.append(u)
        s.R=R
    def m(s,a,b): return tuple(a[x-1] if x>0 else -a[-x-1] for x in b)
    def fac(s,w,J):   # w=a.b, a in W_J, b min in W_J w
        a=s.id; b=w; ch=True
        while ch:
            ch=False
            for j in J:
                u=s.m(s.g[j],b)
                if s.l[u]<s.l[b]: b=u; a=s.m(a,s.g[j]); ch=True
        return a,b
    def sort(s,om,w):
        out=[];u=w
        for p,i in enumerate(om):
            x=s.m(s.g[i-1],u)
            if s.l[x]<s.l[u]: out.append(p);u=x
        assert u==s.id
        return frozenset(out)
def enum(W,E):
    S=set(E); up={v:[w for r in W.R for w in [W.m(v,r)] if w in S and W.l[w]==W.l[v]+1] for v in E}
    dn={v:[] for v in E}; var={}
    for v in E:
        for w in up[v]: dn[w].append(v); var[v,w]=len(var)+1
    weak={(v,W.m(v,x)) for v in E for x in W.g if W.m(v,x) in S and W.l[W.m(v,x)]>W.l[v]}
    cl=[[var[e]] for e in weak]; nv=len(var)
    for U,D in ((up,0),(dn,1)):
        e=(lambda a,b:var[a,b]) if not D else (lambda a,b:var[b,a])
        for z in E:
            for a,b in itertools.combinations(U[z],2):
                gs=[]
                for c in set(U[a])&set(U[b]):
                    nv+=1; gs.append(nv); cl+=[[-nv,e(a,c)],[-nv,e(b,c)],[nv,-e(a,c),-e(b,c)]]
                cl.append([-e(z,a),-e(z,b)]+gs)      # only rhombus existence (necessary)
    s=Cadical153(bootstrap_with=cl); res=[]
    while s.solve():
        M=s.get_model(); sol=frozenset(k for k,x in var.items() if M[x-1]>0)
        res.append(sol); bl=[-x if M[x-1]>0 else x for k,x in var.items() if k not in weak]
        if not bl: break
        s.add_clause(bl)
    return res,weak,var
def distributive(W,E,sol):
    """Birkhoff: join-irreducibles below w; must embed as all lower sets"""
    lo={v:[] for v in E}
    for v,w in sol: lo[w].append(v)
    below={}
    for w in sorted(E,key=W.l.get): below[w]=frozenset([w]).union(*[below[v] for v in lo[w]])
    JI=[w for w in E if len(lo[w])==1]; js=set(JI)
    s={w:below[w]&js for w in E}
    if len(set(s.values()))<len(E): return False
    # order iso onto image & image = all lower sets of JI
    lows={frozenset()}; st=[frozenset()]
    while st:
        I=st.pop()
        for p in JI:
            if p not in I and (below[p]&js)-{p}<=I:
                K=I|{p}
                if K not in lows:
                    lows.add(K); st.append(K)
                    if len(lows)>len(E): return False
    return lows==set(s.values()) and all(s[v]<s[w] and len(s[w])==len(s[v])+1 for v,w in sol)
if __name__=='__main__':
    for n in (3,4,5):
        W=G(n,'A'); E=list(W.l); r,_,_=enum(W,E); print('S',n,len(r),'distributive',all(distributive(W,E,x) for x in r),flush=True)
    for n in (3,4,5):
        W=G(n,'B'); E=list(W.l); r,weak,var=enum(W,E)
        F={k:{v:W.fac(v,[i for i in range(n) if i!=k-1]) for v in E} for k in range(1,n+1)}
        cnt={}
        for x in r:
            ok=[k for k in F if all((F[k][v][0]==F[k][w][0]) or (F[k][v][1]==F[k][w][1]) for v,w in x)]
            assert len(ok)==1; k=ok[0]; cnt[k]=cnt.get(k,0)+1
            if n<5: # product check, edge by edge
                Ja={(F[k][v][0],F[k][w][0]) for v,w in x if F[k][v][1]==F[k][w][1]}
                Jb={(F[k][v][1],F[k][w][1]) for v,w in x if F[k][v][0]==F[k][w][0]}
                A={a for a,_ in F[k].values()}; B={b for _,b in F[k].values()}
                assert len(x)==len(Ja)*len(B)+len(Jb)*len(A)
        print('B',n,len(r),'roots',sorted(cnt.items()),'distributive',all(distributive(W,E,x) for x in r) if n<5 else 'skipped',flush=True)
    for n in range(2,7):
        W=G(n,'B')
        for k in range(1,n+1):
            E=[v for v in W.l if all(W.l[W.m(W.g[j],v)]>W.l[v] for j in range(n) if j!=k-1)]
            r,weak,var=enum(W,E)
            pi=[a for i in range(1,k+1) for a in list(range(k,n))+list(range(n,i-1,-1))]
            om=[a for j in range(k,n) for a in range(j,j-k,-1)]+[a for i in range(1,k+1) for a in range(n,i-1,-1)]
            T=set()
            for o in (pi,om):
                so={v:W.sort(o,v) for v in E}
                T.add(frozenset(e for e in var if so[e[0]]<so[e[1]]))
                assert max(W.l[v] for v in E)==len(o)
                # covers of the sorting order are length one steps
                assert all(any(so[u]<so[v] and len(so[u])==len(so[v])-1 for u in E) for v in E if v!=W.id) if len(E)<200 else True
            assert T==set(r),(n,k,len(r),len(T)); assert all(distributive(W,E,x) for x in r); assert len(r)==(1 if k in(1,n) else 2)
        print('quotients B',n,'all k: SAT solutions == sorting orders (i),(ii); distributive',flush=True)
