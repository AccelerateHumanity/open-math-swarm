"""Independent check of the criterion. For a finite chain ring R (Z/p^l, F_p[t]/t^l, F_4[t]/t^2), work with B-orbits on G/B.
dim End(Ind chi) = number of B-orbits on G/B carrying a nonzero f with f(b g b')=chi(b)f(g)chi(b').
The orbits are found by BFS with generators of B; the loop relations give vectors in (R^*)^n that chi must kill.
Then ALL character tuples are compared with 'restrictions to 1+pi^(l-1)R pairwise distinct'.
This does not use the matrices b, b' of the proof; those are tested in explicit_elements.py."""
import itertools, sys, time, cmath
def zmod(p,l):
    q=p**l
    return dict(name=f"Z/{q}",N=q,add=[[(a+b)%q for b in range(q)] for a in range(q)],mul=[[a*b%q for b in range(q)] for a in range(q)],pi=p%q,l=l)
def poly(F,l,name):          # F[t]/t^l, F=(k,add,mul)
    k,fa,fm=F; els=list(itertools.product(range(k),repeat=l)); ix={e:i for i,e in enumerate(els)}
    # index 0 must be zero, one gets relabelled below
    def mu(a,b):
        r=[0]*l
        for i in range(l):
            for j in range(l-i): r[i+j]=fa[r[i+j]][fm[a[i]][b[j]]]
        return tuple(r)
    return dict(name=name,N=len(els),add=[[ix[tuple(fa[x][y] for x,y in zip(a,b))] for b in els] for a in els],
      mul=[[ix[mu(a,b)] for b in els] for a in els],pi=ix[tuple(int(i==1) for i in range(l))],l=l,one=ix[tuple(int(i==0) for i in range(l))])
def Fp(p): return (p,[[(a+b)%p for b in range(p)] for a in range(p)],[[a*b%p for b in range(p)] for a in range(p)])
F4=(4,[[a^b for b in range(4)] for a in range(4)],[[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]])
def chars(R):
    M=R['mul']; one=R['one']; U=[a for a in range(R['N']) if one in M[a]]
    def order(a):
        k=1;x=a
        while x!=one: x=M[x][a];k+=1
        return k
    from math import lcm
    e=1
    for u in U: e=lcm(e,order(u))
    gens=[];span={one}
    for u in U:
        if u not in span:
            gens.append(u); 
            S=set(span)
            while True:
                T=S|{M[x][g] for x in S for g in gens}
                if T==S: break
                S=T
            span=S
    out=[]
    for im in itertools.product(range(e),repeat=len(gens)):
        c={one:0}; st=[one]; ok=True
        while st and ok:
            x=st.pop()
            for g,i in zip(gens,im):
                y=M[x][g]; v=(c[x]+i)%e
                if y in c:
                    if c[y]!=v: ok=False;break
                else: c[y]=v; st.append(y)
        if ok: out.append(c)
    assert len(out)==len(U)
    return U,e,out
def run(R,n):
    R.setdefault('one',1); t0=time.time()
    A,M,one,N=R['add'],R['mul'],R['one'],R['N']; zero=0
    neg=[next(b for b in range(N) if A[a][b]==zero) for a in range(N)]
    U,e,X=chars(R); inv={u:next(v for v in U if M[u][v]==one) for u in U}; US=set(U)
    def cn(cols):
        # eliminate repeatedly until stable (elimination by column k may refill pivot row of column <k only if that column is nonzero there)
        tot=[one]*n; cur=cols
        for _ in range(n+2):
            cur=[list(c) for c in cur]; piv=[]
            for j in range(n):
                c=cur[j]
                for _2 in range(n):
                    for r,pc in piv:
                        x=c[r]
                        if x!=zero: y=neg[x]; c=[A[a][M[y][b]] for a,b in zip(c,pc)]
                    if all(c[r]==zero for r,_ in piv): break
                else: raise Exception("no convergence")
                r=next(r for r in range(n-1,-1,-1) if c[r] in US); u=c[r]
                c=[M[inv[u]][a] for a in c]; tot[j]=M[tot[j]][u]; piv.append((r,c)); cur[j]=c
            break
        return tuple(map(tuple,cur)),tuple(tot)
    def elem(i,x): # row_i += x row_{i+1}
        return lambda c: tuple(A[a][M[x][c[i+1]]] if k==i else a for k,a in enumerate(c))
    def tor(i,u): return lambda c: tuple(M[u][a] if k==i else a for k,a in enumerate(c))
    ones=(one,)*n
    BG=[(elem(i,one),ones) for i in range(n-1)]+[(tor(i,u),tuple(u if k==i else one for k in range(n))) for i in range(n) for u in U if u!=one]
    def sw(i): 
        def f(c): c=list(c); c[i],c[i+1]=c[i+1],c[i]; return tuple(c)
        return f
    WG=[sw(i) for i in range(n-1)]
    I=tuple(tuple(one if i==j else zero for i in range(n)) for j in range(n))
    start,_=cn(I); seen={}; orbits=[]; seeds=[start]
    while seeds:
        s=seeds.pop()
        if s in seen: continue
        seen[s]=ones; loops=set(); st=[s]
        while st:
            g=st.pop(); pg=seen[g]
            for f,db in BG:
                h,dd=cn([f(c) for c in g])      # b g = h b'  => f(h)=chi(b)chi(b')^-1 f(g)
                w=tuple(M[M[a][x]][inv[y]] for a,x,y in zip(pg,db,dd))
                if h not in seen: seen[h]=w; st.append(h)
                else: 
                    v=tuple(M[a][inv[b]] for a,b in zip(w,seen[h]))
                    if v!=ones: loops.add(v)
            for f in WG: seeds.append(cn([f(c) for c in g])[0])
        orbits.append(loops)
    q=sum(1 for _ in [0]) and N//len({M[R['pi']][a] for a in range(N)})
    exp=1
    for k in range(1,n+1): exp*=sum(q**i for i in range(k))
    exp*=(N//q)**(n*(n-1)//2)
    assert len(seen)==exp,(len(seen),exp)
    pl=one
    for _ in range(R['l']-1): pl=M[pl][R['pi']]
    last=sorted({A[one][M[pl][x]] for x in range(N)}); assert len(last)==q
    irr=0
    for ch in itertools.product(range(len(X)),repeat=n):
        cs=[X[c] for c in ch]
        dim=0
        for L in orbits:
            if all(sum(c[a] for c,a in zip(cs,v))%e==0 for v in L): dim+=1
        dis=len({tuple(c[u] for u in last) for c in cs})==n
        assert dim>=1 and (dim==1)==dis,(R['name'],n,ch,dim,dis); irr+=dis
    print(f"GL_{n}({R['name']}): |G/B|={len(seen)}, B-orbits={len(orbits)}, tuples={len(X)**n}, irreducible={irr}, OK, {time.time()-t0:.0f}s",flush=True)
J=[(zmod(2,2),2),(zmod(2,3),2),(zmod(3,2),2),(zmod(3,3),2),(poly(Fp(2),2,"F2[t]/t^2"),2),(poly(Fp(2),3,"F2[t]/t^3"),2),(poly(Fp(3),2,"F3[t]/t^2"),2),
(poly(F4,2,"F4[t]/t^2"),2),(zmod(5,2),2),(zmod(2,2),3),(zmod(2,3),3),(poly(Fp(2),3,"F2[t]/t^3"),3),(zmod(3,2),3),(poly(Fp(3),2,"F3[t]/t^2"),3),(poly(F4,2,"F4[t]/t^2"),3),(zmod(2,2),4)]
for R,n in J: run(R,n)
