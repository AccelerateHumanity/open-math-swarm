"""Independent test of the proof for crystallographic types, from matrix mutation only.
For every seed t0 the orientation O(t0) (edge t->t' if the c-vector is positive) is computed from B_{t0};
checked: fan facts (normals/one-sidedness), O(mu_k t0) = flip of O(t0) at atom k, lattice + polygons,
Construction 7.7 read from O(t0) gives sign and |b_ij b_ji| of B_{t0} (so part (3)), weighted quiver mutation (Def 7.12)."""
import sys, itertools
from math import gcd
from collections import Counter
from verify_h import adj,closure,check,cox
def weights(t):
    n,E=cox(t) if t[0]!='G' else (2,{(0,1):6}); d=[1]*n
    if t[0]=='B': d[0]=2
    if t[0]=='C': d=[2]*n; d[0]=1
    if t[0]=='F': d=[1,1,2,2]
    if t[0]=='G': d=[1,3]
    return n,(cox('B'+t[1:])[1] if t[0]=='C' else E),d
def mutB(B,k):
    n=len(B); p=lambda x:max(x,0)
    return tuple(tuple(-B[i][j] if k in(i,j) else B[i][j]+p(B[i][k])*p(B[k][j])-p(-B[i][k])*p(-B[k][j]) for j in range(n)) for i in range(n))
def mut(B,C,G,k):
    n=len(B); e=1 if all(C[i][k]>=0 for i in range(n)) else -1
    assert all(e*C[i][k]>=0 for i in range(n))
    C2=[[-C[i][k] if j==k else C[i][j]+C[i][k]*max(e*B[k][j],0) for j in range(n)] for i in range(n)]
    G2=[[(-G[i][k]+sum(G[i][l]*max(-e*B[l][k],0) for l in range(n))) if j==k else G[i][j] for j in range(n)] for i in range(n)]
    return mutB(B,k),C2,G2
def explore(B,d):
    """returns seeds as frozenset of g-vectors, edges with c-vector, one labelled B per seed"""
    n=len(B); I=[[int(i==j) for j in range(n)] for i in range(n)]
    key=lambda G: frozenset(zip(*G))
    s={key(I):((),B,I,I)}; q=[key(I)]; edges={}
    for x in q:
        path,Bt,C,G=s[x]
        for i in range(n):   # duality G^T D C = D ; one-sidedness of cones
            assert all(sum(G[l][i]*d[l]*C[l][j] for l in range(n))==(d[i] if i==j else 0) for j in range(n))
            assert all(v>=0 for v in G[i]) or all(v<=0 for v in G[i])
        for k in range(n):
            r=mut(Bt,C,G,k); y=key(r[2]); c=tuple(C[i][k] for i in range(n))
            edges[(x,y)]=c
            if y not in s: s[y]=(path+(k,),)+r; q.append(y)
    return s,edges
def quivermut(nq,d,k):
    n=len(d); q=[r[:] for r in nq]; g=lambda a,b:gcd(d[a],d[b])
    for i in range(n):
        for j in range(n):
            if k not in(i,j) and i!=j and nq[i][k]*nq[k][j]:
                num=nq[i][k]*nq[k][j]*g(i,j)*d[k]; den=g(i,k)*g(k,j); assert num%den==0; q[i][j]+=num//den
    for i in range(n): q[i][k],q[k][i]=nq[k][i],nq[i][k]
    for i in range(n):
        for j in range(n):
            m=min(q[i][j],q[j][i]); q[i][j]-=m; q[j][i]-=m
    return q
def quiver(B,d): # b_xy = n_xy d_y/gcd  (x->y iff b_xy>0)
    n=len(d); Q=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if B[i][j]>0: a=B[i][j]*gcd(d[i],d[j]); assert a%d[j]==0; Q[i][j]=a//d[j]
    return Q
def lab(Q,d): return {(i,j):{1:3,2:4,3:6}[max(d[i],d[j])//min(d[i],d[j])] for i in range(len(d)) for j in range(len(d)) if Q[i][j]}
for t in sys.argv[1:]:
    n,E,d=weights(t)
    B=[[0]*n for _ in range(n)]
    for (i,j) in E: g=gcd(d[i],d[j]); B[i][j]=d[j]//g; B[j][i]=-d[i]//g
    B=tuple(map(tuple,B))
    s0,_=explore(B,d); cnt=Counter(); npart3=0
    paths={x:v[0] for x,v in s0.items()}
    # canonical names of seeds: g-vectors w.r.t. the first seed; relate every base by replaying paths
    names=list(s0); num={x:i for i,x in enumerate(names)}
    def orient(x):
        """O(x) with vertices named globally; walk the exchange graph from x and from the first seed in parallel"""
        _,B0,C0,G0=s0[x]; I=[[int(i==j) for j in range(n)] for i in range(n)]
        key=lambda G: frozenset(zip(*G))
        seen={x:(B0,I,I,C0,G0)}; q=[x]; cov=set(); at={}
        for y in q:
            Bt,C,G,CC,GG=seen[y]
            for k in range(n):
                b2,c2,g2=mut(Bt,C,G,k); _,cc,gg=mut(Bt,CC,GG,k); z=key(gg)
                if y==x: at[k]=num[z]
                if all(C[i][k]>=0 for i in range(n)): cov.add((num[y],num[z]))
                else: cov.add((num[z],num[y]))
                if z not in seen: seen[z]=(b2,c2,g2,cc,gg); q.append(z)
        assert len(seen)==len(names) and len(cov)==len(names)*n//2
        return cov,at
    O={x:orient(x) for x in names}
    for x in names:
        cov,at=O[x]; Bx=s0[x][1]; N=len(names); o,_=adj(N,cov); U=closure(N,o)
        assert U[num[x]]==(1<<N)-1
        check(N,list(cov),n,cnt)
        inv={u:a for a,u in enumerate(U)}
        def read(o,U,inv,at):
            L={}
            for i,j in itertools.permutations(range(n),2):
                top=inv[U[at[i]]&U[at[j]]]; l=1; v=at[i]
                while v!=top: v=[w for w in o[v] if U[w]>>top&1][0]; l+=1
                if l>=3: L[(i,j)]=l
            return L
        Q=quiver(Bx,d); assert read(o,U,inv,at)==lab(Q,d)      # Construction 7.7 = B(Q)
        for k in range(n):
            y=names[at[k]]; Bup=U[at[k]]
            fl={(v,u) if (Bup>>v&1) and not Bup>>u&1 else (u,v) for u,v in cov}
            assert fl==O[y][0]                                  # change of seed = flip at the atom
            Q2=quivermut(Q,d,k); assert Q2==quiver(mutB(Bx,k),d)
            of,_=adj(N,fl); Uf=closure(N,of); invf={u:a for a,u in enumerate(Uf)}
            atf={}                                              # atoms of the flip, labelled by the exchanged variable
            for j in range(n):
                _,B0,C0,G0=s0[x]; b,c,g=mut(B0,C0,G0,k); atf[j]=num[frozenset(zip(*mut(b,c,g,j)[2]))]
            assert read(of,Uf,invf,atf)==lab(Q2,d); npart3+=1
    print(t,"seeds",len(names),"polygons",dict(cnt),"part (3) checked for",npart3,"flips: OK",flush=True)
