# Points 0,1,2,3 = e1,e2,e3,(1,1,1); points 4.. = (Xi,Yi,1).  f_G = determinant of projective rigidity matrix.
# Usage: gb.py graph6 num_random_copies seed char  -> Groebner basis with Singular
import sys,random,subprocess,itertools
import networkx as nx
from flint import fmpz_mpoly_ctx, Ordering
def setup(n):
    m=n-4
    names=[f'{c}{i}' for i in range(4,n) for c in 'xy']
    ctx=fmpz_mpoly_ctx.get(names,Ordering.degrevlex)
    g=ctx.gens(); O=ctx.constant(0); I=ctx.constant(1)
    P=[(I,O,O),(O,I,O),(O,O,I),(I,I,I)]+[(g[2*i],g[2*i+1],I) for i in range(m)]
    B=[((O,I,O),(O,O,I)),((I,O,O),(O,O,I))]+[((I,O,-p[0]),(O,I,-p[1])) for p in P[2:]]
    return ctx,names,P,B
def f(ctx,P,B,edges):
    n=len(P); O=ctx.constant(0)
    dot=lambda a,b:sum((x*y for x,y in zip(a,b)),O)
    rows=[]
    for i,j in edges:
        r={}
        for a,b in((i,j),(j,i)):
            for k in(0,1):
                c=2*a+k
                if c in(0,1,3):continue
                d=dot(B[a][k],P[b])
                if d!=0:r[c]=d
        rows.append(r)
    memo={}
    def det(rs,cs):
        if not rs:return ctx.constant(1)
        key=(rs,cs)
        if key in memo:return memo[key]
        # expand along the sparsest row or column
        best=None
        for a,r in enumerate(rs):
            nz=[c for c in cs if c in rows[r]]
            if best is None or len(nz)<best[0]:best=(len(nz),0,a,nz)
        for b,c in enumerate(cs):
            nz=[a for a,r in enumerate(rs) if c in rows[r]]
            if len(nz)<best[0]:best=(len(nz),1,b,nz)
        res=O
        if best[1]==0:
            a=best[2];r=rs[a]
            for c in best[3]:
                b=cs.index(c);t=rows[r][c]*det(rs[:a]+rs[a+1:],cs[:b]+cs[b+1:])
                res=res+t if (a+b)%2==0 else res-t
        else:
            b=best[2];c=cs[b]
            for a in best[3]:
                t=rows[rs[a]][c]*det(rs[:a]+rs[a+1:],cs[:b]+cs[b+1:])
                res=res+t if (a+b)%2==0 else res-t
        memo[key]=res;return res
    return det(tuple(range(len(rows))),tuple(c for c in range(2*n) if c not in(0,1,3)))
def brackets(ctx,P):
    out=set()
    for a,b,c in itertools.combinations(P,3):
        d=a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
        s=str(d)
        if s not in('1','-1') and str(-d) not in out:out.add(s)
    return sorted(out,key=len)
if __name__=='__main__':
    g6,N,seed,ch=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])
    G=nx.from_graph6_bytes(g6.encode());n=G.number_of_nodes();random.seed(seed)
    ctx,names,P,B=setup(n)
    br=brackets(ctx,P); brp=[]
    for s in br: brp.append(ctx.from_dict({}) if 0 else s)
    D=[]
    for a,b,c in itertools.combinations(P,3):
        d=a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
        if d.total_degree()>0:D.append(d)
    seen=set();pol=[]
    for _ in range(N):
        s=list(range(n));random.shuffle(s)
        E=frozenset(frozenset((s[a],s[b])) for a,b in G.edges())
        if E in seen:continue
        seen.add(E)
        p=f(ctx,P,B,[tuple(e) for e in E])
        assert p!=0
        # strip bracket factors (nonzero because no three points are collinear)
        for d in D:
            while True:
                q,r=divmod(p,d)
                if r!=0:break
                p=q
        pol.append(p)
    pol.sort(key=lambda p:(p.total_degree(),len(p)))
    if len(sys.argv)>5: pol=pol[:int(sys.argv[5])]
    print('polys',len(pol),'smallest',[(p.total_degree(),len(p)) for p in pol[:8]],flush=True)
    if pol[0].total_degree()==0: print('IMMEDIATE CONTRADICTION');sys.exit()
    J=','.join(str(p) for p in pol)
    S=f'LIB "elim.lib";ring r={ch},({",".join(names)}),dp;option(redSB);ideal I={J};ideal G=slimgb(I);print("dim "+string(dim(G))+" size "+string(size(G)));'
    for s in br: S+=f'if(size(G)>1 or G[1]!=1){{G=slimgb(sat(G,ideal({s})));}}'
    S+='print("after saturation dim "+string(dim(G))+" size "+string(size(G)));if(size(G)<20){G;}quit;'
    print(subprocess.run(['Singular','-q'],input=S,capture_output=True,text=True).stdout)
