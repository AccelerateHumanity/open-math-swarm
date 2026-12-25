"""Z-periodic two-ended graphs: want connected, no cut vertex separating, geodetic."""
from geo import *
import networkx as nx
def comps(k,E,W,v):
    g=nx.Graph(); g.add_nodes_from((a,i) for a in range(-W,W+1) for i in range(k))
    for i,j,h in E:
        for a in range(-W,W+1):
            if -W<=a+h<=W: g.add_edge((a,i),(a+h,j))
    if v: g.remove_node(v)
    return list(nx.connected_components(g))
def run(k,D,Vmax,tmax=600,minsym=True):
    G=Z(); V=list(range(-Vmax,Vmax+1)); s=Search(G,k,V,D); t=time.time(); it=0; W=8
    print('k',k,'D',D,'vars',s.n,'clauses',s.ncl,flush=True)
    while s.S.solve():
        it+=1; E=s.model(); bad=False
        for v in [None]+[(0,i) for i in range(k)]:
            cs=comps(k,E,W,v)
            # ignore boundary artefacts: keep only the parts meeting the core; extend by union of boundary comps
            left=[c for c in cs if any(a<=-W+Vmax for a,i in c)]
            right=[c for c in cs if any(a>=W-Vmax for a,i in c)]
            # partitions: each component c alone vs rest, only valid if c or complement extension is known
            for c in cs:
                # c finite inside or c = everything periodic; use extension: vertices beyond window follow translate-periodicity only if c touches one side
                cl=[]
                L=any(a<=-W+Vmax for a,i in c); Rr=any(a>=W-Vmax for a,i in c)
                if L or Rr: continue
                for i,j,h in s.e:
                    for a in range(-W+Vmax,W-Vmax+1):
                        p=(a,i);q=(a+h,j)
                        if p in c and q not in c and q!=v: cl.append(s.e[(i,j,h)]);break
                s.cl(sorted(set(cl))); bad=True
            if bad: continue
            # now only comps touching boundary. merge all left-touching not right / right-touching.
            LL=set().union(*[c for c in left]) if left else set()
            if not any(c in right for c in left):
                # ends separated by v
                cl=set()
                for (i,j,h),x in s.e.items():
                    for a in range(-W+Vmax,W-Vmax+1):
                        p=(a,i);q=(a+h,j)
                        if p in LL and q not in LL and q!=v and p!=v: cl.add(x);break
                s.cl(sorted(cl)); bad=True
            elif v is None and len(cs)>1 and len([c for c in cs if len(c)>2*W/ (2*Vmax*k)])>1:
                # several periodic components: isolate one
                core=lambda c:frozenset((a,i) for a,i in c if abs(a)<=2)
                c=max(cs,key=len)
                cl=set()
                for (i,j,h),x in s.e.items():
                    for a in range(-2,3):
                        p=(a,i);q=(a+h,j)
                        if p in c and q not in c: cl.add(x)
                if cl: s.cl(sorted(cl)); bad=True
        if not bad:
            r=check(G,k,E,30)
            print('CAND',E,'fails at',r,'iter',it,round(time.time()-t),flush=True)
            if r is None: return E
            return 'needs D>=%s'%r
        if time.time()-t>tmax: print('timeout',it); return 'TO'
    print('UNSAT k',k,'D',D,'iters',it,round(time.time()-t,1),flush=True); return None
if __name__=='__main__':
    ks=int(sys.argv[1]); Vm=int(sys.argv[2])
    for k in range(1,ks+1):
        D=2
        while D<14:
            r=run(k,D,Vm)
            if isinstance(r,str) and r.startswith('needs'): D=int(r.split('=')[1]); continue
            if r=='TO': break
            if r is None: break
            print('HIT!!',k,r,flush=True); sys.exit()
