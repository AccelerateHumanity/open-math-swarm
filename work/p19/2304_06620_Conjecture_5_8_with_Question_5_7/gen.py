# asymmetric solutions in general finite abelian groups: is U=S\(-S) always one coset of Stab(S)? odd |S|?
import sys, itertools
from pysat.solvers import Cadical153
def run(mods,cap=3000):
    G=list(itertools.product(*map(range,mods)));v={g:i+1 for i,g in enumerate(G)}
    ad=lambda a,b:tuple((x+y)%m for x,y,m in zip(a,b,mods)); ne=lambda a:tuple(-x%m for x,m in zip(a,mods))
    s=Cadical153();s.add_clause([v[G[0]]])
    for p in G:
        for q in G:
            P=ad(p,q);D=ad(p,ne(q));E=ne(D)
            s.add_clause([-v[p],-v[q],v[P],v[D]]);s.add_clause([-v[p],-v[q],v[P],v[E]])
    # asymmetry
    n=len(G);aux=[]
    for g in G:
        n+=1;aux.append(n);s.add_clause([-n,v[g]]);s.add_clause([-n,-v[ne(g)]])
    s.add_clause(aux)
    cnt=odd=bad=noref=0
    while cnt<cap and s.solve():
        m=set(x for x in s.get_model() if x>0);S={g for g in G if v[g] in m};cnt+=1
        s.add_clause([-v[g] if g in S else v[g] for g in G])
        U={g for g in S if ne(g) not in S};H={h for h in G if all(ad(x,h) in S for x in S)}
        u=next(iter(U))
        if {ad(u,h) for h in H}!=U:
            bad+=1
            if bad<3: print("  notcoset",sorted(S),"U",U)
        if len(S)%2:
            odd+=1
            if odd<3: print("  ODD",sorted(S))
        if not any(all(ad(z,ne(x)) in S for x in S) for z in G): noref+=1
    print(mods,"asym",cnt,"odd",odd,"U-not-coset",bad,"no reflection",noref,flush=True)
for a in sys.argv[1:]: run(tuple(map(int,a.split('x'))))
