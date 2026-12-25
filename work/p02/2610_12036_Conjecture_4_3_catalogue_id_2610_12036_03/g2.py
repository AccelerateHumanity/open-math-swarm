# G?o~f_ (n=8): all 2520 labelled copies; take the k lowest-degree polynomials; saturate by all brackets.
import sys,itertools,subprocess
from gb import *
ch=int(sys.argv[1]);k=int(sys.argv[2])
G=nx.from_graph6_bytes(b'G?o~f_')
ctx,names,P,B=setup(8)
D=[]
for a,b,c in itertools.combinations(P,3):
    d=a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
    if d.total_degree()>0:D.append(d)
def strip(p):
    for d in D:
        while True:
            q,r=divmod(p,d)
            if r!=0:break
            p=q
    return p
seen=set();L=[]
for s in itertools.permutations(range(8)):
    E=frozenset(frozenset((s[a],s[b])) for a,b in G.edges())
    if E in seen:continue
    seen.add(E);L.append(strip(f(ctx,P,B,[tuple(e) for e in E])))
print('copies',len(L),flush=True)
L.sort(key=lambda p:(p.total_degree(),len(p)));L=L[:k]
bb=sorted({str(d) for d in D},key=len)
S=f'LIB "elim.lib";ring r={ch},({",".join(names)}),dp;option(redSB);ideal I={",".join(map(str,L))};ideal G=std(I);print(dim(G));'
for s in bb: S+=f'if(size(G)>1 or G[1]!=1){{G=std(sat(G,ideal({s}))[1]);print("{s} "+string(dim(G))+" "+string(size(G))+" t="+string(timer));}}'
S+='print(dim(G));if(size(G)<60){G;}quit;'
open(f'g2_{ch}_{k}.sing','w').write(S)
p=subprocess.Popen(['Singular','-q'],stdin=subprocess.PIPE,text=True);p.communicate(S)
