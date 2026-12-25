# G?o~f_ (n=8) over Q, stage 2: the 42 lowest-degree copies cut out (after saturation) the hypersurface h=0 (stage 1, g2.py 0 42).
# Here: reduce all 2520 copy polynomials modulo h, keep the nonzero ones, take k of lowest degree, add h, saturate by all brackets.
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
h='y4*x6-y5*x6+x4*y6-x5*y6-y4*x7+y5*x7-x4*y7+x5*y7'
bb=sorted({str(d) for d in D},key=len)
S=f'LIB "elim.lib";ring r={ch},({",".join(names)}),dp;option(redSB);ideal H=std({h});ideal I={",".join(map(str,L))};I=reduce(I,H);I=simplify(I,2+4+8);print("nonzero after reduction: "+string(size(I)));'
S+=f'intvec dd;int i;ideal J;for(i=1;i<=size(I);i++){{if(deg(I[i])<=6){{J=J,I[i];}}}};print("deg<=6: "+string(size(J)));'
S+=f'J=simplify(J,2);if(size(J)>{k}){{J=J[1..{k}];}};ideal G=std(H+J);print(dim(G));'
for s in bb: S+=f'if(size(G)>1 or G[1]!=1){{G=std(sat(G,ideal({s}))[1]);print("{s} "+string(dim(G))+" "+string(size(G))+" t="+string(timer));}}'
S+='print("final dim "+string(dim(G)));if(size(G)<60){G;}quit;'
p=subprocess.Popen(['Singular','-q'],stdin=subprocess.PIPE,text=True);p.communicate(S)
