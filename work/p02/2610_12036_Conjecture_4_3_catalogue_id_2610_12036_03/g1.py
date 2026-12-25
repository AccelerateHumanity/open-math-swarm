# G?o~f_ : structured subsets of copies. roles: 0,1 ~ {4,6,7}; 2,3 ~ {5,6,7}; 4-5.  c,d = roles 6,7
import sys,itertools,subprocess
from gb import *
ch=int(sys.argv[1]);k=int(sys.argv[2])
ctx,names,P,B=setup(8)
def pol(c,d,a,b,x,y):
    E=[(x[0],a),(x[0],c),(x[0],d),(x[1],a),(x[1],c),(x[1],d),(y[0],b),(y[0],c),(y[0],d),(y[1],b),(y[1],c),(y[1],d),(a,b)]
    return f(ctx,P,B,E)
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
L=[]
for c,d in itertools.combinations(range(8),2):
  R=[i for i in range(8) if i not in(c,d)]
  for a,b in itertools.combinations(R,2):
    z=[i for i in R if i not in(a,b)]
    for x in itertools.combinations(z,2):
        y=[i for i in z if i not in x]
        L.append((pol(c,d,a,b,x,y),(c,d,a,b)))
L=[(strip(p),t) for p,t in L]
import collections
print(len(L),collections.Counter((p.total_degree(),len(p)) for p,t in L).most_common(40),flush=True)
L=[p for p,t in sorted(L,key=lambda q:(q[0].total_degree(),len(q[0])))][:k]
bb=sorted({str(d) for d in D},key=len)
S=f'LIB "elim.lib";ring r={ch},({",".join(names)}),dp;ideal I={",".join(map(str,L))};ideal G=slimgb(I);print(dim(G));int t;'
for s in bb: S+=f'if(size(G)>1 or G[1]!=1){{G=slimgb(sat(G,ideal({s})));print("{s} "+string(dim(G))+" "+string(size(G))+" t="+string(timer));}}'
S+='print(dim(G));if(size(G)<60){G;}quit;'
p=subprocess.Popen(['Singular','-q'],stdin=subprocess.PIPE,text=True);p.communicate(S)
