"""Independent exact recheck of PP = 23/3 (standard library only)."""
from fractions import Fraction as F
from itertools import combinations
import re
src=open(__file__.rsplit('/',2)[0]+'/solution.lean').read()
M=[[int(t) for t in r.split(',')] for r in re.findall(r'!\[([\d, ]+)\]',src)]
assert len(M)==9 and all(len(r)==9 for r in M)
assert all(M[i][j]==M[j][i] for i in range(9) for j in range(9)) and all(M[i][i]==0 for i in range(9))
x={(i,j):F(M[i][j],3) for i in range(9) for j in range(i+1,9) if M[i][j]}
E=sorted(x); print(E)
L=[tuple(map(int,p)) for p in re.findall(r's\((\d),(\d)\)',src.split('def L ')[1].split('theorem')[0])]
assert sorted(L)==E and len(E)==11
# graph6 decode
g="H?`DBRQ"; n=ord(g[0])-63; bits=''.join(format(ord(c)-63,'06b') for c in g[1:])
it=iter(bits); assert n==9 and sorted((i,j) for j in range(n) for i in range(j) if next(it)=='1')==E
cnt=0; tight=[]
for k in range(2,10):
    for U in combinations(range(9),k):
        s=sum(x[e] for e in E if e[0] in U and e[1] in U); cnt+=1
        assert s<=k-1
        if s==k-1: tight.append((U,k-1))
deg=[sum(x[e] for e in E if v in e) for v in range(9)]
assert max(deg)<=2 and sum(x.values())==F(23,3)
print("sets",cnt,"degrees",[str(d) for d in deg],"sum",sum(x.values()))
S={(0,4):F(1,3),(2,6):F(1,3),(3,8):F(1,3),(0,2,4,6,7):F(1,3),(1,5):F(2,3)}
D={0:F(1,3),1:F(1,3),6:F(1,3),7:F(2,3),8:F(2,3)}
for e in E:
    c=sum(y for U,y in S.items() if e[0] in U and e[1] in U)+sum(y for v,y in D.items() if v in e)
    assert c==1,(e,c)
assert sum(y*(len(U)-1) for U,y in S.items())+2*sum(D.values())==F(23,3)
print("dual ok, value 23/3")
def rank(R):
    R=[r[:] for r in R]; r=0
    for c in range(len(R[0])):
        p=next((i for i in range(r,len(R)) if R[i][c]),None)
        if p is None: continue
        R[r],R[p]=R[p],R[r]
        for i in range(r+1,len(R)):
            f=R[i][c]/R[r][c]; R[i]=[a-f*b for a,b in zip(R[i],R[r])]
        r+=1
    return r
print("dual support sets tight:",all(U in [t[0] for t in tight] for U in S)," degs tight:",all(deg[v]==2 for v in D))
rows=[[F(int(e[0] in U and e[1] in U)) for e in E] for U,_ in tight]+[[F(int(v in e)) for e in E] for v in range(9) if deg[v]==2]
print("rank of tight constraints",rank(rows),"of",len(E))
sup=[[F(int(e[0] in U and e[1] in U)) for e in E] for U in S]+[[F(int(v in e)) for e in E] for v in D]
print("rank of constraints forced tight at optimum",rank(sup))
comp={0}
while True:
    c=comp|{v for e in E if set(e)&comp for v in e}
    if c==comp: break
    comp=c
print("connected",len(comp)==9)
# hand-checkable reason for all subset constraints: x is the average of three spanning-forest indicators
base={(0,4),(1,5),(2,6),(2,7),(3,8)}
Fs=[base|{(0,6),(1,7),(0,8)},base|{(0,6),(1,7),(6,8)},base|{(4,7),(1,8)}]
for f in Fs:
    p=list(range(9))
    def r(a):
        while p[a]!=a: a=p[a]
        return a
    for a,b in f:
        assert r(a)!=r(b); p[r(a)]=r(b)
assert all(F(sum(e in f for f in Fs),3)==x[e] for e in E)
print("x = average of 3 forests: ok")
