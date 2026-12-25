"""Exact check for discrete mu. The full first-step linear system of the two-block process is solved in
rational arithmetic (labels of mass 0 are allowed as starting labels); (2.15) of the paper is not used."""
from fractions import Fraction as F
import random
def solve(A,b):
    n=len(b); M=[r[:]+[x] for r,x in zip(A,b)]
    for i in range(n):
        p=next(r for r in range(i,n) if M[r][i]!=0); M[i],M[p]=M[p],M[i]
        d=M[i][i]; M[i]=[x/d for x in M[i]]
        for r in range(n):
            if r!=i and M[r][i]!=0:
                m=M[r][i]; M[r]=[x-m*y for x,y in zip(M[r],M[i])]
    return [r[-1] for r in M]
def times(l,c):
    """dict: unordered pair of flags (0 active, i>0 dormant with rate l[i-1]) -> E[T_MRCA]"""
    k=len(l); S=[(a,b) for a in range(k+1) for b in range(a,k+1)]; ix={s:i for i,s in enumerate(S)}
    A=[];B=[]
    for s in S:
        row=[F(0)]*len(S); r=F(0)
        for w in (0,1):
            for i,q in ([(i+1,c[i]) for i in range(k)] if s[w]==0 else [(0,l[s[w]-1])]):
                t=list(s); t[w]=i; row[ix[tuple(sorted(t))]]-=q; r+=q
        if s==(0,0): r+=1
        row[ix[s]]+=r; A.append(row); B.append(F(1))
    return dict(zip(S,solve(A,B)))
# explicit example: mu = delta_1, l' = 1, l = 1, 10, 100
t=times([F(1),F(10),F(100)],[F(1),F(0),F(0)])
v=[t[1,1],t[1,2],t[1,3]]; print("mu=delta_1, l'=1, l=1,10,100:",v,[float(x) for x in v],"limit",t[0,1])
assert v==[F(6),F(219,40),4+F(1,101)*(1+F(150)+F(1,100)+F(3,204))] and v[1]<v[2]<t[0,1]==F(11,2)
# random measures: dip below the limit u(l'), and shape on a grid
random.seed(5); e=lambda: F(random.randint(1,9),random.randint(1,9))*F(10)**random.randint(-2,2)
turns={}
for _ in range(60):
    k=random.randint(1,3); atoms=sorted({e() for _ in range(k)}); mass=[e() for _ in atoms]; m=e()
    grid=[F(10)**j for j in range(-4,9)]
    lab=atoms+[m]+grid; t=times(lab,mass+[F(0)]*(1+len(grid)))
    A=t[0,0]; u=lambda i:t[0,i+1]; i0=len(atoms)
    assert A==(1+sum(q/l for q,l in zip(mass,atoms)))**2
    assert all(u(i)>A+1/l for i,l in enumerate(lab))
    val=[t[i0+1,i0+2+j] for j in range(len(grid))]
    assert val[-1]<u(i0) and min(val)<val[0]
    s=[x<y for x,y in zip(val,val[1:])]; n=sum(a!=b for a,b in zip(s,s[1:]))
    turns[n]=turns.get(n,0)+1
print("60 random measures: u > A + 1/l, and value at l=10^8 below the limit; turning points seen on the grid:",turns)
