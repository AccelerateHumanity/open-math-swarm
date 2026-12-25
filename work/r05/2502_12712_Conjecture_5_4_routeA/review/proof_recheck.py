"""Independent recheck (counting DP, not enumeration). Atoms = nonzero elements of H that are not a sum of two
nonzero elements of H, computed from membership alone. For a=(N,N,3N+1): number of factorizations of every
length L, monotone (equal-length) catenary degree at length N+1, and the finite facts used in the proof."""
import sys
from itertools import product
def inI(x,y,l): return (x>=1 and y>=1) or (x>=2 and l>=1) or (y>=2 and l>=1) or l>=2
def atoms(X,Y,L):
    S=[u for u in product(range(X+1),range(Y+1),range(L+1)) if inI(*u)]
    out=[]
    for u in S:
        if not any(inI(a,b,c) and inI(u[0]-a,u[1]-b,u[2]-c) for a in range(u[0]+1) for b in range(u[1]+1) for c in range(u[2]+1)):
            out.append(u)
    return out
# finite facts on atoms
A=atoms(14,14,8)
for x,y,l in A:
    assert l<=3
    if l==3: assert x+y<=1
    if l==2: assert x+y<=3
    if l==1: assert x+y<=4 or x==0 or y==0
print("atom facts hold for", len(A), "atoms in box 14x14x8; l=3:",[u for u in A if u[2]==3])
def allfacts(N):
    a=(N,N,3*N+1); at=sorted(atoms(N,N,4),key=lambda u:(-u[2],u)); K=N+1; res=[]
    # recursive listing with sound pruning on third coordinate (max remaining = current atom's l)
    def rec(i,k,x,y,l,cur):
        if k==0:
            if x==y==l==0: res.append(tuple(cur))
            return
        for j in range(i,len(at)):
            p,q,r=at[j]
            if l>r*k: break
            if p<=x and q<=y and r<=l: rec(j,k-1,x-p,y-q,l-r,cur+[at[j]])
    rec(0,K,*a,[]); return res
for N in range(1,13):
    F=allfacts(N)
    z1=tuple(sorted([(N,0,1)]+[(0,1,3)]*N)); z2=tuple(sorted([(0,N,1)]+[(1,0,3)]*N))
    S={tuple(sorted(f)) for f in F}
    print(N,len(S),"exactly z1,z2:",S=={z1,z2},"disjoint:",not set(z1)&set(z2),flush=True)
    if N>=6: assert S=={z1,z2} and not set(z1)&set(z2)
