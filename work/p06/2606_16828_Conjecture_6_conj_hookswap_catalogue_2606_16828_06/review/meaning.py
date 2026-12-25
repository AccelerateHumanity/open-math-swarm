"""Independent comparison of the paper's definitions with the Lean definitions.
paper(): lists, conjugate, row move = delete ith part, column move = conjugate, row move, conjugate.
lean():  multisets (sorted tuples), erase a part / removeColumn s j for 1<=j<=some part; sInf of non-values."""
import sys
sys.setrecursionlimit(10**5)
N=int(sys.argv[1])
def conj(l): return tuple(sum(1 for x in l if x>=k) for k in range(1,(l[0] if l else 0)+1))
def rows(l): return {l[:i]+l[i+1:] for i in range(len(l))}
def paper(l): return rows(l)|{conj(m) for m in rows(conj(l))}
def rc(s,j): return tuple(sorted((y for y in ((x-1 if j<=x else x) for x in s) if 0<y),reverse=True))
def lean(s):
    o=set()
    for a in s:
        t=list(s); t.remove(a); o.add(tuple(sorted(t,reverse=True)))
    j=1
    while any(j<=a for a in s): o.add(rc(s,j)); j+=1
    return o
def mex(S):
    n=0
    while n in S: n+=1
    return n
def parts(n,m):
    if n==0: yield (); return
    for a in range(min(n,m),0,-1):
        for r in parts(n-a,a): yield (a,)+r
def is_hook(l):  # exists r,c>=1 both even with l=[c,1^(r-1)]
    s=sum(l)
    return any(l==(c,)+(1,)*(r-1) for r in range(2,s+2,2) for c in range(2,s+2,2) if r+c==s+1)
cp={}; tot=0; bad=[]; hooks=0
for n in range(N+1):
    for l in parts(n,n):
        P=paper(l); assert P==lean(l); assert (not P)==(l==())
        cp[l]=(0,1) if not P else (mex({cp[q][0] for q in P}),mex({cp[q][1] for q in P}))
        # Theorem 19 of the paper
        if l and all(x==1 for x in l[1:]):
            r,c=len(l),l[0]
            if min(r,c)==1: w=(1,0) if max(r,c)%2 else (2,2)
            elif r%2==0==c%2: w=(0,1)
            elif r%2 and c%2: w=(0,0)
            else: w=(3,3)
            assert cp[l]==w,l
        tot+=1; h=is_hook(l); hooks+=h
        if (cp[l]==(0,1))!=h: bad.append(l)
print("partitions n<=",N,":",tot,"even-by-even hooks:",hooks,"exceptions to the literal iff:",bad)
print("misc", {l:cp[l] for l in [(),(1,),(2,),(2,1),(2,2),(4,3)]})
